/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5Base -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5Prim -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyGapDhIdSim -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyGapDhIdPre -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyGapDhSigBound -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopC1 -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionsAuthPrf -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopC3
import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopC3b
import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopC4
import Computational.Proofs.SignalPqxdh.Security.Collisions
import Computational.Proofs.SignalPqxdh.Security.FgGapDh
import Computational.Proofs.SignalPqxdh.Security.FgGapDhA
import Computational.Proofs.SignalPqxdh.Security.FgGapDhC
import Computational.Proofs.SignalPqxdh.Security.FgGapDhCouplingA
import Computational.Proofs.SignalPqxdh.Security.FgGapDhD
import Computational.Proofs.SignalPqxdh.Security.FgGapDhE
import Computational.Proofs.SignalPqxdh.Security.FgGapDhF
import Computational.Proofs.SignalPqxdh.Security.FgGapDh1KeyPre
import Computational.Proofs.SpecLemmas.SignalPqxdh.Game
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.EvalDist.Measure

/-!
# Audit M5 `G4_fn` Case-A (`DH1`) `GapDhWithSign` reduction (`fgAuth1KeyGapDhRecvAdv`)

Defines the traced `.g4_fn` (`checkAuth = false`) simulation `runAuthM5G4Trace`, the 4-clause
Case-A `DH1` bad event `badAuthM5Dh1Latched` (covering `advKeys` `pow8` collisions, `advRoLog`,
all non-ideal `send` records including `spqrInitSend = none` rejects, and all `recv` records),
and the one-key `GapDhWithSign` reduction `fgAuth1KeyGapDhRecvAdv`, proving:
`Pr[badAuthM5Dh1Latched] ≤ N_spk_tot * N_id * GapDhWithSignReal P P.isValidDhTriple P.pow8 (fgAuth1KeyGapDhRecvAdv S b A)`.
-/

public section

set_option autoImplicit false

open scoped ENNReal BigOperators
open MeasureTheory
open OracleSpec OracleComp
open SignalPqxdh SignalPqxdh.Security
open Proofs.SignalPqxdh.Security.FgGapDh
open Proofs.SignalPqxdh.Security.FgGapDh1Key

namespace Proofs.SignalPqxdh.Security

/-! ## Traced `.g4_fn` state and 4-clause `DH1` bad event -/

/-- Traced `.g4_fn` state augmenting `AuthM5State S` with adversary RO log, non-ideal send
records, responder handshake records, and sticky latched `DH1` pairs. -/
structure AuthM5G4TraceState (S : Setup) where
  mst        : AuthM5State S
  advRoLog   : List Bytes := []
  sendRecs   : List (Nat × Bytes) := []
  respRecs   : List AuthRespRecord := []
  latchedDh1 : List (Nat × Nat) := []

@[expose] def AuthM5G4TraceState.empty (S : Setup) (secb : Bool) : AuthM5G4TraceState S :=
  { mst := AuthM5State.empty S secb }

/-- Pure `DH1` candidate computed from a non-ideal send record `(uVal, bundle.spkB)`. -/
@[expose] def initSendRecDh1Cand (S : Setup) (P : Primitives)
    (principals : List (Nat × PrincipalEntry))
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (advKeyPows : List (Bytes × Bytes))
    (rec : Nat × Bytes) : Bytes :=
  let spkSk := lookupAuthSpkSkTake S P spkBundles advKeyPows rec.2
  let ikAPk := lookupSenderIkPk principals rec.1
  P.x25519 spkSk ikAPk

/-- 4-clause per-index Case-A (`DH1`) bad event at `(uIdx, bIdx)`:
1. KOSK-registered adversarial key collides modulo `pow8` with `uEntry.ikAPk`;
2. an adversary `roQuery` entry matches `DH1 = x25519 uEntry.secIKA0 bEntry.spkPk`;
3. a non-ideal `send` record produces `DH1`;
4. a `recv` record produces `DH1`. -/
@[expose] def badAuthM5Dh1At {S : Setup} (P : Primitives) (maxLen uIdx bIdx : ℕ)
    (st : AuthState S) (advRoLog : List Bytes)
    (sendRecs : List (Nat × Bytes)) (respRecs : List AuthRespRecord) : Bool :=
  match st.principals.find? (fun (u, _) => u == uIdx),
        st.spkBundles.find? (fun (k, _) => spkBundleFlatIdxVal S k == bIdx) with
  | some (_, uEntry), some (_, bEntry) =>
    let zTarget := P.x25519 uEntry.secIKA0 bEntry.spkPk
    let spkErased := eraseSpkBundlesFg S bIdx st.spkBundles
    let advKeyPows := st.advKeys.map (fun (sk, pk) => (sk, P.pow8 pk))
    !uEntry.corrupted &&
    ((advKeyPows.take maxLen).any (fun (_, powPk) => powPk == P.pow8 uEntry.ikAPk) ||
     (advRoLog.take maxLen).any (fun sec => extractDh1 sec == zTarget) ||
     (sendRecs.take S.N_dh).any (fun rec =>
       initSendRecDh1Cand S P st.principals spkErased advKeyPows rec == zTarget) ||
     (respRecs.take S.N_sess_tot).any (fun r =>
       respAuthDh1Cand S P spkErased r == zTarget))
  | _, _ => false

@[expose] def latchDh1M5ForPrincipal (S : Setup) (P : Primitives) (uVal : ℕ)
    (st : AuthState S) (advRoLog : List Bytes)
    (sendRecs : List (Nat × Bytes)) (respRecs : List AuthRespRecord)
    (latched : List (Nat × Nat)) : List (Nat × Nat) :=
  let maxLen := max st.advKeys.length advRoLog.length
  ((List.range S.N_spk_tot).filter (fun bIdx =>
    badAuthM5Dh1At P maxLen uVal bIdx st advRoLog sendRecs respRecs)).map
      (fun bIdx => (uVal, bIdx)) ++ latched

/-- Sticky per-index `DH1` bad event on `AuthM5G4TraceState S`. -/
@[expose] def badAuthM5Dh1LatchedAt {S : Setup} (P : Primitives) (maxLen uIdx bIdx : ℕ)
    (tr : AuthM5G4TraceState S) : Bool :=
  tr.latchedDh1.contains (uIdx, bIdx) ||
    badAuthM5Dh1At P maxLen uIdx bIdx tr.mst.hyb.base tr.advRoLog tr.sendRecs tr.respRecs

/-- Disjunction of `badAuthM5Dh1LatchedAt` over all `(uIdx, bIdx) ∈ range N_id × range N_spk_tot`. -/
@[expose] def badAuthM5Dh1Latched {S : Setup} (P : Primitives) (maxLen : ℕ)
    (tr : AuthM5G4TraceState S) : Bool :=
  (List.range S.N_id).any (fun uIdx =>
    (List.range S.N_spk_tot).any (fun bIdx =>
      badAuthM5Dh1LatchedAt P maxLen uIdx bIdx tr))

theorem badAuthM5Dh1At_imp_max {S : Setup} (P : Primitives) (maxLen uIdx bIdx : ℕ)
    (st : AuthState S) (advRoLog : List Bytes)
    (sendRecs : List (Nat × Bytes)) (respRecs : List AuthRespRecord)
    (h : badAuthM5Dh1At P maxLen uIdx bIdx st advRoLog sendRecs respRecs = true) :
    badAuthM5Dh1At P (max st.advKeys.length advRoLog.length) uIdx bIdx st advRoLog sendRecs
      respRecs = true := by
  unfold badAuthM5Dh1At at h ⊢
  cases hP : st.principals.find? (fun (u, _) => u == uIdx) <;> rw [hP] at h
  · cases h
  cases hB : st.spkBundles.find? (fun (k, _) => spkBundleFlatIdxVal S k == bIdx) <;> rw [hB] at h
  · cases h
  dsimp only at h ⊢
  rw [List.take_of_length_le (by rw [List.length_map]; exact Nat.le_max_left _ _),
    List.take_of_length_le (Nat.le_max_right _ _)]
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true] at h ⊢
  refine ⟨h.1, ?_⟩
  rcases h.2 with ((⟨p, hp, hEq⟩ | ⟨sec, hSec, hEq⟩) | h3) | h4
  · exact Or.inl (Or.inl (Or.inl ⟨p, List.mem_of_mem_take hp, hEq⟩))
  · exact Or.inl (Or.inl (Or.inr ⟨sec, List.mem_of_mem_take hSec, hEq⟩))
  · exact Or.inl (Or.inr h3)
  · exact Or.inr h4

theorem mem_latchDh1M5ForPrincipal_iff {S : Setup} (P : Primitives) (uVal : ℕ)
    (st : AuthState S) (advRoLog : List Bytes)
    (sendRecs : List (Nat × Bytes)) (respRecs : List AuthRespRecord)
    (latched : List (Nat × Nat)) (uIdx bIdx : ℕ) :
    (uIdx, bIdx) ∈ latchDh1M5ForPrincipal S P uVal st advRoLog sendRecs respRecs latched ↔
      (uIdx = uVal ∧ bIdx < S.N_spk_tot ∧
        badAuthM5Dh1At P (max st.advKeys.length advRoLog.length) uVal bIdx st advRoLog sendRecs
          respRecs = true) ∨
      (uIdx, bIdx) ∈ latched := by
  unfold latchDh1M5ForPrincipal
  rw [List.mem_append, List.mem_map]
  constructor
  · rintro (⟨b', hb', hEq⟩ | hMem)
    · injection hEq with hu hb; subst hu; subst hb
      rcases List.mem_filter.mp hb' with ⟨hR, hB⟩
      exact Or.inl ⟨rfl, List.mem_range.mp hR, hB⟩
    · exact Or.inr hMem
  · rintro (⟨rfl, hbLt, hB⟩ | hMem)
    · exact Or.inl ⟨bIdx, List.mem_filter.mpr ⟨List.mem_range.mpr hbLt, hB⟩, rfl⟩
    · exact Or.inr hMem

theorem prob_badAuthM5Dh1Latched_le_sum {S : Setup} (P : Primitives) (maxLen : ℕ)
    {α : Type} (mx : ProbComp α) (proj : α → AuthM5G4TraceState S) :
    (𝒟[mx >>= fun x => pure (badAuthM5Dh1Latched P maxLen (proj x))] {true}).toReal ≤
      ∑ uIdx ∈ Finset.range S.N_id, ∑ bIdx ∈ Finset.range S.N_spk_tot,
        (𝒟[mx >>= fun x =>
          pure (badAuthM5Dh1LatchedAt P maxLen uIdx bIdx (proj x))] {true}).toReal := by
  unfold badAuthM5Dh1Latched
  exact toReal_any_double_range_le_sum2 mx S.N_id S.N_spk_tot
    (fun uIdx bIdx x => badAuthM5Dh1LatchedAt P maxLen uIdx bIdx (proj x))

/-! ## Traced `.g4_fn` (`checkAuth = false`) step and pre-sampled variant -/

/-- Traced `.g4_fn` `send` step (records `(u.val, bundle.spkB)` in `sendRecs` for every non-ideal
send that reaches `evalHkdfOrRo`, even if `spqrInitSend` later returns `none`). -/
@[expose] def authM5G4TraceSendStep (S : Setup) (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (tr : AuthM5G4TraceState S) : ProbComp (AuthResponse × AuthM5G4TraceState S) := do
  let mst := tr.mst
  let hst := mst.hyb
  let st := hst.base
  if m0.length != m1.length then return (.noneResp, tr)
  if st.usedSendSessions.contains sid then return (.noneResp, tr)
  let some (_, uEntry) := st.principals.find? (fun (idx, _) => idx == u.val)
    | return (.noneResp, tr)
  let peerPrincipal? := findHonestPrincipal P st.principals bundle.ikB
  let isFreshPeer : Bool :=
    match peerPrincipal? with
    | some (_, pEntry) => !pEntry.corrupted
    | none             => false
  if !isFreshPeer && m0 != m1 then
    return (.noneResp, tr)
  let msgPlain := if isFreshPeer then (if st.secb then m1 else m0) else m0
  if !koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bundle then
    return (.noneResp, tr)
  let ekASk ← sampleScalar32
  let kemCoins ← sampleCoins32
  let ephASk ← sampleScalar32
  let spqrCoins ← sampleCoins32
  let sigPkB := resolveSigPk P st.principals bundle.ikB
  if !(P.sigVerify sigPkB (encodeEC bundle.spkB) bundle.spkSig &&
       P.sigVerify sigPkB (encodeKEM bundle.pqspkB) bundle.pqspkSig) then
    return (.noneResp, tr)
  let some (ss, kemCt) := P.kemEncaps bundle.pqspkB kemCoins
    | return (.noneResp, tr)
  let ekAPk := P.x25519Base ekASk
  let (spkHon, opkHon, pqspkHon) :=
    checkBundleProvenanceExact P st.principals st.spkBundles st.opkEntries bundle
  let spkHonIdeal := checkBundleSpkHonIdeal P st.principals st.spkBundles bundle
  let isIdealSend : Bool := isFreshPeer || (peerPrincipal?.isSome && spkHonIdeal && pqspkHon)
  let sendRecs' := if isIdealSend then tr.sendRecs else (u.val, bundle.spkB) :: tr.sendRecs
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
    | return (.noneResp, { tr with mst := mstPersisted, sendRecs := sendRecs' })
  let deriveMessageKeys ←
    if isIdealSend then
      sampleMessageKeys80
    else
      pure (P.deriveMsgKeys mkSeed spqrSalt?)
  let ad := firstMsgAD uEntry.ikAPk bundle.ikB ephAPk pqRatchetMsg
  let aeadCt := P.aeadEnc deriveMessageKeys ad msgPlain
  let (resp, mst') := finishAuthM5Send P sid uEntry peerPrincipal? isFreshPeer isIdealSend bundle m0 m1
    ekASk ekAPk ss kemCt ephASk ephAPk spkHon opkHon pqspkHon
    drKey rk1 ck1_0 mkSeed ck1_1 spqrSalt? pqRatchetMsg deriveMessageKeys ad aeadCt msgPlain
    roCache' rootRoCache' mst
  return (resp, { tr with mst := mst', sendRecs := sendRecs' })

/-- Live traced `.g4_fn` (`checkAuth = false`) step. -/
@[expose] def authM5G4TraceStep (S : Setup) (P : Primitives) (q : AuthQuery S)
    (tr : AuthM5G4TraceState S) : ProbComp (AuthResponse × AuthM5G4TraceState S) := do
  match q with
  | .corruptIK u =>
    let latched' :=
      latchDh1M5ForPrincipal S P u.val tr.mst.hyb.base tr.advRoLog tr.sendRecs tr.respRecs
        tr.latchedDh1
    let (resp, mst') ← authM5Step .g4_fn false S P (.corruptIK u) tr.mst
    return (resp, { tr with mst := mst', latchedDh1 := latched' })
  | .sendOPK u i bundle m0 m1 =>
    if bundle.opkB?.isNone then return (.noneResp, tr)
    authM5G4TraceSendStep S P (.sendOPK u i) u bundle m0 m1 tr
  | .sendNoOPK u i bundle m0 m1 =>
    if bundle.opkB?.isSome then return (.noneResp, tr)
    authM5G4TraceSendStep S P (.sendNoOPK u i) u bundle m0 m1 tr
  | .recvOPK k j o msg =>
    let rRec : AuthRespRecord :=
      { bKey := (k.val, j.val), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk }
    let respRecs' :=
      if msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32 then
        rRec :: tr.respRecs
      else tr.respRecs
    let (resp, mst') ← authM5Step .g4_fn false S P (.recvOPK k j o msg) tr.mst
    return (resp, { tr with mst := mst', respRecs := respRecs' })
  | .recvNoOPK k j l msg =>
    let rRec : AuthRespRecord :=
      { bKey := (k.val, j.val), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk }
    let respRecs' :=
      if msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32 then
        rRec :: tr.respRecs
      else tr.respRecs
    let (resp, mst') ← authM5Step .g4_fn false S P (.recvNoOPK k j l msg) tr.mst
    return (resp, { tr with mst := mst', respRecs := respRecs' })
  | .roQuery secrets =>
    let (resp, mst') ← authM5Step .g4_fn false S P (.roQuery secrets) tr.mst
    return (resp, { tr with mst := mst', advRoLog := secrets :: tr.advRoLog })
  | q_other =>
    let (resp, mst') ← authM5Step .g4_fn false S P q_other tr.mst
    return (resp, { tr with mst := mst' })

/-- Target-pre-sampled traced `.g4_fn` (`checkAuth = false`) step. -/
private def authM5G4TracePreStep (uIdx bIdx : ℕ) (optUsk optVsk : Option Bytes)
    (S : Setup) (P : Primitives) (q : AuthQuery S) (tr : AuthM5G4TraceState S) :
    ProbComp (AuthResponse × AuthM5G4TraceState S) := do
  match q with
  | .initPrin u =>
    let (resp, st') ← (fgPreAuthInitPrin1Key true uIdx optUsk S P u).run tr.mst.hyb.base
    return (resp, { tr with mst := { tr.mst with hyb := { tr.mst.hyb with base := st' } } })
  | .genSPK u j =>
    let (resp, st') ← (fgPreAuthGenSPK bIdx optVsk S P u j).run tr.mst.hyb.base
    return (resp, { tr with mst := { tr.mst with hyb := { tr.mst.hyb with base := st' } } })
  | q_other => authM5G4TraceStep S P q_other tr

private def pqxdhAuthM5G4TracePreImpl (uIdx bIdx : ℕ) (optUsk optVsk : Option Bytes)
    (S : Setup) (P : Primitives) :
    QueryImpl (authSpec S) (StateT (AuthM5G4TraceState S) ProbComp) :=
  fun q => StateT.mk (authM5G4TracePreStep uIdx bIdx optUsk optVsk S P q)

@[expose] def pqxdhAuthM5G4TraceImpl (S : Setup) (P : Primitives) :
    QueryImpl (authSpec S) (StateT (AuthM5G4TraceState S) ProbComp) :=
  fun q => StateT.mk (authM5G4TraceStep S P q)

/-- Runs adversary `A` against the traced `.g4_fn` (`checkAuth = false`) oracle. -/
@[expose] def runAuthM5G4Trace (S : Setup) (P : Primitives) (A : AuthAdversary S) :
    ProbComp (Bool × Bool × AuthM5G4TraceState S) := do
  let secb ← $ᵗ Bool
  let initSt := AuthM5G4TraceState.empty S secb
  let impl :=
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5G4TraceState S) ProbComp) +
    pqxdhAuthM5G4TraceImpl S P
  let (b', finalTr) ← (simulateQ impl A.run).run initSt
  return (secb, b', finalTr)

private theorem authM5G4TracePreStep_none_none (uIdx bIdx : ℕ) (S : Setup) (P : Primitives)
    (q : AuthQuery S) (tr : AuthM5G4TraceState S) :
    authM5G4TracePreStep uIdx bIdx none none S P q tr = authM5G4TraceStep S P q tr := by
  cases q with
  | initPrin u =>
    unfold authM5G4TracePreStep authM5G4TraceStep authM5Step
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, fgPreAuthInitPrin1Key_none_eq]
    have hEq : pqxdhAuthImpl1Key S P (.initPrin u) = pqxdhAuthImpl1KeyG true false S P (.initPrin u) := rfl
    rw [hEq, bind_assoc]; refine bind_congr fun _ => by simp
  | genSPK u j =>
    unfold authM5G4TracePreStep authM5G4TraceStep authM5Step
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have hEq : fgPreAuthGenSPK bIdx none S P u j = pqxdhAuthImpl1KeyG true false S P (.genSPK u j) := by
      unfold fgPreAuthGenSPK pqxdhAuthImpl1KeyG; rfl
    rw [hEq, bind_assoc]; refine bind_congr fun _ => by simp
  | _ => rfl

/-! ## Pre-sampling equivalence for `runAuthM5G4Trace` -/

private def hasFiredM5Spk (S : Setup) (bIdx : ℕ) (tr : AuthM5G4TraceState S) : Prop :=
  ∃ (u : Fin S.N_id) (j : Fin S.N_recv),
    spkBundleFlatIdx S u j = bIdx ∧
    tr.mst.hyb.base.spkBundles.any (fun (k, _) => k == (u.val, j.val)) = true

private def hasFiredM5Prin (S : Setup) (uIdx : ℕ) (tr : AuthM5G4TraceState S) : Prop :=
  tr.mst.hyb.base.principals.any (fun (idx, _) => idx == uIdx) = true

private theorem spkBundles_any_of_hasFiredM5Spk (S : Setup) (bIdx : ℕ)
    (tr : AuthM5G4TraceState S) (hF : hasFiredM5Spk S bIdx tr)
    (u : Fin S.N_id) (j : Fin S.N_recv) (hSlot : (spkBundleFlatIdx S u j == bIdx) = true) :
    tr.mst.hyb.base.spkBundles.any (fun (k, _) => k == (u.val, j.val)) = true := by
  rcases hF with ⟨u0, j0, hEq0, hAny0⟩
  have hFlat : u.val * S.N_recv + j.val = u0.val * S.N_recv + j0.val := by
    simpa [spkBundleFlatIdx] using (beq_iff_eq.mp hSlot).trans hEq0.symm
  have huEq : u.val = u0.val := by nlinarith [j.isLt, j0.isLt]
  have hjEq : j.val = j0.val := by nlinarith
  rw [huEq, hjEq]; exact hAny0

private theorem authM5G4TraceSendStep_support_props {S : Setup} (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (tr : AuthM5G4TraceState S) {x : AuthResponse × AuthM5G4TraceState S}
    (hx : x ∈ support (authM5G4TraceSendStep S P sid u bundle m0 m1 tr)) :
    x.2.mst.hyb.base.principals = tr.mst.hyb.base.principals ∧
    x.2.mst.hyb.base.spkBundles = tr.mst.hyb.base.spkBundles ∧
    x.2.latchedDh1 = tr.latchedDh1 := by
  have hIf : ∀ {α : Type} (c : Bool) (m1 m2 : ProbComp α) (y : α),
      y ∈ support (if c then m1 else m2) → y ∈ support m1 ∨ y ∈ support m2 := fun {_} c _ _ _ hy => by
    cases c <;> simp only [↓reduceIte, Bool.false_eq_true] at hy <;> [exact Or.inr hy; exact Or.inl hy]
  unfold authM5G4TraceSendStep at hx
  iterate 2 (rcases hIf _ _ _ _ hx with h1 | hx; · simp at h1; subst h1; exact ⟨rfl, rfl, rfl⟩)
  cases hU : tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) <;> rw [hU] at hx
  · simp at hx; subst hx; exact ⟨rfl, rfl, rfl⟩
  dsimp only at hx
  iterate 2 (rcases hIf _ _ _ _ hx with h1 | hx; · simp at h1; subst h1; exact ⟨rfl, rfl, rfl⟩)
  simp only [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, _, _, _, _, _, _, hx⟩
  rcases hIf _ _ _ _ hx with h1 | hx; · simp at h1; subst h1; exact ⟨rfl, rfl, rfl⟩
  cases hK : P.kemEncaps bundle.pqspkB _ <;> rw [hK] at hx; · simp at hx; subst hx; exact ⟨rfl, rfl, rfl⟩
  dsimp only at hx
  rcases hPr : checkBundleProvenanceExact P tr.mst.hyb.base.principals
      tr.mst.hyb.base.spkBundles tr.mst.hyb.base.opkEntries bundle with ⟨_, _, pqspkHon⟩
  rw [hPr] at hx; dsimp only at hx
  cases hId : ((match findHonestPrincipal P tr.mst.hyb.base.principals bundle.ikB with
        | some (_, p) => !p.corrupted | none => false) ||
      ((findHonestPrincipal P tr.mst.hyb.base.principals bundle.ikB).isSome &&
       checkBundleSpkHonIdeal P tr.mst.hyb.base.principals tr.mst.hyb.base.spkBundles bundle && pqspkHon)) <;>
    simp only [hId, Bool.false_eq_true, ↓reduceIte, pure_bind, MonadAttach.mem_support_bind] at hx
  on_goal 1 => rcases hx with ⟨⟨dk, _⟩, _, ⟨_, _⟩, _, hx⟩
  on_goal 2 => rcases hx with ⟨dk, _, _, _, _, _, _, _, _, _, hx⟩
  all_goals
    cases hSp : P.spqrInitSend dk.pqrKey _ <;> rw [hSp] at hx; · simp at hx; subst hx; exact ⟨rfl, rfl, rfl⟩
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
    try rcases hx with ⟨_, _, rfl⟩
    try subst hx
    unfold finishAuthM5Send; dsimp only
    cases (findHonestPrincipal P tr.mst.hyb.base.principals bundle.ikB).isSome <;> exact ⟨rfl, rfl, rfl⟩

private theorem authM5G4TracePreStep_support_props {S : Setup}
    (uIdx bIdx : ℕ) (optUsk optVsk : Option Bytes) (P : Primitives)
    (q : AuthQuery S) (tr : AuthM5G4TraceState S) {x : AuthResponse × AuthM5G4TraceState S}
    (hx : x ∈ support (authM5G4TracePreStep uIdx bIdx optUsk optVsk S P q tr)) :
    (x.2.mst.hyb.base.spkBundles = tr.mst.hyb.base.spkBundles ∨
      ∃ e, x.2.mst.hyb.base.spkBundles = e :: tr.mst.hyb.base.spkBundles) ∧
    (x.2.mst.hyb.base.principals = tr.mst.hyb.base.principals ∨
      (∃ (u : Fin S.N_id) (e : PrincipalEntry), x.2.mst.hyb.base.principals = (u.val, e) :: tr.mst.hyb.base.principals ∧
        tr.mst.hyb.base.principals.any (fun (idx, _) => idx == u.val) = false) ∨
      (∃ (u : Fin S.N_id), x.2.mst.hyb.base.principals = tr.mst.hyb.base.principals.map
        (fun (idx, e) => if idx == u.val then (idx, { e with corrupted := true }) else (idx, e)))) ∧
    (x.2.latchedDh1 = tr.latchedDh1 ∨
      ∃ (u : Fin S.N_id), x.2.latchedDh1 = latchDh1M5ForPrincipal S P u.val
        tr.mst.hyb.base tr.advRoLog tr.sendRecs tr.respRecs tr.latchedDh1) := by
  cases q with
  | initPrin u =>
    unfold authM5G4TracePreStep fgPreAuthInitPrin1Key at hx
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hx
    cases hAny : tr.mst.hyb.base.principals.any (fun (idx, _) => idx == u.val) <;>
      simp only [hAny, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
        monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind,
        MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
    · rcases hx with ⟨_, _, rfl⟩; exact ⟨Or.inl rfl, Or.inr (Or.inl ⟨u, _, rfl, hAny⟩), Or.inl rfl⟩
    · rcases hx with ⟨_, rfl, rfl⟩; exact ⟨Or.inl rfl, Or.inl rfl, Or.inl rfl⟩
  | genSPK u j =>
    unfold authM5G4TracePreStep fgPreAuthGenSPK at hx
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hx
    split at hx
    · simp only [StateT.run_pure, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
      rcases hx with ⟨_, rfl, rfl⟩; exact ⟨Or.inl rfl, Or.inl rfl, Or.inl rfl⟩
    · cases hF : tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) <;> rw [hF] at hx <;>
        simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure,
          bind_assoc, pure_bind, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
      · rcases hx with ⟨_, rfl, rfl⟩; exact ⟨Or.inl rfl, Or.inl rfl, Or.inl rfl⟩
      · rcases hx with ⟨_, _, _, _, _, _, _, _, _, rfl⟩; exact ⟨Or.inr ⟨_, rfl⟩, Or.inl rfl, Or.inl rfl⟩
  | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
    unfold authM5G4TracePreStep authM5G4TraceStep at hx; dsimp only at hx
    split at hx
    · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨Or.inl rfl, Or.inl rfl, Or.inl rfl⟩
    · obtain ⟨hP, hS, hL⟩ := authM5G4TraceSendStep_support_props P _ u bundle m0 m1 tr hx
      exact ⟨Or.inl hS, Or.inl hP, Or.inl hL⟩
  | recvOPK k j o msg | recvNoOPK k j o msg =>
    unfold authM5G4TracePreStep authM5G4TraceStep at hx
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
    rcases hx with ⟨y, hy, rfl⟩
    obtain ⟨_, hS, hP, _⟩ := authM5Step_recv_support_base .g4_fn false P (by simp [isAuthRecvQuery]) tr.mst hy
    exact ⟨Or.inl hS, Or.inl hP, Or.inl rfl⟩
  | corruptIK _ | genOPK _ _ _ | roQuery _ | roRootQuery _ _ | revealDhSecrets | registerKey _ =>
    unfold authM5G4TracePreStep authM5G4TraceStep authM5Step at hx
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, MonadAttach.mem_support_bind,
      support_pure, Set.mem_singleton_iff] at hx
    rcases hx with ⟨_, ⟨⟨_, st'⟩, hq, rfl⟩, rfl⟩
    have hO := pqxdhAuthImpl1KeyG_other_support_m5 false P ⟨by simp [isAuthSendQuery], by simp [isAuthRecvQuery]⟩ hq
    refine ⟨hO.spkBundles.elim Or.inl (fun ⟨_, _, _, hQ, _⟩ => by cases hQ),
      hO.principals.elim Or.inl (fun h => h.elim (fun ⟨_, _, _, hQ, _⟩ => by cases hQ)
        (fun ⟨u, _, hM⟩ => Or.inr (Or.inr ⟨u, hM⟩))), ?_⟩
    first | exact Or.inr ⟨_, rfl⟩ | exact Or.inl rfl

private theorem authM5G4TracePreStep_preserves_hasFired {S : Setup}
    (uIdx bIdx : ℕ) (optUsk optVsk : Option Bytes) (P : Primitives)
    (q : AuthQuery S) (tr : AuthM5G4TraceState S) (x : AuthResponse × AuthM5G4TraceState S)
    (hx : x ∈ support (authM5G4TracePreStep uIdx bIdx optUsk optVsk S P q tr)) :
    (∀ b0, hasFiredM5Spk S b0 tr → hasFiredM5Spk S b0 x.2) ∧
    (∀ u0, hasFiredM5Prin S u0 tr → hasFiredM5Prin S u0 x.2) := by
  obtain ⟨hSpk, hPrin, _⟩ := authM5G4TracePreStep_support_props uIdx bIdx optUsk optVsk P q tr hx
  refine ⟨fun b0 ⟨u, j, h1, h2⟩ => ⟨u, j, h1, ?_⟩, fun u0 h => ?_⟩
  · rcases hSpk with hEq | ⟨e, hC⟩
    · exact hEq ▸ h2
    · rw [hC]; simp [List.any_cons, h2]
  · unfold hasFiredM5Prin at h ⊢
    rcases hPrin with hEq | ⟨u, e, hC, _⟩ | ⟨u, hM⟩
    · exact hEq ▸ h
    · rw [hC]; simp [List.any_cons, h]
    · rw [hM]
      rcases List.any_eq_true.mp h with ⟨⟨idx, e⟩, hMem, hEq⟩
      exact List.any_eq_true.mpr ⟨_, List.mem_map.mpr ⟨(idx, e), hMem, rfl⟩, by dsimp only; split_ifs <;> exact hEq⟩

private theorem evalDist_runAuthM5G4Trace_eq_preSample {S : Setup}
    (uIdx bIdx : ℕ) (P : Primitives) (A : AuthAdversary S)
    (obs : Bool × Bool × AuthM5G4TraceState S → ProbComp Bool) :
    𝒟[do
      let uSk ← sampleScalar32; let vSk ← sampleScalar32; let secb ← $ᵗ Bool
      let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5G4TraceState S) ProbComp) +
        pqxdhAuthM5G4TracePreImpl uIdx bIdx (some uSk) (some vSk) S P
      let (b', finalTr) ← (simulateQ impl A.run).run (AuthM5G4TraceState.empty S secb)
      obs (secb, b', finalTr)] =
    𝒟[runAuthM5G4Trace S P A >>= obs] := by
  let liftI (im : QueryImpl (authSpec S) (StateT (AuthM5G4TraceState S) ProbComp)) :=
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5G4TraceState S) ProbComp) + im
  have hPreV : ∀ (optUsk : Option Bytes) (secb : Bool),
      𝒟[sampleScalar32 >>= fun vSk =>
        (simulateQ (liftI (pqxdhAuthM5G4TracePreImpl uIdx bIdx optUsk (some vSk) S P)) A.run).run
          (AuthM5G4TraceState.empty S secb) >>= fun x => obs (secb, x.1, x.2)] =
      𝒟[(simulateQ (liftI (pqxdhAuthM5G4TracePreImpl uIdx bIdx optUsk none S P)) A.run).run
          (AuthM5G4TraceState.empty S secb) >>= fun x => obs (secb, x.1, x.2)] := fun optUsk secb =>
    evalDist_simulateQ_preSample_slot_eq sampleScalar32 (hasFiredM5Spk S bIdx)
      (pqxdhAuthM5G4TracePreImpl uIdx bIdx optUsk none S P)
      (fun vSk => pqxdhAuthM5G4TracePreImpl uIdx bIdx optUsk (some vSk) S P)
      (fun q s hF => ⟨fun _ => by
        cases q with
        | genSPK u j =>
          unfold pqxdhAuthM5G4TracePreImpl authM5G4TracePreStep fgPreAuthGenSPK
          simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, pure_bind]
          by_cases hSlot : (spkBundleFlatIdx S u j == bIdx) = true
          · simp [spkBundles_any_of_hasFiredM5Spk S bIdx s hF u j hSlot]
          · cases s.mst.hyb.base.spkBundles.any (fun (k, _) => k == (u.val, j.val))
            · simp only [Bool.false_eq_true, ↓reduceIte]
              cases s.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) <;> simp [hSlot]
            · rfl
        | _ => rfl,
        fun x hx => (authM5G4TracePreStep_preserves_hasFired uIdx bIdx optUsk none P q s x hx).1 bIdx hF⟩)
      (fun q s _ => by
        cases q with
        | genSPK u j =>
          unfold pqxdhAuthM5G4TracePreImpl authM5G4TracePreStep fgPreAuthGenSPK
          simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, pure_bind]
          cases s.mst.hyb.base.spkBundles.any (fun (k, _) => k == (u.val, j.val)); swap; · exact Or.inl (fun _ => rfl)
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases s.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
          | none => exact Or.inl (fun _ => rfl)
          | some _ =>
            by_cases hSlot : (spkBundleFlatIdx S u j == bIdx) = true; swap; · exact Or.inl (fun _ => by simp [hSlot])
            exact Or.inr ⟨fun _ => by simp only [hSlot, ↓reduceIte, StateT.run_bind, StateT.run_pure,
                StateT.run_monadLift, monadLift_self, StateT.run_set, pure_bind, bind_assoc],
              fun _ x hx => by
                simp only [hSlot, ↓reduceIte, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
                  monadLift_self, StateT.run_set, pure_bind, bind_assoc, MonadAttach.mem_support_bind,
                  support_pure, Set.mem_singleton_iff] at hx
                rcases hx with ⟨_, _, _, _, _, _, rfl⟩; exact ⟨u, j, beq_iff_eq.mp hSlot, by simp⟩⟩
        | _ => exact Or.inl (fun _ => rfl))
      A.run (AuthM5G4TraceState.empty S secb) (fun x => obs (secb, x.1, x.2))
  have hPreU : ∀ secb : Bool,
      𝒟[sampleScalar32 >>= fun uSk =>
        (simulateQ (liftI (pqxdhAuthM5G4TracePreImpl uIdx bIdx (some uSk) none S P)) A.run).run
          (AuthM5G4TraceState.empty S secb) >>= fun x => obs (secb, x.1, x.2)] =
      𝒟[(simulateQ (liftI (pqxdhAuthM5G4TracePreImpl uIdx bIdx none none S P)) A.run).run
          (AuthM5G4TraceState.empty S secb) >>= fun x => obs (secb, x.1, x.2)] := fun secb =>
    evalDist_simulateQ_preSample_slot_eq sampleScalar32 (hasFiredM5Prin S uIdx)
      (pqxdhAuthM5G4TracePreImpl uIdx bIdx none none S P)
      (fun uSk => pqxdhAuthM5G4TracePreImpl uIdx bIdx (some uSk) none S P)
      (fun q s hF => ⟨fun _ => by
        cases q with
        | initPrin u =>
          unfold pqxdhAuthM5G4TracePreImpl authM5G4TracePreStep fgPreAuthInitPrin1Key
          simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, pure_bind, Bool.true_and]
          by_cases hSlot : (u.val == uIdx) = true
          · unfold hasFiredM5Prin at hF; rw [← beq_iff_eq.mp hSlot] at hF; simp [hF]
          · cases s.mst.hyb.base.principals.any (fun (idx, _) => idx == u.val) <;> simp [hSlot]
        | _ => rfl,
        fun x hx => (authM5G4TracePreStep_preserves_hasFired uIdx bIdx none none P q s x hx).2 uIdx hF⟩)
      (fun q s _ => by
        cases q with
        | initPrin u =>
          unfold pqxdhAuthM5G4TracePreImpl authM5G4TracePreStep fgPreAuthInitPrin1Key
          simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, pure_bind, Bool.true_and]
          cases s.mst.hyb.base.principals.any (fun (idx, _) => idx == u.val); swap; · exact Or.inl (fun _ => rfl)
          simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hSlot : (u.val == uIdx) = true; swap; · exact Or.inl (fun _ => by simp [hSlot])
          exact Or.inr ⟨fun _ => by simp only [hSlot, ↓reduceIte, StateT.run_bind, StateT.run_pure,
              StateT.run_monadLift, monadLift_self, StateT.run_set, pure_bind, bind_assoc],
            fun _ x hx => by
              simp only [hSlot, ↓reduceIte, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
                monadLift_self, StateT.run_set, pure_bind, support_pure, Set.mem_singleton_iff] at hx
              subst hx; unfold hasFiredM5Prin; simp [beq_iff_eq.mp hSlot]⟩
        | _ => exact Or.inl (fun _ => rfl))
      A.run (AuthM5G4TraceState.empty S secb) (fun x => obs (secb, x.1, x.2))
  rw [OracleComp.evalDist_bind_congr_of_support sampleScalar32 _ _
      (fun _ _ => OracleComp.evalDist_bind_bind_swap sampleScalar32 ($ᵗ Bool) _),
    OracleComp.evalDist_bind_bind_swap sampleScalar32 ($ᵗ Bool)]
  unfold runAuthM5G4Trace; simp only [bind_assoc, pure_bind]
  refine OracleComp.evalDist_bind_congr_of_support ($ᵗ Bool) _ _ (fun secb _ => ?_)
  rw [OracleComp.evalDist_bind_congr_of_support sampleScalar32 _ _ (fun uSk _ => hPreV (some uSk) secb),
    hPreU secb, show pqxdhAuthM5G4TracePreImpl uIdx bIdx none none S P = pqxdhAuthM5G4TraceImpl S P from
      funext fun q => congrArg StateT.mk (funext fun tr => authM5G4TracePreStep_none_none uIdx bIdx S P q tr)]

/-! ## Shallow one-key `GapDhWithSign` simulator for `.g4_fn` (`fgAuth1KeyGapDhRecvAdv`) -/

/-- Simulator state for `fgAuth1KeyGapDhRecvAdv` (Case A on `.g4_fn`, `checkAuth = false`). -/
structure FgAuthM5RecvSimState (S : Setup) where
  sim           : FgAuthSimState S
  idealSessions : List (IdealAuthSession S) := []
  sendRecs      : List (Nat × Bytes) := []
  sigBudget     : ℕ

@[expose] def FgAuthM5RecvSimState.empty (S : Setup) (secb : Bool) : FgAuthM5RecvSimState S :=
  { sim := FgAuthSimState.empty S secb, sigBudget := min S.N_spk_tot S.N_recv }

/-- `GdhSimSpec` non-ideal/ideal `.g4_fn` `send` step (zero `fgPatch`/`fgRootPatch` calls on ideal
sends; records `(u.val, bundle.spkB)` in `sendRecs` on non-ideal sends before `spqrInitSend`). -/
@[expose] def fgAuthM5RecvSendGdh (S : Setup) (maxLen : ℕ)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (st : FgAuthM5RecvSimState S) :
    OracleComp GdhSimSpec (AuthResponse × FgAuthM5RecvSimState S) := do
  let base := st.sim.base
  if m0.length != m1.length then return (.noneResp, st)
  if base.usedSendSessions.contains sid then return (.noneResp, st)
  let some (_, uEntry) := base.principals.find? (fun (idx, _) => idx == u.val)
    | return (.noneResp, st)
  let peerPrincipal? ← FgGapDh.embedPrim (spec := gapDhOracleSpec)
    (FgGapDh.findHonestPrincipalPrim S base.principals bundle.ikB)
  let isFreshPeer : Bool := match peerPrincipal? with
    | some (_, pEntry) => !pEntry.corrupted
    | none             => false
  if !isFreshPeer && m0 != m1 then return (.noneResp, st)
  let koskOk ← FgGapDh.embedPrim (spec := gapDhOracleSpec)
    (FgGapDh.koskBundleOkPrim S base.principals base.spkBundles base.opkEntries
      st.sim.advKeyPows bundle)
  if !koskOk then return (.noneResp, st)
  let ekASk ← unifGdh sampleScalar32
  let kemCoins ← unifGdh sampleCoins32
  let ephASk ← unifGdh sampleScalar32
  let spqrCoins ← unifGdh sampleCoins32
  let sigPkB ← FgGapDh.embedPrim (spec := gapDhOracleSpec)
    (FgGapDh.resolveSigPkPrim S base.principals bundle.ikB)
  let v1 ← primGdhQ (.sigVerify sigPkB (encodeEC bundle.spkB) bundle.spkSig)
  let v2 ← primGdhQ (.sigVerify sigPkB (encodeKEM bundle.pqspkB) bundle.pqspkSig)
  if !(v1 && v2) then return (.noneResp, st)
  let some (ss, kemCt) ← primGdhQ (.kemEncaps bundle.pqspkB kemCoins)
    | return (.noneResp, st)
  let ekAPk ← primGdhQ (.x25519Base ekASk)
  let ephAPk ← primGdhQ (.x25519Base ephASk)
  let (spkHon, _opkHon, pqspkHon) ← FgGapDh.embedPrim (spec := gapDhOracleSpec)
    (AuthSubHops1to3.checkBundleProvenanceExactPrim S base.principals base.spkBundles
      base.opkEntries bundle)
  let spkHonIdeal ← FgGapDh.embedPrim (spec := gapDhOracleSpec)
    (AuthSubHops1to3.checkBundleSpkHonIdealPrim S base.principals base.spkBundles bundle)
  let isIdealSend : Bool := isFreshPeer || (peerPrincipal?.isSome && spkHonIdeal && pqspkHon)
  let msgPlain := if isFreshPeer then (if base.secb then m1 else m0) else m0
  if isIdealSend then
    let drKey ← unifGdh sampleDRKey96
    let rk1 ← unifGdh sampleBytes32
    let ck1_0 ← unifGdh sampleBytes32
    let mkSeed ← unifGdh sampleBytes32
    let ck1_1 ← unifGdh sampleBytes32
    let some (_pqrStA, spqrSalt?, pqRatchetMsg) ← primGdhQ (.spqrInitSend drKey.pqrKey spqrCoins)
      | return (.noneResp, st)
    let deriveMessageKeys ← unifGdh sampleMessageKeys80
    let ad := firstMsgAD uEntry.ikAPk bundle.ikB ephAPk pqRatchetMsg
    let aeadCt ← primGdhQ (.aeadEnc deriveMessageKeys ad msgPlain)
    let hdr : HandshakeHdr := {
      ikAPk := uEntry.ikAPk, ekAPk := ekAPk, spkId := bundle.spkId
      opkId? := bundle.opkB?.map Prod.fst, pqspkId := bundle.pqspkId, kemCt := kemCt }
    let wireMsg : PreKeyMsg := {
      hdr := hdr, ephAPk := ephAPk, pqRatchetMsg := pqRatchetMsg, aeadCt := aeadCt }
    let sessEntry : AuthInitiatorEntry S := {
      sid := sid, peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB
      peerOpkPk? := bundle.opkB?.map Prod.snd, peerPqspkPk := bundle.pqspkB
      spkHonest := spkHon, opkHonest := false, pqspkHonest := pqspkHon
      ekASk := ekASk, ephASk := ephASk, fresh := isFreshPeer
      challenged := isFreshPeer && (m0 != m1) }
    let idealEntry : IdealAuthSession S := {
      sid := sid, ikAPk := uEntry.ikAPk, peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB
      peerOpkPk? := bundle.opkB?.map Prod.snd, ekAPk := ekAPk, peerPqspkPk := bundle.pqspkB
      kemCt := kemCt, ephAPk := ephAPk, spqrSalt? := spqrSalt?, pqRatchetMsg := pqRatchetMsg
      ad := ad, aeadCt := aeadCt, msgPlain := msgPlain, drKey := drKey, rk1 := rk1, ck1_0 := ck1_0
      mkSeed := mkSeed, ck1_1 := ck1_1, deriveMessageKeys := deriveMessageKeys }
    let base' : AuthState S := { base with
      sessions := sessEntry :: base.sessions
      usedSendSessions := sid :: base.usedSendSessions }
    let st' : FgAuthM5RecvSimState S :=
      { st with sim := { st.sim with base := base' }, idealSessions := idealEntry :: st.idealSessions }
    if peerPrincipal?.isSome then
      return (.sendFreshResp wireMsg, st')
    else
      return (.sendUnfreshResp drKey rk1 ck1_1 wireMsg, st')
  else
    let sendRecs' := (u.val, bundle.spkB) :: st.sendRecs
    let spkSk ← FgGapDh.embedPrim (spec := gapDhOracleSpec)
      (lookupSpkSkPrim S base.spkBundles st.sim.advKeyPows bundle.spkB)
    let pos1 ← computeTwoSideOrPairPos uEntry.secIKA0 spkSk uEntry.ikAPk bundle.spkB
    let pos2 ← computeTwoSideOrPairPos ekASk [] ekAPk bundle.ikB
    let pos3 ← computeTwoSideOrPairPos ekASk [] ekAPk bundle.spkB
    let pos4? ← computeOptPos ekASk ekAPk (bundle.opkB?.map (fun (_, opkPk) => ([], opkPk)))
    let (drKey, fgL') ← fgPatch maxLen pos1 pos2 pos3 pos4? ss st.sim.fgL
    let dhRatchet ← primGdhQ (.x25519 ephASk bundle.spkB)
    let posRatchet ← mkSecretPos dhRatchet
    let ((rk1, ck1_0), fgRootL') ← fgRootPatch maxLen drKey.rootKey posRatchet st.sim.fgRootL
    let mkSeed ← primGdhQ (.chainKdfSeed ck1_0)
    let ck1_1 ← primGdhQ (.chainKdfNext ck1_0)
    let some (_pqrStA, spqrSalt?, pqRatchetMsg) ← primGdhQ (.spqrInitSend drKey.pqrKey spqrCoins)
      | return (.noneResp,
          { st with sim := { st.sim with fgL := fgL', fgRootL := fgRootL' }, sendRecs := sendRecs' })
    let deriveMessageKeys ← primGdhQ (.deriveMsgKeys mkSeed spqrSalt?)
    let ad := firstMsgAD uEntry.ikAPk bundle.ikB ephAPk pqRatchetMsg
    let aeadCt ← primGdhQ (.aeadEnc deriveMessageKeys ad msgPlain)
    let hdr : HandshakeHdr := {
      ikAPk := uEntry.ikAPk, ekAPk := ekAPk, spkId := bundle.spkId
      opkId? := bundle.opkB?.map Prod.fst, pqspkId := bundle.pqspkId, kemCt := kemCt }
    let wireMsg : PreKeyMsg := {
      hdr := hdr, ephAPk := ephAPk, pqRatchetMsg := pqRatchetMsg, aeadCt := aeadCt }
    let sessEntry : AuthInitiatorEntry S := {
      sid := sid, peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB
      peerOpkPk? := bundle.opkB?.map Prod.snd, peerPqspkPk := bundle.pqspkB
      spkHonest := spkHon, opkHonest := false, pqspkHonest := pqspkHon
      ekASk := ekASk, ephASk := ephASk, fresh := isFreshPeer
      challenged := isFreshPeer && (m0 != m1) }
    let base' : AuthState S := { base with
      sessions := sessEntry :: base.sessions
      usedSendSessions := sid :: base.usedSendSessions }
    let st' : FgAuthM5RecvSimState S :=
      { st with
        sim := { st.sim with base := base', fgL := fgL', fgRootL := fgRootL' }
        sendRecs := sendRecs' }
    if peerPrincipal?.isSome then
      return (.sendFreshResp wireMsg, st')
    else
      return (.sendUnfreshResp drKey rk1 ck1_1 wireMsg, st')

/-- Non-ideal `.g4_fn` decryption finish for `recvOPK`/`recvNoOPK` in `GdhSimSpec` (factored out
of `do`-notation to avoid Lean 4 nested-`match` elaboration quirks). -/
@[expose] def fgAuthM5RecvFinishNonIdealGdh (S : Setup)
    (msg : PreKeyMsg) (ad : Bytes) (updBase : AuthState S → AuthState S)
    (dk : DRKey) (rk1 ck1_0 : Bytes)
    (senderPrincipal? : Option (Nat × PrincipalEntry))
    (stP : FgAuthM5RecvSimState S) :
    OracleComp GdhSimSpec (AuthResponse × FgAuthM5RecvSimState S) :=
  primGdhQ (.chainKdfSeed ck1_0) >>= fun (mkSeed : Bytes) =>
  primGdhQ (.chainKdfNext ck1_0) >>= fun (ck1_1 : Bytes) =>
  primGdhQ (.spqrInitRecv dk.pqrKey msg.pqRatchetMsg) >>= fun (spqr? : Option (Bytes × Option Bytes)) =>
  match spqr? with
  | none => pure (.noneResp, stP)
  | some (_, spqrSalt?) =>
    primGdhQ (.deriveMsgKeys mkSeed spqrSalt?) >>= fun (mk : MessageKeys) =>
    primGdhQ (.aeadDec mk ad msg.aeadCt) >>= fun (pt? : Option Bytes) =>
    match pt? with
    | none => pure (.noneResp, stP)
    | some pt =>
      let st' : FgAuthM5RecvSimState S :=
        { stP with sim := { stP.sim with base := updBase stP.sim.base } }
      match senderPrincipal? with
      | some _ => pure (.recvHonestResp, st')
      | none   => pure (.recvUnfreshResp dk rk1 ck1_1 pt, st')

/-- Shared `.g4_fn` finish for `recvOPK`/`recvNoOPK` in `GdhSimSpec`. -/
@[expose] def fgAuthM5RecvFinishGdh (S : Setup) (maxLen : ℕ)
    (msg : PreKeyMsg) (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (opkPk? : Option Bytes) (ss : Bytes) (pos4? : Option FgPoS)
    (updBase : AuthState S → AuthState S)
    (st : FgAuthM5RecvSimState S) :
    OracleComp GdhSimSpec (AuthResponse × FgAuthM5RecvSimState S) := do
  let matchedSess? ← FgGapDh.embedPrim (spec := gapDhOracleSpec)
    (FgGapDh.findMPrim
      (AuthSubHops1to3.matchIdealAuthHandshakePrim kEntry.ikAPk bEntry.spkPk opkPk? bEntry.pqspkPk
        msg.hdr)
      (st.idealSessions.take S.N_send_tot))
  let ad := firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg
  match matchedSess? with
  | some s =>
    let pEph1 ← primGdhQ (.pow8 msg.ephAPk)
    let pEph2 ← primGdhQ (.pow8 s.ephAPk)
    if pEph1 != pEph2 then
      return (.noneResp, st)
    else
      let spqr? ← primGdhQ (.spqrInitRecv s.drKey.pqrKey msg.pqRatchetMsg)
      match spqr? with
      | none => return (.noneResp, st)
      | some (_, spqrSalt?) =>
        if sameSaltKey spqrSalt? s.spqrSalt? && ad == s.ad && msg.aeadCt == s.aeadCt then
          let senderPrincipal? ← FgGapDh.embedPrim (spec := gapDhOracleSpec)
            (FgGapDh.findHonestPrincipalPrim S st.sim.base.principals msg.hdr.ikAPk)
          let st' := { st with sim := { st.sim with base := updBase st.sim.base } }
          match senderPrincipal? with
          | some _ => return (.recvHonestResp, st')
          | none   => return (.recvUnfreshResp s.drKey s.rk1 s.ck1_1 s.msgPlain, st')
        else
          return (.noneResp, st)
  | none =>
    let pos1 ← computeTwoSideOrPairPos [] bEntry.spkSk msg.hdr.ikAPk bEntry.spkPk
    let pos2 ← computeTwoSideOrPairPos [] kEntry.secIKA0 msg.hdr.ekAPk kEntry.ikAPk
    let pos3 ← computeTwoSideOrPairPos [] bEntry.spkSk msg.hdr.ekAPk bEntry.spkPk
    let dkL ← fgPatch maxLen pos1 pos2 pos3 pos4? ss st.sim.fgL
    let posRatchet ← computeTwoSideOrPairPos [] bEntry.spkSk msg.ephAPk bEntry.spkPk
    let rkOut ← fgRootPatch maxLen dkL.1.rootKey posRatchet st.sim.fgRootL
    let stP : FgAuthM5RecvSimState S :=
      { st with sim := { st.sim with fgL := dkL.2, fgRootL := rkOut.2 } }
    let senderPrincipal? ← FgGapDh.embedPrim (spec := gapDhOracleSpec)
      (FgGapDh.findHonestPrincipalPrim S st.sim.base.principals msg.hdr.ikAPk)
    let isUncorr : Bool := match senderPrincipal? with
      | some (_, sEntry) => !sEntry.corrupted
      | none             => false
    if isUncorr then
      return (.noneResp, stP)
    else
      fgAuthM5RecvFinishNonIdealGdh S msg ad updBase dkL.1 rkOut.1.1 rkOut.1.2 senderPrincipal? stP

@[expose] def fgAuthM5RecvOPKGdh (S : Setup) (maxLen : ℕ)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (msg : PreKeyMsg)
    (st : FgAuthM5RecvSimState S) :
    OracleComp GdhSimSpec (AuthResponse × FgAuthM5RecvSimState S) := do
  let base := st.sim.base
  if !(msg.hdr.spkId == UInt32.ofNat j.val &&
       msg.hdr.pqspkId == UInt32.ofNat j.val &&
       msg.hdr.opkId? == some (UInt32.ofNat o.val) &&
       msg.hdr.ikAPk.length == 32 &&
       msg.hdr.ekAPk.length == 32 &&
       msg.ephAPk.length == 32) then
    return (.noneResp, st)
  if base.usedRecvOPK.contains (k.val, j.val, o.val) then return (.noneResp, st)
  let senderOk ← FgGapDh.embedPrim (spec := gapDhOracleSpec)
    (FgGapDh.koskSenderOkPrim S base.principals st.sim.advKeyPows msg.hdr.ikAPk)
  if !senderOk then return (.noneResp, st)
  let some (_, kEntry) := base.principals.find? (fun (idx, _) => idx == k.val)
    | return (.noneResp, st)
  let some (_, bEntry) := base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val))
    | return (.noneResp, st)
  let some (_, oEntry) := base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val))
    | return (.noneResp, st)
  if oEntry.consumed then return (.noneResp, st)
  let (replayOk, usedTriples') :=
    checkAndMarkKyberBaseKeySeen base.seenKyberBaseKeys k.val msg.hdr.pqspkId msg.hdr.spkId
      msg.hdr.ekAPk
  let canon ← primGdhQ (.isCanonical msg.hdr.ekAPk)
  let canonEph ← primGdhQ (.isCanonical msg.ephAPk)
  if !replayOk || !canon || !canonEph then return (.noneResp, st)
  let some ss ← primGdhQ (.kemDecaps bEntry.pqspkSk msg.hdr.kemCt)
    | return (.noneResp, st)
  let pos4 ← computeTwoSideOrPairPos [] oEntry.opkSk msg.hdr.ekAPk oEntry.opkPk
  let opks' := base.opkEntries.map (fun (idx, e) =>
    if idx == (k.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e))
  fgAuthM5RecvFinishGdh S maxLen msg kEntry bEntry (some oEntry.opkPk) ss (some pos4)
    (fun b => { b with
      opkEntries := opks', usedRecvOPK := (k.val, j.val, o.val) :: b.usedRecvOPK
      seenKyberBaseKeys := usedTriples' }) st

@[expose] def fgAuthM5RecvNoOPKGdh (S : Setup) (maxLen : ℕ)
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (msg : PreKeyMsg)
    (st : FgAuthM5RecvSimState S) :
    OracleComp GdhSimSpec (AuthResponse × FgAuthM5RecvSimState S) := do
  let base := st.sim.base
  if !(msg.hdr.spkId == UInt32.ofNat j.val &&
       msg.hdr.pqspkId == UInt32.ofNat j.val &&
       msg.hdr.opkId? == none &&
       msg.hdr.ikAPk.length == 32 &&
       msg.hdr.ekAPk.length == 32 &&
       msg.ephAPk.length == 32) then
    return (.noneResp, st)
  if base.usedRecvNoOPK.contains (k.val, j.val, l.val) then return (.noneResp, st)
  let senderOk ← FgGapDh.embedPrim (spec := gapDhOracleSpec)
    (FgGapDh.koskSenderOkPrim S base.principals st.sim.advKeyPows msg.hdr.ikAPk)
  if !senderOk then return (.noneResp, st)
  let some (_, kEntry) := base.principals.find? (fun (idx, _) => idx == k.val)
    | return (.noneResp, st)
  let some (_, bEntry) := base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val))
    | return (.noneResp, st)
  let (replayOk, usedTriples') :=
    checkAndMarkKyberBaseKeySeen base.seenKyberBaseKeys k.val msg.hdr.pqspkId msg.hdr.spkId
      msg.hdr.ekAPk
  let canon ← primGdhQ (.isCanonical msg.hdr.ekAPk)
  let canonEph ← primGdhQ (.isCanonical msg.ephAPk)
  if !replayOk || !canon || !canonEph then return (.noneResp, st)
  let some ss ← primGdhQ (.kemDecaps bEntry.pqspkSk msg.hdr.kemCt)
    | return (.noneResp, st)
  fgAuthM5RecvFinishGdh S maxLen msg kEntry bEntry none ss none
    (fun b => { b with
      usedRecvNoOPK := (k.val, j.val, l.val) :: b.usedRecvNoOPK
      seenKyberBaseKeys := usedTriples' }) st

@[expose] def fgAuthM5RecvStep (uIdx bIdx : ℕ) (S : Setup) (maxLen : ℕ) (U V : Bytes)
    (q : AuthQuery S) (st : FgAuthM5RecvSimState S) :
    OracleComp GdhSignSimSpec (AuthResponse × FgAuthM5RecvSimState S) :=
  match q with
  | .initPrin u => do
    let (resp, st1) ← fgAuthInitPrin1KeyGdh true uIdx U u ⟨st.sim, st.sigBudget⟩
    return (resp, { st with sim := st1.sim, sigBudget := st1.sigBudget })
  | .genSPK u j => do
    let (resp, st1) ← fgAuthGenSPK1KeyGdh true uIdx true uIdx bIdx S maxLen U V u j
      ⟨st.sim, st.sigBudget⟩
    return (resp, { st with sim := st1.sim, sigBudget := st1.sigBudget })
  | .sendOPK u i bundle m0 m1 =>
    if bundle.opkB?.isNone then pure (.noneResp, st)
    else liftGdhToSign (fgAuthM5RecvSendGdh S maxLen (.sendOPK u i) u bundle m0 m1 st)
  | .sendNoOPK u i bundle m0 m1 =>
    if bundle.opkB?.isSome then pure (.noneResp, st)
    else liftGdhToSign (fgAuthM5RecvSendGdh S maxLen (.sendNoOPK u i) u bundle m0 m1 st)
  | .recvOPK k j o msg =>
    let rRec : AuthRespRecord :=
      { bKey := (k.val, j.val), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk }
    let respRecs' :=
      if msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32 then
        rRec :: st.sim.respRecs
      else st.sim.respRecs
    liftGdhToSign (fgAuthM5RecvOPKGdh S maxLen k j o msg
      { st with sim := { st.sim with respRecs := respRecs' } })
  | .recvNoOPK k j l msg =>
    let rRec : AuthRespRecord :=
      { bKey := (k.val, j.val), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk }
    let respRecs' :=
      if msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32 then
        rRec :: st.sim.respRecs
      else st.sim.respRecs
    liftGdhToSign (fgAuthM5RecvNoOPKGdh S maxLen k j l msg
      { st with sim := { st.sim with respRecs := respRecs' } })
  | q_other => do
    let (resp, sim') ← liftGdhToSign (fgAuthStep true uIdx bIdx S maxLen U V q_other st.sim)
    return (resp, { st with sim := sim' })

@[expose] def fgAuthM5RecvStepHalt (uIdx bIdx : ℕ) (S : Setup) (maxLen : ℕ) (U V : Bytes)
    (q : AuthQuery S) (st : FgAuthM5RecvSimState S) :
    OracleComp GdhSignSimSpec (AuthResponse × FgAuthM5RecvSimState S) :=
  if isTargetPrinCorrupted uIdx st.sim then
    return (.noneResp, st)
  else
    fgAuthM5RecvStep uIdx bIdx S maxLen U V q st

@[expose] def initSendRecDh1CandWithPowsGdh
    (principals : List (Nat × PrincipalEntry))
    (spkPows advKeyPows : List (Bytes × Bytes))
    (rec : Nat × Bytes) : OracleComp GdhSimSpec Bytes := do
  let wSpk ← primGdhQ (.pow8 rec.2)
  let spkSk := lookupAuthSpkSkFromPows spkPows advKeyPows wSpk
  let ikAPk := lookupSenderIkPk principals rec.1
  primGdhQ (.x25519 spkSk ikAPk)

/-- 4-clause CDH extractor for `fgAuth1KeyGapDhRecvAdv`: checks `advKeyPows` modulo `pow8` first
(0 DDH queries, 2 prim queries), then `advRoLog`, `sendRecs`, and `respRecs`. -/
@[expose] def extractCdhFromAuthM5Recv (S : Setup) (maxLen : ℕ) (U V : Bytes)
    (st : FgAuthM5RecvSimState S) : OracleComp GdhSimSpec Bytes := do
  let powU ← primGdhQ (.pow8 U)
  match (st.sim.advKeyPows.take maxLen).find? (fun (_, wPk) => wPk == powU) with
  | some (sk, _) => primGdhQ (.x25519 sk V)
  | none =>
    match ← findMGdh (fun z => ddhGdhQ U V z)
        ((st.sim.advRoLog.take maxLen).map FgGapDh.extractDh1) with
    | some z => return z
    | none =>
      let spkPows ← spkPowsGdh (st.sim.base.spkBundles.take S.N_dh)
      match ← findMapMGdh
          (initSendRecDh1CandWithPowsGdh st.sim.base.principals spkPows st.sim.advKeyPows) U V
          (st.sendRecs.take S.N_dh) with
      | some z => return z
      | none =>
        match ← findMapMGdh (respAuthDh1CandGdh S st.sim.base.spkBundles) U V
            (st.sim.respRecs.take S.N_sess_tot) with
        | some z => return z
        | none   => return List.replicate 32 0

@[expose] def fgAuthM5RecvGapDhRunAt (uIdx bIdx : ℕ) (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (U V : Bytes) : OracleComp GdhSignSimSpec Bytes := do
  let secb ← unifGdhSign ($ᵗ Bool)
  let initSt := FgAuthM5RecvSimState.empty S secb
  let (_, finalSt) ← runWithGdhSignStep
    (fgAuthM5RecvStepHalt uIdx bIdx S b.q_total U V) A.1.run initSt
  liftGdhToSign (extractCdhFromAuthM5Recv S b.q_total U V finalSt)

@[expose] def fgAuth1KeyGapDhRecvAdvAt (uIdx bIdx : ℕ) (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) : GapDhWithSignAdv where
  run U V := fgAuthM5RecvGapDhRunAt uIdx bIdx S b A U V
  q_ddh  := authGdhQueryBudget S b
  q_sig  := 2 * min S.N_spk_tot S.N_recv
  q_prim := gdhPrimQueryBudget S b

/-- Case-A (`DH1`-only) one-key `Auth` `GapDhWithSign` mixture reduction on `.g4_fn`. -/
@[expose] def fgAuth1KeyGapDhRecvAdv (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) : GapDhWithSignAdv where
  run U V := do
    let (uIdx, bIdx) ← unifGdhSign (sampleIndexRange2 S.N_id S.N_spk_tot)
    fgAuthM5RecvGapDhRunAt uIdx bIdx S b A U V
  q_ddh  := authGdhQueryBudget S b
  q_sig  := 2 * min S.N_spk_tot S.N_recv
  q_prim := gdhPrimQueryBudget S b

/-! ## Signing query bound and 2D index decomposition for `fgAuth1KeyGapDhRecvAdv` -/

private theorem mem_support_of_liftGdhToSign {α : Type} (c : OracleComp GdhSimSpec α) {y : α}
    (hy : y ∈ support (liftGdhToSign c)) : y ∈ support c := by
  induction c using OracleComp.inductionOn with
  | pure _ => exact hy
  | query_bind q _ ih =>
    cases q <;> (
      simp only [liftGdhToSign, OracleComp.construct_query_bind, MonadAttach.mem_support_bind] at hy ⊢
      rcases hy with ⟨u, _, hy'⟩; exact ⟨u, by simp, ih u hy'⟩)

private theorem fgAuthM5RecvSendGdh_sigBudget (S : Setup) (maxLen : ℕ)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (st : FgAuthM5RecvSimState S) (x : AuthResponse × FgAuthM5RecvSimState S)
    (hx : x ∈ support (fgAuthM5RecvSendGdh S maxLen sid u bundle m0 m1 st)) :
    x.2.sigBudget = st.sigBudget := by
  have hIf2 : ∀ {α : Type} (c : Bool) (t e : OracleComp GdhSimSpec α) (y : α),
      y ∈ support (if c then t else e) → y ∈ support t ∨ y ∈ support e :=
    fun c _ _ _ hy => by cases c <;> simp_all
  unfold fgAuthM5RecvSendGdh at hx; dsimp only at hx
  all_goals repeat first
    | (simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl)
    | (rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, hx⟩)
    | (rcases hIf2 _ _ _ _ hx with hx | hx)
    | (split at hx)

private theorem m5SigQb_step (uIdx bIdx : ℕ) (S : Setup) (maxLen : ℕ) (U V : Bytes)
    (q : AuthQuery S) (st : FgAuthM5RecvSimState S) :
    ∃ k ≤ st.sigBudget,
      IsQueryBoundP (fgAuthM5RecvStepHalt uIdx bIdx S maxLen U V q st)
        (fun q => isSigChalQuery q = true) (2 * k) ∧
      ∀ x ∈ support (fgAuthM5RecvStepHalt uIdx bIdx S maxLen U V q st),
        x.2.sigBudget ≤ st.sigBudget - k := by
  let SigOk (m : OracleComp GdhSignSimSpec (AuthResponse × FgAuthM5RecvSimState S)) : Prop :=
    ∃ k ≤ st.sigBudget, IsQueryBoundP m (fun q => isSigChalQuery q = true) (2 * k) ∧
      ∀ x ∈ support m, x.2.sigBudget ≤ st.sigBudget - k
  change SigOk _
  have hPure : ∀ r : AuthResponse, SigOk (pure (r, st)) := fun _ =>
    ⟨0, Nat.zero_le _, isQueryBoundP_pure _ _ 0, fun x hx => by simp at hx; subst hx; dsimp only; omega⟩
  have hLift : ∀ m, (∀ x ∈ support m, x.2.sigBudget = st.sigBudget) → SigOk (liftGdhToSign m) := fun m hm =>
    ⟨0, Nat.zero_le _, isQueryBoundP_liftGdhToSign_sig m 0, fun x hx => by
      rw [hm x (mem_support_of_liftGdhToSign m hx)]; omega⟩
  have hFrom1Key : ∀ {m : OracleComp GdhSignSimSpec (AuthResponse × FgAuth1KeySimState S)},
      (∃ k ≤ st.sigBudget, IsQueryBoundP m (fun q => isSigChalQuery q = true) (2 * k) ∧
        ∀ y ∈ support m, y.2.sigBudget ≤ st.sigBudget - k) →
      SigOk (m >>= fun p => pure (p.1, { st with sim := p.2.sim, sigBudget := p.2.sigBudget })) :=
    fun ⟨k, hk, hQb, hSup⟩ =>
      ⟨k, hk, (isQueryBoundP_bind hQb (fun _ _ => isQueryBoundP_pure _ _ 0)).mono (by omega), fun x hx => by
        simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
        rcases hx with ⟨y, hy, rfl⟩; exact hSup y hy⟩
  unfold fgAuthM5RecvStepHalt
  cases isTargetPrinCorrupted uIdx st.sim; swap; · simp only [↓reduceIte]; exact hPure .noneResp
  simp only [Bool.false_eq_true, ↓reduceIte]; unfold fgAuthM5RecvStep
  cases q with
  | initPrin u => exact hFrom1Key (authSigBudgetStepInv_fgAuthInitPrin1KeyGdh true uIdx U u ⟨st.sim, st.sigBudget⟩)
  | genSPK u j =>
    exact hFrom1Key (authSigBudgetStepInv_fgAuthGenSPK1KeyGdh true uIdx true uIdx bIdx S maxLen U V u j
      ⟨st.sim, st.sigBudget⟩)
  | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
    dsimp only; split; · exact hPure .noneResp
    exact hLift _ (fgAuthM5RecvSendGdh_sigBudget S maxLen _ u bundle m0 m1 st)
  | recvOPK k j o msg | recvNoOPK k j l msg =>
    refine hLift _ fun x hx => ?_
    let stR : FgAuthM5RecvSimState S :=
      { st with sim := { st.sim with respRecs :=
          if msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32 then
            { bKey := (k.val, j.val), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk } :: st.sim.respRecs
          else st.sim.respRecs } }
    change x.2.sigBudget = stR.sigBudget
    first
    | (change x ∈ support (fgAuthM5RecvOPKGdh S maxLen k j o msg stR) at hx; unfold fgAuthM5RecvOPKGdh at hx)
    | (change x ∈ support (fgAuthM5RecvNoOPKGdh S maxLen k j l msg stR) at hx; unfold fgAuthM5RecvNoOPKGdh at hx)
    clear_value stR
    unfold fgAuthM5RecvFinishGdh fgAuthM5RecvFinishNonIdealGdh at hx
    dsimp only at hx
    all_goals repeat first
      | (simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl)
      | (rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, hx⟩)
      | (split at hx)
  | corruptIK _ | genOPK _ _ _ | roQuery _ | roRootQuery _ _ | revealDhSecrets | registerKey _ =>
    exact ⟨0, Nat.zero_le _, (isQueryBoundP_bind (isQueryBoundP_liftGdhToSign_sig _ 0)
        (fun _ _ => isQueryBoundP_pure _ _ 0)).mono (by omega), fun x hx => by
      simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
      rcases hx with ⟨_, _, rfl⟩; dsimp only; omega⟩

theorem isQueryBoundP_fgAuth1KeyGapDhRecvAdv_sig (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (U V : Bytes) :
    IsQueryBoundP ((fgAuth1KeyGapDhRecvAdv S b A).run U V)
      (fun q => isSigChalQuery q = true) (2 * min S.N_spk_tot S.N_recv) := by
  have hRun : ∀ uIdx bIdx {α : Type} (oa : OracleComp (unifSpec + authSpec S) α)
      (st : FgAuthM5RecvSimState S),
      IsQueryBoundP (runWithGdhSignStep (fgAuthM5RecvStepHalt uIdx bIdx S b.q_total U V) oa st)
        (fun q => isSigChalQuery q = true) (2 * st.sigBudget) := by
    intro uIdx bIdx α oa
    induction oa using OracleComp.inductionOn with
    | pure _ => intro _; exact isQueryBoundP_pure _ _ _
    | query_bind q k ih =>
      intro st; rcases q with uq | gq
      · exact (isQueryBoundP_bind (isQueryBoundP_unifGdhSign_sig ($ᵗ Fin (uq + 1)) 0)
          (fun u _ => (ih u st : IsQueryBoundP _ _ (2 * st.sigBudget)))).mono (by omega)
      · rcases m5SigQb_step uIdx bIdx S b.q_total U V gq st with ⟨c, hc, hStep, hSup⟩
        exact (isQueryBoundP_bind hStep fun x hx =>
          (ih x.1 x.2).mono (show 2 * x.2.sigBudget ≤ 2 * (st.sigBudget - c) by have := hSup x hx; omega)).mono (by omega)
  unfold fgAuth1KeyGapDhRecvAdv fgAuthM5RecvGapDhRunAt
  refine (isQueryBoundP_bind (isQueryBoundP_unifGdhSign_sig (sampleIndexRange2 S.N_id S.N_spk_tot) 0)
    fun p _ => (isQueryBoundP_bind (isQueryBoundP_unifGdhSign_sig ($ᵗ Bool) 0) fun secb _ =>
      (isQueryBoundP_bind (hRun p.1 p.2 A.1.run (FgAuthM5RecvSimState.empty S secb))
        fun _ _ => isQueryBoundP_liftGdhToSign_sig _ 0).mono
        (show 2 * (FgAuthM5RecvSimState.empty S secb).sigBudget + 0 ≤ 2 * min S.N_spk_tot S.N_recv by
          simp [FgAuthM5RecvSimState.empty])).mono
      (show 0 + 2 * min S.N_spk_tot S.N_recv ≤ 2 * min S.N_spk_tot S.N_recv by omega)).mono
    (show 0 + 2 * min S.N_spk_tot S.N_recv ≤ 2 * min S.N_spk_tot S.N_recv by omega)

theorem evalDist_gapDhWithSignExp_fgAuth1KeyGapDhRecvAdv_eq (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (pow8 : Bytes → Bytes)
    (S : Setup) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b) :
    𝒟[gapDhWithSignExp P ddh pow8 (fgAuth1KeyGapDhRecvAdv S b A)] =
    𝒟[sampleIndexRange2 S.N_id S.N_spk_tot >>= fun p =>
        gapDhWithSignExp P ddh pow8 (fgAuth1KeyGapDhRecvAdvAt p.1 p.2 S b A)] := by
  have hStep1 :
      gapDhWithSignExp P ddh pow8 (fgAuth1KeyGapDhRecvAdv S b A) =
      (do
        let u ← sampleScalar32; let v ← sampleScalar32
        let p ← sampleIndexRange2 S.N_id S.N_spk_tot
        let Z ← simulateQ (gapDhWithSignFullImpl P u ddh)
          (fgAuthM5RecvGapDhRunAt p.1 p.2 S b A (P.x25519Base u) (P.x25519Base v))
        return (pow8 Z == pow8 (P.x25519 u (P.x25519Base v)))) := by
    unfold gapDhWithSignExp fgAuth1KeyGapDhRecvAdv
    refine bind_congr fun u => bind_congr fun v => ?_
    change (simulateQ (gapDhWithSignFullImpl P u ddh)
        (unifGdhSign (sampleIndexRange2 S.N_id S.N_spk_tot) >>= _) >>= _) = _
    rw [simulateQ_bind, simulateQ_gapDhWithSignFullImpl_unifGdhSign, bind_assoc]
  rw [hStep1,
    OracleComp.evalDist_bind_congr_of_support sampleScalar32 _ _ (fun _ _ =>
      OracleComp.evalDist_bind_bind_swap sampleScalar32 (sampleIndexRange2 S.N_id S.N_spk_tot) _),
    OracleComp.evalDist_bind_bind_swap sampleScalar32 (sampleIndexRange2 S.N_id S.N_spk_tot)]
  exact OracleComp.evalDist_bind_congr_of_support (sampleIndexRange2 S.N_id S.N_spk_tot) _ _ (fun _ _ => rfl)

theorem sum_gapDhWithSign_fgAuth1KeyGapDhRecvAdv_eq (S : Setup) (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (pow8 : Bytes → Bytes)
    (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b) :
    (∑ u ∈ Finset.range S.N_id, ∑ bIdx ∈ Finset.range S.N_spk_tot,
      GapDhWithSignReal P ddh pow8 (fgAuth1KeyGapDhRecvAdvAt u bIdx S b A)) =
    (S.N_spk_tot : ℝ) * (S.N_id : ℝ) *
      GapDhWithSignReal P ddh pow8 (fgAuth1KeyGapDhRecvAdv S b A) := by
  have hExp := evalDist_gapDhWithSignExp_fgAuth1KeyGapDhRecvAdv_eq P ddh pow8 S b A
  have hDouble := mul_toReal_sampleIndexRange2_bind_eq_double_sum_fg S.N_id S.N_spk_tot
    (fun u bIdx => gapDhWithSignExp P ddh pow8 (fgAuth1KeyGapDhRecvAdvAt u bIdx S b A))
  unfold GapDhWithSignReal GapDhWithSign
  rw [hExp, ← hDouble]; push_cast; ring

/-! ## Pure unfolding of `fgAuthM5RecvStepHalt` and `extractCdhFromAuthM5Recv` -/

@[expose] def pureExtractCdhFromAuthM5Recv (S : Setup) (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (maxLen : ℕ) (U V : Bytes)
    (st : FgAuthM5RecvSimState S) : Bytes :=
  let powU := P.pow8 U
  match (st.sim.advKeyPows.take maxLen).find? (fun (_, wPk) => wPk == powU) with
  | some (sk, _) => P.x25519 sk V
  | none =>
    match ((st.sim.advRoLog.take maxLen).map extractDh1).find? (fun z => ddh U V z) with
    | some z => z
    | none =>
      match ((st.sendRecs.take S.N_dh).map
          (initSendRecDh1Cand S P st.sim.base.principals st.sim.base.spkBundles
            st.sim.advKeyPows)).find? (fun z => ddh U V z) with
      | some z => z
      | none =>
        match ((st.sim.respRecs.take S.N_sess_tot).map
            (respAuthDh1Cand S P st.sim.base.spkBundles)).find? (fun z => ddh U V z) with
        | some z => z
        | none   => List.replicate 32 0

private theorem simulateQ_gapDhFullImpl_initSendRecDh1CandWithPowsGdh (S : Setup) (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool)
    (principals : List (Nat × PrincipalEntry))
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (advKeyPows : List (Bytes × Bytes))
    (rec : Nat × Bytes) :
    simulateQ (gapDhFullImpl P ddh)
      (initSendRecDh1CandWithPowsGdh principals (spkPowsPure P (spkBundles.take S.N_dh))
        advKeyPows rec) =
      pure (initSendRecDh1Cand S P principals spkBundles advKeyPows rec) := by
  unfold initSendRecDh1CandWithPowsGdh initSendRecDh1Cand lookupAuthSpkSkTake
  simp only [simulateQ_bind, simulateQ_gapDhFullImpl_primGdhQ_pow8,
    simulateQ_gapDhFullImpl_primGdhQ_x25519, pure_bind]
  rw [lookupAuthSpkSkFromPows_map_eq P advKeyPows (P.pow8 rec.2) (spkBundles.take S.N_dh)]

@[simp]
theorem simulateQ_gapDhFullImpl_extractCdhFromAuthM5Recv (S : Setup) (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (maxLen : ℕ) (U V : Bytes)
    (st : FgAuthM5RecvSimState S) :
    simulateQ (gapDhFullImpl P ddh) (extractCdhFromAuthM5Recv S maxLen U V st) =
      pure (pureExtractCdhFromAuthM5Recv S P ddh maxLen U V st) := by
  unfold extractCdhFromAuthM5Recv pureExtractCdhFromAuthM5Recv
  rw [fgGapDh_extractDh1_eq, simulateQ_bind, simulateQ_gapDhFullImpl_primGdhQ_pow8, pure_bind]
  dsimp only
  cases (st.sim.advKeyPows.take maxLen).find? (fun (_, wPk) => wPk == P.pow8 U) with
  | some kp => rcases kp with ⟨sk, _⟩; exact simulateQ_gapDhFullImpl_primGdhQ_x25519 P ddh sk V
  | none =>
    dsimp only
    rw [simulateQ_bind, simulateQ_gapDhFullImpl_findMGdh P ddh _ _ (simulateQ_gapDhFullImpl_ddhGdhQ P ddh U V), pure_bind]
    cases ((st.sim.advRoLog.take maxLen).map extractDh1).find? (fun z => ddh U V z) with
    | some _ => dsimp only; exact simulateQ_pure _ _
    | none =>
      dsimp only
      rw [simulateQ_bind, simulateQ_gapDhFullImpl_spkPowsGdh, pure_bind, simulateQ_bind,
        simulateQ_gapDhFullImpl_findMapMGdh P ddh _ _ U V
          (simulateQ_gapDhFullImpl_initSendRecDh1CandWithPowsGdh S P ddh _ _ _), pure_bind]
      cases ((st.sendRecs.take S.N_dh).map
          (initSendRecDh1Cand S P st.sim.base.principals st.sim.base.spkBundles
            st.sim.advKeyPows)).find? (fun z => ddh U V z) with
      | some _ => dsimp only; exact simulateQ_pure _ _
      | none =>
        rw [simulateQ_bind,
          simulateQ_gapDhFullImpl_findMapMGdh P ddh
            (respAuthDh1CandGdh S st.sim.base.spkBundles)
            (respAuthDh1Cand S P st.sim.base.spkBundles)
            U V (fun r => simulateQ_gapDhFullImpl_respAuthCandGdh S P ddh st.sim.base.spkBundles r.bKey r.ikAPk),
          pure_bind]
        cases ((st.sim.respRecs.take S.N_sess_tot).map
            (respAuthDh1Cand S P st.sim.base.spkBundles)).find? (fun z => ddh U V z) <;>
          (dsimp only; exact simulateQ_pure _ _)

private def finishFgM5RecvSendPure {S : Setup} (P : Primitives)
    (sid : SessionId S) (uEntry : PrincipalEntry) (peerIsSome isFreshPeer : Bool)
    (bundle : PreKeyBundleInput) (m0 m1 ekASk ekAPk kemCt ephASk ephAPk : Bytes)
    (spkHon pqspkHon : Bool) (drKey : DRKey) (rk1 ck1_0 mkSeed ck1_1 : Bytes)
    (spqrSalt? : Option Bytes) (pqRatchetMsg : Bytes) (mk : MessageKeys) (msgPlain : Bytes)
    (isIdeal : Bool) (fgL' : List FgPatchEntry) (fgRootL' : List FgRootEntry)
    (sendRecs' : List (Nat × Bytes)) (st : FgAuthM5RecvSimState S) :
    AuthResponse × FgAuthM5RecvSimState S :=
  let ad := firstMsgAD uEntry.ikAPk bundle.ikB ephAPk pqRatchetMsg
  let aeadCt := P.aeadEnc mk ad msgPlain
  let hdr : HandshakeHdr := {
    ikAPk := uEntry.ikAPk, ekAPk := ekAPk, spkId := bundle.spkId
    opkId? := bundle.opkB?.map Prod.fst, pqspkId := bundle.pqspkId, kemCt := kemCt }
  let wireMsg : PreKeyMsg := { hdr := hdr, ephAPk := ephAPk, pqRatchetMsg := pqRatchetMsg, aeadCt := aeadCt }
  let sessEntry : AuthInitiatorEntry S := {
    sid := sid, peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB
    peerOpkPk? := bundle.opkB?.map Prod.snd, peerPqspkPk := bundle.pqspkB
    spkHonest := spkHon, opkHonest := false, pqspkHonest := pqspkHon
    ekASk := ekASk, ephASk := ephASk, fresh := isFreshPeer, challenged := isFreshPeer && (m0 != m1) }
  let idealEntry : IdealAuthSession S := {
    sid := sid, ikAPk := uEntry.ikAPk, peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB
    peerOpkPk? := bundle.opkB?.map Prod.snd, ekAPk := ekAPk, peerPqspkPk := bundle.pqspkB
    kemCt := kemCt, ephAPk := ephAPk, spqrSalt? := spqrSalt?, pqRatchetMsg := pqRatchetMsg
    ad := ad, aeadCt := aeadCt, msgPlain := msgPlain, drKey := drKey, rk1 := rk1, ck1_0 := ck1_0
    mkSeed := mkSeed, ck1_1 := ck1_1, deriveMessageKeys := mk }
  let base' : AuthState S := { st.sim.base with
    sessions := sessEntry :: st.sim.base.sessions
    usedSendSessions := sid :: st.sim.base.usedSendSessions }
  let st' : FgAuthM5RecvSimState S := { st with
    sim := { st.sim with base := base', fgL := fgL', fgRootL := fgRootL' }
    idealSessions := if isIdeal then idealEntry :: st.idealSessions else st.idealSessions
    sendRecs := sendRecs' }
  (if peerIsSome then .sendFreshResp wireMsg else .sendUnfreshResp drKey rk1 ck1_1 wireMsg, st')

private def fgAuthM5RecvSendTailPure (S : Setup) (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (maxLen : ℕ)
    (sid : SessionId S) (u : Fin S.N_id) (uEntry : PrincipalEntry)
    (peerIsSome isFreshPeer isIdealSend : Bool) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (ekASk ephASk spqrCoins ss kemCt : Bytes) (spkHon pqspkHon : Bool) (msgPlain : Bytes)
    (st : FgAuthM5RecvSimState S) : ProbComp (AuthResponse × FgAuthM5RecvSimState S) := do
  let ekAPk := P.x25519Base ekASk; let ephAPk := P.x25519Base ephASk
  if isIdealSend then
    let drKey ← sampleDRKey96; let rk1 ← sampleBytes32; let ck1_0 ← sampleBytes32
    let mkSeed ← sampleBytes32; let ck1_1 ← sampleBytes32
    let some (_, spqrSalt?, pqRatchetMsg) := P.spqrInitSend drKey.pqrKey spqrCoins | return (.noneResp, st)
    let mk ← sampleMessageKeys80
    return finishFgM5RecvSendPure P sid uEntry peerIsSome isFreshPeer bundle m0 m1
      ekASk ekAPk kemCt ephASk ephAPk spkHon pqspkHon drKey rk1 ck1_0 mkSeed ck1_1 spqrSalt?
      pqRatchetMsg mk msgPlain true st.sim.fgL st.sim.fgRootL st.sendRecs st
  else
    let sendRecs' := (u.val, bundle.spkB) :: st.sendRecs
    let spkSk := lookupSpkSkTake S P st.sim.base.spkBundles st.sim.advKeyPows bundle.spkB
    let pos1 := computeTwoSideOrPairPosPure P uEntry.secIKA0 spkSk uEntry.ikAPk bundle.spkB
    let pos2 := computeTwoSideOrPairPosPure P ekASk [] ekAPk bundle.ikB
    let pos3 := computeTwoSideOrPairPosPure P ekASk [] ekAPk bundle.spkB
    let pos4? := computeOptPosPure P ekASk ekAPk (bundle.opkB?.map (fun (_, opkPk) => ([], opkPk)))
    let (drKey, fgL') ← fgPatchPure ddh maxLen pos1 pos2 pos3 pos4? ss st.sim.fgL
    let posRatchet := mkSecretPosPure P (P.x25519 ephASk bundle.spkB)
    let ((rk1, ck1_0), fgRootL') ← fgRootPatchPure ddh maxLen drKey.rootKey posRatchet st.sim.fgRootL
    let mkSeed := P.chainKdfSeed ck1_0; let ck1_1 := P.chainKdfNext ck1_0
    let some (_, spqrSalt?, pqRatchetMsg) := P.spqrInitSend drKey.pqrKey spqrCoins
      | return (.noneResp, { st with sim := { st.sim with fgL := fgL', fgRootL := fgRootL' }, sendRecs := sendRecs' })
    return finishFgM5RecvSendPure P sid uEntry peerIsSome isFreshPeer bundle m0 m1
      ekASk ekAPk kemCt ephASk ephAPk spkHon pqspkHon drKey rk1 ck1_0 mkSeed ck1_1 spqrSalt?
      pqRatchetMsg (P.deriveMsgKeys mkSeed spqrSalt?) msgPlain false fgL' fgRootL' sendRecs' st

/-- Pure `ProbComp` counterpart of `fgAuthM5RecvSendGdh`. -/
private def fgAuthM5RecvSendPure (S : Setup) (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (maxLen : ℕ)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (st : FgAuthM5RecvSimState S) : ProbComp (AuthResponse × FgAuthM5RecvSimState S) := do
  let base := st.sim.base
  if m0.length != m1.length then return (.noneResp, st)
  if base.usedSendSessions.contains sid then return (.noneResp, st)
  let some (_, uEntry) := base.principals.find? (fun (idx, _) => idx == u.val)
    | return (.noneResp, st)
  let peerPrincipal? := findHonestPrincipal P (base.principals.take S.N_dh) bundle.ikB
  let isFreshPeer : Bool := match peerPrincipal? with
    | some (_, pEntry) => !pEntry.corrupted | none => false
  if !isFreshPeer && m0 != m1 then return (.noneResp, st)
  if !koskBundleOkTake S P base.principals base.spkBundles base.opkEntries st.sim.advKeyPows bundle then
    return (.noneResp, st)
  let ekASk ← sampleScalar32; let kemCoins ← sampleCoins32
  let ephASk ← sampleScalar32; let spqrCoins ← sampleCoins32
  let sigPkB := resolveSigPk P (base.principals.take S.N_dh) bundle.ikB
  if !(P.sigVerify sigPkB (encodeEC bundle.spkB) bundle.spkSig &&
       P.sigVerify sigPkB (encodeKEM bundle.pqspkB) bundle.pqspkSig) then return (.noneResp, st)
  let some (ss, kemCt) := P.kemEncaps bundle.pqspkB kemCoins | return (.noneResp, st)
  let (spkHon, _opkHon, pqspkHon) :=
    checkBundleProvenanceExact P (base.principals.take S.N_dh) base.spkBundles (base.opkEntries.take S.N_dh) bundle
  let spkHonIdeal := checkBundleSpkHonIdeal P (base.principals.take S.N_dh) (base.spkBundles.take S.N_dh) bundle
  let isIdealSend : Bool := isFreshPeer || (peerPrincipal?.isSome && spkHonIdeal && pqspkHon)
  let msgPlain := if isFreshPeer then (if base.secb then m1 else m0) else m0
  fgAuthM5RecvSendTailPure S P ddh maxLen sid u uEntry peerPrincipal?.isSome isFreshPeer isIdealSend
    bundle m0 m1 ekASk ephASk spqrCoins ss kemCt spkHon pqspkHon msgPlain st

/-- Pure `ProbComp` counterpart of `fgAuthM5RecvFinishGdh`. -/
private def fgAuthM5RecvFinishPure (S : Setup) (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (maxLen : ℕ)
    (msg : PreKeyMsg) (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (opkPk? : Option Bytes) (ss : Bytes) (pos4? : Option FgPoS)
    (updBase : AuthState S → AuthState S)
    (st : FgAuthM5RecvSimState S) : ProbComp (AuthResponse × FgAuthM5RecvSimState S) := do
  let matchedSess? := (st.idealSessions.take S.N_send_tot).find?
    (matchIdealAuthHandshake P kEntry.ikAPk bEntry.spkPk opkPk? bEntry.pqspkPk msg.hdr)
  let ad := firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg
  match matchedSess? with
  | some s =>
    if P.pow8 msg.ephAPk != P.pow8 s.ephAPk then
      return (.noneResp, st)
    else
      match P.spqrInitRecv s.drKey.pqrKey msg.pqRatchetMsg with
      | none => return (.noneResp, st)
      | some (_, spqrSalt?) =>
        if sameSaltKey spqrSalt? s.spqrSalt? && ad == s.ad && msg.aeadCt == s.aeadCt then
          let senderPrincipal? :=
            findHonestPrincipal P (st.sim.base.principals.take S.N_dh) msg.hdr.ikAPk
          let st' := { st with sim := { st.sim with base := updBase st.sim.base } }
          match senderPrincipal? with
          | some _ => return (.recvHonestResp, st')
          | none   => return (.recvUnfreshResp s.drKey s.rk1 s.ck1_1 s.msgPlain, st')
        else
          return (.noneResp, st)
  | none =>
    let pos1 := computeTwoSideOrPairPosPure P [] bEntry.spkSk msg.hdr.ikAPk bEntry.spkPk
    let pos2 := computeTwoSideOrPairPosPure P [] kEntry.secIKA0 msg.hdr.ekAPk kEntry.ikAPk
    let pos3 := computeTwoSideOrPairPosPure P [] bEntry.spkSk msg.hdr.ekAPk bEntry.spkPk
    let dkL ← fgPatchPure ddh maxLen pos1 pos2 pos3 pos4? ss st.sim.fgL
    let posRatchet := computeTwoSideOrPairPosPure P [] bEntry.spkSk msg.ephAPk bEntry.spkPk
    let rkOut ← fgRootPatchPure ddh maxLen dkL.1.rootKey posRatchet st.sim.fgRootL
    let stP : FgAuthM5RecvSimState S :=
      { st with sim := { st.sim with fgL := dkL.2, fgRootL := rkOut.2 } }
    let senderPrincipal? :=
      findHonestPrincipal P (st.sim.base.principals.take S.N_dh) msg.hdr.ikAPk
    let isUncorr : Bool := match senderPrincipal? with
      | some (_, sEntry) => !sEntry.corrupted
      | none             => false
    if isUncorr then
      return (.noneResp, stP)
    else
      let mkSeed := P.chainKdfSeed rkOut.1.2
      let ck1_1 := P.chainKdfNext rkOut.1.2
      match P.spqrInitRecv dkL.1.pqrKey msg.pqRatchetMsg with
      | none => return (.noneResp, stP)
      | some (_, spqrSalt?) =>
        let mk := P.deriveMsgKeys mkSeed spqrSalt?
        match P.aeadDec mk ad msg.aeadCt with
        | none => return (.noneResp, stP)
        | some pt =>
          let st' := { stP with sim := { stP.sim with base := updBase stP.sim.base } }
          match senderPrincipal? with
          | some _ => return (.recvHonestResp, st')
          | none   => return (.recvUnfreshResp dkL.1 rkOut.1.1 ck1_1 pt, st')

private def fgAuthM5RecvCorePure (S : Setup) (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (maxLen : ℕ)
    (k : Fin S.N_id) (j : Fin S.N_recv) (msg : PreKeyMsg)
    (opkId? : Option KeyId) (isUsed : AuthState S → Bool)
    (opkLookup : AuthState S → Option (Option (Bytes × FgPoS)))
    (mkUpd : AuthState S → List (Nat × UInt32 × UInt32 × Bytes) → AuthState S → AuthState S)
    (st : FgAuthM5RecvSimState S) : ProbComp (AuthResponse × FgAuthM5RecvSimState S) := do
  let base := st.sim.base
  if !(msg.hdr.spkId == UInt32.ofNat j.val && msg.hdr.pqspkId == UInt32.ofNat j.val &&
       msg.hdr.opkId? == opkId? && msg.hdr.ikAPk.length == 32 &&
       msg.hdr.ekAPk.length == 32 && msg.ephAPk.length == 32) then
    return (.noneResp, st)
  if isUsed base then return (.noneResp, st)
  if !koskSenderOkTake S P base.principals st.sim.advKeyPows msg.hdr.ikAPk then
    return (.noneResp, st)
  let some (_, kEntry) := base.principals.find? (fun (idx, _) => idx == k.val)
    | return (.noneResp, st)
  let some (_, bEntry) := base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val))
    | return (.noneResp, st)
  let some opkRes := opkLookup base | return (.noneResp, st)
  let (replayOk, usedTriples') :=
    checkAndMarkKyberBaseKeySeen base.seenKyberBaseKeys k.val msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk
  if !replayOk || !P.isCanonical msg.hdr.ekAPk || !P.isCanonical msg.ephAPk then
    return (.noneResp, st)
  let some ss := P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt | return (.noneResp, st)
  fgAuthM5RecvFinishPure S P ddh maxLen msg kEntry bEntry (opkRes.map Prod.fst) ss
    (opkRes.map Prod.snd) (mkUpd base usedTriples') st

private def fgAuthM5RecvOPKPure (S : Setup) (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (maxLen : ℕ)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (msg : PreKeyMsg)
    (st : FgAuthM5RecvSimState S) : ProbComp (AuthResponse × FgAuthM5RecvSimState S) :=
  fgAuthM5RecvCorePure S P ddh maxLen k j msg (some (UInt32.ofNat o.val))
    (fun b => b.usedRecvOPK.contains (k.val, j.val, o.val))
    (fun b => match b.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
      | none => none
      | some (_, oEntry) => if oEntry.consumed then none
        else some (some (oEntry.opkPk, computeTwoSideOrPairPosPure P [] oEntry.opkSk msg.hdr.ekAPk oEntry.opkPk)))
    (fun base ut' b => { b with
      opkEntries := base.opkEntries.map (fun (idx, e) =>
        if idx == (k.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e))
      usedRecvOPK := (k.val, j.val, o.val) :: b.usedRecvOPK, seenKyberBaseKeys := ut' }) st

private def fgAuthM5RecvNoOPKPure (S : Setup) (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (maxLen : ℕ)
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (msg : PreKeyMsg)
    (st : FgAuthM5RecvSimState S) : ProbComp (AuthResponse × FgAuthM5RecvSimState S) :=
  fgAuthM5RecvCorePure S P ddh maxLen k j msg none
    (fun b => b.usedRecvNoOPK.contains (k.val, j.val, l.val)) (fun _ => some none)
    (fun _ ut' b => { b with usedRecvNoOPK := (k.val, j.val, l.val) :: b.usedRecvNoOPK, seenKyberBaseKeys := ut' }) st

private def fgAuthM5RecvStepPure (P : Primitives) (uSk : Bytes)
    (ddh : Bytes → Bytes → Bytes → Bool) (uIdx bIdx : ℕ) (S : Setup) (maxLen : ℕ)
    (U V : Bytes) (q : AuthQuery S) (st : FgAuthM5RecvSimState S) :
    ProbComp (AuthResponse × FgAuthM5RecvSimState S) :=
  match q with
  | .initPrin u => do
    let (resp, st1) ← fgAuthInitPrin1KeyPure P true uIdx U u ⟨st.sim, st.sigBudget⟩
    return (resp, { st with sim := st1.sim, sigBudget := st1.sigBudget })
  | .genSPK u j => do
    let (resp, st1) ← fgAuthGenSPK1KeyPure P uSk ddh true uIdx true uIdx bIdx S maxLen U V u j
      ⟨st.sim, st.sigBudget⟩
    return (resp, { st with sim := st1.sim, sigBudget := st1.sigBudget })
  | .sendOPK u i bundle m0 m1 =>
    if bundle.opkB?.isNone then pure (.noneResp, st)
    else fgAuthM5RecvSendPure S P ddh maxLen (.sendOPK u i) u bundle m0 m1 st
  | .sendNoOPK u i bundle m0 m1 =>
    if bundle.opkB?.isSome then pure (.noneResp, st)
    else fgAuthM5RecvSendPure S P ddh maxLen (.sendNoOPK u i) u bundle m0 m1 st
  | .recvOPK k j o msg =>
    let rRec : AuthRespRecord := { bKey := (k.val, j.val), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk }
    fgAuthM5RecvOPKPure S P ddh maxLen k j o msg { st with sim := { st.sim with respRecs :=
      if msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32 then rRec :: st.sim.respRecs else st.sim.respRecs } }
  | .recvNoOPK k j l msg =>
    let rRec : AuthRespRecord := { bKey := (k.val, j.val), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk }
    fgAuthM5RecvNoOPKPure S P ddh maxLen k j l msg { st with sim := { st.sim with respRecs :=
      if msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32 then rRec :: st.sim.respRecs else st.sim.respRecs } }
  | q_other => do
    let (resp, sim') ← AuthDh3.fgAuthStepPure P ddh true uIdx bIdx S maxLen U V q_other st.sim
    return (resp, { st with sim := sim' })

private def fgAuthM5RecvStepHaltPure (P : Primitives) (uSk : Bytes)
    (ddh : Bytes → Bytes → Bytes → Bool) (uIdx bIdx : ℕ) (S : Setup) (maxLen : ℕ)
    (U V : Bytes) (q : AuthQuery S) (st : FgAuthM5RecvSimState S) :
    ProbComp (AuthResponse × FgAuthM5RecvSimState S) :=
  if isTargetPrinCorrupted uIdx st.sim then
    pure (.noneResp, st)
  else
    fgAuthM5RecvStepPure P uSk ddh uIdx bIdx S maxLen U V q st

private def fgAuthM5RecvSimImpl (P : Primitives) (uSk : Bytes)
    (ddh : Bytes → Bytes → Bytes → Bool) (uIdx bIdx : ℕ) (S : Setup) (maxLen : ℕ)
    (U V : Bytes) : QueryImpl (authSpec S) (StateT (FgAuthM5RecvSimState S) ProbComp) :=
  fun q => StateT.mk (fgAuthM5RecvStepHaltPure P uSk ddh uIdx bIdx S maxLen U V q)

private theorem simulateQ_gapDhFullImpl_embedPrim_findMPrim_matchIdeal {S : Setup}
    (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool)
    (ikB spkB : Bytes) (opk? : Option Bytes) (pqspkB : Bytes) (hdr : HandshakeHdr)
    (L : List (IdealAuthSession S)) :
    simulateQ (gapDhFullImpl P ddh)
      (FgGapDh.embedPrim (spec := gapDhOracleSpec)
        (FgGapDh.findMPrim
          (AuthSubHops1to3.matchIdealAuthHandshakePrim ikB spkB opk? pqspkB hdr) L)) =
      pure (L.find? (matchIdealAuthHandshake P ikB spkB opk? pqspkB hdr)) := by
  rw [FgGapDh.simulateQ_gapDhFullImpl_embedPrim]
  induction L with
  | nil => rfl
  | cons s tl ih =>
    simp only [FgGapDh.findMPrim, simulateQ_bind, simulateQ_matchIdealAuthHandshakePrim_m5, pure_bind, List.find?_cons]
    cases matchIdealAuthHandshake P ikB spkB opk? pqspkB hdr s
    · exact ih
    · rfl

private theorem simulateQ_findHonestPrincipalPrim_take (S : Setup) (P : Primitives)
    (principals : List (Nat × PrincipalEntry)) (ikB : Bytes) :
    simulateQ (primBaseImpl P) (SignalPqxdh.Security.findHonestPrincipalPrim S principals ikB) =
      pure (findHonestPrincipal P (principals.take S.N_dh) ikB) :=
  simulateQ_findMPrim P _ _ (fun _ => rfl) (principals.take S.N_dh)

private theorem simulateQ_gapDhFullImpl_embedPrim_checkBundleProvenanceExactPrim
    (S : Setup) (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool)
    (principals : List (Nat × PrincipalEntry))
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (opkEntries : List ((Nat × Nat × Nat) × OpkEntry))
    (bundle : PreKeyBundleInput) :
    simulateQ (gapDhFullImpl P ddh)
      (FgGapDh.embedPrim (spec := gapDhOracleSpec)
        (AuthSubHops1to3.checkBundleProvenanceExactPrim S principals spkBundles opkEntries bundle)) =
      pure (checkBundleProvenanceExact P (principals.take S.N_dh) spkBundles
        (opkEntries.take S.N_dh) bundle) := by
  rw [FgGapDh.simulateQ_gapDhFullImpl_embedPrim]
  unfold AuthSubHops1to3.checkBundleProvenanceExactPrim checkBundleProvenanceExact
  rw [simulateQ_bind, simulateQ_findHonestPrincipalPrim_take, pure_bind]
  cases findHonestPrincipal P (principals.take S.N_dh) bundle.ikB with
  | none => rfl
  | some kp => cases bundle.opkB? with
    | none => simp
    | some op =>
      rw [simulateQ_bind, simulateQ_anyMPrim P _
        (fun ((u, _, _), e) => u == kp.1 && P.pow8 e.opkPk == P.pow8 op.2) (fun _ => rfl), pure_bind]; rfl

private theorem simulateQ_gapDhFullImpl_embedPrim_checkBundleSpkHonIdealPrim
    (S : Setup) (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool)
    (principals : List (Nat × PrincipalEntry))
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (bundle : PreKeyBundleInput) :
    simulateQ (gapDhFullImpl P ddh)
      (FgGapDh.embedPrim (spec := gapDhOracleSpec)
        (AuthSubHops1to3.checkBundleSpkHonIdealPrim S principals spkBundles bundle)) =
      pure (checkBundleSpkHonIdeal P (principals.take S.N_dh) (spkBundles.take S.N_dh) bundle) := by
  rw [FgGapDh.simulateQ_gapDhFullImpl_embedPrim]
  unfold AuthSubHops1to3.checkBundleSpkHonIdealPrim checkBundleSpkHonIdeal
  rw [simulateQ_bind, simulateQ_findHonestPrincipalPrim_take, pure_bind]
  cases findHonestPrincipal P (principals.take S.N_dh) bundle.ikB with
  | none => rfl
  | some _ => exact simulateQ_anyMPrim P _ _ (fun ⟨⟨_, _⟩, _⟩ => rfl) _

private theorem simulateQ_gapDhFullImpl_fgAuthM5RecvSendGdh (S : Setup) (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (maxLen : ℕ)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (st : FgAuthM5RecvSimState S) :
    simulateQ (gapDhFullImpl P ddh) (fgAuthM5RecvSendGdh S maxLen sid u bundle m0 m1 st) =
      fgAuthM5RecvSendPure S P ddh maxLen sid u bundle m0 m1 st := by
  unfold fgAuthM5RecvSendGdh fgAuthM5RecvSendPure fgAuthM5RecvSendTailPure
  cases (m0.length != m1.length); swap; · simp [simulateQ_pure]
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases st.sim.base.usedSendSessions.contains sid; swap; · simp [simulateQ_pure]
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases st.sim.base.principals.find? (fun (idx, _) => idx == u.val) with
  | none => rfl
  | some _ =>
    dsimp only; rw [simulateQ_bind, AuthDh3.simulateQ_gapDhFullImpl_embedPrim_findHonestPrincipalPrim, pure_bind]
    cases (!(match findHonestPrincipal P (st.sim.base.principals.take S.N_dh) bundle.ikB with
        | some (_, pE) => !pE.corrupted | none => false) && (m0 != m1)); swap; · simp [simulateQ_pure]
    simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_bind,
      AuthDh3.simulateQ_gapDhFullImpl_embedPrim_koskBundleOkPrim, pure_bind]
    cases koskBundleOkTake S P st.sim.base.principals st.sim.base.spkBundles
        st.sim.base.opkEntries st.sim.advKeyPows bundle
    · simp [simulateQ_pure]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, simulateQ_gapDhFullImpl_unifGdh]
    refine bind_congr fun _ => bind_congr fun kemCoins => bind_congr fun _ => bind_congr fun spqrCoins => ?_
    simp only [AuthDh3.simulateQ_gapDhFullImpl_embedPrim_resolveSigPkPrim,
      simulateQ_gapDhFullImpl_primGdhQ_sigVerify, pure_bind]
    cases (P.sigVerify (resolveSigPk P (st.sim.base.principals.take S.N_dh) bundle.ikB)
        (encodeEC bundle.spkB) bundle.spkSig &&
      P.sigVerify (resolveSigPk P (st.sim.base.principals.take S.N_dh) bundle.ikB)
        (encodeKEM bundle.pqspkB) bundle.pqspkSig)
    · simp [simulateQ_pure]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, simulateQ_bind,
      simulateQ_gapDhFullImpl_primGdhQ_kemEncaps, pure_bind]
    cases P.kemEncaps bundle.pqspkB kemCoins with
    | none => rfl
    | some _ =>
      dsimp only
      simp only [simulateQ_bind, simulateQ_gapDhFullImpl_primGdhQ_x25519Base,
        simulateQ_gapDhFullImpl_embedPrim_checkBundleProvenanceExactPrim,
        simulateQ_gapDhFullImpl_embedPrim_checkBundleSpkHonIdealPrim, pure_bind]
      rcases checkBundleProvenanceExact P (st.sim.base.principals.take S.N_dh)
          st.sim.base.spkBundles (st.sim.base.opkEntries.take S.N_dh) bundle with ⟨spkHon, opkHon, pqspkHon⟩
      dsimp only
      cases ((match findHonestPrincipal P (st.sim.base.principals.take S.N_dh) bundle.ikB with
          | some (_, pE) => !pE.corrupted | none => false) ||
        ((findHonestPrincipal P (st.sim.base.principals.take S.N_dh) bundle.ikB).isSome &&
          checkBundleSpkHonIdeal P (st.sim.base.principals.take S.N_dh) (st.sim.base.spkBundles.take S.N_dh) bundle && pqspkHon))
      · simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_bind, AuthDh3.simulateQ_gapDhFullImpl_embedPrim_lookupSpkSkPrim,
          simulateQ_gapDhFullImpl_computeTwoSideOrPairPos, simulateQ_gapDhFullImpl_computeOptPos,
          simulateQ_gapDhFullImpl_fgPatch, pure_bind]
        refine bind_congr fun dkL => ?_
        simp only [simulateQ_gapDhFullImpl_primGdhQ_x25519, simulateQ_gapDhFullImpl_mkSecretPos,
          simulateQ_gapDhFullImpl_fgRootPatch, pure_bind]
        refine bind_congr fun _ => ?_
        simp only [AuthDh3.simulateQ_gapDhFullImpl_primGdhQ_chainKdfSeed,
          AuthDh3.simulateQ_gapDhFullImpl_primGdhQ_chainKdfNext,
          AuthDh3.simulateQ_gapDhFullImpl_primGdhQ_spqrInitSend, pure_bind]
        cases P.spqrInitSend dkL.1.pqrKey spqrCoins with
        | none => rfl
        | some _ =>
          simp only [simulateQ_bind, AuthDh3.simulateQ_gapDhFullImpl_primGdhQ_deriveMsgKeys,
            AuthDh3.simulateQ_gapDhFullImpl_primGdhQ_aeadEnc, pure_bind, finishFgM5RecvSendPure]
          cases (findHonestPrincipal P (st.sim.base.principals.take S.N_dh) bundle.ikB).isSome <;> simp [simulateQ_pure]
      · simp only [↓reduceIte, simulateQ_bind, simulateQ_gapDhFullImpl_unifGdh]
        refine bind_congr fun drKey => bind_congr fun _ => bind_congr fun _ =>
          bind_congr fun _ => bind_congr fun _ => ?_
        simp only [AuthDh3.simulateQ_gapDhFullImpl_primGdhQ_spqrInitSend, pure_bind]
        cases P.spqrInitSend drKey.pqrKey spqrCoins with
        | none => rfl
        | some _ =>
          rw [simulateQ_bind, simulateQ_gapDhFullImpl_unifGdh]; refine bind_congr fun _ => ?_
          simp only [simulateQ_bind, AuthDh3.simulateQ_gapDhFullImpl_primGdhQ_aeadEnc, pure_bind, finishFgM5RecvSendPure]
          cases (findHonestPrincipal P (st.sim.base.principals.take S.N_dh) bundle.ikB).isSome <;> simp [simulateQ_pure]

private theorem simulateQ_gapDhFullImpl_fgAuthM5RecvFinishGdh (S : Setup) (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (maxLen : ℕ)
    (msg : PreKeyMsg) (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (opkPk? : Option Bytes) (ss : Bytes) (pos4? : Option FgPoS)
    (updBase : AuthState S → AuthState S) (st : FgAuthM5RecvSimState S) :
    simulateQ (gapDhFullImpl P ddh)
      (fgAuthM5RecvFinishGdh S maxLen msg kEntry bEntry opkPk? ss pos4? updBase st) =
      fgAuthM5RecvFinishPure S P ddh maxLen msg kEntry bEntry opkPk? ss pos4? updBase st := by
  unfold fgAuthM5RecvFinishGdh fgAuthM5RecvFinishPure
  rw [simulateQ_bind, simulateQ_gapDhFullImpl_embedPrim_findMPrim_matchIdeal, pure_bind]
  cases (st.idealSessions.take S.N_send_tot).find?
      (matchIdealAuthHandshake P kEntry.ikAPk bEntry.spkPk opkPk? bEntry.pqspkPk msg.hdr) with
  | some s =>
    simp only [simulateQ_bind, simulateQ_gapDhFullImpl_primGdhQ_pow8, pure_bind]
    cases (P.pow8 msg.ephAPk != P.pow8 s.ephAPk); swap; · simp
    simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_bind,
      AuthDh3.simulateQ_gapDhFullImpl_primGdhQ_spqrInitRecv, pure_bind]
    cases P.spqrInitRecv s.drKey.pqrKey msg.pqRatchetMsg with
    | none => rfl
    | some sp =>
      rcases sp with ⟨_, spqrSalt?⟩; dsimp only
      cases (sameSaltKey spqrSalt? s.spqrSalt? &&
          firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg == s.ad && msg.aeadCt == s.aeadCt)
      · simp
      · simp only [↓reduceIte, simulateQ_bind, AuthDh3.simulateQ_gapDhFullImpl_embedPrim_findHonestPrincipalPrim, pure_bind]
        cases findHonestPrincipal P (st.sim.base.principals.take S.N_dh) msg.hdr.ikAPk <;> rfl
  | none =>
    simp only [simulateQ_bind, simulateQ_gapDhFullImpl_computeTwoSideOrPairPos,
      simulateQ_gapDhFullImpl_fgPatch, pure_bind]
    refine bind_congr fun dkL => ?_; simp only [simulateQ_gapDhFullImpl_fgRootPatch]
    refine bind_congr fun rkOut => ?_
    simp only [AuthDh3.simulateQ_gapDhFullImpl_embedPrim_findHonestPrincipalPrim, pure_bind]
    cases (match findHonestPrincipal P (st.sim.base.principals.take S.N_dh) msg.hdr.ikAPk with
        | some (_, sEntry) => !sEntry.corrupted | none => false); swap; · simp
    simp only [Bool.false_eq_true, ↓reduceIte]; unfold fgAuthM5RecvFinishNonIdealGdh
    simp only [simulateQ_bind, AuthDh3.simulateQ_gapDhFullImpl_primGdhQ_chainKdfSeed,
      AuthDh3.simulateQ_gapDhFullImpl_primGdhQ_chainKdfNext,
      AuthDh3.simulateQ_gapDhFullImpl_primGdhQ_spqrInitRecv, pure_bind]
    cases P.spqrInitRecv dkL.1.pqrKey msg.pqRatchetMsg with
    | none => rfl
    | some sp =>
      simp only [simulateQ_bind, AuthDh3.simulateQ_gapDhFullImpl_primGdhQ_deriveMsgKeys,
        AuthDh3.simulateQ_gapDhFullImpl_primGdhQ_aeadDec, pure_bind]
      cases P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed rkOut.1.2) sp.2)
          (firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg) msg.aeadCt with
      | none => rfl
      | some _ => cases findHonestPrincipal P (st.sim.base.principals.take S.N_dh) msg.hdr.ikAPk <;> rfl

private theorem simulateQ_gapDhWithSignFullImpl_fgAuthM5RecvStepHalt
    (P : Primitives) (uSk : Bytes) (ddh : Bytes → Bytes → Bytes → Bool)
    (uIdx bIdx : ℕ) (S : Setup) (maxLen : ℕ) (U V : Bytes)
    (q : AuthQuery S) (st : FgAuthM5RecvSimState S) :
    simulateQ (gapDhWithSignFullImpl P uSk ddh)
      (fgAuthM5RecvStepHalt uIdx bIdx S maxLen U V q st) =
      fgAuthM5RecvStepHaltPure P uSk ddh uIdx bIdx S maxLen U V q st := by
  unfold fgAuthM5RecvStepHalt fgAuthM5RecvStepHaltPure
  split_ifs; · simp
  cases q with
  | initPrin _ =>
    simp only [fgAuthM5RecvStep, fgAuthM5RecvStepPure, simulateQ_bind,
      simulateQ_gapDhWithSignFullImpl_fgAuthInitPrin1KeyGdh, simulateQ_pure]
  | genSPK _ _ =>
    simp only [fgAuthM5RecvStep, fgAuthM5RecvStepPure, simulateQ_bind,
      simulateQ_gapDhWithSignFullImpl_fgAuthGenSPK1KeyGdh, simulateQ_pure]
  | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
    unfold fgAuthM5RecvStep fgAuthM5RecvStepPure; dsimp only; split
    · simp only [simulateQ_pure]
    · rw [simulateQ_gapDhWithSignFullImpl_liftGdhToSign]
      exact simulateQ_gapDhFullImpl_fgAuthM5RecvSendGdh S P ddh maxLen _ _ _ _ _ st
  | recvOPK k j ol msg | recvNoOPK k j ol msg =>
    unfold fgAuthM5RecvStep fgAuthM5RecvStepPure; rw [simulateQ_gapDhWithSignFullImpl_liftGdhToSign]
    try unfold fgAuthM5RecvOPKGdh fgAuthM5RecvOPKPure
    try unfold fgAuthM5RecvNoOPKGdh fgAuthM5RecvNoOPKPure
    unfold fgAuthM5RecvCorePure; dsimp only
    iterate 2 (split; · simp)
    rw [simulateQ_bind, AuthDh3.simulateQ_gapDhFullImpl_embedPrim_koskSenderOkPrim, pure_bind]
    split; · simp
    cases st.sim.base.principals.find? (fun (idx, _) => idx == k.val) with | none => rfl | some pk =>
    cases st.sim.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with | none => rfl | some pb =>
    try (cases st.sim.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, ol.val)) with | none => rfl | some po => ?_)
    dsimp only; try (split; · simp)
    simp only [simulateQ_bind, simulateQ_gapDhFullImpl_primGdhQ_isCanonical, pure_bind]
    split; · simp
    simp only [simulateQ_bind, simulateQ_gapDhFullImpl_primGdhQ_kemDecaps, pure_bind]
    cases P.kemDecaps pb.2.pqspkSk msg.hdr.kemCt with | none => rfl | some ss =>
    try rw [simulateQ_bind, simulateQ_gapDhFullImpl_computeTwoSideOrPairPos, pure_bind]
    exact simulateQ_gapDhFullImpl_fgAuthM5RecvFinishGdh S P ddh maxLen msg pk.2 pb.2 _ ss _ _ _
  | corruptIK _ | genOPK _ _ _ | roQuery _ | roRootQuery _ _ | revealDhSecrets | registerKey _ =>
    simp only [fgAuthM5RecvStep, fgAuthM5RecvStepPure, simulateQ_bind,
      simulateQ_gapDhWithSignFullImpl_liftGdhToSign, AuthDh3.simulateQ_gapDhFullImpl_fgAuthStep, simulateQ_pure]

private theorem gapDhWithSignExp_fgAuth1KeyGapDhRecvAdvAt_eq (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (pow8 : Bytes → Bytes)
    (uIdx bIdx : ℕ) (S : Setup) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b) :
    gapDhWithSignExp P ddh pow8 (fgAuth1KeyGapDhRecvAdvAt uIdx bIdx S b A) =
    (do
      let u ← sampleScalar32
      let v ← sampleScalar32
      let U := P.x25519Base u
      let V := P.x25519Base v
      let secb ← $ᵗ Bool
      let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
          (StateT (FgAuthM5RecvSimState S) ProbComp) +
        fgAuthM5RecvSimImpl P u ddh uIdx bIdx S b.q_total U V
      let (_, finalSt) ← (simulateQ impl A.1.run).run (FgAuthM5RecvSimState.empty S secb)
      return (pow8 (pureExtractCdhFromAuthM5Recv S P ddh b.q_total U V finalSt) ==
        pow8 (P.x25519 u V))) := by
  unfold gapDhWithSignExp fgAuth1KeyGapDhRecvAdvAt
  congr 1; funext u; congr 1; funext v
  change (simulateQ (gapDhWithSignFullImpl P u ddh)
      (fgAuthM5RecvGapDhRunAt uIdx bIdx S b A (P.x25519Base u) (P.x25519Base v)) >>=
    fun Z => pure (pow8 Z == pow8 (P.x25519 u (P.x25519Base v)))) = _
  unfold fgAuthM5RecvGapDhRunAt
  rw [simulateQ_bind, simulateQ_gapDhWithSignFullImpl_unifGdhSign, bind_assoc]
  congr 1; funext secb
  rw [simulateQ_bind,
    simulateQ_gapDhWithSignFullImpl_runWithGdhSignStep P u ddh _ _
      (simulateQ_gapDhWithSignFullImpl_fgAuthM5RecvStepHalt P u ddh uIdx bIdx S b.q_total
        (P.x25519Base u) (P.x25519Base v)),
    bind_assoc]
  congr 1; funext ⟨_, finalSt⟩
  rw [simulateQ_gapDhWithSignFullImpl_liftGdhToSign,
    simulateQ_gapDhFullImpl_extractCdhFromAuthM5Recv, pure_bind]

/-! ## Direct one-key step coupling for `fgAuth1KeyGapDhRecvAdvAt` -/

private def deadAuthM5Dh1 {S : Setup} (uIdx : ℕ) (tr : AuthM5G4TraceState S) : Bool :=
  match tr.mst.hyb.base.principals.find? (fun (u, _) => u == uIdx) with
  | some (_, uEntry) => uEntry.corrupted
  | none             => false

private def deadAndUnlatchedM5Dh1 {S : Setup} (uIdx bIdx : ℕ) (tr : AuthM5G4TraceState S) : Bool :=
  deadAuthM5Dh1 uIdx tr && !tr.latchedDh1.contains (uIdx, bIdx)

private theorem badAuthM5Dh1LatchedAt_eq_false_of_dead {S : Setup} (P : Primitives)
    (maxLen uIdx bIdx : ℕ) (tr : AuthM5G4TraceState S)
    (hD : deadAndUnlatchedM5Dh1 uIdx bIdx tr = true) :
    badAuthM5Dh1LatchedAt P maxLen uIdx bIdx tr = false := by
  unfold deadAndUnlatchedM5Dh1 at hD
  rcases Bool.and_eq_true_iff.mp hD with ⟨hDead, hNotL⟩
  have hLF : tr.latchedDh1.contains (uIdx, bIdx) = false := by simpa using hNotL
  unfold badAuthM5Dh1LatchedAt; rw [hLF, Bool.false_or]
  unfold deadAuthM5Dh1 at hDead; unfold badAuthM5Dh1At
  cases hF : tr.mst.hyb.base.principals.find? (fun (u, _) => u == uIdx) with
  | none => rw [hF] at hDead
  | some up =>
    rw [hF] at hDead; rcases up with ⟨_, uEntry⟩; dsimp only at hDead ⊢
    cases tr.mst.hyb.base.spkBundles.find? (fun (k, _) => spkBundleFlatIdxVal S k == bIdx) with
    | none => rfl
    | some bp => rcases bp with ⟨_, bEntry⟩; simp [hDead]

private theorem evalDist_simulateQ_fgAuthM5RecvSimImpl_halted {S : Setup} (P : Primitives)
    (uSk : Bytes) (ddh : Bytes → Bytes → Bytes → Bool) (uIdx bIdx maxLen : ℕ) (U V : Bytes)
    {α : Type} (oa : OracleComp (unifSpec + authSpec S) α)
    (obs : FgAuthM5RecvSimState S → ProbComp Bool)
    (st : FgAuthM5RecvSimState S) (hCorr : isTargetPrinCorrupted uIdx st.sim = true) :
    let full2 := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (FgAuthM5RecvSimState S) ProbComp) +
      fgAuthM5RecvSimImpl P uSk ddh uIdx bIdx S maxLen U V
    𝒟[(simulateQ full2 oa).run st >>= fun x => obs x.2] {true} = 𝒟[obs st] {true} := by
  intro full2; induction oa using OracleComp.inductionOn with
  | pure a => simp [simulateQ_pure]
  | query_bind q mx ih =>
    rcases q with uq | gq
    · dsimp only [full2]; rw [simulateQ_run_query_inl, bind_assoc]
      exact evalDist_bind_true_const_of_support _ _ (𝒟[obs st] {true}) (fun u _ => ih u)
    · dsimp only [full2]
      have hHalt : (fgAuthM5RecvSimImpl P uSk ddh uIdx bIdx S maxLen U V gq).run st =
          pure (.noneResp, st) := by
        unfold fgAuthM5RecvSimImpl fgAuthM5RecvStepHaltPure; simp [hCorr]
      rw [simulateQ_run_query_inr, hHalt, pure_bind]; exact ih .noneResp

private theorem evalDist_bind_true_le_of_support_const {α : Type}
    (m : ProbComp α) (k1 : α → ProbComp Bool) (m2 : ProbComp Bool)
    (h : ∀ x ∈ support m, 𝒟[k1 x] {true} ≤ 𝒟[m2] {true}) :
    𝒟[m >>= k1] {true} ≤ 𝒟[m2] {true} := by
  rw [← evalDist_bind_true_const_of_support m (fun _ => m2) (𝒟[m2] {true}) (fun _ _ => rfl)]
  exact evalDist_bind_true_mono_of_support m k1 (fun _ => m2) h

/-- 3-budget induction for step coupling with reference dead-state and simulator halt-state. -/
private theorem evalDist_simulateQ_le_of_step_or_dead_or_halt_3
    {S : Setup} {St1 St2 α : Type}
    (dead : St1 → Bool) (halt : St2 → Bool)
    (Inv : ℕ → ℕ → ℕ → St1 → St2 → Prop)
    (impl1 : QueryImpl (authSpec S) (StateT St1 ProbComp))
    (impl2 : QueryImpl (authSpec S) (StateT St2 ProbComp))
    (obs1 : α × St1 → ProbComp Bool) (obs2 : St2 → ProbComp Bool)
    (hDeadPres : ∀ q s1, dead s1 = true → ∀ x ∈ support ((impl1 q).run s1), dead x.2 = true)
    (hHaltSim : ∀ {β : Type} (oa : OracleComp (unifSpec + authSpec S) β) (s2 : St2),
      halt s2 = true →
      𝒟[(simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St2 ProbComp) + impl2)
        oa).run s2 >>= fun x => obs2 x.2] {true} = 𝒟[obs2 s2] {true})
    (hStep : ∀ q remT remS remR s1 s2,
      dead s1 = false → Inv (remT + 1) remS remR s1 s2 →
      (isAuthSendQuery (.inr q) → 0 < remS) → (isAuthRecvQuery (.inr q) → 0 < remR) →
      ∀ (k1 : AuthResponse × St1 → ProbComp Bool) (k2 : AuthResponse × St2 → ProbComp Bool),
      (∀ r s1' s2', dead s1' = false →
        Inv remT (remS - if isAuthSendQuery (.inr q) then 1 else 0)
          (remR - if isAuthRecvQuery (.inr q) then 1 else 0) s1' s2' →
        𝒟[k1 (r, s1')] {true} ≤ 𝒟[k2 (r, s2')] {true}) →
      (∀ r s1', dead s1' = true → 𝒟[k1 (r, s1')] {true} = 0) →
      (∀ r s2', halt s2' = true → 𝒟[k2 (r, s2')] {true} = 𝒟[obs2 s2'] {true}) →
      𝒟[(impl1 q).run s1 >>= k1] {true} ≤ 𝒟[(impl2 q).run s2 >>= k2] {true})
    (hDeadZero : ∀ a s1, dead s1 = true → 𝒟[obs1 (a, s1)] {true} = 0)
    (hTerm : ∀ a remT remS remR s1 s2, dead s1 = false → Inv remT remS remR s1 s2 →
      𝒟[obs1 (a, s1)] {true} ≤ 𝒟[obs2 s2] {true})
    (oa : OracleComp (unifSpec + authSpec S) α) :
    ∀ remT remS remR,
      IsQueryBoundP oa (fun q => isGameQuery q = true) remT →
      IsQueryBoundP oa isAuthSendQuery remS → IsQueryBoundP oa isAuthRecvQuery remR →
      ∀ s1 s2, Inv remT remS remR s1 s2 →
      𝒟[(simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St1 ProbComp) + impl1)
        oa).run s1 >>= obs1] {true} ≤
      𝒟[(simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St2 ProbComp) + impl2)
        oa).run s2 >>= fun x => obs2 x.2] {true} := by
  let f1 := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St1 ProbComp) + impl1
  have hDeadZeroRun : ∀ (c : OracleComp (unifSpec + authSpec S) α) (s1 : St1),
      dead s1 = true → 𝒟[(simulateQ f1 c).run s1 >>= obs1] {true} = 0 := by
    intro c; induction c using OracleComp.inductionOn with
    | pure a => intro s1 hD; simpa [simulateQ_pure] using hDeadZero a s1 hD
    | query_bind q mx ih =>
      intro s1 hD; rcases q with uq | gq
      · rw [simulateQ_run_query_inl, bind_assoc]
        exact evalDist_bind_true_const_of_support _ _ 0 fun u _ => ih u s1 hD
      · rw [simulateQ_run_query_inr, bind_assoc]
        exact evalDist_bind_true_const_of_support _ _ 0 fun x hx => ih x.1 x.2 (hDeadPres gq s1 hD x hx)
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro remT remS remR _ _ _ s1 s2 hInv; simp only [simulateQ_pure, StateT.run_pure, pure_bind]
    cases hD : dead s1
    · exact hTerm a remT remS remR s1 s2 hD hInv
    · rw [hDeadZero a s1 hD]; exact bot_le
  | query_bind q mx ih =>
    intro remT remS remR hT hS hR s1 s2 hInv; rw [isQueryBoundP_query_bind_iff] at hT hS hR
    rcases q with uq | gq
    · simp only [isGameQuery, isAuthSendQuery, isAuthRecvQuery, Bool.false_eq_true, ↓reduceIte] at hT hS hR
      rw [simulateQ_run_query_inl, simulateQ_run_query_inl, bind_assoc, bind_assoc]
      exact evalDist_bind_true_mono_of_support _ _ _ fun u _ => ih u remT remS remR (hT.2 u) (hS.2 u) (hR.2 u) s1 s2 hInv
    · obtain ⟨remT', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (hT.1.elim (fun h => False.elim (h rfl)) id))
      have hSub : ∀ (p : Prop) [Decidable p] (n : ℕ), (if p then n - 1 else n) = n - if p then 1 else 0 := fun p _ n => by split_ifs <;> simp
      cases hD : dead s1
      · rw [simulateQ_run_query_inr, simulateQ_run_query_inr, bind_assoc, bind_assoc]
        refine hStep gq remT' remS remR s1 s2 hD hInv
          (fun hs => hS.1.elim (fun h => False.elim (h hs)) id) (fun hr => hR.1.elim (fun h => False.elim (h hr)) id) _ _
          (fun r s1' s2' _ hInv' => ih r remT' _ _ (hT.2 r) (hS.2 r) (hR.2 r) s1' s2' (by rw [hSub, hSub]; exact hInv'))
          (fun r s1' hD' => hDeadZeroRun (mx r) s1' hD') (fun r s2' hH' => hHaltSim (mx r) s2' hH')
      · rw [hDeadZeroRun (liftM (OracleSpec.query (Sum.inr gq)) >>= mx) s1 hD]; exact bot_le

/-- Witness structure for `FgAuthM5RecvSimInv`. -/
private structure FgAuthM5RecvSimInvAt (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (uIdx bIdx : ℕ) (uSk vSk : Bytes)
    (huSk : uSk.length = 32) (hvSk : vSk.length = 32)
    (remT remS remR : ℕ) (stGhost : FgAuthSimState S)
    (tr : AuthM5G4TraceState S) (st : FgAuthM5RecvSimState S) : Prop where
  simEq : st.sim = clearAuthSecSign uIdx stGhost
  baseRel : FgAuthBaseRel true uIdx bIdx stGhost.base tr.mst.hyb.base
  idealEq : st.idealSessions = tr.mst.hyb.idealSessions
  sendEq : st.sendRecs = tr.sendRecs
  respEq : stGhost.respRecs = tr.respRecs
  advEq : FgAdvEq P stGhost.advRoLog tr.advRoLog stGhost.advKeyPows tr.mst.hyb.base.advKeys
  cache : FgCacheRel (FgSlotReps.ofDh1 P hP uSk vSk huSk hvSk) b.q_total
    stGhost.fgL stGhost.rawRoCache tr.mst.hyb.base.roCache
  rootCache : FgRootCacheRel P vSk b.q_total stGhost.fgRootL tr.mst.hyb.base.rootRoCache
  fgLen : stGhost.fgL.length + remT ≤ b.q_total
  rootLen : stGhost.fgRootL.length + remT ≤ b.q_total
  advRoLen : tr.advRoLog.length + remT ≤ b.q_total
  advKeysLen : tr.mst.hyb.base.advKeys.length + remT ≤ b.q_total
  sendLen : tr.sendRecs.length + remS ≤ S.N_send_tot
  idealLen : tr.mst.hyb.idealSessions.length + remS ≤ S.N_send_tot
  respLen : tr.respRecs.length + remR ≤ S.N_recv_tot
  validEc : ValidAuthEcFg S P tr.mst.hyb.base
  prins : ∀ kv ∈ tr.mst.hyb.base.principals, kv.2.secIKA0.length = 32 ∧
    kv.2.ikAPk = P.x25519Base kv.2.secIKA0 ∧ kv.2.secIKAsign = kv.2.secIKA0 ∧
    ((kv.1 == uIdx) = true → kv.2.secIKA0 = uSk)
  spks : ∀ kv ∈ tr.mst.hyb.base.spkBundles, kv.2.spkSk.length = 32 ∧
    kv.2.spkPk = P.x25519Base kv.2.spkSk ∧
    ((spkBundleFlatIdxVal S kv.1 == bIdx) = true → kv.2.spkSk = vSk)
  opks : ∀ kv ∈ tr.mst.hyb.base.opkEntries, kv.2.opkSk.length = 32 ∧
    kv.2.opkPk = P.x25519Base kv.2.opkSk
  sess : ∀ s ∈ tr.mst.hyb.base.sessions, s.ekASk.length = 32 ∧ s.ephASk.length = 32
  sigBudget : 2 * min S.N_spk_tot S.N_recv ≤
    (bundleSignedMessages uIdx tr.mst.hyb.base.spkBundles).length + 2 * st.sigBudget
  latchF : tr.latchedDh1.contains (uIdx, bIdx) = false

/-- Direct one-key simulation invariant between pre-sampled traced `.g4_fn` state `tr` and
`FgAuthM5RecvSimState S` `st`, pairing `st.sim` with a `clearAuthSecSign uIdx`-related erased
state `stGhost` so all existing `FgGapDh` coupling lemmas apply verbatim. -/
private def FgAuthM5RecvSimInv (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (uIdx bIdx : ℕ) (uSk vSk : Bytes)
    (huSk : uSk.length = 32) (hvSk : vSk.length = 32)
    (remT remS remR : ℕ) (tr : AuthM5G4TraceState S) (st : FgAuthM5RecvSimState S) : Prop :=
  ∃ stGhost : FgAuthSimState S,
    FgAuthM5RecvSimInvAt S b P hP uIdx bIdx uSk vSk huSk hvSk remT remS remR stGhost tr st

section StepCoupling

variable {S : Setup} {b : QueryBudget} {P : Primitives} {hP : CryptoWellFormedPrimitivesδ P}
  {uIdx bIdx : ℕ} {uSk vSk : Bytes} {huSk : uSk.length = 32} {hvSk : vSk.length = 32}

private theorem fgAuthM5RecvSimInv_empty (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (uIdx bIdx : ℕ) (uSk vSk : Bytes)
    (huSk : uSk.length = 32) (hvSk : vSk.length = 32) (secb : Bool) :
    FgAuthM5RecvSimInv S b P hP uIdx bIdx uSk vSk huSk hvSk b.q_total S.N_send_tot S.N_recv_tot
      (AuthM5G4TraceState.empty S secb) (FgAuthM5RecvSimState.empty S secb) :=
  ⟨FgAuthSimState.empty S secb,
    { simEq := rfl, baseRel := fgAuthBaseRel_empty S true uIdx bIdx secb
      idealEq := rfl, sendEq := rfl, respEq := rfl
      advEq := ⟨rfl, rfl, fun _ h => nomatch h⟩
      cache := ⟨(by simp [FgAuthSimState.empty]), rfl, List.Forall₂.nil⟩
      rootCache := ⟨(by simp [FgAuthSimState.empty]), List.Forall₂.nil⟩
      fgLen := (by simp [FgAuthSimState.empty]), rootLen := (by simp [FgAuthSimState.empty])
      advRoLen := (by simp [AuthM5G4TraceState.empty])
      advKeysLen := (by simp [AuthM5G4TraceState.empty, AuthM5State.empty, AuthHybridState.empty, AuthState.empty])
      sendLen := (by simp [AuthM5G4TraceState.empty])
      idealLen := (by simp [AuthM5G4TraceState.empty, AuthM5State.empty, AuthHybridState.empty])
      respLen := (by simp [AuthM5G4TraceState.empty]), validEc := validAuthEcFg_empty S P secb
      prins := (fun _ h => nomatch h), spks := (fun _ h => nomatch h)
      opks := (fun _ h => nomatch h), sess := (fun _ h => nomatch h)
      sigBudget := (by simp [AuthM5G4TraceState.empty, AuthM5State.empty, AuthHybridState.empty, AuthState.empty,
        FgAuthM5RecvSimState.empty, bundleSignedMessages])
      latchF := rfl }⟩

private theorem pureExtractCdhFromAuthM5Recv_wins_of_bad {remT remS remR : ℕ}
    {tr : AuthM5G4TraceState S} {st : FgAuthM5RecvSimState S}
    (hInv : FgAuthM5RecvSimInv S b P hP uIdx bIdx uSk vSk huSk hvSk remT remS remR tr st)
    (hBad : badAuthM5Dh1At P b.q_total uIdx bIdx tr.mst.hyb.base tr.advRoLog tr.sendRecs tr.respRecs = true) :
    (P.pow8 (pureExtractCdhFromAuthM5Recv S P P.isValidDhTriple b.q_total
      (P.x25519Base uSk) (P.x25519Base vSk) st) == P.pow8 (P.x25519 uSk (P.x25519Base vSk))) = true := by
  rcases hInv with ⟨stGhost, w⟩; unfold badAuthM5Dh1At at hBad
  cases hFP : tr.mst.hyb.base.principals.find? (fun (u, _) => u == uIdx) <;> rw [hFP] at hBad; · cases hBad
  rename_i up; rcases up with ⟨u0, uEntry⟩
  cases hFB : tr.mst.hyb.base.spkBundles.find? (fun (k, _) => spkBundleFlatIdxVal S k == bIdx) <;> rw [hFB] at hBad
  · cases hBad
  rename_i bp; rcases bp with ⟨k0, bEntry⟩; dsimp only at hBad
  rcases Bool.and_eq_true_iff.mp hBad with ⟨_, hAny⟩
  have huP := w.prins (u0, uEntry) (List.mem_of_find?_eq_some hFP)
  have hbP := w.spks (k0, bEntry) (List.mem_of_find?_eq_some hFB)
  rw [huP.2.1, hbP.2.1, huP.2.2.2 (List.find?_some (p := fun (x : Nat × PrincipalEntry) => x.1 == uIdx) hFP),
    hbP.2.2 (List.find?_some (p := fun (x : (Nat × Nat) × SpkBundleEntry) => spkBundleFlatIdxVal S x.1 == bIdx) hFB)] at hAny
  have hAdvPowsEq : st.sim.advKeyPows = tr.mst.hyb.base.advKeys.map (fun (sk, pk) => (sk, P.pow8 pk)) := by
    rw [w.simEq, clearAuthSecSign_advKeyPows, w.advEq.2.1]
  unfold pureExtractCdhFromAuthM5Recv; dsimp only
  cases hFindAdv : (st.sim.advKeyPows.take b.q_total).find? (fun (_, wPk) => wPk == P.pow8 (P.x25519Base uSk)) with
  | some kp =>
    rcases kp with ⟨sk, wPk⟩; dsimp only
    have hMemAdv : (sk, wPk) ∈ st.sim.advKeyPows := List.mem_of_mem_take (List.mem_of_find?_eq_some hFindAdv)
    rw [hAdvPowsEq] at hMemAdv; rcases List.mem_map.mp hMemAdv with ⟨⟨sk', pk'⟩, hMemRaw, hPairEq⟩
    injection hPairEq with hSkEq hW'Eq; subst hSkEq
    have hWF := hP.toWellFormedPrimitivesδ
    have hPkEq : pk' = P.x25519Base sk' := (w.advEq.2.2 (sk', pk') hMemRaw).2
    have hWPkEq : wPk = P.pow8 (P.x25519Base uSk) :=
      beq_iff_eq.mp (List.find?_some (p := fun (x : Bytes × Bytes) => x.2 == P.pow8 (P.x25519Base uSk)) hFindAdv)
    rw [hWF.x25519_comm sk' vSk,
      hWF.x25519_pow8_congr vSk (P.x25519Base sk') (P.x25519Base uSk)
        (hWF.x25519Base_len sk') (hWF.x25519Base_len uSk) (by rw [← hPkEq, hW'Eq, hWPkEq]),
      hWF.x25519_comm vSk uSk]; simp
  | none =>
    have hNotAdv : (tr.mst.hyb.base.advKeys.map (fun (sk, pk) => (sk, P.pow8 pk)) |>.take b.q_total).any
        (fun (_, powPk) => powPk == P.pow8 (P.x25519Base uSk)) = false := by
      rw [← hAdvPowsEq, List.any_eq_false]; exact fun p hp => List.find?_eq_none.mp hFindAdv p hp
    rw [hNotAdv, Bool.false_or] at hAny
    refine AuthDh3.find?_ddh_3way_wins_of_mem P hP.toWellFormedPrimitivesδ uSk vSk _ _ _ ?_
    simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hAny
    rcases hAny with (⟨sec, hSec, hEq⟩ | ⟨rec, hRec, hEq⟩) | ⟨r, hr, hEq⟩
    · refine Or.inl ?_; rw [w.simEq, clearAuthSecSign_advRoLog, w.advEq.1,
        List.take_of_length_le (by have := w.advRoLen; omega), ← hEq]
      exact List.mem_map_of_mem (List.mem_of_mem_take hSec)
    · refine Or.inr (Or.inl ?_)
      have hCand : initSendRecDh1Cand S P st.sim.base.principals st.sim.base.spkBundles st.sim.advKeyPows =
          initSendRecDh1Cand S P tr.mst.hyb.base.principals (eraseSpkBundlesFg S bIdx tr.mst.hyb.base.spkBundles)
            (tr.mst.hyb.base.advKeys.map (fun (sk, pk) => (sk, P.pow8 pk))) := by
        funext r0; unfold initSendRecDh1Cand lookupSenderIkPk
        rw [w.simEq, clearAuthSecSign_base_principals, clearAuthSecSign_base_spkBundles, clearAuthSecSign_advKeyPows,
          w.baseRel.principals_eq, w.baseRel.spkBundles_eq, w.advEq.2.1, find?_idx_map_clearTargetPrinSecSign]
        simp only [erasePrincipalsOptFg, ↓reduceIte, find?_idx_erasePrincipalsFg]
        cases tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == r0.1) <;>
          simp [clearTargetPrinSecSign_ikAPk, erasePrincipalEntryFg_ikAPk]
      rw [w.sendEq, hCand, ← hEq]; exact List.mem_map_of_mem hRec
    · refine Or.inr (Or.inr ?_)
      rw [w.simEq, clearAuthSecSign_respRecs, clearAuthSecSign_base_spkBundles, w.respEq, w.baseRel.spkBundles_eq, ← hEq]
      exact List.mem_map_of_mem hr

private theorem find?_map_corrupt (ps : List (Nat × PrincipalEntry)) (uVal target : ℕ) :
    (ps.map (fun (idx, e) => if idx == uVal then (idx, { e with corrupted := true }) else (idx, e))).find?
      (fun (idx, _) => idx == target) =
    (ps.find? (fun (idx, _) => idx == target)).map
      (fun (idx, e) => if idx == uVal then (idx, { e with corrupted := true }) else (idx, e)) := by
  rw [List.find?_map]; congr 2; funext ⟨idx, e⟩; dsimp; split_ifs <;> rfl

private theorem deadAndUnlatchedM5Dh1_preserves (q : AuthQuery S) (tr : AuthM5G4TraceState S)
    (hD : deadAndUnlatchedM5Dh1 uIdx bIdx tr = true) :
    ∀ x ∈ support (authM5G4TracePreStep uIdx bIdx (some uSk) (some vSk) S P q tr),
      deadAndUnlatchedM5Dh1 uIdx bIdx x.2 = true := by
  unfold deadAndUnlatchedM5Dh1 at hD; rcases Bool.and_eq_true_iff.mp hD with ⟨hDead, hNotL⟩
  have hLF : tr.latchedDh1.contains (uIdx, bIdx) = false := by simpa using hNotL
  unfold deadAuthM5Dh1 at hDead
  cases hFP : tr.mst.hyb.base.principals.find? (fun (u, _) => u == uIdx) with
  | none => rw [hFP] at hDead; cases hDead
  | some up =>
    rcases up with ⟨u0, uEntry0⟩; rw [hFP] at hDead; dsimp only at hDead
    have hu0Eq : u0 = uIdx := beq_iff_eq.mp (List.find?_some (p := fun (x : Nat × PrincipalEntry) => x.1 == uIdx) hFP)
    subst hu0Eq
    intro x hx
    obtain ⟨_, hPrin, hLatch⟩ := authM5G4TracePreStep_support_props u0 bIdx (some uSk) (some vSk) P q tr hx
    have hLF' : x.2.latchedDh1.contains (u0, bIdx) = false := by
      rcases hLatch with hEq | ⟨u, hL⟩
      · exact hEq ▸ hLF
      · rw [hL]; cases hC : (latchDh1M5ForPrincipal S P u.val tr.mst.hyb.base tr.advRoLog tr.sendRecs
            tr.respRecs tr.latchedDh1).contains (u0, bIdx); · rfl
        rw [List.contains_iff_mem, mem_latchDh1M5ForPrincipal_iff] at hC
        rcases hC with ⟨rfl, _, hBad⟩ | hMem
        · unfold badAuthM5Dh1At at hBad; rw [hFP] at hBad
          cases hB : tr.mst.hyb.base.spkBundles.find? (fun (k, _) => spkBundleFlatIdxVal S k == bIdx) <;>
            (rw [hB] at hBad; simp [hDead] at hBad)
        · rw [List.contains_iff_mem.mpr hMem] at hLF; cases hLF
    unfold deadAndUnlatchedM5Dh1 deadAuthM5Dh1; rw [hLF', Bool.not_false, Bool.and_true]
    rcases hPrin with hEq | ⟨u, e, hC, hAny⟩ | ⟨u, hM⟩
    · rw [hEq, hFP]; exact hDead
    · have hNe : (u.val == u0) = false := by
        cases hE : (u.val == u0); · rfl
        have hT : tr.mst.hyb.base.principals.any (fun (idx, _) => idx == u.val) = true :=
          List.any_eq_true.mpr ⟨(u0, uEntry0), List.mem_of_find?_eq_some hFP, by rw [beq_iff_eq] at hE ⊢; exact hE.symm⟩
        rw [hAny] at hT; cases hT
      rw [hC]; dsimp only [List.find?]; rw [hNe, hFP]; exact hDead
    · rw [hM, find?_map_corrupt, hFP]; dsimp only [Option.map]; split_ifs <;> simp [hDead]

private theorem findHonestPrincipal_erase_clear_take (principals : List (Nat × PrincipalEntry))
    (pk : Bytes) (hPrinLe : principals.length ≤ S.N_dh) :
    findHonestPrincipal P (((erasePrincipalsFg uIdx principals).map (fun (idx, e) =>
        (idx, clearTargetPrinSecSign uIdx idx e))).take S.N_dh) pk =
      (findHonestPrincipal P principals pk).map (fun (idx, e) =>
        (idx, clearTargetPrinSecSign uIdx idx (erasePrincipalEntryFg uIdx idx e))) := by
  rw [findHonestPrincipal_take_map_clearTargetPrinSecSign,
    List.take_of_length_le (by rw [erasePrincipalsFg_length]; exact hPrinLe),
    findHonestPrincipal_erasePrincipalsFg, Option.map_map]; rfl

private theorem fgM5Recv_inv_mono {remT remT' remS remS' remR remR' : ℕ}
    {tr : AuthM5G4TraceState S} {st : FgAuthM5RecvSimState S}
    (hInv : FgAuthM5RecvSimInv S b P hP uIdx bIdx uSk vSk huSk hvSk remT remS remR tr st)
    (hT : remT' ≤ remT) (hS : remS' ≤ remS) (hR : remR' ≤ remR) :
    FgAuthM5RecvSimInv S b P hP uIdx bIdx uSk vSk huSk hvSk remT' remS' remR' tr st := by
  rcases hInv with ⟨stGhost, w⟩
  exact ⟨stGhost, { w with
    fgLen := by have := w.fgLen; omega, rootLen := by have := w.rootLen; omega
    advRoLen := by have := w.advRoLen; omega, advKeysLen := by have := w.advKeysLen; omega
    sendLen := by have := w.sendLen; omega, idealLen := by have := w.idealLen; omega
    respLen := by have := w.respLen; omega }⟩

private theorem fgM5Recv_inv_step {q : AuthQuery S} {remT remS remR : ℕ}
    {stGhost : FgAuthSimState S} {tr tr' : AuthM5G4TraceState S} {st st' : FgAuthM5RecvSimState S}
    (w : FgAuthM5RecvSimInvAt S b P hP uIdx bIdx uSk vSk huSk hvSk (remT + 1) remS remR stGhost tr st)
    (stGhost' : FgAuthSimState S)
    (hSim : st'.sim = clearAuthSecSign uIdx stGhost' := by exact w.simEq)
    (hBase : FgAuthBaseRel true uIdx bIdx stGhost'.base tr'.mst.hyb.base := by
      exact ⟨w.baseRel.1, w.baseRel.2, w.baseRel.3, w.baseRel.4, w.baseRel.5, w.baseRel.6, w.baseRel.7, w.baseRel.8, w.baseRel.9⟩)
    (hId : st'.idealSessions = tr'.mst.hyb.idealSessions := by exact w.idealEq)
    (hSnd : st'.sendRecs = tr'.sendRecs := by exact w.sendEq)
    (hRsp : stGhost'.respRecs = tr'.respRecs := by exact w.respEq)
    (hAdv : FgAdvEq P stGhost'.advRoLog tr'.advRoLog stGhost'.advKeyPows tr'.mst.hyb.base.advKeys := by exact w.advEq)
    (hC : FgCacheRel (FgSlotReps.ofDh1 P hP uSk vSk huSk hvSk) b.q_total
      stGhost'.fgL stGhost'.rawRoCache tr'.mst.hyb.base.roCache := by exact w.cache)
    (hRC : FgRootCacheRel P vSk b.q_total stGhost'.fgRootL tr'.mst.hyb.base.rootRoCache := by exact w.rootCache)
    (hFgL : stGhost'.fgL.length + remT ≤ b.q_total :=
      by first | exact Nat.le_trans (Nat.le_succ _) w.fgLen | exact (Nat.add_right_comm _ 1 remT).symm ▸ w.fgLen)
    (hRtL : stGhost'.fgRootL.length + remT ≤ b.q_total :=
      by first | exact Nat.le_trans (Nat.le_succ _) w.rootLen | exact (Nat.add_right_comm _ 1 remT).symm ▸ w.rootLen)
    (hAdvRoL : tr'.advRoLog.length + remT ≤ b.q_total :=
      by first | exact Nat.le_trans (Nat.le_succ _) w.advRoLen | exact (Nat.add_right_comm _ 1 remT).symm ▸ w.advRoLen)
    (hAdvKL : tr'.mst.hyb.base.advKeys.length + remT ≤ b.q_total :=
      by first | exact Nat.le_trans (Nat.le_succ _) w.advKeysLen | exact (Nat.add_right_comm _ 1 remT).symm ▸ w.advKeysLen)
    (hSL : tr'.sendRecs.length + (remS - if isAuthSendQuery (.inr q) then 1 else 0) ≤ S.N_send_tot := by
      first
      | exact Nat.le_trans (Nat.add_le_add_left (Nat.sub_le _ _) _) w.sendLen
      | have := w.sendLen; try rw [ite_eq_left_of_eq_true _ _ (eq_true (by assumption))]
        try simp only [isAuthSendQuery, ↓reduceIte] at *
        try simp only [List.length_cons] at *; omega)
    (hIL : tr'.mst.hyb.idealSessions.length + (remS - if isAuthSendQuery (.inr q) then 1 else 0) ≤ S.N_send_tot := by
      first
      | exact Nat.le_trans (Nat.add_le_add_left (Nat.sub_le _ _) _) w.idealLen
      | have := w.idealLen; try rw [ite_eq_left_of_eq_true _ _ (eq_true (by assumption))]
        try simp only [isAuthSendQuery, ↓reduceIte] at *
        try simp only [List.length_cons] at *; omega)
    (hRL : tr'.respRecs.length + (remR - if isAuthRecvQuery (.inr q) then 1 else 0) ≤ S.N_recv_tot := by
      first
      | exact Nat.le_trans (Nat.add_le_add_left (Nat.sub_le _ _) _) w.respLen
      | have := w.respLen; try rw [ite_eq_left_of_eq_true _ _ (eq_true (by assumption))]
        try simp only [isAuthRecvQuery, ↓reduceIte] at *
        try simp only [List.length_cons] at *; omega)
    (hEc : ValidAuthEcFg S P tr'.mst.hyb.base := by exact validAuthEcFg_of_fields_eq w.validEc)
    (hPr : ∀ kv ∈ tr'.mst.hyb.base.principals, kv.2.secIKA0.length = 32 ∧
      kv.2.ikAPk = P.x25519Base kv.2.secIKA0 ∧ kv.2.secIKAsign = kv.2.secIKA0 ∧
      ((kv.1 == uIdx) = true → kv.2.secIKA0 = uSk) := by exact w.prins)
    (hSpk : ∀ kv ∈ tr'.mst.hyb.base.spkBundles, kv.2.spkSk.length = 32 ∧
      kv.2.spkPk = P.x25519Base kv.2.spkSk ∧ ((spkBundleFlatIdxVal S kv.1 == bIdx) = true → kv.2.spkSk = vSk) := by exact w.spks)
    (hOpk : ∀ kv ∈ tr'.mst.hyb.base.opkEntries, kv.2.opkSk.length = 32 ∧ kv.2.opkPk = P.x25519Base kv.2.opkSk := by exact w.opks)
    (hSess : ∀ s ∈ tr'.mst.hyb.base.sessions, s.ekASk.length = 32 ∧ s.ephASk.length = 32 := by exact w.sess)
    (hBud : 2 * min S.N_spk_tot S.N_recv ≤ (bundleSignedMessages uIdx tr'.mst.hyb.base.spkBundles).length + 2 * st'.sigBudget := by exact w.sigBudget)
    (hLF : tr'.latchedDh1.contains (uIdx, bIdx) = false := by exact w.latchF) :
    FgAuthM5RecvSimInv S b P hP uIdx bIdx uSk vSk huSk hvSk remT
      (remS - if isAuthSendQuery (.inr q) then 1 else 0) (remR - if isAuthRecvQuery (.inr q) then 1 else 0) tr' st' :=
  let _ := w
  ⟨stGhost', ⟨hSim, hBase, hId, hSnd, hRsp, hAdv, hC, hRC, hFgL, hRtL, hAdvRoL, hAdvKL, hSL, hIL, hRL,
    hEc, hPr, hSpk, hOpk, hSess, hBud, hLF⟩⟩

private theorem fgM5Recv_notCorrSim {remT remS remR : ℕ}
    {tr : AuthM5G4TraceState S} {st : FgAuthM5RecvSimState S}
    (hDF : deadAndUnlatchedM5Dh1 uIdx bIdx tr = false)
    (hInv : FgAuthM5RecvSimInv S b P hP uIdx bIdx uSk vSk huSk hvSk remT remS remR tr st) :
    deadAuthM5Dh1 uIdx tr = false ∧ isTargetPrinCorrupted uIdx st.sim = false := by
  rcases hInv with ⟨stGhost, w⟩
  have hDeadF : deadAuthM5Dh1 uIdx tr = false := by
    unfold deadAndUnlatchedM5Dh1 at hDF; rw [w.latchF, Bool.not_false, Bool.and_true] at hDF; exact hDF
  refine ⟨hDeadF, ?_⟩
  rw [w.simEq, isTargetPrinCorrupted_clearAuthSecSign]
  unfold isTargetPrinCorrupted; rw [w.baseRel.principals_eq]
  simp only [erasePrincipalsOptFg, ↓reduceIte, find?_idx_erasePrincipalsFg]
  unfold deadAuthM5Dh1 at hDeadF
  cases hF : tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == uIdx) with
  | none => rfl
  | some p => rw [hF] at hDeadF; rcases p with ⟨_, _⟩; simpa using hDeadF

private theorem fgM5Recv_prinFind {stGhost : FgAuthSimState S} {tr : AuthM5G4TraceState S}
    {st : FgAuthM5RecvSimState S} (hSimEq : st.sim = clearAuthSecSign uIdx stGhost)
    (hPrinEq : stGhost.base.principals = erasePrincipalsOptFg true uIdx tr.mst.hyb.base.principals) (v : ℕ) :
    st.sim.base.principals.find? (fun (idx, _) => idx == v) =
      (tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == v)).map
        (fun (idx, e) => (idx, clearTargetPrinSecSign uIdx idx (erasePrincipalEntryFg uIdx idx e))) := by
  rw [hSimEq, clearAuthSecSign_base_principals, find?_idx_map_clearTargetPrinSecSign, hPrinEq]
  simp only [erasePrincipalsOptFg, ↓reduceIte, find?_idx_erasePrincipalsFg, Option.map_map]; rfl

private theorem fgM5Recv_findHonClear {stGhost : FgAuthSimState S} {tr : AuthM5G4TraceState S}
    {st : FgAuthM5RecvSimState S} (hSimEq : st.sim = clearAuthSecSign uIdx stGhost)
    (hPrinEq : stGhost.base.principals = erasePrincipalsOptFg true uIdx tr.mst.hyb.base.principals)
    (hPrinLen : tr.mst.hyb.base.principals.length ≤ S.N_dh) (pk : Bytes) :
    findHonestPrincipal P (st.sim.base.principals.take S.N_dh) pk =
      (findHonestPrincipal P tr.mst.hyb.base.principals pk).map
        (fun (idx, e) => (idx, clearTargetPrinSecSign uIdx idx (erasePrincipalEntryFg uIdx idx e))) := by
  rw [hSimEq, clearAuthSecSign_base_principals, hPrinEq]
  simp only [erasePrincipalsOptFg, ↓reduceIte]
  exact findHonestPrincipal_erase_clear_take tr.mst.hyb.base.principals pk hPrinLen

private def FgM5StepCpl (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (uIdx bIdx : ℕ)
    (uSk vSk : Bytes) (huSk : uSk.length = 32) (hvSk : vSk.length = 32)
    (q : AuthQuery S) (remT remS remR : ℕ)
    (tr : AuthM5G4TraceState S) (st : FgAuthM5RecvSimState S)
    (k1 : AuthResponse × AuthM5G4TraceState S → ProbComp Bool)
    (k2 : AuthResponse × FgAuthM5RecvSimState S → ProbComp Bool) : Prop :=
  deadAndUnlatchedM5Dh1 uIdx bIdx tr = false →
  FgAuthM5RecvSimInv S b P hP uIdx bIdx uSk vSk huSk hvSk (remT + 1) remS remR tr st →
  (isAuthSendQuery (.inr q) → 0 < remS) →
  (isAuthRecvQuery (.inr q) → 0 < remR) →
  (∀ r tr' st', deadAndUnlatchedM5Dh1 uIdx bIdx tr' = false →
    FgAuthM5RecvSimInv S b P hP uIdx bIdx uSk vSk huSk hvSk remT
      (remS - if isAuthSendQuery (.inr q) then 1 else 0)
      (remR - if isAuthRecvQuery (.inr q) then 1 else 0) tr' st' →
    𝒟[k1 (r, tr')] {true} ≤ 𝒟[k2 (r, st')] {true}) →
  (∀ r tr', deadAndUnlatchedM5Dh1 uIdx bIdx tr' = true → 𝒟[k1 (r, tr')] {true} = 0) →
  (∀ r st', isTargetPrinCorrupted uIdx st'.sim = true →
    𝒟[k2 (r, st')] {true} =
      𝒟[(pure (P.pow8 (pureExtractCdhFromAuthM5Recv S P P.isValidDhTriple b.q_total
        (P.x25519Base uSk) (P.x25519Base vSk) st') ==
        P.pow8 (P.x25519 uSk (P.x25519Base vSk))) : ProbComp Bool)] {true}) →
  𝒟[authM5G4TracePreStep uIdx bIdx (some uSk) (some vSk) S P q tr >>= k1] {true} ≤
    𝒟[fgAuthM5RecvStepHaltPure P uSk P.isValidDhTriple uIdx bIdx S b.q_total
        (P.x25519Base uSk) (P.x25519Base vSk) q st >>= k2] {true}

section CplArms
variable {q : AuthQuery S} {remT remS remR : ℕ}
  {tr : AuthM5G4TraceState S} {st : FgAuthM5RecvSimState S}
  {k1 : AuthResponse × AuthM5G4TraceState S → ProbComp Bool}
  {k2 : AuthResponse × FgAuthM5RecvSimState S → ProbComp Bool}

private theorem fgAuthM5RecvStepCoupling_prin (hq : q matches .initPrin .. ∨ q matches .corruptIK ..) :
    FgM5StepCpl S b P hP uIdx bIdx uSk vSk huSk hvSk q remT remS remR tr st k1 k2 := by
  intro hDF hInv _ _ hCont hDeadCont hHaltCont
  have hInv0 := hInv
  obtain ⟨hDeadF, hNotCorrSim⟩ := fgM5Recv_notCorrSim hDF hInv
  rcases hInv with ⟨stGhost, w⟩
  unfold fgAuthM5RecvStepHaltPure; simp only [hNotCorrSim, Bool.false_eq_true, ↓reduceIte]
  cases q with
  | initPrin u =>
    have hPrinAnyEq : st.sim.base.principals.any (fun (idx, _) => idx == u.val) =
        tr.mst.hyb.base.principals.any (fun (idx, _) => idx == u.val) := by
      rw [w.simEq, clearAuthSecSign_base_principals, List.any_map]; dsimp only [Function.comp_def]
      rw [w.baseRel.principals_eq]; simp only [erasePrincipalsOptFg, ↓reduceIte, any_idx_erasePrincipalsFg]
    unfold authM5G4TracePreStep fgPreAuthInitPrin1Key fgAuthM5RecvStepPure fgAuthInitPrin1KeyPure
    simp only [StateT.run_bind, StateT.run_get, Bool.true_and, hPrinAnyEq, bind_assoc, pure_bind]
    cases hAny : tr.mst.hyb.base.principals.any (fun (idx, _) => idx == u.val)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hFinishInit : ∀ (sk0 : Bytes), sk0.length = 32 → ((u.val == uIdx) = true → sk0 = uSk) →
          let e1 : PrincipalEntry := ⟨sk0, P.x25519Base sk0, sk0, P.x25519Base sk0, false⟩
          𝒟[k1 (.initPrinResp e1.ikAPk e1.ikAPk, { tr with mst := { tr.mst with hyb := { tr.mst.hyb with base :=
              { tr.mst.hyb.base with principals := (u.val, e1) :: tr.mst.hyb.base.principals } } } })] {true} ≤
          𝒟[k2 (.initPrinResp e1.ikAPk e1.ikAPk, { st with sim := { st.sim with base := { st.sim.base with
              principals := (u.val, clearTargetPrinSecSign uIdx u.val (erasePrincipalEntryFg uIdx u.val e1)) :: st.sim.base.principals } } })] {true} :=
        fun sk0 hLen0 hTgtSk => by
        let e1 : PrincipalEntry := ⟨sk0, P.x25519Base sk0, sk0, P.x25519Base sk0, false⟩
        refine hCont _ _ _ ?_ (fgM5Recv_inv_step w
          { stGhost with base := { stGhost.base with principals := (u.val, erasePrincipalEntryFg uIdx u.val e1) :: stGhost.base.principals } }
          (hSim := by rw [w.simEq]; simp only [clearAuthSecSign, clearAuthSecSignBase, List.map_cons]; rfl)
          (hBase := { w.baseRel with principals_eq := (by
              rw [w.baseRel.principals_eq]; simp only [erasePrincipalsOptFg, ↓reduceIte, erasePrincipalsFg, List.map_cons]; rfl) })
          (hEc := ⟨(validPrincipals_cons S u e1 tr.mst.hyb.base.principals w.validEc.1 hAny).1, w.validEc.2⟩)
          (hPr := fun kv hkv => (List.mem_cons.mp hkv).elim (fun h => by subst h; exact ⟨hLen0, rfl, rfl, hTgtSk⟩) (w.prins kv)))
        unfold deadAndUnlatchedM5Dh1 deadAuthM5Dh1 at hDF ⊢; dsimp only [List.find?]
        cases (u.val == uIdx)
        · exact hDF
        · exact Bool.and_eq_false_iff.mpr (Or.inl rfl)
      by_cases hTgt : (u.val == uIdx) = true
      · simp only [hTgt, ↓reduceIte, StateT.run_bind, StateT.run_monadLift, monadLift_self,
          StateT.run_set, StateT.run_pure, bind_assoc, pure_bind, evalDist_sampleScalar32_const]
        simpa only [erasePrincipalEntryFg, clearTargetPrinSecSign, hTgt, ↓reduceIte] using hFinishInit uSk huSk fun _ => rfl
      · have hTgtF := Bool.eq_false_iff.mpr hTgt
        simp only [hTgtF, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
          monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
        exact evalDist_bind_true_mono_of_support sampleScalar32 _ _ fun sk0 hSk0 => by
          simpa only [erasePrincipalEntryFg, clearTargetPrinSecSign, hTgtF, Bool.false_eq_true, ↓reduceIte] using
            hFinishInit sk0 (length_of_mem_support_sampleScalar32 hSk0) fun h => by rw [hTgtF] at h; cases h
    · simp only [↓reduceIte, StateT.run_pure, pure_bind]
      exact hCont .noneResp tr st hDF (fgM5Recv_inv_mono hInv0 (Nat.le_succ _) (Nat.sub_le _ _) (Nat.sub_le _ _))
  | corruptIK u =>
    let mkCorr (ps : List (Nat × PrincipalEntry)) := ps.map fun (idx, e) => if idx == u.val then (idx, { e with corrupted := true }) else (idx, e)
    have hPrinFind := fgM5Recv_prinFind w.simEq w.baseRel.principals_eq u.val
    unfold authM5G4TracePreStep authM5G4TraceStep authM5Step pqxdhAuthImpl1KeyG fgAuthM5RecvStepPure AuthDh3.fgAuthStepPure
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, hPrinFind, bind_assoc, pure_bind]
    have hNotLOf : ∀ (_ : uIdx = u.val → badAuthM5Dh1At P (max tr.mst.hyb.base.advKeys.length tr.advRoLog.length)
        u.val bIdx tr.mst.hyb.base tr.advRoLog tr.sendRecs tr.respRecs = false),
        (latchDh1M5ForPrincipal S P u.val tr.mst.hyb.base tr.advRoLog tr.sendRecs tr.respRecs tr.latchedDh1).contains (uIdx, bIdx) = false := fun hNoBad => by
      cases hC : (latchDh1M5ForPrincipal S P u.val tr.mst.hyb.base tr.advRoLog tr.sendRecs tr.respRecs tr.latchedDh1).contains (uIdx, bIdx); · rfl
      rw [List.contains_iff_mem, mem_latchDh1M5ForPrincipal_iff] at hC
      rcases hC with ⟨hEq, _, hB⟩ | hM
      · rw [hNoBad hEq] at hB; cases hB
      · have hLF := w.latchF; rw [List.contains_iff_mem.mpr hM] at hLF; cases hLF
    cases hFU : tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
    | none =>
      dsimp only [Option.map]; simp only [StateT.run_pure, pure_bind]
      exact hCont .noneResp _ st (by unfold deadAndUnlatchedM5Dh1; exact Bool.and_eq_false_iff.mpr (Or.inl hDeadF))
        (fgM5Recv_inv_step w stGhost (hLF := hNotLOf fun _ => by unfold badAuthM5Dh1At; rw [hFU]))
    | some pu =>
      rcases pu with ⟨u0, uEntry⟩; dsimp only [Option.map]
      have hu0 : u0 = u.val := beq_iff_eq.mp (List.find?_some (p := fun (x : Nat × PrincipalEntry) => x.1 == u.val) hFU)
      simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
      by_cases hT : (u.val == uIdx) = true
      · have huEq : u.val = uIdx := beq_iff_eq.mp hT
        cases hBad : badAuthM5Dh1At P (max tr.mst.hyb.base.advKeys.length tr.advRoLog.length)
            u.val bIdx tr.mst.hyb.base tr.advRoLog tr.sendRecs tr.respRecs
        · rw [hDeadCont _ _ (by
            unfold deadAndUnlatchedM5Dh1 deadAuthM5Dh1; rw [hNotLOf (fun _ => hBad), Bool.not_false, Bool.and_true]
            dsimp only; rw [find?_map_corrupt, ← huEq, hFU]; dsimp only [Option.map]; rw [hu0]; simp)]; exact bot_le
        · have hCorrSim' : isTargetPrinCorrupted uIdx { st.sim with base := { st.sim.base with principals := mkCorr st.sim.base.principals } } = true := by
            unfold isTargetPrinCorrupted; dsimp only [mkCorr]; rw [find?_map_corrupt, ← huEq, hPrinFind, hFU]; dsimp only [Option.map]; rw [hu0]; simp
          have hBadEq : pureExtractCdhFromAuthM5Recv S P P.isValidDhTriple b.q_total (P.x25519Base uSk) (P.x25519Base vSk)
              { st with sim := { st.sim with base := { st.sim.base with principals := mkCorr st.sim.base.principals } } } =
              pureExtractCdhFromAuthM5Recv S P P.isValidDhTriple b.q_total (P.x25519Base uSk) (P.x25519Base vSk) st := by
            unfold pureExtractCdhFromAuthM5Recv; dsimp only [mkCorr]
            rw [show initSendRecDh1Cand S P (mkCorr st.sim.base.principals) st.sim.base.spkBundles st.sim.advKeyPows =
                initSendRecDh1Cand S P st.sim.base.principals st.sim.base.spkBundles st.sim.advKeyPows from funext fun rec => by
              unfold initSendRecDh1Cand lookupSenderIkPk; dsimp only [mkCorr]; rw [find?_map_corrupt]
              cases st.sim.base.principals.find? _ with | none => rfl | some _ => dsimp only [Option.map]; split_ifs <;> rfl]
          have hBadQ : badAuthM5Dh1At P b.q_total uIdx bIdx tr.mst.hyb.base tr.advRoLog tr.sendRecs tr.respRecs = true := by
            have := w.advKeysLen; have := w.advRoLen
            rw [← huEq]; unfold badAuthM5Dh1At at hBad ⊢; rw [hFU] at hBad ⊢
            cases hFB : tr.mst.hyb.base.spkBundles.find? _ <;> rw [hFB] at hBad; · cases hBad
            dsimp only at hBad ⊢
            rw [List.take_of_length_le (by rw [List.length_map]; exact Nat.le_max_left _ _), List.take_of_length_le (Nat.le_max_right _ _)] at hBad
            rw [List.take_of_length_le (by rw [List.length_map]; omega), List.take_of_length_le (by omega)]; exact hBad
          rw [hHaltCont _ _ hCorrSim', hBadEq, pureExtractCdhFromAuthM5Recv_wins_of_bad hInv0 hBadQ]; simp [MeasureTheory.prob_le_one]
      · have hNe : uIdx ≠ u.val := Ne.symm (beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr hT))
        have hu0Ne : (u0 == uIdx) = false := by rw [hu0]; exact Bool.eq_false_iff.mpr hT
        rw [show clearTargetPrinSecSign uIdx u0 (erasePrincipalEntryFg uIdx u0 uEntry) = uEntry by
          unfold clearTargetPrinSecSign erasePrincipalEntryFg; simp [hu0Ne]]
        have hNotL := hNotLOf fun h => False.elim (hNe h)
        refine hCont _ _ _ ?_ (fgM5Recv_inv_step w { stGhost with base := { stGhost.base with principals := mkCorr stGhost.base.principals } }
          (hSim := by rw [w.simEq]; simp only [mkCorr, clearAuthSecSign, clearAuthSecSignBase, List.map_map]
                      congr 3; funext ⟨idx, e⟩; dsimp only [Function.comp_def]; unfold clearTargetPrinSecSign
                      by_cases h1 : (idx == uIdx) = true <;> by_cases h2 : (idx == u.val) = true <;> simp [h1, h2])
          (hBase := { w.baseRel with principals_eq := (by
              dsimp only [mkCorr]; rw [w.baseRel.principals_eq]; simp only [erasePrincipalsOptFg, ↓reduceIte, erasePrincipalsFg, List.map_map]
              congr 1; funext ⟨idx, e⟩; dsimp only [Function.comp_def]; unfold erasePrincipalEntryFg
              by_cases h1 : (idx == uIdx) = true <;> by_cases h2 : (idx == u.val) = true <;> simp [h1, h2]) })
          (hEc := ⟨(validPrincipals_map_corrupted S P u.val tr.mst.hyb.base.principals w.validEc.1).1, w.validEc.2⟩)
          (hPr := fun kv hkv => by
            rcases List.mem_map.mp hkv with ⟨⟨idx, e⟩, heMem, hEq⟩
            by_cases h1 : (idx == u.val) = true <;> simp only [h1, ↓reduceIte, Bool.false_eq_true] at hEq <;> (subst hEq; exact w.prins (idx, e) heMem))
          (hLF := hNotL))
        unfold deadAndUnlatchedM5Dh1 deadAuthM5Dh1; rw [hNotL, Bool.not_false, Bool.and_true]
        dsimp only; rw [find?_map_corrupt]; unfold deadAuthM5Dh1 at hDeadF
        cases hF0 : tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == uIdx) with
        | none => rfl
        | some p0 =>
          rw [hF0] at hDeadF; rcases p0 with ⟨idx0, _⟩
          have hidx0 : idx0 = uIdx := beq_iff_eq.mp (List.find?_some (p := fun (x : Nat × PrincipalEntry) => x.1 == uIdx) hF0)
          subst hidx0; dsimp only [Option.map]; rw [beq_eq_false_iff_ne.mpr hNe]; exact hDeadF
  | _ => simp at hq

private theorem fgAuthM5RecvStepCoupling_genSPK (hq : q matches .genSPK ..) :
    FgM5StepCpl S b P hP uIdx bIdx uSk vSk huSk hvSk q remT remS remR tr st k1 k2 := by
  intro hDF hInv _ _ hCont _ _
  have hInv0 := hInv
  obtain ⟨_, hNotCorrSim⟩ := fgM5Recv_notCorrSim hDF hInv
  rcases hInv with ⟨stGhost, w⟩
  have hUnch : ∀ r, 𝒟[k1 (r, tr)] {true} ≤ 𝒟[k2 (r, st)] {true} := fun r =>
    hCont r tr st hDF (fgM5Recv_inv_mono hInv0 (Nat.le_succ _) (Nat.sub_le _ _) (Nat.sub_le _ _))
  unfold fgAuthM5RecvStepHaltPure; simp only [hNotCorrSim, Bool.false_eq_true, ↓reduceIte]
  cases q with
  | genSPK u j =>
    have hSpkAnyEq : st.sim.base.spkBundles.any (fun (k, _) => k == (u.val, j.val)) =
        tr.mst.hyb.base.spkBundles.any (fun (k, _) => k == (u.val, j.val)) := by
      rw [w.simEq, clearAuthSecSign_base_spkBundles, w.baseRel.spkBundles_eq, any_idx_eraseSpkBundlesFg]
    have hPrinFind := fgM5Recv_prinFind w.simEq w.baseRel.principals_eq u.val
    unfold authM5G4TracePreStep fgPreAuthGenSPK fgAuthM5RecvStepPure fgAuthGenSPK1KeyPure AuthDh3.fgAuthStepPure
    simp only [StateT.run_bind, StateT.run_get, Bool.true_and, hSpkAnyEq, hPrinFind, bind_assoc, pure_bind]
    cases hAny : tr.mst.hyb.base.spkBundles.any (fun (k, _) => k == (u.val, j.val))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hFU : tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
      | none =>
        by_cases hT : (u.val == uIdx) = true <;>
          (simp only [hT, ↓reduceIte, Bool.false_eq_true, Option.map_none, StateT.run_pure, pure_bind]; exact hUnch .noneResp)
      | some pu =>
        rcases pu with ⟨u0, uEntry⟩; dsimp only [Option.map]
        have huMem := List.mem_of_find?_eq_some hFU
        have hu0 : u0 = u.val := beq_iff_eq.mp (List.find?_some (p := fun (x : Nat × PrincipalEntry) => x.1 == u.val) hFU)
        let mkEntry (signSk spkSkStore spkPk rSpk seedKem rPq : Bytes) : SpkBundleEntry :=
          let pq := P.kemKeyGen seedKem
          { spkSk := spkSkStore, spkPk := spkPk, spkSig := P.sigSign signSk (encodeEC spkPk) rSpk,
            pqspkSk := pq.2, pqspkPk := pq.1, pqspkSig := P.sigSign signSk (encodeKEM pq.1) rPq }
        let mkOut (bE : SpkBundleEntry) : PreKeyBundleInput :=
          ⟨uEntry.ikAPk, UInt32.ofNat j.val, bE.spkPk, bE.spkSig, none, UInt32.ofNat j.val, bE.pqspkPk, bE.pqspkSig⟩
        let lhsT (signSk spkSk : Bytes) : ProbComp Bool :=
          sampleRandom64 >>= fun rSpk => sampleRandom64 >>= fun seedKem => sampleRandom64 >>= fun rPq =>
            let bE := mkEntry signSk spkSk (P.x25519Base spkSk) rSpk seedKem rPq
            k1 (.bundleResp (mkOut bE), { tr with mst := { tr.mst with hyb := { tr.mst.hyb with base :=
              { tr.mst.hyb.base with spkBundles := ((u.val, j.val), bE) :: tr.mst.hyb.base.spkBundles } } } })
        let rhsT (signSk spkSkStore spkPk : Bytes) (budget' : ℕ) : ProbComp Bool :=
          sampleRandom64 >>= fun rSpk => sampleRandom64 >>= fun seedKem => sampleRandom64 >>= fun rPq =>
            let bE := mkEntry signSk spkSkStore spkPk rSpk seedKem rPq
            k2 (.bundleResp (mkOut bE), { st with
              sim := { st.sim with base := { st.sim.base with spkBundles := ((u.val, j.val), bE) :: st.sim.base.spkBundles } }
              sigBudget := budget' })
        have hBranch : ∀ (signSk : Bytes) (budget' : ℕ),
            (∀ bE : SpkBundleEntry, 2 * min S.N_spk_tot S.N_recv ≤
              (bundleSignedMessages uIdx (((u.val, j.val), bE) :: tr.mst.hyb.base.spkBundles)).length + 2 * budget') →
            𝒟[(if spkBundleFlatIdx S u j == bIdx then pure vSk else sampleScalar32) >>= lhsT signSk] {true} ≤
            𝒟[sampleScalar32 >>= fun spkSk =>
              rhsT signSk (if FgGapDh.spkBundleFlatIdx S u j == bIdx then [] else spkSk)
                (if FgGapDh.spkBundleFlatIdx S u j == bIdx then P.x25519Base vSk else P.x25519Base spkSk) budget'] {true} := fun signSk budget' hBud => by
          have hClose : ∀ (spkSk spkSkStore : Bytes), spkSk.length = 32 →
              ((spkBundleFlatIdxVal S (u.val, j.val) == bIdx) = true → spkSk = vSk) →
              (∀ rSpk seedKem rPq, eraseSpkBundleEntryFg S bIdx (u.val, j.val)
                (mkEntry signSk spkSk (P.x25519Base spkSk) rSpk seedKem rPq) =
                mkEntry signSk spkSkStore (P.x25519Base spkSk) rSpk seedKem rPq) →
              𝒟[lhsT signSk spkSk] {true} ≤ 𝒟[rhsT signSk spkSkStore (P.x25519Base spkSk) budget'] {true} :=
            fun spkSk spkSkStore hSpkLen hSpkTgt hErase =>
            evalDist_bind_true_mono_of_support sampleRandom64 _ _ fun rSpk _ =>
              evalDist_bind_true_mono_of_support sampleRandom64 _ _ fun seedKem _ =>
                evalDist_bind_true_mono_of_support sampleRandom64 _ _ fun rPq _ => by
            let bE := mkEntry signSk spkSk (P.x25519Base spkSk) rSpk seedKem rPq
            dsimp only; rw [← hErase rSpk seedKem rPq, show mkOut (eraseSpkBundleEntryFg S bIdx (u.val, j.val) bE) = mkOut bE by
              unfold mkOut eraseSpkBundleEntryFg; split_ifs <;> rfl]
            exact hCont _ _ _ hDF (fgM5Recv_inv_step w
              { stGhost with base := { stGhost.base with spkBundles := ((u.val, j.val), eraseSpkBundleEntryFg S bIdx (u.val, j.val) bE) :: stGhost.base.spkBundles } }
              (hSim := by rw [w.simEq]; rfl) (hBase := { w.baseRel with spkBundles_eq := by rw [w.baseRel.spkBundles_eq]; rfl })
              (hEc := ⟨w.validEc.1, (validSpkBundles_cons S u j bE tr.mst.hyb.base.spkBundles w.validEc.2.1 hAny).1, w.validEc.2.2⟩)
              (hSpk := fun kv hkv => (List.mem_cons.mp hkv).elim (fun h => by subst h; exact ⟨hSpkLen, rfl, hSpkTgt⟩) (w.spks kv))
              (hBud := hBud bE))
          by_cases hTgtB : (spkBundleFlatIdx S u j == bIdx) = true
          · have hTgtB' : (FgGapDh.spkBundleFlatIdx S u j == bIdx) = true := hTgtB
            have hTgtVal : FgGapDh.spkBundleFlatIdxVal S (u.val, j.val) = bIdx := by
              simpa [FgGapDh.spkBundleFlatIdxVal, spkBundleFlatIdx] using beq_iff_eq.mp hTgtB
            simp only [hTgtB, hTgtB', ↓reduceIte, pure_bind]; rw [evalDist_sampleScalar32_const]
            exact hClose vSk [] hvSk (fun _ => rfl) fun _ _ _ => by unfold eraseSpkBundleEntryFg mkEntry; simp [hTgtVal]
          · have hTgtBF := Bool.eq_false_iff.mpr hTgtB
            have hTgtBF' : (FgGapDh.spkBundleFlatIdx S u j == bIdx) = false := hTgtBF
            have hTgtValNe : (FgGapDh.spkBundleFlatIdxVal S (u.val, j.val) == bIdx) = false := by
              simpa [FgGapDh.spkBundleFlatIdxVal, spkBundleFlatIdx] using hTgtBF
            simp only [hTgtBF, hTgtBF', Bool.false_eq_true, ↓reduceIte]
            exact evalDist_bind_true_mono_of_support sampleScalar32 _ _ fun spkSk hSpk =>
              hClose spkSk spkSk (length_of_mem_support_sampleScalar32 hSpk)
                (fun h => by change (FgGapDh.spkBundleFlatIdxVal S (u.val, j.val) == bIdx) = true at h; rw [hTgtValNe] at h; cases h)
                fun _ _ _ => by unfold eraseSpkBundleEntryFg; simp [hTgtValNe]
        by_cases hT : (u.val == uIdx) = true
        · have hBudgetPos : 0 < st.sigBudget := by
            have hLen := bundleSignedMessages_length_add_two_le S u j
              { spkSk := [], spkPk := [], spkSig := [], pqspkSk := [], pqspkPk := [], pqspkSig := [] }
              tr.mst.hyb.base.spkBundles w.validEc.2.1 hAny
            rw [beq_iff_eq.mp hT] at hLen; have := w.sigBudget; omega
          have hSignU : uEntry.secIKAsign = uSk :=
            (w.prins (u0, uEntry) huMem).2.2.1.trans ((w.prins (u0, uEntry) huMem).2.2.2 (by rw [hu0]; exact hT))
          simp only [hT, ↓reduceIte, beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hBudgetPos), Bool.false_eq_true,
            clearTargetPrinSecSign_ikAPk, erasePrincipalEntryFg_ikAPk, hSignU, sampleKemKeyGen,
            StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
          exact hBranch uSk (st.sigBudget - 1) fun _ => by
            rw [beq_iff_eq.mp hT, bundleSignedMessages_cons_eq, List.length_cons, List.length_cons]
            have := w.sigBudget; omega
        · have hu0Ne : (u0 == uIdx) = false := by rw [hu0]; exact Bool.eq_false_iff.mpr hT
          simp only [hT, Bool.false_eq_true, ↓reduceIte,
            show clearTargetPrinSecSign uIdx u0 (erasePrincipalEntryFg uIdx u0 uEntry) = uEntry by
              unfold clearTargetPrinSecSign erasePrincipalEntryFg; simp [hu0Ne],
            sampleKemKeyGen, StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
            StateT.run_pure, bind_assoc, pure_bind]
          exact hBranch uEntry.secIKAsign st.sigBudget fun _ => by
            rw [bundleSignedMessages_cons_of_ne uIdx u.val j.val _ _ (Bool.eq_false_iff.mpr hT)]; exact w.sigBudget
    · by_cases hT : (u.val == uIdx) = true <;>
        (simp only [hT, ↓reduceIte, Bool.false_eq_true, StateT.run_pure, pure_bind]; exact hUnch .noneResp)
  | _ => simp at hq

private theorem fgAuthM5RecvStepCoupling_simple
    (hq : q matches .genOPK .. ∨ q matches .roQuery .. ∨ q matches .roRootQuery .. ∨
      q matches .revealDhSecrets ∨ q matches .registerKey ..) :
    FgM5StepCpl S b P hP uIdx bIdx uSk vSk huSk hvSk q remT remS remR tr st k1 k2 := by
  intro hDF hInv _ _ hCont _ _
  let R := FgSlotReps.ofDh1 P hP uSk vSk huSk hvSk
  have hInv0 := hInv
  obtain ⟨_, hNotCorrSim⟩ := fgM5Recv_notCorrSim hDF hInv
  rcases hInv with ⟨stGhost, w⟩
  have hUnch : ∀ r, 𝒟[k1 (r, tr)] {true} ≤ 𝒟[k2 (r, st)] {true} := fun r =>
    hCont r tr st hDF (fgM5Recv_inv_mono hInv0 (Nat.le_succ _) (Nat.sub_le _ _) (Nat.sub_le _ _))
  unfold fgAuthM5RecvStepHaltPure; simp only [hNotCorrSim, Bool.false_eq_true, ↓reduceIte]
  cases q with
  | initPrin _ | corruptIK _ | genSPK _ _ | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ =>
    simp at hq
  | genOPK u j o =>
    unfold authM5G4TracePreStep authM5G4TraceStep authM5Step pqxdhAuthImpl1KeyG fgAuthM5RecvStepPure AuthDh3.fgAuthStepPure
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, bind_assoc, pure_bind]
    have hOpkAnyEq : st.sim.base.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val)) =
        tr.mst.hyb.base.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val)) := by
      rw [w.simEq, clearAuthSecSign_base_opkEntries, w.baseRel.opkEntries_eq]
    rw [hOpkAnyEq]
    cases hAny : tr.mst.hyb.base.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val))
    · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
        monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
      refine evalDist_bind_true_mono_of_support sampleScalar32 _ _ fun opkSk hSk => ?_
      let oEntry : OpkEntry := { opkSk := opkSk, opkPk := P.x25519Base opkSk, consumed := false }
      exact hCont _ _ _ hDF (fgM5Recv_inv_step w
        { stGhost with base := { stGhost.base with opkEntries := ((u.val, j.val, o.val), oEntry) :: stGhost.base.opkEntries } }
        (hSim := by rw [w.simEq]; rfl)
        (hBase := { w.baseRel with opkEntries_eq := by rw [w.baseRel.opkEntries_eq] })
        (hEc := ⟨w.validEc.1, w.validEc.2.1, (validOpkEntries_cons S u j o oEntry
          tr.mst.hyb.base.opkEntries w.validEc.2.2.1 hAny).1, w.validEc.2.2.2⟩)
        (hOpk := fun kv hkv => (List.mem_cons.mp hkv).elim (fun h => h ▸ ⟨length_of_mem_support_sampleScalar32 hSk, rfl⟩) (w.opks kv)))
    · simp only [↓reduceIte, StateT.run_pure, pure_bind]; exact hUnch .noneResp
  | roQuery secrets =>
    unfold authM5G4TracePreStep authM5G4TraceStep authM5Step pqxdhAuthImpl1KeyG fgAuthM5RecvStepPure AuthDh3.fgAuthStepPure
    simp only [Bool.false_and, Bool.false_eq_true, Bool.not_true, ↓reduceIte, StateT.run_bind,
      StateT.run_get, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
    rw [w.simEq]
    have hRoClear : fgRoQueryAuthPure P P.isValidDhTriple b.q_total secrets (clearAuthSecSign uIdx stGhost) =
        (fgRoQueryAuthPure P P.isValidDhTriple b.q_total secrets stGhost >>= fun p => pure (p.1, clearAuthSecSign uIdx p.2)) := by
      unfold fgRoQueryAuthPure; simp only [clearAuthSecSign_advRoLog, clearAuthSecSign_fgL, clearAuthSecSign_rawRoCache]
      cases parseRoSecrets secrets with
      | none => cases stGhost.rawRoCache.find? (fun (s, _) => s == secrets) <;> simp [clearAuthSecSign]
      | some _ => simp [clearAuthSecSign]
    rw [hRoClear, bind_assoc]
    rcases fgRoQueryAuthPure_eq_or_sample (hst := { base := tr.mst.hyb.base }) R w.cache
      (secrets := secrets) with ⟨dk, hEval, hFg⟩ | ⟨newRaw, newFgL, hEval, hFg, hStep⟩
    · rw [hEval, hFg]; simp only [pure_bind]
      exact hCont (.drKeyResp dk) _ _ hDF
        (fgM5Recv_inv_step w { stGhost with advRoLog := secrets :: stGhost.advRoLog } (hSim := rfl)
          (hAdv := ⟨by dsimp; rw [w.advEq.1], w.advEq.2⟩))
    · rw [hEval, hFg]; simp only [bind_assoc, pure_bind]
      refine evalDist_bind_true_mono_of_support sampleDRKey96 _ _ fun dk _ => ?_
      rcases hStep dk (by have := w.fgLen; omega) with ⟨hLenNew, hCacheNew⟩
      exact hCont (.drKeyResp dk) _ _ hDF (fgM5Recv_inv_step w
        { stGhost with fgL := newFgL dk, rawRoCache := newRaw dk, advRoLog := secrets :: stGhost.advRoLog }
        (hSim := rfl) (hAdv := ⟨by dsimp; rw [w.advEq.1], w.advEq.2⟩) (hC := hCacheNew)
        (hFgL := by have := w.fgLen; dsimp; omega))
  | roRootQuery rk dh =>
    unfold authM5G4TracePreStep authM5G4TraceStep authM5Step pqxdhAuthImpl1KeyG fgAuthM5RecvStepPure AuthDh3.fgAuthStepPure
    simp only [Bool.false_and, Bool.false_eq_true, Bool.not_true, ↓reduceIte, StateT.run_bind,
      StateT.run_get, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
    rw [w.simEq]
    have hRootClear : fgRoRootQueryAuthPure P P.isValidDhTriple b.q_total rk dh (clearAuthSecSign uIdx stGhost) =
        (fgRoRootQueryAuthPure P P.isValidDhTriple b.q_total rk dh stGhost >>=
          fun p => pure (p.1, clearAuthSecSign uIdx p.2)) := by
      unfold fgRoRootQueryAuthPure; simp only [clearAuthSecSign_fgRootL, bind_assoc, pure_bind]; rfl
    rw [hRootClear, bind_assoc]
    rcases fgRoRootQueryAuthPure_eq_or_sample (hst := { base := tr.mst.hyb.base }) hP hvSk w.rootCache
      (rk := rk) (dh := dh) with ⟨rk1, ck1_0, hEval, hFg⟩ | ⟨hEval, hFg, hStep⟩
    · rw [hEval, hFg]; simp only [pure_bind]
      exact hCont (.rootKdfResp rk1 ck1_0) _ _ hDF (fgM5Recv_inv_step w stGhost (hSim := rfl))
    · rw [hEval, hFg]; simp only [bind_assoc, pure_bind]
      refine evalDist_bind_true_mono_of_support sampleBytes32 _ _ fun rk1 _ =>
        evalDist_bind_true_mono_of_support sampleBytes32 _ _ fun ck1_0 _ => ?_
      exact hCont (.rootKdfResp rk1 ck1_0) _ _ hDF (fgM5Recv_inv_step w
        { stGhost with fgRootL := { rk := rk, dhPos := mkSecretPosPure P dh, rk1 := rk1, ck1_0 := ck1_0 } :: stGhost.fgRootL }
        (hSim := rfl) (hRC := hStep rk1 ck1_0 (by have := w.rootLen; omega)))
  | revealDhSecrets =>
    unfold authM5G4TracePreStep authM5G4TraceStep authM5Step pqxdhAuthImpl1KeyG fgAuthM5RecvStepPure AuthDh3.fgAuthStepPure
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind]
    exact hUnch .noneResp
  | registerKey sk =>
    unfold authM5G4TracePreStep authM5G4TraceStep authM5Step pqxdhAuthImpl1KeyG fgAuthM5RecvStepPure AuthDh3.fgAuthStepPure
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, bind_assoc, pure_bind]
    unfold registerAdvKey
    by_cases hLen : (sk.length != 32) = true
    · simp only [hLen, ↓reduceIte, StateT.run_pure, pure_bind]; exact hUnch .noneResp
    · have hSkLen : sk.length = 32 := by simpa using hLen
      simp only [hLen, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
      let pk := P.x25519Base sk
      exact hCont (.pkResp pk) _ _ hDF (fgM5Recv_inv_step w
        { stGhost with base := { stGhost.base with advKeys := (P.pow8 pk, pk) :: stGhost.base.advKeys }
                       advKeyPows := (sk, P.pow8 pk) :: stGhost.advKeyPows }
        (hSim := by rw [w.simEq]; rfl)
        (hAdv := ⟨w.advEq.1, by simp [w.advEq.2.1, pk],
          fun kv hkv => (List.mem_cons.mp hkv).elim (fun h => by subst h; exact ⟨hSkLen, rfl⟩) (w.advEq.2.2 kv)⟩))

private theorem fgAuthM5RecvSend_afterKem {stGhost : FgAuthSimState S}
    (hDF : deadAndUnlatchedM5Dh1 uIdx bIdx tr = false)
    (w : FgAuthM5RecvSimInvAt S b P hP uIdx bIdx uSk vSk huSk hvSk (remT + 1) remS remR stGhost tr st)
    (hSendQ : isAuthSendQuery (.inr q)) (hSPos : 0 < remS) (_hRecvF : ¬ isAuthRecvQuery (.inr q))
    (hCont : ∀ r tr' st', deadAndUnlatchedM5Dh1 uIdx bIdx tr' = false →
      FgAuthM5RecvSimInv S b P hP uIdx bIdx uSk vSk huSk hvSk remT
        (remS - if isAuthSendQuery (.inr q) then 1 else 0)
        (remR - if isAuthRecvQuery (.inr q) then 1 else 0) tr' st' →
      𝒟[k1 (r, tr')] {true} ≤ 𝒟[k2 (r, st')] {true})
    (sid : SessionId S) (hIsSend : IsSendSessionId S sid)
    (h2F : tr.mst.hyb.base.usedSendSessions.contains sid = false)
    (u : Fin S.N_id) (u0 : ℕ) (uEntry : PrincipalEntry)
    (huProps : uEntry.secIKA0.length = 32 ∧ uEntry.ikAPk = P.x25519Base uEntry.secIKA0 ∧
      ((u0 == uIdx) = true → uEntry.secIKA0 = uSk))
    (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (peer? : Option (ℕ × PrincipalEntry)) (isFr isSm : Bool) (hSm : peer?.isSome = isSm)
    (msgPlain : Bytes) (spkHon opkHon pqspkHon : Bool)
    (ekASk kemCoins ephASk spqrCoins ss kemCt : Bytes)
    (hEkLen : ekASk.length = 32) (hEphLen : ephASk.length = 32)
    (hEnc : P.kemEncaps bundle.pqspkB kemCoins = some (ss, kemCt))
    (hSpkReg : (isGameSpk P tr.mst.hyb.base.spkBundles bundle.spkB ||
      isAdvRegistered P tr.mst.hyb.base.advKeys bundle.spkB) = true) :
    let uEntrySim := clearTargetPrinSecSign uIdx u0 (erasePrincipalEntryFg uIdx u0 uEntry)
    let spkHonIdeal := checkBundleSpkHonIdeal P tr.mst.hyb.base.principals tr.mst.hyb.base.spkBundles bundle
    let isIdealSend : Bool := isFr || (isSm && spkHonIdeal && pqspkHon)
    let sendRecs' := if isIdealSend then tr.sendRecs else (u.val, bundle.spkB) :: tr.sendRecs
    let secrets := buildSecrets (P.x25519 uEntry.secIKA0 bundle.spkB)
      (P.x25519 ekASk bundle.ikB) (P.x25519 ekASk bundle.spkB)
      (bundle.opkB?.map (fun (_, opkPk) => P.x25519 ekASk opkPk)) ss
    𝒟[(do
      let (drKey, roCache') ←
        if isIdealSend then do let dk ← sampleDRKey96; pure (dk, tr.mst.hyb.base.roCache)
        else evalHkdfOrRo true P tr.mst.hyb.base.roCache secrets
      let ((rk1, ck1_0), rootRoCache') ←
        if isIdealSend then do let r ← sampleBytes32; let c ← sampleBytes32; pure ((r, c), tr.mst.hyb.base.rootRoCache)
        else evalRootKdfOrRo true P tr.mst.hyb.base.rootRoCache drKey.rootKey (P.x25519 ephASk bundle.spkB)
      let (mkSeed, ck1_1) ←
        if isIdealSend then do let ms ← sampleBytes32; let cn ← sampleBytes32; pure (ms, cn)
        else pure (P.chainKdfSeed ck1_0, P.chainKdfNext ck1_0)
      let some (_, spqrSalt?, pqRatchetMsg) := P.spqrInitSend drKey.pqrKey spqrCoins
        | return (.noneResp, { tr with mst := { tr.mst with hyb := { tr.mst.hyb with base :=
            { tr.mst.hyb.base with roCache := roCache', rootRoCache := rootRoCache' } } }, sendRecs := sendRecs' })
      let deriveMessageKeys ←
        if isIdealSend then sampleMessageKeys80 else pure (P.deriveMsgKeys mkSeed spqrSalt?)
      let ad := firstMsgAD uEntry.ikAPk bundle.ikB (P.x25519Base ephASk) pqRatchetMsg
      let (resp, mst') := finishAuthM5Send P sid uEntry peer? isFr isIdealSend bundle m0 m1
        ekASk (P.x25519Base ekASk) ss kemCt ephASk (P.x25519Base ephASk) spkHon opkHon pqspkHon
        drKey rk1 ck1_0 mkSeed ck1_1 spqrSalt? pqRatchetMsg deriveMessageKeys ad
        (P.aeadEnc deriveMessageKeys ad msgPlain) msgPlain roCache' rootRoCache' tr.mst
      return (resp, { tr with mst := mst', sendRecs := sendRecs' })) >>= k1] {true} ≤
    𝒟[fgAuthM5RecvSendTailPure S P P.isValidDhTriple b.q_total sid u uEntrySim isSm isFr isIdealSend
        bundle m0 m1 ekASk ephASk spqrCoins ss kemCt spkHon pqspkHon msgPlain st >>= k2] {true} := by
  let R := FgSlotReps.ofDh1 P hP uSk vSk huSk hvSk
  have hLengths := validAuthEc_lengths_le_fg S P tr.mst.hyb.base w.validEc
  dsimp only; unfold fgAuthM5RecvSendTailPure
  have hFinishSend : ∀ (isId : Bool) (drKey : DRKey) (rk1 ck1_0 mkSeed ck1_1 : Bytes)
      (spqrSalt? : Option Bytes) (pqRatchetMsg : Bytes) (mk : MessageKeys)
      (roCache' : List (Bytes × DRKey)) (rootRoCache' : List ((Bytes × Bytes) × (Bytes × Bytes)))
      (fgL' : List FgPatchEntry) (fgRootL' : List FgRootEntry)
      (_ : FgCacheRel R b.q_total fgL' stGhost.rawRoCache roCache')
      (_ : FgRootCacheRel P vSk b.q_total fgRootL' rootRoCache')
      (_ : fgL'.length ≤ stGhost.fgL.length + 1) (_ : fgRootL'.length ≤ stGhost.fgRootL.length + 1),
      let ad := firstMsgAD uEntry.ikAPk bundle.ikB (P.x25519Base ephASk) pqRatchetMsg
      let r1 := finishAuthM5Send P sid uEntry peer? isFr isId bundle m0 m1 ekASk
        (P.x25519Base ekASk) ss kemCt ephASk (P.x25519Base ephASk) spkHon opkHon pqspkHon
        drKey rk1 ck1_0 mkSeed ck1_1 spqrSalt? pqRatchetMsg mk ad (P.aeadEnc mk ad msgPlain)
        msgPlain roCache' rootRoCache' tr.mst
      let sRecs1 := if isId then tr.sendRecs else (u.val, bundle.spkB) :: tr.sendRecs
      let sRecs2 := if isId then st.sendRecs else (u.val, bundle.spkB) :: st.sendRecs
      let uEntrySim := clearTargetPrinSecSign uIdx u0 (erasePrincipalEntryFg uIdx u0 uEntry)
      let r2 := finishFgM5RecvSendPure P sid uEntrySim isSm isFr bundle m0 m1 ekASk
        (P.x25519Base ekASk) kemCt ephASk (P.x25519Base ephASk) spkHon pqspkHon
        drKey rk1 ck1_0 mkSeed ck1_1 spqrSalt? pqRatchetMsg mk msgPlain isId fgL' fgRootL' sRecs2 st
      𝒟[k1 (r1.1, { tr with mst := r1.2, sendRecs := sRecs1 })] {true} ≤ 𝒟[k2 r2] {true} := by
    intro isId drKey rk1 ck1_0 mkSeed ck1_1 spqrSalt? pqRatchetMsg mk roCache' rootRoCache'
      fgL' fgRootL' hC' hRC' hFL' hRL'
    dsimp only; unfold finishAuthM5Send finishFgM5RecvSendPure; dsimp only
    simp only [clearTargetPrinSecSign_ikAPk, erasePrincipalEntryFg_ikAPk, hSm]
    let sessEntry : AuthInitiatorEntry S := {
      sid := sid, peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB,
      peerOpkPk? := bundle.opkB?.map Prod.snd, peerPqspkPk := bundle.pqspkB,
      spkHonest := spkHon, opkHonest := false, pqspkHonest := pqspkHon,
      ekASk := ekASk, ephASk := ephASk, fresh := isFr, challenged := isFr && (m0 != m1) }
    cases isSm <;> (
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine hCont _ _ _ hDF (fgM5Recv_inv_step w
        { stGhost with
          base := { stGhost.base with sessions := sessEntry :: stGhost.base.sessions
                                      usedSendSessions := sid :: stGhost.base.usedSendSessions }
          fgL := fgL', fgRootL := fgRootL' }
        (hSim := by rw [w.simEq]; simp [clearAuthSecSign, clearAuthSecSignBase, w.baseRel.usedSendSessions_eq, sessEntry])
        (hBase := { w.baseRel with
          sessions_eq := by dsimp only; rw [w.baseRel.sessions_eq]; unfold eraseAuthSessionsOptFg eraseAuthSessionEntryOptFg; simp [sessEntry]
          usedSendSessions_eq := by dsimp only; rw [w.baseRel.usedSendSessions_eq] })
        (hId := by cases isId <;> simp [w.idealEq]) (hSnd := by cases isId <;> simp [w.sendEq])
        (hC := hC') (hRC := hRC') (hFgL := by have := w.fgLen; dsimp; omega) (hRtL := by have := w.rootLen; dsimp; omega)
        (hSL := by have := w.sendLen; cases isId <;> simp only [hSendQ, ↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega)
        (hIL := by have := w.idealLen; cases isId <;> simp only [hSendQ, ↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega)
        (hEc := AuthDh3.validAuthEcFg_cons_session w.validEc hIsSend h2F rfl rfl rfl rfl rfl rfl)
        (hSess := fun s hs => (List.mem_cons.mp hs).elim (fun h => by subst h; exact ⟨hEkLen, hEphLen⟩) (w.sess s))))
  cases hId : (isFr || (isSm && checkBundleSpkHonIdeal P tr.mst.hyb.base.principals
      tr.mst.hyb.base.spkBundles bundle && pqspkHon))
  · simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind,
      clearTargetPrinSecSign_ikAPk, clearTargetPrinSecSign_secIKA0, erasePrincipalEntryFg_ikAPk]
    rw [w.simEq]; dsimp only [clearAuthSecSign_base_spkBundles, clearAuthSecSign_advKeyPows,
      clearAuthSecSign_fgL, clearAuthSecSign_fgRootL]
    rw [w.baseRel.spkBundles_eq]
    have hTup : FgTupleRel R
        (computeTwoSideOrPairPosPure P (erasePrincipalEntryFg uIdx u0 uEntry).secIKA0
          (lookupSpkSkTake S P (eraseSpkBundlesFg S bIdx tr.mst.hyb.base.spkBundles) stGhost.advKeyPows bundle.spkB)
          uEntry.ikAPk bundle.spkB)
        (computeTwoSideOrPairPosPure P ekASk [] (P.x25519Base ekASk) bundle.ikB)
        (computeTwoSideOrPairPosPure P ekASk [] (P.x25519Base ekASk) bundle.spkB)
        (computeOptPosPure P ekASk (P.x25519Base ekASk) (bundle.opkB?.map (fun (_, opkPk) => ([], opkPk))))
        (P.x25519 uEntry.secIKA0 bundle.spkB) (P.x25519 ekASk bundle.ikB)
        (P.x25519 ekASk bundle.spkB) (bundle.opkB?.map (fun (_, opkPk) => P.x25519 ekASk opkPk)) ss :=
      ⟨computeTwoSideOrPairPosPure_erasePrin_lookupSpkSkTake_fgPosRightRep S P hP uIdx bIdx
          uSk vSk tr.mst.hyb.base.spkBundles stGhost.advKeyPows tr.mst.hyb.base.advKeys
          u0 uEntry bundle.spkB huProps w.spks hLengths.2.1 w.advEq.2.1 w.advEq.2.2 hSpkReg,
        by rw [computeTwoSideOrPairPosPure_left_len32 P ekASk [] (P.x25519Base ekASk) bundle.ikB hEkLen]
           exact R.sec2 _ (hP.toWellFormedPrimitivesδ.x25519_len _ _),
        by rw [computeTwoSideOrPairPosPure_left_len32 P ekASk [] (P.x25519Base ekASk) bundle.spkB hEkLen]
           exact R.sec3 _ (hP.toWellFormedPrimitivesδ.x25519_len _ _),
        computeOptPosPure_left_len32_fgOptRightRep P hP.toWellFormedPrimitivesδ vSk ekASk
          (P.x25519Base ekASk) hEkLen bundle.opkB?,
        (hP.toWellFormedPrimitivesδ.kemEncaps_len _ _ _ _ hEnc).1⟩
    refine AuthDh3.couple_fgPatch_and_fgRootPatch P hP R hvSk w.cache w.rootCache
      (by have := w.fgLen; omega) (by have := w.rootLen; omega) hTup (fgRootPosRep_mkSecret P vSk _) _ _
      fun drKey rk1 ck1_0 roCache' rootRoCache' fgL' fgRootL' hCache' hRootCache' hFgLen' hRootLen' => ?_
    dsimp only
    cases P.spqrInitSend drKey.pqrKey spqrCoins with
    | none =>
      simp only [pure_bind]
      exact hCont .noneResp _ _ hDF (fgM5Recv_inv_step w { stGhost with fgL := fgL', fgRootL := fgRootL' }
        (hSim := by simp [clearAuthSecSign, clearAuthSecSignBase]) (hSnd := by dsimp only; rw [w.sendEq])
        (hC := hCache') (hRC := hRootCache') (hFgL := by have := w.fgLen; dsimp; omega)
        (hRtL := by have := w.rootLen; dsimp; omega))
    | some sp =>
      rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩; simp only [pure_bind]
      simpa only [Bool.false_eq_true, ↓reduceIte] using
        hFinishSend false drKey rk1 ck1_0 (P.chainKdfSeed ck1_0) (P.chainKdfNext ck1_0)
          spqrSalt? pqRatchetMsg (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?)
          roCache' rootRoCache' fgL' fgRootL' hCache' hRootCache' hFgLen' hRootLen'
  · simp only [↓reduceIte, bind_assoc, pure_bind]
    refine evalDist_bind_true_mono_of_support sampleDRKey96 _ _ fun drKey _ =>
      evalDist_bind_true_mono_of_support sampleBytes32 _ _ fun rk1 _ =>
        evalDist_bind_true_mono_of_support sampleBytes32 _ _ fun ck1_0 _ =>
          evalDist_bind_true_mono_of_support sampleBytes32 _ _ fun mkSeed _ =>
            evalDist_bind_true_mono_of_support sampleBytes32 _ _ fun ck1_1 _ => ?_
    cases P.spqrInitSend drKey.pqrKey spqrCoins with
    | none =>
      simp only [pure_bind]
      exact hCont .noneResp tr st hDF (fgM5Recv_inv_mono ⟨stGhost, w⟩ (Nat.le_succ _) (Nat.sub_le _ _) (Nat.sub_le _ _))
    | some sp =>
      rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩; dsimp only; simp only [bind_assoc]
      refine evalDist_bind_true_mono_of_support sampleMessageKeys80 _ _ fun mk _ => ?_
      simp only [pure_bind]
      have hRes := hFinishSend true drKey rk1 ck1_0 mkSeed ck1_1 spqrSalt? pqRatchetMsg mk
        tr.mst.hyb.base.roCache tr.mst.hyb.base.rootRoCache stGhost.fgL stGhost.fgRootL
        w.cache w.rootCache (Nat.le_succ _) (Nat.le_succ _)
      simpa only [w.simEq, clearAuthSecSign_fgL, clearAuthSecSign_fgRootL, ↓reduceIte] using hRes

private theorem fgAuthM5RecvStepCoupling_send (hq : q matches .sendOPK .. ∨ q matches .sendNoOPK ..) :
    FgM5StepCpl S b P hP uIdx bIdx uSk vSk huSk hvSk q remT remS remR tr st k1 k2 := by
  intro hDF hInv hSendPos _ hCont _ _
  let R := FgSlotReps.ofDh1 P hP uSk vSk huSk hvSk
  have hInv0 := hInv
  obtain ⟨_, hNotCorrSim⟩ := fgM5Recv_notCorrSim hDF hInv
  rcases hInv with ⟨stGhost, w⟩
  have hLengths := validAuthEc_lengths_le_fg S P tr.mst.hyb.base w.validEc
  have hFindHonClear := fgM5Recv_findHonClear (P := P) w.simEq w.baseRel.principals_eq hLengths.1
  unfold fgAuthM5RecvStepHaltPure; simp only [hNotCorrSim, Bool.false_eq_true, ↓reduceIte]
  have hSendQ : isAuthSendQuery (.inr q) := by cases q <;> simp_all [isAuthSendQuery]
  have hSPos := hSendPos hSendQ
  have hRecvF : ¬ isAuthRecvQuery (.inr q) := by cases q <;> simp_all [isAuthRecvQuery]
  have hUnchSend : ∀ r, 𝒟[k1 (r, tr)] {true} ≤ 𝒟[k2 (r, st)] {true} := fun r =>
    hCont r tr st hDF (fgM5Recv_inv_mono hInv0 (Nat.le_succ _) (Nat.sub_le _ _) (Nat.sub_le _ _))
  have hSendSub : ∀ (sid : SessionId S) (_ : IsSendSessionId S sid)
      (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes),
      𝒟[authM5G4TraceSendStep S P sid u bundle m0 m1 tr >>= k1] {true} ≤
      𝒟[fgAuthM5RecvSendPure S P P.isValidDhTriple b.q_total sid u bundle m0 m1 st >>= k2] {true} := by
    intro sid hIsSend u bundle m0 m1
    have hBaseEq : st.sim.base.principals = (erasePrincipalsFg uIdx tr.mst.hyb.base.principals).map
          (fun (idx, e) => (idx, clearTargetPrinSecSign uIdx idx e)) ∧
        st.sim.base.spkBundles = eraseSpkBundlesFg S bIdx tr.mst.hyb.base.spkBundles ∧
        st.sim.base.opkEntries = tr.mst.hyb.base.opkEntries ∧
        st.sim.advKeyPows = stGhost.advKeyPows ∧
        st.sim.base.usedSendSessions = tr.mst.hyb.base.usedSendSessions ∧
        st.sim.base.secb = tr.mst.hyb.base.secb := by
      rw [w.simEq]; exact ⟨by rw [clearAuthSecSign_base_principals, w.baseRel.principals_eq]; rfl,
        w.baseRel.spkBundles_eq, w.baseRel.opkEntries_eq, rfl, w.baseRel.usedSendSessions_eq, w.baseRel.secb_eq⟩
    obtain ⟨hP', hS', hO', hA', hUsedEq, hSecbEq⟩ := hBaseEq
    have hKoskEq : koskBundleOkTake S P st.sim.base.principals st.sim.base.spkBundles
        st.sim.base.opkEntries st.sim.advKeyPows bundle =
        koskBundleOk P tr.mst.hyb.base.principals tr.mst.hyb.base.spkBundles
          tr.mst.hyb.base.opkEntries tr.mst.hyb.base.advKeys bundle := by
      rw [hP', hS', hO', hA', koskBundleOkTake_map_clearTargetPrinSecSign]
      exact koskBundleOkTake_erasePrin_eraseSpk_eq S P uIdx bIdx _ _ _ _ _ bundle
        hLengths.1 hLengths.2.1 hLengths.2.2.1 w.advEq.2.1
    have hResSigEq : resolveSigPk P (st.sim.base.principals.take S.N_dh) bundle.ikB =
        resolveSigPk P tr.mst.hyb.base.principals bundle.ikB := by
      rw [hP', resolveSigPk_take_map_clearTargetPrinSecSign,
        List.take_of_length_le (by rw [erasePrincipalsFg_length]; exact hLengths.1), resolveSigPk_erasePrincipalsFg]
    have hSpkAny : ∀ (p : SpkBundleEntry → Bool) (k : ℕ), (∀ idx b, p (eraseSpkBundleEntryFg S bIdx idx b) = p b) →
        (eraseSpkBundlesFg S bIdx tr.mst.hyb.base.spkBundles).any (fun ((u, _), b) => u == k && p b) =
          tr.mst.hyb.base.spkBundles.any (fun ((u, _), b) => u == k && p b) := fun p _ hp => by
      unfold eraseSpkBundlesFg; rw [List.any_map]; congr 1; funext ⟨idx, b⟩; dsimp only [Function.comp_def]; rw [hp]
    have hProvEq : checkBundleProvenanceExact P (st.sim.base.principals.take S.N_dh)
        st.sim.base.spkBundles (st.sim.base.opkEntries.take S.N_dh) bundle =
        checkBundleProvenanceExact P tr.mst.hyb.base.principals tr.mst.hyb.base.spkBundles
          tr.mst.hyb.base.opkEntries bundle := by
      rw [hP', hS', hO', List.take_of_length_le hLengths.2.2.1]; unfold checkBundleProvenanceExact
      rw [findHonestPrincipal_erase_clear_take _ bundle.ikB hLengths.1]
      cases findHonestPrincipal P tr.mst.hyb.base.principals bundle.ikB with
      | none => rfl
      | some kp =>
        dsimp only [Option.map]
        rw [hSpkAny (fun b => b.spkPk == bundle.spkB) kp.1 (fun _ _ => by simp [eraseSpkBundleEntryFg_spkPk]),
          hSpkAny (fun b => b.pqspkPk == bundle.pqspkB) kp.1 (fun _ _ => by unfold eraseSpkBundleEntryFg; split_ifs <;> rfl)]
    have hSpkIdealEq : checkBundleSpkHonIdeal P (st.sim.base.principals.take S.N_dh)
        (st.sim.base.spkBundles.take S.N_dh) bundle =
        checkBundleSpkHonIdeal P tr.mst.hyb.base.principals tr.mst.hyb.base.spkBundles bundle := by
      rw [hP', hS', List.take_of_length_le (l := eraseSpkBundlesFg S bIdx tr.mst.hyb.base.spkBundles)
        (by rw [eraseSpkBundlesFg_length]; exact hLengths.2.1)]
      unfold checkBundleSpkHonIdeal; rw [findHonestPrincipal_erase_clear_take _ bundle.ikB hLengths.1]
      cases findHonestPrincipal P tr.mst.hyb.base.principals bundle.ikB with
      | none => rfl
      | some kp =>
        dsimp only [Option.map]; rw [clearTargetPrinSecSign_corrupted, erasePrincipalEntryFg_corrupted]
        exact hSpkAny (fun b => (kp.2.corrupted && (P.pow8 b.spkPk == P.pow8 bundle.spkB)) || (b.spkPk == bundle.spkB))
          kp.1 (fun _ _ => by simp [eraseSpkBundleEntryFg_spkPk])
    unfold authM5G4TraceSendStep fgAuthM5RecvSendPure
    simp only [hUsedEq, hSecbEq, fgM5Recv_prinFind w.simEq w.baseRel.principals_eq u.val,
      hFindHonClear, hKoskEq, hResSigEq, hProvEq, hSpkIdealEq]
    cases (m0.length != m1.length); swap; · simp only [↓reduceIte, pure_bind]; exact hUnchSend .noneResp
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases h2F : tr.mst.hyb.base.usedSendSessions.contains sid; swap; · simp only [↓reduceIte, pure_bind]; exact hUnchSend .noneResp
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hFU : tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
    | none => dsimp only [Option.map]; simp only [pure_bind]; exact hUnchSend .noneResp
    | some pu =>
      rcases pu with ⟨u0, uEntry⟩
      rcases w.prins (u0, uEntry) (List.mem_of_find?_eq_some hFU) with ⟨huSkLen, huPk, _, huTgt⟩
      cases hPeer : findHonestPrincipal P tr.mst.hyb.base.principals bundle.ikB <;> (
        first
        | (rename_i pp; rcases pp with ⟨pIdx, pEntry⟩
           dsimp only [Option.map, Option.isSome_some]
           simp only [clearTargetPrinSecSign_corrupted, erasePrincipalEntryFg_corrupted]
           let peer? : Option (ℕ × PrincipalEntry) := some (pIdx, pEntry)
           let isFr : Bool := !pEntry.corrupted; let isSm : Bool := true
           let msgPlain : Bytes := if !pEntry.corrupted then (if tr.mst.hyb.base.secb then m1 else m0) else m0)
        | (dsimp only [Option.map, Option.isSome_none]
           let peer? : Option (ℕ × PrincipalEntry) := none
           let isFr : Bool := false; let isSm : Bool := false; let msgPlain : Bytes := m0)
        by_cases h3 : (!isFr && (m0 != m1)) = true
        · simp only [isFr] at h3; simp only [h3, ↓reduceIte, pure_bind]; exact hUnchSend .noneResp
        simp only [isFr] at h3; simp only [h3, Bool.false_eq_true, ↓reduceIte]
        by_cases h4 : (!koskBundleOk P tr.mst.hyb.base.principals tr.mst.hyb.base.spkBundles
            tr.mst.hyb.base.opkEntries tr.mst.hyb.base.advKeys bundle) = true
        · simp only [h4, ↓reduceIte, pure_bind]; exact hUnchSend .noneResp
        have hSpkReg : (isGameSpk P tr.mst.hyb.base.spkBundles bundle.spkB ||
            isAdvRegistered P tr.mst.hyb.base.advKeys bundle.spkB) = true := by
          have hKoskT : koskBundleOk P tr.mst.hyb.base.principals tr.mst.hyb.base.spkBundles
              tr.mst.hyb.base.opkEntries tr.mst.hyb.base.advKeys bundle = true := by
            simpa using Bool.eq_false_iff.mpr h4
          exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hKoskT).1).2
        simp only [h4, Bool.false_eq_true, ↓reduceIte, bind_assoc]
        refine evalDist_bind_true_mono_of_support sampleScalar32 _ _ fun ekASk hEk =>
          evalDist_bind_true_mono_of_support sampleCoins32 _ _ fun kemCoins _ =>
          evalDist_bind_true_mono_of_support sampleScalar32 _ _ fun ephASk hEph =>
          evalDist_bind_true_mono_of_support sampleCoins32 _ _ fun spqrCoins _ => ?_
        by_cases h5 : (!(P.sigVerify (resolveSigPk P tr.mst.hyb.base.principals bundle.ikB)
            (encodeEC bundle.spkB) bundle.spkSig &&
          P.sigVerify (resolveSigPk P tr.mst.hyb.base.principals bundle.ikB)
            (encodeKEM bundle.pqspkB) bundle.pqspkSig)) = true
        · simp only [h5, ↓reduceIte, pure_bind]; exact hUnchSend .noneResp
        simp only [h5, Bool.false_eq_true, ↓reduceIte]
        cases hEnc : P.kemEncaps bundle.pqspkB kemCoins with
        | none => simp only [pure_bind]; exact hUnchSend .noneResp
        | some sc =>
          rcases sc with ⟨ss, kemCt⟩
          rcases checkBundleProvenanceExact P tr.mst.hyb.base.principals
              tr.mst.hyb.base.spkBundles tr.mst.hyb.base.opkEntries bundle with ⟨spkHon, opkHon, pqspkHon⟩
          exact fgAuthM5RecvSend_afterKem hDF w hSendQ hSPos hRecvF hCont sid hIsSend h2F
            u u0 uEntry ⟨huSkLen, huPk, huTgt⟩ bundle m0 m1 peer? isFr isSm rfl msgPlain spkHon opkHon pqspkHon
            ekASk kemCoins ephASk spqrCoins ss kemCt
            (length_of_mem_support_sampleScalar32 hEk) (length_of_mem_support_sampleScalar32 hEph) hEnc hSpkReg)
  cases q with
  | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
    unfold authM5G4TracePreStep authM5G4TraceStep fgAuthM5RecvStepPure; dsimp only; split
    · simp only [pure_bind]; exact hUnchSend .noneResp
    · first
      | exact hSendSub (.sendOPK u i) trivial u bundle m0 m1
      | exact hSendSub (.sendNoOPK u i) trivial u bundle m0 m1
  | _ => simp at hq

private theorem fgAuthM5RecvFinish_coupling {q : AuthQuery S} {remT remS remR : ℕ}
    {stGhost : FgAuthSimState S} {tr : AuthM5G4TraceState S} {st : FgAuthM5RecvSimState S}
    (hDF : deadAndUnlatchedM5Dh1 uIdx bIdx tr = false)
    (w : FgAuthM5RecvSimInvAt S b P hP uIdx bIdx uSk vSk huSk hvSk (remT + 1) remS remR stGhost tr st)
    (hRecvQ : isAuthRecvQuery (.inr q)) (hRPos : 0 < remR) (_hSendF : ¬ isAuthSendQuery (.inr q))
    (k : Fin S.N_id) (j : Fin S.N_recv) (msg : PreKeyMsg)
    (k0 : ℕ) (kEntry : PrincipalEntry) (kb0 : ℕ × ℕ) (bEntry : SpkBundleEntry)
    (hkInv : kEntry.secIKA0.length = 32 ∧ kEntry.ikAPk = P.x25519Base kEntry.secIKA0 ∧
      ((k0 == uIdx) = true → kEntry.secIKA0 = uSk))
    (hbInv : bEntry.spkSk.length = 32 ∧ bEntry.spkPk = P.x25519Base bEntry.spkSk ∧
      ((spkBundleFlatIdxVal S kb0 == bIdx) = true → bEntry.spkSk = vSk))
    (hKosk : (!koskSenderOk P tr.mst.hyb.base.principals tr.mst.hyb.base.advKeys msg.hdr.ikAPk) ≠ true)
    (hEkOnC : P.isCanonical msg.hdr.ekAPk = true) (hEphOnC : P.isCanonical msg.ephAPk = true)
    (ss : Bytes) (hDec : P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt = some ss)
    (opkPk? opkDh? : Option Bytes) (pos4? : Option FgPoS) (hPos4 : FgOptRightRep P vSk pos4? opkDh?)
    (rRec : AuthRespRecord) (updBase : AuthState S → AuthState S)
    (fin1 : AuthM5RecvScheduleRes S → AuthResponse × AuthM5State S)
    (k1 : AuthResponse × AuthM5G4TraceState S → ProbComp Bool)
    (k2 : AuthResponse × FgAuthM5RecvSimState S → ProbComp Bool)
    (hCont : ∀ r tr' st', deadAndUnlatchedM5Dh1 uIdx bIdx tr' = false →
      FgAuthM5RecvSimInv S b P hP uIdx bIdx uSk vSk huSk hvSk remT
        (remS - if isAuthSendQuery (.inr q) then 1 else 0)
        (remR - if isAuthRecvQuery (.inr q) then 1 else 0) tr' st' →
      𝒟[k1 (r, tr')] {true} ≤ 𝒟[k2 (r, st')] {true})
    (hFinNone : ∀ roC rtC irc msc,
      fin1 (none, roC, rtC, irc, msc) = (.noneResp,
        { hyb := { tr.mst.hyb with
            base := { tr.mst.hyb.base with roCache := roC, rootRoCache := rtC }
            recvKemRecs := (_root_.SignalPqxdh.Security.RecvKemRecord.mk k.val j.val bEntry.pqspkPk
              bEntry.pqspkSk msg.hdr.kemCt ss) :: tr.mst.hyb.recvKemRecs }
          idealRootCache := irc, mkSaltCache := msc }))
    (hAccept : ∀ drKey rk1 ck1_1 pt roC rtC irc msc fgL' fgRootL',
      FgCacheRel (FgSlotReps.ofDh1 P hP uSk vSk huSk hvSk) b.q_total fgL' stGhost.rawRoCache roC →
      FgRootCacheRel P vSk b.q_total fgRootL' rtC →
      fgL'.length + remT ≤ b.q_total → fgRootL'.length + remT ≤ b.q_total →
      let resp2 := match findHonestPrincipal P tr.mst.hyb.base.principals msg.hdr.ikAPk with
        | some _ => AuthResponse.recvHonestResp | none => .recvUnfreshResp drKey rk1 ck1_1 pt
      𝒟[k1 ((fin1 (some (drKey, rk1, ck1_1, pt), roC, rtC, irc, msc)).1,
          { tr with mst := (fin1 (some (drKey, rk1, ck1_1, pt), roC, rtC, irc, msc)).2, respRecs := rRec :: tr.respRecs })] {true} ≤
      𝒟[k2 (resp2, { st with sim := { st.sim with
          base := updBase st.sim.base, fgL := fgL', fgRootL := fgRootL', respRecs := rRec :: st.sim.respRecs } })] {true}) :
    let hstDec : AuthHybridState S :=
      { tr.mst.hyb with recvKemRecs := (_root_.SignalPqxdh.Security.RecvKemRecord.mk k.val j.val
        bEntry.pqspkPk bEntry.pqspkSk msg.hdr.kemCt ss) :: tr.mst.hyb.recvKemRecs }
    let kEntrySim := clearTargetPrinSecSign uIdx k0 (erasePrincipalEntryFg uIdx k0 kEntry)
    let bEntrySim := eraseSpkBundleEntryFg S bIdx kb0 bEntry
    𝒟[evalAuthM5RecvSchedule .g4_fn P { tr.mst with hyb := hstDec } kEntry bEntry opkPk?
          (buildSecrets (P.x25519 bEntry.spkSk msg.hdr.ikAPk) (P.x25519 kEntry.secIKA0 msg.hdr.ekAPk)
            (P.x25519 bEntry.spkSk msg.hdr.ekAPk) opkDh? ss)
          msg >>= fun schedRes =>
        k1 ((fin1 schedRes).1, { tr with mst := (fin1 schedRes).2, respRecs := rRec :: tr.respRecs })] {true} ≤
    𝒟[fgAuthM5RecvFinishPure S P P.isValidDhTriple b.q_total msg kEntrySim bEntrySim opkPk? ss
          pos4? updBase { st with sim := { st.sim with respRecs := rRec :: st.sim.respRecs } } >>= k2] {true} := by
  let R := FgSlotReps.ofDh1 P hP uSk vSk huSk hvSk
  have hLengths := validAuthEc_lengths_le_fg S P tr.mst.hyb.base w.validEc
  have hFindHonClear := fgM5Recv_findHonClear (P := P) w.simEq w.baseRel.principals_eq hLengths.1
  have hTakeId : st.idealSessions.take S.N_send_tot = tr.mst.hyb.idealSessions := by
    rw [w.idealEq]; exact List.take_of_length_le (by have := w.idealLen; omega)
  let k1Of (sr : AuthM5RecvScheduleRes S) : ProbComp Bool :=
    k1 ((fin1 sr).1, { tr with mst := (fin1 sr).2, respRecs := rRec :: tr.respRecs })
  have hRejectWith : ∀ roC rtC irc msc fgL' fgRootL',
      FgCacheRel R b.q_total fgL' stGhost.rawRoCache roC → FgRootCacheRel P vSk b.q_total fgRootL' rtC →
      fgL'.length + remT ≤ b.q_total → fgRootL'.length + remT ≤ b.q_total →
      𝒟[k1Of (none, roC, rtC, irc, msc)] {true} ≤
      𝒟[k2 (.noneResp, { st with sim := { st.sim with fgL := fgL', fgRootL := fgRootL', respRecs := rRec :: st.sim.respRecs } })] {true} :=
    fun roC rtC irc msc fgL' fgRootL' hC' hRC' hFL' hRL' => by
    dsimp only [k1Of]; rw [hFinNone]; dsimp only
    exact hCont .noneResp _ _ hDF (fgM5Recv_inv_step w
      { stGhost with fgL := fgL', fgRootL := fgRootL', respRecs := rRec :: stGhost.respRecs }
      (hSim := by rw [w.simEq]; rfl) (hRsp := by dsimp; rw [w.respEq])
      (hC := hC') (hRC := hRC') (hFgL := hFL') (hRtL := hRL'))
  have hFgEq : st.sim.fgL = stGhost.fgL := by rw [w.simEq]; rfl
  have hFgRootEq : st.sim.fgRootL = stGhost.fgRootL := by rw [w.simEq]; rfl
  have hRejSelf : ∀ irc', 𝒟[k1Of (none, tr.mst.hyb.base.roCache, tr.mst.hyb.base.rootRoCache, irc', tr.mst.mkSaltCache)] {true} ≤
      𝒟[k2 (.noneResp, { st with sim := { st.sim with respRecs := rRec :: st.sim.respRecs } })] {true} :=
    fun irc' => by
      simpa [hFgEq, hFgRootEq] using hRejectWith tr.mst.hyb.base.roCache tr.mst.hyb.base.rootRoCache
        irc' tr.mst.mkSaltCache stGhost.fgL stGhost.fgRootL w.cache w.rootCache
        (by have := w.fgLen; omega) (by have := w.rootLen; omega)
  dsimp only; unfold evalAuthM5RecvSchedule fgAuthM5RecvFinishPure
  dsimp only [AuthM5Stage.idealRkSend, AuthM5Stage.idealCkSend, AuthM5Stage.forcedNone]
  simp only [clearTargetPrinSecSign_ikAPk, clearTargetPrinSecSign_secIKA0,
    erasePrincipalEntryFg_ikAPk, eraseSpkBundleEntryFg_spkPk, eraseSpkBundleEntryFg_pqspkPk, hTakeId, pure_bind]
  cases tr.mst.hyb.idealSessions.find?
      (matchIdealAuthHandshake P kEntry.ikAPk bEntry.spkPk opkPk? bEntry.pqspkPk msg.hdr) with
  | some s =>
    cases hSame : (P.pow8 msg.ephAPk == P.pow8 s.ephAPk)
    · simp only [hSame, Bool.false_eq_true, bne, Bool.not_false, ↓reduceIte, bind_assoc, pure_bind]
      exact evalDist_bind_true_le_of_support_const _ _ _ fun ircRes _ => hRejSelf ircRes.2
    · simp only [hSame, bne, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases P.spqrInitRecv s.drKey.pqrKey msg.pqRatchetMsg with
      | none => exact hRejSelf tr.mst.idealRootCache
      | some sp =>
        rcases sp with ⟨_, spqrSalt?⟩; dsimp only
        cases (sameSaltKey spqrSalt? s.spqrSalt? &&
            firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg == s.ad && msg.aeadCt == s.aeadCt)
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact hRejSelf tr.mst.idealRootCache
        · simp only [↓reduceIte, hFindHonClear]
          have hAcc := hAccept s.drKey s.rk1 s.ck1_1 s.msgPlain tr.mst.hyb.base.roCache
            tr.mst.hyb.base.rootRoCache tr.mst.idealRootCache tr.mst.mkSaltCache stGhost.fgL stGhost.fgRootL
            w.cache w.rootCache (by have := w.fgLen; omega) (by have := w.rootLen; omega)
          cases hSendP : findHonestPrincipal P tr.mst.hyb.base.principals msg.hdr.ikAPk <;>
            simpa [hSendP, hFgEq, hFgRootEq] using hAcc
  | none =>
    dsimp only; simp only [bind_assoc]
    have hIkOnC : onCurveKeyLocal P msg.hdr.ikAPk :=
      onCurveKeyLocal_of_koskSenderOk P tr.mst.hyb.base.principals tr.mst.hyb.base.advKeys msg.hdr.ikAPk
        (fun kv hkv => ⟨(w.prins kv hkv).1, (w.prins kv hkv).2.1⟩) w.advEq.2.2 hKosk
    have hTup : FgTupleRel R
        (computeTwoSideOrPairPosPure P [] (eraseSpkBundleEntryFg S bIdx kb0 bEntry).spkSk msg.hdr.ikAPk bEntry.spkPk)
        (computeTwoSideOrPairPosPure P [] (erasePrincipalEntryFg uIdx k0 kEntry).secIKA0 msg.hdr.ekAPk kEntry.ikAPk)
        (computeTwoSideOrPairPosPure P [] (eraseSpkBundleEntryFg S bIdx kb0 bEntry).spkSk msg.hdr.ekAPk bEntry.spkPk)
        pos4? (P.x25519 bEntry.spkSk msg.hdr.ikAPk) (P.x25519 kEntry.secIKA0 msg.hdr.ekAPk)
        (P.x25519 bEntry.spkSk msg.hdr.ekAPk) opkDh? ss :=
      ⟨computeTwoSideOrPairPosPure_eraseSpk_fgPosRightRep P hP S bIdx vSk kb0 bEntry msg.hdr.ikAPk hbInv hIkOnC,
       computeTwoSideOrPairPosPure_erasePrin_fgPosRightRep P hP uIdx uSk k0 kEntry msg.hdr.ekAPk hkInv (Or.inl hEkOnC),
       computeTwoSideOrPairPosPure_eraseSpk_fgPosRightRep P hP S bIdx vSk kb0 bEntry msg.hdr.ekAPk hbInv (Or.inl hEkOnC),
       hPos4, hP.toWellFormedPrimitivesδ.kemDecaps_len _ _ _ hDec⟩
    rw [hFgEq, hFgRootEq]
    refine AuthDh3.couple_fgPatch_and_fgRootPatch P hP R hvSk w.cache w.rootCache
      (by have := w.fgLen; omega) (by have := w.rootLen; omega) hTup
      (fgRootPosRep_of_fgPosRightRep (computeTwoSideOrPairPosPure_eraseSpk_fgPosRightRep P hP S bIdx vSk
        kb0 bEntry msg.ephAPk hbInv (Or.inl hEphOnC))) _ _
      fun drKey rk1 ck1_0 roCache' rootRoCache' fgL' fgRootL' hCache' hRootCache' hFgLen' hRootLen' => ?_
    dsimp only; rw [hFindHonClear]
    have hRejP := hRejectWith roCache' rootRoCache' tr.mst.idealRootCache tr.mst.mkSaltCache
      fgL' fgRootL' hCache' hRootCache' (by have := w.fgLen; omega) (by have := w.rootLen; omega)
    cases hFP : findHonestPrincipal P tr.mst.hyb.base.principals msg.hdr.ikAPk
    on_goal 2 =>
      rename_i sp; dsimp only [Option.map]
      simp only [clearTargetPrinSecSign_corrupted, erasePrincipalEntryFg_corrupted]
      by_cases hC : sp.2.corrupted = true
      swap; · simp only [Bool.eq_false_iff.mpr hC, Bool.not_false, Bool.and_true, ↓reduceIte, pure_bind]; exact hRejP
      simp only [hC, Bool.not_true]
    all_goals (
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      cases P.spqrInitRecv drKey.pqrKey msg.pqRatchetMsg with
      | none => simp only [pure_bind]; exact hRejP
      | some sp =>
        rcases sp with ⟨_, spqrSalt?⟩; dsimp only
        cases P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?)
            (firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg) msg.aeadCt with
        | none => simp only [pure_bind]; exact hRejP
        | some pt =>
          simpa [hFP] using hAccept drKey rk1 (P.chainKdfNext ck1_0) pt roCache' rootRoCache'
            tr.mst.idealRootCache tr.mst.mkSaltCache fgL' fgRootL' hCache' hRootCache'
            (by have := w.fgLen; omega) (by have := w.rootLen; omega))

private theorem fgAuthM5RecvStepCoupling_recv (hq : q matches .recvOPK .. ∨ q matches .recvNoOPK ..) :
    FgM5StepCpl S b P hP uIdx bIdx uSk vSk huSk hvSk q remT remS remR tr st k1 k2 := by
  intro hDF hInv _ hRecvPos hCont _ _
  have hInv0 := hInv
  obtain ⟨_, hNotCorrSim⟩ := fgM5Recv_notCorrSim hDF hInv
  rcases hInv with ⟨stGhost, w⟩
  have hLengths := validAuthEc_lengths_le_fg S P tr.mst.hyb.base w.validEc
  have hRecvQ : isAuthRecvQuery (.inr q) := by cases q <;> simp_all [isAuthRecvQuery]
  have hRPos : 0 < remR := hRecvPos hRecvQ
  have hSendF : ¬ isAuthSendQuery (.inr q) := by cases q <;> simp_all [isAuthSendQuery]
  have hUnchResp : ∀ r (rRec : AuthRespRecord) (cond : Bool),
      𝒟[k1 (r, { tr with respRecs := if cond then rRec :: tr.respRecs else tr.respRecs })] {true} ≤
      𝒟[k2 (r, { st with sim := { st.sim with respRecs := if cond then rRec :: st.sim.respRecs else st.sim.respRecs } })] {true} :=
    fun r rRec cond => by
    cases cond
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hCont r tr st hDF (fgM5Recv_inv_mono hInv0 (Nat.le_succ _) (Nat.sub_le _ _) (Nat.sub_le _ _))
    · simp only [↓reduceIte]
      exact hCont r _ _ hDF (fgM5Recv_inv_step w { stGhost with respRecs := rRec :: stGhost.respRecs }
        (hSim := by rw [w.simEq]; rfl) (hRsp := by dsimp; rw [w.respEq]))
  have hBaseEq : st.sim.base.seenKyberBaseKeys = tr.mst.hyb.base.seenKyberBaseKeys ∧
      st.sim.base.usedRecvOPK = tr.mst.hyb.base.usedRecvOPK ∧
      st.sim.base.usedRecvNoOPK = tr.mst.hyb.base.usedRecvNoOPK ∧
      st.sim.base.opkEntries = tr.mst.hyb.base.opkEntries := by
    rw [w.simEq]; exact ⟨w.baseRel.usedKyberTriples_eq, w.baseRel.usedRecvOPK_eq,
      w.baseRel.usedRecvNoOPK_eq, w.baseRel.opkEntries_eq⟩
  obtain ⟨hKybEq, hUsedOpkEq, hUsedNoOpkEq, hOpkEq⟩ := hBaseEq
  have hSpkFind : ∀ (k : Fin S.N_id) (j : Fin S.N_recv),
      st.sim.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) =
      (tr.mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val))).map
        (fun (idx, b) => (idx, eraseSpkBundleEntryFg S bIdx idx b)) := fun k j => by
    rw [w.simEq, clearAuthSecSign_base_spkBundles, w.baseRel.spkBundles_eq, find?_idx_eraseSpkBundlesFg]
  have hKoskEq : ∀ pk, koskSenderOkTake S P st.sim.base.principals st.sim.advKeyPows pk =
      koskSenderOk P tr.mst.hyb.base.principals tr.mst.hyb.base.advKeys pk := fun pk => by
    rw [w.simEq, clearAuthSecSign_base_principals, clearAuthSecSign_advKeyPows,
      koskSenderOkTake_map_clearTargetPrinSecSign, w.baseRel.principals_eq]
    simp only [erasePrincipalsOptFg, ↓reduceIte]
    exact koskSenderOkTake_erasePrincipalsFg_eq S P uIdx _ _ _ pk hLengths.1 w.advEq.2.1
  unfold fgAuthM5RecvStepHaltPure; simp only [hNotCorrSim, Bool.false_eq_true, ↓reduceIte]
  cases q
  all_goals try (simp at hq; done)
  all_goals (
    rename_i k j oOrL msg _
    let rRec : AuthRespRecord := { bKey := (k.val, j.val), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk }
    unfold authM5G4TracePreStep authM5G4TraceStep authM5Step fgAuthM5RecvStepPure
    try unfold fgAuthM5RecvOPKPure
    try unfold fgAuthM5RecvNoOPKPure
    unfold fgAuthM5RecvCorePure
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hUsedOpkEq, hUsedNoOpkEq, hKybEq, hOpkEq,
      fgM5Recv_prinFind w.simEq w.baseRel.principals_eq k.val, hSpkFind k j, hKoskEq msg.hdr.ikAPk,
      bind_assoc, pure_bind]
    split; · exact hUnchResp .noneResp rRec (msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32)
    rename_i hHdr
    have hHdrT : (msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32) = true := by
      have hT : _ = false := Bool.eq_false_iff.mpr hHdr; simp only [Bool.not_eq_false', Bool.and_eq_true] at hT; simp [hT]
    simp only [hHdrT, ↓reduceIte]
    split; · simpa using hUnchResp .noneResp rRec true
    split; · simpa using hUnchResp .noneResp rRec true
    rename_i hKosk
    cases hFK : tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val)
    · simp only [Option.map_none]; simpa using hUnchResp .noneResp rRec true
    rename_i pk; rcases pk with ⟨k0, kEntry⟩; dsimp only [Option.map]
    rcases w.prins (k0, kEntry) (List.mem_of_find?_eq_some hFK) with ⟨hkSkLen, hkPk, _, hkTgt⟩
    cases hFB : tr.mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val))
    · simpa using hUnchResp .noneResp rRec true
    rename_i pb; rcases pb with ⟨kb0, bEntry⟩; dsimp only [Option.map]
    rcases w.spks (kb0, bEntry) (List.mem_of_find?_eq_some hFB) with ⟨hbSkLen, hbPk, hbTgt⟩)
  on_goal 1 =>
    cases hFO : tr.mst.hyb.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, oOrL.val))
    · simp only [pure_bind]; exact hUnchResp .noneResp rRec true
    rename_i po; rcases po with ⟨ko0, oEntry⟩; dsimp only
    rcases w.opks (ko0, oEntry) (List.mem_of_find?_eq_some hFO) with ⟨hoSkLen, _⟩
    cases oEntry.consumed
    swap; · simp only [↓reduceIte, pure_bind]; exact hUnchResp .noneResp rRec true
    simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals (
    simp only [eraseSpkBundleEntryFg_pqspkSk]
    by_cases hRep : (!(checkAndMarkKyberBaseKeySeen tr.mst.hyb.base.seenKyberBaseKeys k.val
        msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).1 ||
        !P.isCanonical msg.hdr.ekAPk || !P.isCanonical msg.ephAPk) = true
    · simp only [hRep, ↓reduceIte]; simpa using hUnchResp .noneResp rRec true
    have hRepF := Bool.eq_false_iff.mpr hRep
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hRepF
    simp only [hRep, Bool.false_eq_true, ↓reduceIte]
    cases hDec : P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt with
    | none => simpa using hUnchResp .noneResp rRec true
    | some ss =>
      dsimp only; simp only [bind_assoc, pure_bind]
      refine fgAuthM5RecvFinish_coupling hDF w hRecvQ hRPos hSendF k j msg
        k0 kEntry kb0 bEntry ⟨hkSkLen, hkPk, hkTgt⟩ ⟨hbSkLen, hbPk, hbTgt⟩ hKosk
        hRepF.1.2 hRepF.2 ss hDec _ _ _ ?_ rRec _ _ k1 k2 hCont (fun _ _ _ _ => rfl)
        fun drKey rk1 ck1_1 pt roC rtC irc msc fgL' fgRootL' hC' hRC' hFL' hRL' => ?_
      · first
        | exact trivial
        | (dsimp only [FgOptRightRep]
           rw [computeTwoSideOrPairPosPure_nil_right_len32 P _ msg.hdr.ekAPk _ (by assumption)]
           exact ⟨hP.toWellFormedPrimitivesδ.x25519_len _ _, Or.inl rfl⟩)
      · try unfold finishAuthM5RecvOPK
        try unfold finishAuthM5RecvNoOPK
        dsimp only
        cases findHonestPrincipal P tr.mst.hyb.base.principals msg.hdr.ikAPk <;> dsimp only
        on_goal 2 => rename_i spH; cases spH.2.corrupted <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        all_goals refine hCont _ _ _ hDF (fgM5Recv_inv_step w
          { stGhost with
            base := { stGhost.base with
              opkEntries := _, usedRecvOPK := _, usedRecvNoOPK := _,
              seenKyberBaseKeys := (checkAndMarkKyberBaseKeySeen tr.mst.hyb.base.seenKyberBaseKeys k.val
                msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).2 },
            fgL := fgL', fgRootL := fgRootL', respRecs := rRec :: stGhost.respRecs }
          (hSim := by rw [w.simEq]; simp [clearAuthSecSign, clearAuthSecSignBase,
            w.baseRel.opkEntries_eq, w.baseRel.usedRecvOPK_eq, w.baseRel.usedRecvNoOPK_eq, w.baseRel.usedKyberTriples_eq])
          (hBase := { w.baseRel with
            opkEntries_eq := rfl, usedRecvOPK_eq := rfl, usedRecvNoOPK_eq := rfl,
            usedKyberTriples_eq := rfl })
          (hRsp := by dsimp; rw [w.respEq]) (hC := hC') (hRC := hRC') (hFgL := hFL') (hRtL := hRL')
          (hEc := by first
            | exact validAuthEcFg_of_fields_eq w.validEc
            | exact ⟨w.validEc.1, w.validEc.2.1,
                (validOpkEntries_map_consumed S P (k.val, j.val, oOrL.val) tr.mst.hyb.base.opkEntries w.validEc.2.2.1).1, w.validEc.2.2.2⟩)
          (hOpk := by first | exact w.opks | {
            intro kv hkv; rcases List.mem_map.mp hkv with ⟨⟨idx, e⟩, heM, hEq⟩
            by_cases h1 : idx == (k.val, j.val, oOrL.val) <;>
              simp only [h1, ↓reduceIte, Bool.false_eq_true] at hEq <;> (subst hEq; exact w.opks (idx, e) heM) })))

private theorem fgAuthM5RecvStepCoupling :
    FgM5StepCpl S b P hP uIdx bIdx uSk vSk huSk hvSk q remT remS remR tr st k1 k2 := by
  cases q with
  | initPrin _ => exact fgAuthM5RecvStepCoupling_prin (Or.inl rfl)
  | corruptIK _ => exact fgAuthM5RecvStepCoupling_prin (Or.inr rfl)
  | genSPK _ _ => exact fgAuthM5RecvStepCoupling_genSPK rfl
  | genOPK _ _ _ => exact fgAuthM5RecvStepCoupling_simple (Or.inl rfl)
  | roQuery _ => exact fgAuthM5RecvStepCoupling_simple (Or.inr (Or.inl rfl))
  | roRootQuery _ _ => exact fgAuthM5RecvStepCoupling_simple (Or.inr (Or.inr (Or.inl rfl)))
  | revealDhSecrets => exact fgAuthM5RecvStepCoupling_simple (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | registerKey _ => exact fgAuthM5RecvStepCoupling_simple (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  | sendOPK _ _ _ _ _ => exact fgAuthM5RecvStepCoupling_send (Or.inl rfl)
  | sendNoOPK _ _ _ _ _ => exact fgAuthM5RecvStepCoupling_send (Or.inr rfl)
  | recvOPK _ _ _ _ => exact fgAuthM5RecvStepCoupling_recv (Or.inl rfl)
  | recvNoOPK _ _ _ _ => exact fgAuthM5RecvStepCoupling_recv (Or.inr rfl)

end CplArms
end StepCoupling

/-! ## Top-level Case-A (`DH1`) `GapDhWithSign` bound on `runAuthM5G4Trace` -/

theorem prob_badAuthM5Dh1LatchedAt_le_gapDhWithSign (S : Setup) (b : QueryBudget)
    (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P) (A : BoundedAdv (AuthAdversary S) b)
    (uIdx : ℕ) (_huIdx : uIdx ∈ Finset.range S.N_id)
    (bIdx : ℕ) (_hbIdx : bIdx ∈ Finset.range S.N_spk_tot) :
    (𝒟[runAuthM5G4Trace S P A.1 >>= fun x =>
        pure (badAuthM5Dh1LatchedAt P b.q_total uIdx bIdx x.2.2)] {true}).toReal ≤
      GapDhWithSignReal P P.isValidDhTriple P.pow8 (fgAuth1KeyGapDhRecvAdvAt uIdx bIdx S b A) := by
  unfold GapDhWithSignReal GapDhWithSign
  refine ENNReal.toReal_mono (MeasureTheory.measure_ne_top _ _) ?_
  rw [← evalDist_runAuthM5G4Trace_eq_preSample uIdx bIdx P A.1
      (fun x => pure (badAuthM5Dh1LatchedAt P b.q_total uIdx bIdx x.2.2)),
    gapDhWithSignExp_fgAuth1KeyGapDhRecvAdvAt_eq]
  refine evalDist_bind_true_mono_of_support sampleScalar32 _ _ fun uSk huSk =>
    evalDist_bind_true_mono_of_support sampleScalar32 _ _ fun vSk hvSk =>
      evalDist_bind_true_mono_of_support ($ᵗ Bool) _ _ fun secb _ => ?_
  have huLen := length_of_mem_support_sampleScalar32 huSk
  have hvLen := length_of_mem_support_sampleScalar32 hvSk
  let obs2 : FgAuthM5RecvSimState S → ProbComp Bool := fun s2 =>
    pure (P.pow8 (pureExtractCdhFromAuthM5Recv S P P.isValidDhTriple b.q_total
      (P.x25519Base uSk) (P.x25519Base vSk) s2) == P.pow8 (P.x25519 uSk (P.x25519Base vSk)))
  exact evalDist_simulateQ_le_of_step_or_dead_or_halt_3
    (deadAndUnlatchedM5Dh1 uIdx bIdx)
    (fun s2 : FgAuthM5RecvSimState S => isTargetPrinCorrupted uIdx s2.sim)
    (FgAuthM5RecvSimInv S b P hP uIdx bIdx uSk vSk huLen hvLen)
    (pqxdhAuthM5G4TracePreImpl uIdx bIdx (some uSk) (some vSk) S P)
    (fgAuthM5RecvSimImpl P uSk P.isValidDhTriple uIdx bIdx S b.q_total (P.x25519Base uSk) (P.x25519Base vSk))
    (fun x => pure (badAuthM5Dh1LatchedAt P b.q_total uIdx bIdx x.2)) obs2
    (fun q s1 hD x hx => deadAndUnlatchedM5Dh1_preserves (P := P) (uIdx := uIdx) (bIdx := bIdx)
      (uSk := uSk) (vSk := vSk) q s1 hD x hx)
    (fun oa s2 hC => evalDist_simulateQ_fgAuthM5RecvSimImpl_halted P uSk P.isValidDhTriple uIdx
      bIdx b.q_total (P.x25519Base uSk) (P.x25519Base vSk) oa obs2 s2 hC)
    (fun _ _ _ _ _ _ hDF hInv hSP hRP _ _ hCont hDC hHC =>
      fgAuthM5RecvStepCoupling hDF hInv hSP hRP hCont hDC hHC)
    (fun _ s1 hD => by simp [badAuthM5Dh1LatchedAt_eq_false_of_dead P b.q_total uIdx bIdx s1 hD])
    (fun _ _ _ _ _ _ _ hInv => by
      have hLatch : _ = false := hInv.elim fun _ w => w.latchF
      unfold badAuthM5Dh1LatchedAt; rw [hLatch, Bool.false_or]
      cases hBad : badAuthM5Dh1At P b.q_total uIdx bIdx _ _ _ _
      · simp
      · dsimp only [obs2]; rw [pureExtractCdhFromAuthM5Recv_wins_of_bad hInv hBad])
    A.1.run b.q_total S.N_send_tot S.N_recv_tot A.2.2.2.2.2.1 A.2.2.1 A.2.2.2.1
    (AuthM5G4TraceState.empty S secb) (FgAuthM5RecvSimState.empty S secb)
    (fgAuthM5RecvSimInv_empty S b P hP uIdx bIdx uSk vSk huLen hvLen secb)

/-- Top-level Case-A (`DH1`) `GapDhWithSign` bound on `runAuthM5G4Trace`. -/
theorem prob_badAuthM5Dh1Latched_le_gapDhWithSign (S : Setup) (b : QueryBudget)
    (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P) (A : BoundedAdv (AuthAdversary S) b) :
    (𝒟[runAuthM5G4Trace S P A.1 >>= fun x =>
        pure (badAuthM5Dh1Latched P b.q_total x.2.2)] {true}).toReal ≤
      (S.N_spk_tot : ℝ) * (S.N_id : ℝ) *
        GapDhWithSignReal P P.isValidDhTriple P.pow8 (fgAuth1KeyGapDhRecvAdv S b A) := by
  have hUnion := prob_badAuthM5Dh1Latched_le_sum P b.q_total (runAuthM5G4Trace S P A.1)
    (fun x => x.2.2)
  have hSum :
      (∑ uIdx ∈ Finset.range S.N_id, ∑ bIdx ∈ Finset.range S.N_spk_tot,
        (𝒟[runAuthM5G4Trace S P A.1 >>= fun x =>
          pure (badAuthM5Dh1LatchedAt P b.q_total uIdx bIdx x.2.2)] {true}).toReal) ≤
      ∑ uIdx ∈ Finset.range S.N_id, ∑ bIdx ∈ Finset.range S.N_spk_tot,
        GapDhWithSignReal P P.isValidDhTriple P.pow8 (fgAuth1KeyGapDhRecvAdvAt uIdx bIdx S b A) :=
    Finset.sum_le_sum (fun uIdx hu => Finset.sum_le_sum (fun bIdx hb =>
      prob_badAuthM5Dh1LatchedAt_le_gapDhWithSign S b P hP A uIdx hu bIdx hb))
  rw [sum_gapDhWithSign_fgAuth1KeyGapDhRecvAdv_eq S P P.isValidDhTriple P.pow8 b A] at hSum
  exact hUnion.trans hSum

end Proofs.SignalPqxdh.Security

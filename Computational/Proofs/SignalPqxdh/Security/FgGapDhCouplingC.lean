/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.FgGapDhCouplingB -- proof-setup: allow-public-import
import ProofLib.Solvers
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.EvalDist.Measure

/-!
# Hop 4 (`G3 → G3.5`): Lazy Tagged Implementation
-/

public section

set_option autoImplicit false

open scoped ENNReal
open MeasureTheory OracleSpec OracleComp SignalPqxdh SignalPqxdh.Security
open Proofs.SignalPqxdh.Security
open Proofs.SignalPqxdh.Security.FgGapDh
open Proofs.SignalPqxdh.Security.FgGapDh.Ik
open Proofs.SignalPqxdh.Security.FgGapDh.Opk

namespace Proofs.SignalPqxdh.Security

attribute [local supp_simp] StateT.run_bind StateT.run_get StateT.run_set StateT.run_pure
  StateT.run_monadLift monadLift_self MonadAttach.mem_support_bind support_pure support_map
  Set.mem_singleton_iff Set.mem_image pure_bind bind_assoc

/-- Build a `KeyInd` `QueryImpl` on `KeyIndLazyState S` from a view-level step function. -/
@[expose] def mkLazyKeyIndImpl (eagerRoHonest eagerRand : Bool) (S : Setup)
    (stepView : KeyIndQuery S → KeyIndAdvCutoffState S → ProbComp (LazyPost × KeyIndAdvCutoffState S)) :
    QueryImpl (keyIndSpec S) (StateT (KeyIndLazyState S) ProbComp) := fun q =>
  StateT.mk fun lst => do
    let (post, lst1) ← liftTagView (stepView q) lst
    runLazyPost eagerRoHonest eagerRand S post lst1

theorem evalDist_simulateQ_mkLazyKeyIndImpl_true_true_eq_false_false {S : Setup} {α : Type}
    (stepView : KeyIndQuery S → KeyIndAdvCutoffState S → ProbComp (LazyPost × KeyIndAdvCutoffState S))
    (oa : OracleComp (unifSpec + keyIndSpec S) α)
    {obs : α × KeyIndLazyState S → ProbComp Bool}
    (hObsRand : (randLens S).IsInvariant obs) (hObsRo : (roLens S).IsInvariant obs)
    (lst : KeyIndLazyState S) :
    let full11 := liftUnifImpl (mkLazyKeyIndImpl true true S stepView)
    let full00 := liftUnifImpl (mkLazyKeyIndImpl false false S stepView)
    𝒟[(_root_.simulateQ full11 oa).run lst >>= obs] =
      𝒟[(_root_.simulateQ full00 oa).run lst >>= obs] := by
  intro full11 full00
  have h1 := CacheLens.evalDist_simulateQ_eq_of_isInvariant (randLens S)
    (mkLazyKeyIndImpl true true S stepView) (mkLazyKeyIndImpl true false S stepView)
    (fun q f hf => by
      simpa [mkLazyKeyIndImpl, StateT.run_mk, bind_assoc] using
        isInvariant_randLens_liftTagView (fun (_ : Unit) => stepView q)
          (fun post (p : Unit × KeyIndLazyState S) => runLazyPost true false S post p.2 >>= f)
          (fun post => isInvariant_randLens_runLazyPost_false true post hf))
    (fun q lst' f hf => by
      simp only [mkLazyKeyIndImpl, StateT.run_mk, bind_assoc]
      exact OracleComp.evalDist_bind_congr_of_support _ _ _ fun ⟨post, lst1⟩ _ =>
        evalDist_runLazyPost_eagerRand_eq true post lst1 hf)
    oa hObsRand lst lst (CacheLens.Equiv.refl (randLens S) lst)
  have h2 := CacheLens.evalDist_simulateQ_eq_of_isInvariant (roLens S)
    (mkLazyKeyIndImpl true false S stepView) (mkLazyKeyIndImpl false false S stepView)
    (fun q f hf => by
      simpa [mkLazyKeyIndImpl, StateT.run_mk, bind_assoc] using
        isInvariant_roLens_liftTagView (fun (_ : Unit) => stepView q)
          (fun post (p : Unit × KeyIndLazyState S) => runLazyPost false false S post p.2 >>= f)
          (fun post => isInvariant_roLens_runLazyPost_false_false post hf))
    (fun q lst' f hf => by
      simp only [mkLazyKeyIndImpl, StateT.run_mk, bind_assoc]
      exact OracleComp.evalDist_bind_congr_of_support _ _ _ fun ⟨post, lst1⟩ _ =>
        evalDist_runLazyPost_eagerRoHonest_eq post lst1 hf)
    oa hObsRo lst lst (CacheLens.Equiv.refl (roLens S) lst)
  exact h1.trans h2

@[expose] def tagStepInitiate (S : Setup) (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput)
    (adv : KeyIndAdvCutoffState S) : ProbComp (LazyPost × KeyIndAdvCutoffState S) := do
  let hst := adv.shCr; let st := hst.base
  let some uEntry := preCheckKeyInd S P sid u bundle st | return (.done .noneResp, adv)
  let ekASk ← sampleScalar32; let kemCoins ← sampleCoins32
  if !checkBundleSigs P st.principals bundle then return (.done .noneResp, adv)
  match P.kemEncaps bundle.pqspkB kemCoins with
  | none => return (.done .noneResp, { adv with shCr := { hst with sendCount := hst.sendCount + 1 } })
  | some (ss, kemCt) =>
    let ekAPk := P.x25519Base ekASk
    let secrets := buildSecrets (P.x25519 uEntry.secIKA0 bundle.spkB) (P.x25519 ekASk bundle.ikB)
      (P.x25519 ekASk bundle.spkB) (bundle.opkB?.map fun (_, opkPk) => P.x25519 ekASk opkPk) ss
    let hdr : HandshakeHdr := {
      ikAPk := uEntry.ikAPk, ekAPk := ekAPk, spkId := bundle.spkId,
      opkId? := bundle.opkB?.map Prod.fst, pqspkId := bundle.pqspkId, kemCt := kemCt }
    let honestPeer := isHonestUncorruptedPeer P st.principals bundle.ikB
    let (spkHon, opkHon, pqspkHon) := checkBundleProvenance P st.principals st.spkBundles st.opkEntries bundle
    let s0 : KeyIndInitiatorEntry S := {
      sid := sid, honestPeer := honestPeer, peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB,
      peerOpkPk? := bundle.opkB?.map Prod.snd, peerPqspkPk := bundle.pqspkB,
      spkHonest := spkHon, opkHonest := opkHon, pqspkHonest := pqspkHon, ekASk := ekASk,
      fresh := honestPeer.isSome, drKeyReal := tagDRKey secrets, drKeyRand := default,
      hdr := hdr, tested := false }
    let (randTag, pid?) := match st.respSessions.find? (fun r => keyIndPartner P s0 r) with
      | some r => (r.drKeyRand, none)
      | none   => (tagDRKey (freshPidBytes st), some (freshPidBytes st))
    let base' : KeyIndState S := { st with sessions := { s0 with drKeyRand := randTag } :: st.sessions }
    let (_, shCr') := applyShCrFinish sid bundle.pqspkB ss kemCt hst (KeyIndResponse.noneResp, some base')
    let isHonest := (findHonestPrincipal P st.principals bundle.ikB).isSome
    return (.handshake isHonest (.hdrResp hdr) (fun dk => .initUnfreshResp dk hdr) secrets pid?,
            { adv with shCr := shCr' })

@[expose] def tagStepAcceptCore (S : Setup) (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (sid : SessionId S) (hdr : HandshakeHdr)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (opkSk? opkPk? : Option Bytes)
    (opkEntries' : List ((Nat × Nat × Nat) × OpkEntry)) (usedOPK' usedNoOPK' : List (Nat × Nat × Nat))
    (adv : KeyIndAdvCutoffState S) : ProbComp (LazyPost × KeyIndAdvCutoffState S) :=
  let hst := adv.shCr; let st := hst.base
  let (replayOk, usedTriples') := checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys k.val hdr.pqspkId hdr.spkId hdr.ekAPk
  let accInp : AcceptKeysInput := {
    ikBSk := kEntry.secIKA0, ikBPk := kEntry.ikAPk, spkBSk := bEntry.spkSk, spkBPk := bEntry.spkPk,
    opkBSk? := opkSk?, pqspkBSk := bEntry.pqspkSk, pqspkBPk := bEntry.pqspkPk,
    trustedPeer := true, replayOk := replayOk, hdr := hdr }
  match Model.acceptKeys P accInp with
  | none => pure (.done .noneResp, adv)
  | some _ =>
    match P.kemDecaps bEntry.pqspkSk hdr.kemCt with
    | none => pure (.done .noneResp, adv)
    | some ss =>
      let secrets := buildSecrets (P.x25519 bEntry.spkSk hdr.ikAPk) (P.x25519 kEntry.secIKA0 hdr.ekAPk)
        (P.x25519 bEntry.spkSk hdr.ekAPk) (opkSk?.map fun sk => P.x25519 sk hdr.ekAPk) ss
      let senderHonest := (findHonestPrincipal P st.principals hdr.ikAPk).isSome
      let r0 : KeyIndRespEntry S := {
        sid := sid, respIkPk := kEntry.ikAPk, spkPk := bEntry.spkPk, opkPk? := opkPk?,
        pqspkPk := bEntry.pqspkPk, hdr := hdr, senderHonest := senderHonest,
        drKeyReal := tagDRKey secrets, drKeyRand := default }
      let (randTag, pid?) := match st.sessions.find? (fun s => keyIndPartner P s r0) with
        | some s => (s.drKeyRand, none)
        | none   => (tagDRKey (freshPidBytes st), some (freshPidBytes st))
      let base' : KeyIndState S := { st with
        opkEntries := opkEntries', usedRecvOPK := usedOPK', usedRecvNoOPK := usedNoOPK',
        seenKyberBaseKeys := usedTriples', respSessions := { r0 with drKeyRand := randTag } :: st.respSessions }
      let recEntry : RecvKemRecord := {
        bIdx := spkBundleFlatIdx S k j, k := k.val, j := j.val,
        pqspkPk := bEntry.pqspkPk, pqspkSk := bEntry.pqspkSk, kemCt := hdr.kemCt, kemSs := ss }
      pure (.handshake senderHonest .acceptFreshResp KeyIndResponse.drKeyResp secrets pid?,
            { adv with shCr := { hst with base := base', recvKemRecs := recEntry :: hst.recvKemRecs } })

@[expose] def tagStepAcceptOPK (S : Setup) (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (hdr : HandshakeHdr)
    (adv : KeyIndAdvCutoffState S) : ProbComp (LazyPost × KeyIndAdvCutoffState S) :=
  let st := adv.shCr.base
  if !(hdr.spkId == UInt32.ofNat j.val && hdr.pqspkId == UInt32.ofNat j.val &&
       hdr.opkId? == some (UInt32.ofNat o.val) && hdr.ikAPk.length == 32 && hdr.ekAPk.length == 32) then
    pure (.done .noneResp, adv)
  else if st.usedRecvOPK.contains (k.val, j.val, o.val) then pure (.done .noneResp, adv)
  else if !koskSenderOk P st.principals st.advKeys hdr.ikAPk then pure (.done .noneResp, adv)
  else match st.principals.find? (fun (idx, _) => idx == k.val) with
  | none => pure (.done .noneResp, adv)
  | some (_, kEntry) => match st.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
    | none => pure (.done .noneResp, adv)
    | some (_, bEntry) => match st.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
      | none => pure (.done .noneResp, adv)
      | some (_, oEntry) =>
        if oEntry.consumed then pure (.done .noneResp, adv)
        else tagStepAcceptCore S P k j (.recvOPK k j o) hdr kEntry bEntry (some oEntry.opkSk) (some oEntry.opkPk)
          (st.opkEntries.map fun (idx, e) => if idx == (k.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e))
          ((k.val, j.val, o.val) :: st.usedRecvOPK) st.usedRecvNoOPK adv

@[expose] def tagStepAcceptNoOPK (S : Setup) (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (hdr : HandshakeHdr)
    (adv : KeyIndAdvCutoffState S) : ProbComp (LazyPost × KeyIndAdvCutoffState S) :=
  let st := adv.shCr.base
  if !(hdr.spkId == UInt32.ofNat j.val && hdr.pqspkId == UInt32.ofNat j.val &&
       hdr.opkId? == none && hdr.ikAPk.length == 32 && hdr.ekAPk.length == 32) then
    pure (.done .noneResp, adv)
  else if st.usedRecvNoOPK.contains (k.val, j.val, l.val) then pure (.done .noneResp, adv)
  else if !koskSenderOk P st.principals st.advKeys hdr.ikAPk then pure (.done .noneResp, adv)
  else match st.principals.find? (fun (idx, _) => idx == k.val) with
  | none => pure (.done .noneResp, adv)
  | some (_, kEntry) => match st.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
    | none => pure (.done .noneResp, adv)
    | some (_, bEntry) =>
      tagStepAcceptCore S P k j (.recvNoOPK k j l) hdr kEntry bEntry none none
        st.opkEntries st.usedRecvOPK ((k.val, j.val, l.val) :: st.usedRecvNoOPK) adv

@[expose] def tagStepRevealSessionKey (S : Setup) (sid : SessionId S)
    (adv : KeyIndAdvCutoffState S) : ProbComp (LazyPost × KeyIndAdvCutoffState S) :=
  let st := adv.shCr.base
  match st.sessions.find? (fun e => e.sid == sid) with
  | some e =>
    if e.tested then pure (.done .noneResp, adv)
    else pure (.evalRo e.drKeyReal.rootKey KeyIndResponse.drKeyResp,
      { adv with shCr := { adv.shCr with base := { st with
          sessions := st.sessions.map (fun s => if s.sid == sid then { s with revealed := true } else s) } } })
  | none =>
    match st.respSessions.find? (fun r => r.sid == sid) with
    | none => pure (.done .noneResp, adv)
    | some r =>
      if r.tested then pure (.done .noneResp, adv)
      else pure (.evalRo r.drKeyReal.rootKey KeyIndResponse.drKeyResp,
        { adv with shCr := { adv.shCr with base := { st with
            respSessions := st.respSessions.map (fun x => if x.sid == sid then { x with revealed := true } else x) } } })

@[expose] def tagStepTestSession (testReal : Bool) (S : Setup) (sid : SessionId S)
    (adv : KeyIndAdvCutoffState S) : ProbComp (LazyPost × KeyIndAdvCutoffState S) :=
  let st := adv.shCr.base
  if !isKeyIndSessionTestable st sid then pure (.done .noneResp, adv)
  else match st.sessions.find? (fun e => e.sid == sid) with
  | some e =>
    let adv' := { adv with shCr := { adv.shCr with base := { st with
      sessions := st.sessions.map (fun s => if s.sid == sid then { s with tested := true } else s) } } }
    pure (if testReal then .evalRo e.drKeyReal.rootKey KeyIndResponse.drKeyResp
          else .evalRand e.drKeyRand.rootKey KeyIndResponse.drKeyResp, adv')
  | none =>
    match st.respSessions.find? (fun r => r.sid == sid) with
    | none => pure (.done .noneResp, adv)
    | some r =>
      let adv' := { adv with shCr := { adv.shCr with base := { st with
        respSessions := st.respSessions.map (fun x => if x.sid == sid then { x with tested := true } else x) } } }
      pure (if testReal then .evalRo r.drKeyReal.rootKey KeyIndResponse.drKeyResp
            else .evalRand r.drKeyRand.rootKey KeyIndResponse.drKeyResp, adv')

@[expose] def tagStepView (testReal : Bool) (S : Setup) (P : Primitives) (q : KeyIndQuery S)
    (adv : KeyIndAdvCutoffState S) : ProbComp (LazyPost × KeyIndAdvCutoffState S) :=
  match q with
  | .initiateOPK u i bundle =>
    if bundle.opkB?.isNone then pure (.done .noneResp, adv) else tagStepInitiate S P (.sendOPK u i) u bundle adv
  | .initiateNoOPK u i bundle =>
    if bundle.opkB?.isSome then pure (.done .noneResp, adv) else tagStepInitiate S P (.sendNoOPK u i) u bundle adv
  | .acceptOPK k j o hdr => tagStepAcceptOPK S P k j o hdr adv
  | .acceptNoOPK k j l hdr => tagStepAcceptNoOPK S P k j l hdr adv
  | .revealSessionKey sid => tagStepRevealSessionKey S sid adv
  | .testSession sid => tagStepTestSession testReal S sid adv
  | .roQuery sec => pure (.evalRo sec KeyIndResponse.drKeyResp, { adv with advRoLog := sec :: adv.advRoLog })
  | q_simple => do let (r, adv') ← (pqxdhKeyIndAdvG3Impl S P q_simple).run adv; return (.done r, adv')

@[expose] def pqxdhKeyIndAdvTagImpl (eagerRoHonest eagerRand testReal : Bool) (S : Setup) (P : Primitives) :
    QueryImpl (keyIndSpec S) (StateT (KeyIndLazyState S) ProbComp) :=
  mkLazyKeyIndImpl eagerRoHonest eagerRand S (tagStepView testReal S P)

theorem isInvariant_randLens_finalizeKeyIndG3 (S : Setup) (P : Primitives) (secb : Bool) :
    (randLens S).IsInvariant (fun (p : Bool × KeyIndLazyState S) => finalizeKeyIndG3 S P secb p.1 p.2.adv.shCr) :=
  CacheLens.IsInvariant.of_cache_indep (randLens S) _ (fun _ _ _ => rfl)

theorem isInvariant_roLens_finalizeKeyIndG3 (S : Setup) (P : Primitives) (secb : Bool) :
    (roLens S).IsInvariant (fun (p : Bool × KeyIndLazyState S) => finalizeKeyIndG3 S P secb p.1 p.2.adv.shCr) :=
  CacheLens.IsInvariant.of_cache_indep (roLens S) _ fun a lst c => finalizeKeyIndG3_withShCrRoCache S P secb a c lst.adv.shCr

theorem isInvariant_randLens_badKeyIndFgAny (S : Setup) (P : Primitives) (maxLen : ℕ) :
    (randLens S).IsInvariant (fun (p : Bool × KeyIndLazyState S) =>
      pure (badKeyIndFgAny4 P maxLen p.2.adv.shCr.base p.2.adv.advRoLog)) :=
  CacheLens.IsInvariant.of_cache_indep (randLens S) _ (fun _ _ _ => rfl)

theorem isInvariant_roLens_badKeyIndFgAny (S : Setup) (P : Primitives) (maxLen : ℕ) :
    (roLens S).IsInvariant (fun (p : Bool × KeyIndLazyState S) =>
      pure (badKeyIndFgAny4 P maxLen p.2.adv.shCr.base p.2.adv.advRoLog)) :=
  CacheLens.IsInvariant.of_cache_indep (roLens S) _ fun _ lst c => by
    dsimp only [roLens, withAdvRoCache, withShCrRoCache]; rw [badKeyIndFgAny_withBaseRoCache]

/-! ## Cache lookup, resolution, and `RelEagerTag` -/

theorem evalCache_eq_sample_of_find_none {K : Type} [BEq K] (c : List (K × DRKey)) (k : K)
    (hFind : c.find? (fun (x, _) => x == k) = none) :
    evalCache c k = (sampleDRKey96 >>= fun dk => pure (dk, (k, dk) :: c)) := by simp [evalCache, hFind]

@[expose] def lookupCacheKey (c : List (Bytes × DRKey)) (k : Bytes) : DRKey :=
  match c.find? (fun (x, _) => x == k) with
  | some (_, dk) => dk
  | none => default

theorem evalCache_eq_pure_lookupCacheKey_of_isSome (c : List (Bytes × DRKey)) (k : Bytes)
    (hSome : (c.find? (fun (x, _) => x == k)).isSome = true) :
    evalCache c k = pure (lookupCacheKey c k, c) := by
  cases hFind : c.find? (fun (x, _) => x == k) with
  | none => simp [hFind] at hSome
  | some p => rcases p with ⟨_, _⟩; simp [evalCache, lookupCacheKey, hFind]

theorem lookupCacheKey_evalCache_self (c : List (Bytes × DRKey)) (k : Bytes)
    (q : DRKey × List (Bytes × DRKey)) (hq : q ∈ support (evalCache c k)) :
    lookupCacheKey q.2 k = q.1 ∧ (q.2.find? (fun (x, _) => x == k)).isSome = true := by
  unfold evalCache at hq
  cases hFind : c.find? (fun (x, _) => x == k) with
  | some p => rcases p with ⟨_, _⟩; rw [hFind] at hq; supp_norm; simp [lookupCacheKey, hFind]
  | none => rw [hFind] at hq; supp_norm; simp [lookupCacheKey]

theorem lookupCacheKey_evalCache_preserves (c : List (Bytes × DRKey)) (k k' : Bytes)
    (hSome : (c.find? (fun (x, _) => x == k)).isSome = true)
    (q : DRKey × List (Bytes × DRKey)) (hq : q ∈ support (evalCache c k')) :
    lookupCacheKey q.2 k = lookupCacheKey c k ∧ (q.2.find? (fun (x, _) => x == k)).isSome = true := by
  cases hFind : c.find? (fun (x, _) => x == k) with
  | none => simp [hFind] at hSome
  | some p =>
    unfold evalCache at hq
    cases hFind' : c.find? (fun (x, _) => x == k') with
    | some p' =>
      rcases p' with ⟨_, _⟩; rw [hFind'] at hq
      simp only [support_pure, Set.mem_singleton_iff] at hq; subst hq; exact ⟨rfl, hSome⟩
    | none =>
      rw [hFind'] at hq; supp_norm
      have hne : (k' == k) = false := by
        cases hkk : (k' == k); · rfl
        have : k' = k := by cond_solve
        subst this; rw [hFind] at hFind'; cases hFind'
      simp [lookupCacheKey, List.find?, hne, hFind]

theorem find_none_of_length_lt (c : List (Bytes × DRKey)) (k : Bytes) (n : ℕ)
    (hLen : ∀ p ∈ c, p.1.length < n) (hk : k.length = n) :
    c.find? (fun (x, _) => x == k) = none := by
  rw [List.find?_eq_none]; rintro ⟨x, dk⟩ hMem hEq
  have hx : x = k := by cond_solve
  have := hLen (x, dk) hMem; subst hx; bound_solve

theorem lookupCacheKey_cons_of_find_none_of_isSome (c : List (Bytes × DRKey)) (k pid : Bytes) (dk : DRKey)
    (hSome : (c.find? (fun (x, _) => x == k)).isSome = true)
    (hNone : c.find? (fun (x, _) => x == pid) = none) :
    lookupCacheKey ((pid, dk) :: c) k = lookupCacheKey c k ∧
    ((((pid, dk) :: c).find? (fun (x, _) => x == k)).isSome = true) := by
  have hne : (pid == k) = false := by
    cases hpk : (pid == k); · rfl
    have : pid = k := by cond_solve
    subst this; simp [hNone] at hSome
  simp [lookupCacheKey, List.find?, hne, hSome]

@[expose] def resolveSessionEntry {S : Setup} (roCache randCache : List (Bytes × DRKey))
    (s : KeyIndInitiatorEntry S) : KeyIndInitiatorEntry S :=
  { s with drKeyReal := lookupCacheKey roCache s.drKeyReal.rootKey,
           drKeyRand := lookupCacheKey randCache s.drKeyRand.rootKey }

@[expose] def resolveRespEntry {S : Setup} (roCache randCache : List (Bytes × DRKey))
    (r : KeyIndRespEntry S) : KeyIndRespEntry S :=
  { r with drKeyReal := lookupCacheKey roCache r.drKeyReal.rootKey,
           drKeyRand := lookupCacheKey randCache r.drKeyRand.rootKey }

@[expose] def resolveLazyBase {S : Setup} (randCache : List (Bytes × DRKey)) (st : KeyIndState S) : KeyIndState S :=
  { st with sessions := st.sessions.map (resolveSessionEntry st.roCache randCache),
            respSessions := st.respSessions.map (resolveRespEntry st.roCache randCache) }

@[expose] def resolveLazyShCr {S : Setup} (randCache : List (Bytes × DRKey)) (hst : KeyIndShCrState S) :
    KeyIndShCrState S :=
  { hst with base := resolveLazyBase randCache hst.base }

@[expose] def resolveLazyAdv {S : Setup} (lst : KeyIndLazyState S) : KeyIndAdvCutoffState S :=
  { lst.adv with shCr := resolveLazyShCr lst.randCache lst.adv.shCr }

structure WellFormedLazy {S : Setup} (lst : KeyIndLazyState S) : Prop where
  sess_ro : ∀ s ∈ lst.adv.shCr.base.sessions,
    (lst.adv.shCr.base.roCache.find? (fun (x, _) => x == s.drKeyReal.rootKey)).isSome = true
  sess_rand : ∀ s ∈ lst.adv.shCr.base.sessions,
    (lst.randCache.find? (fun (x, _) => x == s.drKeyRand.rootKey)).isSome = true
  resp_ro : ∀ r ∈ lst.adv.shCr.base.respSessions,
    (lst.adv.shCr.base.roCache.find? (fun (x, _) => x == r.drKeyReal.rootKey)).isSome = true
  resp_rand : ∀ r ∈ lst.adv.shCr.base.respSessions,
    (lst.randCache.find? (fun (x, _) => x == r.drKeyRand.rootKey)).isSome = true
  rand_len : ∀ p ∈ lst.randCache,
    p.1.length < lst.adv.shCr.base.sessions.length + lst.adv.shCr.base.respSessions.length

@[simp] theorem eraseStateKeysAndCache_resolveLazyBase {S : Setup} (randCache : List (Bytes × DRKey))
    (st : KeyIndState S) : eraseStateKeysAndCache (resolveLazyBase randCache st) = eraseStateKeysAndCache st := by
  unfold eraseStateKeysAndCache resolveLazyBase; simp [List.map_map, Function.comp_def, eraseSessionKeys, eraseRespKeys, resolveSessionEntry, resolveRespEntry]

@[simp] theorem finalizeKeyIndG3_resolveLazyShCr (S : Setup) (P : Primitives)
    (secb b' : Bool) (randCache : List (Bytes × DRKey)) (hst : KeyIndShCrState S) :
    finalizeKeyIndG3 S P secb b' (resolveLazyShCr randCache hst) = finalizeKeyIndG3 S P secb b' hst := by
  rw [← finalizeKeyIndG3_eraseShCrKeysAndCache S P secb b' (resolveLazyShCr randCache hst),
    ← finalizeKeyIndG3_eraseShCrKeysAndCache S P secb b' hst]
  congr 1; simp [eraseShCrKeysAndCache, resolveLazyShCr]

@[simp] theorem badKeyIndFgAny_resolveLazyBase {S : Setup} (P : Primitives) (maxLen : ℕ)
    (randCache : List (Bytes × DRKey)) (st : KeyIndState S) (advRoLog : List Bytes) :
    badKeyIndFgAny4 P maxLen (resolveLazyBase randCache st) advRoLog = badKeyIndFgAny4 P maxLen st advRoLog := by
  rw [← badKeyIndFgAny4_eraseStateKeysAndCache P maxLen (resolveLazyBase randCache st) advRoLog,
    eraseStateKeysAndCache_resolveLazyBase, badKeyIndFgAny4_eraseStateKeysAndCache]

theorem map_resolveSessionEntry_evalCache_ro {S : Setup} (roCache randCache : List (Bytes × DRKey)) (sec : Bytes)
    (sessions : List (KeyIndInitiatorEntry S))
    (hRo : ∀ s ∈ sessions, (roCache.find? (fun (x, _) => x == s.drKeyReal.rootKey)).isSome = true)
    (q : DRKey × List (Bytes × DRKey)) (hq : q ∈ support (evalCache roCache sec)) :
    sessions.map (resolveSessionEntry q.2 randCache) = sessions.map (resolveSessionEntry roCache randCache) :=
  List.map_congr_left fun s hs => by
    simp [resolveSessionEntry, (lookupCacheKey_evalCache_preserves roCache s.drKeyReal.rootKey sec (hRo s hs) q hq).1]

theorem map_resolveRespEntry_evalCache_ro {S : Setup} (roCache randCache : List (Bytes × DRKey)) (sec : Bytes)
    (respSessions : List (KeyIndRespEntry S))
    (hRo : ∀ r ∈ respSessions, (roCache.find? (fun (x, _) => x == r.drKeyReal.rootKey)).isSome = true)
    (q : DRKey × List (Bytes × DRKey)) (hq : q ∈ support (evalCache roCache sec)) :
    respSessions.map (resolveRespEntry q.2 randCache) = respSessions.map (resolveRespEntry roCache randCache) :=
  List.map_congr_left fun r hr => by
    simp [resolveRespEntry, (lookupCacheKey_evalCache_preserves roCache r.drKeyReal.rootKey sec (hRo r hr) q hq).1]

theorem map_resolveSessionEntry_cons_rand {S : Setup} (roCache randCache : List (Bytes × DRKey))
    (pid : Bytes) (dk : DRKey) (sessions : List (KeyIndInitiatorEntry S))
    (hRand : ∀ s ∈ sessions, (randCache.find? (fun (x, _) => x == s.drKeyRand.rootKey)).isSome = true)
    (hNone : randCache.find? (fun (x, _) => x == pid) = none) :
    sessions.map (resolveSessionEntry roCache ((pid, dk) :: randCache)) =
      sessions.map (resolveSessionEntry roCache randCache) :=
  List.map_congr_left fun s hs => by
    simp [resolveSessionEntry, (lookupCacheKey_cons_of_find_none_of_isSome randCache s.drKeyRand.rootKey pid dk (hRand s hs) hNone).1]

theorem map_resolveRespEntry_cons_rand {S : Setup} (roCache randCache : List (Bytes × DRKey))
    (pid : Bytes) (dk : DRKey) (respSessions : List (KeyIndRespEntry S))
    (hRand : ∀ r ∈ respSessions, (randCache.find? (fun (x, _) => x == r.drKeyRand.rootKey)).isSome = true)
    (hNone : randCache.find? (fun (x, _) => x == pid) = none) :
    respSessions.map (resolveRespEntry roCache ((pid, dk) :: randCache)) =
      respSessions.map (resolveRespEntry roCache randCache) :=
  List.map_congr_left fun r hr => by
    simp [resolveRespEntry, (lookupCacheKey_cons_of_find_none_of_isSome randCache r.drKeyRand.rootKey pid dk (hRand r hr) hNone).1]

theorem find_partner_map_resolveSessionEntry {S : Setup} (P : Primitives)
    (roCache randCache : List (Bytes × DRKey)) (sessions : List (KeyIndInitiatorEntry S)) (r : KeyIndRespEntry S) :
    (sessions.map (resolveSessionEntry roCache randCache)).find? (fun s => keyIndPartner P s r) =
      (sessions.find? (fun s => keyIndPartner P s r)).map (resolveSessionEntry roCache randCache) :=
  find?_map_of_pred_eq (resolveSessionEntry roCache randCache) _ (fun _ => rfl) sessions

theorem evalHkdfOrRo_true_eq_evalCache (P : Primitives) (c : List (Bytes × DRKey)) (sec : Bytes) :
    evalHkdfOrRo true P c sec = evalCache c sec := by
  unfold evalHkdfOrRo evalCache; cases c.find? (fun (s, _) => s == sec) <;> simp

@[expose] def RelEagerTag {S : Setup} (s1 : KeyIndAdvCutoffState S) (s2 : KeyIndLazyState S) : Prop :=
  s1 = resolveLazyAdv s2 ∧ WellFormedLazy s2

theorem relEagerTag_empty (S : Setup) :
    RelEagerTag { shCr := { base := KeyIndState.empty S true }, advRoLog := [] } (KeyIndLazyState.empty S) :=
  ⟨rfl, ⟨by simp [KeyIndLazyState.empty, KeyIndState.empty], by simp [KeyIndLazyState.empty, KeyIndState.empty],
    by simp [KeyIndLazyState.empty, KeyIndState.empty], by simp [KeyIndLazyState.empty, KeyIndState.empty],
    by simp [KeyIndLazyState.empty, KeyIndState.empty]⟩⟩

@[simp] theorem liftShCrBase_run {S : Setup} {α : Type} (m : StateT (KeyIndState S) ProbComp α)
    (hst : KeyIndShCrState S) :
    (liftShCrBase m).run hst = (do let (a, base') ← m.run hst.base; pure (a, { hst with base := base' })) := rfl

@[simp] theorem find_cons_isSome_of_isSome {α β : Type} [BEq α] (k : α) (v : β) (c : List (α × β)) (x : α)
    (h : (c.find? (fun (s, _) => s == x)).isSome = true) :
    (((k, v) :: c).find? (fun (s, _) => s == x)).isSome = true := by
  simp only [List.find?_cons]; cases k == x <;> simp [h]

@[simp] theorem lookupCacheKey_cons_self (c : List (Bytes × DRKey)) (k : Bytes) (v : DRKey) :
    lookupCacheKey ((k, v) :: c) k = v := by simp [lookupCacheKey]

theorem pqxdhKeyIndAdvTagImpl_run {S : Setup} (eagerRoHonest eagerRand testReal : Bool)
    (P : Primitives) (q : KeyIndQuery S) (lst : KeyIndLazyState S) :
    (pqxdhKeyIndAdvTagImpl eagerRoHonest eagerRand testReal S P q).run lst =
      (do let (post, adv') ← tagStepView testReal S P q (getLazyView lst)
          runLazyPost eagerRoHonest eagerRand S post (setLazyView adv' lst)) := by
  simp [pqxdhKeyIndAdvTagImpl, mkLazyKeyIndImpl, liftTagView, StateT.run_mk]

/-! ## Per-query `RelEagerTag` step lemmas -/

theorem liftShCrBase_resolveLazyShCr {S : Setup} {α : Type} (randCache : List (Bytes × DRKey))
    (m : StateT (KeyIndState S) ProbComp α) (hst : KeyIndShCrState S)
    (hm : m.run (resolveLazyBase randCache hst.base) =
      Prod.map id (resolveLazyBase randCache) <$> m.run hst.base) :
    (liftShCrBase m).run (resolveLazyShCr randCache hst) =
      Prod.map id (resolveLazyShCr randCache) <$> (liftShCrBase m).run hst :=
  liftShCrBase_commutes (resolveLazyBase randCache) m hst hm

theorem liftKeyIndAdvShCr_resolveLazyAdv {S : Setup} (randCache : List (Bytes × DRKey))
    (m : StateT (KeyIndShCrState S) ProbComp KeyIndResponse) (adv : KeyIndAdvCutoffState S)
    (hm : m.run (resolveLazyShCr randCache adv.shCr) =
      Prod.map id (resolveLazyShCr randCache) <$> m.run adv.shCr) :
    (liftKeyIndAdvShCr m).run { adv with shCr := resolveLazyShCr randCache adv.shCr } =
      Prod.map id (fun a => { a with shCr := resolveLazyShCr randCache a.shCr }) <$>
        (liftKeyIndAdvShCr m).run adv :=
  liftKeyIndAdvShCr_commutes (resolveLazyShCr randCache) m adv hm

theorem evalDist_step_relEagerTag_of_simple {S : Setup} (testReal : Bool) (P : Primitives)
    (q : KeyIndQuery S) (hSimple : IsSimpleKeyIndQuery q)
    (lst : KeyIndLazyState S) (hWF : WellFormedLazy lst)
    (k1 : KeyIndResponse × KeyIndAdvCutoffState S → ProbComp Bool)
    (k2 : KeyIndResponse × KeyIndLazyState S → ProbComp Bool)
    (hk : ∀ r s1' s2', RelEagerTag s1' s2' → 𝒟[k1 (r, s1')] = 𝒟[k2 (r, s2')]) :
    𝒟[(pqxdhKeyIndAdvTestImpl testReal S P q).run (resolveLazyAdv lst) >>= k1] =
      𝒟[(pqxdhKeyIndAdvTagImpl true true testReal S P q).run lst >>= k2] := by
  have hBase1 : (pqxdhKeyIndImpl true S P q).run (resolveLazyBase lst.randCache lst.adv.shCr.base) =
      Prod.map id (resolveLazyBase lst.randCache) <$> (pqxdhKeyIndImpl true S P q).run lst.adv.shCr.base :=
    pqxdhKeyIndImpl_commutes_simple P (resolveLazyBase lst.randCache)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) q hSimple lst.adv.shCr.base
  have hBase2 : PreservesAt (fun s => (s.sessions, s.respSessions, s.roCache)) lst.adv.shCr.base
      (pqxdhKeyIndImpl true S P q) := by
    rcases hSimple with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | rfl | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;>
      (unfold pqxdhKeyIndImpl; dsimp only; prove_preserves_at)
  have hCache := pqxdhKeyIndAdvG3Impl_withAdvRoCache_of_simple S P q hSimple
    (withAdvRoCache [] lst.adv) lst.adv.shCr.base.roCache
  change (pqxdhKeyIndAdvG3Impl S P q).run lst.adv = _ at hCache
  have hTag : (pqxdhKeyIndAdvTagImpl true true testReal S P q).run lst =
      ((pqxdhKeyIndAdvG3Impl S P q).run lst.adv >>= fun (r, adv') => pure (r, { lst with adv := adv' })) := by
    rcases hSimple with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | rfl | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;>
    · dsimp only [pqxdhKeyIndAdvTagImpl, mkLazyKeyIndImpl, tagStepView, liftTagView, getLazyView, setLazyView]
      rw [StateT.run_mk, hCache]; simp [runLazyPost, Prod.map, map_eq_bind_pure_comp, bind_assoc]
  have hAdv : (pqxdhKeyIndAdvTestImpl testReal S P q).run (resolveLazyAdv lst) =
      Prod.map id (fun a => { a with shCr := resolveLazyShCr lst.randCache a.shCr }) <$>
        (pqxdhKeyIndAdvG3Impl S P q).run lst.adv := by
    rcases hSimple with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | rfl | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;>
      exact liftKeyIndAdvShCr_commutes (resolveLazyShCr lst.randCache) (liftShCrBase (pqxdhKeyIndImpl true S P _)) lst.adv
        (liftShCrBase_commutes (resolveLazyBase lst.randCache) _ lst.adv.shCr hBase1)
  rw [hTag, hAdv, bind_map_left, bind_assoc]
  refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun z hz => ?_
  have hzBase : (z.1, z.2.shCr.base) ∈ support ((pqxdhKeyIndImpl true S P q).run lst.adv.shCr.base) := by
    have h1 : Prod.map id ShCrState.base <$>
        (Prod.map id KeyIndAdvCutoffState.shCr <$> ((pqxdhKeyIndAdvG3Impl S P q).run lst.adv)) =
        (pqxdhKeyIndImpl true S P q).run lst.adv.shCr.base := by
      rw [pqxdhKeyIndAdvG3Impl_shCr, map_base_pqxdhKeyIndShCrImpl_false]
    rw [← h1]; simp only [Functor.map_map, support_map, Set.mem_image]; exact ⟨z, hz, rfl⟩
  rcases Prod.mk.inj (hBase2 _ hzBase) with ⟨hSess, hRest⟩
  rcases Prod.mk.inj hRest with ⟨hResp, hRo⟩
  exact hk z.1 _ { lst with adv := z.2 }
    ⟨rfl, hSess ▸ hRo ▸ hWF.sess_ro, hSess ▸ hWF.sess_rand, hResp ▸ hRo ▸ hWF.resp_ro,
      hResp ▸ hWF.resp_rand, hSess ▸ hResp ▸ hWF.rand_len⟩

theorem evalDist_step_relEagerTag_roQuery {S : Setup} (testReal : Bool) (P : Primitives)
    (sec : Bytes) (lst : KeyIndLazyState S) (hWF : WellFormedLazy lst)
    (k1 : KeyIndResponse × KeyIndAdvCutoffState S → ProbComp Bool)
    (k2 : KeyIndResponse × KeyIndLazyState S → ProbComp Bool)
    (hk : ∀ r s1' s2', RelEagerTag s1' s2' → 𝒟[k1 (r, s1')] = 𝒟[k2 (r, s2')]) :
    𝒟[(pqxdhKeyIndAdvTestImpl testReal S P (.roQuery sec)).run (resolveLazyAdv lst) >>= k1] =
      𝒟[(pqxdhKeyIndAdvTagImpl true true testReal S P (.roQuery sec)).run lst >>= k2] := by
  have hLHS : ((pqxdhKeyIndAdvTestImpl testReal S P (.roQuery sec)).run (resolveLazyAdv lst) >>= k1) =
      (evalCache lst.adv.shCr.base.roCache sec >>= fun q =>
        let rb := resolveLazyBase lst.randCache lst.adv.shCr.base
        let adv' : KeyIndAdvCutoffState S :=
          { shCr := { lst.adv.shCr with base := { rb with roCache := q.2 } },
            advRoLog := sec :: lst.adv.advRoLog }
        k1 (.drKeyResp q.1, adv')) := by
    dsimp only [pqxdhKeyIndAdvTestImpl, pqxdhKeyIndAdvG3Impl, pqxdhKeyIndShCrImpl,
      liftKeyIndShCrBase, pqxdhKeyIndImpl, resolveLazyAdv, resolveLazyShCr]
    simp only [StateT.run_mk, liftShCrBase_run, StateT.run_bind, StateT.run_get, pure_bind,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_monadLift, monadLift_self,
      StateT.run_set, StateT.run_pure, bind_assoc]
    change (evalHkdfOrRo true P lst.adv.shCr.base.roCache sec >>= _) = _
    rw [evalHkdfOrRo_true_eq_evalCache]
  have hRHS : ((pqxdhKeyIndAdvTagImpl true true testReal S P (.roQuery sec)).run lst >>= k2) =
      (evalCache lst.adv.shCr.base.roCache sec >>= fun q =>
        k2 (.drKeyResp q.1, { lst with adv := {
          shCr := { lst.adv.shCr with base := { lst.adv.shCr.base with roCache := q.2 } },
          advRoLog := sec :: lst.adv.advRoLog } })) := by
    dsimp only [pqxdhKeyIndAdvTagImpl, mkLazyKeyIndImpl, tagStepView, liftTagView,
      getLazyView, setLazyView, runLazyPost, roLens, CacheLens.eval, withAdvRoCache, withShCrRoCache, withBaseRoCache]
    simp only [StateT.run_mk, pure_bind, bind_assoc]
  rw [hLHS, hRHS]
  refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun q hq => ?_
  refine hk (.drKeyResp q.1) _ _ ⟨?_,
    fun s hs => (lookupCacheKey_evalCache_preserves _ s.drKeyReal.rootKey sec (hWF.sess_ro s hs) q hq).2,
    hWF.sess_rand,
    fun r hr => (lookupCacheKey_evalCache_preserves _ r.drKeyReal.rootKey sec (hWF.resp_ro r hr) q hq).2,
    hWF.resp_rand, hWF.rand_len⟩
  simp [resolveLazyAdv, resolveLazyShCr, resolveLazyBase,
    map_resolveSessionEntry_evalCache_ro _ _ sec _ hWF.sess_ro q hq,
    map_resolveRespEntry_evalCache_ro _ _ sec _ hWF.resp_ro q hq]

private theorem relEagerTag_of_map_flags {S : Setup} (lst : KeyIndLazyState S) (hWF : WellFormedLazy lst)
    (fS : KeyIndInitiatorEntry S → KeyIndInitiatorEntry S) (fR : KeyIndRespEntry S → KeyIndRespEntry S)
    (hS : ∀ s, (fS s).drKeyReal = s.drKeyReal ∧ (fS s).drKeyRand = s.drKeyRand)
    (hR : ∀ r, (fR r).drKeyReal = r.drKeyReal ∧ (fR r).drKeyRand = r.drKeyRand)
    (hCommS : ∀ s, resolveSessionEntry lst.adv.shCr.base.roCache lst.randCache (fS s) =
      fS (resolveSessionEntry lst.adv.shCr.base.roCache lst.randCache s))
    (hCommR : ∀ r, resolveRespEntry lst.adv.shCr.base.roCache lst.randCache (fR r) =
      fR (resolveRespEntry lst.adv.shCr.base.roCache lst.randCache r)) :
    RelEagerTag
      { shCr := { lst.adv.shCr with base := { resolveLazyBase lst.randCache lst.adv.shCr.base with
          sessions := (resolveLazyBase lst.randCache lst.adv.shCr.base).sessions.map fS,
          respSessions := (resolveLazyBase lst.randCache lst.adv.shCr.base).respSessions.map fR } },
        advRoLog := lst.adv.advRoLog }
      { lst with adv := { lst.adv with shCr := { lst.adv.shCr with base := { lst.adv.shCr.base with
          sessions := lst.adv.shCr.base.sessions.map fS,
          respSessions := lst.adv.shCr.base.respSessions.map fR } } } } :=
  ⟨by simp only [resolveLazyAdv, resolveLazyShCr, resolveLazyBase, List.map_map]
      congr 2; congr 1; exact List.map_congr_left fun x _ => (hCommS x).symm; exact List.map_congr_left fun x _ => (hCommR x).symm,
   ⟨fun s hs => by rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩; rw [(hS s0).1]; exact hWF.sess_ro s0 hs0,
    fun s hs => by rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩; rw [(hS s0).2]; exact hWF.sess_rand s0 hs0,
    fun r hr => by rcases List.mem_map.mp hr with ⟨r0, hr0, rfl⟩; rw [(hR r0).1]; exact hWF.resp_ro r0 hr0,
    fun r hr => by rcases List.mem_map.mp hr with ⟨r0, hr0, rfl⟩; rw [(hR r0).2]; exact hWF.resp_rand r0 hr0,
    fun p hp => by simpa [List.length_map] using hWF.rand_len p hp⟩⟩

theorem evalDist_step_relEagerTag_revealSessionKey {S : Setup} (testReal : Bool) (P : Primitives)
    (sid : SessionId S) (lst : KeyIndLazyState S) (hWF : WellFormedLazy lst)
    (k1 : KeyIndResponse × KeyIndAdvCutoffState S → ProbComp Bool)
    (k2 : KeyIndResponse × KeyIndLazyState S → ProbComp Bool)
    (hk : ∀ r s1' s2', RelEagerTag s1' s2' → 𝒟[k1 (r, s1')] = 𝒟[k2 (r, s2')]) :
    𝒟[(pqxdhKeyIndAdvTestImpl testReal S P (.revealSessionKey sid)).run (resolveLazyAdv lst) >>= k1] =
      𝒟[(pqxdhKeyIndAdvTagImpl true true testReal S P (.revealSessionKey sid)).run lst >>= k2] := by
  have hNone := hk .noneResp (resolveLazyAdv lst) lst ⟨rfl, hWF⟩
  rw [pqxdhKeyIndAdvTagImpl_run]; dsimp only [tagStepView, tagStepRevealSessionKey]
  change 𝒟[(liftKeyIndAdvShCr (liftKeyIndShCrBase (pqxdhKeyIndImpl true S P (.revealSessionKey sid)))).run
      (resolveLazyAdv lst) >>= k1] = _
  simp only [liftKeyIndAdvShCr, liftKeyIndShCrBase, liftShCrBase_run, pqxdhKeyIndImpl, StateT.run_mk,
    StateT.run_bind, StateT.run_get, pure_bind, bind_assoc]
  have hFS := find?_map_of_pred_eq (resolveSessionEntry lst.adv.shCr.base.roCache lst.randCache)
    (fun e => e.sid == sid) (fun _ => rfl) lst.adv.shCr.base.sessions
  have hFR := find?_map_of_pred_eq (resolveRespEntry lst.adv.shCr.base.roCache lst.randCache)
    (fun r => r.sid == sid) (fun _ => rfl) lst.adv.shCr.base.respSessions
  dsimp only [resolveLazyAdv, resolveLazyShCr, resolveLazyBase, getLazyView, withAdvRoCache, withShCrRoCache, withBaseRoCache]
  rw [hFS, hFR]
  cases hS : lst.adv.shCr.base.sessions.find? (fun e => e.sid == sid) with
  | some e =>
    dsimp only [Option.map, resolveSessionEntry]
    cases e.tested
    · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
        runLazyPost, roLens, CacheLens.eval, setLazyView, withAdvRoCache, withShCrRoCache, withBaseRoCache, bind_assoc]
      rw [evalCache_eq_pure_lookupCacheKey_of_isSome _ e.drKeyReal.rootKey (hWF.sess_ro e (List.mem_of_find?_eq_some hS)), pure_bind]
      exact hk _ _ _ (by
        simpa [resolveLazyBase] using relEagerTag_of_map_flags lst hWF
          (fun s => if s.sid == sid then { s with revealed := true } else s) id
          (fun s => by cond_solve!) (fun _ => ⟨rfl, rfl⟩)
          (fun s => by dsimp only [resolveSessionEntry]; cond_solve!) (fun _ => rfl))
    · simp only [↓reduceIte, StateT.run_pure, pure_bind, runLazyPost, setLazyView,
        withAdvRoCache, withShCrRoCache, withBaseRoCache]
      exact hNone
  | none =>
    dsimp only [Option.map]
    cases hR : lst.adv.shCr.base.respSessions.find? (fun r => r.sid == sid) with
    | none =>
      simp only [StateT.run_pure, pure_bind, runLazyPost, setLazyView,
        withAdvRoCache, withShCrRoCache, withBaseRoCache]
      exact hNone
    | some r =>
      dsimp only [Option.map, resolveRespEntry]
      cases r.tested
      · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
          runLazyPost, roLens, CacheLens.eval, setLazyView, withAdvRoCache, withShCrRoCache, withBaseRoCache, bind_assoc]
        rw [evalCache_eq_pure_lookupCacheKey_of_isSome _ r.drKeyReal.rootKey (hWF.resp_ro r (List.mem_of_find?_eq_some hR)), pure_bind]
        exact hk _ _ _ (by
          simpa [resolveLazyBase] using relEagerTag_of_map_flags lst hWF id
            (fun x => if x.sid == sid then { x with revealed := true } else x)
            (fun _ => ⟨rfl, rfl⟩) (fun x => by cond_solve!)
            (fun _ => rfl) (fun x => by dsimp only [resolveRespEntry]; cond_solve!))
      · simp only [↓reduceIte, StateT.run_pure, pure_bind, runLazyPost, setLazyView,
          withAdvRoCache, withShCrRoCache, withBaseRoCache]
        exact hNone

theorem evalDist_step_relEagerTag_testSession {S : Setup} (testReal : Bool) (P : Primitives)
    (sid : SessionId S) (lst : KeyIndLazyState S) (hWF : WellFormedLazy lst)
    (k1 : KeyIndResponse × KeyIndAdvCutoffState S → ProbComp Bool)
    (k2 : KeyIndResponse × KeyIndLazyState S → ProbComp Bool)
    (hk : ∀ r s1' s2', RelEagerTag s1' s2' → 𝒟[k1 (r, s1')] = 𝒟[k2 (r, s2')]) :
    𝒟[(pqxdhKeyIndAdvTestImpl testReal S P (.testSession sid)).run (resolveLazyAdv lst) >>= k1] =
      𝒟[(pqxdhKeyIndAdvTagImpl true true testReal S P (.testSession sid)).run lst >>= k2] := by
  have hNone := hk .noneResp (resolveLazyAdv lst) lst ⟨rfl, hWF⟩
  rw [pqxdhKeyIndAdvTagImpl_run]; dsimp only [tagStepView, tagStepTestSession]
  change 𝒟[(liftKeyIndAdvShCr (liftKeyIndShCrBase (runKeyIndTestSession testReal S sid))).run
      (resolveLazyAdv lst) >>= k1] = _
  simp only [liftKeyIndAdvShCr, liftKeyIndShCrBase, liftShCrBase_run, runKeyIndTestSession, StateT.run_mk,
    StateT.run_bind, StateT.run_get, pure_bind, bind_assoc]
  have hFS := find?_map_of_pred_eq (resolveSessionEntry lst.adv.shCr.base.roCache lst.randCache)
    (fun e => e.sid == sid) (fun _ => rfl) lst.adv.shCr.base.sessions
  have hFR := find?_map_of_pred_eq (resolveRespEntry lst.adv.shCr.base.roCache lst.randCache)
    (fun r => r.sid == sid) (fun _ => rfl) lst.adv.shCr.base.respSessions
  have hTestable : isKeyIndSessionTestable (resolveLazyBase lst.randCache lst.adv.shCr.base) sid =
      isKeyIndSessionTestable lst.adv.shCr.base sid := by
    unfold isKeyIndSessionTestable resolveLazyBase; dsimp only; rw [hFS, hFR]
    cases lst.adv.shCr.base.sessions.find? (fun e => e.sid == sid) <;> [cases lst.adv.shCr.base.respSessions.find? (fun r => r.sid == sid) <;> rfl; rfl]
  have hTestableRo : isKeyIndSessionTestable (withBaseRoCache [] lst.adv.shCr.base) sid =
      isKeyIndSessionTestable lst.adv.shCr.base sid := rfl
  dsimp only [resolveLazyAdv, resolveLazyShCr, getLazyView, withAdvRoCache, withShCrRoCache]
  simp only [hTestable, hTestableRo]; dsimp only [resolveLazyBase, withBaseRoCache]; rw [hFS, hFR]
  rcases Bool.eq_false_or_eq_true (isKeyIndSessionTestable lst.adv.shCr.base sid) with hTest | hTest <;>
    simp only [hTest, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  · cases hS : lst.adv.shCr.base.sessions.find? (fun e => e.sid == sid) with
    | some e =>
      dsimp only [Option.map, resolveSessionEntry]
      have hMem := List.mem_of_find?_eq_some hS
      have hRel' := relEagerTag_of_map_flags lst hWF
        (fun s => if s.sid == sid then { s with tested := true } else s) id
        (fun s => by cond_solve!) (fun _ => ⟨rfl, rfl⟩)
        (fun s => by dsimp only [resolveSessionEntry]; cond_solve!) (fun _ => rfl)
      cases testReal <;> (
        simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
          runLazyPost, randLens, roLens, CacheLens.eval, setLazyView, withAdvRoCache, withShCrRoCache, withBaseRoCache, bind_assoc]
        first
        | rw [evalCache_eq_pure_lookupCacheKey_of_isSome _ e.drKeyRand.rootKey (hWF.sess_rand e hMem), pure_bind]
        | rw [evalCache_eq_pure_lookupCacheKey_of_isSome _ e.drKeyReal.rootKey (hWF.sess_ro e hMem), pure_bind]
        exact hk _ _ _ (by simpa [resolveLazyBase] using hRel'))
    | none =>
      dsimp only [Option.map]
      cases hR : lst.adv.shCr.base.respSessions.find? (fun r => r.sid == sid) with
      | none =>
        simp only [StateT.run_pure, pure_bind, runLazyPost, setLazyView, withAdvRoCache, withShCrRoCache, withBaseRoCache]
        exact hNone
      | some r =>
        dsimp only [Option.map, resolveRespEntry]
        have hMem := List.mem_of_find?_eq_some hR
        have hRel' := relEagerTag_of_map_flags lst hWF id
          (fun x => if x.sid == sid then { x with tested := true } else x)
          (fun _ => ⟨rfl, rfl⟩) (fun x => by cond_solve!)
          (fun _ => rfl) (fun x => by dsimp only [resolveRespEntry]; cond_solve!)
        cases testReal <;> (
          simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
            runLazyPost, randLens, roLens, CacheLens.eval, setLazyView, withAdvRoCache, withShCrRoCache, withBaseRoCache, bind_assoc]
          first
          | rw [evalCache_eq_pure_lookupCacheKey_of_isSome _ r.drKeyRand.rootKey (hWF.resp_rand r hMem), pure_bind]
          | rw [evalCache_eq_pure_lookupCacheKey_of_isSome _ r.drKeyReal.rootKey (hWF.resp_ro r hMem), pure_bind]
          exact hk _ _ _ (by simpa [resolveLazyBase] using hRel'))
  · simp only [StateT.run_pure, pure_bind, runLazyPost, setLazyView, withAdvRoCache, withShCrRoCache, withBaseRoCache]
    exact hNone

theorem evalDist_step_relEagerTag_initiate {S : Setup} (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput)
    (adv : KeyIndAdvCutoffState S) (lst : KeyIndLazyState S) (hRel : RelEagerTag adv lst)
    (k1 : KeyIndResponse × KeyIndAdvCutoffState S → ProbComp Bool)
    (k2 : KeyIndResponse × KeyIndLazyState S → ProbComp Bool)
    (hk : ∀ r s1' s2', RelEagerTag s1' s2' → 𝒟[k1 (r, s1')] = 𝒟[k2 (r, s2')]) :
    𝒟[(liftKeyIndAdvShCr (runKeyIndShCrInitiate false S P sid u bundle)).run adv >>= k1] =
      𝒟[(do let (post, adv') ← tagStepInitiate S P sid u bundle (getLazyView lst)
            runLazyPost true true S post (setLazyView adv' lst)) >>= k2] := by
  rcases hRel with ⟨rfl, hWF⟩
  have hNone := hk .noneResp (resolveLazyAdv lst) lst ⟨rfl, hWF⟩
  have hGetView :
      (tagStepInitiate S P sid u bundle (getLazyView lst) >>= fun (post, adv') =>
        runLazyPost true true S post (setLazyView adv' lst)) =
      (tagStepInitiate S P sid u bundle lst.adv >>= fun (post, adv') =>
        runLazyPost true true S post { lst with adv := adv' }) := by
    unfold tagStepInitiate getLazyView setLazyView withAdvRoCache withShCrRoCache freshPidBytes; dsimp only
    rw [show preCheckKeyInd S P sid u bundle (withBaseRoCache [] lst.adv.shCr.base) =
        preCheckKeyInd S P sid u bundle lst.adv.shCr.base from rfl]
    dsimp only [withBaseRoCache]
    cases preCheckKeyInd S P sid u bundle lst.adv.shCr.base with
    | none => simp only [pure_bind]
    | some _ =>
      simp only [bind_assoc]; refine bind_congr fun _ => bind_congr fun kemCoins => ?_
      rcases Bool.eq_false_or_eq_true (checkBundleSigs P lst.adv.shCr.base.principals bundle) with hS | hS <;>
        simp only [hS, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, pure_bind]
      cases P.kemEncaps bundle.pqspkB kemCoins with
      | none => simp only [pure_bind]
      | some kp => rcases kp with ⟨_, _⟩; simp only [applyShCrFinish, pure_bind]
  rw [hGetView]
  dsimp only [liftKeyIndAdvShCr, runKeyIndShCrInitiate, tagStepInitiate, resolveLazyAdv, resolveLazyShCr]
  rw [StateT.run_mk]; dsimp only [runShCrInitiate2, StateT.run]
  rw [show preCheckKeyInd S P sid u bundle (resolveLazyBase lst.randCache lst.adv.shCr.base) =
      preCheckKeyInd S P sid u bundle lst.adv.shCr.base from by
        unfold preCheckKeyInd resolveLazyBase; dsimp only; rw [List.any_map]; rfl]
  cases preCheckKeyInd S P sid u bundle lst.adv.shCr.base with
  | none => simp only [pure_bind, runLazyPost]; exact hNone
  | some uEntry =>
    simp only [bind_assoc, pure_bind]
    refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun ekASk _ =>
      OracleComp.evalDist_bind_congr_of_support _ _ _ fun kemCoins _ => ?_
    change 𝒟[(if !checkBundleSigs P lst.adv.shCr.base.principals bundle then _ else _) >>= _] = _
    by_cases hSigs : !checkBundleSigs P lst.adv.shCr.base.principals bundle
    · simp only [hSigs, ↓reduceIte, pure_bind, runLazyPost]; exact hNone
    · simp only [hSigs, Bool.false_eq_true, ↓reduceIte]
      cases P.kemEncaps bundle.pqspkB kemCoins with
      | none =>
        simp only [pure_bind, runLazyPost]
        exact hk .noneResp _ _ ⟨rfl, hWF.sess_ro, hWF.sess_rand, hWF.resp_ro, hWF.resp_rand, hWF.rand_len⟩
      | some pair =>
        rcases pair with ⟨ss, kemCt⟩
        dsimp only [finishKeyIndBase, keyIndPartnerRandKey?, resolveLazyBase]
        rw [evalHkdfOrRo_true_eq_evalCache]
        simp only [runLazyPost, Bool.or_true, applyShCrFinish, evalRoIf, ↓reduceIte, roLens, CacheLens.eval,
          withAdvRoCache, withShCrRoCache, withBaseRoCache, bind_assoc, pure_bind, map_eq_bind_pure_comp, Function.comp]
        refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun ⟨drKeyReal, roCache'⟩ hq => ?_
        let b := lst.adv.shCr.base
        let prov := checkBundleProvenance P b.principals b.spkBundles b.opkEntries bundle
        let hdr0 : HandshakeHdr := {
          ikAPk := uEntry.ikAPk, ekAPk := P.x25519Base ekASk, spkId := bundle.spkId,
          opkId? := bundle.opkB?.map Prod.fst, pqspkId := bundle.pqspkId, kemCt := kemCt }
        let s0 : KeyIndInitiatorEntry S := {
          sid := sid, honestPeer := isHonestUncorruptedPeer P b.principals bundle.ikB,
          peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB, peerOpkPk? := bundle.opkB?.map Prod.snd,
          peerPqspkPk := bundle.pqspkB, spkHonest := prov.1, opkHonest := prov.2.1, pqspkHonest := prov.2.2,
          ekASk := ekASk, fresh := (isHonestUncorruptedPeer P b.principals bundle.ikB).isSome,
          drKeyReal := tagDRKey (buildSecrets (P.x25519 uEntry.secIKA0 bundle.spkB) (P.x25519 ekASk bundle.ikB)
            (P.x25519 ekASk bundle.spkB) (bundle.opkB?.map fun (_, opkPk) => P.x25519 ekASk opkPk) ss),
          drKeyRand := default, hdr := hdr0, tested := false }
        have hPartMap :
            (b.respSessions.map (resolveRespEntry b.roCache lst.randCache)).find?
              (fun r => keyIndPartner P { s0 with drKeyReal := drKeyReal, drKeyRand := drKeyReal } r) =
            (b.respSessions.find? (fun r => keyIndPartner P s0 r)).map (resolveRespEntry b.roCache lst.randCache) :=
          find?_map_of_pred_eq (resolveRespEntry b.roCache lst.randCache) (fun r => keyIndPartner P s0 r) (fun _ => rfl) b.respSessions
        have hRespEq : (match findHonestPrincipal P b.principals bundle.ikB with
            | some _ => KeyIndResponse.hdrResp s0.hdr
            | none => KeyIndResponse.initUnfreshResp drKeyReal s0.hdr) =
            (if (findHonestPrincipal P b.principals bundle.ikB).isSome then
              KeyIndResponse.hdrResp s0.hdr else KeyIndResponse.initUnfreshResp drKeyReal s0.hdr) := by
          cases findHonestPrincipal P b.principals bundle.ikB <;> rfl
        have hRoSelf := lookupCacheKey_evalCache_self _ _ (drKeyReal, roCache') hq
        have hRoPresS := fun s hs => (lookupCacheKey_evalCache_preserves _ s.drKeyReal.rootKey _ (hWF.sess_ro s hs) (drKeyReal, roCache') hq).2
        have hRoPresR := fun r hr => (lookupCacheKey_evalCache_preserves _ r.drKeyReal.rootKey _ (hWF.resp_ro r hr) (drKeyReal, roCache') hq).2
        have hMapS := map_resolveSessionEntry_evalCache_ro _ lst.randCache _ _ hWF.sess_ro (drKeyReal, roCache') hq
        have hMapR := map_resolveRespEntry_evalCache_ro _ lst.randCache _ _ hWF.resp_ro (drKeyReal, roCache') hq
        rw [hPartMap]
        cases hPart : b.respSessions.find? (fun r => keyIndPartner P s0 r) with
        | some r =>
          simp only [Option.map_some, pure_bind]; rw [← hRespEq]
          refine hk _ _ _ ⟨?_,
            fun s hs => (List.mem_cons.mp hs).elim (fun h => by subst h; simpa [s0] using hRoSelf.2) (hRoPresS s),
            fun s hs => (List.mem_cons.mp hs).elim (by rintro rfl; exact hWF.resp_rand r (List.mem_of_find?_eq_some hPart)) (hWF.sess_rand s),
            hRoPresR, hWF.resp_rand, fun p hp => by dsimp only; simp only [List.length_cons]; have := hWF.rand_len p hp; bound_solve⟩
          dsimp only [applyShCrFinish, resolveLazyAdv, resolveLazyShCr, resolveLazyBase, List.map]
          have hHead : resolveSessionEntry roCache' lst.randCache { s0 with drKeyRand := r.drKeyRand } =
              { s0 with drKeyReal := drKeyReal, drKeyRand := (resolveRespEntry b.roCache lst.randCache r).drKeyRand } := by
            simp [resolveSessionEntry, resolveRespEntry, s0, hRoSelf.1]
          rw [hHead, hMapS, hMapR]
        | none =>
          simp only [Option.map_none, evalRandIf, ↓reduceIte, randLens, CacheLens.eval, bind_assoc, pure_bind]
          have hFindPid : lst.randCache.find? (fun (x, _) => x == freshPidBytes b) = none :=
            find_none_of_length_lt lst.randCache _ _ hWF.rand_len (freshPidBytes_length b)
          rw [evalCache_eq_sample_of_find_none lst.randCache _ hFindPid]
          simp only [bind_assoc, pure_bind]
          refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun drKeyRand _ => ?_
          rw [← hRespEq]
          refine hk _ _ _ ⟨?_,
            fun s hs => (List.mem_cons.mp hs).elim (fun h => by subst h; simpa [s0] using hRoSelf.2) (hRoPresS s),
            fun s hs => (List.mem_cons.mp hs).elim (fun h => by subst h; simp [b, tagDRKey_rootKey])
              (fun hs => find_cons_isSome_of_isSome _ _ _ _ (hWF.sess_rand s hs)),
            hRoPresR, fun r hr => find_cons_isSome_of_isSome _ _ _ _ (hWF.resp_rand r hr),
            fun p hp => by
              simp only [List.mem_cons, List.length_cons] at hp ⊢
              rcases hp with rfl | hp
              · rw [freshPidBytes_length]; dsimp only [b]; bound_solve
              · have := hWF.rand_len p hp; bound_solve⟩
          dsimp only [applyShCrFinish, resolveLazyAdv, resolveLazyShCr, resolveLazyBase, List.map]
          have hHead : resolveSessionEntry roCache' ((freshPidBytes b, drKeyRand) :: lst.randCache)
              { s0 with drKeyRand := tagDRKey (freshPidBytes b) } = { s0 with drKeyReal := drKeyReal, drKeyRand := drKeyRand } := by
            simp [resolveSessionEntry, s0, hRoSelf.1]
          rw [hHead, map_resolveSessionEntry_cons_rand roCache' _ _ _ _ hWF.sess_rand hFindPid, hMapS,
            map_resolveRespEntry_cons_rand roCache' _ _ _ _ hWF.resp_rand hFindPid, hMapR]

private theorem tagStepAcceptCore_getLazyView (S : Setup) (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (sid : SessionId S) (hdr : HandshakeHdr)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (opkSk? opkPk? : Option Bytes)
    (opkEntries' : List ((Nat × Nat × Nat) × OpkEntry)) (usedOPK' usedNoOPK' : List (Nat × Nat × Nat))
    (lst : KeyIndLazyState S) :
    (do let (post, adv') ← tagStepAcceptCore S P k j sid hdr kEntry bEntry opkSk? opkPk? opkEntries' usedOPK' usedNoOPK' (getLazyView lst)
        runLazyPost true true S post (setLazyView adv' lst)) =
    (do let (post, adv') ← tagStepAcceptCore S P k j sid hdr kEntry bEntry opkSk? opkPk? opkEntries' usedOPK' usedNoOPK' lst.adv
        runLazyPost true true S post { lst with adv := adv' }) := by
  unfold tagStepAcceptCore getLazyView setLazyView withAdvRoCache withShCrRoCache withBaseRoCache freshPidBytes; dsimp only
  cases Model.acceptKeys P _ with
  | none => rfl
  | some _ => cases P.kemDecaps bEntry.pqspkSk hdr.kemCt <;> rfl

theorem tagStepAcceptOPK_getLazyView (S : Setup) (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (hdr : HandshakeHdr) (lst : KeyIndLazyState S) :
    (do let (post, adv') ← tagStepAcceptOPK S P k j o hdr (getLazyView lst)
        runLazyPost true true S post (setLazyView adv' lst)) =
    (do let (post, adv') ← tagStepAcceptOPK S P k j o hdr lst.adv
        runLazyPost true true S post { lst with adv := adv' }) := by
  unfold tagStepAcceptOPK; dsimp only [getLazyView, withAdvRoCache, withShCrRoCache, withBaseRoCache]
  split_ifs <;> try rfl
  split; · rfl
  split; · rfl
  split; · rfl
  split_ifs; · rfl
  exact tagStepAcceptCore_getLazyView S P k j _ hdr _ _ _ _ _ _ _ lst

theorem tagStepAcceptNoOPK_getLazyView (S : Setup) (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (hdr : HandshakeHdr) (lst : KeyIndLazyState S) :
    (do let (post, adv') ← tagStepAcceptNoOPK S P k j l hdr (getLazyView lst)
        runLazyPost true true S post (setLazyView adv' lst)) =
    (do let (post, adv') ← tagStepAcceptNoOPK S P k j l hdr lst.adv
        runLazyPost true true S post { lst with adv := adv' }) := by
  unfold tagStepAcceptNoOPK; dsimp only [getLazyView, withAdvRoCache, withShCrRoCache, withBaseRoCache]
  split_ifs <;> try rfl
  split; · rfl
  split; · rfl
  exact tagStepAcceptCore_getLazyView S P k j _ hdr _ _ _ _ _ _ _ lst

end Proofs.SignalPqxdh.Security

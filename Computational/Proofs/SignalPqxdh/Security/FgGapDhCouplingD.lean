/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.FgGapDhCouplingC -- proof-setup: allow-public-import
import ProofLib.Solvers
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.EvalDist.Measure

/-!
# Hop 4 (`G3 → G3.5`): Reduction to a Coupling of Tagged Runs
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

private theorem evalDist_accept_rej {S : Setup} (P : Primitives) (k : Fin S.N_id) (j : Fin S.N_recv)
    (hdr : HandshakeHdr) (lst : KeyIndLazyState S) (hWF : WellFormedLazy lst)
    (k1 : KeyIndResponse × KeyIndAdvCutoffState S → ProbComp Bool)
    (k2 : KeyIndResponse × KeyIndLazyState S → ProbComp Bool)
    (hk : ∀ r s1' s2', RelEagerTag s1' s2' → 𝒟[k1 (r, s1')] = 𝒟[k2 (r, s2')]) :
    𝒟[((pure KeyIndResponse.noneResp : StateT (KeyIndState S) ProbComp KeyIndResponse).run
          (resolveLazyBase lst.randCache lst.adv.shCr.base) >>= fun x =>
        (recordAcceptKemGeneric P KeyIndState.spkBundles isNoneKeyIndResp k j hdr x.1).run
          { lst.adv.shCr with base := x.2 } >>= fun x => k1 (x.1, { shCr := x.2, advRoLog := lst.adv.advRoLog }))] =
    𝒟[runLazyPost true true S (.done .noneResp) lst >>= k2] := by
  simp only [pure_bind, recordAcceptKemGeneric, StateT.run, isNoneKeyIndResp, runLazyPost]
  exact hk .noneResp (resolveLazyAdv lst) lst ⟨rfl, hWF⟩

private theorem evalDist_step_relEagerTag_acceptCore {S : Setup} (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (sid : SessionId S) (hdr : HandshakeHdr)
    (lst : KeyIndLazyState S) (hWF : WellFormedLazy lst)
    (kp : Nat × PrincipalEntry) (bp : (Nat × Nat) × SpkBundleEntry)
    (hSpk : lst.adv.shCr.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) = some bp)
    (ss secrets : Bytes) (hDec : P.kemDecaps bp.2.pqspkSk hdr.kemCt = some ss)
    (opkPk? : Option Bytes) (opk' : List ((Nat × Nat × Nat) × OpkEntry))
    (uo' uno' : List (Nat × Nat × Nat)) (seen' : List (Nat × UInt32 × UInt32 × Bytes))
    (k1 : KeyIndResponse × KeyIndAdvCutoffState S → ProbComp Bool)
    (k2 : KeyIndResponse × KeyIndLazyState S → ProbComp Bool)
    (hk : ∀ r s1' s2', RelEagerTag s1' s2' → 𝒟[k1 (r, s1')] = 𝒟[k2 (r, s2')]) :
    let recEntry : RecvKemRecord := {
      bIdx := spkBundleFlatIdx S k j, k := k.val, j := j.val,
      pqspkPk := bp.2.pqspkPk, pqspkSk := bp.2.pqspkSk, kemCt := hdr.kemCt, kemSs := ss }
    let r0 : KeyIndRespEntry S := {
      sid := sid, respIkPk := kp.2.ikAPk, spkPk := bp.2.spkPk, opkPk? := opkPk?,
      pqspkPk := bp.2.pqspkPk, hdr := hdr,
      senderHonest := (findHonestPrincipal P lst.adv.shCr.base.principals hdr.ikAPk).isSome,
      drKeyReal := tagDRKey secrets, drKeyRand := default }
    let pr := match lst.adv.shCr.base.sessions.find? (fun s => keyIndPartner P s r0) with
      | some s => (s.drKeyRand, none)
      | none => (tagDRKey (freshPidBytes lst.adv.shCr.base), some (freshPidBytes lst.adv.shCr.base))
    𝒟[evalHkdfOrRo true P lst.adv.shCr.base.roCache secrets >>= fun (drKey, roCache') =>
        (recordKeyIndResp S P { r0 with drKeyReal := drKey, drKeyRand := drKey }).run
          { (resolveLazyBase lst.randCache lst.adv.shCr.base) with
            opkEntries := opk', usedRecvOPK := uo', usedRecvNoOPK := uno',
            seenKyberBaseKeys := seen', roCache := roCache' } >>= fun x_2 =>
        StateT.run (m := ProbComp) (σ := KeyIndState S)
          (match findHonestPrincipal P lst.adv.shCr.base.principals hdr.ikAPk with
           | some _ => pure KeyIndResponse.acceptFreshResp
           | none => pure (KeyIndResponse.drKeyResp drKey)) x_2.2 >>= fun x =>
        (recordAcceptKemGeneric P KeyIndState.spkBundles isNoneKeyIndResp k j hdr x.1).run
          { lst.adv.shCr with base := x.2 } >>= fun (r', sh') =>
        k1 (r', { shCr := sh', advRoLog := lst.adv.advRoLog })] =
    𝒟[runLazyPost true true S
        (.handshake (findHonestPrincipal P lst.adv.shCr.base.principals hdr.ikAPk).isSome
          .acceptFreshResp KeyIndResponse.drKeyResp secrets pr.2)
        { lst with adv := { lst.adv with shCr := { lst.adv.shCr with
            base := { lst.adv.shCr.base with
              opkEntries := opk', usedRecvOPK := uo', usedRecvNoOPK := uno', seenKyberBaseKeys := seen',
              respSessions := { r0 with drKeyRand := pr.1 } :: lst.adv.shCr.base.respSessions },
            recvKemRecs := recEntry :: lst.adv.shCr.recvKemRecs } } } >>= k2] := by
  intro recEntry r0 pr
  set b := lst.adv.shCr.base
  rw [evalHkdfOrRo_true_eq_evalCache]
  simp only [recordKeyIndResp, StateT.run_bind, StateT.run_get, runLazyPost,
    Bool.or_true, evalRoIf, ↓reduceIte, roLens, CacheLens.eval, withAdvRoCache,
    withShCrRoCache, withBaseRoCache, bind_assoc, pure_bind]
  refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun ⟨drKey, roCache'⟩ hq => ?_
  have hSelf := lookupCacheKey_evalCache_self _ _ (drKey, roCache') hq
  have hRoS := fun x hx => (lookupCacheKey_evalCache_preserves _ x.drKeyReal.rootKey _ (hWF.sess_ro x hx) (drKey, roCache') hq).2
  have hRoR := fun r hr => (lookupCacheKey_evalCache_preserves _ r.drKeyReal.rootKey _ (hWF.resp_ro r hr) (drKey, roCache') hq).2
  have hMapS0 := map_resolveSessionEntry_evalCache_ro _ lst.randCache _ _ hWF.sess_ro (drKey, roCache') hq
  have hMapR0 := map_resolveRespEntry_evalCache_ro _ lst.randCache _ _ hWF.resp_ro (drKey, roCache') hq
  have hRelAcc : ∀ (sh : Bool) (rc' : List (Bytes × DRKey)) (rk rTag : DRKey),
      lookupCacheKey rc' rTag.rootKey = rk →
      b.sessions.map (resolveSessionEntry roCache' rc') = b.sessions.map (resolveSessionEntry b.roCache lst.randCache) →
      b.respSessions.map (resolveRespEntry roCache' rc') = b.respSessions.map (resolveRespEntry b.roCache lst.randCache) →
      (∀ s ∈ b.sessions, (rc'.find? (fun (x, _) => x == s.drKeyRand.rootKey)).isSome = true) →
      (∀ r ∈ b.respSessions, (rc'.find? (fun (x, _) => x == r.drKeyRand.rootKey)).isSome = true) →
      (rc'.find? (fun (x, _) => x == rTag.rootKey)).isSome = true →
      (∀ p ∈ rc', p.1.length < b.sessions.length + (b.respSessions.length + 1)) →
      RelEagerTag
        { shCr := { lst.adv.shCr with
            base := { (resolveLazyBase lst.randCache b) with
              opkEntries := opk', usedRecvOPK := uo', usedRecvNoOPK := uno',
              seenKyberBaseKeys := seen', roCache := roCache',
              respSessions := { r0 with senderHonest := sh, drKeyReal := drKey, drKeyRand := rk } ::
                (resolveLazyBase lst.randCache b).respSessions },
            recvKemRecs := recEntry :: lst.adv.shCr.recvKemRecs },
          advRoLog := lst.adv.advRoLog }
        { adv := { lst.adv with shCr := { lst.adv.shCr with
            base := { b with
              opkEntries := opk', usedRecvOPK := uo', usedRecvNoOPK := uno',
              seenKyberBaseKeys := seen', roCache := roCache',
              respSessions := { r0 with senderHonest := sh, drKeyRand := rTag } :: b.respSessions },
            recvKemRecs := recEntry :: lst.adv.shCr.recvKemRecs } },
          randCache := rc' } := fun sh rc' rk rTag hHR hMS hMR hSR hRR hTR hRL =>
    ⟨by dsimp only [resolveLazyAdv, resolveLazyShCr, resolveLazyBase, List.map]
        have hHead : resolveRespEntry roCache' rc' { r0 with senderHonest := sh, drKeyRand := rTag } =
            { r0 with senderHonest := sh, drKeyReal := drKey, drKeyRand := rk } := by
          unfold resolveRespEntry; dsimp only [r0]; rw [tagDRKey_rootKey, hSelf.1, hHR]
        rw [hHead, hMS, hMR],
     hRoS, hSR,
     fun r hr => (List.mem_cons.mp hr).elim (by rintro rfl; simpa [r0, tagDRKey_rootKey] using hSelf.2) (hRoR r),
     fun r hr => (List.mem_cons.mp hr).elim (by rintro rfl; exact hTR) (hRR r),
     fun p hp => by simpa [List.length_cons] using hRL p hp⟩
  rw [show (resolveLazyBase lst.randCache b).sessions.find?
        (fun s => keyIndPartner P s { r0 with drKeyReal := drKey, drKeyRand := drKey }) =
      (b.sessions.find? (fun s => keyIndPartner P s r0)).map (resolveSessionEntry b.roCache lst.randCache) from
    find_partner_map_resolveSessionEntry P b.roCache lst.randCache b.sessions r0]
  dsimp only [pr]
  cases hPart : b.sessions.find? (fun s => keyIndPartner P s r0) with
  | some s =>
    dsimp only [Option.map]
    cases findHonestPrincipal P b.principals hdr.ikAPk <;>
    · simp only [Option.isSome, StateT.run_set, StateT.run_pure, pure_bind]
      simp only [recordAcceptKemGeneric, StateT.run, isNoneKeyIndResp, Bool.false_eq_true, ↓reduceIte,
        resolveLazyBase, hSpk, hDec, pure_bind]
      exact hk _ _ _ (hRelAcc _ lst.randCache _ s.drKeyRand rfl hMapS0 hMapR0
        hWF.sess_rand hWF.resp_rand (hWF.sess_rand s (List.mem_of_find?_eq_some hPart))
        fun p hp => by have := hWF.rand_len p hp; dsimp only [b]; bound_solve)
  | none =>
    dsimp only [Option.map]
    simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
      evalRandIf, ↓reduceIte, randLens, CacheLens.eval, bind_assoc, pure_bind]
    have hFindPid : lst.randCache.find? (fun (x, _) => x == freshPidBytes b) = none :=
      find_none_of_length_lt lst.randCache _ _ hWF.rand_len (freshPidBytes_length b)
    rw [evalCache_eq_sample_of_find_none lst.randCache _ hFindPid]
    simp only [bind_assoc, pure_bind]
    refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun drKeyRand _ => ?_
    cases findHonestPrincipal P b.principals hdr.ikAPk <;>
    · simp only [Option.isSome, StateT.run_pure, pure_bind]
      simp only [recordAcceptKemGeneric, StateT.run, isNoneKeyIndResp, Bool.false_eq_true, ↓reduceIte,
        resolveLazyBase, hSpk, hDec, pure_bind]
      exact hk _ _ _ (hRelAcc _ ((freshPidBytes b, drKeyRand) :: lst.randCache) drKeyRand
        (tagDRKey (freshPidBytes b)) (by simp [tagDRKey_rootKey])
        (by rw [map_resolveSessionEntry_cons_rand roCache' _ _ _ _ hWF.sess_rand hFindPid, hMapS0])
        (by rw [map_resolveRespEntry_cons_rand roCache' _ _ _ _ hWF.resp_rand hFindPid, hMapR0])
        (fun s hs => find_cons_isSome_of_isSome _ _ _ _ (hWF.sess_rand s hs))
        (fun r hr => find_cons_isSome_of_isSome _ _ _ _ (hWF.resp_rand r hr))
        (by simp [tagDRKey_rootKey])
        fun p hp => by
          rcases List.mem_cons.mp hp with rfl | hp
          · rw [freshPidBytes_length]; bound_solve
          · have := hWF.rand_len p hp; dsimp only [b]; bound_solve)

theorem evalDist_step_relEagerTag {S : Setup} (testReal : Bool) (P : Primitives)
    (q : KeyIndQuery S) (adv : KeyIndAdvCutoffState S) (lst : KeyIndLazyState S) (hRel : RelEagerTag adv lst)
    (k1 : (keyIndSpec S).Range q × KeyIndAdvCutoffState S → ProbComp Bool)
    (k2 : (keyIndSpec S).Range q × KeyIndLazyState S → ProbComp Bool)
    (hk : ∀ r s1' s2', RelEagerTag s1' s2' → 𝒟[k1 (r, s1')] = 𝒟[k2 (r, s2')]) :
    𝒟[(pqxdhKeyIndAdvTestImpl testReal S P q).run adv >>= k1] =
      𝒟[(pqxdhKeyIndAdvTagImpl true true testReal S P q).run lst >>= k2] := by
  rcases hRel with ⟨rfl, hWF⟩
  cases q with
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | revealDhSecrets | registerKey _ | revealSpkSk _ _ =>
    exact evalDist_step_relEagerTag_of_simple testReal P _ (by simp [IsSimpleKeyIndQuery]) lst hWF k1 k2 hk
  | roQuery sec => exact evalDist_step_relEagerTag_roQuery testReal P sec lst hWF k1 k2 hk
  | revealSessionKey sid => exact evalDist_step_relEagerTag_revealSessionKey testReal P sid lst hWF k1 k2 hk
  | testSession sid => exact evalDist_step_relEagerTag_testSession testReal P sid lst hWF k1 k2 hk
  | initiateOPK u i bundle =>
    rw [pqxdhKeyIndAdvTagImpl_run]; dsimp only [pqxdhKeyIndAdvTestImpl, pqxdhKeyIndAdvG3Impl, pqxdhKeyIndShCrImpl, tagStepView]
    cases bundle.opkB?.isNone
    · exact evalDist_step_relEagerTag_initiate P (.sendOPK u i) u bundle _ lst ⟨rfl, hWF⟩ k1 k2 hk
    · simp only [↓reduceIte, liftKeyIndAdvShCr, StateT.run_mk, StateT.run_pure, pure_bind, runLazyPost, setLazyView, withAdvRoCache, withShCrRoCache, withBaseRoCache]
      exact hk .noneResp (resolveLazyAdv lst) lst ⟨rfl, hWF⟩
  | initiateNoOPK u i bundle =>
    rw [pqxdhKeyIndAdvTagImpl_run]; dsimp only [pqxdhKeyIndAdvTestImpl, pqxdhKeyIndAdvG3Impl, pqxdhKeyIndShCrImpl, tagStepView]
    cases bundle.opkB?.isSome
    · exact evalDist_step_relEagerTag_initiate P (.sendNoOPK u i) u bundle _ lst ⟨rfl, hWF⟩ k1 k2 hk
    · simp only [↓reduceIte, liftKeyIndAdvShCr, StateT.run_mk, StateT.run_pure, pure_bind, runLazyPost, setLazyView, withAdvRoCache, withShCrRoCache, withBaseRoCache]
      exact hk .noneResp (resolveLazyAdv lst) lst ⟨rfl, hWF⟩
  | acceptOPK k j o hdr =>
    have hRej := evalDist_accept_rej P k j hdr lst hWF k1 k2 hk
    rw [pqxdhKeyIndAdvTagImpl_run]; dsimp only [tagStepView]; rw [tagStepAcceptOPK_getLazyView]
    dsimp only [pqxdhKeyIndAdvTestImpl, pqxdhKeyIndAdvG3Impl, pqxdhKeyIndShCrImpl, liftKeyIndAdvShCr,
      runShCrAcceptGeneric, tagStepAcceptOPK, tagStepAcceptCore, resolveLazyAdv, resolveLazyShCr]
    simp only [StateT.run_mk, StateT.run_bind, liftShCrBase_run, pqxdhKeyIndImpl, StateT.run_get, pure_bind, bind_assoc]
    dsimp only [resolveLazyBase] at hRej ⊢
    rcases Bool.eq_false_or_eq_true (hdr.spkId == UInt32.ofNat j.val && hdr.pqspkId == UInt32.ofNat j.val &&
        hdr.opkId? == some (UInt32.ofNat o.val) && hdr.ikAPk.length == 32 && hdr.ekAPk.length == 32) with h1 | h1 <;>
      simp only [h1, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind]
    swap; · exact hRej
    rcases Bool.eq_false_or_eq_true (lst.adv.shCr.base.usedRecvOPK.contains (k.val, j.val, o.val)) with h2 | h2 <;>
      simp only [h2, Bool.false_eq_true, ↓reduceIte, pure_bind]
    · exact hRej
    rcases Bool.eq_false_or_eq_true (koskSenderOk P lst.adv.shCr.base.principals lst.adv.shCr.base.advKeys hdr.ikAPk) with h3 | h3 <;>
      simp only [h3, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind]
    swap; · exact hRej
    cases lst.adv.shCr.base.principals.find? (fun (idx, _) => idx == k.val) with
    | none => simp only [pure_bind]; exact hRej
    | some kp =>
      cases hSpk : lst.adv.shCr.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
      | none => simp only [pure_bind]; exact hRej
      | some bp =>
        cases lst.adv.shCr.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
        | none => simp only [pure_bind]; exact hRej
        | some op =>
          dsimp only
          rcases Bool.eq_false_or_eq_true op.2.consumed with h4 | h4 <;>
            simp only [h4, Bool.false_eq_true, ↓reduceIte, pure_bind]
          · exact hRej
          · cases Model.acceptKeys P _ with
            | none => simp only [pure_bind]; exact hRej
            | some _ =>
              cases hDec : P.kemDecaps bp.2.pqspkSk hdr.kemCt with
              | none => simp only [pure_bind]; exact hRej
              | some ss =>
                simp only [StateT.run_bind, StateT.run_set, StateT.run_monadLift, monadLift_self, pure_bind, bind_assoc]
                exact evalDist_step_relEagerTag_acceptCore P k j (.recvOPK k j o) hdr lst hWF kp bp hSpk ss
                  (buildSecrets (P.x25519 bp.2.spkSk hdr.ikAPk) (P.x25519 kp.2.secIKA0 hdr.ekAPk)
                    (P.x25519 bp.2.spkSk hdr.ekAPk) (some (P.x25519 op.2.opkSk hdr.ekAPk)) ss)
                  hDec (some op.2.opkPk) _ _ _ _ k1 k2 hk
  | acceptNoOPK k j l hdr =>
    have hRej := evalDist_accept_rej P k j hdr lst hWF k1 k2 hk
    rw [pqxdhKeyIndAdvTagImpl_run]; dsimp only [tagStepView]; rw [tagStepAcceptNoOPK_getLazyView]
    dsimp only [pqxdhKeyIndAdvTestImpl, pqxdhKeyIndAdvG3Impl, pqxdhKeyIndShCrImpl, liftKeyIndAdvShCr,
      runShCrAcceptGeneric, tagStepAcceptNoOPK, tagStepAcceptCore, resolveLazyAdv, resolveLazyShCr]
    simp only [StateT.run_mk, StateT.run_bind, liftShCrBase_run, pqxdhKeyIndImpl, StateT.run_get, pure_bind, bind_assoc]
    dsimp only [resolveLazyBase] at hRej ⊢
    rcases Bool.eq_false_or_eq_true (hdr.spkId == UInt32.ofNat j.val && hdr.pqspkId == UInt32.ofNat j.val &&
        hdr.opkId? == none && hdr.ikAPk.length == 32 && hdr.ekAPk.length == 32) with h1 | h1 <;>
      simp only [h1, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind]
    swap; · exact hRej
    rcases Bool.eq_false_or_eq_true (lst.adv.shCr.base.usedRecvNoOPK.contains (k.val, j.val, l.val)) with h2 | h2 <;>
      simp only [h2, Bool.false_eq_true, ↓reduceIte, pure_bind]
    · exact hRej
    rcases Bool.eq_false_or_eq_true (koskSenderOk P lst.adv.shCr.base.principals lst.adv.shCr.base.advKeys hdr.ikAPk) with h3 | h3 <;>
      simp only [h3, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind]
    swap; · exact hRej
    cases lst.adv.shCr.base.principals.find? (fun (idx, _) => idx == k.val) with
    | none => simp only [pure_bind]; exact hRej
    | some kp =>
      cases hSpk : lst.adv.shCr.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
      | none => simp only [pure_bind]; exact hRej
      | some bp =>
        dsimp only
        cases Model.acceptKeys P _ with
        | none => simp only [pure_bind]; exact hRej
        | some _ =>
          cases hDec : P.kemDecaps bp.2.pqspkSk hdr.kemCt with
          | none => simp only [pure_bind]; exact hRej
          | some ss =>
            simp only [StateT.run_bind, StateT.run_set, StateT.run_monadLift, monadLift_self, pure_bind, bind_assoc]
            exact evalDist_step_relEagerTag_acceptCore P k j (.recvNoOPK k j l) hdr lst hWF kp bp hSpk ss
              (buildSecrets (P.x25519 bp.2.spkSk hdr.ikAPk) (P.x25519 kp.2.secIKA0 hdr.ekAPk)
                (P.x25519 bp.2.spkSk hdr.ekAPk) none ss)
              hDec none _ _ _ _ k1 k2 hk

/-! ## Support-strengthened coupling, `LazyTagCacheAgree`, and `lazyStop` -/

theorem RelCoupled.and_support {α β : Type} {R : α → β → Prop} {m5 : ProbComp α} {m6 : ProbComp β}
    (h : RelCoupled R m5 m6) :
    RelCoupled (fun x5 x6 => R x5 x6 ∧ x5 ∈ support m5 ∧ x6 ∈ support m6) m5 m6 := by
  classical
  have hTrim : ∀ {γ : Type} (m : ProbComp γ) (w : γ → ℝ≥0∞) (c : ℝ≥0∞),
      probExpect m w = probExpect m (fun x => if x ∈ support m then w x else c) := fun m w c =>
    le_antisymm
      (_root_.SignalPqxdh.Security.probExpect_mono_of_support m _ _ fun x hx => by simp [hx])
      (_root_.SignalPqxdh.Security.probExpect_mono_of_support m _ _ fun x hx => by simp [hx])
  refine ⟨fun w5 w6 hle => ?_, fun w6 w5 hle => ?_⟩
  · rw [hTrim m5 w5 0, hTrim m6 w6 ⊤]
    refine h.le_left _ _ fun x5 x6 hR => ?_
    by_cases hx5 : x5 ∈ support m5 <;> by_cases hx6 : x6 ∈ support m6 <;> simp [hx5, hx6]
    exact hle x5 x6 ⟨hR, hx5, hx6⟩
  · rw [hTrim m6 w6 0, hTrim m5 w5 ⊤]
    refine h.le_right _ _ fun x5 x6 hR => ?_
    by_cases hx6 : x6 ∈ support m6 <;> by_cases hx5 : x5 ∈ support m5 <;> simp [hx5, hx6]
    exact hle x5 x6 ⟨hR, hx5, hx6⟩

@[expose] def lookupCache {K : Type} [BEq K] (c : List (K × DRKey)) (k : K) : Option DRKey :=
  (c.find? (fun (x, _) => x == k)).map Prod.snd

theorem relCoupled_evalCache_of_lookup_eq {K : Type} [BEq K] [LawfulBEq K]
    (c1 c2 : List (K × DRKey)) (k1 k2 : K) (hEq : lookupCache c1 k1 = lookupCache c2 k2) :
    RelCoupled
      (fun p1 p2 => p1.1 = p2.1 ∧ lookupCache p1.2 k1 = lookupCache p2.2 k2 ∧
        (∀ q1, (k1 == q1) = false → lookupCache p1.2 q1 = lookupCache c1 q1) ∧
        (∀ q2, (k2 == q2) = false → lookupCache p2.2 q2 = lookupCache c2 q2))
      (evalCache c1 k1) (evalCache c2 k2) := by
  unfold evalCache; unfold lookupCache at hEq
  cases h1 : c1.find? (fun (x, _) => x == k1) <;> cases h2 : c2.find? (fun (x, _) => x == k2) <;>
    simp only [h1, h2, Option.map_none, Option.map_some] at hEq
  · exact RelCoupled.bind_same sampleDRKey96 fun dk _ =>
      RelCoupled.of_pure ⟨rfl, by simp [lookupCache], fun _ hne => by simp [lookupCache, hne],
        fun _ hne => by simp [lookupCache, hne]⟩
  · nomatch hEq
  · nomatch hEq
  · rename_i p1 p2; rcases p1 with ⟨_, dk1⟩; rcases p2 with ⟨_, dk2⟩
    injection hEq with hdk; subst hdk
    exact RelCoupled.of_pure ⟨rfl, by simp [lookupCache, h1, h2], fun _ _ => rfl, fun _ _ => rfl⟩

@[expose] def ro5KeyInView {S : Setup} (adv : KeyIndAdvCutoffState S) (sec : Bytes) : Bool :=
  adv.advRoLog.contains sec ||
  adv.shCr.base.sessions.any (fun s => (!s.fresh || s.revealed) && (s.drKeyReal.rootKey == sec)) ||
  adv.shCr.base.respSessions.any (fun r => (!r.senderHonest || r.revealed) && (r.drKeyReal.rootKey == sec))

@[expose] def testedRealKeyInView {S : Setup} (adv : KeyIndAdvCutoffState S) (sec : Bytes) : Bool :=
  adv.shCr.base.sessions.any (fun s => s.tested && (s.drKeyReal.rootKey == sec)) ||
  adv.shCr.base.respSessions.any (fun r => r.tested && (r.drKeyReal.rootKey == sec))

@[expose] def testedRandKeyInView {S : Setup} (adv : KeyIndAdvCutoffState S) (kRand : Bytes) : Bool :=
  adv.shCr.base.sessions.any (fun s => s.tested && (s.drKeyRand.rootKey == kRand)) ||
  adv.shCr.base.respSessions.any (fun r => r.tested && (r.drKeyRand.rootKey == kRand))

@[expose] def testedPairInView {S : Setup} (adv : KeyIndAdvCutoffState S) (kReal kRand : Bytes) : Bool :=
  adv.shCr.base.sessions.any (fun s => s.tested && (s.drKeyReal.rootKey == kReal) && (s.drKeyRand.rootKey == kRand)) ||
  adv.shCr.base.respSessions.any (fun r => r.tested && (r.drKeyReal.rootKey == kReal) && (r.drKeyRand.rootKey == kRand))

@[expose] def lazyStop {S : Setup} (adv : KeyIndAdvCutoffState S) : Bool :=
  adv.shCr.base.sessions.any (fun s => s.tested && ro5KeyInView adv s.drKeyReal.rootKey) ||
  adv.shCr.base.respSessions.any (fun r => r.tested && ro5KeyInView adv r.drKeyReal.rootKey) ||
  adv.shCr.base.sessions.any (fun s1 => s1.tested &&
    (adv.shCr.base.sessions.any (fun s2 => s2.tested &&
      (((s1.drKeyReal.rootKey == s2.drKeyReal.rootKey) != (s1.drKeyRand.rootKey == s2.drKeyRand.rootKey)) ||
       ((s1.sid == s2.sid) && !(s1.drKeyReal.rootKey == s2.drKeyReal.rootKey)))) ||
     adv.shCr.base.respSessions.any (fun r2 => r2.tested &&
      ((s1.drKeyReal.rootKey == r2.drKeyReal.rootKey) != (s1.drKeyRand.rootKey == r2.drKeyRand.rootKey))))) ||
  adv.shCr.base.respSessions.any (fun r1 => r1.tested &&
    adv.shCr.base.respSessions.any (fun r2 => r2.tested &&
      (((r1.drKeyReal.rootKey == r2.drKeyReal.rootKey) != (r1.drKeyRand.rootKey == r2.drKeyRand.rootKey)) ||
       ((r1.sid == r2.sid) && !(r1.drKeyReal.rootKey == r2.drKeyReal.rootKey)))))

@[simp] theorem ro5KeyInView_withAdvRoCache {S : Setup} (c : List (Bytes × DRKey))
    (adv : KeyIndAdvCutoffState S) (sec : Bytes) : ro5KeyInView (withAdvRoCache c adv) sec = ro5KeyInView adv sec := rfl

@[simp] theorem testedRealKeyInView_withAdvRoCache {S : Setup} (c : List (Bytes × DRKey))
    (adv : KeyIndAdvCutoffState S) (sec : Bytes) :
    testedRealKeyInView (withAdvRoCache c adv) sec = testedRealKeyInView adv sec := rfl

@[simp] theorem testedRandKeyInView_withAdvRoCache {S : Setup} (c : List (Bytes × DRKey))
    (adv : KeyIndAdvCutoffState S) (kRand : Bytes) :
    testedRandKeyInView (withAdvRoCache c adv) kRand = testedRandKeyInView adv kRand := rfl

@[simp] theorem testedPairInView_withAdvRoCache {S : Setup} (c : List (Bytes × DRKey))
    (adv : KeyIndAdvCutoffState S) (kReal kRand : Bytes) :
    testedPairInView (withAdvRoCache c adv) kReal kRand = testedPairInView adv kReal kRand := rfl

@[simp] theorem lazyStop_withAdvRoCache {S : Setup} (c : List (Bytes × DRKey))
    (adv : KeyIndAdvCutoffState S) : lazyStop (withAdvRoCache c adv) = lazyStop adv := rfl

@[simp] theorem roCache_withAdvRoCache {S : Setup} (c : List (Bytes × DRKey)) (adv : KeyIndAdvCutoffState S) :
    (withAdvRoCache c adv).shCr.base.roCache = c := rfl

@[expose] def LazyTagCacheAgree {S : Setup} (lst5 lst6 : KeyIndLazyState S) : Prop :=
  getLazyView lst5 = getLazyView lst6 ∧
  (∀ sec, ro5KeyInView lst5.adv sec = false → lookupCache lst5.adv.shCr.base.roCache sec = none) ∧
  (∀ sec, ro5KeyInView lst5.adv sec = false → testedRealKeyInView lst5.adv sec = false →
    lookupCache lst6.adv.shCr.base.roCache sec = none) ∧
  (∀ sec, testedRealKeyInView lst5.adv sec = false →
    lookupCache lst5.adv.shCr.base.roCache sec = lookupCache lst6.adv.shCr.base.roCache sec) ∧
  (∀ kRand, testedRandKeyInView lst5.adv kRand = false → lookupCache lst5.randCache kRand = none) ∧
  (∀ kReal kRand, testedPairInView lst5.adv kReal kRand = true →
    lookupCache lst5.randCache kRand = lookupCache lst6.adv.shCr.base.roCache kReal)

theorem lazyTagCacheAgree_empty (S : Setup) :
    LazyTagCacheAgree (KeyIndLazyState.empty S) (KeyIndLazyState.empty S) :=
  ⟨rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ h => nomatch h⟩

theorem finalizeKeyIndG3_eq_of_lazyTagCacheAgree {S : Setup} (P : Primitives)
    (b : Bool) (lst5 lst6 : KeyIndLazyState S) (hAg : LazyTagCacheAgree lst5 lst6) :
    finalizeKeyIndG3 S P true b lst5.adv.shCr = finalizeKeyIndG3 S P true b lst6.adv.shCr := by
  have hView : (withAdvRoCache [] lst5.adv).shCr = (withAdvRoCache [] lst6.adv).shCr :=
    congrArg KeyIndAdvCutoffState.shCr hAg.1
  rw [← finalizeKeyIndG3_withShCrRoCache S P true b ([] : List (Bytes × DRKey)) lst5.adv.shCr,
    ← finalizeKeyIndG3_withShCrRoCache S P true b ([] : List (Bytes × DRKey)) lst6.adv.shCr]
  exact congrArg (finalizeKeyIndG3 S P true b) hView

theorem testedRealKeyInView_of_testedPairInView {S : Setup} (adv : KeyIndAdvCutoffState S) (kReal kRand : Bytes)
    (h : testedPairInView adv kReal kRand = true) : testedRealKeyInView adv kReal = true := by
  simp only [testedPairInView, testedRealKeyInView, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h ⊢
  rcases h with ⟨s, hs, ⟨ht, hR⟩, _⟩ | ⟨r, hr, ⟨ht, hR⟩, _⟩ <;> [exact Or.inl ⟨s, hs, ht, hR⟩; exact Or.inr ⟨r, hr, ht, hR⟩]

theorem testedRandKeyInView_of_testedPairInView {S : Setup} (adv : KeyIndAdvCutoffState S) (kReal kRand : Bytes)
    (h : testedPairInView adv kReal kRand = true) : testedRandKeyInView adv kRand = true := by
  simp only [testedPairInView, testedRandKeyInView, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h ⊢
  rcases h with ⟨s, hs, ⟨ht, _⟩, hRd⟩ | ⟨r, hr, ⟨ht, _⟩, hRd⟩ <;> [exact Or.inl ⟨s, hs, ht, hRd⟩; exact Or.inr ⟨r, hr, ht, hRd⟩]

theorem exists_testedPairInView_of_testedRealKeyInView {S : Setup} (adv : KeyIndAdvCutoffState S) (kReal : Bytes)
    (h : testedRealKeyInView adv kReal = true) : ∃ kRand, testedPairInView adv kReal kRand = true := by
  simp only [testedRealKeyInView, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨s, hs, ht, rfl⟩ | ⟨r, hr, ht, rfl⟩
  · exact ⟨s.drKeyRand.rootKey, by simp [testedPairInView]; exact Or.inl ⟨s, hs, ⟨ht, rfl⟩, rfl⟩⟩
  · exact ⟨r.drKeyRand.rootKey, by simp [testedPairInView]; exact Or.inr ⟨r, hr, ⟨ht, rfl⟩, rfl⟩⟩

theorem exists_testedPairInView_of_testedRandKeyInView {S : Setup} (adv : KeyIndAdvCutoffState S) (kRand : Bytes)
    (h : testedRandKeyInView adv kRand = true) : ∃ kReal, testedPairInView adv kReal kRand = true := by
  simp only [testedRandKeyInView, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨s, hs, ht, rfl⟩ | ⟨r, hr, ht, rfl⟩
  · exact ⟨s.drKeyReal.rootKey, by simp [testedPairInView]; exact Or.inl ⟨s, hs, ⟨ht, rfl⟩, rfl⟩⟩
  · exact ⟨r.drKeyReal.rootKey, by simp [testedPairInView]; exact Or.inr ⟨r, hr, ⟨ht, rfl⟩, rfl⟩⟩

theorem not_testedRealKeyInView_of_lazyStop_false_of_ro5KeyInView {S : Setup}
    (adv : KeyIndAdvCutoffState S) (sec : Bytes) (hStop : lazyStop adv = false) (hRo5 : ro5KeyInView adv sec = true) :
    testedRealKeyInView adv sec = false := by
  cases hT : testedRealKeyInView adv sec; · rfl
  simp only [lazyStop, Bool.or_eq_false_iff, List.any_eq_false] at hStop
  simp only [testedRealKeyInView, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hT
  rcases hT with ⟨s, hs, ht, rfl⟩ | ⟨r, hr, ht, rfl⟩ <;>
    [exact absurd (by simp [ht, hRo5]) (hStop.1.1.1 s hs); exact absurd (by simp [ht, hRo5]) (hStop.1.1.2 r hr)]

theorem testedPair_beq_eq_of_lazyStop_false {S : Setup} (adv : KeyIndAdvCutoffState S)
    (kReal1 kRand1 kReal2 kRand2 : Bytes) (hStop : lazyStop adv = false)
    (h1 : testedPairInView adv kReal1 kRand1 = true) (h2 : testedPairInView adv kReal2 kRand2 = true) :
    (kReal1 == kReal2) = (kRand1 == kRand2) := by
  simp only [lazyStop, Bool.or_eq_false_iff, List.any_eq_false, List.any_eq_true, Bool.and_eq_true,
    Bool.or_eq_true, not_and, not_or, not_exists] at hStop
  simp only [testedPairInView, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h1 h2
  by_contra hNe
  have hBne : ((kReal1 == kReal2) != (kRand1 == kRand2)) = true := by
    cases hA : kReal1 == kReal2 <;> cases hB : kRand1 == kRand2 <;> simp_all
  rcases h1 with ⟨s1, hs1, ⟨ht1, rfl⟩, rfl⟩ | ⟨r1, hr1, ⟨ht1, rfl⟩, rfl⟩ <;>
    rcases h2 with ⟨s2, hs2, ⟨ht2, rfl⟩, rfl⟩ | ⟨r2, hr2, ⟨ht2, rfl⟩, rfl⟩
  · exact ((hStop.1.2 s1 hs1 ht1).1 s2 hs2 ht2).1 (by simp [hBne])
  · exact (hStop.1.2 s1 hs1 ht1).2 r2 hr2 ht2 (by simp [hBne])
  · exact (hStop.1.2 s2 hs2 ht2).2 r1 hr1 ht1 (by rw [BEq.comm (a := s2.drKeyReal.rootKey), BEq.comm (a := s2.drKeyRand.rootKey)]; simp [hBne])
  · exact (hStop.2 r1 hr1 ht1 r2 hr2 ht2).1 (by simp [hBne])

private theorem tested_keys_eq_of_real_eq {S : Setup} (adv : KeyIndAdvCutoffState S)
    {kReal1 kRand1 kReal2 kRand2 : Bytes} (hStop : lazyStop adv = false)
    (h1 : testedPairInView adv kReal1 kRand1 = true) (h2 : testedPairInView adv kReal2 kRand2 = true)
    (hReal : kReal1 = kReal2) : kReal1 = kReal2 ∧ kRand1 = kRand2 := by
  have hBeq := testedPair_beq_eq_of_lazyStop_false adv _ _ _ _ hStop h1 h2
  rw [hReal, beq_self_eq_true] at hBeq; exact ⟨hReal, beq_iff_eq.mp hBeq.symm⟩

theorem tested_same_sid_keys_eq_of_lazyStop_false_sessions {S : Setup} (adv : KeyIndAdvCutoffState S)
    (s1 s2 : KeyIndInitiatorEntry S) (hStop : lazyStop adv = false)
    (hs1 : s1 ∈ adv.shCr.base.sessions) (ht1 : s1.tested = true)
    (hs2 : s2 ∈ adv.shCr.base.sessions) (ht2 : s2.tested = true) (hSid : s1.sid = s2.sid) :
    s1.drKeyReal.rootKey = s2.drKeyReal.rootKey ∧ s1.drKeyRand.rootKey = s2.drKeyRand.rootKey := by
  have hP : ∀ s ∈ adv.shCr.base.sessions, s.tested = true → testedPairInView adv s.drKeyReal.rootKey s.drKeyRand.rootKey = true :=
    fun s hs ht => by simp only [testedPairInView, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true]; exact Or.inl ⟨s, hs, ⟨ht, beq_self_eq_true _⟩, beq_self_eq_true _⟩
  refine tested_keys_eq_of_real_eq adv hStop (hP s1 hs1 ht1) (hP s2 hs2 ht2) (by_contra fun hNe => ?_)
  simp only [lazyStop, Bool.or_eq_false_iff, List.any_eq_false, List.any_eq_true, Bool.and_eq_true,
    Bool.or_eq_true, not_and, not_or, not_exists] at hStop
  exact ((hStop.1.2 s1 hs1 ht1).1 s2 hs2 ht2).2 (beq_iff_eq.mpr hSid) (by simp [beq_eq_false_iff_ne.mpr hNe])

theorem tested_same_sid_keys_eq_of_lazyStop_false_respSessions {S : Setup} (adv : KeyIndAdvCutoffState S)
    (r1 r2 : KeyIndRespEntry S) (hStop : lazyStop adv = false)
    (hr1 : r1 ∈ adv.shCr.base.respSessions) (ht1 : r1.tested = true)
    (hr2 : r2 ∈ adv.shCr.base.respSessions) (ht2 : r2.tested = true) (hSid : r1.sid = r2.sid) :
    r1.drKeyReal.rootKey = r2.drKeyReal.rootKey ∧ r1.drKeyRand.rootKey = r2.drKeyRand.rootKey := by
  have hP : ∀ r ∈ adv.shCr.base.respSessions, r.tested = true → testedPairInView adv r.drKeyReal.rootKey r.drKeyRand.rootKey = true :=
    fun r hr ht => by simp only [testedPairInView, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true]; exact Or.inr ⟨r, hr, ⟨ht, beq_self_eq_true _⟩, beq_self_eq_true _⟩
  refine tested_keys_eq_of_real_eq adv hStop (hP r1 hr1 ht1) (hP r2 hr2 ht2) (by_contra fun hNe => ?_)
  simp only [lazyStop, Bool.or_eq_false_iff, List.any_eq_false, List.any_eq_true, Bool.and_eq_true,
    Bool.or_eq_true, not_and, not_or, not_exists] at hStop
  exact (hStop.2 r1 hr1 ht1 r2 hr2 ht2).2 (beq_iff_eq.mpr hSid) (by simp [beq_eq_false_iff_ne.mpr hNe])

theorem lazyStop_runLazyPost_false_false {S : Setup} (post : LazyPost) (lst : KeyIndLazyState S)
    {y : KeyIndResponse × KeyIndLazyState S} (hy : y ∈ support (runLazyPost false false S post lst)) :
    lazyStop y.2.adv = lazyStop lst.adv := by
  cases post with
  | done _ => dsimp only [runLazyPost] at hy; supp_solve
  | evalRo _ _ => dsimp only [runLazyPost, CacheLens.eval, roLens] at hy; supp_solve
  | evalRand _ _ => dsimp only [runLazyPost, CacheLens.eval, randLens] at hy; supp_solve
  | handshake isHonest _ _ _ pid? =>
    cases pid? <;> (dsimp only [runLazyPost, evalRoIf, evalRandIf] at hy; cases isHonest <;>
      (dsimp only [Bool.not_false, Bool.not_true, Bool.true_or, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
        CacheLens.eval, roLens] at hy; supp_solve))

theorem lazyTagCacheAgree_setLazyView_of_noCache {S : Setup}
    (lst5 lst6 : KeyIndLazyState S) (adv' : KeyIndAdvCutoffState S) (hAg : LazyTagCacheAgree lst5 lst6)
    (hRo5Mono : ∀ sec, ro5KeyInView lst5.adv sec = true → ro5KeyInView adv' sec = true)
    (hTestReal : ∀ sec, testedRealKeyInView adv' sec = testedRealKeyInView lst5.adv sec)
    (hTestRand : ∀ kRand, testedRandKeyInView adv' kRand = testedRandKeyInView lst5.adv kRand)
    (hTestPair : ∀ kReal kRand, testedPairInView adv' kReal kRand = testedPairInView lst5.adv kReal kRand) :
    LazyTagCacheAgree (setLazyView adv' lst5) (setLazyView adv' lst6) := by
  rcases hAg with ⟨_, hRo5None, hRo6None, hRoEq, hRandNone, hPairEq⟩
  have hRo5False : ∀ sec, ro5KeyInView adv' sec = false → ro5KeyInView lst5.adv sec = false := fun sec hF => by
    cases h : ro5KeyInView lst5.adv sec
    · rfl
    · rw [hRo5Mono sec h] at hF; nomatch hF
  exact ⟨rfl,
    fun sec hF => hRo5None sec (hRo5False sec (by simpa [setLazyView] using hF)),
    fun sec hF hTF => hRo6None sec (hRo5False sec (by simpa [setLazyView] using hF)) (by simpa [setLazyView, hTestReal] using hTF),
    fun sec hTF => hRoEq sec (by simpa [setLazyView, hTestReal] using hTF),
    fun kRand hRF => hRandNone kRand (by simpa [setLazyView, hTestRand] using hRF),
    fun kReal kRand hPT => hPairEq kReal kRand (by simpa [setLazyView, hTestPair] using hPT)⟩

theorem relCoupled_evalRo_setLazyView {S : Setup} (lst5 lst6 : KeyIndLazyState S)
    (adv' : KeyIndAdvCutoffState S) (sec : Bytes) (mkResp : DRKey → KeyIndResponse)
    (hAg : LazyTagCacheAgree lst5 lst6) (hSecIn : ro5KeyInView adv' sec = true)
    (hRo5Mono : ∀ k, ro5KeyInView lst5.adv k = true → ro5KeyInView adv' k = true)
    (hTestReal : ∀ k, testedRealKeyInView adv' k = testedRealKeyInView lst5.adv k)
    (hTestRand : ∀ kRand, testedRandKeyInView adv' kRand = testedRandKeyInView lst5.adv kRand)
    (hTestPair : ∀ kReal kRand, testedPairInView adv' kReal kRand = testedPairInView lst5.adv kReal kRand) :
    RelCoupled
      (fun y5 y6 => (y5.1 = y6.1 ∧ LazyTagCacheAgree y5.2 y6.2) ∨ (lazyStop y5.2.adv = true ∧ lazyStop y6.2.adv = true))
      (runLazyPost false false S (.evalRo sec mkResp) (setLazyView adv' lst5))
      (runLazyPost false false S (.evalRo sec mkResp) (setLazyView adv' lst6)) := by
  by_cases hStop : lazyStop adv' = true
  · refine RelCoupled.of_support _ _ fun y5 hy5 y6 hy6 => Or.inr ⟨?_, ?_⟩ <;>
      rwa [lazyStop_runLazyPost_false_false _ _ ‹_›]
  · have hStopF := Bool.eq_false_iff.mpr hStop
    have hSecNotTested' := not_testedRealKeyInView_of_lazyStop_false_of_ro5KeyInView adv' sec hStopF hSecIn
    rcases hAg with ⟨_, hRo5None, hRo6None, hRoEq, hRandNone, hPairEq⟩
    have hRo5False : ∀ k, ro5KeyInView adv' k = false → ro5KeyInView lst5.adv k = false := fun k hF => by
      cases h : ro5KeyInView lst5.adv k
      · rfl
      · rw [hRo5Mono k h] at hF; nomatch hF
    have hNeOf : ∀ {f : Bytes → Bool} {q : Bytes}, f sec = true → f q = false → (sec == q) = false :=
      fun {f q} hT hF => by
        cases h : sec == q
        · rfl
        · have hEq : sec = q := by cond_solve
          rw [← hEq, hT] at hF; nomatch hF
    unfold runLazyPost CacheLens.eval; simp only [roLens, setLazyView, roCache_withAdvRoCache, bind_assoc, pure_bind]
    refine (relCoupled_evalCache_of_lookup_eq lst5.adv.shCr.base.roCache lst6.adv.shCr.base.roCache sec sec
      (hRoEq sec (hTestReal sec ▸ hSecNotTested'))).bind fun ⟨dk1, c5'⟩ ⟨dk2, c6'⟩ ⟨hDk, hEqSec, hRest1, hRest2⟩ => ?_
    dsimp only at hDk hEqSec hRest1 hRest2; subst hDk
    refine RelCoupled.of_pure (Or.inl ⟨rfl, rfl,
      fun q hF => by simp at hF ⊢; rw [hRest1 q (hNeOf hSecIn hF)]; exact hRo5None q (hRo5False q hF),
      fun q hF hTF => by simp [hTestReal] at hF hTF ⊢; rw [hRest2 q (hNeOf hSecIn hF)]; exact hRo6None q (hRo5False q hF) hTF,
      fun q hTF => by
        simp [hTestReal] at hTF ⊢
        cases h : (sec == q)
        · rw [hRest1 q h, hRest2 q h]; exact hRoEq q hTF
        · have hEq : sec = q := by cond_solve
          subst hEq; exact hEqSec,
      fun kRand hRF => by simp [hTestRand] at hRF; exact hRandNone kRand hRF,
      fun kReal kRand hPT => by
        simp at hPT ⊢
        rw [hRest2 kReal (hNeOf (f := fun k => !testedRealKeyInView adv' k) (by simp [hSecNotTested'])
          (by simp [testedRealKeyInView_of_testedPairInView adv' kReal kRand hPT]))]
        exact hPairEq kReal kRand (hTestPair kReal kRand ▸ hPT)⟩)

end Proofs.SignalPqxdh.Security

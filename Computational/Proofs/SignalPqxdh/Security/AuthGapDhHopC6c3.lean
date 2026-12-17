/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopC6c -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.Collisions
import Computational.Proofs.SignalPqxdh.Security.FgGapDh
import Computational.Proofs.SignalPqxdh.Security.FgGapDhCouplingA
import Computational.Proofs.SignalPqxdh.Security.FgGapDhCouplingB
import Computational.Proofs.SignalPqxdh.Security.FgGapDhE
import Computational.Proofs.SpecLemmas.Assumptions.KemCorrect
import Computational.Proofs.SpecLemmas.SignalPqxdh.Game
import VCVio.EvalDist.Monad.Basic

/-!
# `Auth` hybrid hop `G3 → G3.5`: coupled `roCache` invariant, send/recv couplings, and origin tracking

Consolidates `AuthRoCacheCoupled`, `AuthG3G3_5CoupledInv`, `AuthSendLatchedState`,
send-step couplings and responder-EK collision bounds, unified OPK/NoOPK receiver parsing
and finishing helpers, and `AuthRecvOriginInv` / `AuthSendRoOrigin` / `AuthRespRoOrigin`.
-/

public section

set_option autoImplicit false
open Classical SignalPqxdh SignalPqxdh.Security OracleSpec OracleComp MeasureTheory
open scoped ENNReal BigOperators
open Proofs.SignalPqxdh.Security.FgGapDh

namespace Proofs.SignalPqxdh.Security

/-! ## Coupled random-oracle cache invariant -/

@[expose] def ValidIdealSessionHonesty (S : Setup) (P : Primitives) (hst : AuthHybridState S)
    (s : IdealAuthSession S) (sessEntry : AuthInitiatorEntry S) : Prop :=
  (sessEntry.fresh = true ∨ ((∃ k_s j_s b_s, ((k_s, j_s), b_s) ∈ hst.base.spkBundles ∧
      P.pow8 s.peerSpkPk = P.pow8 b_s.spkPk) ∧ sessEntry.pqspkHonest = true)) ∧
  (sessEntry.spkHonest = true → ∃ k_s j_s b_s,
     ((k_s, j_s), b_s) ∈ hst.base.spkBundles ∧ P.pow8 s.peerSpkPk = P.pow8 b_s.spkPk) ∧
  (sessEntry.pqspkHonest = true → ∃ k_s j_s k_s_Entry b_s,
     (k_s, k_s_Entry) ∈ hst.base.principals ∧ ((k_s, j_s), b_s) ∈ hst.base.spkBundles ∧
     P.pow8 s.peerIkPk = P.pow8 k_s_Entry.ikAPk ∧ s.peerPqspkPk = b_s.pqspkPk)

theorem validIdealSessionHonesty_of_traceSub {S : Setup} (P : Primitives)
    {hst1 hst2 : AuthHybridState S} (hSub : AuthHybridTraceSub hst1 hst2)
    {s : IdealAuthSession S} {sessEntry : AuthInitiatorEntry S}
    (hH : ValidIdealSessionHonesty S P hst1 s sessEntry) :
    ValidIdealSessionHonesty S P hst2 s sessEntry := by
  rcases hH with ⟨h1, h2, h3⟩; refine ⟨?_, ?_, ?_⟩
  · exact h1.imp id (fun ⟨⟨k_s, j_s, b_s, hbMem, hPow⟩, hPq⟩ =>
      ⟨⟨k_s, j_s, b_s, hSub.base_sub.spkBundles_sub.subset hbMem, hPow⟩, hPq⟩)
  · intro hSpk; rcases h2 hSpk with ⟨k_s, j_s, b_s, hbMem, hPow⟩
    exact ⟨k_s, j_s, b_s, hSub.base_sub.spkBundles_sub.subset hbMem, hPow⟩
  · intro hPq; rcases h3 hPq with ⟨k_s, j_s, k_s_Entry1, b_s, hkMem1, hbMem1, hPowIk, hPqEq⟩
    rcases hSub.base_sub.exists_prin hkMem1 with ⟨k_s_Entry2, hkMem2, _, hIkEq⟩
    exact ⟨k_s, j_s, k_s_Entry2, b_s, hkMem2,
      hSub.base_sub.spkBundles_sub.subset hbMem1, by rw [hIkEq, hPowIk], hPqEq⟩

theorem validIdealSessionHonesty_imp_spk_and_pqspk_of_hasBadSigAuth_false
    {S : Setup} (P : Primitives) (hst : AuthHybridState S) (hNoBadSig : hasBadSigAuth hst = false)
    {s : IdealAuthSession S} {sessEntry : AuthInitiatorEntry S}
    (hsMem : sessEntry ∈ hst.base.sessions) (hH : ValidIdealSessionHonesty S P hst s sessEntry) :
    (∃ k_s j_s b_s, ((k_s, j_s), b_s) ∈ hst.base.spkBundles ∧
      P.pow8 s.peerSpkPk = P.pow8 b_s.spkPk) ∧ (∃ k_s j_s k_s_Entry b_s,
      (k_s, k_s_Entry) ∈ hst.base.principals ∧ ((k_s, j_s), b_s) ∈ hst.base.spkBundles ∧
      P.pow8 s.peerIkPk = P.pow8 k_s_Entry.ikAPk ∧ s.peerPqspkPk = b_s.pqspkPk) := by
  rcases hH with ⟨h1, h2, h3⟩; rcases h1 with hFresh | ⟨hSpkW, hPq⟩
  · rcases fresh_imp_spkHonest_and_pqspkHonest_of_hasBadSigAuth_false
      hNoBadSig hsMem hFresh with ⟨hSpk, hPq⟩
    exact ⟨h2 hSpk, h3 hPq⟩
  · exact ⟨hSpkW, h3 hPq⟩

/-- Origin disjunction tracked by `AuthRoCacheCoupled` for every `.g3` `roCache` entry. -/
@[expose] def AuthRoCacheOrigin {S : Setup} (P : Primitives)
    (s3 : AuthAdvLatchedState S) (secrets : Bytes) : Prop :=
  secrets ∈ s3.adv.advRoLog ∨
  (∃ s_old ∈ s3.hyb.base.sessions,
    s_old.sid ∈ s3.hyb.base.usedSendSessions ∧
    IsSendSessionId S s_old.sid ∧
    FgGapDh.extractDh3 secrets = P.x25519 s_old.ekASk s_old.peerSpkPk) ∨
  (∃ k_r j_r bEntry_r r_rec,
    ((k_r, j_r), bEntry_r) ∈ s3.hyb.base.spkBundles ∧
    r_rec ∈ s3.adv.respRecs ∧
    r_rec.bKey = (k_r, j_r) ∧
    r_rec.ekAPk.length = 32 ∧
    FgGapDh.extractDh3 secrets = P.x25519 bEntry_r.spkSk r_rec.ekAPk)

private theorem authRoCacheOrigin_of_sub {S : Setup} {P : Primitives}
    {s3 y3 : AuthAdvLatchedState S} {secrets : Bytes}
    (hSub : AuthHybridTraceSub s3.hyb y3.hyb)
    (hLogSub : ∀ x ∈ s3.adv.advRoLog, x ∈ y3.adv.advRoLog)
    (hUsedSub : ∀ x ∈ s3.hyb.base.usedSendSessions, x ∈ y3.hyb.base.usedSendSessions)
    (hRespSub : ∀ x ∈ s3.adv.respRecs, x ∈ y3.adv.respRecs)
    (h : AuthRoCacheOrigin P s3 secrets) : AuthRoCacheOrigin P y3 secrets := by
  rcases h with hInLog | ⟨s_old, hsMem, hsUsed, hsInit, hDh3⟩ |
    ⟨k_r, j_r, bEntry_r, r_rec, hbMem, hrMem, hrKey, hEkLen, hDh3⟩
  · exact Or.inl (hLogSub secrets hInLog)
  · exact Or.inr (Or.inl ⟨s_old, hSub.base_sub.sessions_sub.subset hsMem,
      hUsedSub s_old.sid hsUsed, hsInit, hDh3⟩)
  · exact Or.inr (Or.inr ⟨k_r, j_r, bEntry_r, r_rec,
      hSub.base_sub.spkBundles_sub.subset hbMem, hRespSub r_rec hrMem, hrKey, hEkLen, hDh3⟩)

@[expose] def AuthRoCacheCoupled {S : Setup} (P : Primitives) (s35 s3 : AuthAdvLatchedState S) : Prop :=
  (∀ secrets p,
    s35.adv.hyb.base.roCache.find? (fun (s, _) => s == secrets) = some p →
    s3.adv.hyb.base.roCache.find? (fun (s, _) => s == secrets) = some p) ∧
  (∀ s ∈ s3.hyb.idealSessions,
    ∃ sessEntry u uEntry kemCoins ss_s initRec,
      ValidIdealAuthSession S P s3.hyb s sessEntry u uEntry kemCoins ss_s initRec ∧
      ValidIdealSessionHonesty S P s3.hyb s sessEntry ∧
      let sec := idealSessionSecrets P uEntry sessEntry.ekASk ss_s s
      s3.adv.hyb.base.roCache.find? (fun (x, _) => x == sec) = some (sec, s.drKey)) ∧
  (∀ secrets p,
    s3.adv.hyb.base.roCache.find? (fun (s, _) => s == secrets) = some p →
    p.1 = secrets ∧ AuthRoCacheOrigin P s3 secrets) ∧
  (∀ secrets p,
    s35.adv.hyb.base.roCache.find? (fun (s, _) => s == secrets) = none →
    s3.adv.hyb.base.roCache.find? (fun (s, _) => s == secrets) = some p →
    ∃ s ∈ s3.hyb.idealSessions, ∃ sessEntry u uEntry kemCoins ss_s initRec,
      ValidIdealAuthSession S P s3.hyb s sessEntry u uEntry kemCoins ss_s initRec ∧
      ValidIdealSessionHonesty S P s3.hyb s sessEntry ∧
      secrets = idealSessionSecrets P uEntry sessEntry.ekASk ss_s s ∧
      p = (secrets, s.drKey))

@[expose] def AuthG3G3_5CoupledInv {S : Setup} (P : Primitives) (s35 s3 : AuthAdvLatchedState S) : Prop :=
  AuthAdvLatchedAgreeOffRo s35 s3 ∧ ValidAuthHybridRunInv S P s3.hyb ∧ AuthRoCacheCoupled P s35 s3

theorem authRoCacheCoupled_empty (S : Setup) (P : Primitives) (secb : Bool) :
    AuthRoCacheCoupled P (AuthAdvLatchedState.empty S secb) (AuthAdvLatchedState.empty S secb) := by
  unfold AuthRoCacheCoupled AuthAdvLatchedState.empty AuthAdvCutoffState.empty
    AuthAdvLatchedState.hyb AuthHybridState.empty AuthState.empty
  dsimp only
  exact ⟨fun _ _ h => h, fun _ h => (by cases h), fun _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩

theorem authRoCacheCoupled_of_traceSub_eq_roCache {S : Setup} (P : Primitives)
    {s35 s3 y3 : AuthAdvLatchedState S} (hRc : AuthRoCacheCoupled P s35 s3)
    (hSub : AuthHybridTraceSub s3.hyb y3.hyb)
    (hRoEq : y3.adv.hyb.base.roCache = s3.adv.hyb.base.roCache)
    (hIdEq : y3.hyb.idealSessions = s3.hyb.idealSessions)
    (hLogSub : ∀ x ∈ s3.adv.advRoLog, x ∈ y3.adv.advRoLog)
    (hUsedSub : ∀ x ∈ s3.hyb.base.usedSendSessions, x ∈ y3.hyb.base.usedSendSessions)
    (hRespSub : ∀ x ∈ s3.adv.respRecs, x ∈ y3.adv.respRecs) :
    AuthRoCacheCoupled P (withAuthAdvLatchedRoCache s35.adv.hyb.base.roCache y3) y3 := by
  rcases hRc with ⟨h1, h2, h3, h4⟩
  refine ⟨fun sec p hF35 => hRoEq ▸ h1 sec p hF35, fun s hs => ?_, fun sec p hF3 => ?_,
    fun sec p hF35 hF3 => ?_⟩
  · rcases h2 s (hIdEq ▸ hs) with ⟨se, u, ue1, kc, ss_s, ir, hVi1, hVh1, hFind1⟩
    rcases validIdealAuthSession_of_traceSub P hSub hVi1 with ⟨ue2, hSecEq, _, hVi2⟩
    refine ⟨se, u, ue2, kc, ss_s, ir, hVi2, validIdealSessionHonesty_of_traceSub P hSub hVh1, ?_⟩
    have hEq : idealSessionSecrets P ue2 se.ekASk ss_s s = idealSessionSecrets P ue1 se.ekASk ss_s s := by
      unfold idealSessionSecrets; rw [hSecEq]
    dsimp only; rw [hRoEq, hEq]; exact hFind1
  · rcases h3 sec p (hRoEq ▸ hF3) with ⟨hp1, hOrig⟩
    exact ⟨hp1, authRoCacheOrigin_of_sub hSub hLogSub hUsedSub hRespSub hOrig⟩
  · rcases h4 sec p hF35 (hRoEq ▸ hF3) with ⟨s, hs, se, u, ue1, kc, ss_s, ir, hVi1, hVh1, hSec, hpEq⟩
    rcases validIdealAuthSession_of_traceSub P hSub hVi1 with ⟨ue2, hSecEq, _, hVi2⟩
    have hEq : idealSessionSecrets P ue2 se.ekASk ss_s s = idealSessionSecrets P ue1 se.ekASk ss_s s := by
      unfold idealSessionSecrets; rw [hSecEq]
    exact ⟨s, hIdEq ▸ hs, se, u, ue2, kc, ss_s, ir, hVi2,
      validIdealSessionHonesty_of_traceSub P hSub hVh1, hEq.symm ▸ hSec, hpEq⟩

/-- Unified preservation of `AuthRoCacheCoupled` when both `.g3_5` and `.g3` miss and insert
`(secrets, dk)` into their respective `roCache` lists. -/
theorem authRoCacheCoupled_of_traceSub_cons_both {S : Setup} (P : Primitives)
    {s35 s3 y3 : AuthAdvLatchedState S} {secrets : Bytes} {dk : DRKey}
    (hRc : AuthRoCacheCoupled P s35 s3)
    (hF3 : s3.adv.hyb.base.roCache.find? (fun (s, _) => s == secrets) = none)
    (hSub : AuthHybridTraceSub s3.hyb y3.hyb)
    (hRoEq : y3.adv.hyb.base.roCache = (secrets, dk) :: s3.adv.hyb.base.roCache)
    (hIdEq : y3.hyb.idealSessions = s3.hyb.idealSessions)
    (hLogSub : ∀ x ∈ s3.adv.advRoLog, x ∈ y3.adv.advRoLog)
    (hUsedSub : ∀ x ∈ s3.hyb.base.usedSendSessions, x ∈ y3.hyb.base.usedSendSessions)
    (hRespSub : ∀ x ∈ s3.adv.respRecs, x ∈ y3.adv.respRecs)
    (hNew : AuthRoCacheOrigin P y3 secrets) :
    AuthRoCacheCoupled P
      (withAuthAdvLatchedRoCache ((secrets, dk) :: s35.adv.hyb.base.roCache) y3) y3 := by
  rcases hRc with ⟨h1, h2, h3, h4⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro sec' p hF35'
    rw [withAuthAdvLatchedRoCache_roCache, List.find?_cons] at hF35'
    rw [hRoEq, List.find?_cons]; dsimp only at hF35' ⊢
    cases hBeq : (secrets == sec') <;> rw [hBeq] at hF35'
    · exact h1 sec' p hF35'
    · exact hF35'
  · intro s hs
    rcases h2 s (hIdEq ▸ hs) with ⟨se, u, ue1, kc, ss_s, ir, hVi1, hVh1, hFind1⟩
    rcases validIdealAuthSession_of_traceSub P hSub hVi1 with ⟨ue2, hSecEq, _, hVi2⟩
    refine ⟨se, u, ue2, kc, ss_s, ir, hVi2, validIdealSessionHonesty_of_traceSub P hSub hVh1, ?_⟩
    have hEq : idealSessionSecrets P ue2 se.ekASk ss_s s = idealSessionSecrets P ue1 se.ekASk ss_s s := by
      unfold idealSessionSecrets; rw [hSecEq]
    dsimp only at hFind1 ⊢; rw [hRoEq, hEq, List.find?_cons]; dsimp only
    have hNe : (secrets == idealSessionSecrets P ue1 se.ekASk ss_s s) = false := by
      cases hBeq : (secrets == idealSessionSecrets P ue1 se.ekASk ss_s s)
      · rfl
      · rw [← beq_iff_eq.mp hBeq, hF3] at hFind1; nomatch hFind1
    rw [hNe]; exact hFind1
  · intro sec' p hF3'
    rw [hRoEq, List.find?_cons] at hF3'; dsimp only at hF3'
    cases hBeq : (secrets == sec') <;> rw [hBeq] at hF3'
    · rcases h3 sec' p hF3' with ⟨hp1, hOrig⟩
      exact ⟨hp1, authRoCacheOrigin_of_sub hSub hLogSub hUsedSub hRespSub hOrig⟩
    · injection hF3' with hp'; subst hp'; cases beq_iff_eq.mp hBeq; exact ⟨rfl, hNew⟩
  · intro sec' p hF35' hF3'
    rw [withAuthAdvLatchedRoCache_roCache, List.find?_cons] at hF35'
    rw [hRoEq, List.find?_cons] at hF3'; dsimp only at hF35' hF3'
    cases hBeq : (secrets == sec')
    · rw [hBeq] at hF35' hF3'
      rcases h4 sec' p hF35' hF3' with ⟨s, hs, se, u, ue1, kc, ss_s, ir, hVi1, hVh1, hSec, hpEq⟩
      rcases validIdealAuthSession_of_traceSub P hSub hVi1 with ⟨ue2, hSecEq, _, hVi2⟩
      have hEq : idealSessionSecrets P ue2 se.ekASk ss_s s = idealSessionSecrets P ue1 se.ekASk ss_s s := by
        unfold idealSessionSecrets; rw [hSecEq]
      exact ⟨s, hIdEq ▸ hs, se, u, ue2, kc, ss_s, ir, hVi2,
        validIdealSessionHonesty_of_traceSub P hSub hVh1, hEq.symm ▸ hSec, hpEq⟩
    · rw [hBeq] at hF35'; nomatch hF35'

private theorem authRoCacheCoupled_finishSend_ideal {S : Setup} (P : Primitives)
    {s35 s3 y3 : AuthAdvLatchedState S} (hRc : AuthRoCacheCoupled P s35 s3)
    {secrets : Bytes} {s_new : IdealAuthSession S}
    {sessEntry : AuthInitiatorEntry S} {u : Nat} {uEntry : PrincipalEntry}
    {kemCoins ss : Bytes} {initRec : _root_.SignalPqxdh.Security.InitKemRecord S}
    (hF35 : s35.adv.hyb.base.roCache.find? (fun (s, _) => s == secrets) = none)
    (hF3 : s3.adv.hyb.base.roCache.find? (fun (s, _) => s == secrets) = none)
    (hSub : AuthHybridTraceSub s3.hyb y3.hyb)
    (hRo3 : y3.adv.hyb.base.roCache = (secrets, s_new.drKey) :: s3.adv.hyb.base.roCache)
    (hId3 : y3.hyb.idealSessions = s_new :: s3.hyb.idealSessions)
    (hLogEq : y3.adv.advRoLog = s3.adv.advRoLog) (hRespEq : y3.adv.respRecs = s3.adv.respRecs)
    (hUsedSub : ∀ x ∈ s3.hyb.base.usedSendSessions, x ∈ y3.hyb.base.usedSendSessions)
    (hViNew : ValidIdealAuthSession S P y3.hyb s_new sessEntry u uEntry kemCoins ss initRec)
    (hVhNew : ValidIdealSessionHonesty S P y3.hyb s_new sessEntry)
    (hSecNew : secrets = idealSessionSecrets P uEntry sessEntry.ekASk ss s_new)
    (hSessNew : sessEntry ∈ y3.hyb.base.sessions ∧ sessEntry.sid ∈ y3.hyb.base.usedSendSessions ∧
      IsSendSessionId S sessEntry.sid ∧
      FgGapDh.extractDh3 secrets = P.x25519 sessEntry.ekASk sessEntry.peerSpkPk) :
    AuthRoCacheCoupled P (withAuthAdvLatchedRoCache s35.adv.hyb.base.roCache y3) y3 := by
  rcases hRc with ⟨h1, h2, h3, h4⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro sec' p' hF35'
    rw [withAuthAdvLatchedRoCache_roCache] at hF35'; rw [hRo3, List.find?_cons]; dsimp only
    have hNe : (secrets == sec') = false := by
      cases hBeq : (secrets == sec')
      · rfl
      · rw [← beq_iff_eq.mp hBeq, hF35] at hF35'; nomatch hF35'
    rw [hNe]; exact h1 sec' p' hF35'
  · intro s hs
    rw [hId3] at hs; rcases List.mem_cons.mp hs with rfl | hsOld
    · refine ⟨sessEntry, u, uEntry, kemCoins, ss, initRec, hViNew, hVhNew, ?_⟩
      dsimp only; rw [hRo3, ← hSecNew, List.find?_cons]; dsimp only; rw [beq_self_eq_true]
    · rcases h2 s hsOld with ⟨se1, u1, ue1, kc1, ss1, ir1, hVi1, hVh1, hFind1⟩
      rcases validIdealAuthSession_of_traceSub P hSub hVi1 with ⟨ue2, hSecEq, _, hVi2⟩
      have hEq : idealSessionSecrets P ue2 se1.ekASk ss1 s = idealSessionSecrets P ue1 se1.ekASk ss1 s := by
        unfold idealSessionSecrets; rw [hSecEq]
      refine ⟨se1, u1, ue2, kc1, ss1, ir1, hVi2, validIdealSessionHonesty_of_traceSub P hSub hVh1, ?_⟩
      dsimp only at hFind1 ⊢; rw [hEq, hRo3, List.find?_cons]; dsimp only
      have hNe : (secrets == idealSessionSecrets P ue1 se1.ekASk ss1 s) = false := by
        cases hBeq : (secrets == idealSessionSecrets P ue1 se1.ekASk ss1 s)
        · rfl
        · rw [← beq_iff_eq.mp hBeq, hF3] at hFind1; nomatch hFind1
      rw [hNe]; exact hFind1
  · intro sec' p' hF3'
    rw [hRo3, List.find?_cons] at hF3'; dsimp only at hF3'
    cases hBeq : (secrets == sec') <;> rw [hBeq] at hF3'
    · rcases h3 sec' p' hF3' with ⟨hp1, hOrig⟩
      exact ⟨hp1, authRoCacheOrigin_of_sub hSub (fun _ hx => hLogEq ▸ hx) hUsedSub
        (fun _ hx => hRespEq ▸ hx) hOrig⟩
    · injection hF3' with hp'; subst hp'; cases beq_iff_eq.mp hBeq
      exact ⟨rfl, Or.inr (Or.inl ⟨sessEntry, hSessNew.1, hSessNew.2.1, hSessNew.2.2.1, hSessNew.2.2.2⟩)⟩
  · intro sec' p' hF35' hF3'
    rw [withAuthAdvLatchedRoCache_roCache] at hF35'
    rw [hRo3, List.find?_cons] at hF3'; dsimp only at hF3'
    cases hBeq : (secrets == sec') <;> rw [hBeq] at hF3'
    · rcases h4 sec' p' hF35' hF3' with ⟨s, hs, se1, u1, ue1, kc1, ss1, ir1, hVi1, hVh1, hSec, hpEq⟩
      rcases validIdealAuthSession_of_traceSub P hSub hVi1 with ⟨ue2, hSecEq, _, hVi2⟩
      have hEq : idealSessionSecrets P ue2 se1.ekASk ss1 s = idealSessionSecrets P ue1 se1.ekASk ss1 s := by
        unfold idealSessionSecrets; rw [hSecEq]
      exact ⟨s, hId3 ▸ List.mem_cons_of_mem _ hs, se1, u1, ue2, kc1, ss1, ir1, hVi2,
        validIdealSessionHonesty_of_traceSub P hSub hVh1, hEq.symm ▸ hSec, hpEq⟩
    · injection hF3' with hp'; subst hp'; cases beq_iff_eq.mp hBeq
      exact ⟨s_new, hId3 ▸ List.mem_cons_self, sessEntry, u, uEntry, kemCoins, ss, initRec,
        hViNew, hVhNew, hSecNew, rfl⟩

/-! ## Session slot lookup & `badAuthFgDh3AnyMono` firing helpers -/

theorem initSessionSlotIdx_eq_sessSlotFlatIdx_of_isSend {S : Setup} {sid : SessionId S}
    (h : IsSendSessionId S sid) : initSessionSlotIdx sid = sessSlotFlatIdx S sid := by
  cases sid with
  | sendOPK _ _ | sendNoOPK _ _ => rfl
  | recvOPK _ _ _ | recvNoOPK _ _ _ => exact False.elim h

theorem isSendSessionId_of_mem_sessions {S : Setup} {P : Primitives} {st : AuthState S}
    (hV : ValidAuthKeyStoresFull S P st) {s : AuthInitiatorEntry S} (hs : s ∈ st.sessions) :
    IsSendSessionId S s.sid := by
  apply hV.2.1.1; unfold sessPksAuth; rw [List.map_map]; exact List.mem_map.mpr ⟨s, hs, rfl⟩

theorem initSessionSlotIdx_mem_range_of_mem_sessions {S : Setup} {P : Primitives}
    {st : AuthState S} (hV : ValidAuthKeyStoresFull S P st) {s : AuthInitiatorEntry S}
    (hs : s ∈ st.sessions) : initSessionSlotIdx s.sid ∈ List.range S.N_send_tot := by
  have hSend := isSendSessionId_of_mem_sessions hV hs
  rw [List.mem_range, initSessionSlotIdx_eq_sessSlotFlatIdx_of_isSend hSend]
  exact sessSlotFlatIdx_lt S s.sid hSend

theorem nodup_sessions_initSessionSlotIdx {S : Setup} {P : Primitives}
    {st : AuthState S} (hV : ValidAuthKeyStoresFull S P st) :
    (st.sessions.map (fun s => initSessionSlotIdx s.sid)).Nodup := by
  have hNodupEc : (st.sessions.map (fun s => ecSessSlotIdx S s.sid)).Nodup := by
    have h1 := hV.2.1.2; unfold sessPksAuth at h1; rwa [List.map_map, List.map_map] at h1
  have hMapEq : st.sessions.map (fun s => ecSessSlotIdx S s.sid) =
      (st.sessions.map (fun s => initSessionSlotIdx s.sid)).map
        (fun x => S.N_id + S.N_spk_tot + S.N_opk_tot + x) := by
    rw [List.map_map]; refine List.map_congr_left (fun s hs => ?_)
    dsimp only [Function.comp_def, ecSessSlotIdx]
    rw [initSessionSlotIdx_eq_sessSlotFlatIdx_of_isSend (isSendSessionId_of_mem_sessions hV hs)]
  rw [hMapEq] at hNodupEc; exact List.Nodup.of_map _ hNodupEc

theorem find_sessions_slotIdx_eq_some_of_mem {S : Setup} {P : Primitives}
    {st : AuthState S} (hV : ValidAuthKeyStoresFull S P st) {sessEntry : AuthInitiatorEntry S}
    (hs : sessEntry ∈ st.sessions) :
    st.sessions.find? (fun s => initSessionSlotIdx s.sid == initSessionSlotIdx sessEntry.sid) =
      some sessEntry :=
  find?_eq_some_of_nodup_map (fun s => initSessionSlotIdx s.sid)
    (nodup_sessions_initSessionSlotIdx hV) hs

theorem extractDh3_idealSessionSecrets {S : Setup} (P : Primitives) (hw : WellFormedPrimitivesδ P)
    (uEntry : PrincipalEntry) (ekASk ss_s : Bytes) (s : IdealAuthSession S) :
    FgGapDh.extractDh3 (idealSessionSecrets P uEntry ekASk ss_s s) = P.x25519 ekASk s.peerSpkPk :=
  extractDh3_buildSecrets
    (hw.x25519_len uEntry.secIKA0 s.peerSpkPk) (hw.x25519_len ekASk s.peerIkPk)
    (hw.x25519_len ekASk s.peerSpkPk)

private theorem badAuthFgDh3AnyMono_of_dh3_match {S : Setup} (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (maxRo : ℕ)
    (s : AuthFgCutoffState S) (hV : ValidAuthKeyStoresFull S P s.base)
    {sessEntry : AuthInitiatorEntry S} (hsMem : sessEntry ∈ s.base.sessions)
    {k_s j_s : Nat} {b_s : SpkBundleEntry} (hbMem : ((k_s, j_s), b_s) ∈ s.base.spkBundles)
    (hPowSpk : P.pow8 sessEntry.peerSpkPk = P.pow8 b_s.spkPk)
    (hDisj :
      (∃ sec ∈ s.advRoLog.take maxRo,
        FgGapDh.extractDh3 sec = P.x25519 sessEntry.ekASk sessEntry.peerSpkPk) ∨
      (∃ s' ∈ s.base.sessions.take S.N_dh,
        initSessionSlotIdx s'.sid ≠ initSessionSlotIdx sessEntry.sid ∧
        P.x25519 s'.ekASk s'.peerSpkPk = P.x25519 sessEntry.ekASk sessEntry.peerSpkPk) ∨
      (∃ r ∈ s.respRecs.take S.N_sess_tot,
        respAuthCandGuard S (eraseSpkBundlesFg S (spkBundleFlatIdxVal S (k_s, j_s)) s.base.spkBundles) r.bKey = true ∧
        respAuthDh3Cand S P (eraseSpkBundlesFg S (spkBundleFlatIdxVal S (k_s, j_s)) s.base.spkBundles) r =
          P.x25519 sessEntry.ekASk sessEntry.peerSpkPk)) :
    badAuthFgDh3AnyMono P maxRo s = true := by
  have hbSpkPk : b_s.spkPk = P.x25519Base b_s.spkSk := (hV.1.2.2.2.2.1 ((k_s, j_s), b_s) hbMem).2.1
  have hPowBase : P.pow8 sessEntry.peerSpkPk = P.pow8 (P.x25519Base b_s.spkSk) := by
    rw [hPowSpk, hbSpkPk]
  have hZ : P.x25519 sessEntry.ekASk sessEntry.peerSpkPk = P.x25519 sessEntry.ekASk b_s.spkPk := by
    rw [hbSpkPk]
    exact hP.x25519_pow8_congr sessEntry.ekASk sessEntry.peerSpkPk (P.x25519Base b_s.spkSk)
      (hP.pow8_base_len sessEntry.peerSpkPk b_s.spkSk hPowBase) (hP.x25519Base_len b_s.spkSk) hPowBase
  refine badAuthFgDh3AnyMono_of_exists_badAuthFgDh3AtMono P maxRo s
    ⟨initSessionSlotIdx sessEntry.sid, initSessionSlotIdx_mem_range_of_mem_sessions hV hsMem,
     spkBundleFlatIdxVal S (k_s, j_s), spkBundleFlatIdxVal_mem_range hV.1.2.1 hbMem, ?_⟩
  unfold badAuthFgDh3AtMono
  rw [find_sessions_slotIdx_eq_some_of_mem hV hsMem,
      find_spkBundles_flatIdx_eq_some_of_mem hV.1.2.1 hbMem]
  dsimp only; simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, beq_iff_eq, bne_iff_ne]
  refine ⟨hPowSpk, ?_⟩
  rcases hDisj with ⟨sec, hSec, hEq⟩ | ⟨s', hs', hNe, hEq⟩ | ⟨r, hr, hG, hEq⟩
  · exact Or.inl (Or.inl ⟨sec, hSec, hEq.trans hZ⟩)
  · exact Or.inl (Or.inr ⟨s', hs', hNe, hEq.trans hZ⟩)
  · exact Or.inr ⟨r, hr, hG, hEq.trans hZ⟩

theorem badAuthFgAnyLatched_true_of_advRoLog_dh3 {S : Setup} (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (maxRo : ℕ)
    (s : AuthFgCutoffState S) (hV : ValidAuthKeyStoresFull S P s.base)
    {sessEntry : AuthInitiatorEntry S} (hsMem : sessEntry ∈ s.base.sessions)
    {k_s j_s : Nat} {b_s : SpkBundleEntry} (hbMem : ((k_s, j_s), b_s) ∈ s.base.spkBundles)
    (hPowSpk : P.pow8 sessEntry.peerSpkPk = P.pow8 b_s.spkPk)
    {sec : Bytes} (hSecTake : sec ∈ s.advRoLog.take maxRo)
    (hDh3 : FgGapDh.extractDh3 sec = P.x25519 sessEntry.ekASk sessEntry.peerSpkPk) :
    badAuthFgDh3AnyMono P maxRo s = true :=
  badAuthFgDh3AnyMono_of_dh3_match P hP maxRo s hV hsMem hbMem hPowSpk
    (Or.inl ⟨sec, hSecTake, hDh3⟩)

theorem badAuthFgAnyLatched_true_of_session_dh3 {S : Setup} (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (maxRo : ℕ)
    (s : AuthFgCutoffState S) (hV : ValidAuthKeyStoresFull S P s.base)
    {sessEntry : AuthInitiatorEntry S} (hsMem : sessEntry ∈ s.base.sessions)
    {k_s j_s : Nat} {b_s : SpkBundleEntry} (hbMem : ((k_s, j_s), b_s) ∈ s.base.spkBundles)
    (hPowSpk : P.pow8 sessEntry.peerSpkPk = P.pow8 b_s.spkPk)
    {s_old : AuthInitiatorEntry S} (hsOldMem : s_old ∈ s.base.sessions)
    (hSlotNe : initSessionSlotIdx s_old.sid ≠ initSessionSlotIdx sessEntry.sid)
    (hDh3 : P.x25519 s_old.ekASk s_old.peerSpkPk = P.x25519 sessEntry.ekASk sessEntry.peerSpkPk) :
    badAuthFgDh3AnyMono P maxRo s = true := by
  have hLen := validAuthEc_lengths_le_fg S P s.base ⟨hV.1.1, hV.1.2.1, hV.1.2.2.1, hV.2.1, hV.2.2⟩
  exact badAuthFgDh3AnyMono_of_dh3_match P hP maxRo s hV hsMem hbMem hPowSpk
    (Or.inr (Or.inl ⟨s_old, by rwa [List.take_of_length_le hLen.2.2.2], hSlotNe, hDh3⟩))

private theorem nodup_spkBundles_fst {S : Setup} {spkBundles : List ((Nat × Nat) × SpkBundleEntry)}
    (hVS : ValidSpkBundles S spkBundles) : (spkBundles.map Prod.fst).Nodup := by
  have hN := hVS.2
  rw [show spkBundles.map (fun e => ecSpkSlotIdx S e.1) =
    (spkBundles.map Prod.fst).map (ecSpkSlotIdx S) by rw [List.map_map]; rfl] at hN
  exact List.Nodup.of_map _ hN

theorem respAuthCand_eraseSpkBundlesFg_eq_of_ne {S : Setup} (P : Primitives)
    {spkBundles : List ((Nat × Nat) × SpkBundleEntry)} (hVS : ValidSpkBundles S spkBundles)
    (hLen : spkBundles.length ≤ S.N_dh)
    {bKey : Nat × Nat} {k_s j_s : Nat} {b_r b_s : SpkBundleEntry}
    (hrMem : (bKey, b_r) ∈ spkBundles) (hsMem : ((k_s, j_s), b_s) ∈ spkBundles)
    (hNe : bKey ≠ (k_s, j_s)) (pk : Bytes) :
    respAuthCand S P (eraseSpkBundlesFg S (spkBundleFlatIdxVal S (k_s, j_s)) spkBundles)
      bKey pk = P.x25519 b_r.spkSk pk ∧
    (b_r.spkSk.length = 32 →
      respAuthCandGuard S (eraseSpkBundlesFg S (spkBundleFlatIdxVal S (k_s, j_s)) spkBundles)
        bKey = true) := by
  have hFlatNe : spkBundleFlatIdxVal S bKey ≠ spkBundleFlatIdxVal S (k_s, j_s) :=
    fun hEq => hNe (spkSlotFlatIdx_inj S (hVS.1 (bKey, b_r) hrMem).2 (hVS.1 ((k_s, j_s), b_s) hsMem).2 hEq)
  have hEraseLen : (eraseSpkBundlesFg S (spkBundleFlatIdxVal S (k_s, j_s)) spkBundles).length ≤ S.N_dh := by
    unfold eraseSpkBundlesFg; rw [List.length_map]; exact hLen
  unfold respAuthCand respAuthCandGuard
  rw [List.take_of_length_le hEraseLen,
      find?_idx_eraseSpkBundlesFg S (spkBundleFlatIdxVal S (k_s, j_s)) bKey spkBundles,
      find?_eq_some_of_nodup_map Prod.fst (nodup_spkBundles_fst hVS) hrMem]
  dsimp only [Option.map, eraseSpkBundleEntryFg]
  have hBeqF : (FgGapDh.spkBundleFlatIdxVal S bKey == spkBundleFlatIdxVal S (k_s, j_s)) = false :=
    beq_eq_false_iff_ne.mpr hFlatNe
  rw [hBeqF]
  exact ⟨rfl, fun h32 => by cases h : b_r.spkSk <;> simp_all⟩

theorem badAuthFgAnyLatched_true_of_respRec_dh3 {S : Setup} (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (maxRo : ℕ)
    (s : AuthFgCutoffState S) (hV : ValidAuthKeyStoresFull S P s.base)
    {sessEntry : AuthInitiatorEntry S} (hsMem : sessEntry ∈ s.base.sessions)
    {k_s j_s : Nat} {b_s : SpkBundleEntry} (hbMem : ((k_s, j_s), b_s) ∈ s.base.spkBundles)
    (hPowSpk : P.pow8 sessEntry.peerSpkPk = P.pow8 b_s.spkPk)
    {k_r j_r : Nat} {bEntry_r : SpkBundleEntry} {r_rec : AuthRespRecord}
    (hbMemR : ((k_r, j_r), bEntry_r) ∈ s.base.spkBundles)
    (hrTake : r_rec ∈ s.respRecs.take S.N_sess_tot) (hrKey : r_rec.bKey = (k_r, j_r))
    (hFlatNe : spkBundleFlatIdxVal S (k_r, j_r) ≠ spkBundleFlatIdxVal S (k_s, j_s))
    (hDh3 : P.x25519 bEntry_r.spkSk r_rec.ekAPk = P.x25519 sessEntry.ekASk sessEntry.peerSpkPk) :
    badAuthFgDh3AnyMono P maxRo s = true := by
  have hLen := validAuthEc_lengths_le_fg S P s.base ⟨hV.1.1, hV.1.2.1, hV.1.2.2.1, hV.2.1, hV.2.2⟩
  have hNe : (k_r, j_r) ≠ (k_s, j_s) := fun h => hFlatNe (congrArg (spkBundleFlatIdxVal S) h)
  have hCand := respAuthCand_eraseSpkBundlesFg_eq_of_ne P hV.1.2.1 hLen.2.1 hbMemR hbMem hNe r_rec.ekAPk
  exact badAuthFgDh3AnyMono_of_dh3_match P hP maxRo s hV hsMem hbMem hPowSpk
    (Or.inr (Or.inr ⟨r_rec, hrTake, hrKey ▸ hCand.2 (hV.1.2.2.2.2.1 ((k_r, j_r), bEntry_r) hbMemR).1,
      by unfold respAuthDh3Cand; rw [hrKey, hCand.1, hDh3]⟩))

/-! ## `AuthSendLatchedState` and `.sendOPK`/`.sendNoOPK` couplings -/

@[expose] def latchRespEkCollAtSend (P : Primitives)
    (respRecs : List AuthRespRecord) (ekASk : Bytes) : Bool :=
  respRecs.any (fun r => P.pow8 (P.x25519Base ekASk) == P.pow8 r.ekAPk)

@[expose] def latchRespEkCollSendStep {S : Setup} (P : Primitives)
    (sPre sPost : AuthAdvLatchedState S) (prevLatched : Bool) : Bool :=
  prevLatched ||
  match sPost.hyb.base.sessions with
  | sessEntry :: rest =>
    if rest.length == sPre.hyb.base.sessions.length then
      latchRespEkCollAtSend P sPre.adv.respRecs sessEntry.ekASk
    else false
  | [] => false

@[simp]
theorem latchRespEkCollSendStep_true_right {S : Setup} (P : Primitives)
    (sPre sPost : AuthAdvLatchedState S) :
    latchRespEkCollSendStep P sPre sPost true = true := rfl

@[simp]
theorem latchRespEkCollSendStep_self {S : Setup} (P : Primitives) (s : AuthAdvLatchedState S) :
    latchRespEkCollSendStep P s s false = false := by
  unfold latchRespEkCollSendStep; cases s.hyb.base.sessions <;> simp

structure AuthSendLatchedState (S : Setup) extends AuthAdvLatchedState S where
  respEkCollLatched : Bool := false

@[expose] def AuthSendLatchedState.empty (S : Setup) (secb : Bool) : AuthSendLatchedState S :=
  { toAuthAdvLatchedState := AuthAdvLatchedState.empty S secb, respEkCollLatched := false }

@[simp]
theorem AuthSendLatchedState.toAuthAdvLatchedState_empty (S : Setup) (secb : Bool) :
    (AuthSendLatchedState.empty S secb).toAuthAdvLatchedState =
      AuthAdvLatchedState.empty S secb := rfl

@[simp]
theorem AuthSendLatchedState.respEkCollLatched_empty (S : Setup) (secb : Bool) :
    (AuthSendLatchedState.empty S secb).respEkCollLatched = false := rfl

@[expose] def wrapSendLatched {S : Setup} (P : Primitives) (s : AuthSendLatchedState S)
    (p : AuthResponse × AuthAdvLatchedState S) : AuthResponse × AuthSendLatchedState S :=
  (p.1, { toAuthAdvLatchedState := p.2
          respEkCollLatched :=
            latchRespEkCollSendStep P s.toAuthAdvLatchedState p.2 s.respEkCollLatched })

/-- Projects `AuthSendLatchedState S` to `AuthFgCutoffState S` with `hasWonAuth := false`. -/
@[expose] def projSendToFg {S : Setup} (s : AuthSendLatchedState S) : AuthFgCutoffState S :=
  { s.toFg with base := clearAuthWon s.toFg.base }

@[simp]
theorem projSendToFg_empty (S : Setup) (secb : Bool) :
    projSendToFg (AuthSendLatchedState.empty S secb) = AuthFgCutoffState.empty S secb := rfl

@[expose] def withLatchedHyb {S : Setup} (s : AuthAdvLatchedState S) (h' : AuthHybridState S) :
    AuthAdvLatchedState S :=
  { s with adv := { s.adv with hyb := h' } }

@[simp] theorem withLatchedHyb_self {S : Setup} (s : AuthAdvLatchedState S) :
    withLatchedHyb s s.hyb = s := rfl

theorem idealSend_respOrigin_imp_badDh3_or_respEkColl {S : Setup} (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (maxRo : ℕ)
    (s : AuthFgCutoffState S) (hV : ValidAuthKeyStoresFull S P s.base)
    {sessEntry : AuthInitiatorEntry S} (hsMem : sessEntry ∈ s.base.sessions)
    {k_s j_s : Nat} {b_s : SpkBundleEntry} (hbMem : ((k_s, j_s), b_s) ∈ s.base.spkBundles)
    (hPowSpk : P.pow8 sessEntry.peerSpkPk = P.pow8 b_s.spkPk)
    {k_r j_r : Nat} {bEntry_r : SpkBundleEntry} {r_rec : AuthRespRecord}
    (hbMemR : ((k_r, j_r), bEntry_r) ∈ s.base.spkBundles)
    (hrTake : r_rec ∈ s.respRecs.take S.N_sess_tot) (hrKey : r_rec.bKey = (k_r, j_r))
    (hrEkLen : r_rec.ekAPk.length = 32)
    (hDh3 : P.x25519 bEntry_r.spkSk r_rec.ekAPk = P.x25519 sessEntry.ekASk sessEntry.peerSpkPk) :
    badAuthFgDh3AnyMono P maxRo s = true ∨ latchRespEkCollAtSend P s.respRecs sessEntry.ekASk = true := by
  by_cases hFlatEq : spkBundleFlatIdxVal S (k_r, j_r) = spkBundleFlatIdxVal S (k_s, j_s)
  · right
    have hw := hP.toWellFormedPrimitivesδ
    have hFR := find_spkBundles_flatIdx_eq_some_of_mem hV.1.2.1 hbMemR
    rw [hFlatEq, find_spkBundles_flatIdx_eq_some_of_mem hV.1.2.1 hbMem] at hFR
    injection hFR with hPairEq
    have hbEq : bEntry_r = b_s := congrArg Prod.snd hPairEq.symm; rw [hbEq] at hDh3
    have hbValid := hV.1.2.2.2.2.1 ((k_s, j_s), b_s) hbMem
    have hPowSpkBase : P.pow8 sessEntry.peerSpkPk = P.pow8 (P.x25519Base b_s.spkSk) := by
      rw [hPowSpk, hbValid.2.1]
    have hDhEq : P.x25519 b_s.spkSk r_rec.ekAPk =
        P.x25519 b_s.spkSk (P.x25519Base sessEntry.ekASk) := by
      rw [hDh3, hP.x25519_pow8_congr sessEntry.ekASk sessEntry.peerSpkPk (P.x25519Base b_s.spkSk)
        (hP.pow8_base_len sessEntry.peerSpkPk b_s.spkSk hPowSpkBase)
        (hw.x25519Base_len b_s.spkSk) hPowSpkBase, hw.x25519_comm sessEntry.ekASk b_s.spkSk]
    have hPowEk := hP.x25519_inj_pow8 b_s.spkSk r_rec.ekAPk (P.x25519Base sessEntry.ekASk)
      hbValid.1 hrEkLen (hw.x25519Base_len sessEntry.ekASk) hDhEq
    exact List.any_eq_true.mpr ⟨r_rec, List.mem_of_mem_take hrTake, beq_iff_eq.mpr hPowEk.symm⟩
  · exact Or.inl (badAuthFgAnyLatched_true_of_respRec_dh3 P hP maxRo s hV hsMem hbMem hPowSpk
      hbMemR hrTake hrKey hFlatEq hDh3)

@[expose] def mkSendSessEntry {S : Setup} (P : Primitives) (st : AuthState S)
    (sid : SessionId S) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (isFreshPeer : Bool) (ekASk ephASk : Bytes) : AuthInitiatorEntry S :=
  let (spkHon, opkHon, pqspkHon) :=
    checkBundleProvenanceExact P st.principals st.spkBundles st.opkEntries bundle
  { sid := sid, peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB,
    peerOpkPk? := bundle.opkB?.map Prod.snd, peerPqspkPk := bundle.pqspkB,
    spkHonest := spkHon, opkHonest := opkHon, pqspkHonest := pqspkHon,
    ekASk := ekASk, ephASk := ephASk, fresh := isFreshPeer,
    challenged := isFreshPeer && (m0 != m1) }

private def sendPostFgState {S : Setup} (s : AuthAdvLatchedState S)
    (sid : SessionId S) (sessEntry : AuthInitiatorEntry S) : AuthFgCutoffState S :=
  { s.toFg with
    base := { s.hyb.base with
      sessions         := sessEntry :: s.hyb.base.sessions
      usedSendSessions := sid :: s.hyb.base.usedSendSessions } }

private theorem validAuthKeyStoresFull_sendPostFgState {S : Setup} {P : Primitives}
    (s : AuthAdvLatchedState S) (hV : ValidAuthKeyStoresFull S P s.hyb.base)
    {sid : SessionId S} (hSend : IsSendSessionId S sid)
    (hNotUsed : s.hyb.base.usedSendSessions.contains sid = false)
    (sessEntry : AuthInitiatorEntry S) (hSid : sessEntry.sid = sid) :
    ValidAuthKeyStoresFull S P (sendPostFgState s sid sessEntry).base := by
  have hFresh' : ((sessPksAuth S P s.hyb.base).map Prod.fst).any (fun x => x == sid) = false := by
    rw [← hV.2.2]; revert hNotUsed; simp; rintro h x hx rfl; exact h hx
  have hCons := validSessionIds_cons S sid ((sessPksAuth S P s.hyb.base).map Prod.fst)
    hSend hV.2.1 hFresh'
  refine ⟨validAuthKeyStores_of_fields_eq hV.1, ?_, ?_⟩
  · unfold sessPksAuth sendPostFgState; dsimp only [List.map]; rw [hSid]; exact hCons.1
  · unfold sessPksAuth sendPostFgState; dsimp only [List.map]; rw [hSid, hV.2.2]; rfl

theorem latchRespEkCollSendStep_eq_of_agree {S : Setup} (P : Primitives)
    {s35 s3 y35 y3 : AuthAdvLatchedState S} {prev35 prev3 : Bool}
    (hAg0 : AuthAdvLatchedAgreeOffRo s35 s3) (hAg1 : AuthAdvLatchedAgreeOffRo y35 y3)
    (hPrev : prev35 = prev3) :
    latchRespEkCollSendStep P s35 y35 prev35 = latchRespEkCollSendStep P s3 y3 prev3 := by
  have hSess0 : s35.hyb.base.sessions = s3.hyb.base.sessions := by rw [hAg0]; rfl
  have hResp0 : s35.adv.respRecs = s3.adv.respRecs := by rw [hAg0]; rfl
  have hSess1 : y35.hyb.base.sessions = y3.hyb.base.sessions := by rw [hAg1]; rfl
  unfold latchRespEkCollSendStep; rw [hPrev, hSess0, hResp0, hSess1]

private theorem exists_spkBundle_of_checkBundleSpkHonIdeal (P : Primitives)
    (principals : List (Nat × PrincipalEntry)) (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (bundle : PreKeyBundleInput)
    (h : checkBundleSpkHonIdeal P principals spkBundles bundle = true) :
    ∃ k_s j_s b_s, ((k_s, j_s), b_s) ∈ spkBundles ∧ P.pow8 bundle.spkB = P.pow8 b_s.spkPk := by
  unfold checkBundleSpkHonIdeal at h
  cases hF : findHonestPrincipal P principals bundle.ikB with
  | none => rw [hF] at h; nomatch h
  | some kp =>
    rcases kp with ⟨k, pEntry⟩; rw [hF] at h; dsimp only at h
    rcases List.any_eq_true.mp h with ⟨⟨⟨u, j⟩, b⟩, hMem, hPred⟩
    rcases Bool.and_eq_true_iff.mp hPred with ⟨_, hOr⟩; refine ⟨u, j, b, hMem, ?_⟩
    rcases Bool.or_eq_true_iff.mp hOr with hCorr | hEq
    · exact (beq_iff_eq.mp (Bool.and_eq_true_iff.mp hCorr).2).symm
    · rw [beq_iff_eq.mp hEq]

private theorem exists_spkBundle_of_checkBundleProvenanceExact_fst (P : Primitives)
    (principals : List (Nat × PrincipalEntry)) (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (opkEntries : List ((Nat × Nat × Nat) × OpkEntry)) (bundle : PreKeyBundleInput)
    (h : (checkBundleProvenanceExact P principals spkBundles opkEntries bundle).1 = true) :
    ∃ k_s j_s b_s, ((k_s, j_s), b_s) ∈ spkBundles ∧ P.pow8 bundle.spkB = P.pow8 b_s.spkPk := by
  unfold checkBundleProvenanceExact findHonestPrincipal at h
  cases hF : principals.find? (fun (_, e) => P.pow8 bundle.ikB == P.pow8 e.ikAPk) with
  | none => rw [hF] at h; nomatch h
  | some kp =>
    rcases kp with ⟨_, _⟩; rw [hF] at h; dsimp only at h
    rcases List.any_eq_true.mp h with ⟨⟨⟨u, j⟩, b⟩, hbMem, hPred⟩
    exact ⟨u, j, b, hbMem, by rw [beq_iff_eq.mp (Bool.and_eq_true_iff.mp hPred).2]⟩

private theorem exists_pqspkBundle_of_checkBundleProvenanceExact_thd (P : Primitives)
    (principals : List (Nat × PrincipalEntry)) (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (opkEntries : List ((Nat × Nat × Nat) × OpkEntry)) (bundle : PreKeyBundleInput)
    (h : (checkBundleProvenanceExact P principals spkBundles opkEntries bundle).2.2 = true) :
    ∃ k_s j_s k_s_Entry b_s, (k_s, k_s_Entry) ∈ principals ∧ ((k_s, j_s), b_s) ∈ spkBundles ∧
      P.pow8 bundle.ikB = P.pow8 k_s_Entry.ikAPk ∧ bundle.pqspkB = b_s.pqspkPk := by
  unfold checkBundleProvenanceExact findHonestPrincipal at h
  cases hF : principals.find? (fun (_, e) => P.pow8 bundle.ikB == P.pow8 e.ikAPk) with
  | none => rw [hF] at h; nomatch h
  | some kp =>
    rcases kp with ⟨k, pEntry⟩; rw [hF] at h; dsimp only at h
    have hkMem := List.mem_of_find?_eq_some hF
    have hPowIk : P.pow8 bundle.ikB = P.pow8 pEntry.ikAPk := beq_iff_eq.mp (List.find?_some
      (p := fun (x : Nat × PrincipalEntry) => P.pow8 bundle.ikB == P.pow8 x.2.ikAPk) hF)
    rcases List.any_eq_true.mp h with ⟨⟨⟨u, j⟩, b⟩, hbMem, hPred⟩
    rcases Bool.and_eq_true_iff.mp hPred with ⟨huk, hPq⟩
    cases beq_iff_eq.mp huk
    exact ⟨u, j, pEntry, b, hkMem, hbMem, hPowIk, (beq_iff_eq.mp hPq).symm⟩

@[expose] def evalAuthHybridSendDrKey (stage : AuthHybridStage) (useRo : Bool) (P : Primitives)
    (roCache : List (Bytes × DRKey)) (isIdealSend : Bool) (secrets : Bytes) :
    ProbComp (DRKey × List (Bytes × DRKey)) :=
  if isIdealSend && stage.idealDrKey then do
    let dk ← sampleDRKey96
    pure (dk, roCache)
  else
    evalHkdfOrRo useRo P roCache secrets

@[expose] def buildSendIdealSession {S : Setup} (P : Primitives)
    (sid : SessionId S) (bundle : PreKeyBundleInput) (uEntry : PrincipalEntry)
    (ekASk ephASk kemCt msgPlain : Bytes) (drKey : DRKey) (rk1 ck1_0 ck1_1 : Bytes)
    (spqrSalt? : Option Bytes) (pqRatchetMsg : Bytes) : IdealAuthSession S :=
  let ekAPk := P.x25519Base ekASk; let ephAPk := P.x25519Base ephASk
  let mkSeed := P.chainKdfSeed ck1_0; let deriveMessageKeys := P.deriveMsgKeys mkSeed spqrSalt?
  let ad := firstMsgAD uEntry.ikAPk bundle.ikB ephAPk pqRatchetMsg
  let aeadCt := P.aeadEnc deriveMessageKeys ad msgPlain
  { sid := sid, ikAPk := uEntry.ikAPk, peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB,
    peerOpkPk? := bundle.opkB?.map Prod.snd, ekAPk := ekAPk, peerPqspkPk := bundle.pqspkB,
    kemCt := kemCt, ephAPk := ephAPk, spqrSalt? := spqrSalt?, pqRatchetMsg := pqRatchetMsg,
    ad := ad, aeadCt := aeadCt, msgPlain := msgPlain, drKey := drKey, rk1 := rk1,
    ck1_0 := ck1_0, mkSeed := mkSeed, ck1_1 := ck1_1, deriveMessageKeys := deriveMessageKeys }

@[expose] def finishAuthHybridSendPure {S : Setup} (P : Primitives)
    (sid : SessionId S) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (uEntry : PrincipalEntry) (ekASk ephASk spqrCoins ss kemCt : Bytes)
    (hst : AuthHybridState S) (drKey : DRKey) (roCache' : List (Bytes × DRKey)) (rk1 ck1_0 : Bytes)
    (rootRoCache' : List ((Bytes × Bytes) × (Bytes × Bytes))) : AuthResponse × AuthHybridState S :=
  let st := hst.base; let peerPrincipal? := findHonestPrincipal P st.principals bundle.ikB
  let isFreshPeer : Bool := match peerPrincipal? with | some (_, p) => !p.corrupted | none => false
  let msgPlain := if isFreshPeer then (if st.secb then m1 else m0) else m0
  let ekAPk := P.x25519Base ekASk; let ephAPk := P.x25519Base ephASk
  let (_, _, pqspkHon) :=
    checkBundleProvenanceExact P st.principals st.spkBundles st.opkEntries bundle
  let spkHonIdeal := checkBundleSpkHonIdeal P st.principals st.spkBundles bundle
  let isIdealSend : Bool := isFreshPeer || (peerPrincipal?.isSome && spkHonIdeal && pqspkHon)
  let (mkSeed, ck1_1) := (P.chainKdfSeed ck1_0, P.chainKdfNext ck1_0)
  match P.spqrInitSend drKey.pqrKey spqrCoins with
  | none =>
    (.noneResp, { hst with base := { st with roCache := roCache', rootRoCache := rootRoCache' } })
  | some (_pqrStA, spqrSalt?, pqRatchetMsg) =>
    let deriveMessageKeys := P.deriveMsgKeys mkSeed spqrSalt?
    let ad := firstMsgAD uEntry.ikAPk bundle.ikB ephAPk pqRatchetMsg
    let aeadCt := P.aeadEnc deriveMessageKeys ad msgPlain
    let hdr : HandshakeHdr :=
      { ikAPk := uEntry.ikAPk, ekAPk := ekAPk, spkId := bundle.spkId,
        opkId? := bundle.opkB?.map Prod.fst, pqspkId := bundle.pqspkId, kemCt := kemCt }
    let wireMsg : PreKeyMsg :=
      { hdr := hdr, ephAPk := ephAPk, pqRatchetMsg := pqRatchetMsg, aeadCt := aeadCt }
    let sessEntry := mkSendSessEntry P st sid bundle m0 m1 isFreshPeer ekASk ephASk
    let (sentOPK', sentNoOPK') :=
      match peerPrincipal?, bundle.opkB? with
      | some (_, pEntry), some (_, opkPk) =>
        ({ a0 := uEntry.ikAPk, b0 := pEntry.ikAPk, sb := bundle.spkB, ob := opkPk, a1 := ekAPk,
           pk1 := bundle.pqspkB, ct := kemCt, m := msgPlain, matched := false } :: st.sentOPKEvents,
         st.sentNoOPKEvents)
      | some (_, pEntry), none =>
        (st.sentOPKEvents,
         { a0 := uEntry.ikAPk, b0 := pEntry.ikAPk, sb := bundle.spkB, a1 := ekAPk,
           pk1 := bundle.pqspkB, ct := kemCt, m := msgPlain, matched := false } ::
           st.sentNoOPKEvents)
      | none, _ => (st.sentOPKEvents, st.sentNoOPKEvents)
    let initRec : _root_.SignalPqxdh.Security.InitKemRecord S :=
      { sid := sid, pqspkPk := bundle.pqspkB, kemCt := kemCt, kemSs := ss }
    let idealSessions' := if isIdealSend then buildSendIdealSession P sid bundle uEntry ekASk
      ephASk kemCt msgPlain drKey rk1 ck1_0 ck1_1 spqrSalt? pqRatchetMsg :: hst.idealSessions
      else hst.idealSessions
    let hst' : AuthHybridState S :=
      { hst with
        base := { st with
          sessions := sessEntry :: st.sessions, usedSendSessions := sid :: st.usedSendSessions,
          sentOPKEvents := sentOPK', sentNoOPKEvents := sentNoOPK',
          roCache := roCache', rootRoCache := rootRoCache' },
        initKemRecs := initRec :: hst.initKemRecs, idealSessions := idealSessions' }
    (if peerPrincipal?.isSome then .sendFreshResp wireMsg
     else .sendUnfreshResp drKey rk1 ck1_1 wireMsg, hst')

@[expose] def finishAuthHybridSendPost {S : Setup} (useRo : Bool) (P : Primitives) (sid : SessionId S)
    (bundle : PreKeyBundleInput) (m0 m1 : Bytes) (uEntry : PrincipalEntry)
    (ekASk ephASk spqrCoins ss kemCt : Bytes) (s : AuthAdvLatchedState S) (drKey : DRKey)
    (roCache' : List (Bytes × DRKey)) : ProbComp (AuthResponse × AuthAdvLatchedState S) := do
  let ((rk1, ck1_0), rootRoCache') ←
    evalRootKdfOrRo useRo P s.hyb.base.rootRoCache drKey.rootKey (P.x25519 ephASk bundle.spkB)
  let (resp, h') := finishAuthHybridSendPure P sid bundle m0 m1 uEntry
    ekASk ephASk spqrCoins ss kemCt s.hyb drKey roCache' rk1 ck1_0 rootRoCache'
  return (resp, withLatchedHyb s h')

@[expose] def runAuthHybridSendLatched (stage : AuthHybridStage) (S : Setup) (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (s : AuthAdvLatchedState S) : ProbComp (AuthResponse × AuthAdvLatchedState S) :=
  ((runAuthHybridSendKosk stage true S P sid u bundle m0 m1).run s.hyb) >>=
    fun p => pure (p.1, withLatchedHyb s p.2)

theorem runAuthHybridSendLatched_eq {S : Setup} (stage : AuthHybridStage)
    (P : Primitives) (sid : SessionId S) (u : Fin S.N_id)
    (bundle : PreKeyBundleInput) (m0 m1 : Bytes) (s : AuthAdvLatchedState S)
    (hAead : stage.idealFreshAead = false := by rfl) (hRk : stage.idealRk = false := by rfl)
    (hCk : stage.idealCk = false := by rfl) (hMk : stage.idealMsgKeys = false := by rfl) :
    runAuthHybridSendLatched stage S P sid u bundle m0 m1 s = (do
      let st := s.hyb.base
      if m0.length != m1.length then return (.noneResp, s)
      if st.usedSendSessions.contains sid then return (.noneResp, s)
      let some (_, uEntry) := st.principals.find? (fun (idx, _) => idx == u.val)
        | return (.noneResp, s)
      let peerPrincipal? := findHonestPrincipal P st.principals bundle.ikB
      let isFreshPeer : Bool :=
        match peerPrincipal? with | some (_, pEntry) => !pEntry.corrupted | none => false
      if !isFreshPeer && m0 != m1 then return (.noneResp, s)
      if !koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bundle then
        return (.noneResp, s)
      let ekASk ← sampleScalar32; let kemCoins ← sampleCoins32
      let ephASk ← sampleScalar32; let spqrCoins ← sampleCoins32
      let sigPkB := resolveSigPk P st.principals bundle.ikB
      if !(P.sigVerify sigPkB (encodeEC bundle.spkB) bundle.spkSig &&
           P.sigVerify sigPkB (encodeKEM bundle.pqspkB) bundle.pqspkSig) then
        return (.noneResp, s)
      let some (ss, kemCt) := P.kemEncaps bundle.pqspkB kemCoins | return (.noneResp, s)
      let (_, _, pqspkHon) :=
        checkBundleProvenanceExact P st.principals st.spkBundles st.opkEntries bundle
      let spkHonIdeal := checkBundleSpkHonIdeal P st.principals st.spkBundles bundle
      let isIdealSend : Bool := isFreshPeer || (peerPrincipal?.isSome && spkHonIdeal && pqspkHon)
      let dh1 := P.x25519 uEntry.secIKA0 bundle.spkB; let dh2 := P.x25519 ekASk bundle.ikB
      let dh3 := P.x25519 ekASk bundle.spkB
      let dh4? := bundle.opkB?.map (fun (_, opkPk) => P.x25519 ekASk opkPk)
      let secrets := buildSecrets dh1 dh2 dh3 dh4? ss
      let (drKey, roCache') ←
        evalAuthHybridSendDrKey stage true P st.roCache isIdealSend secrets
      finishAuthHybridSendPost true P sid bundle m0 m1 uEntry
        ekASk ephASk spqrCoins ss kemCt s drKey roCache') := by
  unfold runAuthHybridSendLatched runAuthHybridSendKosk evalAuthHybridSendDrKey
    finishAuthHybridSendPost finishAuthHybridSendPure buildSendIdealSession mkSendSessEntry
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  by_cases h1 : (m0.length != m1.length) = true
  · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind, withLatchedHyb_self]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (s.hyb.base.usedSendSessions.contains sid) = true
    · simp only [h2, ↓reduceIte, StateT.run_pure, pure_bind, withLatchedHyb_self]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      cases s.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
      | none => simp [StateT.run_pure]
      | some up =>
        rcases up with ⟨_, uEntry⟩; dsimp only; rw [hAead, hRk, hCk, hMk]
        simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        generalize findHonestPrincipal P s.hyb.base.principals bundle.ikB = peer?
        rcases peer? with _ | ⟨_, pEntry⟩ <;>
        · dsimp
          split
          · simp only [StateT.run_pure, pure_bind, withLatchedHyb_self]
          · by_cases h4 : (!koskBundleOk P s.hyb.base.principals s.hyb.base.spkBundles
                s.hyb.base.opkEntries s.hyb.base.advKeys bundle) = true
            · simp only [h4, ↓reduceIte, StateT.run_pure, pure_bind, withLatchedHyb_self]
            · simp only [h4, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
                StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind]
              congr 1; funext ekASk; congr 1; funext kemCoins
              congr 1; funext ephASk; congr 1; funext spqrCoins
              by_cases h5 : (!(P.sigVerify (resolveSigPk P s.hyb.base.principals bundle.ikB)
                  (encodeEC bundle.spkB) bundle.spkSig &&
                  P.sigVerify (resolveSigPk P s.hyb.base.principals bundle.ikB)
                  (encodeKEM bundle.pqspkB) bundle.pqspkSig)) = true
              · simp only [h5, ↓reduceIte, StateT.run_pure, pure_bind, withLatchedHyb_self]
              · simp only [h5, Bool.false_eq_true, ↓reduceIte]
                cases P.kemEncaps bundle.pqspkB kemCoins with
                | none => simp [StateT.run_pure]
                | some sc =>
                  rcases sc with ⟨ss, kemCt⟩; dsimp only
                  (try split) <;> (
                    simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self,
                      bind_assoc, pure_bind]
                    congr 1; funext dr; congr 1; funext ⟨⟨rk1, ck1_0⟩, rootRoCache'⟩
                    simp only [StateT.run_set, pure_bind]
                    cases P.spqrInitSend _ spqrCoins with
                    | none => simp [StateT.run_pure]
                    | some pqr =>
                      rcases pqr with ⟨_, spqrSalt?, pqRatchetMsg⟩
                      simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
                      try rfl)

private theorem finishAuthHybridSendPure_some_props {S : Setup} (P : Primitives)
    (sid : SessionId S) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (uEntry : PrincipalEntry) (ekASk ephASk spqrCoins ss kemCt : Bytes)
    (s3 : AuthAdvLatchedState S) (drKey : DRKey) (roCache3' : List (Bytes × DRKey))
    (rk1 ck1_0 : Bytes) (rootRoCache' : List ((Bytes × Bytes) × (Bytes × Bytes)))
    {pqrStA : Bytes} {spqrSalt? : Option Bytes} {pqRatchetMsg : Bytes}
    (hSpqr : P.spqrInitSend drKey.pqrKey spqrCoins = some (pqrStA, spqrSalt?, pqRatchetMsg)) :
    let peerPrincipal? := findHonestPrincipal P s3.hyb.base.principals bundle.ikB
    let isFreshPeer := match peerPrincipal? with | some (_, p) => !p.corrupted | none => false
    let msgPlain := if isFreshPeer then (if s3.hyb.base.secb then m1 else m0) else m0
    let isIdealSend := isFreshPeer || (peerPrincipal?.isSome &&
      checkBundleSpkHonIdeal P s3.hyb.base.principals s3.hyb.base.spkBundles bundle &&
      (checkBundleProvenanceExact P s3.hyb.base.principals s3.hyb.base.spkBundles
        s3.hyb.base.opkEntries bundle).2.2)
    let sessEntry := mkSendSessEntry P s3.hyb.base sid bundle m0 m1 isFreshPeer ekASk ephASk
    let s_new := buildSendIdealSession P sid bundle uEntry ekASk ephASk kemCt msgPlain
      drKey rk1 ck1_0 (P.chainKdfNext ck1_0) spqrSalt? pqRatchetMsg
    let initRec : _root_.SignalPqxdh.Security.InitKemRecord S :=
      { sid := sid, pqspkPk := bundle.pqspkB, kemCt := kemCt, kemSs := ss }
    let y3 := withLatchedHyb s3 (finishAuthHybridSendPure P sid bundle m0 m1 uEntry
      ekASk ephASk spqrCoins ss kemCt s3.hyb drKey roCache3' rk1 ck1_0 rootRoCache').2
    AuthHybridTraceSub s3.hyb y3.hyb ∧
    y3.adv.hyb.base.roCache = roCache3' ∧
    y3.hyb.idealSessions = (if isIdealSend then s_new :: s3.hyb.idealSessions else s3.hyb.idealSessions) ∧
    y3.hyb.base.sessions = sessEntry :: s3.hyb.base.sessions ∧
    y3.hyb.base.usedSendSessions = sid :: s3.hyb.base.usedSendSessions ∧
    y3.hyb.initKemRecs = initRec :: s3.hyb.initKemRecs ∧
    y3.hyb.base.principals = s3.hyb.base.principals ∧
    y3.hyb.base.spkBundles = s3.hyb.base.spkBundles ∧
    y3.adv.advRoLog = s3.adv.advRoLog ∧
    y3.adv.respRecs = s3.adv.respRecs := by
  unfold finishAuthHybridSendPure; rw [hSpqr]; dsimp only [withLatchedHyb, AuthAdvLatchedState.hyb]
  refine ⟨⟨⟨.refl _, .refl _, .refl _, .refl _, List.sublist_cons_self _ _⟩,
    List.sublist_cons_self _ _, .refl _, ?_⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  split_ifs <;> first | exact List.sublist_cons_self _ _ | exact .refl _

private theorem finishAuthHybridSendPure_agree {S : Setup} (P : Primitives)
    (sid : SessionId S) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (uEntry : PrincipalEntry) (ekASk ephASk spqrCoins ss kemCt : Bytes)
    {s35 s3 : AuthAdvLatchedState S} (hAg : AuthAdvLatchedAgreeOffRo s35 s3)
    (drKey : DRKey) (roCache35' roCache3' : List (Bytes × DRKey)) (rk1 ck1_0 : Bytes)
    (rootRoCache' : List ((Bytes × Bytes) × (Bytes × Bytes)))
    {pqrStA : Bytes} {spqrSalt? : Option Bytes} {pqRatchetMsg : Bytes}
    (hSpqr : P.spqrInitSend drKey.pqrKey spqrCoins = some (pqrStA, spqrSalt?, pqRatchetMsg)) :
    let r35 := finishAuthHybridSendPure P sid bundle m0 m1 uEntry
      ekASk ephASk spqrCoins ss kemCt s35.hyb drKey roCache35' rk1 ck1_0 rootRoCache'
    let r3 := finishAuthHybridSendPure P sid bundle m0 m1 uEntry
      ekASk ephASk spqrCoins ss kemCt s3.hyb drKey roCache3' rk1 ck1_0 rootRoCache'
    r35.1 = r3.1 ∧
    withLatchedHyb s35 r35.2 = withAuthAdvLatchedRoCache roCache35' (withLatchedHyb s3 r3.2) := by
  rw [hAg]; dsimp only [withAuthAdvLatchedRoCache, withAuthAdvRoCache,
    withAuthHybRoCache, withAuthBaseRoCache, AuthAdvLatchedState.hyb]
  unfold finishAuthHybridSendPure; rw [hSpqr]; exact ⟨rfl, rfl⟩

private theorem mem_support_bind_finishAuthHybridSendPost {S : Setup} (P : Primitives)
    (hw : WellFormedPrimitivesδ P) (maxRo : ℕ)
    (sid : SessionId S) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (uEntry : PrincipalEntry) (ekASk ephASk spqrCoins ss kemCt : Bytes) (s : AuthAdvLatchedState S)
    (mDr : ProbComp (DRKey × List (Bytes × DRKey))) {y : AuthResponse × AuthAdvLatchedState S}
    (hy : y ∈ support (mDr >>= fun (drKey, roCache') =>
      finishAuthHybridSendPost true P sid bundle m0 m1 uEntry
        ekASk ephASk spqrCoins ss kemCt s drKey roCache')) :
    let isFreshPeer : Bool :=
      match findHonestPrincipal P s.hyb.base.principals bundle.ikB with
      | some (_, pEntry) => !pEntry.corrupted | none => false
    let sessEntry := mkSendSessEntry P s.hyb.base sid bundle m0 m1 isFreshPeer ekASk ephASk
    badAuthFgDh3AnyMono P maxRo y.2.toFg =
      badAuthFgDh3AnyMono P maxRo (sendPostFgState s sid sessEntry) ∧
    latchRespEkCollSendStep P s y.2 false =
      latchRespEkCollAtSend P s.adv.respRecs sessEntry.ekASk ∧
    sessEntry ∈ y.2.hyb.base.sessions := by
  unfold finishAuthHybridSendPost at hy
  simp only [support_bind, Set.mem_iUnion, mem_support_pure_iff] at hy
  rcases hy with ⟨⟨drKey, roCache'⟩, _, ⟨⟨rk1, ck1_0⟩, rootRoCache'⟩, _, hyEq⟩
  rcases Option.isSome_iff_exists.mp (hw.spqrInitSend_some drKey.pqrKey spqrCoins) with
    ⟨⟨_, _, _⟩, hSpqr⟩
  unfold finishAuthHybridSendPure at hyEq; rw [hSpqr] at hyEq; dsimp only at hyEq; subst hyEq
  refine ⟨rfl, ?_, List.mem_cons_self⟩
  simp [latchRespEkCollSendStep, withLatchedHyb, AuthAdvLatchedState.hyb]

private theorem relProbUpToBad_finishAuthHybridSendPost_of_roCoupled {S : Setup} (P : Primitives)
    (hw : WellFormedPrimitivesδ P) (maxRo : ℕ)
    (sid : SessionId S) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (uEntry : PrincipalEntry) (ekASk ephASk spqrCoins ss kemCt : Bytes)
    (s35 s3 : AuthAdvLatchedState S) (hAg : AuthAdvLatchedAgreeOffRo s35 s3)
    (drKey : DRKey) (roCache35' roCache3' : List (Bytes × DRKey))
    (hRc : ∀ rk1 ck1_0 rootRoCache' pqrStA spqrSalt? pqRatchetMsg,
      P.spqrInitSend drKey.pqrKey spqrCoins = some (pqrStA, spqrSalt?, pqRatchetMsg) →
      let y3 := withLatchedHyb s3 (finishAuthHybridSendPure P sid bundle m0 m1 uEntry
        ekASk ephASk spqrCoins ss kemCt s3.hyb drKey roCache3' rk1 ck1_0 rootRoCache').2
      AuthRoCacheCoupled P (withAuthAdvLatchedRoCache roCache35' y3) y3) :
    RelProbUpToBad
      (fun y35 y3 =>
        (y35.1 = y3.1 ∧ AuthAdvLatchedAgreeOffRo y35.2 y3.2 ∧ AuthRoCacheCoupled P y35.2 y3.2) ∨
        (isAuthG3Abort P y35.2.hyb = true ∧ isAuthG3Abort P y3.2.hyb = true))
      (fun y3 => badAuthFgDh3AnyMono P maxRo y3.2.toFg || latchRespEkCollSendStep P s3 y3.2 false)
      (finishAuthHybridSendPost true P sid bundle m0 m1 uEntry
        ekASk ephASk spqrCoins ss kemCt s35 drKey roCache35')
      (finishAuthHybridSendPost true P sid bundle m0 m1 uEntry
        ekASk ephASk spqrCoins ss kemCt s3 drKey roCache3') := by
  have hRootEq : s35.hyb.base.rootRoCache = s3.hyb.base.rootRoCache := by rw [hAg]; rfl
  unfold finishAuthHybridSendPost; rw [hRootEq]
  refine RelProbUpToBad.bind_same _ (fun ⟨⟨rk1, ck1_0⟩, rootRoCache'⟩ => RelProbUpToBad.of_pure ?_)
  rcases Option.isSome_iff_exists.mp (hw.spqrInitSend_some drKey.pqrKey spqrCoins) with
    ⟨⟨pqrStA, spqrSalt?, pqRatchetMsg⟩, hSpqr⟩
  rcases finishAuthHybridSendPure_agree P sid bundle m0 m1 uEntry
    ekASk ephASk spqrCoins ss kemCt hAg drKey roCache35' roCache3' rk1 ck1_0 rootRoCache' hSpqr with
    ⟨hRespEq, hStEq⟩
  exact Or.inl ⟨hRespEq, hStEq ▸ .of_withAuthAdvLatchedRoCache _ _,
    hStEq ▸ hRc rk1 ck1_0 rootRoCache' pqrStA spqrSalt? pqRatchetMsg hSpqr⟩

private theorem slotIdx_ne_of_mem_sessions_cons {S : Setup} {P : Primitives}
    (s : AuthAdvLatchedState S) (hV : ValidAuthKeyStoresFull S P s.hyb.base)
    {sid : SessionId S} (hSend : IsSendSessionId S sid)
    (hNotUsed : s.hyb.base.usedSendSessions.contains sid = false)
    (sessEntry : AuthInitiatorEntry S) (hSid : sessEntry.sid = sid)
    {s_old : AuthInitiatorEntry S} (hsOld : s_old ∈ s.hyb.base.sessions) :
    initSessionSlotIdx s_old.sid ≠ initSessionSlotIdx sessEntry.sid := by
  have hNodup := nodup_sessions_initSessionSlotIdx
    (validAuthKeyStoresFull_sendPostFgState s hV hSend hNotUsed sessEntry hSid)
  unfold sendPostFgState at hNodup; dsimp only [List.map] at hNodup
  intro hEq; exact (List.nodup_cons.mp hNodup).1 (hEq ▸ List.mem_map_of_mem hsOld)

private theorem relProbUpToBad_evalSendDrKey_and_finish {S : Setup} (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (maxRo : ℕ)
    (sid : SessionId S) (u : Fin S.N_id) (hSender : sessionSenderIdx sid = u.val)
    (hSend : IsSendSessionId S sid) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (uEntry : PrincipalEntry) (ekASk kemCoins ephASk spqrCoins ss kemCt : Bytes)
    (hEkLen : ekASk.length = 32) (s35 s3 : AuthAdvLatchedState S)
    (hInv : AuthG3G3_5CoupledInv P s35 s3) (huMem : (u.val, uEntry) ∈ s3.hyb.base.principals)
    (hNotUsed : s3.hyb.base.usedSendSessions.contains sid = false)
    (hKosk : koskBundleOk P s3.hyb.base.principals s3.hyb.base.spkBundles
      s3.hyb.base.opkEntries s3.hyb.base.advKeys bundle = true)
    (hKem : P.kemEncaps bundle.pqspkB kemCoins = some (ss, kemCt))
    (hAbF : isAuthG3Abort P s3.hyb = false) (hLogLen : s3.adv.advRoLog.length ≤ maxRo)
    (hRespLen : s3.adv.respRecs.length ≤ S.N_sess_tot) :
    let peerPrincipal? := findHonestPrincipal P s3.hyb.base.principals bundle.ikB
    let isFreshPeer : Bool := match peerPrincipal? with | some (_, p) => !p.corrupted | none => false
    let pqspkHon :=
      (checkBundleProvenanceExact P s3.hyb.base.principals s3.hyb.base.spkBundles
        s3.hyb.base.opkEntries bundle).2.2
    let spkHonIdeal := checkBundleSpkHonIdeal P s3.hyb.base.principals s3.hyb.base.spkBundles bundle
    let isIdealSend : Bool := isFreshPeer || (peerPrincipal?.isSome && spkHonIdeal && pqspkHon)
    let secrets := buildSecrets (P.x25519 uEntry.secIKA0 bundle.spkB)
      (P.x25519 ekASk bundle.ikB) (P.x25519 ekASk bundle.spkB)
      (bundle.opkB?.map (fun (_, opkPk) => P.x25519 ekASk opkPk)) ss
    RelProbUpToBad
      (fun y35 y3 =>
        (y35.1 = y3.1 ∧ AuthAdvLatchedAgreeOffRo y35.2 y3.2 ∧ AuthRoCacheCoupled P y35.2 y3.2) ∨
        (isAuthG3Abort P y35.2.hyb = true ∧ isAuthG3Abort P y3.2.hyb = true))
      (fun y3 => badAuthFgDh3AnyMono P maxRo y3.2.toFg || latchRespEkCollSendStep P s3 y3.2 false)
      (evalAuthHybridSendDrKey .g3_5 true P s35.hyb.base.roCache isIdealSend secrets >>=
        fun (drKey, roCache') => finishAuthHybridSendPost true P sid bundle m0 m1 uEntry
          ekASk ephASk spqrCoins ss kemCt s35 drKey roCache')
      (evalAuthHybridSendDrKey .g3 true P s3.hyb.base.roCache isIdealSend secrets >>=
        fun (drKey, roCache') => finishAuthHybridSendPost true P sid bundle m0 m1 uEntry
          ekASk ephASk spqrCoins ss kemCt s3 drKey roCache') := by
  have hw := hP.toWellFormedPrimitivesδ; rcases hInv with ⟨hAg, hRun, hRc⟩
  intro peerPrincipal? isFreshPeer pqspkHon spkHonIdeal isIdealSend secrets
  let sessEntry := mkSendSessEntry P s3.hyb.base sid bundle m0 m1 isFreshPeer ekASk ephASk
  have hPostV := validAuthKeyStoresFull_sendPostFgState s3 hRun.1 hSend hNotUsed sessEntry rfl
  have hDh3Sec : FgGapDh.extractDh3 secrets = P.x25519 sessEntry.ekASk sessEntry.peerSpkPk :=
    extractDh3_buildSecrets (hw.x25519_len uEntry.secIKA0 bundle.spkB)
      (hw.x25519_len ekASk bundle.ikB) (hw.x25519_len ekASk bundle.spkB)
  by_cases hId : isIdealSend = true
  · cases hF3 : s3.adv.hyb.base.roCache.find? (fun (s, _) => s == secrets) with
    | none =>
      have hF35 : s35.adv.hyb.base.roCache.find? (fun (s, _) => s == secrets) = none := by
        cases hF : s35.adv.hyb.base.roCache.find? (fun (s, _) => s == secrets) with
        | none => rfl
        | some p => have hSome := hRc.1 secrets p hF; rw [hF3] at hSome; nomatch hSome
      have hEval35 : evalAuthHybridSendDrKey .g3_5 true P s35.hyb.base.roCache isIdealSend secrets =
          (sampleDRKey96 >>= fun dk => pure (dk, s35.hyb.base.roCache)) := by
        unfold evalAuthHybridSendDrKey AuthHybridStage.idealDrKey; simp [hId]
      have hEval3 : evalAuthHybridSendDrKey .g3 true P s3.hyb.base.roCache isIdealSend secrets =
          (sampleDRKey96 >>= fun dk => pure (dk, (secrets, dk) :: s3.hyb.base.roCache)) := by
        unfold evalAuthHybridSendDrKey AuthHybridStage.idealDrKey
        simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact evalHkdfOrRo_true_of_find_none P _ _ hF3
      rw [hEval35, hEval3, bind_assoc, bind_assoc]
      refine RelProbUpToBad.bind_same_support sampleDRKey96 (fun dk _ => ?_)
      simp only [pure_bind]
      refine relProbUpToBad_finishAuthHybridSendPost_of_roCoupled P hw maxRo sid bundle m0 m1
        uEntry ekASk ephASk spqrCoins ss kemCt s35 s3 hAg dk s35.hyb.base.roCache
        ((secrets, dk) :: s3.hyb.base.roCache) (fun rk1 ck1_0 rrc pqrStA spqrSalt? pqMsg hSpqr => ?_)
      intro y3
      rcases finishAuthHybridSendPure_some_props P sid bundle m0 m1 uEntry ekASk ephASk spqrCoins
        ss kemCt s3 dk ((secrets, dk) :: s3.hyb.base.roCache) rk1 ck1_0 rrc hSpqr with
        ⟨hSub, hRo3, hId3, hSessEq, hUsedEq, hInitEq, hPrinEq, hSpkEq, hLogEq, hRespEq⟩
      have hPeerKeys := koskBundleOk_imp_validPeerKeys P s3.hyb.base hRun.1.1 bundle hKosk
      let s_new := buildSendIdealSession P sid bundle uEntry ekASk ephASk kemCt
        (if isFreshPeer then (if s3.hyb.base.secb then m1 else m0) else m0)
        dk rk1 ck1_0 (P.chainKdfNext ck1_0) spqrSalt? pqMsg
      let initRec : _root_.SignalPqxdh.Security.InitKemRecord S :=
        { sid := sid, pqspkPk := bundle.pqspkB, kemCt := kemCt, kemSs := ss }
      have hViNew : ValidIdealAuthSession S P y3.hyb s_new sessEntry u.val uEntry kemCoins ss initRec :=
        ⟨hSessEq ▸ List.mem_cons_self, rfl, hEkLen, rfl, rfl, rfl, rfl, rfl,
         hPrinEq ▸ huMem, hSender, rfl, hKem, hInitEq ▸ List.mem_cons_self, rfl, rfl, rfl,
         hPeerKeys.1, hPeerKeys.2.1, hPeerKeys.2.2⟩
      have hVhNew : ValidIdealSessionHonesty S P y3.hyb s_new sessEntry := by
        refine ⟨?_, fun hSpk => hSpkEq ▸ exists_spkBundle_of_checkBundleProvenanceExact_fst P _ _ _ bundle hSpk,
          fun hPq => hPrinEq ▸ hSpkEq ▸ exists_pqspkBundle_of_checkBundleProvenanceExact_thd P _ _ _ bundle hPq⟩
        rcases Bool.or_eq_true_iff.mp hId with hFr | hSpkPq
        · exact Or.inl hFr
        · rcases Bool.and_eq_true_iff.mp hSpkPq with ⟨hSpk0, hPq⟩
          exact Or.inr ⟨hSpkEq ▸ exists_spkBundle_of_checkBundleSpkHonIdeal P _ _ bundle
            (Bool.and_eq_true_iff.mp hSpk0).2, hPq⟩
      have hSecNew : secrets = idealSessionSecrets P uEntry sessEntry.ekASk ss s_new := by
        unfold secrets idealSessionSecrets s_new buildSendIdealSession sessEntry mkSendSessEntry
        cases bundle.opkB? <;> rfl
      exact authRoCacheCoupled_finishSend_ideal P hRc hF35 hF3 hSub hRo3
        (by rw [hId3]; change (if isIdealSend then _ else _) = _; simp only [hId, ↓reduceIte]; rfl)
        hLogEq hRespEq (fun _ hx => hUsedEq ▸ List.mem_cons_of_mem _ hx)
        hViNew hVhNew hSecNew ⟨hSessEq ▸ List.mem_cons_self, hUsedEq ▸ List.mem_cons_self, hSend, hDh3Sec⟩
    | some p =>
      by_cases hSpkAny : (spkHonIdeal || sessEntry.spkHonest) = true
      · have hSpkWitness : ∃ k_s j_s b_s,
            ((k_s, j_s), b_s) ∈ s3.hyb.base.spkBundles ∧ P.pow8 sessEntry.peerSpkPk = P.pow8 b_s.spkPk :=
          (Bool.or_eq_true_iff.mp hSpkAny).elim
            (exists_spkBundle_of_checkBundleSpkHonIdeal P _ _ bundle)
            (exists_spkBundle_of_checkBundleProvenanceExact_fst P _ _ _ bundle)
        rcases hSpkWitness with ⟨k_s, j_s, b_s, hbMem, hPowSpk⟩
        have hBadPost : badAuthFgDh3AnyMono P maxRo (sendPostFgState s3 sid sessEntry) = true ∨
            latchRespEkCollAtSend P s3.adv.respRecs sessEntry.ekASk = true := by
          rcases hRc.2.2.1 secrets p hF3 with ⟨_, hInLog | ⟨s_old, hsOld, _, _, hDh3Old⟩ |
            ⟨k_r, j_r, bEntry_r, r_rec, hbMemR, hrMem, hrKey, hrLen, hDh3R⟩⟩
          · exact Or.inl (badAuthFgAnyLatched_true_of_advRoLog_dh3 P hP maxRo _ hPostV List.mem_cons_self
              hbMem hPowSpk (by change secrets ∈ s3.adv.advRoLog.take maxRo; rwa [List.take_of_length_le hLogLen]) hDh3Sec)
          · exact Or.inl (badAuthFgAnyLatched_true_of_session_dh3 P hP maxRo _ hPostV List.mem_cons_self
              hbMem hPowSpk (List.mem_cons_of_mem _ hsOld)
              (slotIdx_ne_of_mem_sessions_cons s3 hRun.1 hSend hNotUsed sessEntry rfl hsOld)
              (hDh3Old.symm.trans hDh3Sec))
          · exact idealSend_respOrigin_imp_badDh3_or_respEkColl P hP maxRo _ hPostV List.mem_cons_self
              hbMem hPowSpk hbMemR (by change r_rec ∈ s3.adv.respRecs.take S.N_sess_tot; rwa [List.take_of_length_le hRespLen])
              hrKey hrLen (hDh3R.symm.trans hDh3Sec)
        refine RelProbUpToBad.bad6 _ _ (fun y3 hy3 => ?_)
        rcases mem_support_bind_finishAuthHybridSendPost P hw maxRo sid bundle m0 m1
          uEntry ekASk ephASk spqrCoins ss kemCt s3 _ hy3 with ⟨hBadEq, hCollEq, _⟩
        rw [Bool.or_eq_true_iff, hBadEq, hCollEq]; exact hBadPost
      · rw [Bool.not_eq_true, Bool.or_eq_false_iff] at hSpkAny
        rcases hSpkAny with ⟨hSpkIdF, hSpkExF⟩
        have hFreshTrue : sessEntry.fresh = true := by
          change isFreshPeer = true
          rcases Bool.or_eq_true_iff.mp hId with hFr | hSpkPq
          · exact hFr
          · rw [hSpkIdF, Bool.and_false, Bool.false_and] at hSpkPq; nomatch hSpkPq
        have hAbOfMem : ∀ (h : AuthHybridState S), sessEntry ∈ h.base.sessions → isAuthG3Abort P h = true := by
          intro h hMem; unfold isAuthG3Abort; simp only [Bool.or_eq_true]
          exact Or.inl (Or.inl (Or.inr (List.any_eq_true.mpr ⟨sessEntry, hMem, by simp [hFreshTrue, hSpkExF]⟩)))
        refine RelProbUpToBad.of_support_prod _ _ (fun y35 hy35 y3 hy3 => Or.inr ⟨?_, ?_⟩)
        · rcases mem_support_bind_finishAuthHybridSendPost P hw maxRo sid bundle m0 m1
            uEntry ekASk ephASk spqrCoins ss kemCt s35 _ hy35 with ⟨_, _, hMem35⟩
          have hSessEq : mkSendSessEntry P s35.hyb.base sid bundle m0 m1
              (match findHonestPrincipal P s35.hyb.base.principals bundle.ikB with
               | some (_, pEntry) => !pEntry.corrupted | none => false) ekASk ephASk = sessEntry := by
            rw [hAg]; rfl
          exact hAbOfMem _ (hSessEq ▸ hMem35)
        · exact hAbOfMem _ (mem_support_bind_finishAuthHybridSendPost P hw maxRo sid bundle m0 m1
            uEntry ekASk ephASk spqrCoins ss kemCt s3 _ hy3).2.2
  · rw [Bool.not_eq_true] at hId
    simp only [evalAuthHybridSendDrKey, hId, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    cases hF35 : s35.adv.hyb.base.roCache.find? (fun (s, _) => s == secrets) with
    | some p =>
      have hF3 := hRc.1 secrets p hF35; rcases p with ⟨sec0, dk0⟩
      rw [evalHkdfOrRo_true_of_find_some P s35.hyb.base.roCache secrets sec0 dk0 hF35,
          evalHkdfOrRo_true_of_find_some P s3.hyb.base.roCache secrets sec0 dk0 hF3,
          pure_bind, pure_bind]
      refine relProbUpToBad_finishAuthHybridSendPost_of_roCoupled P hw maxRo sid bundle m0 m1
        uEntry ekASk ephASk spqrCoins ss kemCt s35 s3 hAg dk0 s35.hyb.base.roCache s3.hyb.base.roCache
        (fun rk1 ck1_0 rrc _ _ _ hSpqr => ?_)
      rcases finishAuthHybridSendPure_some_props P sid bundle m0 m1 uEntry ekASk ephASk spqrCoins
        ss kemCt s3 dk0 s3.hyb.base.roCache rk1 ck1_0 rrc hSpqr with
        ⟨hSub, hRo3, hId3, _, hUsedEq, _, _, _, hLogEq, hRespEq⟩
      exact authRoCacheCoupled_of_traceSub_eq_roCache P hRc hSub hRo3
        (by rw [hId3]; change (if isIdealSend then _ else _) = _; simp [hId])
        (fun _ hx => hLogEq ▸ hx) (fun _ hx => hUsedEq ▸ List.mem_cons_of_mem _ hx)
        (fun _ hx => hRespEq ▸ hx)
    | none =>
      cases hF3 : s3.adv.hyb.base.roCache.find? (fun (s, _) => s == secrets) with
      | none =>
        rw [evalHkdfOrRo_true_of_find_none P s35.hyb.base.roCache secrets hF35,
            evalHkdfOrRo_true_of_find_none P s3.hyb.base.roCache secrets hF3,
            bind_assoc, bind_assoc]
        refine RelProbUpToBad.bind_same_support sampleDRKey96 (fun dk _ => ?_)
        simp only [pure_bind]
        refine relProbUpToBad_finishAuthHybridSendPost_of_roCoupled P hw maxRo sid bundle m0 m1
          uEntry ekASk ephASk spqrCoins ss kemCt s35 s3 hAg dk
          ((secrets, dk) :: s35.hyb.base.roCache) ((secrets, dk) :: s3.hyb.base.roCache)
          (fun rk1 ck1_0 rrc _ _ _ hSpqr => ?_)
        rcases finishAuthHybridSendPure_some_props P sid bundle m0 m1 uEntry ekASk ephASk spqrCoins
          ss kemCt s3 dk ((secrets, dk) :: s3.hyb.base.roCache) rk1 ck1_0 rrc hSpqr with
          ⟨hSub, hRo3, hId3, hSessEq, hUsedEq, _, _, _, hLogEq, hRespEq⟩
        exact authRoCacheCoupled_of_traceSub_cons_both P hRc hF3 hSub hRo3
          (by rw [hId3]; change (if isIdealSend then _ else _) = _; simp [hId])
          (fun _ hx => hLogEq ▸ hx) (fun _ hx => hUsedEq ▸ List.mem_cons_of_mem _ hx)
          (fun _ hx => hRespEq ▸ hx)
          (Or.inr (Or.inl ⟨sessEntry, hSessEq ▸ List.mem_cons_self, hUsedEq ▸ List.mem_cons_self, hSend, hDh3Sec⟩))
      | some p =>
        rcases hRc.2.2.2 secrets p hF35 hF3 with
          ⟨s_id, _, sessEntry_id, u_id, uEntry_id, kc_id, ss_id, ir_id, hViId, hVhId, hSecId, _⟩
        have hNoBadSig : hasBadSigAuth s3.hyb = false := by
          unfold isAuthG3Abort at hAbF; simp only [Bool.or_eq_false_iff] at hAbF; exact hAbF.1.1.2
        rcases validIdealSessionHonesty_imp_spk_and_pqspk_of_hasBadSigAuth_false
            P s3.hyb hNoBadSig hViId.1 hVhId with ⟨⟨k_s, j_s, b_s, hbMemId, hPowSpkId⟩, _⟩
        have hBadPost : badAuthFgDh3AnyMono P maxRo (sendPostFgState s3 sid sessEntry) = true :=
          badAuthFgAnyLatched_true_of_session_dh3 P hP maxRo _ hPostV
            (List.mem_cons_of_mem _ hViId.1) hbMemId (by rw [hViId.2.2.2.2.2.1, hPowSpkId])
            List.mem_cons_self
            (slotIdx_ne_of_mem_sessions_cons s3 hRun.1 hSend hNotUsed sessEntry rfl hViId.1).symm
            (by rw [← hDh3Sec, hSecId, hViId.2.2.2.2.2.1, extractDh3_idealSessionSecrets P hw])
        refine RelProbUpToBad.bad6 _ _ (fun y3 hy3 => ?_)
        rw [Bool.or_eq_true_iff, (mem_support_bind_finishAuthHybridSendPost P hw maxRo sid bundle m0 m1
          uEntry ekASk ephASk spqrCoins ss kemCt s3 _ hy3).1]
        exact Or.inl hBadPost

theorem relProbUpToBad_runAuthHybridSendKosk_latched {S : Setup} (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (maxRo : ℕ)
    (sid : SessionId S) (u : Fin S.N_id) (hSender : sessionSenderIdx sid = u.val)
    (hSend : IsSendSessionId S sid) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (s35 s3 : AuthAdvLatchedState S) (hInv : AuthG3G3_5CoupledInv P s35 s3)
    (hAbF : isAuthG3Abort P s3.hyb = false) (hLogLen : s3.adv.advRoLog.length ≤ maxRo)
    (hRespLen : s3.adv.respRecs.length ≤ S.N_sess_tot) :
    RelProbUpToBad (fun y35 y3 =>
        (y35.1 = y3.1 ∧ AuthAdvLatchedAgreeOffRo y35.2 y3.2 ∧ AuthRoCacheCoupled P y35.2 y3.2) ∨
        (isAuthG3Abort P y35.2.hyb = true ∧ isAuthG3Abort P y3.2.hyb = true))
      (fun y3 => badAuthFgDh3AnyMono P maxRo y3.2.toFg || latchRespEkCollSendStep P s3 y3.2 false)
      (runAuthHybridSendLatched .g3_5 S P sid u bundle m0 m1 s35)
      (runAuthHybridSendLatched .g3 S P sid u bundle m0 m1 s3) := by
  have hAg := hInv.1; have hRc := hInv.2.2
  have hPure : RelProbUpToBad (fun y35 y3 : AuthResponse × AuthAdvLatchedState S =>
        (y35.1 = y3.1 ∧ AuthAdvLatchedAgreeOffRo y35.2 y3.2 ∧ AuthRoCacheCoupled P y35.2 y3.2) ∨
        (isAuthG3Abort P y35.2.hyb = true ∧ isAuthG3Abort P y3.2.hyb = true))
      (fun y3 => badAuthFgDh3AnyMono P maxRo y3.2.toFg || latchRespEkCollSendStep P s3 y3.2 false)
      (pure (.noneResp, s35)) (pure (.noneResp, s3)) :=
    RelProbUpToBad.of_pure (Or.inl ⟨rfl, hAg, hRc⟩)
  rw [runAuthHybridSendLatched_eq .g3_5 P sid u bundle m0 m1 s35,
      runAuthHybridSendLatched_eq .g3 P sid u bundle m0 m1 s3]
  have hFlds : s35.hyb.base.usedSendSessions = s3.hyb.base.usedSendSessions ∧
      s35.hyb.base.principals = s3.hyb.base.principals ∧
      s35.hyb.base.spkBundles = s3.hyb.base.spkBundles ∧
      s35.hyb.base.opkEntries = s3.hyb.base.opkEntries ∧
      s35.hyb.base.advKeys = s3.hyb.base.advKeys := by
    rw [hAg]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  dsimp only; rw [hFlds.1, hFlds.2.1, hFlds.2.2.1, hFlds.2.2.2.1, hFlds.2.2.2.2]
  by_cases h1 : (m0.length != m1.length) = true
  · simp only [h1, ↓reduceIte]; exact hPure
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : s3.hyb.base.usedSendSessions.contains sid = true
    · simp only [h2, ↓reduceIte]; exact hPure
    · rw [Bool.not_eq_true] at h2; simp only [h2, Bool.false_eq_true, ↓reduceIte]
      cases hF : s3.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
      | none => exact hPure
      | some ue =>
        rcases ue with ⟨uIdx, uEntry⟩; dsimp only
        have huMem0 := List.mem_of_find?_eq_some hF
        cases beq_iff_eq.mp (List.find?_some (p := fun (x : Nat × PrincipalEntry) => x.1 == u.val) hF)
        by_cases h3 : (!(match findHonestPrincipal P s3.hyb.base.principals bundle.ikB with
            | some (_, pEntry) => !pEntry.corrupted | none => false) && m0 != m1) = true
        · simp only [h3, ↓reduceIte]; exact hPure
        · simp only [h3, Bool.false_eq_true, ↓reduceIte]
          by_cases h4 : (!koskBundleOk P s3.hyb.base.principals s3.hyb.base.spkBundles
              s3.hyb.base.opkEntries s3.hyb.base.advKeys bundle) = true
          · simp only [h4, ↓reduceIte]; exact hPure
          · simp only [h4, Bool.false_eq_true, ↓reduceIte]
            have hKosk : koskBundleOk P s3.hyb.base.principals s3.hyb.base.spkBundles
                s3.hyb.base.opkEntries s3.hyb.base.advKeys bundle = true := by revert h4; simp
            refine RelProbUpToBad.bind_same_support sampleScalar32 (fun ekASk hek =>
              RelProbUpToBad.bind_same sampleCoins32 (fun kemCoins =>
              RelProbUpToBad.bind_same sampleScalar32 (fun ephASk =>
              RelProbUpToBad.bind_same sampleCoins32 (fun spqrCoins => ?_))))
            by_cases h5 : (!(P.sigVerify (resolveSigPk P s3.hyb.base.principals bundle.ikB)
                (encodeEC bundle.spkB) bundle.spkSig &&
                P.sigVerify (resolveSigPk P s3.hyb.base.principals bundle.ikB)
                (encodeKEM bundle.pqspkB) bundle.pqspkSig)) = true
            · simp only [h5, ↓reduceIte]; exact hPure
            · simp only [h5, Bool.false_eq_true, ↓reduceIte]
              cases hKem : P.kemEncaps bundle.pqspkB kemCoins with
              | none => exact hPure
              | some sc =>
                rcases sc with ⟨ss, kemCt⟩
                exact relProbUpToBad_evalSendDrKey_and_finish P hP maxRo sid u hSender hSend
                  bundle m0 m1 uEntry ekASk kemCoins ephASk spqrCoins ss kemCt
                  (length_of_mem_support_sampleScalar32 hek) s35 s3 hInv huMem0
                  h2 hKosk hKem hAbF hLogLen hRespLen

/-! ## Responder-EK collision bound on `runAuthHybridSendLatched` -/

theorem evalDist_sampleScalar32_latchRespEkCollAtSend_le_of_length_le (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (respRecs : List AuthRespRecord) (maxRecv : ℕ)
    (hLen : respRecs.length ≤ maxRecv) :
    𝒟[sampleScalar32 >>= fun ekASk => pure (latchRespEkCollAtSend P respRecs ekASk)] {true} ≤
      (maxRecv : ℝ≥0∞) * ENNReal.ofReal Pfixed_pk_ec := by
  have hBase : ∀ rs : List AuthRespRecord,
      𝒟[sampleScalar32 >>= fun ekASk => pure (latchRespEkCollAtSend P rs ekASk)] {true} ≤
        (rs.length : ℝ≥0∞) * ENNReal.ofReal Pfixed_pk_ec := by
    intro rs; induction rs with
    | nil => simp [latchRespEkCollAtSend]
    | cons r rs ih =>
      have hOr := evalDist_bind_or_le_add sampleScalar32
        (fun ekASk => P.pow8 (P.x25519Base ekASk) == P.pow8 r.ekAPk)
        (latchRespEkCollAtSend P rs)
      have h1 : 𝒟[sampleScalar32 >>= fun ekASk =>
            pure (P.pow8 (P.x25519Base ekASk) == P.pow8 r.ekAPk)] {true} ≤
          ENNReal.ofReal Pfixed_pk_ec := by
        rw [evalDist_bind_true_eq_probExpect]; exact probExpect_sampleScalar32_ec_coll_le P hP r.ekAPk
      calc 𝒟[sampleScalar32 >>= fun ekASk => pure (latchRespEkCollAtSend P (r :: rs) ekASk)] {true}
          ≤ _ := hOr
        _ ≤ ENNReal.ofReal Pfixed_pk_ec + (rs.length : ℝ≥0∞) * ENNReal.ofReal Pfixed_pk_ec :=
            add_le_add h1 ih
        _ = ((r :: rs).length : ℝ≥0∞) * ENNReal.ofReal Pfixed_pk_ec := by
            simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; ring
  exact le_trans (hBase respRecs) (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hLen) zero_le)

theorem evalDist_runAuthHybridSendLatched_latchRespEkCollSendStep_le {S : Setup}
    (stage : AuthHybridStage) (P : Primitives) (sid : SessionId S) (u : Fin S.N_id)
    (bundle : PreKeyBundleInput) (m0 m1 : Bytes) (s : AuthAdvLatchedState S)
    (hAead : stage.idealFreshAead = false := by rfl) (hRk : stage.idealRk = false := by rfl)
    (hCk : stage.idealCk = false := by rfl) (hMk : stage.idealMsgKeys = false := by rfl) :
    𝒟[runAuthHybridSendLatched stage S P sid u bundle m0 m1 s >>=
        fun p => pure (latchRespEkCollSendStep P s p.2 false)] {true} ≤
      𝒟[sampleScalar32 >>= fun ekASk => pure (latchRespEkCollAtSend P s.adv.respRecs ekASk)] {true} := by
  have hRet : 𝒟[(pure (.noneResp, s) : ProbComp (AuthResponse × AuthAdvLatchedState S)) >>=
      fun p => pure (latchRespEkCollSendStep P s p.2 false)] {true} ≤
      𝒟[sampleScalar32 >>= fun ekASk => pure (latchRespEkCollAtSend P s.adv.respRecs ekASk)] {true} := by
    rw [evalDist_bind_pure_eq_zero_of_support_false]; · exact zero_le
    intro p hp; rw [mem_support_pure_iff] at hp; subst hp; exact latchRespEkCollSendStep_self P s
  rw [runAuthHybridSendLatched_eq stage P sid u bundle m0 m1 s hAead hRk hCk hMk]; dsimp only
  by_cases h1 : (m0.length != m1.length) = true
  · simp only [h1, ↓reduceIte]; exact hRet
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (s.hyb.base.usedSendSessions.contains sid) = true
    · simp only [h2, ↓reduceIte]; exact hRet
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      cases s.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
      | none => exact hRet
      | some up =>
        rcases up with ⟨_, uEntry⟩; dsimp only
        by_cases h3 : (!(match findHonestPrincipal P s.hyb.base.principals bundle.ikB with
            | some (_, pEntry) => !pEntry.corrupted | none => false) && m0 != m1) = true
        · simp only [h3, ↓reduceIte]; exact hRet
        · simp only [h3, Bool.false_eq_true, ↓reduceIte]
          by_cases h4 : (!koskBundleOk P s.hyb.base.principals s.hyb.base.spkBundles
              s.hyb.base.opkEntries s.hyb.base.advKeys bundle) = true
          · simp only [h4, ↓reduceIte]; exact hRet
          · simp only [h4, Bool.false_eq_true, ↓reduceIte]
            refine evalDist_sampleScalar32_bind_le_of_support_imp _ _ _ (fun ekASk _ p hp hLatch => ?_)
            simp only [MonadAttach.mem_support_bind] at hp
            rcases hp with ⟨kemCoins, _, ephASk, _, spqrCoins, _, hp'⟩
            by_cases h5 : (!(P.sigVerify (resolveSigPk P s.hyb.base.principals bundle.ikB)
                (encodeEC bundle.spkB) bundle.spkSig &&
                P.sigVerify (resolveSigPk P s.hyb.base.principals bundle.ikB)
                (encodeKEM bundle.pqspkB) bundle.pqspkSig)) = true
            · simp only [h5, ↓reduceIte, mem_support_pure_iff] at hp'; subst hp'
              rw [latchRespEkCollSendStep_self] at hLatch; nomatch hLatch
            · simp only [h5, Bool.false_eq_true, ↓reduceIte] at hp'
              cases hKem : P.kemEncaps bundle.pqspkB kemCoins with
              | none =>
                simp only [hKem, mem_support_pure_iff] at hp'; subst hp'
                rw [latchRespEkCollSendStep_self] at hLatch; nomatch hLatch
              | some sc =>
                rcases sc with ⟨ss, kemCt⟩; simp only [hKem, MonadAttach.mem_support_bind] at hp'
                rcases hp' with ⟨⟨drKey, roCache'⟩, _, hpPost⟩
                unfold finishAuthHybridSendPost at hpPost
                simp only [MonadAttach.mem_support_bind, mem_support_pure_iff] at hpPost
                rcases hpPost with ⟨⟨⟨rk1, ck1_0⟩, rootRoCache'⟩, _, rfl⟩
                unfold finishAuthHybridSendPure at hLatch
                cases hSpqr : P.spqrInitSend drKey.pqrKey spqrCoins with
                | none =>
                  rw [hSpqr] at hLatch; unfold latchRespEkCollSendStep at hLatch
                  dsimp only [withLatchedHyb, AuthAdvLatchedState.hyb] at hLatch
                  cases hS : s.adv.hyb.base.sessions <;> simp [hS] at hLatch
                | some pqr =>
                  rcases pqr with ⟨_, _, _⟩; rw [hSpqr] at hLatch
                  unfold latchRespEkCollSendStep mkSendSessEntry at hLatch
                  dsimp only [withLatchedHyb, AuthAdvLatchedState.hyb] at hLatch; simpa using hLatch

/-! ## Unified OPK/NoOPK receiver parsing, finishing, and schedule coupling -/

/-- Selector distinguishing `.recvOPK` (`.inl o`) and `.recvNoOPK` (`.inr l`). -/
abbrev AuthRecvArm (S : Setup) := Fin S.N_opk ⊕ Fin S.N_no_opk

@[expose] def AuthRecvArm.toQuery {S : Setup} (k : Fin S.N_id) (j : Fin S.N_recv)
    (arm : AuthRecvArm S) (msg : PreKeyMsg) : AuthQuery S :=
  match arm with
  | .inl o => .recvOPK k j o msg
  | .inr l => .recvNoOPK k j l msg

@[expose] def AuthRecvArm.opkId? {S : Setup} : AuthRecvArm S → Option KeyId
  | .inl o => some (UInt32.ofNat o.val)
  | .inr _ => none

/-- Unified pure pre-schedule validation for `.recvOPK` and `.recvNoOPK`. -/
@[expose] def parseAuthRecvPre {S : Setup} (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (arm : AuthRecvArm S) (msg : PreKeyMsg) (st : AuthState S) :
    Option (PrincipalEntry × SpkBundleEntry × Option OpkEntry ×
      List (Nat × KeyId × KeyId × Bytes) × Bytes) :=
  let used := match arm with
    | .inl o => st.usedRecvOPK.contains (k.val, j.val, o.val)
    | .inr l => st.usedRecvNoOPK.contains (k.val, j.val, l.val)
  if true && st.hasWonAuth then none
  else if !(msg.hdr.spkId == UInt32.ofNat j.val && msg.hdr.pqspkId == UInt32.ofNat j.val &&
       msg.hdr.opkId? == arm.opkId? && msg.hdr.ikAPk.length == 32 &&
       msg.hdr.ekAPk.length == 32 && msg.ephAPk.length == 32) then none
  else if used then none
  else if !koskSenderOk P st.principals st.advKeys msg.hdr.ikAPk then none
  else
    let (replayOk, usedTriples') :=
      checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys k.val msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk
    if !replayOk || !P.isCanonical msg.hdr.ekAPk || !P.isCanonical msg.ephAPk then none
    else match st.principals.find? (fun (idx, _) => idx == k.val),
               st.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
    | some (_, kEntry), some (_, bEntry) =>
      let opkStep : Option (Option OpkEntry) := match arm with
        | .inl o => match st.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
          | some (_, oEntry) => if oEntry.consumed then none else some (some oEntry)
          | none => none
        | .inr _ => some none
      match opkStep with
      | none => none
      | some oEntry? =>
        match P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt with
        | none => none
        | some ss => some (kEntry, bEntry, oEntry?, usedTriples', ss)
    | _, _ => none

@[simp]
theorem parseAuthRecvPre_withAuthBaseRoCache {S : Setup} (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (arm : AuthRecvArm S) (msg : PreKeyMsg)
    (c : List (Bytes × DRKey)) (st : AuthState S) :
    parseAuthRecvPre P k j arm msg (withAuthBaseRoCache c st) = parseAuthRecvPre P k j arm msg st := rfl

@[expose] def wrapAuthAdvLatchedRecv {S : Setup} (k : Fin S.N_id) (j : Fin S.N_recv)
    (msg : PreKeyMsg) (s : AuthAdvLatchedState S) (p : AuthResponse × AuthHybridState S) :
    AuthResponse × AuthAdvLatchedState S :=
  let rRec : AuthRespRecord :=
    { bKey := (k.val, j.val), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk }
  let respRecs' :=
    if msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32 then rRec :: s.adv.respRecs else s.adv.respRecs
  (p.1, { s with adv := { s.adv with hyb := p.2, respRecs := respRecs' } })

@[expose] def finishLatchedRecv {S : Setup} (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (arm : AuthRecvArm S)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (oEntry? : Option OpkEntry)
    (usedTriples' : List (Nat × KeyId × KeyId × Bytes)) (msg : PreKeyMsg)
    (s : AuthAdvLatchedState S) (hstDec : AuthHybridState S) (schedRes : AuthRecvScheduleRes) :
    AuthResponse × AuthAdvLatchedState S :=
  wrapAuthAdvLatchedRecv k j msg s <|
    match arm, oEntry? with
    | .inl o, some oEntry =>
        finishAuthHybridRecvOPKM5 true P k j o kEntry bEntry oEntry usedTriples' msg hstDec schedRes
    | .inr l, _ =>
        finishAuthHybridRecvNoOPKM5 true P k j l kEntry bEntry usedTriples' msg hstDec schedRes
    | .inl _, none => (.noneResp, hstDec)

theorem finishLatchedRecv_withAuthAdvLatchedRoCache_none {S : Setup} (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (arm : AuthRecvArm S)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (oEntry? : Option OpkEntry)
    (usedTriples' : List (Nat × KeyId × KeyId × Bytes)) (msg : PreKeyMsg)
    (c c35' c3' : List (Bytes × DRKey)) (s : AuthAdvLatchedState S) (hstDec : AuthHybridState S)
    (rootRoCache' : List ((Bytes × Bytes) × (Bytes × Bytes)))
    (hArm : arm.isLeft → oEntry?.isSome) :
    finishLatchedRecv P k j arm kEntry bEntry oEntry? usedTriples' msg
        (withAuthAdvLatchedRoCache c s) (withAuthHybRoCache c hstDec) (none, c35', rootRoCache') =
      Prod.map id (withAuthAdvLatchedRoCache c35')
        (finishLatchedRecv P k j arm kEntry bEntry oEntry? usedTriples' msg s hstDec
          (none, c3', rootRoCache')) := by
  cases arm <;> cases oEntry?
  · simp at hArm
  · rfl
  · rfl
  · rfl

theorem finishLatchedRecv_withAuthAdvLatchedRoCache_some {S : Setup} (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (arm : AuthRecvArm S)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (oEntry? : Option OpkEntry)
    (usedTriples' : List (Nat × KeyId × KeyId × Bytes)) (msg : PreKeyMsg)
    (c c35' c3' : List (Bytes × DRKey)) (s : AuthAdvLatchedState S) (hstDec : AuthHybridState S)
    (dk : DRKey) (rk1 ck1_1 pt : Bytes) (rootRoCache' : List ((Bytes × Bytes) × (Bytes × Bytes)))
    (hArm : arm.isLeft → oEntry?.isSome) :
    finishLatchedRecv P k j arm kEntry bEntry oEntry? usedTriples' msg
        (withAuthAdvLatchedRoCache c s) (withAuthHybRoCache c hstDec)
        (some (dk, rk1, ck1_1, pt), c35', rootRoCache') =
      Prod.map id (withAuthAdvLatchedRoCache c35')
        (finishLatchedRecv P k j arm kEntry bEntry oEntry? usedTriples' msg s hstDec
          (some (dk, rk1, ck1_1, pt), c3', rootRoCache')) := by
  cases arm with
  | inl o =>
    cases oEntry? with
    | none => simp at hArm
    | some oEntry =>
      unfold finishLatchedRecv finishAuthHybridRecvOPKM5 wrapAuthAdvLatchedRecv
        withAuthAdvLatchedRoCache withAuthAdvRoCache withAuthHybRoCache withAuthBaseRoCache
      dsimp only
      rcases findHonestPrincipal P hstDec.base.principals msg.hdr.ikAPk with _ | ⟨_, se⟩
      · rfl
      · dsimp only; cases !se.corrupted <;> rfl
  | inr l =>
    unfold finishLatchedRecv finishAuthHybridRecvNoOPKM5 wrapAuthAdvLatchedRecv
      withAuthAdvLatchedRoCache withAuthAdvRoCache withAuthHybRoCache withAuthBaseRoCache
    dsimp only
    rcases findHonestPrincipal P hstDec.base.principals msg.hdr.ikAPk with _ | ⟨_, se⟩
    · rfl
    · dsimp only; cases !se.corrupted <;> rfl

private theorem map_opk_consume_congr {α : Type} (key : Nat × Nat × Nat)
    (f : (Nat × Nat × Nat) × OpkEntry → α)
    (hf : ∀ idx e, f (idx, { e with consumed := true }) = f (idx, e))
    (os : List ((Nat × Nat × Nat) × OpkEntry)) :
    (os.map (fun (idx, e) => if idx == key then (idx, { e with consumed := true }) else (idx, e))).map f =
      os.map f := by
  rw [List.map_map]; congr 1; funext ⟨idx, e⟩; dsimp only [Function.comp_apply]; split_ifs
  · exact hf idx e
  · rfl

@[simp]
theorem isAuthG3Abort_finishLatchedRecv {S : Setup} (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (arm : AuthRecvArm S)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (oEntry? : Option OpkEntry)
    (usedTriples' : List (Nat × KeyId × KeyId × Bytes)) (msg : PreKeyMsg)
    (s : AuthAdvLatchedState S) (hstDec : AuthHybridState S) (schedRes : AuthRecvScheduleRes) :
    isAuthG3Abort P (finishLatchedRecv P k j arm kEntry bEntry oEntry? usedTriples' msg s hstDec schedRes).2.hyb =
      isAuthG3Abort P hstDec := by
  rcases schedRes with ⟨res?, _, _⟩
  cases arm with
  | inl o =>
    cases oEntry? with
    | none => rfl
    | some oEntry =>
      cases res? with
      | none => rfl
      | some r =>
        rcases r with ⟨_, _, _, _⟩
        unfold finishLatchedRecv finishAuthHybridRecvOPKM5 wrapAuthAdvLatchedRecv AuthAdvLatchedState.hyb
        dsimp only
        have hEq : ∀ won' sO rO rc rrc, isAuthG3Abort P
            { hstDec with base := { hstDec.base with
                hasWonAuth := won',
                opkEntries := hstDec.base.opkEntries.map (fun (idx, e) =>
                  if idx == (k.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e)),
                usedRecvOPK := (k.val, j.val, o.val) :: hstDec.base.usedRecvOPK,
                seenKyberBaseKeys := usedTriples', sentOPKEvents := sO, recvdOPKEvents := rO,
                roCache := rc, rootRoCache := rrc } } = isAuthG3Abort P hstDec := by
          intros; unfold isAuthG3Abort hasBadSigAuth hasEcPkCollisionAuth hasKemPkCollisionAuth
            hasBadKemShCrAuth allHonestEcPksAuth allHonestKemPksAuth HasAuthState.toAuthState
            HasAuthState.toInitKemRecs HasAuthState.toRecvKemRecs instHasAuthStateAuthHybridState
          dsimp only; rw [map_opk_consume_congr (k.val, j.val, o.val) _ (fun _ _ => rfl)]
        rcases findHonestPrincipal P hstDec.base.principals msg.hdr.ikAPk with _ | ⟨_, _⟩
        · exact hEq _ _ _ _ _
        · dsimp only; split_ifs <;> exact hEq _ _ _ _ _
  | inr l =>
    cases res? with
    | none => rfl
    | some r =>
      rcases r with ⟨_, _, _, _⟩
      unfold finishLatchedRecv finishAuthHybridRecvNoOPKM5 wrapAuthAdvLatchedRecv AuthAdvLatchedState.hyb
      dsimp only
      rcases findHonestPrincipal P hstDec.base.principals msg.hdr.ikAPk with _ | ⟨_, _⟩
      · rfl
      · dsimp only; split_ifs <;> rfl

theorem parseAuthRecvPre_some_props {S : Setup} (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (arm : AuthRecvArm S) (msg : PreKeyMsg)
    (hst : AuthHybridState S)
    {kEntry : PrincipalEntry} {bEntry : SpkBundleEntry} {oEntry? : Option OpkEntry}
    {usedTriples' : List (Nat × KeyId × KeyId × Bytes)} {ss : Bytes}
    (hPre : parseAuthRecvPre P k j arm msg hst.base =
      some (kEntry, bEntry, oEntry?, usedTriples', ss)) :
    let rRec : _root_.SignalPqxdh.Security.RecvKemRecord := {
      k := k.val, j := j.val, pqspkPk := bEntry.pqspkPk,
      pqspkSk := bEntry.pqspkSk, kemCt := msg.hdr.kemCt, kemSs := ss }
    let hstDec := { hst with recvKemRecs := rRec :: hst.recvKemRecs }
    hst.base.hasWonAuth = false ∧
    msg.hdr.ikAPk.length = 32 ∧ msg.hdr.ekAPk.length = 32 ∧
    ((k.val, j.val), bEntry) ∈ hst.base.spkBundles ∧
    hst.base.seenKyberBaseKeys.Sublist usedTriples' ∧
    P.isCanonical msg.hdr.ekAPk = true ∧
    P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt = some ss ∧
    (arm.isLeft → oEntry?.isSome) ∧
    ValidAuthRespHandshake S P hstDec k j kEntry bEntry (oEntry?.map OpkEntry.opkPk)
      (oEntry?.map (fun o => P.x25519 o.opkSk msg.hdr.ekAPk)) ss rRec msg.hdr := by
  unfold parseAuthRecvPre at hPre; dsimp (config := { zetaHave := true }) only at hPre
  split_ifs at hPre with hWon hHdr hUsed hKosk hRep
  rcases hPK : hst.base.principals.find? (fun (idx, _) => idx == k.val) with _ | ⟨kIdx, kEntry'⟩
  · rw [hPK] at hPre; nomatch hPre
  · rw [hPK] at hPre
    rcases hPB : hst.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with _ | ⟨bIdx, bEntry'⟩
    · rw [hPB] at hPre; nomatch hPre
    · rw [hPB] at hPre; dsimp (config := { zetaHave := true }) only at hPre
      have hArmOpk : (arm.isLeft → oEntry?.isSome) ∧
          (∀ oe, oEntry? = some oe → ∃ o, ((k.val, j.val, o), oe) ∈ hst.base.opkEntries) ∧
          kEntry' = kEntry ∧ bEntry' = bEntry ∧
          (checkAndMarkKyberBaseKeySeen hst.base.seenKyberBaseKeys k.val
            msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).2 = usedTriples' ∧
          P.kemDecaps bEntry'.pqspkSk msg.hdr.kemCt = some ss := by
        cases hD : P.kemDecaps bEntry'.pqspkSk msg.hdr.kemCt with
        | none =>
          cases arm with
          | inr l => rw [hD] at hPre; nomatch hPre
          | inl o =>
            dsimp only at hPre
            rcases hPO : hst.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
              _ | ⟨_, oe'⟩
            · rw [hPO] at hPre; nomatch hPre
            · rw [hPO] at hPre; dsimp only at hPre; split_ifs at hPre; rw [hD] at hPre; nomatch hPre
        | some ss' =>
          cases arm with
          | inr l =>
            rw [hD] at hPre; simp only [Option.some.injEq, Prod.mk.injEq] at hPre
            rcases hPre with ⟨hK, hB, hO, hU, hS⟩
            exact ⟨by simp, (fun oe hEq => by rw [← hO] at hEq; nomatch hEq), hK, hB, hU, hS ▸ rfl⟩
          | inl o =>
            dsimp only at hPre
            rcases hPO : hst.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
              _ | ⟨oIdx, oe'⟩
            · rw [hPO] at hPre; nomatch hPre
            · rw [hPO] at hPre; dsimp only at hPre
              split_ifs at hPre with hCons
              rw [hD] at hPre; simp only [Option.some.injEq, Prod.mk.injEq] at hPre
              rcases hPre with ⟨hK, hB, hO, hU, hS⟩
              have hoIdx : oIdx = (k.val, j.val, o.val) :=
                beq_iff_eq.mp (List.find?_some
                  (p := fun (x : (Nat × Nat × Nat) × _) => x.1 == (k.val, j.val, o.val)) hPO)
              subst hoIdx
              refine ⟨fun _ => by rw [← hO]; rfl, fun oe hEq => ?_, hK, hB, hU, hS ▸ rfl⟩
              rw [← hO] at hEq; injection hEq with hEq; subst hEq
              exact ⟨o.val, List.mem_of_find?_eq_some hPO⟩
      rcases hArmOpk with ⟨hArmIsSome, hOpkMem, rfl, rfl, hTriplesEq, hDec⟩
      simp only [Bool.not_eq_true, Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq] at hHdr
      rcases hHdr with ⟨⟨⟨⟨⟨_, _⟩, _⟩, hIkLen⟩, hEkLen⟩, _⟩
      simp only [Bool.not_eq_true, Bool.or_eq_false_iff, Bool.not_eq_false'] at hRep
      rcases hRep with ⟨⟨hReplayOk, hEkCanon⟩, _⟩
      have hkIdx : kIdx = k.val :=
        beq_iff_eq.mp (List.find?_some (p := fun (x : Nat × _) => x.1 == k.val) hPK)
      have hbIdx : bIdx = (k.val, j.val) :=
        beq_iff_eq.mp (List.find?_some (p := fun (x : (Nat × Nat) × _) => x.1 == (k.val, j.val)) hPB)
      subst hkIdx hbIdx
      have hkMem := List.mem_of_find?_eq_some hPK
      have hbMem := List.mem_of_find?_eq_some hPB
      have hMark : checkAndMarkKyberBaseKeySeen hst.base.seenKyberBaseKeys k.val
          msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk = (true, usedTriples') :=
        Prod.ext hReplayOk hTriplesEq
      unfold checkAndMarkKyberBaseKeySeen at hMark; dsimp only at hMark
      split_ifs at hMark; · nomatch hMark
      injection hMark with _ hUt; subst hUt
      refine ⟨by simpa using hWon, hIkLen, hEkLen, hbMem, List.sublist_cons_self _ _,
        hEkCanon, hDec, hArmIsSome,
        ⟨hkMem, hbMem, hIkLen, hEkLen, hEkCanon, hDec, List.mem_cons_self, rfl, rfl, rfl, rfl, ?_⟩⟩
      cases hOe : oEntry? with
      | none => exact Or.inl ⟨rfl, rfl⟩
      | some oe => rcases hOpkMem oe hOe with ⟨o, hoMem⟩; exact Or.inr ⟨o, oe, hoMem, rfl, rfl⟩

/-- Witness that an RO input `secrets : Bytes` was constructed by an earlier responder handshake. -/
@[expose] def AuthRespRoOrigin {S : Setup} (P : Primitives) (s3 : AuthAdvLatchedState S)
    (secrets : Bytes) : Prop :=
  ∃ (r : AuthRespRecord) (rKem : _root_.SignalPqxdh.Security.RecvKemRecord) (b_r : SpkBundleEntry),
    r ∈ s3.adv.respRecs ∧ rKem ∈ s3.hyb.recvKemRecs ∧ (r.bKey, b_r) ∈ s3.hyb.base.spkBundles ∧
    r.bKey = (rKem.k, rKem.j) ∧ rKem.pqspkPk = b_r.pqspkPk ∧ rKem.pqspkSk = b_r.pqspkSk ∧
    P.kemDecaps b_r.pqspkSk rKem.kemCt = some rKem.kemSs ∧ P.isCanonical r.ekAPk = true ∧
    r.ekAPk.length = 32 ∧ r.ikAPk.length = 32 ∧
    FgGapDh.extractDh1 secrets = P.x25519 b_r.spkSk r.ikAPk ∧
    FgGapDh.extractDh3 secrets = P.x25519 b_r.spkSk r.ekAPk ∧
    (extractKemSsOPK secrets = rKem.kemSs ∨ extractKemSsNoOPK secrets = rKem.kemSs)

theorem authRespRoOrigin_of_traceSub {S : Setup} (P : Primitives)
    {s3 s3' : AuthAdvLatchedState S} {secrets : Bytes} (hSub : AuthHybridTraceSub s3.hyb s3'.hyb)
    (hRespSub : s3.adv.respRecs.Sublist s3'.adv.respRecs)
    (hOrig : AuthRespRoOrigin P s3 secrets) : AuthRespRoOrigin P s3' secrets := by
  rcases hOrig with ⟨r, rKem, b_r, hrMem, hrKemMem, hbMem, hbKey, hPqPk, hPqSk, hDec,
    hCanon, hEkLen, hIkLen, hDh1, hDh3, hSs⟩
  exact ⟨r, rKem, b_r, hRespSub.subset hrMem, hSub.recvRecs_sub.subset hrKemMem,
    hSub.base_sub.spkBundles_sub.subset hbMem, hbKey, hPqPk, hPqSk, hDec,
    hCanon, hEkLen, hIkLen, hDh1, hDh3, hSs⟩

theorem finishLatchedRecv_ext {S : Setup} (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (arm : AuthRecvArm S)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (oEntry? : Option OpkEntry)
    (usedTriples' : List (Nat × KeyId × KeyId × Bytes)) (msg : PreKeyMsg)
    (s : AuthAdvLatchedState S) (rRec : _root_.SignalPqxdh.Security.RecvKemRecord)
    (res? : Option (DRKey × Bytes × Bytes × Bytes))
    (roCache' : List (Bytes × DRKey)) (rootRoCache' : List ((Bytes × Bytes) × (Bytes × Bytes)))
    (hArm : arm.isLeft → oEntry?.isSome) :
    let hstDec := { s.hyb with recvKemRecs := rRec :: s.hyb.recvKemRecs }
    let y := finishLatchedRecv P k j arm kEntry bEntry oEntry? usedTriples' msg s hstDec
      (res?, roCache', rootRoCache')
    AuthHybridTraceSub s.hyb y.2.hyb ∧
    y.2.adv.hyb.base.roCache = roCache' ∧
    y.2.hyb.idealSessions = s.hyb.idealSessions ∧
    y.2.adv.advRoLog = s.adv.advRoLog ∧
    y.2.hyb.base.usedSendSessions = s.hyb.base.usedSendSessions ∧
    s.adv.respRecs.Sublist y.2.adv.respRecs ∧
    y.2.hyb.recvKemRecs = hstDec.recvKemRecs ∧
    y.2.hyb.base.spkBundles = hstDec.base.spkBundles ∧
    y.2.adv.respRecs =
      (if msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32 then
        { bKey := (k.val, j.val), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk } :: s.adv.respRecs
      else s.adv.respRecs) ∧
    y.2.hyb.base.seenKyberBaseKeys = (match res? with | none => s.hyb.base.seenKyberBaseKeys | some _ => usedTriples') := by
  have hRespSub : s.adv.respRecs.Sublist
      (if msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32 then
        { bKey := (k.val, j.val), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk } :: s.adv.respRecs
      else s.adv.respRecs) := by
    split_ifs; exact List.sublist_cons_self _ _; exact .refl _
  cases arm with
  | inl o =>
    cases oEntry? with
    | none => simp at hArm
    | some oEntry =>
      unfold finishLatchedRecv finishAuthHybridRecvOPKM5 wrapAuthAdvLatchedRecv AuthAdvLatchedState.hyb
      cases res? with
      | none =>
        exact ⟨⟨⟨.refl _, .refl _, .refl _, .refl _, .refl _⟩, .refl _, List.sublist_cons_self _ _, .refl _⟩,
          rfl, rfl, rfl, rfl, hRespSub, rfl, rfl, rfl, rfl⟩
      | some r =>
        rcases r with ⟨_, _, _, _⟩; dsimp only
        have hOpkSub : (s.adv.hyb.base.opkEntries.map (fun (idx, o) => (idx, o.opkSk, o.opkPk))).Sublist
            ((s.adv.hyb.base.opkEntries.map (fun (idx, e) =>
              if idx == (k.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e))).map
              (fun (idx, o) => (idx, o.opkSk, o.opkPk))) := by
          rw [map_opk_consume_congr (k.val, j.val, o.val) _ (fun _ _ => rfl)]
        rcases findHonestPrincipal P s.adv.hyb.base.principals msg.hdr.ikAPk with _ | ⟨_, _⟩
        · exact ⟨⟨⟨.refl _, .refl _, hOpkSub, .refl _, .refl _⟩, .refl _, List.sublist_cons_self _ _, .refl _⟩,
            rfl, rfl, rfl, rfl, hRespSub, rfl, rfl, rfl, rfl⟩
        · dsimp only; split_ifs <;>
            exact ⟨⟨⟨.refl _, .refl _, hOpkSub, .refl _, .refl _⟩, .refl _, List.sublist_cons_self _ _, .refl _⟩,
              rfl, rfl, rfl, rfl, by simp, rfl, rfl, rfl, rfl⟩
  | inr l =>
    unfold finishLatchedRecv finishAuthHybridRecvNoOPKM5 wrapAuthAdvLatchedRecv AuthAdvLatchedState.hyb
    cases res? with
    | none =>
      exact ⟨⟨⟨.refl _, .refl _, .refl _, .refl _, .refl _⟩, .refl _, List.sublist_cons_self _ _, .refl _⟩,
        rfl, rfl, rfl, rfl, hRespSub, rfl, rfl, rfl, rfl⟩
    | some r =>
      rcases r with ⟨_, _, _, _⟩; dsimp only
      rcases findHonestPrincipal P s.adv.hyb.base.principals msg.hdr.ikAPk with _ | ⟨_, _⟩
      · exact ⟨⟨⟨.refl _, .refl _, .refl _, .refl _, .refl _⟩, .refl _, List.sublist_cons_self _ _, .refl _⟩,
          rfl, rfl, rfl, rfl, hRespSub, rfl, rfl, rfl, rfl⟩
      · dsimp only; split_ifs <;>
          exact ⟨⟨⟨.refl _, .refl _, .refl _, .refl _, .refl _⟩, .refl _, List.sublist_cons_self _ _, .refl _⟩,
            rfl, rfl, rfl, rfl, by simp, rfl, rfl, rfl, rfl⟩

theorem authRespRoOrigin_finishLatchedRecv_any {S : Setup} (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P)
    (k : Fin S.N_id) (j : Fin S.N_recv) (arm : AuthRecvArm S) (msg : PreKeyMsg)
    (s3 : AuthAdvLatchedState S)
    {kEntry : PrincipalEntry} {bEntry : SpkBundleEntry} {oEntry? : Option OpkEntry}
    {usedTriples' : List (Nat × KeyId × KeyId × Bytes)} {ss : Bytes}
    (hPre : parseAuthRecvPre P k j arm msg s3.hyb.base =
      some (kEntry, bEntry, oEntry?, usedTriples', ss))
    (schedRes : AuthRecvScheduleRes) :
    let rRec : _root_.SignalPqxdh.Security.RecvKemRecord := {
      k := k.val, j := j.val, pqspkPk := bEntry.pqspkPk,
      pqspkSk := bEntry.pqspkSk, kemCt := msg.hdr.kemCt, kemSs := ss }
    let hstDec := { s3.hyb with recvKemRecs := rRec :: s3.hyb.recvKemRecs }
    let secrets := recvHandshakeSecrets P kEntry bEntry
      (oEntry?.map (fun o => P.x25519 o.opkSk msg.hdr.ekAPk)) ss msg.hdr
    let y3 := finishLatchedRecv P k j arm kEntry bEntry oEntry? usedTriples' msg s3 hstDec schedRes
    AuthRespRoOrigin P y3.2 secrets := by
  have hw := hP.toWellFormedPrimitivesδ
  rcases parseAuthRecvPre_some_props P k j arm msg s3.hyb hPre with
    ⟨_, hIkLen, hEkLen, hbMem, _, hEkCanon, hDec, hArm, _⟩
  rcases schedRes with ⟨res?, rc, rrc⟩
  let rRec : _root_.SignalPqxdh.Security.RecvKemRecord := {
    k := k.val, j := j.val, pqspkPk := bEntry.pqspkPk, pqspkSk := bEntry.pqspkSk,
    kemCt := msg.hdr.kemCt, kemSs := ss }
  rcases finishLatchedRecv_ext P k j arm kEntry bEntry oEntry? usedTriples' msg s3 rRec res? rc rrc hArm with
    ⟨_, _, _, _, _, _, hKemEq, hSpkEq, hRespEq, _⟩
  simp only [hIkLen, hEkLen, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hRespEq
  have hSsLen := hw.kemDecaps_len bEntry.pqspkSk msg.hdr.kemCt ss hDec
  refine ⟨{ bKey := (k.val, j.val), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk },
    rRec, bEntry, hRespEq ▸ List.mem_cons_self, by rw [hKemEq]; exact List.mem_cons_self,
    hSpkEq ▸ hbMem, rfl, rfl, rfl, hDec, hEkCanon, hEkLen, hIkLen,
    extractDh1_buildSecrets (hw.x25519_len _ _),
    extractDh3_buildSecrets (hw.x25519_len _ _) (hw.x25519_len _ _) (hw.x25519_len _ _), ?_⟩
  cases oEntry? with
  | none =>
    exact Or.inr (extractKemSsNoOPK_buildSecrets (hw.x25519_len _ _) (hw.x25519_len _ _)
      (hw.x25519_len _ _) hSsLen)
  | some oe =>
    exact Or.inl (extractKemSsOPK_buildSecrets (hw.x25519_len _ _) (hw.x25519_len _ _)
      (hw.x25519_len _ _) (hw.x25519_len _ _) hSsLen)

/-- Couples `evalAuthHybridRecvSchedule` at `.g3_5` against `.g3` up to `bad`. -/
theorem relProbUpToBad_evalAuthHybridRecvSchedule_bind {S : Setup} {α : Type}
    (R : α → α → Prop) (bad : α → Bool) (P : Primitives) (hst35 hst3 : AuthHybridState S)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (opkPk? : Option Bytes)
    (secrets : Bytes) (msg : PreKeyMsg) (k35 k3 : AuthRecvScheduleRes → ProbComp α)
    (hPrinEq : hst35.base.principals = hst3.base.principals)
    (hRootEq : hst35.base.rootRoCache = hst3.base.rootRoCache)
    (hIdealEq : hst35.idealSessions = hst3.idealSessions)
    (hSubA : ∀ s, hst3.idealSessions.find?
        (matchIdealAuthHandshake P kEntry.ikAPk bEntry.spkPk opkPk? bEntry.pqspkPk msg.hdr) = some s →
      hst3.base.roCache.find? (fun (inp, _) => inp == secrets) = some (secrets, s.drKey) ∧
      (∀ rrc, (none, rrc) ∈ support (evalAuthHybridRecvCore true P hst3.base.rootRoCache kEntry bEntry msg s.drKey) →
        RelProbUpToBad R bad (k35 (none, hst35.base.roCache, rrc)) (k3 (none, hst3.base.roCache, rrc))) ∧
      (∀ rk1 ck1_1 pt rrc, (some (rk1, ck1_1, pt), rrc) ∈
          support (evalAuthHybridRecvCore true P hst3.base.rootRoCache kEntry bEntry msg s.drKey) →
        RelProbUpToBad R bad
          (k35 (some (s.drKey, rk1, ck1_1, pt), hst35.base.roCache, rrc))
          (k3 (some (s.drKey, rk1, ck1_1, pt), hst3.base.roCache, rrc))))
    (hSubB : hst3.idealSessions.find?
        (matchIdealAuthHandshake P kEntry.ikAPk bEntry.spkPk opkPk? bEntry.pqspkPk msg.hdr) = none →
      ((∃ sec35 sec3 dk,
          hst35.base.roCache.find? (fun (inp, _) => inp == secrets) = some (sec35, dk) ∧
          hst3.base.roCache.find? (fun (inp, _) => inp == secrets) = some (sec3, dk) ∧
          (∀ rrc, (none, rrc) ∈ support (evalAuthHybridRecvCore true P hst3.base.rootRoCache kEntry bEntry msg dk) →
            RelProbUpToBad R bad (k35 (none, hst35.base.roCache, rrc)) (k3 (none, hst3.base.roCache, rrc))) ∧
          (∀ rk1 ck1_1 pt rrc, (some (rk1, ck1_1, pt), rrc) ∈
              support (evalAuthHybridRecvCore true P hst3.base.rootRoCache kEntry bEntry msg dk) →
            RelProbUpToBad R bad
              (k35 (some (dk, rk1, ck1_1, pt), hst35.base.roCache, rrc))
              (k3 (some (dk, rk1, ck1_1, pt), hst3.base.roCache, rrc)))) ∨
       (hst35.base.roCache.find? (fun (inp, _) => inp == secrets) = none ∧
        hst3.base.roCache.find? (fun (inp, _) => inp == secrets) = none ∧
        ∀ dk ∈ support sampleDRKey96,
          (∀ rrc, (none, rrc) ∈ support (evalAuthHybridRecvCore true P hst3.base.rootRoCache kEntry bEntry msg dk) →
            RelProbUpToBad R bad
              (k35 (none, (secrets, dk) :: hst35.base.roCache, rrc))
              (k3 (none, (secrets, dk) :: hst3.base.roCache, rrc))) ∧
          (∀ rk1 ck1_1 pt rrc, (some (rk1, ck1_1, pt), rrc) ∈
              support (evalAuthHybridRecvCore true P hst3.base.rootRoCache kEntry bEntry msg dk) →
            RelProbUpToBad R bad
              (k35 (some (dk, rk1, ck1_1, pt), (secrets, dk) :: hst35.base.roCache, rrc))
              (k3 (some (dk, rk1, ck1_1, pt), (secrets, dk) :: hst3.base.roCache, rrc)))))) :
    RelProbUpToBad R bad
      (evalAuthHybridRecvSchedule .g3_5 true P hst35 kEntry bEntry opkPk? secrets msg >>= k35)
      (evalAuthHybridRecvSchedule .g3 true P hst3 kEntry bEntry opkPk? secrets msg >>= k3) := by
  rw [evalAuthHybridRecvSchedule_eq_of_stage .g3_5, evalAuthHybridRecvSchedule_eq_of_stage .g3]
  dsimp (config := { zetaHave := true }) only
  rw [hPrinEq, hRootEq, hIdealEq, bind_assoc, bind_assoc]
  have hG3 : ∀ (m : Option (IdealAuthSession S)) (b : Bool),
      evalAuthHybridRecvDrKey .g3 true P hst3.base.roCache m b secrets =
      evalHkdfOrRo true P hst3.base.roCache secrets := fun _ _ => by
    unfold evalAuthHybridRecvDrKey AuthHybridStage.idealDrKey; simp
  rw [hG3]
  cases hMatch : hst3.idealSessions.find?
      (matchIdealAuthHandshake P kEntry.ikAPk bEntry.spkPk opkPk? bEntry.pqspkPk msg.hdr) with
  | some s =>
    rcases hSubA s hMatch with ⟨hFindRo, hNoneA, hPostA⟩
    rw [show evalAuthHybridRecvDrKey .g3_5 true P hst35.base.roCache (some s) _ secrets =
        pure (s.drKey, hst35.base.roCache) by unfold evalAuthHybridRecvDrKey AuthHybridStage.idealDrKey; simp,
      evalHkdfOrRo_true_of_find_some P _ _ _ _ hFindRo, pure_bind, pure_bind]
    exact relProbUpToBad_evalAuthHybridRecvPost_bind R bad true P hst3.base.rootRoCache
      kEntry bEntry msg s.drKey hst35.base.roCache hst3.base.roCache k35 k3 hNoneA hPostA
  | none =>
    rw [show evalAuthHybridRecvDrKey .g3_5 true P hst35.base.roCache none _ secrets =
        evalHkdfOrRo true P hst35.base.roCache secrets by unfold evalAuthHybridRecvDrKey AuthHybridStage.idealDrKey; simp]
    rcases hSubB hMatch with ⟨sec35, sec3, dk, hF35, hF3, hNoneHit, hPostHit⟩ | ⟨hF35, hF3, hPostMiss⟩
    · rw [evalHkdfOrRo_true_of_find_some P _ _ _ _ hF35, evalHkdfOrRo_true_of_find_some P _ _ _ _ hF3,
          pure_bind, pure_bind]
      exact relProbUpToBad_evalAuthHybridRecvPost_bind R bad true P hst3.base.rootRoCache
        kEntry bEntry msg dk hst35.base.roCache hst3.base.roCache k35 k3 hNoneHit hPostHit
    · rw [evalHkdfOrRo_true_of_find_none P _ _ hF35, evalHkdfOrRo_true_of_find_none P _ _ hF3,
          bind_assoc, bind_assoc]
      refine RelProbUpToBad.bind_same_support sampleDRKey96 (fun dk hdk => ?_)
      rw [pure_bind, pure_bind]
      exact relProbUpToBad_evalAuthHybridRecvPost_bind R bad true P hst3.base.rootRoCache
        kEntry bEntry msg dk ((secrets, dk) :: hst35.base.roCache) ((secrets, dk) :: hst3.base.roCache)
        k35 k3 (hPostMiss dk hdk).1 (hPostMiss dk hdk).2

theorem roCache_of_mem_support_evalAuthHybridRecvSchedule_g3 {S : Setup} (P : Primitives)
    (hst : AuthHybridState S) (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (opkPk? : Option Bytes) (secrets : Bytes) (msg : PreKeyMsg)
    {res? : Option (DRKey × Bytes × Bytes × Bytes)}
    {roCache' : List (Bytes × DRKey)} {rootRoCache' : List ((Bytes × Bytes) × (Bytes × Bytes))}
    (hMem : (res?, roCache', rootRoCache') ∈
      support (evalAuthHybridRecvSchedule .g3 true P hst kEntry bEntry opkPk? secrets msg)) :
    roCache' = hst.base.roCache ∨ ∃ dk, roCache' = (secrets, dk) :: hst.base.roCache := by
  rw [evalAuthHybridRecvSchedule_eq_of_stage .g3] at hMem
  dsimp (config := { zetaHave := true }) only at hMem
  simp only [evalAuthHybridRecvDrKey, AuthHybridStage.idealDrKey, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte, support_bind, Set.mem_iUnion] at hMem
  rcases hMem with ⟨⟨drKey, roCache''⟩, hDr, hPost⟩
  unfold evalAuthHybridRecvPost at hPost
  simp only [support_bind, Set.mem_iUnion] at hPost
  rcases hPost with ⟨⟨core?, _⟩, _, hCore⟩
  have hRc : roCache'' = roCache' := by
    cases core? with
    | none => rw [mem_support_pure_iff] at hCore; injection hCore with _ hR; exact (Prod.mk.inj hR).1.symm
    | some c => rcases c with ⟨_, _, _⟩; rw [mem_support_pure_iff] at hCore; injection hCore with _ hR; exact (Prod.mk.inj hR).1.symm
  subst hRc
  unfold evalHkdfOrRo at hDr; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hDr
  cases hF : hst.base.roCache.find? (fun (s, _) => s == secrets) with
  | some p =>
    rw [hF] at hDr; rcases p with ⟨_, _⟩; rw [mem_support_pure_iff] at hDr
    exact Or.inl (Prod.mk.inj hDr).2
  | none =>
    rw [hF] at hDr; simp only [support_bind, Set.mem_iUnion, mem_support_pure_iff] at hDr
    rcases hDr with ⟨dk', _, hEq⟩; exact Or.inr ⟨dk', (Prod.mk.inj hEq).2⟩

/-! ## Initiator/responder origin invariants & M5BadRootRecvB exported lemmas -/

/-- Witness that `secrets` was constructed by an earlier initiator handshake on a trace prefix. -/
@[expose] def AuthSendRoOrigin (S : Setup) (P : Primitives) (hst : AuthHybridState S)
    (secrets : Bytes) : Prop :=
  ∃ (st0 : AuthState S) (u : Fin S.N_id) (uEntry0 uEntry : PrincipalEntry)
    (bundle : PreKeyBundleInput) (kemCoins ss_s : Bytes)
    (sessEntry : AuthInitiatorEntry S) (s_ideal : IdealAuthSession S)
    (initRec : _root_.SignalPqxdh.Security.InitKemRecord S),
    ValidAuthKeyStores S P st0 ∧ AuthBaseTraceSub st0 hst.base ∧
    st0.principals.find? (fun (idx, _) => idx == u.val) = some (u.val, uEntry0) ∧
    uEntry.ikAPk = uEntry0.ikAPk ∧
    (isGameSpk P st0.spkBundles bundle.spkB || isAdvRegistered P st0.advKeys bundle.spkB) = true ∧
    s_ideal.peerIkPk = bundle.ikB ∧ s_ideal.peerSpkPk = bundle.spkB ∧ s_ideal.peerPqspkPk = bundle.pqspkB ∧
    ValidIdealAuthSession S P hst s_ideal sessEntry u.val uEntry kemCoins ss_s initRec ∧
    secrets = idealSessionSecrets P uEntry sessEntry.ekASk ss_s s_ideal ∧
    ((let peerPrincipal? := findHonestPrincipal P st0.principals bundle.ikB
      let isFreshPeer := match peerPrincipal? with | some (_, p) => !p.corrupted | none => false
      let pqspkHon :=
        (checkBundleProvenanceExact P st0.principals st0.spkBundles st0.opkEntries bundle).2.2
      let spkHonIdeal := checkBundleSpkHonIdeal P st0.principals st0.spkBundles bundle
      isFreshPeer || (peerPrincipal?.isSome && spkHonIdeal && pqspkHon)) = true →
     s_ideal ∈ hst.idealSessions)

theorem authSendRoOrigin_of_traceSub {S : Setup} (P : Primitives)
    {hst1 hst2 : AuthHybridState S} {secrets : Bytes}
    (hSub : AuthHybridTraceSub hst1 hst2) (hOrig : AuthSendRoOrigin S P hst1 secrets) :
    AuthSendRoOrigin S P hst2 secrets := by
  rcases hOrig with ⟨st0, u, uEntry0, uEntry1, bundle, kemCoins, ss_s,
    sessEntry, s_ideal, initRec, hKS0, hSub0, hFU0, hIkEq1, hKosk0,
    hPeerIk, hPeerSpk, hPeerPq, hVi1, hSec1, hMemId⟩
  rcases validIdealAuthSession_of_traceSub P hSub hVi1 with ⟨uEntry2, hSecEq, hIkEq2, hVi2⟩
  have hIdealSecEq : idealSessionSecrets P uEntry2 sessEntry.ekASk ss_s s_ideal =
      idealSessionSecrets P uEntry1 sessEntry.ekASk ss_s s_ideal := by
    unfold idealSessionSecrets; rw [hSecEq]
  exact ⟨st0, u, uEntry0, uEntry2, bundle, kemCoins, ss_s, sessEntry, s_ideal, initRec,
    hKS0, hSub0.trans hSub.base_sub, hFU0, hIkEq2.trans hIkEq1, hKosk0,
    hPeerIk, hPeerSpk, hPeerPq, hVi2, hSec1.trans hIdealSecEq.symm,
    fun hCond => hSub.idealSessions_sub.subset (hMemId hCond)⟩

theorem dh1_eq_imp_initAuthDh1Cand_eq_of_pow8_spk_ne_any_sender {S : Setup} (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (bIdx : ℕ)
    (principals : List (Nat × PrincipalEntry))
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (advKeyPows advKeys : List (Bytes × Bytes))
    (sessEntry : AuthInitiatorEntry S) (u_s : ℕ) (uEntry_s senderEntry : PrincipalEntry)
    (bEntry : SpkBundleEntry) (ikAPk_hdr : Bytes)
    (huIk_s : uEntry_s.secIKA0.length = 32 ∧ uEntry_s.ikAPk = P.x25519Base uEntry_s.secIKA0)
    (huIk_r : senderEntry.secIKA0.length = 32 ∧ senderEntry.ikAPk = P.x25519Base senderEntry.secIKA0)
    (hbSpk : bEntry.spkSk.length = 32 ∧ bEntry.spkPk = P.x25519Base bEntry.spkSk)
    (hFindU_s : principals.find? (fun (idx, _) => idx == sessionSenderIdx sessEntry.sid) = some (u_s, uEntry_s))
    (hSpks : ∀ kv ∈ spkBundles,
      kv.2.spkSk.length = 32 ∧ kv.2.spkPk = P.x25519Base kv.2.spkSk ∧
      ((spkBundleFlatIdxVal S kv.1 == bIdx) = true → kv.2.spkSk = bEntry.spkSk))
    (hS : spkBundles.length ≤ S.N_dh)
    (hAdvPows : advKeyPows = advKeys.map (fun (sk, pk') => (sk, P.pow8 pk')))
    (hAdvSkLen : ∀ kv ∈ advKeys, kv.1.length = 32 ∧ kv.2 = P.x25519Base kv.1)
    (hSpkReg : (isGameSpk P spkBundles sessEntry.peerSpkPk || isAdvRegistered P advKeys sessEntry.peerSpkPk) = true)
    (hPowHdr : P.pow8 ikAPk_hdr = P.pow8 senderEntry.ikAPk)
    (hNeV : P.pow8 sessEntry.peerSpkPk ≠ P.pow8 bEntry.spkPk)
    (hDh1Eq : P.x25519 uEntry_s.secIKA0 sessEntry.peerSpkPk = P.x25519 bEntry.spkSk ikAPk_hdr) :
    initAuthDh1CandGuard S P principals (eraseSpkBundlesFg S bIdx spkBundles) advKeyPows sessEntry = true ∧
    initAuthDh1Cand S P principals (eraseSpkBundlesFg S bIdx spkBundles) advKeyPows sessEntry =
      P.x25519 senderEntry.secIKA0 bEntry.spkPk := by
  have hw := hP.toWellFormedPrimitivesδ
  have hNeBase : P.pow8 sessEntry.peerSpkPk ≠ P.pow8 (P.x25519Base bEntry.spkSk) := hbSpk.2 ▸ hNeV
  have hLookupEq :
      lookupAuthSpkSkTake S P (eraseSpkBundlesFg S bIdx spkBundles) advKeyPows sessEntry.peerSpkPk =
      lookupSpkSkTake S P (eraseSpkBundlesFg S bIdx spkBundles) advKeyPows sessEntry.peerSpkPk := by
    unfold lookupAuthSpkSkTake lookupSpkSkTake
    have hFindEq : ∀ (L : List ((Nat × Nat) × SpkBundleEntry)),
        (∀ x ∈ L, x ∈ eraseSpkBundlesFg S bIdx spkBundles) →
        L.find? (fun (_, b) => !b.spkSk.isEmpty && P.pow8 b.spkPk == P.pow8 sessEntry.peerSpkPk) =
        L.find? (fun (_, b) => P.pow8 b.spkPk == P.pow8 sessEntry.peerSpkPk) := by
      intro L hL; induction L with
      | nil => rfl
      | cons hd tl ih =>
        rcases List.mem_map.mp (hL hd List.mem_cons_self) with ⟨⟨k0, b0⟩, hb0Mem, hEq⟩
        rcases hSpks (k0, b0) hb0Mem with ⟨hb0Len, hb0Pk, hb0Tgt⟩
        have hPredEq : (!hd.2.spkSk.isEmpty && P.pow8 hd.2.spkPk == P.pow8 sessEntry.peerSpkPk) =
            (P.pow8 hd.2.spkPk == P.pow8 sessEntry.peerSpkPk) := by
          rw [← hEq]; dsimp only [eraseSpkBundleEntryFg]
          cases hHit : (FgGapDh.spkBundleFlatIdxVal S k0 == bIdx)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hNE : (!b0.spkSk.isEmpty) = true := by cases hE : b0.spkSk <;> simp_all
            rw [hNE, Bool.true_and]
          · simp only [↓reduceIte]
            have hPowF : (P.pow8 b0.spkPk == P.pow8 sessEntry.peerSpkPk) = false :=
              beq_eq_false_iff_ne.mpr (fun h => hNeBase (by rw [← h, hb0Pk, hb0Tgt hHit]))
            rw [hPowF, Bool.and_false]
        simp only [List.find?_cons, hPredEq]
        cases P.pow8 hd.2.spkPk == P.pow8 sessEntry.peerSpkPk
        · exact ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
        · rfl
    dsimp only; rw [hFindEq _ (fun _ hx => List.mem_of_mem_take hx)]; rfl
  rcases lookupSpkSkTake_eraseSpk_dichotomy S P bIdx bEntry.spkSk spkBundles advKeyPows advKeys
    sessEntry.peerSpkPk hSpks hS hAdvPows hAdvSkLen hSpkReg with ⟨_, _, hPow⟩ | ⟨hLen, hPow⟩
  · exact absurd hPow hNeBase
  · refine ⟨?_, ?_⟩
    · unfold initAuthDh1CandGuard; rw [hLookupEq, hFindU_s, Bool.and_eq_true]
      refine ⟨?_, rfl⟩; revert hLen
      generalize lookupSpkSkTake S P (eraseSpkBundlesFg S bIdx spkBundles) advKeyPows sessEntry.peerSpkPk = sk
      intro hLen; cases sk <;> simp_all
    · unfold initAuthDh1Cand lookupSenderIkPk
      have hPowHdrBase : P.pow8 ikAPk_hdr = P.pow8 (P.x25519Base senderEntry.secIKA0) := by
        rw [hPowHdr, huIk_r.2]
      rw [hFindU_s, hLookupEq]; dsimp only
      rw [huIk_s.2, ← hw.x25519_comm uEntry_s.secIKA0,
          ← hP.x25519_pow8_congr uEntry_s.secIKA0 sessEntry.peerSpkPk _
            (hP.pow8_base_len sessEntry.peerSpkPk _ hPow) (hw.x25519Base_len _) hPow,
          hDh1Eq,
          hP.x25519_pow8_congr bEntry.spkSk ikAPk_hdr (P.x25519Base senderEntry.secIKA0)
            (hP.pow8_base_len ikAPk_hdr senderEntry.secIKA0 hPowHdrBase)
            (hw.x25519Base_len senderEntry.secIKA0) hPowHdrBase,
          ← hw.x25519_comm senderEntry.secIKA0 bEntry.spkSk, ← hbSpk.2]

theorem subcase4A_sendRoOrigin_imp_idealSend {S : Setup} (P : Primitives)
    (st0 : AuthState S) (hst : AuthHybridState S)
    (hKS0 : ValidAuthKeyStores S P st0) (hSub0 : AuthBaseTraceSub st0 hst.base)
    (hKS : ValidAuthKeyStores S P hst.base) (hNoEc : hasEcPkCollisionAuth P hst = false)
    {k j : Nat} {kEntry : PrincipalEntry} {b0 bEntry : SpkBundleEntry} {bundle : PreKeyBundleInput}
    (hkMem : (k, kEntry) ∈ hst.base.principals) (hbMem : ((k, j), bEntry) ∈ hst.base.spkBundles)
    (hb0Mem0 : ((k, j), b0) ∈ st0.spkBundles)
    (hPowIkB : P.pow8 kEntry.ikAPk = P.pow8 bundle.ikB)
    (hPowSpk : P.pow8 bEntry.spkPk = P.pow8 bundle.spkB) (hPqEq : bEntry.pqspkPk = bundle.pqspkB) :
    (let peerPrincipal? := findHonestPrincipal P st0.principals bundle.ikB
     let isFreshPeer := match peerPrincipal? with | some (_, p) => !p.corrupted | none => false
     let pqspkHon :=
       (checkBundleProvenanceExact P st0.principals st0.spkBundles st0.opkEntries bundle).2.2
     let spkHonIdeal := checkBundleSpkHonIdeal P st0.principals st0.spkBundles bundle
     isFreshPeer || (peerPrincipal?.isSome && spkHonIdeal && pqspkHon)) = true := by
  have hFB0 := find_spkBundles_flatIdx_eq_some_of_mem hKS.2.1 (hSub0.spkBundles_sub.subset hb0Mem0)
  rw [find_spkBundles_flatIdx_eq_some_of_mem hKS.2.1 hbMem] at hFB0
  injection hFB0 with hPair; injection hPair with _ hbEq; subst hbEq
  rcases (hKS0.2.2.2.2.1 ((k, j), bEntry) hb0Mem0).2.2.1 with ⟨kEntry0, hk0Mem⟩
  rcases hSub0.exists_prin hk0Mem with ⟨kEntry1, hk1Mem, _, hkIkEq1⟩
  have hFK1 := find_principals_eq_some_of_mem hKS.1 hk1Mem
  rw [find_principals_eq_some_of_mem hKS.1 hkMem] at hFK1
  injection hFK1 with hKP; injection hKP with _ hkEq; subst hkEq; dsimp only
  cases hFP0 : findHonestPrincipal P st0.principals bundle.ikB with
  | none =>
    exact False.elim (List.find?_eq_none.mp hFP0 (k, kEntry0) hk0Mem
      (by dsimp only; rw [beq_iff_eq, ← hPowIkB, hkIkEq1]))
  | some kp =>
    rcases kp with ⟨k_s, pEntry0⟩
    have hFP0' : st0.principals.find? (fun (_, e) => P.pow8 bundle.ikB == P.pow8 e.ikAPk) =
        some (k_s, pEntry0) := hFP0
    have hPeerPow : P.pow8 bundle.ikB = P.pow8 pEntry0.ikAPk := beq_iff_eq.mp (List.find?_some
      (p := fun (x : Nat × PrincipalEntry) => P.pow8 bundle.ikB == P.pow8 x.2.ikAPk) hFP0')
    rcases hSub0.exists_prin (List.mem_of_find?_eq_some hFP0') with ⟨pEntry1, hPeerMem1, _, hpIkEq1⟩
    have hksEq : k = k_s := congrArg Prod.fst (eq_of_nodup_map_auth (fun (_, e) => P.pow8 e.ikAPk)
      (nodup_principals_of_hasEcPkCollisionAuth_false P hst hNoEc) hkMem hPeerMem1
      (by dsimp only; rw [hPowIkB, hPeerPow, ← hpIkEq1]))
    dsimp only; cases hC0 : pEntry0.corrupted
    · rfl
    · simp only [Bool.not_true, Bool.false_or, Option.isSome, Bool.true_and, Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · unfold checkBundleSpkHonIdeal; rw [hFP0]; dsimp only
        exact List.any_eq_true.mpr ⟨((k, j), bEntry), hb0Mem0, by
          simp only [hksEq, beq_self_eq_true, hC0, Bool.true_and, Bool.or_eq_true, beq_iff_eq]
          exact Or.inl hPowSpk⟩
      · unfold checkBundleProvenanceExact; rw [hFP0]; dsimp only
        exact List.any_eq_true.mpr ⟨((k, j), bEntry), hb0Mem0, by
          simp only [hksEq, beq_self_eq_true, Bool.true_and, beq_iff_eq]; exact hPqEq⟩

@[expose] def AuthRecvOriginInv (S : Setup) (P : Primitives) (s3 : AuthAdvLatchedState S) : Prop :=
  ∀ secrets p,
    s3.adv.hyb.base.roCache.find? (fun (s, _) => s == secrets) = some p →
    p.1 = secrets ∧
    (secrets ∈ s3.adv.advRoLog ∨ AuthSendRoOrigin S P s3.hyb secrets ∨ AuthRespRoOrigin P s3 secrets)

theorem authRecvOriginInv_empty (S : Setup) (P : Primitives) (secb : Bool) :
    AuthRecvOriginInv S P (AuthAdvLatchedState.empty S secb) := fun _ _ h => by cases h

theorem authRecvOriginInv_of_traceSub_eq_roCache {S : Setup} (P : Primitives)
    {s3 y3 : AuthAdvLatchedState S} (hOrig : AuthRecvOriginInv S P s3)
    (hSub : AuthHybridTraceSub s3.hyb y3.hyb)
    (hRoEq : y3.adv.hyb.base.roCache = s3.adv.hyb.base.roCache)
    (hLogSub : ∀ x ∈ s3.adv.advRoLog, x ∈ y3.adv.advRoLog)
    (hRespSub : s3.adv.respRecs.Sublist y3.adv.respRecs) :
    AuthRecvOriginInv S P y3 := by
  intro secrets p hF
  rcases hOrig secrets p (hRoEq ▸ hF) with ⟨hp1, hInLog | hSend | hResp⟩
  · exact ⟨hp1, Or.inl (hLogSub secrets hInLog)⟩
  · exact ⟨hp1, Or.inr (Or.inl (authSendRoOrigin_of_traceSub P hSub hSend))⟩
  · exact ⟨hp1, Or.inr (Or.inr (authRespRoOrigin_of_traceSub P hSub hRespSub hResp))⟩

theorem authRecvOriginInv_of_traceSub_cons_roCache {S : Setup} (P : Primitives)
    {s3 y3 : AuthAdvLatchedState S} (hOrig : AuthRecvOriginInv S P s3)
    {secrets : Bytes} {dk : DRKey} (hSub : AuthHybridTraceSub s3.hyb y3.hyb)
    (hRoEq : y3.adv.hyb.base.roCache = (secrets, dk) :: s3.adv.hyb.base.roCache)
    (hLogSub : ∀ x ∈ s3.adv.advRoLog, x ∈ y3.adv.advRoLog)
    (hRespSub : s3.adv.respRecs.Sublist y3.adv.respRecs)
    (hNew : secrets ∈ y3.adv.advRoLog ∨ AuthSendRoOrigin S P y3.hyb secrets ∨ AuthRespRoOrigin P y3 secrets) :
    AuthRecvOriginInv S P y3 := by
  intro sec' p' hF; rw [hRoEq, List.find?_cons] at hF; dsimp only at hF
  cases hBeq : (secrets == sec') <;> rw [hBeq] at hF
  · rcases hOrig sec' p' hF with ⟨hp1, hInLog | hSend | hResp⟩
    · exact ⟨hp1, Or.inl (hLogSub sec' hInLog)⟩
    · exact ⟨hp1, Or.inr (Or.inl (authSendRoOrigin_of_traceSub P hSub hSend))⟩
    · exact ⟨hp1, Or.inr (Or.inr (authRespRoOrigin_of_traceSub P hSub hRespSub hResp))⟩
  · injection hF with hpEq; subst hpEq; cases beq_iff_eq.mp hBeq; exact ⟨rfl, hNew⟩

theorem authSendRoOrigin_finishSend_of_spqr_some {S : Setup} (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (hSender : sessionSenderIdx sid = u.val)
    (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (uEntry : PrincipalEntry) (ekASk kemCoins ephASk spqrCoins ss kemCt : Bytes)
    (hEkLen : ekASk.length = 32) (s3 : AuthAdvLatchedState S)
    (hKS : ValidAuthKeyStores S P s3.hyb.base)
    (hFU : s3.hyb.base.principals.find? (fun (idx, _) => idx == u.val) = some (u.val, uEntry))
    (hKosk : koskBundleOk P s3.hyb.base.principals s3.hyb.base.spkBundles
      s3.hyb.base.opkEntries s3.hyb.base.advKeys bundle = true)
    (hKem : P.kemEncaps bundle.pqspkB kemCoins = some (ss, kemCt))
    (drKey : DRKey) (roCache3' : List (Bytes × DRKey))
    (rk1 ck1_0 : Bytes) (rootRoCache' : List ((Bytes × Bytes) × (Bytes × Bytes)))
    {pqrStA : Bytes} {spqrSalt? : Option Bytes} {pqRatchetMsg : Bytes}
    (hSpqr : P.spqrInitSend drKey.pqrKey spqrCoins = some (pqrStA, spqrSalt?, pqRatchetMsg)) :
    let secrets := buildSecrets (P.x25519 uEntry.secIKA0 bundle.spkB)
      (P.x25519 ekASk bundle.ikB) (P.x25519 ekASk bundle.spkB)
      (bundle.opkB?.map (fun (_, opkPk) => P.x25519 ekASk opkPk)) ss
    let y3 := withLatchedHyb s3 (finishAuthHybridSendPure P sid bundle m0 m1 uEntry
      ekASk ephASk spqrCoins ss kemCt s3.hyb drKey roCache3' rk1 ck1_0 rootRoCache').2
    AuthSendRoOrigin S P y3.hyb secrets := by
  intro secrets y3
  rcases finishAuthHybridSendPure_some_props P sid bundle m0 m1 uEntry ekASk ephASk spqrCoins
    ss kemCt s3 drKey roCache3' rk1 ck1_0 rootRoCache' hSpqr with
    ⟨hSub, _, hId3, hSessEq, _, hInitEq, hPrinEq, _, _, _⟩
  have hPeerKeys := koskBundleOk_imp_validPeerKeys P s3.hyb.base hKS bundle hKosk
  have hKoskSpk : (isGameSpk P s3.hyb.base.spkBundles bundle.spkB ||
      isAdvRegistered P s3.hyb.base.advKeys bundle.spkB) = true := by
    unfold koskBundleOk at hKosk; exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hKosk).1).2
  let isFreshPeer := match findHonestPrincipal P s3.hyb.base.principals bundle.ikB with
    | some (_, p) => !p.corrupted | none => false
  let sessEntry := mkSendSessEntry P s3.hyb.base sid bundle m0 m1 isFreshPeer ekASk ephASk
  let s_ideal := buildSendIdealSession P sid bundle uEntry ekASk ephASk kemCt
    (if isFreshPeer then (if s3.hyb.base.secb then m1 else m0) else m0)
    drKey rk1 ck1_0 (P.chainKdfNext ck1_0) spqrSalt? pqRatchetMsg
  let initRec : _root_.SignalPqxdh.Security.InitKemRecord S :=
    { sid := sid, pqspkPk := bundle.pqspkB, kemCt := kemCt, kemSs := ss }
  have hVi : ValidIdealAuthSession S P y3.hyb s_ideal sessEntry u.val uEntry kemCoins ss initRec :=
    ⟨hSessEq ▸ List.mem_cons_self, rfl, hEkLen, rfl, rfl, rfl, rfl, rfl,
     hPrinEq ▸ List.mem_of_find?_eq_some hFU, hSender, rfl, hKem, hInitEq ▸ List.mem_cons_self,
     rfl, rfl, rfl, hPeerKeys.1, hPeerKeys.2.1, hPeerKeys.2.2⟩
  have hSecNew : secrets = idealSessionSecrets P uEntry sessEntry.ekASk ss s_ideal := by
    unfold secrets idealSessionSecrets s_ideal buildSendIdealSession sessEntry mkSendSessEntry
    cases bundle.opkB? <;> rfl
  refine ⟨s3.hyb.base, u, uEntry, uEntry, bundle, kemCoins, ss, sessEntry, s_ideal, initRec,
    hKS, hSub.base_sub, hFU, rfl, hKoskSpk, rfl, rfl, rfl, hVi, hSecNew, fun hId => ?_⟩
  rw [hId3]; simp only [hId, ↓reduceIte]; exact List.mem_cons_self

theorem recv_subcaseB_roCache_cases {S : Setup} (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) {s35 s3 : AuthAdvLatchedState S}
    (hRc : AuthRoCacheCoupled P s35 s3) (hKS : ValidAuthKeyStores S P s3.hyb.base)
    {k : Fin S.N_id} {j : Fin S.N_recv} {kEntry : PrincipalEntry} {bEntry : SpkBundleEntry}
    {opkPk? dh4? : Option Bytes} {ss : Bytes}
    {rRec : _root_.SignalPqxdh.Security.RecvKemRecord} {hdr : HandshakeHdr}
    (hAbDecF : isAuthG3Abort P { s3.hyb with recvKemRecs := rRec :: s3.hyb.recvKemRecs } = false)
    (hRespV : ValidAuthRespHandshake S P
      { s3.hyb with recvKemRecs := rRec :: s3.hyb.recvKemRecs }
      k j kEntry bEntry opkPk? dh4? ss rRec hdr)
    (hMatchNone : s3.hyb.idealSessions.find?
      (matchIdealAuthHandshake P kEntry.ikAPk bEntry.spkPk opkPk? bEntry.pqspkPk hdr) = none) :
    let secrets := recvHandshakeSecrets P kEntry bEntry dh4? ss hdr
    (∃ sec35 sec3 dk,
      s35.hyb.base.roCache.find? (fun (inp, _) => inp == secrets) = some (sec35, dk) ∧
      s3.hyb.base.roCache.find? (fun (inp, _) => inp == secrets) = some (sec3, dk)) ∨
    (s35.hyb.base.roCache.find? (fun (inp, _) => inp == secrets) = none ∧
     s3.hyb.base.roCache.find? (fun (inp, _) => inp == secrets) = none) := by
  intro secrets
  cases hF35 : s35.hyb.base.roCache.find? (fun (inp, _) => inp == secrets) with
  | some p =>
    rcases p with ⟨sec35, dk⟩
    exact Or.inl ⟨sec35, sec35, dk, rfl, hRc.1 secrets (sec35, dk) hF35⟩
  | none =>
    right; refine ⟨rfl, ?_⟩
    cases hF3 : s3.hyb.base.roCache.find? (fun (inp, _) => inp == secrets) with
    | none => rfl
    | some p =>
      exfalso
      rcases hRc.2.2.2 secrets p hF35 hF3 with
        ⟨s, hsMem, sessEntry, u, uEntry1, kemCoins, ss_s, initRec, hVi1, hVh1, hSecEq, _⟩
      let hstDec : AuthHybridState S := { s3.hyb with recvKemRecs := rRec :: s3.hyb.recvKemRecs }
      have hSubDec : AuthHybridTraceSub s3.hyb hstDec :=
        ⟨⟨.refl _, .refl _, .refl _, .refl _, .refl _⟩, .refl _, List.sublist_cons_self _ _, .refl _⟩
      rcases validIdealAuthSession_of_traceSub P hSubDec hVi1 with ⟨uEntry2, hSecIKA, _, hVi2⟩
      have hAbParts : hasBadSigAuth hstDec = false ∧ hasKemPkCollisionAuth hstDec = false ∧
          hasBadKemShCrAuth P hstDec = false := by
        unfold isAuthG3Abort at hAbDecF; simp only [Bool.or_eq_false_iff] at hAbDecF
        exact ⟨hAbDecF.1.1.2, hAbDecF.1.2, hAbDecF.2⟩
      rcases validIdealSessionHonesty_imp_spk_and_pqspk_of_hasBadSigAuth_false
          P hstDec hAbParts.1 hVi2.1 (validIdealSessionHonesty_of_traceSub P hSubDec hVh1) with ⟨_, hPqHon⟩
      have hIdealSecEq : idealSessionSecrets P uEntry2 sessEntry.ekASk ss_s s = secrets := by
        rw [hSecEq]; unfold idealSessionSecrets; rw [hSecIKA]
      exact List.find?_eq_none.mp hMatchNone s hsMem
        (secrets_eq_imp_matchIdealAuthHandshake_of_pqspkHonest P hP hstDec hKS
          hAbParts.2.2 hAbParts.2.1 hVi2 hRespV hPqHon hIdealSecEq)

/-! ## Full & send-latched win-guarded coupled invariants -/

@[expose] def AuthRoCacheOrWon {S : Setup} (P : Primitives)
    (s35 s3 : AuthAdvLatchedState S) : Prop :=
  AuthAdvLatchedAgreeOffRo s35 s3 ∧
  (AuthRoCacheCoupled P s35 s3 ∨ (s35.hyb.base.hasWonAuth = true ∧ s3.hyb.base.hasWonAuth = true))

@[expose] def AuthFullG3G3_5CoupledInv {S : Setup} (P : Primitives)
    (s35 s3 : AuthAdvLatchedState S) : Prop :=
  AuthG3G3_5CoupledInv P s35 s3 ∧ AuthRecvOriginInv S P s3

@[expose] def AuthWinGuardedG3G3_5CoupledInv {S : Setup} (P : Primitives)
    (s35 s3 : AuthAdvLatchedState S) : Prop :=
  AuthAdvLatchedAgreeOffRo s35 s3 ∧ ValidAuthHybridRunInv S P s3.hyb ∧ AuthRecvOriginInv S P s3 ∧
  (AuthRoCacheCoupled P s35 s3 ∨ (s35.hyb.base.hasWonAuth = true ∧ s3.hyb.base.hasWonAuth = true))

theorem authWinGuardedG3G3_5CoupledInv_empty (S : Setup) (P : Primitives) (secb : Bool) :
    AuthWinGuardedG3G3_5CoupledInv P
      (AuthAdvLatchedState.empty S secb) (AuthAdvLatchedState.empty S secb) :=
  ⟨AuthAdvLatchedAgreeOffRo.refl _, validAuthHybridRunInv_empty S P secb,
   authRecvOriginInv_empty S P secb, Or.inl (authRoCacheCoupled_empty S P secb)⟩

theorem authWinGuardedG3G3_5CoupledInv_of_full {S : Setup} (P : Primitives)
    {s35 s3 : AuthAdvLatchedState S} (hFull : AuthFullG3G3_5CoupledInv P s35 s3) :
    AuthWinGuardedG3G3_5CoupledInv P s35 s3 :=
  ⟨hFull.1.1, hFull.1.2.1, hFull.2, Or.inl hFull.1.2.2⟩

theorem authFullG3G3_5CoupledInv_of_winGuarded_not_won {S : Setup} (P : Primitives)
    {s35 s3 : AuthAdvLatchedState S} (hWin : AuthWinGuardedG3G3_5CoupledInv P s35 s3)
    (hNotWon : s3.hyb.base.hasWonAuth = false) :
    AuthFullG3G3_5CoupledInv P s35 s3 := by
  rcases hWin with ⟨hAg, hRun, hOrig, hRc | ⟨_, hWon3⟩⟩
  · exact ⟨⟨hAg, hRun, hRc⟩, hOrig⟩
  · rw [hNotWon] at hWon3; nomatch hWon3

@[expose] def AuthSendWinGuardedCoupledInv {S : Setup} (P : Primitives)
    (s35 s3 : AuthSendLatchedState S) : Prop :=
  AuthWinGuardedG3G3_5CoupledInv P s35.toAuthAdvLatchedState s3.toAuthAdvLatchedState ∧
  s35.respEkCollLatched = s3.respEkCollLatched

theorem relProbUpToBad_liftSendLatched_full {S : Setup} (P : Primitives) (maxRo : ℕ)
    {s35 s3 : AuthSendLatchedState S} (hEqLatched : s35.respEkCollLatched = s3.respEkCollLatched)
    {m5 m6 : ProbComp (AuthResponse × AuthAdvLatchedState S)}
    (hStep : RelProbUpToBad (fun y35 y3 =>
        (y35.1 = y3.1 ∧ AuthFullG3G3_5CoupledInv P y35.2 y3.2) ∨
        (isAuthG3Abort P y35.2.hyb = true ∧ isAuthG3Abort P y3.2.hyb = true))
      (fun y3 => badAuthFgDh3AnyMono P maxRo y3.2.toFg) m5 m6) :
    RelProbUpToBad (fun y35 y3 =>
        (y35.1 = y3.1 ∧ AuthSendWinGuardedCoupledInv P y35.2 y3.2) ∨
        (isAuthG3Abort P y35.2.hyb = true ∧ isAuthG3Abort P y3.2.hyb = true))
      (fun y3 => badAuthFgDh3AnyMono P maxRo y3.2.toFg || y3.2.respEkCollLatched)
      (m5 >>= fun p => pure (p.1, { s35 with toAuthAdvLatchedState := p.2 }))
      (m6 >>= fun p => pure (p.1, { s3 with toAuthAdvLatchedState := p.2 })) :=
  RelProbUpToBad.map_bind_pure
    (fun p => (p.1, { s35 with toAuthAdvLatchedState := p.2 }))
    (fun p => (p.1, { s3 with toAuthAdvLatchedState := p.2 })) hStep
    (fun _ _ hR => hR.imp (fun ⟨hEq, hF⟩ => ⟨hEq, authWinGuardedG3G3_5CoupledInv_of_full P hF, hEqLatched⟩) id)
    (fun _ hb => Bool.or_eq_true_iff.mpr (Or.inl hb))

theorem relProbUpToBad_wrapSendLatched_full {S : Setup} (P : Primitives) (maxRo : ℕ)
    {s35 s3 : AuthSendLatchedState S} (hFull : AuthFullG3G3_5CoupledInv P
      s35.toAuthAdvLatchedState s3.toAuthAdvLatchedState)
    (hEqLatched : s35.respEkCollLatched = s3.respEkCollLatched)
    {m5 m6 : ProbComp (AuthResponse × AuthAdvLatchedState S)}
    (hStep : RelProbUpToBad (fun y35 y3 =>
        (y35.1 = y3.1 ∧ AuthFullG3G3_5CoupledInv P y35.2 y3.2) ∨
        (isAuthG3Abort P y35.2.hyb = true ∧ isAuthG3Abort P y3.2.hyb = true))
      (fun y3 => badAuthFgDh3AnyMono P maxRo y3.2.toFg ||
                 latchRespEkCollSendStep P s3.toAuthAdvLatchedState y3.2 false) m5 m6) :
    RelProbUpToBad (fun y35 y3 =>
        (y35.1 = y3.1 ∧ AuthSendWinGuardedCoupledInv P y35.2 y3.2) ∨
        (isAuthG3Abort P y35.2.hyb = true ∧ isAuthG3Abort P y3.2.hyb = true))
      (fun y3 => badAuthFgDh3AnyMono P maxRo y3.2.toFg || y3.2.respEkCollLatched)
      (m5 >>= fun p => pure (wrapSendLatched P s35 p))
      (m6 >>= fun p => pure (wrapSendLatched P s3 p)) :=
  RelProbUpToBad.map_bind_pure (wrapSendLatched P s35) (wrapSendLatched P s3) hStep
    (fun _ _ hR => hR.imp (fun ⟨hEq, hF'⟩ => ⟨hEq, authWinGuardedG3G3_5CoupledInv_of_full P hF',
      latchRespEkCollSendStep_eq_of_agree P hFull.1.1 hF'.1.1 hEqLatched⟩) id)
    (fun _ hb => by
      dsimp only [wrapSendLatched]
      rcases Bool.or_eq_true_iff.mp hb with hb1 | hb2
      · exact Bool.or_eq_true_iff.mpr (Or.inl hb1)
      · refine Bool.or_eq_true_iff.mpr (Or.inr ?_)
        unfold latchRespEkCollSendStep at hb2 ⊢; rw [Bool.false_or] at hb2
        exact Bool.or_eq_true_iff.mpr (Or.inr hb2))

end Proofs.SignalPqxdh.Security

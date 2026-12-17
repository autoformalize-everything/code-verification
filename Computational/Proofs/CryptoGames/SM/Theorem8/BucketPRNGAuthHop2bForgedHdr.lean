/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs
import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthHop2bCommon
import VCVio.OracleComp.EvalDist.Measure

/-!
# Stage-2 `canon`-Bucket Multi-Epoch PRNG Hybrid: Hop 2b `ForgedHdr` Step

Instantiates the unified `BucketPRNGAuthHop2bCommon` `ForgedHdr` step engine on `authStOps` to
prove `prng_branch_true_redPRNGAuthBucketHybridForgedHdr_le_succ_false_impl`.
-/

namespace Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthHop2bForgedHdr

public section

set_option autoImplicit false

open scoped ENNReal
open OracleComp OracleSpec
open _root_.CryptoGames (Party CKAScheme PRFPRNG FSAEADScheme)
open _root_.CryptoGames.SM
  (GameState Pos Record RecvResult authLosingConditionsAvoided lastLeakGuessAdmissible spec)
open _root_.CryptoGames.SM.Engine (VP Ctx EState Hooks abortE deliverE injectE)
open _root_.CryptoGames.SM.Construction (Header PartyState healEpoch mkParties SchemeAdversary)
open _root_.CryptoGames.SM.Construction.AuthL11
  (LeComp SMSpec eraseSt pImpl eraseSt_win eraseSt_corrAllowed eraseSt_authOK run_liftH)
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs
  (PRNGBucketAuthEState PRNGBucketAuthState bucketAuthCfg hooksPRNGBucketAuthForgedHdr
   hooksPRNGBucketAuthHybrid implPRNGBucketAuthGen isHonestHdrPRNGBucket postLeak
   redPRNGAuthBucketHybridForgedHdr)
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGCommon (admissible_ge_healEpoch)
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthHop2bCommon

section Hop2bForgedHdr

set_option linter.unusedSectionVars false

variable {KC Γ CCoins T I KR Sig K SS RS M E : Type}
  [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
  [SampleableType KR] [SampleableType CCoins] [SampleableType I] [SampleableType K]
  (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
  (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep : ℕ) (tL : Option ℕ)

local notation "EsP" =>
  EState (VP Γ T (Option Sig) SS RS) M (Header T × E) (PRNGBucketAuthState T Sig K I)
local notation "EsPw" => PRNGBucketAuthEState Γ T Sig SS RS M E K I
local notation "PRNGGs" => PRFPRNG.GameState Sig I K
local notation "SMQ" => SMSpec Γ T Sig SS RS M CCoins E
local notation "hkF" => hooksPRNGBucketAuthForgedHdr cka prng fs Δcka qep tL

private theorem authHooksForgedSpec :
    HooksForgedSpec (authStOps (T := T)) cka prng fs qep tL
      (fun _ => true) (lastLeakGuessAdmissible (2 + Δcka) tL) hkF where
  hinRecv t0 h := ⟨admissible_ge_healEpoch Δcka tL t0 h, rfl⟩
  startSend_pl_false t ctx P t0 γ0 σv0 r0 h0 hpl := by
    simp only [hooksPRNGBucketAuthForgedHdr, hooksPRNGBucketAuthHybrid, hpl, rootHybridGen_auth]
    rfl
  startRecv_eq _ _ _ _ _ _ _ _ := rfl
  fsSend_eq _ _ _ _ _ _ _ _ := rfl
  fsRecv_eq _ _ _ _ _ _ _ _ := rfl
  commit_eq _ _ _ _ _ := rfl
  reveal_eq _ _ _ _ := rfl

private def SyncForgedHdr (t : ℕ) (stL : EsPw) (spL : PRNGGs) (stR : EsPw) (spR : PRNGGs) : Prop :=
  SyncStepGen (authStOps (T := T)) (fun _ => true) Δcka tL t stL.1 spL stR.1 spR ∧
    stL.2 = stR.2 ∧ (stR.1.g.win = false → stR.2 = none)

private def StepRelForgedHdr (t : ℕ) {α : Type} (r1 r2 : (α × EsPw) × PRNGGs) : Prop :=
  DoomedForgedGen tL r1.1.2 ∨ (r1.1.1 = r2.1.1 ∧ SyncForgedHdr Δcka tL t r1.1.2 r1.2 r2.1.2 r2.2)

private theorem liftRaw_noWinEp {t : ℕ} {α : Type} {cL cR : ProbComp ((α × EsP) × PRNGGs)}
    (hraw : LeComp (StepRelRawGen (authStOps (T := T)) (fun _ => true) Δcka tL t) cL cR) :
    LeComp (StepRelForgedHdr Δcka tL t)
      (cL >>= fun r => pure ((r.1.1, (r.1.2, none)), r.2))
      (cR >>= fun r => pure ((r.1.1, (r.1.2, none)), r.2)) := by
  refine hraw.bind fun ⟨⟨uL, esL'⟩, spL'⟩ ⟨⟨uR, esR'⟩, spR'⟩ h => ?_
  rcases h with (hab | ⟨hw', hvp, htr, cur, hcur, hmem, hlt⟩) | ⟨hu, hs'⟩
  · exact LeComp.pure (Or.inl (Or.inl hab))
  · exact LeComp.pure (Or.inl (Or.inr (Or.inr (Or.inr
      ⟨hw', rfl, hvp, htr, cur, hcur, hmem, hlt⟩))))
  · exact LeComp.pure (Or.inr ⟨hu, hs', rfl, fun _ => rfl⟩)

private theorem step_i1_eq_raw (t : ℕ) (arg : Party × M × Option CCoins) (es : EsP)
    (winEp : Option ℕ) (sp : PRNGGs) :
    stepPBucketGen prng (hkF t) Δcka qep fs.maxSkip tL true
        (.inr (.inl (.inl (.inl (.inl arg))))) (es, winEp) sp =
      ((simulateQ (pImpl prng) ((transmitRawGen Δcka qep (hkF t) arg).run es)).run sp) >>=
        fun r => pure ((r.1.1, (r.1.2, winEp)), r.2) := by
  rcases arg with ⟨P, m, r_coins⟩
  simp only [stepPBucketGen, implPRNGBucketAuthGen, transmitRawGen, QueryImpl.add_apply,
    StateT.run_bind, StateT.run_get, pure_bind]
  by_cases habw : (es.abort || es.g.win) = true
  · simp [habw]
  · simp only [habw, Bool.false_eq_true, ↓reduceIte]
    cases es.g.epMgmt (2 + Δcka) qep P r_coins.isSome with
    | none => simp
    | some s₁ =>
      simp only [run_liftH, StateT.run_bind, StateT.run_lift, simulateQ_bind,
        bind_assoc, pure_bind]
      congr 1; funext ⟨⟨res, h'⟩, sp'⟩
      rcases res with _ | ⟨st', ct⟩ <;> simp [abortE]

private theorem step_i5_eq_raw (t : ℕ) (P : Party) (es : EsP) (winEp : Option ℕ) (sp : PRNGGs) :
    stepPBucketGen prng (hkF t) Δcka qep fs.maxSkip tL true (.inr (.inr P)) (es, winEp) sp =
      ((simulateQ (pImpl prng) ((corrRawGen GameState.corrAllowed (hkF t) P).run es)).run sp) >>=
        fun r => pure ((r.1.1, (r.1.2, winEp)), r.2) := by
  simp only [stepPBucketGen, implPRNGBucketAuthGen, corrRawGen, QueryImpl.add_apply,
    StateT.run_bind, StateT.run_get, pure_bind]
  by_cases hg : (es.abort || es.g.win || !es.g.corrAllowed P) = true
  · simp [hg]
  · simp only [hg, Bool.false_eq_true, ↓reduceIte, run_liftH, StateT.run_bind, StateT.run_lift,
      simulateQ_bind, bind_assoc, pure_bind]
    congr 1; funext ⟨⟨res, h'⟩, sp'⟩
    rcases res with _ | stOut <;> simp [abortE]

private theorem leComp_stepForgedHdr (t : ℕ) (htH : healEpoch tL ≤ t)
    (q : (SMQ).Domain) {stL stR : EsPw} {spL spR : PRNGGs}
    (hsf : SyncForgedHdr Δcka tL t stL spL stR spR) :
    LeComp (StepRelForgedHdr Δcka tL t)
      (stepPBucketGen prng (hkF t) Δcka qep fs.maxSkip tL true q stL spL)
      (stepPBucketGen prng (hkF (t + 1)) Δcka qep fs.maxSkip tL true q stR spR) := by
  rcases stL with ⟨esL, winEpL⟩; rcases stR with ⟨esR, winEpR⟩
  rcases hsf with ⟨hsync, hwinEp, hwin_none⟩; dsimp only at hsync hwinEp hwin_none; subst hwinEp
  have hSpec := authHooksForgedSpec cka prng fs Δcka qep tL
  have hwin_eq := eraseSt_win hsync.g_eq
  by_cases hwR : esR.g.win = true
  · have hwL : esL.g.win = true := hwin_eq.trans hwR
    have hok : ∀ {α : Type} (u : α), LeComp (StepRelForgedHdr Δcka tL t)
        (pure ((u, (esL, winEpL)), spL)) (pure ((u, (esR, winEpL)), spR)) :=
      fun _ => LeComp.pure (Or.inr ⟨rfl, hsync, rfl, hwin_none⟩)
    rcases q with n | ((((⟨P, m, rc⟩ | arg) | ⟨P, c⟩) | ⟨P, c⟩) | P)
    · simp [stepPBucketGen, implPRNGBucketAuthGen, pImpl, StateT.run_lift, simulateQ_bind,
        simulateQ_query, map_eq_bind_pure_comp, bind_assoc]
      exact LeComp.sample_bind _ fun u _ => hok u
    all_goals
      simp [stepPBucketGen, implPRNGBucketAuthGen, deliverE, injectE, QueryImpl.add_apply, hwL, hwR]
      exact hok _
  · have hwR_f : esR.g.win = false := Bool.eq_false_iff.mpr hwR
    have hwe0 : winEpL = none := hwin_none hwR_f; subst hwe0
    rcases q with n | ((((arg | arg) | arg) | ⟨P, c⟩) | P)
    · simp [stepPBucketGen, implPRNGBucketAuthGen, pImpl, StateT.run_lift, simulateQ_bind,
        simulateQ_query, map_eq_bind_pure_comp, bind_assoc]
      exact LeComp.sample_bind _ fun _ _ => LeComp.pure (Or.inr ⟨rfl, hsync, rfl, fun _ => rfl⟩)
    · rw [step_i1_eq_raw, step_i1_eq_raw]
      exact liftRaw_noWinEp Δcka tL
        (leComp_transmitRaw_gen (authStOps (T := T)) cka prng fs Δcka qep tL _ _ hkF hSpec t htH arg hsync)
    · simp [stepPBucketGen, implPRNGBucketAuthGen, QueryImpl.add_apply]
      exact LeComp.pure (Or.inr ⟨rfl, hsync, rfl, fun _ => rfl⟩)
    · have hi3 : ∀ m es sp,
          stepPBucketGen prng (hkF m) Δcka qep fs.maxSkip tL true (.inr (.inl (.inl (.inr arg)))) (es, none) sp =
            ((simulateQ (pImpl prng) ((deliverE (hkF m) fs.maxSkip (bucketAuthCfg Δcka tL) arg).run es)).run sp) >>=
              fun r => pure ((r.1.1, (r.1.2, none)), r.2) := by
        intro m es sp
        simp [stepPBucketGen, implPRNGBucketAuthGen, QueryImpl.add_apply, StateT.run_lift,
          StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure, simulateQ_bind,
          simulateQ_pure, map_eq_bind_pure_comp, bind_assoc]
      rw [hi3, hi3]
      exact liftRaw_noWinEp Δcka tL
        (leComp_deliverE_gen (authStOps (T := T)) cka prng fs Δcka qep tL _ _ hkF hSpec t _ rfl arg hsync)
    · have hnf_eq :
          (decide (c.1.1 = (esL.g.st P).tcur + 1) && !isHonestHdrPRNGBucket esL.h c.1) =
          (decide (c.1.1 = (esR.g.st P).tcur + 1) && !isHonestHdrPRNGBucket esR.h c.1) := by
        rw [(hsync.vp_rel P).tcur_L, (hsync.vp_rel P).tcur_R]
        exact congrArg (decide (c.1.1 = esR.g.epoch P + 1) && !·)
          (isHonestHdrGen_eq_of_relCacheStepOpt (authStOps (T := T)) c.1 (hsync.cache_rel c.1.1))
      simp only [stepPBucketGen, implPRNGBucketAuthGen, QueryImpl.add_apply, StateT.run_bind,
        StateT.run_get, StateT.run_set, StateT.run_pure, StateT.run_lift, simulateQ_bind,
        simulateQ_pure, pure_bind, bind_assoc, Bool.not_true, Bool.false_or,
        hwin_eq, hwR_f, Bool.not_false, Bool.true_and, hnf_eq]
      refine (leComp_injectE_gen (authStOps (T := T)) cka prng fs Δcka qep tL _ _ hkF hSpec t
        (bucketAuthCfg Δcka tL) (P, c) hsync).bind ?_
      rintro ⟨⟨uL, esL'⟩, spL'⟩ ⟨⟨uR, esR'⟩, spR'⟩
        ((hab | ⟨hw', hvp, htr, cur, hcur, hmem, hlt⟩) | ⟨hu, hs'⟩)
      · exact LeComp.pure (Or.inl (Or.inl hab))
      · exact LeComp.pure (Or.inl (Or.inr (Or.inr (Or.inr
          ⟨hw', by dsimp only at hw' ⊢; simp [hw'], hvp, htr, cur, hcur, hmem, hlt⟩))))
      · refine LeComp.pure (Or.inr ⟨hu, hs', ?_, fun hw => by dsimp only at hw ⊢; simp [hw]⟩)
        dsimp only; rw [eraseSt_win hs'.g_eq]
    · rw [step_i5_eq_raw, step_i5_eq_raw]
      exact liftRaw_noWinEp Δcka tL
        (leComp_corrRaw_gen (authStOps (T := T)) cka prng fs Δcka qep tL _ _ hkF hSpec
          GameState.corrAllowed (fun _ _ Q h => eraseSt_corrAllowed h Q) t htH P hsync)

private theorem stepForgedHdr_doomed (t : ℕ) (q : (SMQ).Domain) (st : EsPw) (sp : PRNGGs)
    (hd : DoomedForgedGen tL st) :
    ∀ r ∈ support (stepPBucketGen prng (hkF t) Δcka qep fs.maxSkip tL true q st sp),
      DoomedForgedGen tL r.1.2 := by
  intro r hr; rcases st with ⟨es, winEp⟩
  have hstay : es.abort = true ∨ es.g.win = true → r.1.2 = (es, winEp) := fun h =>
    stepPBucketGen_state_eq_of_abort_or_win prng (hkF t) Δcka qep fs.maxSkip tL true q es winEp sp h r hr
  rcases hd with hab | ⟨hwin, hnone⟩ | ⟨hwin, tWin, cur, hsome, hmem, hlt, hcur_lt⟩ |
    ⟨hwin, hnone, hvp_inv, htr_inv, cur, hcur, hmem, hlt⟩
  · rw [hstay (Or.inl hab)]; exact Or.inl hab
  · rw [hstay (Or.inr hwin)]; exact Or.inr (Or.inl ⟨hwin, hnone⟩)
  · rw [hstay (Or.inr hwin)]
    exact Or.inr (Or.inr (Or.inl ⟨hwin, tWin, cur, hsome, hmem, hlt, hcur_lt⟩))
  · dsimp only at hwin hnone hvp_inv htr_inv hcur hmem; subst hnone
    by_cases hab : es.abort = true
    · rw [hstay (Or.inl hab)]; exact Or.inl hab
    · have hab_f := Bool.eq_false_iff.mpr hab
      have hsame : DoomedForgedGen tL (es, none) :=
        Or.inr (Or.inr (Or.inr ⟨hwin, rfl, hvp_inv, htr_inv, cur, hcur, hmem, hlt⟩))
      rcases q with n | ((((arg | arg) | arg) | ⟨P, c⟩) | P)
      · simp [stepPBucketGen, implPRNGBucketAuthGen, pImpl, StateT.run_lift, simulateQ_bind,
          simulateQ_query, map_eq_bind_pure_comp, bind_assoc] at hr
        rcases hr with ⟨_, _, rfl⟩; exact hsame
      · rw [step_i1_eq_raw, MonadAttach.mem_support_bind] at hr
        rcases hr with ⟨r0, hr0, hr_eq⟩; simp only [support_pure, Set.mem_singleton_iff] at hr_eq
        subst hr_eq
        exact doomed_transmitRaw_gen prng Δcka qep tL (hkF t) arg hab_f hwin hvp_inv htr_inv
          hcur hmem hlt hr0
      · simp [stepPBucketGen, implPRNGBucketAuthGen] at hr; subst hr; exact hsame
      · simp only [stepPBucketGen, implPRNGBucketAuthGen, QueryImpl.add_apply, StateT.run_lift,
          StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure, simulateQ_bind,
          simulateQ_pure, pure_bind, bind_assoc,
          MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hr
        rcases hr with ⟨r0, hr0, hr_eq⟩; subst hr_eq
        exact doomed_deliverE_gen prng fs tL (hkF t) (fun _ _ _ _ => rfl) _ rfl arg
          hab_f hwin hvp_inv htr_inv hcur hmem hlt hr0
      · simp only [stepPBucketGen, implPRNGBucketAuthGen, QueryImpl.add_apply, StateT.run_lift,
          StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure, simulateQ_bind,
          simulateQ_pure, pure_bind, bind_assoc, hwin, Bool.not_false,
          Bool.true_and, Bool.not_true, Bool.false_or,
          MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hr
        rcases hr with ⟨r0, hr0, hr_eq⟩; subst hr_eq
        have hdm := doomed_injectE_gen prng Δcka qep tL (hkF t) (fun _ _ _ _ => rfl)
          (bucketAuthCfg Δcka tL) isHonestHdrPRNGBucket (P, c) hab_f hwin hvp_inv htr_inv
          hcur hmem hlt hr0
        dsimp only at hdm ⊢
        by_cases hw' : r0.1.2.g.win = true <;>
          (by_cases hnf : (decide (c.1.1 = (es.g.st P).tcur + 1) && !isHonestHdrPRNGBucket es.h c.1) = true <;>
            simpa [hw', hnf] using hdm)
      · rw [step_i5_eq_raw, MonadAttach.mem_support_bind] at hr
        rcases hr with ⟨r0, hr0, hr_eq⟩; simp only [support_pure, Set.mem_singleton_iff] at hr_eq
        subst hr_eq
        exact doomed_corrRaw_gen prng tL GameState.corrAllowed (hkF t) P hwin hvp_inv htr_inv
          hcur hmem hlt hr0

end Hop2bForgedHdr

/-- Hop 2b (`ForgedHdr` adjacent-epoch step): ideal PRNG (`b = true`) on `ForgedHdr` at epoch
`t` is bounded by real PRNG (`b = false`) on `ForgedHdr` at epoch `t + 1` for
`healEpoch tL ≤ t < qep + 1`. -/
theorem prng_branch_true_redPRNGAuthBucketHybridForgedHdr_le_succ_false_impl
    {KC Γ CCoins T I KR Sig K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)
    (tL : Option ℕ) (t : ℕ) (htLo : healEpoch tL ≤ t) (htHi : t < qep + 1)
    (A : SchemeAdversary Γ T Sig SS RS M CCoins E) :
    𝒟[PRFPRNG.branch prng true
        (redPRNGAuthBucketHybridForgedHdr cka prng fs lam Δcka qep tL t A)] {true} ≤
      𝒟[PRFPRNG.branch prng false
        (redPRNGAuthBucketHybridForgedHdr cka prng fs lam Δcka qep tL (t + 1) A)] {true} := by
  let _ := htHi
  refine prng_branch_true_redGen_le_succ_false cka prng fs lam Δcka qep tL t true
    (hooksPRNGBucketAuthForgedHdr cka prng fs Δcka qep tL t)
    (hooksPRNGBucketAuthForgedHdr cka prng fs Δcka qep tL (t + 1)) htLo A
    fun kc rL0 rR0 kVal hL0 hR0 spL0 spR0 hr0 hcL0 hcR0 hcrL0 hcrR0 hft0 htab0
      hbL0 hbR0 hσ0 _ hprf0 hprng0 hcorr0 => ?_
  refine runPBucketGen_le prng
    (hooksPRNGBucketAuthForgedHdr cka prng fs Δcka qep tL t)
    (hooksPRNGBucketAuthForgedHdr cka prng fs Δcka qep tL (t + 1))
    Δcka qep fs.maxSkip tL true (DoomedForgedGen tL) (SyncForgedHdr Δcka tL t)
    (fun _ hd => authOutBucket_eq_false_of_doomedGen hd)
    (fun q st sp hd => stepForgedHdr_doomed cka prng fs Δcka qep tL t q st sp hd)
    (fun stL _ stR _ ⟨hsync, hwinEp, _⟩ => by
      rcases stL with ⟨esL, wL⟩; rcases stR with ⟨esR, wR⟩
      dsimp only at hsync hwinEp; subst hwinEp
      cases wL with
      | none => rfl
      | some tWin =>
        simp only [authOutBucket, hsync.abortL, hsync.abortR,
          eraseSt_win hsync.g_eq, eraseSt_authOK hsync.g_eq (2 + Δcka) tL tWin])
    (fun q _ _ _ _ hsf => leComp_stepForgedHdr cka prng fs Δcka qep tL t htLo q hsf)
    A ⟨⟨rfl, rfl, rfl,
      (fun P => by cases P <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl,
        by dsimp only [mkParties]; simpa [spPinStepGen] using hr0.toOpt⟩),
      (fun _ => by dsimp only [authStOps]; rw [hcL0, hcR0]; exact Or.inl ⟨rfl, rfl⟩),
      (fun _ _ => by dsimp only [authStOps]; rw [hcL0, hcR0]; exact ⟨rfl, rfl⟩),
      hft0, htab0, hbL0, hbR0, (by simpa using hσ0), (fun _ => hprf0), hprng0,
      (fun hle _ => hcorr0 (by simpa using hle)),
      (fun _ h => by cases h), (fun _ h => by cases h), (fun _ _ h => by simp at h),
      (fun _ h => by cases h), (fun _ => by simp), (fun _ h => by simp at h),
      hcrL0, hcrR0, rfl⟩, rfl, fun _ => rfl⟩

end

end Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthHop2bForgedHdr

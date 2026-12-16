/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.FgGapDhCouplingD -- proof-setup: allow-public-import
import Computational.Proofs.SpecLemmas.Assumptions.KemCorrect
import ProofLib.Solvers
import VCVio.EvalDist.Monad.Basic

/-!
# Hop 4 (`G3 → G3.5`): Lazy Coupling and Session Partnering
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

private theorem any_map_cond_eq {α : Type} {xs : List α} {p g : α → Bool} {f : α → α}
    (hfg : ∀ x, g (f x) = g x) :
    (xs.map fun x => if p x then f x else x).any g = xs.any g := by
  rw [List.any_map]; congr 1; funext x; dsimp only [Function.comp_apply]
  cases p x <;> simp [hfg]

theorem relCoupled_testSession_setLazyView {S : Setup}
    (lst5 lst6 : KeyIndLazyState S) (adv' : KeyIndAdvCutoffState S)
    (kReal kRand : Bytes) (mkResp : DRKey → KeyIndResponse)
    (hAg : LazyTagCacheAgree lst5 lst6)
    (hRo5Eq : ∀ k, ro5KeyInView adv' k = ro5KeyInView lst5.adv k)
    (hPairNew : testedPairInView adv' kReal kRand = true)
    (hPairMono : ∀ r d, testedPairInView lst5.adv r d = true → testedPairInView adv' r d = true)
    (hPairSplit : lazyStop adv' = false → ∀ r d, testedPairInView adv' r d = true →
      testedPairInView lst5.adv r d = true ∨ (r = kReal ∧ d = kRand)) :
    RelCoupled
      (fun y5 y6 =>
        (y5.1 = y6.1 ∧ LazyTagCacheAgree y5.2 y6.2) ∨
        (lazyStop y5.2.adv = true ∧ lazyStop y6.2.adv = true))
      (runLazyPost false false S (.evalRand kRand mkResp) (setLazyView adv' lst5))
      (runLazyPost false false S (.evalRo kReal mkResp) (setLazyView adv' lst6)) := by
  by_cases hStop : lazyStop adv' = true
  · refine RelCoupled.of_support _ _ fun y5 hy5 y6 hy6 => Or.inr ⟨?_, ?_⟩ <;>
      rwa [lazyStop_runLazyPost_false_false _ _ ‹_›]
  · have hStopF : lazyStop adv' = false := Bool.eq_false_iff.mpr hStop
    have hTRNew : testedRealKeyInView adv' kReal = true :=
      testedRealKeyInView_of_testedPairInView adv' kReal kRand hPairNew
    have hTRdNew : testedRandKeyInView adv' kRand = true :=
      testedRandKeyInView_of_testedPairInView adv' kReal kRand hPairNew
    have hRealNotRo5 : ro5KeyInView lst5.adv kReal = false := by
      rw [← hRo5Eq kReal]
      cases h : ro5KeyInView adv' kReal
      · rfl
      · have hT := not_testedRealKeyInView_of_lazyStop_false_of_ro5KeyInView adv' kReal hStopF h
        rw [hT] at hTRNew; nomatch hTRNew
    rcases hAg with ⟨_, hRo5None, hRo6None, hRoEq, hRandNone, hPairEq⟩
    have hLookEq : lookupCache lst5.randCache kRand =
        lookupCache lst6.adv.shCr.base.roCache kReal := by
      cases hTR : testedRealKeyInView lst5.adv kReal
      · have hTRand : testedRandKeyInView lst5.adv kRand = false := by
          cases hRd : testedRandKeyInView lst5.adv kRand
          · rfl
          · rcases exists_testedPairInView_of_testedRandKeyInView lst5.adv kRand hRd with ⟨r0, hr0⟩
            have hBeq := testedPair_beq_eq_of_lazyStop_false adv' r0 kRand kReal kRand hStopF
              (hPairMono r0 kRand hr0) hPairNew
            simp only [beq_self_eq_true, beq_iff_eq] at hBeq; subst hBeq
            have hT0 := testedRealKeyInView_of_testedPairInView lst5.adv r0 kRand hr0
            rw [hTR] at hT0; nomatch hT0
        rw [hRandNone kRand hTRand, hRo6None kReal hRealNotRo5 hTR]
      · rcases exists_testedPairInView_of_testedRealKeyInView lst5.adv kReal hTR with ⟨d0, hd0⟩
        have hBeq := testedPair_beq_eq_of_lazyStop_false adv' kReal d0 kReal kRand hStopF
          (hPairMono kReal d0 hd0) hPairNew
        simp only [beq_self_eq_true] at hBeq
        have hd0Eq : d0 = kRand := beq_iff_eq.mp hBeq.symm
        subst hd0Eq; exact hPairEq kReal d0 hd0
    unfold runLazyPost CacheLens.eval
    simp only [randLens, roLens, setLazyView, roCache_withAdvRoCache, bind_assoc, pure_bind]
    refine (relCoupled_evalCache_of_lookup_eq
      lst5.randCache lst6.adv.shCr.base.roCache kRand kReal hLookEq).bind ?_
    rintro ⟨dk1, rand5'⟩ ⟨dk2, ro6'⟩ ⟨hDk, hEqNew, hRestRand, hRestRo⟩
    dsimp only at hDk hEqNew hRestRand hRestRo; subst hDk
    have hTRMono : ∀ q, testedRealKeyInView adv' q = false → testedRealKeyInView lst5.adv q = false := fun q hF => by
      cases h : testedRealKeyInView lst5.adv q; · rfl
      rcases exists_testedPairInView_of_testedRealKeyInView lst5.adv q h with ⟨d, hd⟩
      have hT := testedRealKeyInView_of_testedPairInView adv' q d (hPairMono q d hd); rw [hF] at hT; nomatch hT
    have hTRdMono : ∀ q, testedRandKeyInView adv' q = false → testedRandKeyInView lst5.adv q = false := fun q hF => by
      cases h : testedRandKeyInView lst5.adv q; · rfl
      rcases exists_testedPairInView_of_testedRandKeyInView lst5.adv q h with ⟨r, hr⟩
      have hT := testedRandKeyInView_of_testedPairInView adv' r q (hPairMono r q hr); rw [hF] at hT; nomatch hT
    have hNeOf : ∀ {f : Bytes → Bool} {k0 q : Bytes}, f k0 = true → f q = false → (k0 == q) = false :=
      fun {f k0 q} hT hF => by
        cases h : k0 == q
        · rfl
        · have : k0 = q := by cond_solve
          subst this; rw [hT] at hF; nomatch hF
    refine RelCoupled.of_pure (Or.inl ⟨rfl, rfl,
      fun q hF => by simp [hRo5Eq] at hF; exact hRo5None q hF,
      fun q hF hTF => by simp [hRo5Eq] at hF hTF ⊢; rw [hRestRo q (hNeOf hTRNew hTF)]; exact hRo6None q hF (hTRMono q hTF),
      fun q hTF => by simp at hTF ⊢; rw [hRestRo q (hNeOf hTRNew hTF)]; exact hRoEq q (hTRMono q hTF),
      fun q hRF => by simp at hRF; rw [hRestRand q (hNeOf hTRdNew hRF)]; exact hRandNone q (hTRdMono q hRF),
      fun r d hPT => by
        simp at hPT ⊢
        have hBeq := testedPair_beq_eq_of_lazyStop_false adv' kReal kRand r d hStopF hPairNew hPT
        by_cases hR : (kReal == r) = true
        · have hrEq := beq_iff_eq.mp hR; have hdEq := beq_iff_eq.mp (hBeq.symm.trans hR)
          subst hrEq; subst hdEq; exact hEqNew
        · have hneR := Bool.eq_false_iff.mpr hR
          rw [hRestRand d (hBeq.symm.trans hneR), hRestRo r hneR]
          rcases hPairSplit hStopF r d hPT with hOld | ⟨rfl, _⟩
          · exact hPairEq r d hOld
          · simp at hneR⟩)

/-- Monotone extension on `KeyIndAdvCutoffState S`. -/
@[expose] def ViewExtends {S : Setup} (adv adv' : KeyIndAdvCutoffState S) : Prop :=
  (∀ sec, adv.advRoLog.contains sec = true → adv'.advRoLog.contains sec = true) ∧
  (∀ s ∈ adv.shCr.base.sessions, ∃ s' ∈ adv'.shCr.base.sessions,
    s'.sid = s.sid ∧ s'.drKeyReal = s.drKeyReal ∧ s'.drKeyRand = s.drKeyRand ∧ s'.fresh = s.fresh ∧
    (s.tested = true → s'.tested = true) ∧ (s.revealed = true → s'.revealed = true)) ∧
  (∀ r ∈ adv.shCr.base.respSessions, ∃ r' ∈ adv'.shCr.base.respSessions,
    r'.sid = r.sid ∧ r'.drKeyReal = r.drKeyReal ∧ r'.drKeyRand = r.drKeyRand ∧
    r'.senderHonest = r.senderHonest ∧
    (r.tested = true → r'.tested = true) ∧ (r.revealed = true → r'.revealed = true))

theorem ViewExtends.refl {S : Setup} (adv : KeyIndAdvCutoffState S) : ViewExtends adv adv :=
  ⟨fun _ h => h,
   fun s hs => ⟨s, hs, rfl, rfl, rfl, rfl, id, id⟩,
   fun r hr => ⟨r, hr, rfl, rfl, rfl, rfl, id, id⟩⟩

theorem ViewExtends.of_eq_lists {S : Setup} (adv adv' : KeyIndAdvCutoffState S)
    (hLog : adv'.advRoLog = adv.advRoLog)
    (hSess : adv'.shCr.base.sessions = adv.shCr.base.sessions)
    (hResp : adv'.shCr.base.respSessions = adv.shCr.base.respSessions) :
    ViewExtends adv adv' :=
  ⟨fun _ h => hLog ▸ h,
   fun s hs => ⟨s, hSess ▸ hs, rfl, rfl, rfl, rfl, id, id⟩,
   fun r hr => ⟨r, hResp ▸ hr, rfl, rfl, rfl, rfl, id, id⟩⟩

theorem ro5KeyInView_mono_of_viewExtends {S : Setup} {adv adv' : KeyIndAdvCutoffState S}
    (hExt : ViewExtends adv adv') (sec : Bytes) (h : ro5KeyInView adv sec = true) :
    ro5KeyInView adv' sec = true := by
  rcases hExt with ⟨hLog, hSess, hResp⟩
  unfold ro5KeyInView at h ⊢
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h ⊢
  rcases h with (hL | ⟨s, hs, hFR, hKey⟩) | ⟨r, hr, hSR, hKey⟩
  · exact Or.inl (Or.inl (hLog sec hL))
  · rcases hSess s hs with ⟨s', hs', _, hReal, _, hFresh, _, hRev⟩
    exact Or.inl (Or.inr ⟨s', hs', hFR.imp (fun h => hFresh ▸ h) hRev, hReal ▸ hKey⟩)
  · rcases hResp r hr with ⟨r', hr', _, hReal, _, hHon, _, hRev⟩
    exact Or.inr ⟨r', hr', hSR.imp (fun h => hHon ▸ h) hRev, hReal ▸ hKey⟩

theorem testedPairInView_mono_of_viewExtends {S : Setup} {adv adv' : KeyIndAdvCutoffState S}
    (hExt : ViewExtends adv adv') (kReal kRand : Bytes) (h : testedPairInView adv kReal kRand = true) :
    testedPairInView adv' kReal kRand = true := by
  rcases hExt with ⟨_, hSess, hResp⟩
  unfold testedPairInView at h ⊢
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h ⊢
  rcases h with ⟨s, hs, ⟨ht, hR⟩, hRd⟩ | ⟨r, hr, ⟨ht, hR⟩, hRd⟩
  · rcases hSess s hs with ⟨s', hs', _, hReal, hRand, _, hTest, _⟩
    exact Or.inl ⟨s', hs', ⟨hTest ht, hReal ▸ hR⟩, hRand ▸ hRd⟩
  · rcases hResp r hr with ⟨r', hr', _, hReal, hRand, _, hTest, _⟩
    exact Or.inr ⟨r', hr', ⟨hTest ht, hReal ▸ hR⟩, hRand ▸ hRd⟩

theorem lazyStop_mono_of_viewExtends {S : Setup} {adv adv' : KeyIndAdvCutoffState S}
    (hExt : ViewExtends adv adv') (h : lazyStop adv = true) :
    lazyStop adv' = true := by
  have hRo5 := ro5KeyInView_mono_of_viewExtends hExt
  rcases hExt with ⟨_, hSess, hResp⟩
  unfold lazyStop at h ⊢
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h ⊢
  rcases h with ((⟨s, hs, ht, hR5⟩ | ⟨r, hr, ht, hR5⟩) | ⟨s1, hs1, ht1, hS2⟩) |
    ⟨r1, hr1, ht1, r2, hr2, ht2, hCond⟩
  · rcases hSess s hs with ⟨s', hs', _, hReal, _, _, hTest, _⟩
    exact Or.inl (Or.inl (Or.inl ⟨s', hs', hTest ht, hReal ▸ hRo5 _ hR5⟩))
  · rcases hResp r hr with ⟨r', hr', _, hReal, _, _, hTest, _⟩
    exact Or.inl (Or.inl (Or.inr ⟨r', hr', hTest ht, hReal ▸ hRo5 _ hR5⟩))
  · rcases hSess s1 hs1 with ⟨s1', hs1', hSid1, hReal1, hRand1, _, hTest1, _⟩
    refine Or.inl (Or.inr ⟨s1', hs1', hTest1 ht1, ?_⟩)
    rcases hS2 with ⟨s2, hs2, ht2, hCond⟩ | ⟨r2, hr2, ht2, hCond⟩
    · rcases hSess s2 hs2 with ⟨s2', hs2', hSid2, hReal2, hRand2, _, hTest2, _⟩
      exact Or.inl ⟨s2', hs2', hTest2 ht2,
        by rw [hSid1, hSid2, hReal1, hReal2, hRand1, hRand2]; exact hCond⟩
    · rcases hResp r2 hr2 with ⟨r2', hr2', _, hReal2, hRand2, _, hTest2, _⟩
      exact Or.inr ⟨r2', hr2', hTest2 ht2, by rw [hReal1, hReal2, hRand1, hRand2]; exact hCond⟩
  · rcases hResp r1 hr1 with ⟨r1', hr1', hSid1, hReal1, hRand1, _, hTest1, _⟩
    rcases hResp r2 hr2 with ⟨r2', hr2', hSid2, hReal2, hRand2, _, hTest2, _⟩
    exact Or.inr ⟨r1', hr1', hTest1 ht1, r2', hr2', hTest2 ht2,
      by rw [hSid1, hSid2, hReal1, hReal2, hRand1, hRand2]; exact hCond⟩

/-- Unified postcondition for every non-`testSession` query in `tagStepView`. -/
@[expose] def ValidNonTestTagStep {S : Setup} (adv : KeyIndAdvCutoffState S)
    (post : LazyPost) (adv' : KeyIndAdvCutoffState S) : Prop :=
  ViewExtends adv adv' ∧
  (∀ k, testedRealKeyInView adv' k = testedRealKeyInView adv k) ∧
  (∀ kRand, testedRandKeyInView adv' kRand = testedRandKeyInView adv kRand) ∧
  (∀ r d, testedPairInView adv' r d = testedPairInView adv r d) ∧
  ((∃ resp, post = .done resp) ∨
   (∃ freshResp unfreshResp secrets pid?, post = .handshake true freshResp unfreshResp secrets pid?) ∨
   (∃ sec mkResp, post = .evalRo sec mkResp ∧ ro5KeyInView adv' sec = true) ∨
   (∃ freshResp unfreshResp sec pid?, post = .handshake false freshResp unfreshResp sec pid? ∧
     ro5KeyInView adv' sec = true))

theorem relCoupled_runLazyPost_of_validNonTestTagStep {S : Setup}
    (lst5 lst6 : KeyIndLazyState S) (post : LazyPost) (adv' : KeyIndAdvCutoffState S)
    (hAg : LazyTagCacheAgree lst5 lst6)
    (hStep : ValidNonTestTagStep (getLazyView lst5) post adv') :
    RelCoupled
      (fun y5 y6 =>
        (y5.1 = y6.1 ∧ LazyTagCacheAgree y5.2 y6.2) ∨
        (lazyStop y5.2.adv = true ∧ lazyStop y6.2.adv = true))
      (runLazyPost false false S post (setLazyView adv' lst5))
      (runLazyPost false false S post (setLazyView adv' lst6)) := by
  rcases hStep with ⟨hExt, hTR, hTRd, hTP, hPost⟩
  have hRo5Mono := ro5KeyInView_mono_of_viewExtends hExt
  rcases hPost with ⟨resp, rfl⟩ | ⟨freshResp, unfreshResp, secrets, pid?, rfl⟩ |
    ⟨sec, mkResp, rfl, hSecIn⟩ | ⟨freshResp, unfreshResp, sec, pid?, rfl, hSecIn⟩
  · exact RelCoupled.of_pure (Or.inl ⟨rfl,
      lazyTagCacheAgree_setLazyView_of_noCache lst5 lst6 adv' hAg hRo5Mono hTR hTRd hTP⟩)
  · have hH : ∀ lst, runLazyPost false false S (.handshake true freshResp unfreshResp secrets pid?) lst =
        pure (freshResp, lst) := fun _ => by cases pid? <;> rfl
    rw [hH, hH]
    exact RelCoupled.of_pure (Or.inl ⟨rfl,
      lazyTagCacheAgree_setLazyView_of_noCache lst5 lst6 adv' hAg hRo5Mono hTR hTRd hTP⟩)
  · exact relCoupled_evalRo_setLazyView lst5 lst6 adv' sec mkResp hAg hSecIn hRo5Mono hTR hTRd hTP
  · have hH : ∀ lst, runLazyPost false false S (.handshake false freshResp unfreshResp sec pid?) lst =
        runLazyPost false false S (.evalRo sec unfreshResp) lst := fun _ => by cases pid? <;> rfl
    rw [hH, hH]
    exact relCoupled_evalRo_setLazyView lst5 lst6 adv' sec unfreshResp hAg hSecIn hRo5Mono hTR hTRd hTP

theorem ValidNonTestTagStep.of_eq_lists {S : Setup}
    (adv adv' : KeyIndAdvCutoffState S) (resp : KeyIndResponse)
    (hLog : adv'.advRoLog = adv.advRoLog)
    (hSess : adv'.shCr.base.sessions = adv.shCr.base.sessions)
    (hResp : adv'.shCr.base.respSessions = adv.shCr.base.respSessions) :
    ValidNonTestTagStep adv (.done resp) adv' :=
  ⟨ViewExtends.of_eq_lists adv adv' hLog hSess hResp,
   fun _ => by unfold testedRealKeyInView; rw [hSess, hResp],
   fun _ => by unfold testedRandKeyInView; rw [hSess, hResp],
   fun _ _ => by unfold testedPairInView; rw [hSess, hResp],
   Or.inl ⟨resp, rfl⟩⟩

private theorem ValidNonTestTagStep.refl_done {S : Setup}
    (adv : KeyIndAdvCutoffState S) (resp : KeyIndResponse) :
    ValidNonTestTagStep adv (.done resp) adv :=
  ValidNonTestTagStep.of_eq_lists adv adv resp rfl rfl rfl

private theorem ValidNonTestTagStep.of_cons_handshake {S : Setup}
    (adv adv' : KeyIndAdvCutoffState S) (isHonest : Bool) (freshResp : KeyIndResponse)
    (unfreshResp : DRKey → KeyIndResponse) (secrets : Bytes) (pid? : Option Bytes)
    (hExt : ViewExtends adv adv')
    (hTR : ∀ k, testedRealKeyInView adv' k = testedRealKeyInView adv k)
    (hTRd : ∀ k, testedRandKeyInView adv' k = testedRandKeyInView adv k)
    (hTP : ∀ r d, testedPairInView adv' r d = testedPairInView adv r d)
    (hRo5 : isHonest = false → ro5KeyInView adv' secrets = true) :
    ValidNonTestTagStep adv (.handshake isHonest freshResp unfreshResp secrets pid?) adv' := by
  refine ⟨hExt, hTR, hTRd, hTP, ?_⟩
  cases isHonest
  · exact Or.inr (Or.inr (Or.inr ⟨freshResp, unfreshResp, secrets, pid?, rfl, hRo5 rfl⟩))
  · exact Or.inr (Or.inl ⟨freshResp, unfreshResp, secrets, pid?, rfl⟩)

private theorem validNonTestTagStep_of_tagStepInitiate {S : Setup} (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput)
    (adv : KeyIndAdvCutoffState S) {y : LazyPost × KeyIndAdvCutoffState S}
    (hy : y ∈ support (tagStepInitiate S P sid u bundle adv)) :
    ValidNonTestTagStep adv y.1 y.2 := by
  unfold tagStepInitiate at hy; dsimp only at hy
  cases hPre : preCheckKeyInd S P sid u bundle adv.shCr.base with
  | none => rw [hPre] at hy; supp_norm; subst hy; exact .refl_done adv .noneResp
  | some uEntry =>
    rw [hPre] at hy; simp only [MonadAttach.mem_support_bind] at hy
    rcases hy with ⟨ekASk, _, kemCoins, _, hy⟩
    split_ifs at hy
    · supp_norm; subst hy; exact .refl_done adv .noneResp
    · cases hKem : P.kemEncaps bundle.pqspkB kemCoins with
      | none =>
        rw [hKem] at hy; supp_norm; subst hy; exact .of_eq_lists adv _ .noneResp rfl rfl rfl
      | some p =>
        rcases p with ⟨ss, kemCt⟩; rw [hKem] at hy; supp_norm; subst hy
        refine .of_cons_handshake adv _ _ _ _ _ _
          ⟨fun _ h => h, fun s hs => ⟨s, List.mem_cons_of_mem _ hs, rfl, rfl, rfl, rfl, id, id⟩,
           fun r hr => ⟨r, hr, rfl, rfl, rfl, rfl, id, id⟩⟩
          (fun _ => by unfold testedRealKeyInView; simp [applyShCrFinish])
          (fun _ => by unfold testedRandKeyInView; simp [applyShCrFinish])
          (fun _ _ => by unfold testedPairInView; simp [applyShCrFinish]) fun h => ?_
        have hF : (isHonestUncorruptedPeer P adv.shCr.base.principals bundle.ikB).isSome = false := by
          unfold isHonestUncorruptedPeer; cases hP : findHonestPrincipal P adv.shCr.base.principals bundle.ikB
          · rfl
          · rw [hP] at h; nomatch h
        unfold ro5KeyInView; simp [applyShCrFinish, hF]

private theorem validNonTestTagStep_of_tagStepAcceptCore {S : Setup} (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (sid : SessionId S) (hdr : HandshakeHdr)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (opkSk? opkPk? : Option Bytes)
    (opkEntries' : List ((Nat × Nat × Nat) × OpkEntry)) (usedOPK' usedNoOPK' : List (Nat × Nat × Nat))
    (adv : KeyIndAdvCutoffState S) {y : LazyPost × KeyIndAdvCutoffState S}
    (hy : y ∈ support (tagStepAcceptCore S P k j sid hdr kEntry bEntry opkSk? opkPk? opkEntries' usedOPK' usedNoOPK' adv)) :
    ValidNonTestTagStep adv y.1 y.2 := by
  unfold tagStepAcceptCore at hy; dsimp only at hy
  split at hy; · (supp_norm; subst hy; exact .refl_done adv .noneResp)
  split at hy; · (supp_norm; subst hy; exact .refl_done adv .noneResp)
  supp_norm; subst hy
  exact .of_cons_handshake adv _ _ _ _ _ _
    ⟨fun _ h => h, fun s hs => ⟨s, hs, rfl, rfl, rfl, rfl, id, id⟩,
     fun r hr => ⟨r, List.mem_cons_of_mem _ hr, rfl, rfl, rfl, rfl, id, id⟩⟩
    (fun _ => by unfold testedRealKeyInView; simp) (fun _ => by unfold testedRandKeyInView; simp)
    (fun _ _ => by unfold testedPairInView; simp) (fun h => by unfold ro5KeyInView; simp [h])

private theorem validNonTestTagStep_of_tagStepRevealSessionKey {S : Setup}
    (sid : SessionId S) (adv : KeyIndAdvCutoffState S) {y : LazyPost × KeyIndAdvCutoffState S}
    (hy : y ∈ support (tagStepRevealSessionKey S sid adv)) :
    ValidNonTestTagStep adv y.1 y.2 := by
  unfold tagStepRevealSessionKey at hy; dsimp only at hy
  have hMk : ∀ (adv' : KeyIndAdvCutoffState S) (sec : Bytes),
      ViewExtends adv adv' →
      (∀ k, testedRealKeyInView adv' k = testedRealKeyInView adv k) →
      (∀ k, testedRandKeyInView adv' k = testedRandKeyInView adv k) →
      (∀ r d, testedPairInView adv' r d = testedPairInView adv r d) →
      ro5KeyInView adv' sec = true →
      ValidNonTestTagStep adv (.evalRo sec .drKeyResp) adv' :=
    fun _ sec hE h1 h2 h3 hR => ⟨hE, h1, h2, h3, Or.inr (Or.inr (Or.inl ⟨sec, .drKeyResp, rfl, hR⟩))⟩
  cases hFindS : adv.shCr.base.sessions.find? (fun e => e.sid == sid) with
  | some e =>
    simp only [hFindS] at hy; split_ifs at hy <;> (simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy)
    · exact .refl_done adv .noneResp
    · have hSid : (e.sid == sid) = true := List.find?_some (p := fun e : KeyIndInitiatorEntry S => e.sid == sid) hFindS
      refine hMk _ _ ⟨fun _ h => h,
        fun s hs => ⟨_, List.mem_map_of_mem hs, by cases s.sid == sid <;> simp⟩,
        fun r hr => ⟨r, hr, rfl, rfl, rfl, rfl, id, id⟩⟩
        (fun _ => by unfold testedRealKeyInView; dsimp only; rw [any_map_cond_eq]; intro _; rfl)
        (fun _ => by unfold testedRandKeyInView; dsimp only; rw [any_map_cond_eq]; intro _; rfl)
        (fun _ _ => by unfold testedPairInView; dsimp only; rw [any_map_cond_eq]; intro _; rfl) ?_
      unfold ro5KeyInView; simp only [Bool.or_eq_true, List.any_eq_true]
      exact Or.inl (Or.inr ⟨_, List.mem_map_of_mem (List.mem_of_find?_eq_some hFindS), by simp [hSid]⟩)
  | none =>
    simp only [hFindS] at hy
    cases hFindR : adv.shCr.base.respSessions.find? (fun r => r.sid == sid) with
    | none => simp only [hFindR] at hy; supp_norm; subst hy; exact .refl_done adv .noneResp
    | some r =>
      simp only [hFindR] at hy; split_ifs at hy <;> (simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy)
      · exact .refl_done adv .noneResp
      · have hSid : (r.sid == sid) = true := List.find?_some (p := fun r : KeyIndRespEntry S => r.sid == sid) hFindR
        refine hMk _ _ ⟨fun _ h => h, fun s hs => ⟨s, hs, rfl, rfl, rfl, rfl, id, id⟩,
          fun x hx => ⟨_, List.mem_map_of_mem hx, by cases x.sid == sid <;> simp⟩⟩
          (fun _ => by unfold testedRealKeyInView; dsimp only; rw [any_map_cond_eq]; intro _; rfl)
          (fun _ => by unfold testedRandKeyInView; dsimp only; rw [any_map_cond_eq]; intro _; rfl)
          (fun _ _ => by unfold testedPairInView; dsimp only; rw [any_map_cond_eq]; intro _; rfl) ?_
        unfold ro5KeyInView; simp only [Bool.or_eq_true, List.any_eq_true]
        exact Or.inr ⟨_, List.mem_map_of_mem (List.mem_of_find?_eq_some hFindR), by simp [hSid]⟩

private theorem validNonTestTagStep_of_simple {S : Setup} (P : Primitives)
    (q : KeyIndQuery S) (hSimple : IsSimpleKeyIndQuery q)
    (adv : KeyIndAdvCutoffState S) {y : LazyPost × KeyIndAdvCutoffState S}
    (hy : y ∈ support (do
      let (r, adv') ← (pqxdhKeyIndAdvG3Impl S P q).run adv
      return (.done r, adv'))) :
    ValidNonTestTagStep adv y.1 y.2 := by
  have hRun : (pqxdhKeyIndAdvG3Impl S P q).run adv =
      (do let (r, base') ← (pqxdhKeyIndImpl true S P q).run adv.shCr.base
          return (r, { adv with shCr := { adv.shCr with base := base' } })) := by
    rcases hSimple with ⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨u, j, rfl⟩ | ⟨u, j, o, rfl⟩ | rfl | ⟨sk, rfl⟩ | ⟨u, j, rfl⟩ <;>
      (simp [pqxdhKeyIndAdvG3Impl, liftKeyIndAdvShCr, pqxdhKeyIndShCrImpl,
        liftKeyIndShCrBase, liftShCrBase, runKeyIndShCrGenSPK, runShCrGenSPKGeneric,
        genSpkBaseGeneric, pqxdhKeyIndImpl, StateT.run]; rfl)
  rw [hRun] at hy
  simp only [bind_assoc, pure_bind, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hy
  rcases hy with ⟨⟨r, base'⟩, hBase, rfl⟩
  let proj := fun s : KeyIndState S => (s.sessions, s.respSessions)
  have hp : PreservesAt proj adv.shCr.base (pqxdhKeyIndImpl true S P q) := by
    rcases hSimple with ⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨u, j, rfl⟩ | ⟨u, j, o, rfl⟩ | rfl | ⟨sk, rfl⟩ | ⟨u, j, rfl⟩ <;>
    · unfold pqxdhKeyIndImpl; dsimp only
      repeat (first
        | with_reducible apply PreservesAt.pure
        | with_reducible apply PreservesAt.get_bind
        | (with_reducible apply PreservesAt.liftM_bind; intro _)
        | ((with_reducible apply PreservesAt.set_bind); rfl)
        | split)
  have hEq := hp (r, base') hBase
  exact .of_eq_lists adv _ r rfl (congrArg Prod.fst hEq) (congrArg Prod.snd hEq)

theorem validNonTestTagStep_of_tagStepView {S : Setup} (testReal : Bool) (P : Primitives)
    (q : KeyIndQuery S) (hNeTest : ∀ sid, q ≠ .testSession sid)
    (adv : KeyIndAdvCutoffState S) {y : LazyPost × KeyIndAdvCutoffState S}
    (hy : y ∈ support (tagStepView testReal S P q adv)) :
    ValidNonTestTagStep adv y.1 y.2 := by
  cases q with
  | testSession sid => exact False.elim (hNeTest sid rfl)
  | initiateOPK u i bundle =>
    dsimp only [tagStepView] at hy; split_ifs at hy
    · supp_norm; subst hy; exact .refl_done adv .noneResp
    · exact validNonTestTagStep_of_tagStepInitiate P (.sendOPK u i) u bundle adv hy
  | initiateNoOPK u i bundle =>
    dsimp only [tagStepView] at hy; split_ifs at hy
    · supp_norm; subst hy; exact .refl_done adv .noneResp
    · exact validNonTestTagStep_of_tagStepInitiate P (.sendNoOPK u i) u bundle adv hy
  | acceptOPK k j o hdr =>
    dsimp only [tagStepView, tagStepAcceptOPK] at hy
    split_ifs at hy <;> try (supp_norm; subst hy; exact .refl_done adv .noneResp)
    split at hy; · (supp_norm; subst hy; exact .refl_done adv .noneResp)
    split at hy; · (supp_norm; subst hy; exact .refl_done adv .noneResp)
    split at hy; · (supp_norm; subst hy; exact .refl_done adv .noneResp)
    split_ifs at hy; · (supp_norm; subst hy; exact .refl_done adv .noneResp)
    exact validNonTestTagStep_of_tagStepAcceptCore P k j _ hdr _ _ _ _ _ _ _ adv hy
  | acceptNoOPK k j l hdr =>
    dsimp only [tagStepView, tagStepAcceptNoOPK] at hy
    split_ifs at hy <;> try (supp_norm; subst hy; exact .refl_done adv .noneResp)
    split at hy; · (supp_norm; subst hy; exact .refl_done adv .noneResp)
    split at hy; · (supp_norm; subst hy; exact .refl_done adv .noneResp)
    exact validNonTestTagStep_of_tagStepAcceptCore P k j _ hdr _ _ _ _ _ _ _ adv hy
  | revealSessionKey sid => exact validNonTestTagStep_of_tagStepRevealSessionKey sid adv hy
  | roQuery sec =>
    dsimp only [tagStepView] at hy; supp_norm; subst hy
    exact ⟨⟨fun _ hk => by simp at hk ⊢; exact Or.inr hk,
      fun s hs => ⟨s, hs, rfl, rfl, rfl, rfl, id, id⟩,
      fun r hr => ⟨r, hr, rfl, rfl, rfl, rfl, id, id⟩⟩,
      fun _ => rfl, fun _ => rfl, fun _ _ => rfl,
      Or.inr (Or.inr (Or.inl ⟨sec, .drKeyResp, rfl, by unfold ro5KeyInView; simp⟩))⟩
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | revealDhSecrets | registerKey _ | revealSpkSk _ _ =>
    exact validNonTestTagStep_of_simple P _ (by simp [IsSimpleKeyIndQuery]) adv hy

theorem viewExtends_of_tagStepTestSession {S : Setup} (testReal : Bool)
    (sid : SessionId S) (adv : KeyIndAdvCutoffState S) {y : LazyPost × KeyIndAdvCutoffState S}
    (hy : y ∈ support (tagStepTestSession testReal S sid adv)) :
    ViewExtends adv y.2 := by
  unfold tagStepTestSession at hy; dsimp only at hy
  rcases Bool.eq_false_or_eq_true (!isKeyIndSessionTestable adv.shCr.base sid) with hT | hT <;>
    simp only [hT, ↓reduceIte, Bool.false_eq_true] at hy
  · supp_norm; subst hy; exact ViewExtends.refl adv
  · cases hFindS : adv.shCr.base.sessions.find? (fun e => e.sid == sid) with
    | some _ =>
      simp only [hFindS] at hy; cases testReal <;>
      · simp only [↓reduceIte, Bool.false_eq_true, support_pure, Set.mem_singleton_iff] at hy; subst hy
        exact ⟨fun _ h => h, fun s hs => ⟨_, List.mem_map_of_mem hs, by cases s.sid == sid <;> simp⟩,
          fun r hr => ⟨r, hr, rfl, rfl, rfl, rfl, id, id⟩⟩
    | none =>
      simp only [hFindS] at hy
      cases hFindR : adv.shCr.base.respSessions.find? (fun r => r.sid == sid) with
      | none => simp only [hFindR] at hy; supp_norm; subst hy; exact ViewExtends.refl adv
      | some _ =>
        simp only [hFindR] at hy; cases testReal <;>
        · simp only [↓reduceIte, Bool.false_eq_true, support_pure, Set.mem_singleton_iff] at hy; subst hy
          exact ⟨fun _ h => h, fun s hs => ⟨s, hs, rfl, rfl, rfl, rfl, id, id⟩,
            fun x hx => ⟨_, List.mem_map_of_mem hx, by cases x.sid == sid <;> simp⟩⟩

theorem relCoupled_tagStepTestSession {S : Setup} (P : Primitives) (sid : SessionId S)
    (lst5 lst6 : KeyIndLazyState S) (hAg : LazyTagCacheAgree lst5 lst6) :
    RelCoupled
      (fun y5 y6 =>
        (y5.1 = y6.1 ∧ LazyTagCacheAgree y5.2 y6.2) ∨
        (lazyStop y5.2.adv = true ∧ lazyStop y6.2.adv = true))
      ((pqxdhKeyIndAdvTagImpl false false false S P (.testSession sid)).run lst5)
      ((pqxdhKeyIndAdvTagImpl false false true S P (.testSession sid)).run lst6) := by
  dsimp only [pqxdhKeyIndAdvTagImpl, mkLazyKeyIndImpl, liftTagView, tagStepView, StateT.run_mk]
  simp only [bind_assoc, pure_bind]; rw [← hAg.1]
  set v := getLazyView lst5
  unfold tagStepTestSession; dsimp only
  have hPure : RelCoupled (fun y5 y6 => (y5.1 = y6.1 ∧ LazyTagCacheAgree y5.2 y6.2) ∨
      (lazyStop y5.2.adv = true ∧ lazyStop y6.2.adv = true))
      (runLazyPost false false S (.done .noneResp) (setLazyView v lst5))
      (runLazyPost false false S (.done .noneResp) (setLazyView v lst6)) :=
    RelCoupled.of_pure (Or.inl ⟨rfl, lazyTagCacheAgree_setLazyView_of_noCache lst5 lst6 v hAg
      (fun _ h => h) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)⟩)
  by_cases hFresh : (!isKeyIndSessionTestable v.shCr.base sid) = true
  · simp only [hFresh, ↓reduceIte, pure_bind]; exact hPure
  · simp only [hFresh, Bool.false_eq_true, ↓reduceIte]
    cases hFindS : v.shCr.base.sessions.find? (fun e => e.sid == sid) with
    | some e =>
      simp only [pure_bind]
      let fS : KeyIndInitiatorEntry S → KeyIndInitiatorEntry S := fun s => if s.sid == sid then { s with tested := true } else s
      let adv' : KeyIndAdvCutoffState S := { v with shCr := { v.shCr with base := { v.shCr.base with sessions := v.shCr.base.sessions.map fS } } }
      have heSid : (e.sid == sid) = true := List.find?_some (p := fun e : KeyIndInitiatorEntry S => e.sid == sid) hFindS
      have he'Mem : { e with tested := true } ∈ adv'.shCr.base.sessions :=
        List.mem_map.mpr ⟨e, List.mem_of_find?_eq_some hFindS, by simp only [fS, heSid, ↓reduceIte]⟩
      refine relCoupled_testSession_setLazyView lst5 lst6 adv' e.drKeyReal.rootKey e.drKeyRand.rootKey .drKeyResp hAg
        (fun _ => by unfold ro5KeyInView; dsimp only [adv', v, fS, getLazyView, withAdvRoCache, withShCrRoCache, withBaseRoCache]; rw [any_map_cond_eq]; intro _; rfl)
        (by simp only [testedPairInView, Bool.or_eq_true, List.any_eq_true]; exact Or.inl ⟨_, he'Mem, by simp⟩)
        (testedPairInView_mono_of_viewExtends ⟨fun _ h => h,
          fun s hs => ⟨fS s, List.mem_map_of_mem hs, by dsimp only [fS]; cases s.sid == sid <;> simp⟩,
          fun r hr => ⟨r, hr, rfl, rfl, rfl, rfl, id, id⟩⟩) (fun hStopF _ _ hPT => ?_)
      simp only [testedPairInView, adv', Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hPT ⊢
      rcases hPT with ⟨_, hs', ⟨ht', rfl⟩, rfl⟩ | ⟨r', hr', ⟨ht', rfl⟩, rfl⟩
      · rcases List.mem_map.mp hs' with ⟨s, hs, hEqS⟩
        by_cases hSidS : (s.sid == sid) = true
        · simp only [fS, hSidS, ↓reduceIte] at hEqS; subst hEqS
          exact Or.inr (tested_same_sid_keys_eq_of_lazyStop_false_sessions adv' _ { e with tested := true } hStopF
            (List.mem_map.mpr ⟨s, hs, by simp only [fS, hSidS, ↓reduceIte]⟩) rfl he'Mem rfl ((beq_iff_eq.mp hSidS).trans (beq_iff_eq.mp heSid).symm))
        · simp only [fS, hSidS, Bool.false_eq_true, ↓reduceIte] at hEqS; subst hEqS
          exact Or.inl (Or.inl ⟨s, hs, ⟨ht', rfl⟩, rfl⟩)
      · exact Or.inl (Or.inr ⟨r', hr', ⟨ht', rfl⟩, rfl⟩)
    | none =>
      cases hFindR : v.shCr.base.respSessions.find? (fun r => r.sid == sid) with
      | none => simp only [pure_bind]; exact hPure
      | some r =>
        simp only [pure_bind]
        let fR : KeyIndRespEntry S → KeyIndRespEntry S := fun x => if x.sid == sid then { x with tested := true } else x
        let adv' : KeyIndAdvCutoffState S := { v with shCr := { v.shCr with base := { v.shCr.base with respSessions := v.shCr.base.respSessions.map fR } } }
        have hrSid : (r.sid == sid) = true := List.find?_some (p := fun r : KeyIndRespEntry S => r.sid == sid) hFindR
        have hr'Mem : { r with tested := true } ∈ adv'.shCr.base.respSessions :=
          List.mem_map.mpr ⟨r, List.mem_of_find?_eq_some hFindR, by simp only [fR, hrSid, ↓reduceIte]⟩
        refine relCoupled_testSession_setLazyView lst5 lst6 adv' r.drKeyReal.rootKey r.drKeyRand.rootKey .drKeyResp hAg
          (fun _ => by unfold ro5KeyInView; dsimp only [adv', v, fR, getLazyView, withAdvRoCache, withShCrRoCache, withBaseRoCache]; rw [any_map_cond_eq]; intro _; rfl)
          (by simp only [testedPairInView, Bool.or_eq_true, List.any_eq_true]; exact Or.inr ⟨_, hr'Mem, by simp⟩)
          (testedPairInView_mono_of_viewExtends ⟨fun _ h => h, fun s hs => ⟨s, hs, rfl, rfl, rfl, rfl, id, id⟩,
            fun x hx => ⟨fR x, List.mem_map_of_mem hx, by dsimp only [fR]; cases x.sid == sid <;> simp⟩⟩) (fun hStopF _ _ hPT => ?_)
        simp only [testedPairInView, adv', Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hPT ⊢
        rcases hPT with ⟨s', hs', ⟨ht', rfl⟩, rfl⟩ | ⟨_, hx', ⟨ht', rfl⟩, rfl⟩
        · exact Or.inl (Or.inl ⟨s', hs', ⟨ht', rfl⟩, rfl⟩)
        · rcases List.mem_map.mp hx' with ⟨x, hx, hEqX⟩
          by_cases hSidX : (x.sid == sid) = true
          · simp only [fR, hSidX, ↓reduceIte] at hEqX; subst hEqX
            exact Or.inr (tested_same_sid_keys_eq_of_lazyStop_false_respSessions adv' _ { r with tested := true } hStopF
              (List.mem_map.mpr ⟨x, hx, by simp only [fR, hSidX, ↓reduceIte]⟩) rfl hr'Mem rfl ((beq_iff_eq.mp hSidX).trans (beq_iff_eq.mp hrSid).symm))
          · simp only [fR, hSidX, Bool.false_eq_true, ↓reduceIte] at hEqX; subst hEqX
            exact Or.inl (Or.inr ⟨x, hx, ⟨ht', rfl⟩, rfl⟩)

theorem x25519_comm_of_pow8_eq (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P)
    (a sk pk : Bytes) (hpow : P.pow8 pk = P.pow8 (P.x25519Base sk)) :
    P.x25519 a pk = P.x25519 sk (P.x25519Base a) := by
  rw [hP.x25519_pow8_congr a pk (P.x25519Base sk)
        (hP.pow8_base_len pk sk hpow) (hP.x25519Base_len sk) hpow,
      hP.toWellFormedPrimitivesδ.x25519_comm a sk]

private theorem pow8_eq_of_x25519_eq_base (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P)
    {ek sk1 pk1 sk2 pk2 ek2 : Bytes}
    (hekLen : ek.length = 32) (hek2 : ek2 = P.x25519Base ek)
    (hPow1 : P.pow8 pk1 = P.pow8 (P.x25519Base sk1)) (hPk2 : pk2 = P.x25519Base sk2)
    (hDh : P.x25519 ek pk1 = P.x25519 sk2 ek2) :
    P.pow8 pk1 = P.pow8 pk2 := by
  have hw := hP.toWellFormedPrimitivesδ
  have h1 : P.x25519 ek pk1 = P.x25519 ek (P.x25519Base sk1) :=
    hP.x25519_pow8_congr ek pk1 (P.x25519Base sk1)
      (hP.pow8_base_len pk1 sk1 hPow1) (hw.x25519Base_len sk1) hPow1
  rw [h1, hek2, hw.x25519_comm sk2 ek] at hDh
  rw [hPow1, hP.x25519_inj_pow8 ek _ _ hekLen (hw.x25519Base_len sk1) (hw.x25519Base_len sk2) hDh,
    ← hPk2]

theorem nodup_of_hasDuplicateBytes_eq_false :
    ∀ (L : List Bytes), hasDuplicateBytes L = false → L.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [hasDuplicateBytes, Bool.or_eq_false_iff] at h
    exact List.nodup_cons.mpr ⟨fun hm => (by rw [List.contains_iff_mem.mpr hm] at h; nomatch h.1),
      nodup_of_hasDuplicateBytes_eq_false xs h.2⟩

theorem eq_of_nodup_map {α β : Type} (f : α → β) {L : List α}
    (hNodup : (L.map f).Nodup) {a b : α} (ha : a ∈ L) (hb : b ∈ L) (hEq : f a = f b) :
    a = b := by
  induction L with
  | nil => nomatch ha
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hNodup
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact False.elim (hNodup.1 (hEq ▸ List.mem_map_of_mem hb'))
    · exact False.elim (hNodup.1 (hEq.symm ▸ List.mem_map_of_mem ha'))
    · exact ih hNodup.2 ha' hb'

private theorem nodup_spkBundles_of_hasEcPkCollisionKeyInd_false {S : Setup} (P : Primitives)
    (st : KeyIndState S) (hNoEc : hasEcPkCollisionKeyInd P st = false) :
    (st.spkBundles.map (fun (_, b) => P.pow8 b.spkPk)).Nodup := by
  have hNodup := nodup_of_hasDuplicateBytes_eq_false _ (Bool.or_eq_false_iff.mp hNoEc).1
  unfold allHonestEcPksKeyInd HasKeyIndState.toKeyIndState instHasKeyIndStateKeyIndState at hNodup
  dsimp only at hNodup
  exact (((List.nodup_append.mp hNodup).1 |> List.nodup_append.mp).1 |> List.nodup_append.mp).2.1

private theorem nodup_sessions_of_hasEcPkCollisionKeyInd_false {S : Setup} (P : Primitives)
    (st : KeyIndState S) (hNoEc : hasEcPkCollisionKeyInd P st = false) :
    (st.sessions.map (fun s => P.pow8 s.hdr.ekAPk)).Nodup := by
  have hNodup := nodup_of_hasDuplicateBytes_eq_false _ (Bool.or_eq_false_iff.mp hNoEc).1
  unfold allHonestEcPksKeyInd HasKeyIndState.toKeyIndState instHasKeyIndStateKeyIndState at hNodup
  dsimp only at hNodup
  exact (List.nodup_append.mp hNodup).2.1

private theorem eq_kemCt_and_pqspkPk_of_hasBadKemShCrRecords_false {S : Setup} (P : Primitives)
    (initRecs : List (InitKemRecord S)) (recvRecs : List RecvKemRecord)
    (hNoBad : hasBadKemShCrRecords S P initRecs recvRecs = false)
    {i : InitKemRecord S} {r : RecvKemRecord}
    (hi : i ∈ initRecs) (hiLt : i.sendIdx < S.N_send_tot)
    (hr : r ∈ recvRecs) (hrLt : r.bIdx < S.N_spk_tot)
    (hDec : P.kemDecaps r.pqspkSk r.kemCt = some r.kemSs) (hSs : r.kemSs = i.kemSs) :
    r.kemCt = i.kemCt ∧ i.pqspkPk = r.pqspkPk := by
  let idx := r.bIdx * S.N_send_tot + i.sendIdx
  have hIdxLt : idx < S.N_spk_tot * S.N_send_tot := by dsimp [idx]; nlinarith
  have hDiv : idx / S.N_send_tot = r.bIdx := by dsimp [idx]; nat_divmod
  have hMod : idx % S.N_send_tot = i.sendIdx := by dsimp [idx]; nat_divmod
  have hPairFalse : isKemShCrPair P i r = false := by
    by_contra hPairNe
    have hBad : hasBadKemShCrRecords S P initRecs recvRecs = true := by
      unfold hasBadKemShCrRecords hasBadKemShCrRecordsAt
      simp only [List.any_eq_true, List.mem_range]
      exact ⟨idx, hIdxLt, i, hi, by simp [hDiv, hMod]; exact ⟨r, hr, by simp [Bool.eq_true_of_not_eq_false hPairNe]⟩⟩
    rw [hNoBad] at hBad; nomatch hBad
  unfold isKemShCrPair at hPairFalse; rw [hSs] at hDec
  simp only [hDec, decide_true, Bool.true_and, decide_eq_false_iff_not, not_or] at hPairFalse
  exact ⟨Classical.not_not.mp hPairFalse.1, Classical.not_not.mp hPairFalse.2⟩

@[expose] def respBundleIdx {S : Setup} : SessionId S → Option (Nat × Nat)
  | .recvOPK k j _   => some (k.val, j.val)
  | .recvNoOPK k j _ => some (k.val, j.val)
  | _                => none

/-- Structural invariant on an initiator session `s ∈ hst.base.sessions` in
    `pqxdhKeyIndAdvTagImpl`. -/
@[expose] def ValidInitSession (S : Setup) (P : Primitives) (hst : KeyIndShCrState S)
    (s : KeyIndInitiatorEntry S) : Prop :=
  initSessionSlotIdx s.sid < S.N_send_tot ∧
  s.ekASk.length = 32 ∧
  s.hdr.ekAPk = P.x25519Base s.ekASk ∧
  s.fresh = s.honestPeer.isSome ∧
  (∀ v, s.honestPeer = some v →
    ∃ vEntry, (v, vEntry) ∈ hst.base.principals ∧ P.pow8 s.peerIkPk = P.pow8 vEntry.ikAPk) ∧
  (s.spkHonest = true →
    ∃ k j bEntry, ((k, j), bEntry) ∈ hst.base.spkBundles ∧ P.pow8 bEntry.spkPk = P.pow8 s.peerSpkPk) ∧
  (s.opkHonest = true →
    initSessionSlotIdx s.sid < S.N_send_opk_tot ∧
    ∃ k j o oEntry opkPk,
      ((k, j, o), oEntry) ∈ hst.base.opkEntries ∧
      s.peerOpkPk? = some opkPk ∧
      P.pow8 oEntry.opkPk = P.pow8 opkPk) ∧
  (s.pqspkHonest = true →
    ∃ k j kEntry bEntry,
      (k, kEntry) ∈ hst.base.principals ∧
      ((k, j), bEntry) ∈ hst.base.spkBundles ∧
      P.pow8 s.peerIkPk = P.pow8 kEntry.ikAPk ∧
      bEntry.pqspkPk = s.peerPqspkPk) ∧
  (∃ skB, skB.length = 32 ∧ P.pow8 s.peerIkPk = P.pow8 (P.x25519Base skB)) ∧
  (∃ skSpk, skSpk.length = 32 ∧ P.pow8 s.peerSpkPk = P.pow8 (P.x25519Base skSpk)) ∧
  (∀ opkPk, s.peerOpkPk? = some opkPk →
    ∃ skOpk, skOpk.length = 32 ∧ P.pow8 opkPk = P.pow8 (P.x25519Base skOpk)) ∧
  (∃ (u : ℕ) (uEntry : PrincipalEntry) (kemCoins ss : Bytes) (initRec : InitKemRecord S),
    (u, uEntry) ∈ hst.base.principals ∧
    s.hdr.ikAPk = uEntry.ikAPk ∧
    P.kemEncaps s.peerPqspkPk kemCoins = some (ss, s.hdr.kemCt) ∧
    initRec ∈ hst.initKemRecs ∧
    initRec.sendIdx < hst.sendCount ∧
    initRec.sid = s.sid ∧
    initRec.pqspkPk = s.peerPqspkPk ∧
    initRec.kemCt = s.hdr.kemCt ∧
    initRec.kemSs = ss ∧
    s.drKeyReal.rootKey = buildSecrets
      (P.x25519 uEntry.secIKA0 s.peerSpkPk)
      (P.x25519 s.ekASk s.peerIkPk)
      (P.x25519 s.ekASk s.peerSpkPk)
      (s.peerOpkPk?.map (fun opkPk => P.x25519 s.ekASk opkPk))
      ss)

/-- Structural invariant on a responder session `r ∈ hst.base.respSessions` in
    `pqxdhKeyIndAdvTagImpl`. -/
@[expose] def ValidRespSession (S : Setup) (P : Primitives) (hst : KeyIndShCrState S)
    (r : KeyIndRespEntry S) : Prop :=
  ∃ (k : Fin S.N_id) (j : Fin S.N_recv) (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (ss : Bytes) (recEntry : RecvKemRecord),
    respBundleIdx r.sid = some (k.val, j.val) ∧
    (k.val, kEntry) ∈ hst.base.principals ∧
    ((k.val, j.val), bEntry) ∈ hst.base.spkBundles ∧
    (k.val, UInt32.ofNat j.val, UInt32.ofNat j.val, r.hdr.ekAPk) ∈ hst.base.seenKyberBaseKeys ∧
    r.respIkPk = kEntry.ikAPk ∧
    r.spkPk = bEntry.spkPk ∧
    r.pqspkPk = bEntry.pqspkPk ∧
    r.hdr.spkId = UInt32.ofNat j.val ∧
    r.hdr.pqspkId = UInt32.ofNat j.val ∧
    r.hdr.ikAPk.length = 32 ∧
    r.hdr.ekAPk.length = 32 ∧
    P.isCanonical r.hdr.ekAPk = true ∧
    (∃ skA, skA.length = 32 ∧ P.pow8 r.hdr.ikAPk = P.pow8 (P.x25519Base skA)) ∧
    P.kemDecaps bEntry.pqspkSk r.hdr.kemCt = some ss ∧
    recEntry ∈ hst.recvKemRecs ∧
    recEntry.bIdx = spkBundleFlatIdx S k j ∧
    recEntry.pqspkPk = bEntry.pqspkPk ∧
    recEntry.pqspkSk = bEntry.pqspkSk ∧
    recEntry.kemCt = r.hdr.kemCt ∧
    recEntry.kemSs = ss ∧
    ((r.opkPk? = none ∧ r.hdr.opkId? = none ∧
      r.drKeyReal.rootKey = buildSecrets
        (P.x25519 bEntry.spkSk r.hdr.ikAPk)
        (P.x25519 kEntry.secIKA0 r.hdr.ekAPk)
        (P.x25519 bEntry.spkSk r.hdr.ekAPk)
        none ss) ∨
     (∃ (o : ℕ) (oEntry : OpkEntry),
      ((k.val, j.val, o), oEntry) ∈ hst.base.opkEntries ∧
      r.opkPk? = some oEntry.opkPk ∧
      r.hdr.opkId? = some (UInt32.ofNat o) ∧
      r.drKeyReal.rootKey = buildSecrets
        (P.x25519 bEntry.spkSk r.hdr.ikAPk)
        (P.x25519 kEntry.secIKA0 r.hdr.ekAPk)
        (P.x25519 bEntry.spkSk r.hdr.ekAPk)
        (some (P.x25519 oEntry.opkSk r.hdr.ekAPk)) ss))

/-- Key-generation well-formedness on `principals`, `spkBundles`, and `opkEntries`. -/
@[expose] def ValidKeyStores (S : Setup) (P : Primitives) (st : KeyIndState S) : Prop :=
  ValidPrincipals S st.principals ∧
  ValidSpkBundles S st.spkBundles ∧
  ValidOpkEntries S st.opkEntries ∧
  (∀ kv ∈ st.principals, kv.2.secIKA0.length = 32 ∧ kv.2.ikAPk = P.x25519Base kv.2.secIKA0) ∧
  (∀ kv ∈ st.spkBundles,
    kv.2.spkSk.length = 32 ∧ kv.2.spkPk = P.x25519Base kv.2.spkSk ∧
    (∃ uEntry, (kv.1.1, uEntry) ∈ st.principals) ∧
    ∃ kpCoins, (P.kemKeyGen kpCoins).1 = kv.2.pqspkPk ∧ (P.kemKeyGen kpCoins).2 = kv.2.pqspkSk) ∧
  (∀ kv ∈ st.opkEntries, kv.2.opkSk.length = 32 ∧ kv.2.opkPk = P.x25519Base kv.2.opkSk) ∧
  (∀ kv ∈ st.advKeys, kv.1.length = 32 ∧ kv.2 = P.x25519Base kv.1)

theorem spkBundleFlatIdx_lt_tot (S : Setup) (k : Fin S.N_id) (j : Fin S.N_recv) :
    spkBundleFlatIdx S k j < S.N_spk_tot := by
  unfold spkBundleFlatIdx Setup.N_spk_tot; nlinarith [k.isLt, j.isLt]

private theorem drKeyReal_eq_init_resp_components {S : Setup} (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (hst : KeyIndShCrState S)
    (hNoBadKem : hasBadKemShCrRecords S P hst.initKemRecs hst.recvKemRecs = false)
    (hSendLe : hst.sendCount ≤ S.N_send_tot)
    {s : KeyIndInitiatorEntry S} {r : KeyIndRespEntry S}
    (hs : ValidInitSession S P hst s) (hr : ValidRespSession S P hst r)
    (hKeyEq : s.drKeyReal.rootKey = r.drKeyReal.rootKey) :
    ∃ (u : ℕ) (uEntry : PrincipalEntry) (k : Fin S.N_id) (j : Fin S.N_recv)
      (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (dh4_r? : Option Bytes),
      (u, uEntry) ∈ hst.base.principals ∧ s.hdr.ikAPk = uEntry.ikAPk ∧
      (k.val, kEntry) ∈ hst.base.principals ∧ ((k.val, j.val), bEntry) ∈ hst.base.spkBundles ∧
      r.respIkPk = kEntry.ikAPk ∧ r.spkPk = bEntry.spkPk ∧ r.pqspkPk = bEntry.pqspkPk ∧
      r.hdr.ikAPk.length = 32 ∧ r.hdr.ekAPk.length = 32 ∧ P.isCanonical r.hdr.ekAPk = true ∧
      ((r.opkPk? = none ∧ dh4_r? = none) ∨
       (∃ (o : ℕ) (oEntry : OpkEntry), ((k.val, j.val, o), oEntry) ∈ hst.base.opkEntries ∧
         r.opkPk? = some oEntry.opkPk ∧ dh4_r? = some (P.x25519 oEntry.opkSk r.hdr.ekAPk))) ∧
      P.x25519 uEntry.secIKA0 s.peerSpkPk = P.x25519 bEntry.spkSk r.hdr.ikAPk ∧
      P.x25519 s.ekASk s.peerIkPk = P.x25519 kEntry.secIKA0 r.hdr.ekAPk ∧
      P.x25519 s.ekASk s.peerSpkPk = P.x25519 bEntry.spkSk r.hdr.ekAPk ∧
      s.peerOpkPk?.map (fun opkPk => P.x25519 s.ekASk opkPk) = dh4_r? ∧
      r.hdr.kemCt = s.hdr.kemCt ∧ s.peerPqspkPk = r.pqspkPk := by
  have hw := hP.toWellFormedPrimitivesδ
  rcases hs with ⟨_, _, _, _, _, _, _, _, _, _, _, u, uEntry, kemCoins, ss_s, initRec,
    huMem, hsIkPk, hEnc, hiMem, hiLt, _, hiPq, hiCt, hiSs, hsKey⟩
  rcases hr with ⟨k, j, kEntry, bEntry, ss_r, recEntry, _, hkMem, hbMem, _,
    hrRespIk, hrSpk, hrPq, _, _, hrIkLen, hrEkLen, hrEkCanon, _, hDec,
    hrMem, hrBIdx, hrRecPq, hrRecSk, hrRecCt, hrRecSs, hrOpkCases⟩
  have hRun : ∀ {dh4_r? : Option Bytes}, (∀ d, dh4_r? = some d → d.length = 32) →
      r.drKeyReal.rootKey = buildSecrets (P.x25519 bEntry.spkSk r.hdr.ikAPk)
        (P.x25519 kEntry.secIKA0 r.hdr.ekAPk) (P.x25519 bEntry.spkSk r.hdr.ekAPk) dh4_r? ss_r →
      P.x25519 uEntry.secIKA0 s.peerSpkPk = P.x25519 bEntry.spkSk r.hdr.ikAPk ∧
      P.x25519 s.ekASk s.peerIkPk = P.x25519 kEntry.secIKA0 r.hdr.ekAPk ∧
      P.x25519 s.ekASk s.peerSpkPk = P.x25519 bEntry.spkSk r.hdr.ekAPk ∧
      s.peerOpkPk?.map (fun opkPk => P.x25519 s.ekASk opkPk) = dh4_r? ∧
      r.hdr.kemCt = s.hdr.kemCt ∧ s.peerPqspkPk = r.pqspkPk := fun h4_r hrKey => by
    rw [hsKey, hrKey] at hKeyEq
    rcases (buildSecrets_eq_iff_of_len32
      (hw.x25519_len _ _) (hw.x25519_len _ _) (hw.x25519_len _ _)
      (fun _ hd => by cases hO : s.peerOpkPk? <;> simp [hO] at hd; subst hd; exact hw.x25519_len _ _)
      (hw.kemEncaps_len s.peerPqspkPk kemCoins ss_s s.hdr.kemCt hEnc).1
      (hw.x25519_len _ _) (hw.x25519_len _ _) (hw.x25519_len _ _) h4_r
      (hw.kemDecaps_len bEntry.pqspkSk r.hdr.kemCt ss_r hDec)).mp hKeyEq with ⟨hSsEq, hDh1, hDh2, hDh3, hDh4⟩
    have hKem := eq_kemCt_and_pqspkPk_of_hasBadKemShCrRecords_false P hst.initKemRecs hst.recvKemRecs
      hNoBadKem hiMem (Nat.lt_of_lt_of_le hiLt hSendLe) hrMem (hrBIdx ▸ spkBundleFlatIdx_lt_tot S k j)
      (by rw [hrRecSk, hrRecCt, hrRecSs, hDec]) (by rw [hrRecSs, hiSs, hSsEq])
    rw [hrRecCt, hiCt] at hKem
    exact ⟨hDh1, hDh2, hDh3, hDh4, hKem.1, by rw [← hiPq, hKem.2, hrRecPq, hrPq]⟩
  rcases hrOpkCases with ⟨hrNone, _, hrKey⟩ | ⟨o, oEntry, hoMem, hrSome, _, hrKey⟩
  · exact ⟨u, uEntry, k, j, kEntry, bEntry, none, huMem, hsIkPk, hkMem, hbMem,
      hrRespIk, hrSpk, hrPq, hrIkLen, hrEkLen, hrEkCanon, Or.inl ⟨hrNone, rfl⟩,
      hRun (fun _ hd => nomatch hd) hrKey⟩
  · exact ⟨u, uEntry, k, j, kEntry, bEntry, some (P.x25519 oEntry.opkSk r.hdr.ekAPk), huMem, hsIkPk,
      hkMem, hbMem, hrRespIk, hrSpk, hrPq, hrIkLen, hrEkLen, hrEkCanon,
      Or.inr ⟨o, oEntry, hoMem, hrSome, rfl⟩,
      hRun (fun _ hd => by injection hd with h'; subst h'; exact hw.x25519_len _ _) hrKey⟩

private theorem ekAPk_eq_of_x25519_pow8 (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P)
    {ekASk ekAPk sk pk rEk : Bytes} (hekPk : ekAPk = P.x25519Base ekASk)
    (hSkLen : sk.length = 32) (hrEkLen : rEk.length = 32) (hrEkCanon : P.isCanonical rEk = true)
    (hPow : P.pow8 pk = P.pow8 (P.x25519Base sk)) (hDh : P.x25519 ekASk pk = P.x25519 sk rEk) :
    ekAPk = rEk := by
  have hw := hP.toWellFormedPrimitivesδ
  rw [x25519_comm_of_pow8_eq P hP ekASk sk pk hPow, ← hekPk] at hDh
  exact hw.canon_pow8_inj _ _ (hekPk ▸ hw.canon_base ekASk) hrEkCanon
    (hP.x25519_inj_pow8 sk _ _ hSkLen (hekPk ▸ hw.x25519Base_len ekASk) hrEkLen hDh)

/-- Under `hasBadKemShCrRecords = false`, an initiator `s` and a responder `r` with `pow8`-equal
    SPKs and equal `drKeyReal.rootKey` satisfy `keyIndPartner P s r = true`. -/
theorem drKeyReal_eq_imp_keyIndPartner_of_pow8_spk_eq {S : Setup} (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (hst : KeyIndShCrState S) (hKS : ValidKeyStores S P hst.base)
    (hNoBadKem : hasBadKemShCrRecords S P hst.initKemRecs hst.recvKemRecs = false)
    (hSendLe : hst.sendCount ≤ S.N_send_tot)
    {s : KeyIndInitiatorEntry S} {r : KeyIndRespEntry S}
    (hs : ValidInitSession S P hst s) (hr : ValidRespSession S P hst r)
    (hPowSpk : P.pow8 s.peerSpkPk = P.pow8 r.spkPk)
    (hKeyEq : s.drKeyReal.rootKey = r.drKeyReal.rootKey) :
    keyIndPartner P s r = true := by
  rcases drKeyReal_eq_init_resp_components P hP hst hNoBadKem hSendLe hs hr hKeyEq with
    ⟨u, uEntry, k, j, kEntry, bEntry, dh4_r?, huMem, hsIkPk, hkMem, hbMem,
     hrRespIk, hrSpk, _, hrIkLen, hrEkLen, hrEkCanon, hOpkCase, hDh1, hDh2, hDh3, hDh4, hCtEq, hPqEq⟩
  rcases hKS with ⟨_, _, _, hPrins, hSpks, hOpks, _⟩
  rcases hs with ⟨_, hekLen, hekPk, _, _, _, _, _, ⟨skB, _, hSkBPow⟩, _, hOpkKosk, _⟩
  have huIk := hPrins (u, uEntry) huMem; have hkIk := hPrins (k.val, kEntry) hkMem
  rcases hSpks ((k.val, j.val), bEntry) hbMem with ⟨hbSkLen, hbSpkPk, _, _⟩
  have hSpkPowBase : P.pow8 s.peerSpkPk = P.pow8 (P.x25519Base bEntry.spkSk) := by rw [hPowSpk, hrSpk, hbSpkPk]
  have hEkEq := ekAPk_eq_of_x25519_pow8 P hP hekPk hbSkLen hrEkLen hrEkCanon hSpkPowBase hDh3
  have hPowIkB := pow8_eq_of_x25519_eq_base P hP hekLen (hEkEq ▸ hekPk) hSkBPow (hrRespIk.trans hkIk.2) hDh2
  have hPowIkA : P.pow8 s.hdr.ikAPk = P.pow8 r.hdr.ikAPk := by
    rw [x25519_comm_of_pow8_eq P hP uEntry.secIKA0 bEntry.spkSk s.peerSpkPk hSpkPowBase, ← huIk.2, ← hsIkPk] at hDh1
    exact hP.x25519_inj_pow8 bEntry.spkSk _ _ hbSkLen
      (by rw [hsIkPk, huIk.2]; exact hP.toWellFormedPrimitivesδ.x25519Base_len uEntry.secIKA0) hrIkLen hDh1
  have hOpkEq : s.peerOpkPk?.map P.pow8 = r.opkPk?.map P.pow8 := by
    rcases hOpkCase with ⟨hrNone, rfl⟩ | ⟨o, oEntry, hoMem, hrSome, rfl⟩
    · rw [hrNone]; cases hsOpk : s.peerOpkPk? <;> [rfl; (rw [hsOpk] at hDh4; nomatch hDh4)]
    · rw [hrSome]; cases hsOpk : s.peerOpkPk? with
      | none => rw [hsOpk] at hDh4; nomatch hDh4
      | some sOpkPk =>
        rw [hsOpk, Option.map_some, Option.some.injEq] at hDh4
        rcases hOpkKosk sOpkPk hsOpk with ⟨skOpk, _, hSkOpkPow⟩
        simpa only [Option.map_some, Option.some.injEq] using
          pow8_eq_of_x25519_eq_base P hP hekLen (hEkEq ▸ hekPk) hSkOpkPow (hOpks ((k.val, j.val, o), oEntry) hoMem).2 hDh4
  unfold keyIndPartner; simp only [Bool.and_eq_true, beq_iff_eq]
  exact ⟨⟨⟨⟨⟨⟨hPowIkA, hPowIkB⟩, hPowSpk⟩, hOpkEq⟩, hEkEq⟩, hPqEq⟩, hCtEq.symm⟩

theorem drKeyReal_eq_imp_keyIndPartner_of_pqspkHonest {S : Setup} (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (hst : KeyIndShCrState S) (hKS : ValidKeyStores S P hst.base)
    (hNoBadKem : hasBadKemShCrRecords S P hst.initKemRecs hst.recvKemRecs = false)
    (hNoKemColl : hasKemPkCollisionKeyInd hst.base = false)
    (hSendLe : hst.sendCount ≤ S.N_send_tot)
    {s : KeyIndInitiatorEntry S} {r : KeyIndRespEntry S}
    (hs : ValidInitSession S P hst s) (hr : ValidRespSession S P hst r)
    (hPqHon : s.pqspkHonest = true)
    (hKeyEq : s.drKeyReal.rootKey = r.drKeyReal.rootKey) :
    keyIndPartner P s r = true := by
  rcases drKeyReal_eq_init_resp_components P hP hst hNoBadKem hSendLe hs hr hKeyEq with
    ⟨_, _, k, j, kEntry, bEntry, _, _, _, hkMem, hbMem, _, hrSpk, hrPqspk,
     _, hrEkLen, hrEkCanon, _, _, hDh2, hDh3, _, _, hPqEq⟩
  have hs0 := hs
  rcases hs with ⟨_, hekLen, hekPk, _, _, _, _, hPqHonImp, _, ⟨skSpk, _, hSkSpkPow⟩, _⟩
  rcases hPqHonImp hPqHon with ⟨k_s, j_s, k_s_Entry, b_s, hk_sMem, hb_sMem, hPowIk_s, hPq_s⟩
  have hBundleEq : ((k_s, j_s), b_s) = ((k.val, j.val), bEntry) :=
    eq_of_nodup_map (fun (_, b) => b.pqspkPk)
      (nodup_of_hasDuplicateBytes_eq_false _ (by simpa [hasKemPkCollisionKeyInd, allHonestKemPksKeyInd, HasKeyIndState.toKeyIndState] using hNoKemColl))
      hb_sMem hbMem (by dsimp only; rw [hPq_s, hPqEq, hrPqspk])
  have hKsEq : k_s = k.val := by injection hBundleEq with hPair _; injection hPair
  subst hKsEq
  have hPrinEq := eq_of_nodup_map Prod.fst hKS.1.2 hk_sMem hkMem rfl
  injection hPrinEq with _ hkEntryEq; cases hkEntryEq
  have hkIk := hKS.2.2.2.1 (k.val, kEntry) hkMem
  have hEkEq := ekAPk_eq_of_x25519_pow8 P hP hekPk hkIk.1 hrEkLen hrEkCanon (by rw [hPowIk_s, hkIk.2]) hDh2
  have hPowSpk := pow8_eq_of_x25519_eq_base P hP hekLen (hEkEq ▸ hekPk) hSkSpkPow
    (hrSpk.trans (hKS.2.2.2.2.1 ((k.val, j.val), bEntry) hbMem).2.1) hDh3
  exact drKeyReal_eq_imp_keyIndPartner_of_pow8_spk_eq P hP hst hKS hNoBadKem hSendLe hs0 hr hPowSpk hKeyEq

theorem keyIndPartner_inj_left {S : Setup} (P : Primitives) (st : KeyIndState S)
    (hNoEc : hasEcPkCollisionKeyInd P st = false)
    {s1 s2 : KeyIndInitiatorEntry S} {r : KeyIndRespEntry S}
    (hs1 : s1 ∈ st.sessions) (hs2 : s2 ∈ st.sessions)
    (hP1 : keyIndPartner P s1 r = true) (hP2 : keyIndPartner P s2 r = true) :
    s1 = s2 := by
  unfold keyIndPartner at hP1 hP2; simp only [Bool.and_eq_true, beq_iff_eq] at hP1 hP2
  exact eq_of_nodup_map (fun s => P.pow8 s.hdr.ekAPk)
    (nodup_sessions_of_hasEcPkCollisionKeyInd_false P st hNoEc) hs1 hs2
    (by rw [hP1.1.1.2, hP2.1.1.2])

theorem keyIndPartner_inj_right {S : Setup} (P : Primitives) (hst : KeyIndShCrState S)
    (hNoKem : hasKemPkCollisionKeyInd hst.base = false)
    (hNodupResp : (hst.base.respSessions.map (fun r => (respBundleIdx r.sid, r.hdr.ekAPk))).Nodup)
    {s : KeyIndInitiatorEntry S} {r1 r2 : KeyIndRespEntry S}
    (hr1Mem : r1 ∈ hst.base.respSessions) (hr2Mem : r2 ∈ hst.base.respSessions)
    (hr1 : ValidRespSession S P hst r1) (hr2 : ValidRespSession S P hst r2)
    (hP1 : keyIndPartner P s r1 = true) (hP2 : keyIndPartner P s r2 = true) :
    r1 = r2 := by
  unfold keyIndPartner at hP1 hP2; simp only [Bool.and_eq_true, beq_iff_eq] at hP1 hP2
  rcases hr1 with ⟨k1, j1, _, b1, _, _, hIdx1, _, hb1Mem, _, _, _, hr1Pq, _⟩
  rcases hr2 with ⟨k2, j2, _, b2, _, _, hIdx2, _, hb2Mem, _, _, _, hr2Pq, _⟩
  have hBundleEq : ((k1.val, j1.val), b1) = ((k2.val, j2.val), b2) :=
    eq_of_nodup_map (fun (_, b) => b.pqspkPk)
      (nodup_of_hasDuplicateBytes_eq_false _ (by simpa [hasKemPkCollisionKeyInd, allHonestKemPksKeyInd, HasKeyIndState.toKeyIndState] using hNoKem))
      hb1Mem hb2Mem (by dsimp only; rw [← hr1Pq, ← hP1.1.2, hP2.1.2, hr2Pq])
  have hPairEq : (k1.val, j1.val) = (k2.val, j2.val) := by injection hBundleEq
  exact eq_of_nodup_map (fun r => (respBundleIdx r.sid, r.hdr.ekAPk)) hNodupResp hr1Mem hr2Mem
    (by simp [hIdx1, hIdx2, hPairEq, ← hP1.1.1.2, hP2.1.1.2])

theorem resp_drKeyReal_eq_imp_eq_of_pow8_spk_eq {S : Setup} (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (hst : KeyIndShCrState S) (hKS : ValidKeyStores S P hst.base)
    (hNoEc : hasEcPkCollisionKeyInd P hst.base = false)
    (hNodupResp : (hst.base.respSessions.map (fun r => (respBundleIdx r.sid, r.hdr.ekAPk))).Nodup)
    {r1 r2 : KeyIndRespEntry S}
    (hr1Mem : r1 ∈ hst.base.respSessions) (hr2Mem : r2 ∈ hst.base.respSessions)
    (hr1 : ValidRespSession S P hst r1) (hr2 : ValidRespSession S P hst r2)
    (hPowSpk : P.pow8 r1.spkPk = P.pow8 r2.spkPk)
    (hKeyEq : r1.drKeyReal.rootKey = r2.drKeyReal.rootKey) :
    r1 = r2 := by
  have hw := hP.toWellFormedPrimitivesδ
  rcases hKS with ⟨_, _, _, _, hSpks, _, _⟩
  rcases hr1 with ⟨k1, j1, _, b1, ss1, _, hIdx1, _, hb1Mem, _, _, hr1Spk, _, _, _, _,
    hr1EkLen, hr1EkCanon, _, hDec1, _, _, _, _, _, _, hr1Opk⟩
  rcases hr2 with ⟨k2, j2, _, b2, ss2, _, hIdx2, _, hb2Mem, _, _, hr2Spk, _, _, _, _,
    hr2EkLen, hr2EkCanon, _, hDec2, _, _, _, _, _, _, hr2Opk⟩
  have hBundleEq : ((k1.val, j1.val), b1) = ((k2.val, j2.val), b2) :=
    eq_of_nodup_map (fun (_, b) => P.pow8 b.spkPk)
      (nodup_spkBundles_of_hasEcPkCollisionKeyInd_false P hst.base hNoEc) hb1Mem hb2Mem
      (by dsimp only; rw [← hr1Spk, hPowSpk, hr2Spk])
  have hPairEq : (k1.val, j1.val) = (k2.val, j2.val) := by injection hBundleEq
  have hbEq : b1 = b2 := by injection hBundleEq
  subst hbEq
  have hDh3Eq : P.x25519 b1.spkSk r1.hdr.ekAPk = P.x25519 b1.spkSk r2.hdr.ekAPk := by
    rcases hr1Opk with ⟨_, _, hK1⟩ | ⟨_, _, _, _, _, hK1⟩ <;>
    rcases hr2Opk with ⟨_, _, hK2⟩ | ⟨_, _, _, _, _, hK2⟩ <;>
    · rw [hK1, hK2] at hKeyEq
      exact ((buildSecrets_eq_iff_of_len32
        (hw.x25519_len _ _) (hw.x25519_len _ _) (hw.x25519_len _ _)
        (fun _ hd => by cases hd <;> exact hw.x25519_len _ _)
        (hw.kemDecaps_len b1.pqspkSk r1.hdr.kemCt ss1 hDec1)
        (hw.x25519_len _ _) (hw.x25519_len _ _) (hw.x25519_len _ _)
        (fun _ hd => by cases hd <;> exact hw.x25519_len _ _)
        (hw.kemDecaps_len b1.pqspkSk r2.hdr.kemCt ss2 hDec2)).mp hKeyEq).2.2.2.1
  have hEkEq : r1.hdr.ekAPk = r2.hdr.ekAPk :=
    hw.canon_pow8_inj _ _ hr1EkCanon hr2EkCanon
      (hP.x25519_inj_pow8 b1.spkSk _ _ (hSpks ((k1.val, j1.val), b1) hb1Mem).1 hr1EkLen hr2EkLen hDh3Eq)
  exact eq_of_nodup_map (fun r => (respBundleIdx r.sid, r.hdr.ekAPk)) hNodupResp hr1Mem hr2Mem
    (by simp [hIdx1, hIdx2, hPairEq, hEkEq])

end Proofs.SignalPqxdh.Security

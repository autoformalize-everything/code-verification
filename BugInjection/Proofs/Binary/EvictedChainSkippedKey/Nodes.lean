/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.KeygenShape
public import BugInjection.Mutants.Synthetic.Bug08.Witness
public import BugInjection.Proofs.Binary.EvictedChainSkippedKey.Files
import BugInjection.Proofs.Binary.EvictedChainSkippedKey.NodesCerts
import BugInjection.Proofs.Binary.EvictedChainSkippedKey.NodesSend
import BugInjection.Proofs.Binary.EvictedChainSkippedKey.NodesShiftOk
import BugInjection.Proofs.Binary.EvictedChainSkippedKey.NodesMemoCol
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
import BugInjection.Proofs.Spec.RealPrims.NoCollision
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.NoFullExplainsReal
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvSetup
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDefs
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoTraceTop
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoRealSetup
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoRealWalk1
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoRealCheck
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvCleanRunParse
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvCleanRunTraceBase
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvCleanRunTrace
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvCleanRunPrefix
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvCleanRunGhost
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvCleanRunGamma
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvCleanRunVis
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvCleanRunVisB
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvCleanRunReal
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvSpqrReal
import Symbolic.Proofs.Tests.Shared.Composed.HonestSession
import Symbolic.Proofs.Tests.Shared.Composed.Runs

/-!
Machine-free directory-opaque `keygen` specification premise (`spec_half_keygen`) and coin
freshness (`coinsFresh_keygen`) of the direct-ELF `SignalSessionSecure` disproof for the
25-call `EvictedChainSkippedKeyCli` witness `traceKg` under `synthetic-evicted-chain-skipped-key`.
The companion direct-ELF implementation half lives in `NodesPlaced`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.Nodes

open scoped DY.Libsignal.Composed
open Arm64.Process (ElfImage)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (Inputs Outcome filesOf)
open DY (Bytes)
open DY.DiffieHellman (dhPk)
open DY.PQKem (kemEncap)
open DY.Libsignal.Composed.Refinement
  (GhostAndSemMatchSetup PreKeyRep ProtocolSetup Step runTrace)
open DY.Libsignal.Composed.Refinement.Keygen
  (CoinsFreshKeygen ExplainsKeygen ExternContractsHoldKeygen KeygenBoot KeygenPublicMatches
   ReadCollisionKeygen RealPrimsMatchKg ReselectCollisionOnKeygen honestSaltsOfKeygen
   keygenLrKyberSeed realOpaqueSem runTraceN)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.Synthetic.Witnesses.EvictedChainSkippedKeyCli
  (keygenSetup setup traceKg)
open Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.Files (evKgFilesA evKgFilesB)
open Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.NodesCerts
  (evKg evKg0_init evKg24_prekey_facts evKg3_prekey_facts evKg_whisper_facts ev_bobBk_take
   ev_events_compat ev_events_compat_take ev_keygenCompat keygenSetupWF_ev sendCallIndices
   traceKg_eq_evKg traceKg_getElem?_eq_evKg traceKg_length traceKg_split_idx traceKg_take_25
   traceKg_take_succ)
open Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.NodesSend
  (evictedCompFitsReal_of_pinned not_nextEventCollidesKeygen_send_evicted)
open Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.NodesShiftOk
  (cleanPreKeyRep_at_3_shift_props cleanRecvTerm_whisper_shift_props)
open Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.NodesMemoCol
  (not_bobStartCollides_clean3_keygen not_recvCollisionOnKeygen_clean)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession (bh1 kh1 o1)
open Symbolic.Proofs.Tests.Shared.Composed.Runs (parse_encMsg rnd)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (compRecordsReal)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision (not_kyberMismatchOn_compKyberRow0)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.NoFullExplainsReal
  (not_explains_full_real)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.NfeParse (ev)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDefs
  (cleanCallSteps cleanPreKeyRep cleanRecvTerm ssClean whisperOrReplayIndices)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoTraceTop
  (cleanCallSteps_eq_hr hrSteps)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoRealSetup
  (cleanPreKeyRep_eq_r0_real cleanRecvTerm_eq_r0_real runTrace_eq_r0_real)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoRealWalk1
  (r0_fits_pinned)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoRealCheck
  (kyberRow0_setup_eq_real)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunParse
  (trace0_eq_cliTrace trace0_take_succ)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunTraceBase
  (AllRecvChainsHonest cleanSpqrIdxs m1Clean m2Clean mhClean3 ratchetKeyTimestamps)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunTrace
  (allRecvChainsHonest_ssClean cleanPreKeyRep_eq cleanRecvTerm_24_eq cleanRecvTerm_whisper_sent
   ssClean_succ)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunPrefix
  (ccs_get_recv ccs_get_send hrReceiver hrStHRecv hr_mem_whisper)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunGhost (gClean)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunGamma (o1_ct_eq)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunVis (visClean)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunVisB
  (cleanHalfRound_at)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunReal
  (cleanPreKeyRep_mem_real cleanRecvTerm_mem_24_real cleanRecvTerm_mem_whisper_real
   explains_ssClean_real gamma_ratchetKeyTimestamps_inj_real ghostAndSemMatchSetup_gClean_real
   ratchetKey_mem_of_stored trClean3_sent_eqs_real)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvSpqrReal
  (clsReal validCoinLens_clsReal)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (KeygenCompatLegacy bridgeSem cliSetupMatchesRealPinned_of_keygen patchInterpForKeygen
   realSpqrMatch_bridgeSem)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ForwardProj
  (explainsKeygen_to_legacy not_explainsKeygen_of_legacy)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendRecvNoCol
  (not_nextEventCollidesKeygen_init)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore (shiftGhost shiftTerm)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftTrace (shiftStep shiftVisEntry)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftSafe (IsCleanShiftStep StepsNetSafe)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftExplain
  (explainsKeygen_of_shift matchesEventsKeygen_vis_unique modelAccepts_of_step_shift
   preKeyRep_mem_of_shift recvRep_mem_of_shift)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoCol
  (isExitZeroRunKg isRecvReadStep not_kyberMismatchOnKeygen_of_shift
   not_readCollisionKeygen_of_recvSplits not_reselectCollisionOnKeygen_of_shift_rk_inj
   not_stepReadsCollision_bobStart_of_shift not_stepReadsCollision_decrypt_of_shift
   recvSplitsAux shift_context_of_explains)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
  (NoCollisionFromKg not_nextEventCollidesKeygen_prekey_promoted_of_noFullExplains
   not_nextEventCollidesKeygen_prekey_start not_nextEventCollidesKeygen_whisper_of_accepts
   specHalfKeygen_of_noFull_and_noCol)

private noncomputable abbrev interpC (interp : ExternInterpretation) : ExternInterpretation :=
  patchInterpForKeygen interp setup (keygenLrKyberSeed keygenSetup.coinsB)

private noncomputable abbrev rC (interp : ExternInterpretation) : ProtocolSetup :=
  compRecordsReal (interpC interp) setup

/-! ## 1. Structural Properties of `cleanCallSteps` & `traceKg` -/

private theorem cleanCallSteps_mem_props {s : Step}
    (hs : s ∈ cleanCallSteps clsReal cleanSpqrIdxs) :
    IsCleanShiftStep s ∧ (∀ msg, s ≠ .network msg) ∧ s.cls = .party := by
  rw [cleanCallSteps_eq_hr] at hs
  rcases List.mem_append.mp hs with hinit | hhr
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hinit
    rcases hinit with rfl | rfl | rfl | rfl <;>
      exact ⟨by simp [IsCleanShiftStep,
        BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftStep.IsShiftableStep],
        (fun _ h => by cases h), rfl⟩
  · obtain ⟨_, _, hs_h⟩ := List.mem_flatMap.mp hhr
    simp only [hrSteps, List.mem_cons, List.not_mem_nil, or_false] at hs_h
    rcases hs_h with rfl | rfl <;>
      exact ⟨by simp [IsCleanShiftStep,
        BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftStep.IsShiftableStep],
        (fun _ h => by cases h), rfl⟩

private theorem ssClean_isClean (k : Nat) :
    ∀ s ∈ ssClean clsReal cleanSpqrIdxs k, IsCleanShiftStep s :=
  fun _ hs => (cleanCallSteps_mem_props (List.mem_of_mem_take hs)).1

private theorem ssClean_stepsNetSafe (k : Nat) :
    StepsNetSafe (ssClean clsReal cleanSpqrIdxs k) :=
  fun _ hs _ hm => absurd hm ((cleanCallSteps_mem_props (List.mem_of_mem_take hs)).2.1 _)

private theorem traceKg_all_exit_zero : traceKg.all isExitZeroRunKg = true := by
  rw [traceKg_eq_evKg]; rfl

private theorem mem_recvSplitsAux_eq :
    ∀ (ss acc : List Step) (p : List Step × Step × List Step),
      p ∈ recvSplitsAux acc ss →
      acc ++ ss = p.1 ++ p.2.1 :: p.2.2 ∧ isRecvReadStep p.2.1 = true
  | [], _, _, hp => by cases hp
  | s :: rest, acc, p, hp => by
    unfold recvSplitsAux at hp
    rcases List.mem_append.mp hp with hcur | hrest
    · split at hcur
      · next hs => rw [List.mem_singleton.mp hcur]; exact ⟨rfl, hs⟩
      · cases hcur
    · obtain ⟨heq, hr⟩ := mem_recvSplitsAux_eq rest (acc ++ [s]) p hrest
      simpa only [List.append_assoc, List.singleton_append] using And.intro heq hr

/-! ## 2. Clean Prefix Lift, Non-Collision, Reselection, & Read-Collision Refutations -/

private theorem clean_explainsKeygen {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kb : KeygenBoot Rel keygenSetup}
    (hc : ExternContractsHoldKeygen interp) (hreal : RealPrimsMatchKg interp)
    (hPub : KeygenPublicMatches interp keygenSetup (realOpaqueSem interp) kb)
    (hcompat : KeygenCompatLegacy keygenSetup setup kb.rawDirA kb.rawDirB)
    (hCompatClean : GhostAndSemMatchSetup (interpC interp) (rC interp) (bridgeSem interp keygenSetup)
      (gClean (rC interp) clsReal))
    {m : Nat} (hm : m ≤ 24) :
    ExplainsKeygen interp CryptoGames.MLKEM.kyber1024KeyPair keygenSetup kb (realOpaqueSem interp)
      (shiftGhost keygenSetup 22 12 (gClean (rC interp) clsReal))
      ((ssClean clsReal cleanSpqrIdxs m).map (shiftStep 22 12))
      ((visClean (rC interp) clsReal m).map (shiftVisEntry 22 12))
      (traceKg.take m) := by
  have hfit0 := evictedCompFitsReal_of_pinned (cliSetupMatchesRealPinned_of_keygen hc hreal hcompat)
  have hex0 := explains_ssClean_real hfit0 (realSpqrMatch_bridgeSem interp keygenSetup) hCompatClean hm
  rw [trace0_eq_cliTrace] at hex0
  exact explainsKeygen_of_shift hc hreal keygenSetupWF_ev hPub hcompat
    (ev_events_compat_take (by omega)) (ev_bobBk_take m) (ssClean_stepsNetSafe m) hex0

private theorem not_explainsKeygen_full {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kb : KeygenBoot Rel keygenSetup}
    (hc : ExternContractsHoldKeygen interp) (hreal : RealPrimsMatchKg interp)
    (hcompat : KeygenCompatLegacy keygenSetup setup kb.rawDirA kb.rawDirB) :
    ∀ gN ssN visN,
      ¬ ExplainsKeygen interp CryptoGames.MLKEM.kyber1024KeyPair keygenSetup kb
        (realOpaqueSem interp) gN ssN visN traceKg :=
  not_explainsKeygen_of_legacy hc hreal hcompat ev_events_compat
    fun _ r0 S g ss vis hpin hSpqr =>
      not_explains_full_real r0 S g ss vis (evictedCompFitsReal_of_pinned hpin) hSpqr

private theorem not_reselectCollisionOnKeygen_clean {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kb : KeygenBoot Rel keygenSetup} {k : Nat}
    (hc : ExternContractsHoldKeygen interp) (hreal : RealPrimsMatchKg interp)
    (hcompat : KeygenCompatLegacy keygenSetup setup kb.rawDirA kb.rawDirB)
    (hCompatClean : GhostAndSemMatchSetup (interpC interp) (rC interp) (bridgeSem interp keygenSetup)
      (gClean (rC interp) clsReal))
    (hk : k ∈ whisperOrReplayIndices) :
    ¬ ReselectCollisionOnKeygen interp keygenSetup (realOpaqueSem interp)
      (shiftGhost keygenSetup 22 12 (gClean (rC interp) clsReal))
      (runTraceN keygenSetup ((ssClean clsReal cleanSpqrIdxs k).map (shiftStep 22 12)))
      ((visClean (rC interp) clsReal k).map (shiftVisEntry 22 12))
      (honestSaltsOfKeygen keygenSetup ((ssClean clsReal cleanSpqrIdxs k).map (shiftStep 22 12)))
      (shiftTerm 22 12 (cleanRecvTerm (rC interp) clsReal cleanSpqrIdxs k)) := by
  have hk24 : k ≤ 24 := by
    simp only [whisperOrReplayIndices, List.mem_cons, List.not_mem_nil, or_false] at hk; omega
  have hfit0 := evictedCompFitsReal_of_pinned (cliSetupMatchesRealPinned_of_keygen hc hreal hcompat)
  have hex0 := explains_ssClean_real hfit0 (realSpqrMatch_bridgeSem interp keygenSetup) hCompatClean hk24
  obtain ⟨hr, hts, _, _, _, _⟩ :=
    shift_context_of_explains hcompat (ssClean_isClean k) (ssClean_stepsNetSafe k) hex0
  obtain ⟨msg0, ht0_ok, hp0, hmac_ok, _, _⟩ :=
    cleanRecvTerm_whisper_shift_props (S := bridgeSem interp keygenSetup)
      (g := gClean (rC interp) clsReal) hfit0 hk
  exact not_reselectCollisionOnKeygen_of_shift_rk_inj
    (visN := (visClean (rC interp) clsReal k).map (shiftVisEntry 22 12))
    (saltsN := honestSaltsOfKeygen keygenSetup ((ssClean clsReal cleanSpqrIdxs k).map (shiftStep 22 12)))
    hc hcompat hCompatClean hr hts ht0_ok.1 ht0_ok.2.2.1 hp0 hmac_ok fun rk hrk_mem hgam => by
      have hhon : AllRecvChainsHonest (runTrace (rC interp) (ssClean clsReal cleanSpqrIdxs k)) :=
        (runTrace_eq_r0_real hfit0 _).symm ▸ allRecvChainsHonest_ssClean k r0_fits_pinned validCoinLens_clsReal
      obtain ⟨ts₁, hts₁, hrk₁⟩ := ratchetKey_mem_of_stored hhon hrk_mem
      obtain ⟨ts₂, hts₂, hrk₂⟩ : ∃ ts₂ ∈ ratchetKeyTimestamps, msg0.ratchetKey = dhPk (rnd ts₂ 32) := by
        by_cases hk24' : k = 24
        · rw [hk24', cleanRecvTerm_eq_r0_real hfit0, cleanRecvTerm_24_eq r0_fits_pinned, m1Clean, parse_encMsg] at hp0
          injection hp0 with hmsg; subst hmsg; exact ⟨24, by decide, rfl⟩
        · have hk_wh : k ∈ [5, 7, 9, 11, 13, 15, 17, 19, 21, 23] := by
            simp only [whisperOrReplayIndices, List.mem_cons, List.not_mem_nil, or_false] at hk ⊢; omega
          obtain ⟨tsM, htsM, _, _, hrkM⟩ :=
            cleanRecvTerm_whisper_sent r0_fits_pinned validCoinLens_clsReal hk_wh
          rw [cleanRecvTerm_eq_r0_real hfit0] at hp0; exact ⟨tsM, htsM, hrkM msg0 hp0⟩
      rw [hrk₁, hrk₂] at hgam
      have hts := gamma_ratchetKeyTimestamps_inj_real hfit0 hts₁ hts₂ hgam
      subst hts
      exact hrk₁.trans hrk₂.symm

private theorem not_readCollisionKeygen_clean {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kb : KeygenBoot Rel keygenSetup} {k : Nat}
    (hc : ExternContractsHoldKeygen interp) (hreal : RealPrimsMatchKg interp)
    (hPub : KeygenPublicMatches interp keygenSetup (realOpaqueSem interp) kb)
    (hcompat : KeygenCompatLegacy keygenSetup setup kb.rawDirA kb.rawDirB)
    (hCompatClean : GhostAndSemMatchSetup (interpC interp) (rC interp) (bridgeSem interp keygenSetup)
      (gClean (rC interp) clsReal))
    (hk24 : k ≤ 24) :
    ¬ ReadCollisionKeygen interp CryptoGames.MLKEM.kyber1024KeyPair keygenSetup (realOpaqueSem interp)
      (shiftGhost keygenSetup 22 12 (gClean (rC interp) clsReal))
      ((ssClean clsReal cleanSpqrIdxs k).map (shiftStep 22 12))
      (traceKg.take k) := by
  have hfit0 := evictedCompFitsReal_of_pinned (cliSetupMatchesRealPinned_of_keygen hc hreal hcompat)
  refine not_readCollisionKeygen_of_recvSplits fun ⟨ss₁0, m0, ss₂0⟩ hp evs₁ evCur _ _ _ hevs _ _ hcnt hmatch => ?_
  obtain ⟨hss_eq, hm_recv⟩ := mem_recvSplitsAux_eq (ssClean clsReal cleanSpqrIdxs k) [] (ss₁0, m0, ss₂0) hp
  rw [List.nil_append] at hss_eq
  rw [List.filter_eq_self.mpr fun s hs => by
        rw [(cleanCallSteps_mem_props (List.mem_of_mem_take (hss_eq ▸ List.mem_append_left _ hs))).2.2]; rfl,
      List.filter_eq_self.mpr fun e he =>
        List.all_eq_true.mp traceKg_all_exit_zero e (List.mem_of_mem_take (hevs ▸ List.mem_append_left _ he))] at hcnt
  obtain ⟨j, hj_def⟩ : ∃ j, evs₁.length = j := ⟨evs₁.length, rfl⟩
  rw [hj_def] at hcnt
  have htake_len : (traceKg.take k).length = k := by rw [List.length_take, traceKg_length]; omega
  have hj_lt_k : j < k := by
    have := congrArg List.length hevs; rw [htake_len, List.length_append, List.length_cons, hj_def] at this; omega
  have hevs1_eq : evs₁ = traceKg.take j := by
    simpa [List.take_take, Nat.min_eq_left (by omega : j ≤ k), List.take_left' hj_def] using
      (congrArg (List.take j) hevs).symm
  have hevCur_eq : evCur = evKg j := by
    have hg := congrArg (fun l => l[j]?) hevs
    rw [List.getElem?_take_of_lt hj_lt_k, traceKg_getElem?_eq_evKg (by omega),
        List.getElem?_append_right (Nat.le_of_eq hj_def), hj_def, Nat.sub_self,
        List.getElem?_cons_zero] at hg
    injection hg with hrun; injection hrun with hrun; exact hrun.symm
  have hss1_eq : ss₁0 = ssClean clsReal cleanSpqrIdxs j := by
    simpa [ssClean, List.take_take, Nat.min_eq_left (by omega : j ≤ k), List.take_left' hcnt] using
      (congrArg (List.take j) hss_eq).symm
  have hm0_at : (cleanCallSteps clsReal cleanSpqrIdxs)[j]? = some m0 := by
    have hg := congrArg (fun l => l[j]?) hss_eq
    rwa [ssClean, List.getElem?_take_of_lt hj_lt_k, List.getElem?_append_right (Nat.le_of_eq hcnt),
         hcnt, Nat.sub_self, List.getElem?_cons_zero] at hg
  subst hevs1_eq hevCur_eq hss1_eq
  have hexKg_j := clean_explainsKeygen hc hreal hPub hcompat hCompatClean (m := j) (by omega)
  have hvis_eq := matchesEventsKeygen_vis_unique hmatch hexKg_j.2.2.2.2; subst hvis_eq
  have hex0_j := explains_ssClean_real hfit0 (realSpqrMatch_bridgeSem interp keygenSetup) hCompatClean (m := j) (by omega)
  obtain ⟨hr_j, _, _, _, _, _⟩ :=
    shift_context_of_explains hcompat (ssClean_isClean j) (ssClean_stepsNetSafe j) hex0_j
  match j with
  | 0 | 1 | 2 => injection hm0_at with h; subst h; cases hm_recv
  | 3 =>
    injection hm0_at with h; subst h
    obtain ⟨_, _, _, _, _, hpKg3, _, _, hct3, _, _, _, _, _, _, hkpk3, _, hp0_none, _⟩ := evKg3_prekey_facts
    obtain ⟨hs25, hs26, hs44⟩ := trClean3_sent_eqs_real hfit0
    obtain ⟨_, hct_ok, _, _, _, _, _⟩ := cleanPreKeyRep_at_3_shift_props hfit0 hp0_none
    rw [(cleanPreKeyRep_eq_r0_real hfit0 clsReal cleanSpqrIdxs).trans (cleanPreKeyRep_eq r0_fits_pinned)] at hct_ok
    exact not_stepReadsCollision_bobStart_of_shift (x0 := ⟨o1.ek, o1.ct, m2Clean clsReal⟩)
      hr_j hpKg3 hs25 hs26 hs44
      (not_kyberMismatchOnKeygen_of_shift hc hreal hPub hcompat hCompatClean
        hkpk3 hct3 hct_ok.1 hct_ok.2.2.1 (by
          obtain ⟨hpq_term, hpq_bytes, hsk_bytes, he_bytes⟩ := kyberRow0_setup_eq_real hfit0 hCompatClean
          exact not_kyberMismatchOn_compKyberRow0 hfit0.1.2.2
            (by dsimp only; rw [o1_ct_eq, hpq_term]) hpq_bytes hsk_bytes he_bytes))
  | n + 4 =>
    by_cases hpar : n % 2 = 0
    · obtain ⟨h, hh, hn⟩ : ∃ h < 10, n + 4 = 4 + 2 * h := ⟨n / 2, by omega, by omega⟩
      rw [hn, ccs_get_send clsReal hh] at hm0_at; injection hm0_at with hm; subst hm; cases hm_recv
    · obtain ⟨h, hh, hn⟩ : ∃ h < 10, n + 4 = 5 + 2 * h := ⟨n / 2, by omega, by omega⟩
      rw [hn] at hm0_at hr_j ⊢; rw [ccs_get_recv clsReal hh] at hm0_at
      injection hm0_at with hm; subst hm
      have w := Classical.choice (cleanHalfRound_at r0_fits_pinned validCoinLens_clsReal hh)
      exact not_stepReadsCollision_decrypt_of_shift hr_j
        (by rw [runTrace_eq_r0_real hfit0, cleanRecvTerm_eq_r0_real hfit0]; exact w.msg_sent)
        (not_recvCollisionOnKeygen_clean hc hreal hcompat hCompatClean
          (ssClean_isClean (5 + 2 * h)) (ssClean_stepsNetSafe (5 + 2 * h)) (hr_mem_whisper hh))

/-! ## 3. Uniform `NoCollisionFromKg` Across All 25 Calls & Headline Exports -/

private theorem noCollisionFromKg_evicted {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kb : KeygenBoot Rel keygenSetup}
    (hc : ExternContractsHoldKeygen interp) (hreal : RealPrimsMatchKg interp)
    (hrawA : kb.rawDirA = filesOf evKgFilesA) (hrawB : kb.rawDirB = filesOf evKgFilesB) :
    NoCollisionFromKg interp CryptoGames.MLKEM.kyber1024KeyPair keygenSetup kb
      (realOpaqueSem interp) [] traceKg := by
  have hcompat := hrawA ▸ hrawB ▸ ev_keygenCompat
  have hfit0 := evictedCompFitsReal_of_pinned (cliSetupMatchesRealPinned_of_keygen hc hreal hcompat)
  have hSpqr := realSpqrMatch_bridgeSem interp keygenSetup
  intro δ evCur _ g ss vis heq hexKg
  have hPub := hexKg.1; rw [List.nil_append] at hexKg ⊢
  obtain ⟨hk25, hδ_eq, hev_eq⟩ := traceKg_split_idx heq
  obtain ⟨k, hk_def⟩ : ∃ k, δ.length = k := ⟨δ.length, rfl⟩
  rw [hk_def] at hk25 hδ_eq hev_eq
  rw [hδ_eq] at hexKg ⊢; rw [hev_eq]
  by_cases hk0 : k = 0
  · subst hk0; obtain ⟨_, _, hcmd⟩ := evKg0_init; exact not_nextEventCollidesKeygen_init hcmd
  · by_cases hk_send : k ∈ sendCallIndices
    · exact not_nextEventCollidesKeygen_send_evicted hc hreal hrawA hrawB hk_send hexKg
    · obtain ⟨_, hp_proj⟩ :=
        explainsKeygen_to_legacy hc hreal hcompat (ev_events_compat_take (by omega)) hexKg
      have hCompatClean := ghostAndSemMatchSetup_gClean_real hfit0 hp_proj.hExp0.1
      by_cases hk3 : k = 3
      · subst hk3
        obtain ⟨hcmd3, _, pKg3, _, hin3, hpKg3, hp03, hbk3, hct3, hmsg3, hver3, _,
          hik3, hinner3, hspk3, hkpk3, hpkKg3, hpk03, hnotAct3⟩ := evKg3_prekey_facts
        have hex0_3 := explains_ssClean_real hfit0 hSpqr hCompatClean (m := 3) (by decide)
        obtain ⟨hr3, _, _, _, _, _⟩ :=
          shift_context_of_explains hcompat (ssClean_isClean 3) (ssClean_stepsNetSafe 3) hex0_3
        obtain ⟨hek_ok, hct_ok, hmsg_ok, hp_msg, hmac_ok, _, _⟩ :=
          cleanPreKeyRep_at_3_shift_props hfit0 hpk03
        have hrepN_3 := preKeyRep_mem_of_shift hc hcompat hCompatClean hr3
          hek_ok.2.2.1 hct_ok.2.2.1 hmsg_ok.2.2.1
          (fun _ hm => by rw [hp_msg] at hm; injection hm with hm; subst hm; exact hmac_ok)
          (fun _ hp0' _ => by
            rw [hp03] at hp0'; injection hp0' with hp0'; subst hp0'
            exact ⟨pKg3, hpKg3, hbk3, hct3, hmsg3, hver3, hik3, hinner3, hspk3, hkpk3,
              Or.inl ⟨hpkKg3, hpk03⟩⟩)
          (cleanPreKeyRep_mem_real hfit0 hSpqr hCompatClean).1
        rw [hin3] at hpKg3 hrepN_3
        exact not_nextEventCollidesKeygen_prekey_start hcmd3 hin3 (by decide) hpKg3 hnotAct3
          (clean_explainsKeygen hc hreal hPub hcompat hCompatClean (m := 3) (by decide))
          (not_readCollisionKeygen_clean hc hreal hPub hcompat hCompatClean (k := 3) (by decide))
          hrepN_3
          (not_bobStartCollides_clean3_keygen hc hreal hPub hcompat hCompatClean
            (ssClean_isClean 3) (ssClean_stepsNetSafe 3) hp03 hkpk3 hpkKg3 hpk03 hbk3 hct3 hinner3)
      · by_cases hk24' : k = 24
        · subst hk24'
          obtain ⟨hcmd24, _, _, _, hin24, hpKg24, hp024, hmsg24, hAct24⟩ := evKg24_prekey_facts
          have hex0_24 := explains_ssClean_real hfit0 hSpqr hCompatClean (m := 24) (Nat.le_refl 24)
          obtain ⟨hr24, _, _, _, _, _⟩ :=
            shift_context_of_explains hcompat (ssClean_isClean 24) (ssClean_stepsNetSafe 24) hex0_24
          obtain ⟨_, ht24_ok, hp_m24, hmac24, _, _⟩ :=
            cleanRecvTerm_whisper_shift_props (S := bridgeSem interp keygenSetup)
              (g := gClean (rC interp) clsReal) hfit0 (k := 24) (by decide)
          have hrepN_24 := hmsg24 ▸ recvRep_mem_of_shift hc hCompatClean hr24 ht24_ok.2.2.1
            (fun _ hm => by rw [hp_m24] at hm; injection hm with hm; subst hm; exact hmac24)
            (cleanRecvTerm_mem_24_real hfit0 hSpqr hCompatClean hp024)
          exact not_nextEventCollidesKeygen_prekey_promoted_of_noFullExplains
            hcmd24 hin24 (by decide) (hin24 ▸ hpKg24) hAct24
            (clean_explainsKeygen hc hreal hPub hcompat hCompatClean (m := 24) (Nat.le_refl 24))
            (not_readCollisionKeygen_clean hc hreal hPub hcompat hCompatClean (k := 24) (Nat.le_refl 24))
            hrepN_24
            (by rw [← traceKg_take_succ (by decide : 24 < 25), traceKg_take_25]
                exact not_explainsKeygen_full hc hreal hcompat)
            (not_recvCollisionOnKeygen_clean hc hreal hcompat hCompatClean
              (ssClean_isClean 24) (ssClean_stepsNetSafe 24) (k := 24) (by decide))
            (not_reselectCollisionOnKeygen_clean hc hreal hcompat hCompatClean (k := 24) (by decide))
        · obtain ⟨h, hh, rfl⟩ : ∃ h < 10, k = 5 + 2 * h := by
            simp only [sendCallIndices, List.mem_cons, List.not_mem_nil, or_false] at hk_send
            exact ⟨(k - 5) / 2, by omega, by omega⟩
          have hk_wr := hr_mem_whisper hh
          obtain ⟨⟨_, hcmd⟩, hin_eq, body, hin_cons, hnotPk⟩ := evKg_whisper_facts hh
          have hex0_k := explains_ssClean_real hfit0 hSpqr hCompatClean (m := 5 + 2 * h) (by omega)
          obtain ⟨hr_k, _, _, _, _, _⟩ :=
            shift_context_of_explains hcompat (ssClean_isClean (5 + 2 * h))
              (ssClean_stepsNetSafe (5 + 2 * h)) hex0_k
          obtain ⟨_, htk_ok, hp_mk, hmac_k, _, _⟩ :=
            cleanRecvTerm_whisper_shift_props (S := bridgeSem interp keygenSetup)
              (g := gClean (rC interp) clsReal) hfit0 hk_wr
          have hrep0_k := cleanRecvTerm_mem_whisper_real hfit0 hSpqr hCompatClean hh
          rw [show (ev (5 + 2 * h)).input.drop 1 = body by rw [← hin_eq, hin_cons]; rfl] at hrep0_k
          have hrepN_k := recvRep_mem_of_shift hc hCompatClean hr_k htk_ok.2.2.1
            (fun _ hm => by rw [hp_mk] at hm; injection hm with hm; subst hm; exact hmac_k) hrep0_k
          have w := Classical.choice (cleanHalfRound_at r0_fits_pinned validCoinLens_clsReal hh)
          have hsent_k : (runTrace (rC interp) (ssClean clsReal cleanSpqrIdxs (5 + 2 * h))).getMessageSentAt
              (55 + 14 * h + 6) = some (cleanRecvTerm (rC interp) clsReal cleanSpqrIdxs (5 + 2 * h)) := by
            rw [runTrace_eq_r0_real hfit0, cleanRecvTerm_eq_r0_real hfit0]; exact w.msg_sent
          have hex0_next := explains_ssClean_real hfit0 hSpqr hCompatClean (m := 5 + 2 * h + 1) (by omega)
          rw [ssClean_succ (ccs_get_recv clsReal hh), trace0_take_succ (by omega : 5 + 2 * h < 25),
              trace0_eq_cliTrace] at hex0_next
          have hAcc_k := modelAccepts_of_step_shift hc hreal keygenSetupWF_ev hPub hcompat
            (by rw [← traceKg_take_succ (by omega : 5 + 2 * h < 25), ← trace0_eq_cliTrace,
                    ← trace0_take_succ (by omega : 5 + 2 * h < 25), trace0_eq_cliTrace]
                exact ev_events_compat_take (by omega))
            (by rw [← traceKg_take_succ (by omega : 5 + 2 * h < 25)]; exact ev_bobBk_take _)
            (by rw [← ssClean_succ (ccs_get_recv clsReal hh)]; exact ssClean_stepsNetSafe _)
            (m := .messageDecrypt (hrReceiver h) (hrStHRecv h) (55 + 14 * h + 6) (55 + 14 * h + 2) 1)
            (msgIdx := 55 + 14 * h + 6) rfl rfl (fun _ _ => rfl) hsent_k hex0_next
          exact not_nextEventCollidesKeygen_whisper_of_accepts hcmd hin_cons hnotPk
            (clean_explainsKeygen hc hreal hPub hcompat hCompatClean (m := 5 + 2 * h) (by omega))
            (not_readCollisionKeygen_clean hc hreal hPub hcompat hCompatClean (k := 5 + 2 * h) (by omega))
            hrepN_k hAcc_k
            (not_recvCollisionOnKeygen_clean hc hreal hcompat hCompatClean
              (ssClean_isClean (5 + 2 * h)) (ssClean_stepsNetSafe (5 + 2 * h)) hk_wr)
            (not_reselectCollisionOnKeygen_clean hc hreal hcompat hCompatClean hk_wr)

/-- Dual-list coin freshness for `EvictedChainSkippedKeyCli.keygenSetup` and `traceKg`. -/
theorem coinsFresh_keygen : CoinsFreshKeygen keygenSetup traceKg :=
  NodesCerts.coinsFresh_keygen

/-- `EvictedChainSkippedKeyCli.traceKg` admits no valid symbolic explanation or collision excuse
under `cliCompShapeKeygen` for any ELF image `elf`, interpretation, and record state permitted by
`KeygenFitsPinned keygenSetup (filesOf evKgFilesA) (filesOf evKgFilesB) elf`. -/
theorem spec_half_keygen (elf : ElfImage) :
    (cliCompShapeKeygen elf).SpecHalf
      (KeygenFitsPinned keygenSetup (filesOf evKgFilesA) (filesOf evKgFilesB) elf)
      traceKg :=
  specHalfKeygen_of_noFull_and_noCol
    (fun _ _ hf => hf.2.1 ▸ keygenSetupWF_ev)
    (fun _ ⟨_, _⟩ ⟨_, hks, hrawA, hrawB, hc, hreal⟩ => by
      dsimp only at hks hrawA hrawB; subst hks
      exact not_explainsKeygen_full hc hreal (hrawA ▸ hrawB ▸ ev_keygenCompat))
    (fun _ ⟨_, _⟩ ⟨_, hks, hrawA, hrawB, hc, hreal⟩ => by
      dsimp only at hks hrawA hrawB; subst hks
      exact noCollisionFromKg_evicted hc hreal hrawA hrawB)

end Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.Nodes

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Mutants.Synthetic.Bug15.Witness
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoOrd
public import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealStep2
import BugInjection.Proofs.Binary.NodesClean4Helper
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.RealPrims.SpqrEval
import BugInjection.Proofs.Spec.SyntheticPromotedPrekeyHeaders.PphSendNoCollision
import Symbolic.Proofs.Tests.CliNonvacuity.SessionDag

/-!
Auxiliary lemmas for the `keygen` specification half of `SkippedKeyReplayCli`, delegating shared
4-call clean-prefix `ShiftTermOk` / `DhFlipKeysOk`, `ExtraLeavesDisjoint` / `DhKeysDisjoint`, and
trace-lookup proofs to `BugInjection.Proofs.Binary.NodesClean4Helper`.
-/

public section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Disproofs.Impl.SkippedKeyReplay.NodesHelper

open scoped LibsignalBinary.Proofs.Common.RflKernel
open scoped DY.Libsignal.Composed
open CryptoProofLib.Refinement (ExternInterpretation)
open DY (ExecTrace)
open DY.Libsignal.PQXDH (PQXDHState)
open DY.Libsignal.TripleRatchet (TRState kdfCk)
open DY.Libsignal.Composed.Refinement
  (Explains Ghost GhostAndSemMatchSetup MemoCollisionOn OpaqueSymbolSemantics ProtocolSetup Step
   VisEntry availableStates bobTrials gamma gamma' honestSaltsOf plaintextTerms randTerm runTrace
   storedRatchetKeys storedSecrets storedStates trialTerms whisperTrials)
open DY.Libsignal.Composed.Refinement.Cli
  (ExternContractsHoldCli RealPrimsMatch realCliHooks)
open Symbolic.BugInjection.Synthetic.Witnesses.SkippedKeyReplayCli (keygenSetup)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8 forceListBV8_eq)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval (RealSpqrSemantics)
open Symbolic.BugInjection.Proofs.SyntheticPromotedPrekeyHeaders
  (prefixTerms_memoInjGt7Excl_ev0_ev1_real)
open Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag (trStateProxyRoots)
open BugInjection.Proofs.Binary.NodesClean4Helper
  (clean4_bothOk_all dhKeysClean5 dhKeysClean6 extraAndDhDisjoint_clean4_c1
   extraAndDhDisjoint_clean4_call3 shiftBothOk_newTerms_c1 shiftBothOk_newTerms_ev3)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftMemo
  (ExtraLeavesDisjoint shiftExtraLeavesDisjointBool shiftExtraLeavesKg)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoOrd
  (DhFlipKeysOk DhKeysDisjoint ShiftTermOk dhFlipKeysOk_mono)

/-! ## 1. Single-Ghost `¬ MemoCollisionOn` at Call 2 (`ev2`, `"second"`) -/

theorem not_memoCollisionOn_ev2_real
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ss : List Step} {vis : List VisEntry}
    (hf : CliSetupMatchesRealPinned setup (interp, realCliHooks) r)
    (hex : Explains interp r S g ss vis [.run ev0, .run ev1])
    (hσ : g.σ (runTrace r ss).length 32 = ev2.input) :
    ¬ MemoCollisionOn interp r S g (fun u => u.AttackerKnows (runTrace r ss))
        (runTrace r ss) vis [randTerm (runTrace r ss).length 32]
        [randTerm (runTrace r ss).length 32] := by
  have hc := hf.1.2.1; have hReal := hf.1.2.2; have hwf := hf.1.1.1
  set tr := runTrace r ss
  have hrand : gamma' interp S g (randTerm tr.length 32) =
      { bytes := g.σ tr.length 32, shape := randTerm tr.length 32,
        memo := [(randTerm tr.length 32, randTerm tr.length 32, g.σ tr.length 32)] } :=
    Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.gamma'_randTerm interp S g tr.length 32
      (by decide)
  rintro ⟨x₁, hx₁, x₂, hx₂, hsh_ne, _, hpts₁, _, hbytes_eq⟩
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hrand, List.mem_singleton] at hx₁
  subst hx₁
  have hx₁_pts : randTerm tr.length 32 ∈ plaintextTerms vis ++ [randTerm tr.length 32] :=
    List.mem_append_right _ (List.mem_singleton.mpr rfl)
  obtain ⟨hnot_pts₂, hinj₂, _⟩ := hpts₁ hx₁_pts
  have hnot_vis₂ : x₂.1 ∉ plaintextTerms vis := fun hm => hnot_pts₂ (List.mem_append_left _ hm)
  rcases List.mem_append.mp hx₂ with hx₂_pfx | hx₂_new
  · obtain ⟨t, ht_mem, hx₂_mem⟩ := List.mem_flatMap.mp hx₂_pfx
    have hgt : 7 < x₂.2.2.length :=
      prefixTerms_memoInjGt7Excl_ev0_ev1_real hc hReal hwf hex t ht_mem x₂ hx₂_mem hinj₂ hnot_vis₂
    have hlen6 : x₂.2.2.length = 6 := by rw [← hbytes_eq, hσ, ev2_input_len]
    omega
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hrand, List.mem_singleton] at hx₂_new
    subst hx₂_new; exact hsh_ne rfl

/-! ## 2. `ShiftTermOk` & `DhFlipKeysOk` Wrappers -/

@[expose] def dhKeysSkr5 : List DY.Bytes :=
  [ikASkClean, ikBSkClean, spkBSkClean, randTerm 22 32, randTerm 24 32]

@[expose] def dhKeysSkr6 : List DY.Bytes :=
  dhKeysSkr5 ++ [dhsBClean]

theorem shiftTermOk_ek : ShiftTermOk oClean.ek := clean4_bothOk_all.1.1
theorem shiftTermOk_ct : ShiftTermOk oClean.ct := clean4_bothOk_all.2.1.1
theorem shiftTermOk_m1 : ShiftTermOk (m1Clean 64) := clean4_bothOk_all.2.2.1.1
theorem shiftTermOk_m2 : ShiftTermOk (m2Clean 64 64) := clean4_bothOk_all.2.2.2.1.1

theorem shiftTermOk_sends_clean :
    ∀ u ∈ [oClean.ek, oClean.ct, m1Clean 64, oClean.ek, oClean.ct, m2Clean 64 64],
      ShiftTermOk u := by
  intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact shiftTermOk_ek | exact shiftTermOk_ct | exact shiftTermOk_m1 | exact shiftTermOk_m2

theorem dhFlipKeysOk5_sends_clean :
    ∀ u ∈ [oClean.ek, oClean.ct, m1Clean 64, oClean.ek, oClean.ct, m2Clean 64 64],
      DhFlipKeysOk (· ∈ dhKeysSkr5) u := by
  have h := clean4_bothOk_all
  intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact h.1.2 | exact h.2.1.2 | exact h.2.2.1.2 | exact h.2.2.2.1.2

theorem shiftTermOk_pts_clean :
    ∀ u ∈ ([randTerm 31 32, randTerm 38 32] : List DY.Bytes), ShiftTermOk u := by
  intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl; exact clean4_bothOk_all.2.2.2.2.1.1; exact clean4_bothOk_all.2.2.2.2.2.1.1

theorem dhFlipKeysOk5_pts_clean :
    ∀ u ∈ ([randTerm 31 32, randTerm 38 32] : List DY.Bytes), DhFlipKeysOk (· ∈ dhKeysSkr5) u := by
  intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl; exact clean4_bothOk_all.2.2.2.2.1.2; exact clean4_bothOk_all.2.2.2.2.2.1.2

theorem dhFlipKeysOk6_of_5 {t : DY.Bytes} (h : DhFlipKeysOk (· ∈ dhKeysSkr5) t) :
    DhFlipKeysOk (· ∈ dhKeysSkr6) t :=
  dhFlipKeysOk_mono (fun _ hx => List.mem_append_left _ hx) h

theorem shiftTermOk_proxyRoots_all
    {ls : DY.PersistentLocalState.LocalState TRState}
    (hls : ls = ⟨"alice", stA0Clean⟩ ∨ ls = ⟨"alice", stA1Clean 64⟩ ∨
           ls = ⟨"alice", stA2Clean 64 64⟩ ∨ ls = ⟨"bob", stB3Clean 64 64⟩ ∨
           ls = ⟨"bob", stB4Clean 64 64⟩) :
    ∀ r ∈ trStateProxyRoots ls, ShiftTermOk r := by
  have h := clean4_bothOk_all
  intro r hr
  rcases hls with rfl | rfl | rfl | rfl | rfl
  · exact (h.2.2.2.2.2.2.2.2.1 _ (by simp) r hr).1
  · exact (h.2.2.2.2.2.2.2.2.1 _ (by simp) r hr).1
  · exact (h.2.2.2.2.2.2.2.2.1 _ (by simp) r hr).1
  · exact (h.2.2.2.2.2.2.2.2.2.1 _ (by simp) r hr).1
  · exact (h.2.2.2.2.2.2.2.2.2.1 _ (by simp) r hr).1

theorem dhFlipKeysOk5_proxyRoots_a
    {ls : DY.PersistentLocalState.LocalState TRState}
    (hls : ls = ⟨"alice", stA0Clean⟩ ∨ ls = ⟨"alice", stA1Clean 64⟩ ∨
           ls = ⟨"alice", stA2Clean 64 64⟩) :
    ∀ r ∈ trStateProxyRoots ls, DhFlipKeysOk (· ∈ dhKeysSkr5) r := by
  have h := clean4_bothOk_all
  intro r hr
  rcases hls with rfl | rfl | rfl
  · exact (h.2.2.2.2.2.2.2.2.1 _ (by simp) r hr).2
  · exact (h.2.2.2.2.2.2.2.2.1 _ (by simp) r hr).2
  · exact (h.2.2.2.2.2.2.2.2.1 _ (by simp) r hr).2

theorem dhFlipKeysOk5_proxyRoots_all_of_not_le
    (hnle : ¬ (dhsBClean ≤ stA0Clean.dhs))
    {ls : DY.PersistentLocalState.LocalState TRState}
    (hls : ls = ⟨"alice", stA0Clean⟩ ∨ ls = ⟨"alice", stA1Clean 64⟩ ∨
           ls = ⟨"alice", stA2Clean 64 64⟩ ∨ ls = ⟨"bob", stB3Clean 64 64⟩ ∨
           ls = ⟨"bob", stB4Clean 64 64⟩) :
    ∀ r ∈ trStateProxyRoots ls, DhFlipKeysOk (· ∈ dhKeysSkr5) r := by
  rcases hls with h0 | h1 | h2 | rfl | rfl
  · exact dhFlipKeysOk5_proxyRoots_a (Or.inl h0)
  · exact dhFlipKeysOk5_proxyRoots_a (Or.inr (Or.inl h1))
  · exact dhFlipKeysOk5_proxyRoots_a (Or.inr (Or.inr h2))
  · exact clean4_bothOk_all.2.2.2.2.2.2.2.2.2.2 hnle _ (by simp)
  · exact clean4_bothOk_all.2.2.2.2.2.2.2.2.2.2 hnle _ (by simp)

theorem dhFlipKeysOk6_proxyRoots_all
    {ls : DY.PersistentLocalState.LocalState TRState}
    (hls : ls = ⟨"alice", stA0Clean⟩ ∨ ls = ⟨"alice", stA1Clean 64⟩ ∨
           ls = ⟨"alice", stA2Clean 64 64⟩ ∨ ls = ⟨"bob", stB3Clean 64 64⟩ ∨
           ls = ⟨"bob", stB4Clean 64 64⟩) :
    ∀ r ∈ trStateProxyRoots ls, DhFlipKeysOk (· ∈ dhKeysSkr6) r := by
  intro r hr
  rcases hls with h0 | h1 | h2 | rfl | rfl
  · exact dhFlipKeysOk6_of_5 (dhFlipKeysOk5_proxyRoots_a (Or.inl h0) r hr)
  · exact dhFlipKeysOk6_of_5 (dhFlipKeysOk5_proxyRoots_a (Or.inr (Or.inl h1)) r hr)
  · exact dhFlipKeysOk6_of_5 (dhFlipKeysOk5_proxyRoots_a (Or.inr (Or.inr h2)) r hr)
  · exact (clean4_bothOk_all.2.2.2.2.2.2.2.2.2.1 _ (by simp) r hr).2
  · exact (clean4_bothOk_all.2.2.2.2.2.2.2.2.2.1 _ (by simp) r hr).2

theorem bobTrials_c2_eq_skr {r : ProtocolSetup} {tr : ExecTrace} (hp : FitsPins r) :
    ∃ os, bobTrials r tr p_c2 ⟨oClean.ek, oClean.ct, m2Clean 64 64⟩ (msg2Clean 64 64) =
      [{ peerIk := stA0Clean.myIk, myIk := stA0Clean.peerIk,
         extra := [oClean.keys.rk, oClean.keys.ck, oClean.keys.pqr,
                   stA0Clean.cks, (stA2Clean 64 64).cks, (kdfCk stA0Clean.cks).2],
         ownSalts := os, seed? := some (kdfCk (stA1Clean 64).cks).2 }] :=
  ⟨[spqrKeyC2TrialClean], bobTrials_c2_eq hp⟩

theorem shiftTermOk_newTerms_ev3 {r : ProtocolSetup} {tr : ExecTrace} (hp : FitsPins r) :
    ∀ u ∈ [oClean.ek, oClean.ct, m2Clean 64 64] ++
        (bobTrials r tr p_c2 ⟨oClean.ek, oClean.ct, m2Clean 64 64⟩ (msg2Clean 64 64)).flatMap
          (trialTerms [DY.Spqr.zeroKey, salt1Clean 64, salt2Clean 64 64] (msg2Clean 64 64)),
      ShiftTermOk u := fun u hu => (shiftBothOk_newTerms_ev3 hp u hu).1

theorem dhFlipKeysOk5_newTerms_ev3 {r : ProtocolSetup} {tr : ExecTrace} (hp : FitsPins r) :
    ∀ u ∈ [oClean.ek, oClean.ct, m2Clean 64 64] ++
        (bobTrials r tr p_c2 ⟨oClean.ek, oClean.ct, m2Clean 64 64⟩ (msg2Clean 64 64)).flatMap
          (trialTerms [DY.Spqr.zeroKey, salt1Clean 64, salt2Clean 64 64] (msg2Clean 64 64)),
      DhFlipKeysOk (· ∈ dhKeysSkr5) u := fun u hu => (shiftBothOk_newTerms_ev3 hp u hu).2

theorem shiftTermOk_newTerms_c1 {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S) (hp : FitsPins r) (hsetup : GhostAndSemMatchSetup interp r S g)
    (havail : ∀ st ∈ availableStates r0 tr,
      st = stA0Clean ∨ st = stA1Clean 64 ∨ st = stA2Clean 64 64 ∨
      st = stB3Clean 64 64 ∨ st = stB4Clean 64 64)
    (hsk : ∀ i, i < tr.length → ∀ s pk n seed rIdx srcIdx,
      tr.getEventAt DY.Libsignal.TripleRatchet.TREvent i =
        some (.SkippedKeyStored s pk n seed rIdx srcIdx) →
      pk = DY.DiffieHellman.dhPk stA0Clean.dhs ∧ n = 0 ∧ seed = (kdfCk stA0Clean.cks).2) :
    ∀ u ∈ m1Clean 64 ::
        (whisperTrials interp r S (gClean g) tr (msg1Clean 64)).flatMap
          (trialTerms [DY.Spqr.zeroKey, salt1Clean 64, salt2Clean 64 64] (msg1Clean 64)),
      ShiftTermOk u :=
  fun u hu => (shiftBothOk_newTerms_c1 hc hReal hSpqr hp hsetup havail hsk u hu).1

theorem dhFlipKeysOk5_newTerms_c1 {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S) (hp : FitsPins r) (hsetup : GhostAndSemMatchSetup interp r S g)
    (havail : ∀ st ∈ availableStates r0 tr,
      st = stA0Clean ∨ st = stA1Clean 64 ∨ st = stA2Clean 64 64 ∨
      st = stB3Clean 64 64 ∨ st = stB4Clean 64 64)
    (hsk : ∀ i, i < tr.length → ∀ s pk n seed rIdx srcIdx,
      tr.getEventAt DY.Libsignal.TripleRatchet.TREvent i =
        some (.SkippedKeyStored s pk n seed rIdx srcIdx) →
      pk = DY.DiffieHellman.dhPk stA0Clean.dhs ∧ n = 0 ∧ seed = (kdfCk stA0Clean.cks).2) :
    ∀ u ∈ m1Clean 64 ::
        (whisperTrials interp r S (gClean g) tr (msg1Clean 64)).flatMap
          (trialTerms [DY.Spqr.zeroKey, salt1Clean 64, salt2Clean 64 64] (msg1Clean 64)),
      DhFlipKeysOk (· ∈ dhKeysSkr5) u :=
  fun u hu => (shiftBothOk_newTerms_c1 hc hReal hSpqr hp hsetup havail hsk u hu).2

/-! ## 3. Kernel-Certified `ExtraLeavesDisjoint` & `DhKeysDisjoint` -/

set_option maxRecDepth 400000 in
private theorem skr_extra_disjoint_fast :
    (forceListBV8 keygenSetup.coinsA fun cA =>
     forceListBV8 keygenSetup.coinsB fun cB =>
       shiftExtraLeavesDisjointBool cleanMasterCsLit [[0x01#8, 0x00#8]]
         (shiftExtraLeavesKg
           ⟨keygenSetup.alice, keygenSetup.bob, keygenSetup.aliceAddr, keygenSetup.bobAddr,
            keygenSetup.nA, keygenSetup.nB, cA, cB⟩ false)) = true := by
  rfl_kernel

private theorem skr_extra_disjoint_bool :
    shiftExtraLeavesDisjointBool cleanMasterCsLit [[0x01#8, 0x00#8]]
      (shiftExtraLeavesKg keygenSetup false) = true := by
  have h := skr_extra_disjoint_fast; rw [forceListBV8_eq, forceListBV8_eq] at h; exact h

private theorem skr_extra_len8_fast :
    (forceListBV8 keygenSetup.coinsA fun cA =>
     forceListBV8 keygenSetup.coinsB fun cB =>
       (shiftExtraLeavesKg
         ⟨keygenSetup.alice, keygenSetup.bob, keygenSetup.aliceAddr, keygenSetup.bobAddr,
          keygenSetup.nA, keygenSetup.nB, cA, cB⟩ false).all
         (fun e => decide (8 ≤ e.2.2.length))) = true := by
  rfl_kernel

private theorem skr_extra_len8_bool :
    (shiftExtraLeavesKg keygenSetup false).all (fun e => decide (8 ≤ e.2.2.length)) = true := by
  have h := skr_extra_len8_fast; rw [forceListBV8_eq, forceListBV8_eq] at h; exact h

theorem extraLeavesDisjoint_ev3_real {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S) (hp : FitsPins r) (hsetup : GhostAndSemMatchSetup interp r S g) :
    ExtraLeavesDisjoint interp r S (gClean g) (tr3Clean 64 64) (vis3Clean 64 64)
      ([oClean.ek, oClean.ct, m2Clean 64 64] ++
        (bobTrials r (tr3Clean 64 64) p_c2 ⟨oClean.ek, oClean.ct, m2Clean 64 64⟩ (msg2Clean 64 64)).flatMap
          (trialTerms [DY.Spqr.zeroKey, salt1Clean 64, salt2Clean 64 64] (msg2Clean 64 64)))
      (shiftExtraLeavesKg keygenSetup false) := by
  rw [← runTrace_ss3Clean hp, ← honestSaltsOf_ss3Clean hp]
  exact (extraAndDhDisjoint_clean4_call3 hc hReal hSpqr hp hsetup
    skr_extra_disjoint_bool skr_extra_len8_bool).1

theorem dhKeysDisjoint_ev3_real {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S) (hp : FitsPins r) (hsetup : GhostAndSemMatchSetup interp r S g) :
    DhKeysDisjoint interp r S (gClean g) (tr3Clean 64 64) (vis3Clean 64 64)
      ([oClean.ek, oClean.ct, m2Clean 64 64] ++
        (bobTrials r (tr3Clean 64 64) p_c2 ⟨oClean.ek, oClean.ct, m2Clean 64 64⟩ (msg2Clean 64 64)).flatMap
          (trialTerms [DY.Spqr.zeroKey, salt1Clean 64, salt2Clean 64 64] (msg2Clean 64 64)))
      (shiftExtraLeavesKg keygenSetup false) dhKeysSkr5 := by
  rw [← runTrace_ss3Clean hp, ← honestSaltsOf_ss3Clean hp]
  exact (extraAndDhDisjoint_clean4_call3 hc hReal hSpqr hp hsetup
    skr_extra_disjoint_bool skr_extra_len8_bool).2

theorem extraLeavesDisjoint_c1_real {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace} {vis : List VisEntry}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S) (hp : FitsPins r) (hsetup : GhostAndSemMatchSetup interp r S g)
    (hpt : plaintextTerms vis = [randTerm 31 32, randTerm 38 32])
    (hsend : (vis.filter (·.kind == .send)).flatMap (·.terms) =
      [oClean.ek, oClean.ct, m1Clean 64, oClean.ek, oClean.ct, m2Clean 64 64])
    (hst : ∀ ls ∈ storedStates r0 tr,
      ls = ⟨"alice", stA0Clean⟩ ∨ ls = ⟨"alice", stA1Clean 64⟩ ∨ ls = ⟨"alice", stA2Clean 64 64⟩ ∨
      ls = ⟨"bob", stB3Clean 64 64⟩ ∨ ls = ⟨"bob", stB4Clean 64 64⟩)
    (hsec_eq : storedSecrets tr = storedSecrets (tr3Clean 64 64))
    (havail : ∀ st ∈ availableStates r0 tr,
      st = stA0Clean ∨ st = stA1Clean 64 ∨ st = stA2Clean 64 64 ∨
      st = stB3Clean 64 64 ∨ st = stB4Clean 64 64)
    (hsk : ∀ i, i < tr.length → ∀ s pk n seed rIdx srcIdx,
      tr.getEventAt DY.Libsignal.TripleRatchet.TREvent i =
        some (.SkippedKeyStored s pk n seed rIdx srcIdx) →
      pk = DY.DiffieHellman.dhPk stA0Clean.dhs ∧ n = 0 ∧ seed = (kdfCk stA0Clean.cks).2) :
    ExtraLeavesDisjoint interp r S (gClean g) tr vis
      (m1Clean 64 ::
        (whisperTrials interp r S (gClean g) tr (msg1Clean 64)).flatMap
          (trialTerms [DY.Spqr.zeroKey, salt1Clean 64, salt2Clean 64 64] (msg1Clean 64)))
      (shiftExtraLeavesKg keygenSetup false) :=
  (extraAndDhDisjoint_clean4_c1 (dhKeys := dhKeysSkr5) hc hReal hSpqr hp hsetup
    skr_extra_disjoint_bool skr_extra_len8_bool hpt hsend hst hsec_eq havail hsk
    (fun _ h => List.mem_append_left _ h)).1

theorem dhKeysDisjoint_c1_real_of_not_le {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace} {vis : List VisEntry}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S) (hp : FitsPins r) (hsetup : GhostAndSemMatchSetup interp r S g)
    (hpt : plaintextTerms vis = [randTerm 31 32, randTerm 38 32])
    (hsend : (vis.filter (·.kind == .send)).flatMap (·.terms) =
      [oClean.ek, oClean.ct, m1Clean 64, oClean.ek, oClean.ct, m2Clean 64 64])
    (hst : ∀ ls ∈ storedStates r0 tr,
      ls = ⟨"alice", stA0Clean⟩ ∨ ls = ⟨"alice", stA1Clean 64⟩ ∨ ls = ⟨"alice", stA2Clean 64 64⟩ ∨
      ls = ⟨"bob", stB3Clean 64 64⟩ ∨ ls = ⟨"bob", stB4Clean 64 64⟩)
    (hsec_eq : storedSecrets tr = storedSecrets (tr3Clean 64 64))
    (havail : ∀ st ∈ availableStates r0 tr,
      st = stA0Clean ∨ st = stA1Clean 64 ∨ st = stA2Clean 64 64 ∨
      st = stB3Clean 64 64 ∨ st = stB4Clean 64 64)
    (hsk : ∀ i, i < tr.length → ∀ s pk n seed rIdx srcIdx,
      tr.getEventAt DY.Libsignal.TripleRatchet.TREvent i =
        some (.SkippedKeyStored s pk n seed rIdx srcIdx) →
      pk = DY.DiffieHellman.dhPk stA0Clean.dhs ∧ n = 0 ∧ seed = (kdfCk stA0Clean.cks).2) :
    DhKeysDisjoint interp r S (gClean g) tr vis
      (m1Clean 64 ::
        (whisperTrials interp r S (gClean g) tr (msg1Clean 64)).flatMap
          (trialTerms [DY.Spqr.zeroKey, salt1Clean 64, salt2Clean 64 64] (msg1Clean 64)))
      (shiftExtraLeavesKg keygenSetup false) dhKeysSkr5 :=
  (extraAndDhDisjoint_clean4_c1 (dhKeys := dhKeysSkr5) hc hReal hSpqr hp hsetup
    skr_extra_disjoint_bool skr_extra_len8_bool hpt hsend hst hsec_eq havail hsk
    (fun _ h => List.mem_append_left _ h)).2

theorem dhKeysDisjoint_c1_real_of_le {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace} {vis : List VisEntry}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S) (hp : FitsPins r) (hsetup : GhostAndSemMatchSetup interp r S g)
    (_hle : dhsBClean ≤ stA0Clean.dhs)
    (hpt : plaintextTerms vis = [randTerm 31 32, randTerm 38 32])
    (hsend : (vis.filter (·.kind == .send)).flatMap (·.terms) =
      [oClean.ek, oClean.ct, m1Clean 64, oClean.ek, oClean.ct, m2Clean 64 64])
    (hst : ∀ ls ∈ storedStates r0 tr,
      ls = ⟨"alice", stA0Clean⟩ ∨ ls = ⟨"alice", stA1Clean 64⟩ ∨ ls = ⟨"alice", stA2Clean 64 64⟩ ∨
      ls = ⟨"bob", stB3Clean 64 64⟩ ∨ ls = ⟨"bob", stB4Clean 64 64⟩)
    (hsec_eq : storedSecrets tr = storedSecrets (tr3Clean 64 64))
    (havail : ∀ st ∈ availableStates r0 tr,
      st = stA0Clean ∨ st = stA1Clean 64 ∨ st = stA2Clean 64 64 ∨
      st = stB3Clean 64 64 ∨ st = stB4Clean 64 64)
    (hsk : ∀ i, i < tr.length → ∀ s pk n seed rIdx srcIdx,
      tr.getEventAt DY.Libsignal.TripleRatchet.TREvent i =
        some (.SkippedKeyStored s pk n seed rIdx srcIdx) →
      pk = DY.DiffieHellman.dhPk stA0Clean.dhs ∧ n = 0 ∧ seed = (kdfCk stA0Clean.cks).2) :
    DhKeysDisjoint interp r S (gClean g) tr vis
      (m1Clean 64 ::
        (whisperTrials interp r S (gClean g) tr (msg1Clean 64)).flatMap
          (trialTerms [DY.Spqr.zeroKey, salt1Clean 64, salt2Clean 64 64] (msg1Clean 64)))
      (shiftExtraLeavesKg keygenSetup false) dhKeysSkr6 :=
  (extraAndDhDisjoint_clean4_c1 (dhKeys := dhKeysSkr6) hc hReal hSpqr hp hsetup
    skr_extra_disjoint_bool skr_extra_len8_bool hpt hsend hst hsec_eq havail hsk
    (fun _ h => h)).2

/-! ## 4. `noPostPqSt`, `getMessageSentAt`, & Ratchet-Key Injectivity -/

theorem noPostPqSt_tr3Clean (i : Nat) (hi : 22 ≤ i) :
    (tr3Clean 64 64).getLocalStateAt PQXDHState i = none :=
  BugInjection.Proofs.Binary.NodesClean4Helper.noPostPqSt_tr3Clean 64 64 i hi

theorem noPostPqSt_tr4Clean (i : Nat) (hi : 22 ≤ i) :
    (tr4Clean 64 64).getLocalStateAt PQXDHState i = none :=
  BugInjection.Proofs.Binary.NodesClean4Helper.noPostPqSt_tr4Clean 64 64 i hi

theorem noPostPqSt_tr5Clean (i : Nat) (hi : 22 ≤ i) :
    (tr5Clean 64 64).getLocalStateAt PQXDHState i = none :=
  BugInjection.Proofs.Binary.NodesClean4Helper.noPostPqSt_tr5Clean 64 64 i hi

theorem tr3Clean_net_25_26_44 :
    (tr3Clean 64 64).getMessageSentAt 25 = some oClean.ek ∧
    (tr3Clean 64 64).getMessageSentAt 26 = some oClean.ct ∧
    (tr3Clean 64 64).getMessageSentAt 44 = some (m2Clean 64 64) :=
  BugInjection.Proofs.Binary.NodesClean4Helper.tr3Clean_net_25_26_44

theorem rk_inj_c1_real {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S) (hp : FitsPins r) (hsetup : GhostAndSemMatchSetup interp r S g)
    (havail : ∀ st ∈ availableStates r0 tr,
      st = stA0Clean ∨ st = stA1Clean 64 ∨ st = stA2Clean 64 64 ∨
      st = stB3Clean 64 64 ∨ st = stB4Clean 64 64)
    (hsk : ∀ i, i < tr.length → ∀ s pk n seed rIdx srcIdx,
      tr.getEventAt DY.Libsignal.TripleRatchet.TREvent i =
        some (.SkippedKeyStored s pk n seed rIdx srcIdx) →
      pk = DY.DiffieHellman.dhPk stA0Clean.dhs ∧ n = 0 ∧ seed = (kdfCk stA0Clean.cks).2) :
    ∀ rk ∈ storedRatchetKeys r tr (msg1Clean 64),
      gamma interp S (gClean g) rk = gamma interp S (gClean g) (msg1Clean 64).ratchetKey →
      rk = (msg1Clean 64).ratchetKey :=
  BugInjection.Proofs.Binary.NodesClean4Helper.rk_inj_c1_real hc hReal hSpqr hp hsetup havail hsk

end Symbolic.BugInjection.Disproofs.Impl.SkippedKeyReplay.NodesHelper

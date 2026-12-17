/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Framework.KeygenShape
public import BugInjection.Mutants.Natural.Bug20.Witness
public import BugInjection.Proofs.Binary.N20SkippedMessageKeyFindWithoutRemove.Files
import BugInjection.Proofs.Binary.N20SkippedMessageKeyFindWithoutRemove.NodesHelper
import BugInjection.Proofs.Binary.NodesSpecKit
import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.ImplTrace
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ForwardProj
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendLift
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftExplain
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoCol
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoOrd
import BugInjection.Proofs.Spec.Natural20SkippedMessageKeyFindWithoutRemove.Defs
import BugInjection.Proofs.Spec.Natural20SkippedMessageKeyFindWithoutRemove.ImplTraceReal
import BugInjection.Proofs.Spec.Natural20SkippedMessageKeyFindWithoutRemove.RealDisproof
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.Defs
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealStep1
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealStep2

/-!
ELF-independent directory-opaque `keygen` specification premise (`spec_half_keygen`) and
coin-freshness theorem (`coinsFresh_keygen`) for `N20SkippedMessageKeyFindWithoutRemoveCli`
(`natural-20-skipped-message-key-find-without-remove`).
-/

public section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 400000

namespace Symbolic.BugInjection.Disproofs.Impl.N20SkippedMessageKeyFindWithoutRemove.Nodes

open scoped DY.Libsignal.Composed
open scoped LibsignalBinary.Proofs.Common.RflKernel
open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (filesOf)
open DY.DiffieHellman (dhPk)
open DY.Libsignal.HwEvents (EnvEvent RunEvent)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.Composed.Refinement
  (BobSessionStartCollidesOrImplicitRejectsOn gamma storedRatchetKeys)
open DY.Libsignal.Composed.Refinement.Keygen (CliEventKg CoinsFreshKeygen)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.NaturalMutants.Witnesses.N20SkippedMessageKeyFindWithoutRemoveCli
  (keygenSetup setup trace traceKg)
open Symbolic.BugInjection.Disproofs.Impl.N20SkippedMessageKeyFindWithoutRemove.Files
  (n20KgFilesA n20KgFilesB)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8 forceListBV8_eq)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.ImplTrace (coins1 coins2 coins3 pt1 pt2)
open Symbolic.BugInjection.Proofs.Natural20SkippedMessageKeyFindWithoutRemove.Defs
  (evStop leakSeed0 leakSpqr skrSetup trace_eq)
open Symbolic.BugInjection.Proofs.Natural20SkippedMessageKeyFindWithoutRemove.ImplTraceReal
open Symbolic.BugInjection.Proofs.Natural20SkippedMessageKeyFindWithoutRemove.RealDisproof
  (not_explains_trace_real)
open Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay hiding setup trace trace_eq
open Symbolic.BugInjection.Disproofs.Impl.N20SkippedMessageKeyFindWithoutRemove.NodesHelper
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ForwardProj
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendLift
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftExplain
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoCol
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoOrd
open BugInjection.Proofs.Binary.NodesSpecKit

/-! ## 1. Event Extractors, Coin Freshness, & Fast Kernel Certificates -/

private def n20Ev0Kg : RunEvent := getRunEv traceKg 0
private def n20Ev1Kg : RunEvent := getRunEv traceKg 1
private def n20Ev2Kg : RunEvent := getRunEv traceKg 2
private def n20Ev3Kg : RunEvent := getRunEv traceKg 3
private def n20Ev4Kg : RunEvent := getRunEv traceKg 4
private def n20Leak0Kg : EnvEvent :=
  match traceKg[5]? with | some (CliEventKg.env e) => e | _ => .leak "" []
private def n20Leak1Kg : EnvEvent :=
  match traceKg[6]? with | some (CliEventKg.env e) => e | _ => .leak "" []
private def n20Ev5Kg : RunEvent := getRunEv traceKg 7

private abbrev evs2Kg : List CliEventKg := [.run n20Ev0Kg, .run n20Ev1Kg]
private abbrev evs3Kg : List CliEventKg := [.run n20Ev0Kg, .run n20Ev1Kg, .run n20Ev2Kg]
private abbrev evs4Kg : List CliEventKg := [.run n20Ev0Kg, .run n20Ev1Kg, .run n20Ev2Kg, .run n20Ev3Kg]
private abbrev evs5Kg : List CliEventKg :=
  [.run n20Ev0Kg, .run n20Ev1Kg, .run n20Ev2Kg, .run n20Ev3Kg, .run n20Ev4Kg]

private theorem traceKg_eq :
    traceKg =
      [.run n20Ev0Kg, .run n20Ev1Kg, .run n20Ev2Kg, .run n20Ev3Kg, .run n20Ev4Kg,
       .env n20Leak0Kg, .env n20Leak1Kg, .run n20Ev5Kg] := rfl

/-- Dual-list coin freshness for `N20SkippedMessageKeyFindWithoutRemoveCli.keygenSetup` and
`traceKg`. -/
theorem coinsFresh_keygen : CoinsFreshKeygen keygenSetup traceKg := by decide +kernel

private theorem n20_compat :
    checkKeygenCompatLegacy keygenSetup setup (filesOf n20KgFilesA) (filesOf n20KgFilesB) = true := by
  rfl_kernel

private def ev0Fast : RunEvent := { ev0 with input := ev0InFast, coins := ev0CoinsLit, exit := some (0, []) }
private def ev1Fast : RunEvent := { ev1 with input := pt1, coins := coins1, exit := some (0, c1Fast) }
private def ev2Fast : RunEvent := { ev2 with input := pt2, coins := coins2, exit := some (0, c2Fast) }
private def ev3Fast : RunEvent := { ev3 with input := c2Fast, coins := coins3, exit := some (0, pt2) }
private def ev4Fast : RunEvent := { ev4 with input := c1Fast, coins := coins4N20, exit := some (0, pt4Out) }
private def evSFast : RunEvent := { evStop with input := [], coins := coins5N20, exit := some (1, []) }

private theorem n20_events_compat_forced :
    (forceListBV8 keygenSetup.coinsA fun cA =>
     forceListBV8 keygenSetup.coinsB fun cB =>
     forceListBV8 setup.kyberPk fun kpk =>
     forceListBV8 setup.kyberSec fun ksec =>
      checkEventsCompat
        ⟨keygenSetup.alice, keygenSetup.bob, keygenSetup.aliceAddr, keygenSetup.bobAddr,
          keygenSetup.nA, keygenSetup.nB, cA, cB⟩
        ⟨setup.aliceId, setup.bobId, setup.spk, setup.spkSig, kpk, setup.kyberPkSig, ksec,
          setup.regIdA, setup.regIdB, setup.spkId, setup.kpkId, setup.kyberCts,
          setup.torsionShifts, setup.withOpk, setup.opkId, setup.opk⟩
        traceKg
        [.run ev0Fast, .run ev1Fast, .run ev2Fast, .run ev3Fast, .run ev4Fast,
         .env (.leak "bob" leakSeed0Fast), .env (.leak "bob" leakSpqrFast), .run evSFast]) = true := by
  rfl_kernel

private theorem n20_events_compat :
    checkEventsCompat keygenSetup setup traceKg trace = true := by
  have hev0_ex : ev0.exit = some (0, []) := by
    change some (0, Symbolic.BugInjection.hexBytes "") = some (0, []); decide +kernel
  have hev1_in : ev1.input = pt1 := by decide +kernel
  have hev1_c : ev1.coins = coins1 := by decide +kernel
  have hev2_in : ev2.input = pt2 := by decide +kernel
  have hev2_c : ev2.coins = coins2 := by decide +kernel
  have hev3_c : ev3.coins = coins3 := by decide +kernel
  have hevS_ex : evStop.exit = some (1, []) := by
    unfold evStop; change some (1, Symbolic.BugInjection.hexBytes "") = some (1, []); decide +kernel
  have hev0 : ev0 = ev0Fast := by
    unfold ev0Fast; rw [runEvent_eta ev0, ev0_input_eq_fast, ev0_coins_eq_lit, hev0_ex]
  have hev1 : ev1 = ev1Fast := by
    unfold ev1Fast; rw [runEvent_eta ev1, hev1_in, hev1_c, ev1_exit_eq_fast]
  have hev2 : ev2 = ev2Fast := by
    unfold ev2Fast; rw [runEvent_eta ev2, hev2_in, hev2_c, ev2_exit_eq_fast]
  have hev3 : ev3 = ev3Fast := by
    unfold ev3Fast; rw [runEvent_eta ev3, ev3_input_eq_fast, hev3_c, ev3_exit_eq_ev2_input, hev2_in]
  have hev4 : ev4 = ev4Fast := by
    unfold ev4Fast; rw [runEvent_eta ev4, ev4_input_eq_fast, ev4_coins_eq, ev4_exit_eq]
  have hevS : evStop = evSFast := by
    unfold evSFast; rw [runEvent_eta evStop, evStop_in_eq, evStop_coins_eq, hevS_ex]
  change checkEventsCompat keygenSetup setup traceKg
    Symbolic.BugInjection.Proofs.Natural20SkippedMessageKeyFindWithoutRemove.Defs.trace = true
  rw [trace_eq, hev0, hev1, hev2, hev3, hev4, leakSeed0_eq, leakSpqr_eq, hevS]
  have h := n20_events_compat_forced
  rw [forceListBV8_eq, forceListBV8_eq, forceListBV8_eq, forceListBV8_eq] at h
  exact h

private theorem n20_ec5 :
    checkEventsCompat keygenSetup setup evs5Kg [.run ev0, .run ev1, .run ev2, .run ev3, .run ev4] = true :=
  checkEventsCompat_prefix_noClear (ys := [.env n20Leak0Kg, .env n20Leak1Kg, .run n20Ev5Kg])
    (ys0 := [.env (.leak "bob" leakSeed0), .env (.leak "bob" leakSpqr), .run evStop]) rfl rfl (by
      have h := n20_events_compat
      change checkEventsCompat keygenSetup setup traceKg
        Symbolic.BugInjection.Proofs.Natural20SkippedMessageKeyFindWithoutRemove.Defs.trace = true at h
      rwa [traceKg_eq, trace_eq] at h)

private theorem n20_ec4 :
    checkEventsCompat keygenSetup setup evs4Kg [.run ev0, .run ev1, .run ev2, .run ev3] = true :=
  checkEventsCompat_prefix_noClear (ys := [.run n20Ev4Kg]) (ys0 := [.run ev4]) rfl rfl n20_ec5

private theorem n20_ec3 :
    checkEventsCompat keygenSetup setup evs3Kg [.run ev0, .run ev1, .run ev2] = true :=
  checkEventsCompat_prefix_noClear (ys := [.run n20Ev3Kg]) (ys0 := [.run ev3]) rfl rfl n20_ec4

private theorem n20_ec2 :
    checkEventsCompat keygenSetup setup evs2Kg [.run ev0, .run ev1] = true :=
  checkEventsCompat_prefix_noClear (ys := [.run n20Ev2Kg]) (ys0 := [.run ev2]) rfl rfl n20_ec3

private theorem n20_bobBk5 : checkBobBaseKeyConsistent keygenSetup evs5Kg = true := by rfl_kernel
private theorem n20_fresh3 :
    checkPreKeyFresh keygenSetup evs3Kg n20Ev3Kg.input c2Fast = true := by rfl_kernel
private theorem n20_prom4 :
    checkPromotedPreKey keygenSetup evs4Kg n20Ev4Kg.input c1Fast = true := by rfl_kernel
private theorem n20Ev4_head_ne_whisper : n20Ev4Kg.input.head? ≠ some wireWhisperTag := by decide +kernel
private theorem n20Ev1Kg_len_lt32 : n20Ev1Kg.input.length < 32 := by decide +kernel
private theorem n20Ev2Kg_len_ne32 : n20Ev2Kg.input.length ≠ 32 := by decide +kernel
private theorem n20Ev2Kg_len_ne64 : n20Ev2Kg.input.length ≠ 64 := by decide +kernel
private theorem n20Ev2Kg_len_eq6 : n20Ev2Kg.input.length = 6 := by decide +kernel

/-! ## 2. ELF-Independent Directory-Opaque `keygen` Specification Half -/

/-- `N20SkippedMessageKeyFindWithoutRemoveCli.traceKg` admits no valid directory-opaque `keygen`
symbolic explanation or collision excuse under any real-primitive interpretation permitted by
`KeygenFitsPinned`. -/
theorem spec_half_keygen (elf : ElfImage) :
    (cliCompShapeKeygen elf).SpecHalf
      (KeygenFitsPinned keygenSetup (filesOf n20KgFilesA) (filesOf n20KgFilesB) elf)
      traceKg := by
  refine specHalfKeygen_of_compat_and_noCol (keygenCompatLegacy_of_check n20_compat) n20_events_compat
    (fun _ _ S hf _ g0 ss0 vis0 hex0 => not_explains_trace_real hf S g0 ss0 vis0 hex0)
    fun interp {_} kb hwf hc hreal hcompat _ => ?_
  let interp' := patchedInterp interp setup keygenSetup
  let r0' := patchedRec interp setup keygenSetup
  let S0 := bridgeSem interp keygenSetup
  have hf := cliSetupMatchesRealPinned_of_keygen hc hreal hcompat
  have hf_skr : Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.CliSetupMatchesRealPinned
      skrSetup (interp', DY.Libsignal.Composed.Refinement.Cli.realCliHooks) r0' := hf
  have hp0 := fitsPins_of_realPinned hf_skr
  have hc0 := hf.1.2.1; have hReal0 := hf.1.2.2
  have hSpqr := realSpqrMatch_bridgeSem interp keygenSetup
  have hBob3 := checkBobBaseKeyConsistent_prefix (evs₁ := evs3Kg) (evs₂ := [.run n20Ev3Kg, .run n20Ev4Kg]) n20_bobBk5
  have hBob4 := checkBobBaseKeyConsistent_prefix (evs₁ := evs4Kg) (evs₂ := [.run n20Ev4Kg]) n20_bobBk5
  have hClean3 := stepsClean_of_bool (ss := ss3Clean 64 64) (by decide)
  have hClean4 := stepsClean_of_bool (ss := ss4Clean 64 64) (by decide)
  have hNet3 := stepsNetSafe_of_noNetBool (ss := ss3Clean 64 64) rfl
  have hNet4 := stepsNetSafe_of_noNetBool (ss := ss4Clean 64 64) rfl
  have hNet5 := stepsNetSafe_of_noNetBool (ss := ss5Clean 64 64) rfl
  have hsm := n20_shiftTermOk_all; have hdk := n20_dhFlipKeysOk_all
  have hSendsOk : ∀ u ∈ [oClean.ek, oClean.ct, m1Clean 64, oClean.ek, oClean.ct, m2Clean 64 64],
      ShiftTermOk u ∧ DhFlipKeysOk (· ∈ n20DhKeys3) u := by
    intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact ⟨hsm.1, hdk.1⟩ | exact ⟨hsm.2.1, hdk.2.1⟩ | exact ⟨hsm.2.2.1, hdk.2.2.1⟩ | exact ⟨hsm.2.2.2.1, hdk.2.2.2.1⟩
  have hPtsOk : ∀ u ∈ cleanPts, ShiftTermOk u ∧ DhFlipKeysOk (· ∈ n20DhKeys3) u := by
    intro u hu; simp only [cleanPts, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact ⟨hsm.2.2.2.2.1, hdk.2.2.2.2.1⟩
    · exact ⟨hsm.2.2.2.2.2.1, hdk.2.2.2.2.2.1⟩
  obtain ⟨hhead3, pKg3, hAlign3, hnotAct3⟩ :=
    preKeyFresh_of_check (ev3_input_eq_fast ▸ parsePreKeyWire_ev3) n20_fresh3
  rw [traceKg_eq]
  -- Call 0 (`alice init`)
  refine noCollisionFromKg_init rfl ?_
  simp only [List.nil_append]
  -- Call 1 (`alice send "first"`, 5B)
  refine noCollisionFromKg_run (fun _ _ _ hex =>
    not_nextEventCollidesKeygen_send_lt32_of_noPriorSendRecv hc hreal hwf hcompat.2.2.2.2.1
      (Or.inl hcompat.2.2.2.2.2.1) (evs₁Kg := [.run n20Ev0Kg]) rfl rfl n20Ev1Kg_len_lt32 hex) ?_
  -- Call 2 (`alice send "second"`, 6B)
  refine noCollisionFromKg_send_of_legacy hc hreal hcompat n20_ec2 rfl n20Ev2Kg_len_ne32 n20Ev2Kg_len_ne64
    (fun _ _ _ _ _ _ hf0 _ hex0 hσ =>
      not_memoCollisionOn_send_of_prefixLenNe (n := 6) (by rw [hσ, n20Ev2Kg_len_eq6])
        (fun t ht x hx hinj _ => prefixTerms_memoInjNe6At_ev0_ev1 hf0.1.2.1 hf0.1.2.2 hf0.1.1.1 hex0 t ht x hx hinj)) ?_
  -- Call 3 (`bob recv` fresh PreKey 2, `bobStart`)
  refine noCollisionFromKg_run (fun _ _ _ hex => ?_) ?_
  · obtain ⟨_, hp3⟩ := explainsKeygen_to_legacy hc hreal hcompat n20_ec3 hex
    obtain ⟨hex0_3, hrep0_3⟩ := explains_clean_ev012_real hc0 hReal0 hSpqr hp0 hp3.hExp0
    obtain ⟨hEx3, hDh3⟩ := extraAndDhDisjoint_n20_call3 hc0 hReal0 hSpqr hp0 hp3.hExp0.1
    have hNew3 : ∀ u ∈ [oClean.ek, oClean.ct, m2Clean 64 64] ++
        (DY.Libsignal.Composed.Refinement.bobTrials r0' (DY.Libsignal.Composed.Refinement.runTrace r0' (ss3Clean 64 64))
          p_c2 ⟨oClean.ek, oClean.ct, m2Clean 64 64⟩ (msg2Clean 64 64)).flatMap
          (DY.Libsignal.Composed.Refinement.trialTerms
            (DY.Libsignal.Composed.Refinement.honestSaltsOf r0' (ss3Clean 64 64)) (msg2Clean 64 64)),
        ShiftTermOk u ∧ DhFlipKeysOk (· ∈ n20DhKeys3) u := by
      intro u hu
      obtain ⟨ownS, hbob⟩ := bobTrials_c2_eq_local (tr := tr3Clean 64 64) hp0
      rw [runTrace_ss3Clean hp0, honestSaltsOf_ss3Clean hp0, hbob] at hu
      simp only [List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.mem_cons] at hu
      rcases hu with rfl | rfl | rfl | htr
      · exact ⟨hsm.1, hdk.1⟩
      · exact ⟨hsm.2.1, hdk.2.1⟩
      · exact ⟨hsm.2.2.2.1, hdk.2.2.2.1⟩
      · exact ⟨hsm.2.2.2.2.2.2.1 ownS u htr, hdk.2.2.2.2.2.2.1 ownS u htr⟩
    exact noCol_prekey_start_shift_noOrd (dhKeys := n20DhKeys3) hc hreal hwf hex.1 hcompat n20_ec3 hBob3
      hClean3 hNet3 rfl hhead3 hAlign3 hnotAct3 hex0_3
      (not_readCollisionKeygen_of_no_recv_steps (noRecvSteps_of_bool rfl))
      ⟨hsm.1, hsm.2.1, hsm.2.2.2.1⟩ parsePreKeyWire_ev3 hrep0_3
      (by rw [runTrace_ss3Clean hp0]; exact no_pqxdh_post_tr3Clean 64 64)
      (parse_m2Clean 64 64) macLenOk_m2Clean
      (fun u hu => (hNew3 u hu).1) (fun u hu => (hNew3 u hu).2)
      (fun u hu => (hSendsOk u (sendTerms_vis3Clean 64 64 ▸ hu)).1)
      (fun u hu => (hSendsOk u (sendTerms_vis3Clean 64 64 ▸ hu)).2)
      (fun ls hls => by
        rw [runTrace_ss3Clean hp0, storedStates_eq_of_parties hp0.ha hp0.hb hp0.hopk,
            storedStates_tr3Clean_eq] at hls
        exact hsm.2.2.2.2.2.2.2.2 ls (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hls ⊢; rcases hls with rfl | rfl | rfl <;> simp))
      (by rw [runTrace_ss3Clean hp0, storedStates_eq_of_parties hp0.ha hp0.hb hp0.hopk, storedStates_tr3Clean_eq]
          exact hdk.2.2.2.2.2.2.2.2.1)
      (fun u hu => by rw [plaintextTerms_vis3Clean] at hu; exact (hPtsOk u hu).1)
      (fun u hu => by rw [plaintextTerms_vis3Clean] at hu; exact (hPtsOk u hu).2)
      (not_bobSessionStartCollides_c2_real hc0 hReal0 hSpqr hp0 hp3.hExp0.1) hEx3 hDh3
  -- Call 4 (`bob recv` promoted PreKey 1 via `messageDecryptSkipped`)
  refine noCollisionFromKg_run (fun _ _ _ hex => ?_) ?_
  · obtain ⟨pKg, hpKg, hmsg4, hAct4⟩ :=
      promotedPreKey_of_check (ev4_input_eq_fast ▸ parsePreKeyWire_ev4) n20_prom4
    rcases hinp : n20Ev4Kg.input with _ | ⟨tag, body⟩
    · rw [hinp] at hpKg; cases hpKg
    have htag : tag ≠ wireWhisperTag := fun h => n20Ev4_head_ne_whisper (by rw [hinp, h]; rfl)
    obtain ⟨_, hp4⟩ := explainsKeygen_to_legacy hc hreal hcompat n20_ec4 hex
    refine (fun {g0 ss0_4 vis0_4} (hExp0_4 : DY.Libsignal.Composed.Refinement.Explains
        interp' r0' S0 g0 ss0_4 vis0_4 [.run ev0, .run ev1, .run ev2, .run ev3]) => ?_) hp4.hExp0
    obtain ⟨_, _, hex_pre3⟩ := explains_prefix_real
      (evs₁ := [.run ev0, .run ev1, .run ev2]) (evs₂ := [.run ev3]) hExp0_4
    have hex0_3 := (explains_clean_ev012_real hc0 hReal0 hSpqr hp0 hex_pre3).1
    have hex0_4 := explains_clean_ev0123_real hc0 hReal0 hSpqr hp0 hex_pre3
    have hex0_5 := explains_clean_ev01234_real hc0 hReal0 hSpqr hp0 hex_pre3
    obtain ⟨hr3, _⟩ := shift_context_of_explains hcompat hClean3 hNet3 hex0_3
    have h34 : ∀ {t : DY.Bytes}, DhFlipKeysOk (· ∈ n20DhKeys3) t → DhFlipKeysOk (· ∈ n20DhKeys4) t :=
      dhFlipKeysOk_mono fun _ h => by
        simp only [n20DhKeys3, n20DhKeys4, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
        rcases h with rfl | rfl | rfl | rfl | rfl <;> simp
    obtain ⟨hEx4, hDh4⟩ := extraAndDhDisjoint_n20_call4 hc0 hReal0 hSpqr hp0 hex_pre3.1
    have hNoRead4 := not_readCollisionKeygen_of_recvSplit_singleton
      (ss0 := ss4Clean 64 64) (evsKg := evs4Kg) (target := n20Ev3Kg) rfl rfl fun _ => by
        obtain ⟨hs25, hs26, hs44⟩ := tr3Clean_sent_25_26_44
        exact not_stepReadsCollision_bobStart_of_shift (x0 := ⟨oClean.ek, oClean.ct, m2Clean 64 64⟩)
          (runTrace_ss3Clean hp0 64 64 ▸ hr3) hAlign3.1 hs25 hs26 hs44
          (not_kyberMismatchOnKeygen_of_shift (x0 := ⟨oClean.ek, oClean.ct, m2Clean 64 64⟩)
            hc hreal hex.1 hcompat hex0_4.1 hAlign3.2.2.2.2.2.2.2.2.1 hAlign3.2.2.1 hsm.2.1.1 hsm.2.1.2.2.1
            fun hkm => not_bobSessionStartCollides_c2_real hc0 hReal0 hSpqr hp0 hex_pre3.1
              (by unfold BobSessionStartCollidesOrImplicitRejectsOn; dsimp only; rw [parse_m2Clean]; exact Or.inl hkm))
    have hb4 := cleanTmplBundle_of_fits (pts := cleanPts) hc0 hReal0 hSpqr hp0 hex_pre3.1 (by simp) (by simp)
    have hspk_ne_dhs_γ : gamma interp' S0 (gClean g0) oClean.spk ≠ gamma interp' S0 (gClean g0) (msg1Clean 64).ratchetKey := by
      change gamma _ _ _ spkBPkClean ≠ gamma _ _ _ (dhPk stA0Clean.dhs)
      rw [hb4.spkBPk.1, hb4.dhsAPk.1]; decide +kernel
    obtain ⟨hexKg4, hRepKg, hNoRecvKg, hNoReselKg⟩ := shift_recv_bundle_noOrd
      (dhKeys := n20DhKeys4) (body := pKg.message)
      hc hreal hwf hex.1 hcompat n20_ec4 hBob4 hClean4 hNet4 hex0_4 hsm.2.2.1 (parse_m1Clean 64) macLenOk_m1Clean
      (by rw [hmsg4, runTrace_ss4Clean hp0]
          exact m1Clean_mem_recvReps_of_ak_real hc0 hReal0 hSpqr hp0 hex_pre3.1 (attackerKnows_c1_tr4Clean 64 64))
      (by rw [runTrace_ss4Clean hp0]; exact no_pqxdh_post_tr4Clean 64 64)
      (fun u hu => by
        rw [runTrace_ss4Clean hp0, honestSaltsOf_ss4Clean hp0] at hu
        rcases List.mem_cons.mp hu with rfl | htr
        · exact hsm.2.2.1
        · obtain ⟨ctx, hctx, hu_ctx⟩ := List.mem_flatMap.mp htr
          exact hsm.2.2.2.2.2.2.2.1 ctx (whisperTrials_c1_cases_local hp0 hspk_ne_dhs_γ ctx hctx) u hu_ctx)
      (fun u hu => by
        rw [runTrace_ss4Clean hp0, honestSaltsOf_ss4Clean hp0] at hu
        rcases List.mem_cons.mp hu with rfl | htr
        · exact h34 hdk.2.2.1
        · obtain ⟨ctx, hctx, hu_ctx⟩ := List.mem_flatMap.mp htr
          exact h34 (hdk.2.2.2.2.2.2.2.1 ctx (whisperTrials_c1_cases_local hp0 hspk_ne_dhs_γ ctx hctx) u hu_ctx))
      (fun u hu => (hSendsOk u (sendTerms_vis4Clean 64 64 ▸ hu)).1)
      (fun u hu => h34 (hSendsOk u (sendTerms_vis4Clean 64 64 ▸ hu)).2)
      (by rw [runTrace_ss4Clean hp0, storedStates_eq_of_parties hp0.ha hp0.hb hp0.hopk, storedStates_tr4Clean_eq]
          exact hsm.2.2.2.2.2.2.2.2)
      (fun ls hls r hr => by
        rw [runTrace_ss4Clean hp0, storedStates_eq_of_parties hp0.ha hp0.hb hp0.hopk, storedStates_tr4Clean_eq] at hls
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
        rcases hls with rfl | rfl | rfl | rfl
        · exact h34 (hdk.2.2.2.2.2.2.2.2.1 _ (by simp) r hr)
        · exact h34 (hdk.2.2.2.2.2.2.2.2.1 _ (by simp) r hr)
        · exact h34 (hdk.2.2.2.2.2.2.2.2.1 _ (by simp) r hr)
        · exact hdk.2.2.2.2.2.2.2.2.2 r hr)
      (fun u hu => by rw [plaintextTerms_vis4Clean] at hu; exact (hPtsOk u hu).1)
      (fun u hu => by rw [plaintextTerms_vis4Clean] at hu; exact h34 (hPtsOk u hu).2)
      (by rw [runTrace_ss4Clean hp0, honestSaltsOf_ss4Clean hp0]
          exact not_recvCollisionOn_c1_of_clean_real hc0 hReal0 hSpqr hp0 hex_pre3.1
            (plaintextTerms_vis4Clean 64 64) (sendTerms_vis4Clean 64 64)
            (fun ls hls => by
              rw [storedStates_tr4Clean_eq] at hls
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
              rcases hls with rfl | rfl | rfl | rfl <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl);
                exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))])
            (storedSecrets_tr4Clean_eq 64 64) (availableStates_tr4Clean_mem 64 64)
            (skippedKeyStored_tr4Clean_only 64 64))
      hEx4 hDh4
      (fun rk hrk hgam => by
        rw [runTrace_ss4Clean hp0, storedRatchetKeys_eq_of_parties hp0.ha hp0.hb hp0.hopk] at hrk
        unfold storedRatchetKeys at hrk
        rcases List.mem_append.mp hrk with hrk_av | hrk_sk
        · obtain ⟨st, hst_mem, hrk_recv⟩ := List.mem_flatMap.mp hrk_av
          rcases availableStates_tr4Clean_mem 64 64 st hst_mem with rfl | rfl | rfl | rfl | rfl
          all_goals simp only [stA2Clean, stA1Clean, stA0Clean, stB4Clean, stB3Clean, recvChainB3Clean,
            localEncState, localAliceStartState, List.map_cons, List.map_nil, List.mem_singleton] at hrk_recv
          all_goals first | (subst hrk_recv; exact absurd hgam hspk_ne_dhs_γ) | exact hrk_recv
        · obtain ⟨i, hi_mem, hi_eq⟩ := List.mem_filterMap.mp hrk_sk
          cases hev : (tr4Clean 64 64).getEventAt DY.Libsignal.TripleRatchet.TREvent i with
          | none => rw [hev] at hi_eq; cases hi_eq
          | some ev =>
            rw [hev] at hi_eq
            cases ev with
            | SkippedKeyStored s pk n seed rIdx srcIdx =>
              dsimp only at hi_eq; split at hi_eq
              · injection hi_eq with hrk_pk
                exact hrk_pk.symm.trans (skippedKeyStored_tr4Clean_only 64 64 i (List.mem_range.mp hi_mem)
                  s pk n seed rIdx srcIdx hev).1
              · cases hi_eq
            | _ => cases hi_eq)
    have hAccKg := modelAccepts_of_step_shift (ss0 := ss4Clean 64 64) (m := s4Clean) (msgIdx := 37)
      (evs₁Kg := evs4Kg) (evs₁0 := [.run ev0, .run ev1, .run ev2, .run ev3])
      (evKg := n20Ev4Kg) (ev0 := ev4) (t0 := m1Clean 64)
      hc hreal hwf hex.1 hcompat n20_ec5 n20_bobBk5 hNet5 rfl rfl (fun _ _ => rfl)
      (by rw [runTrace_ss4Clean hp0, DY.Trace.getMessageSentAt_eq_1, hat37_tr4Clean 64 64]) hex0_5
    exact not_nextEventCollidesKeygen_prekey_promoted_of_accepts rfl hinp htag (hinp ▸ hpKg)
      hAct4 hexKg4 hNoRead4 hRepKg hAccKg hNoRecvKg hNoReselKg
  -- Leaks 0 and 1, then rejected Call 5 (`bob recv ""`)
  exact noCollisionFromKg_env (noCollisionFromKg_env
    (noCollisionFromKg_recv_rejected rfl (fun _ h => by cases h) noCollisionFromKg_nil))

end Symbolic.BugInjection.Disproofs.Impl.N20SkippedMessageKeyFindWithoutRemove.Nodes

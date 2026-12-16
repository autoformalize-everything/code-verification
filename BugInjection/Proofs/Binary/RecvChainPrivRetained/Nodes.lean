/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
meta import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.Calls0to4Prefix.Parse
public import BugInjection.Framework.KeygenShape
public import BugInjection.Mutants.Synthetic.Bug03.Witness
public import BugInjection.Proofs.Binary.RecvChainPrivRetained.Files
public import BugInjection.Proofs.Spec.Common.KeygenImplHalf
public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.DefsI0
import BugInjection.Proofs.Binary.NodesSpecKit
import BugInjection.Proofs.Binary.RecvChainPrivRetained.NodesHelper
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ForwardProj
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendLift
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftExplain
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoCol
import BugInjection.Proofs.Spec.RealPrims.SpqrEval
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.Calls0to4Prefix.Gamma
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.Calls0to4Prefix.Parse
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.Calls0to4Prefix.RealLeak
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.Calls0to4Prefix.Schedule
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.LeakStepAnalysis
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RealRecvNoCollision
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.CleanStepView
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.DagData
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.FastHex
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.RealWalk
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.TraceSummary
import Symbolic.Proofs.Tests.Shared.Composed.HonestSession
import Symbolic.Proofs.Tests.Shared.Composed.Runs

/-!
ELF-independent directory-opaque `keygen` specification premise (`spec_half_keygen`) and
coin-freshness theorem (`coinsFresh_keygen`) for the `RecvChainPrivRetainedCli` carrier trace
`rcprEventsKg` under `synthetic-recv-chain-priv-retained`.
-/

public section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 400000

namespace Symbolic.BugInjection.Disproofs.Impl.RecvChainPrivRetained.Nodes

open scoped DY.Libsignal.Composed
open scoped LibsignalBinary.Proofs.Common.RflKernel
open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (filesOf)
open DY.DiffieHellman (dhPk)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.Composed.Refinement (bobTrials gamma honestSaltsOf randTerm runTrace trialTerms)
open DY.Libsignal.Composed.Refinement.Keygen
  (ActiveBobBaseKeyMatchesKg CliCallKg CliEventKg CoinsFreshKeygen ExplainsKeygen
   NextEventCollidesKeygen activeBobBaseKeyKg realOpaqueSem)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen hexBytes)
open Symbolic.BugInjection.Synthetic.Witnesses.RecvChainPrivRetainedCli (keygenSetup)
open Symbolic.BugInjection.Proofs.Common.KeygenImplHalf (bundleFromPublicList runEventOfFastKg)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8 forceListBV8_eq)
open Symbolic.BugInjection.Disproofs.Impl.RecvChainPrivRetained.Files
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.DefsI0
  (rcprLeakKey1 rcprSetup rcprSpqrState1 rcprStopEv rcprTrace)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.LeakStepAnalysis
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RealRecvNoCollision
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.DagData (sendPtTs)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.FastHex
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.RealWalk
open Symbolic.BugInjection.Disproofs.Impl.RecvChainPrivRetained.NodesHelper
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession (dhsA o1 spkB stA0)
open Symbolic.Proofs.Tests.Shared.Composed.Runs (encSig parse_encMsg)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ForwardProj
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendLift
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftExplain
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoCol
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoOrd (DhFlipKeysOk ShiftTermOk)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftSafe (IsCleanShiftStep StepsNetSafe)
open BugInjection.Proofs.Binary.NodesSpecKit

/-! ## 1. ELF-Independent Carrier Trace (`rcprEventsKg`, Matching `ImplPlaced.rcprEventsKg`) -/

@[expose] def rcprCall0 : CliCallKg :=
  ⟨"alice", .init keygenSetup.bobAddr "bundle", bundleFromPublicList rcprKgFilesB (.inl ()) none,
   rcprFastInp0.stdin, (rcprFastInp0.files.lookup "coins").getD []⟩

@[expose] def rcprCall1 : CliCallKg :=
  ⟨"alice", .send keygenSetup.bobAddr, [], rcprFastInp1.stdin, (rcprFastInp1.files.lookup "coins").getD []⟩

@[expose] def rcprCall2 : CliCallKg :=
  ⟨"bob", .recv keygenSetup.aliceAddr, [], rcprFastInp2.stdin, (rcprFastInp2.files.lookup "coins").getD []⟩

@[expose] def rcprCall3 : CliCallKg :=
  ⟨"bob", .send keygenSetup.aliceAddr, [], rcprFastInp3.stdin, (rcprFastInp3.files.lookup "coins").getD []⟩

@[expose] def rcprCall4 : CliCallKg :=
  ⟨"alice", .recv keygenSetup.bobAddr, [], rcprFastInp4.stdin, (rcprFastInp4.files.lookup "coins").getD []⟩

@[expose] def rcprCall5 : CliCallKg :=
  ⟨"bob", .recv keygenSetup.aliceAddr, [], rcprFastInp5.stdin, (rcprFastInp5.files.lookup "coins").getD []⟩

@[expose] def rcprEventsKg : List CliEventKg :=
  [ .run (runEventOfFastKg rcprCall0 (some (0, [])))
  , .run (runEventOfFastKg rcprCall1 (some (0, rcprFastOut1)))
  , .run (runEventOfFastKg rcprCall2 (some (0, rcprFastOut2)))
  , .run (runEventOfFastKg rcprCall3 (some (0, rcprFastOut3)))
  , .run (runEventOfFastKg rcprCall4 (some (0, rcprFastOut4)))
  , .env (.leak "alice" rcprLeakKey1)
  , .env (.leak "alice" rcprSpqrState1)
  , .run (runEventOfFastKg rcprCall5 (some (1, []))) ]

private abbrev rcprEv0 : RunEvent := runEventOfFastKg rcprCall0 (some (0, []))
private abbrev rcprEv1 : RunEvent := runEventOfFastKg rcprCall1 (some (0, rcprFastOut1))
private abbrev rcprEv2 : RunEvent := runEventOfFastKg rcprCall2 (some (0, rcprFastOut2))
private abbrev rcprEv3 : RunEvent := runEventOfFastKg rcprCall3 (some (0, rcprFastOut3))
private abbrev rcprEv4 : RunEvent := runEventOfFastKg rcprCall4 (some (0, rcprFastOut4))
private abbrev rcprEv5 : RunEvent := runEventOfFastKg rcprCall5 (some (1, []))

private abbrev evs2Kg : List CliEventKg := [.run rcprEv0, .run rcprEv1]
private abbrev evs3Kg : List CliEventKg := [.run rcprEv0, .run rcprEv1, .run rcprEv2]
private abbrev evs4Kg : List CliEventKg := [.run rcprEv0, .run rcprEv1, .run rcprEv2, .run rcprEv3]
private abbrev evs5Kg : List CliEventKg :=
  [.run rcprEv0, .run rcprEv1, .run rcprEv2, .run rcprEv3, .run rcprEv4]

/-! ## 2. Coin Freshness & Fast Kernel Certificates -/

/-- Dual-list coin freshness for `RecvChainPrivRetainedCli.keygenSetup` and `rcprEventsKg`. -/
theorem coinsFresh_keygen : CoinsFreshKeygen keygenSetup rcprEventsKg := by decide +kernel

private theorem rcpr_compat :
    checkKeygenCompatLegacy keygenSetup rcprSetup (filesOf rcprKgFilesA) (filesOf rcprKgFilesB) = true := by
  rfl_kernel

section FastHexLocal
attribute [local irreducible] Symbolic.BugInjection.hexBytes

private def ev0InFast : HwBytes := hexBytes.go hexDigit (nfe_chars_of_hex (ev 0).input)
private theorem ev0In_eq : (ev 0).input = ev0InFast := by
  rw [show (ev 0).input = hexBytes (nfe_str_of_hex (ev 0).input) from rfl,
      show (nfe_str_of_hex (ev 0).input) = String.ofList (nfe_chars_of_hex (ev 0).input) from rfl,
      hexBytes_ofList]; rfl

private def rcprLeakKey1Fast : HwBytes := hexBytes.go hexDigit (nfe_chars_of_hex rcprLeakKey1)
private theorem rcprLeakKey1_eq : rcprLeakKey1 = rcprLeakKey1Fast := by
  rw [show rcprLeakKey1 = hexBytes (nfe_str_of_hex rcprLeakKey1) from rfl,
      show (nfe_str_of_hex rcprLeakKey1) = String.ofList (nfe_chars_of_hex rcprLeakKey1) from rfl,
      hexBytes_ofList]; rfl
end FastHexLocal

private theorem rcpr_events_compat_forced :
    (forceListBV8 keygenSetup.coinsA fun cA =>
     forceListBV8 keygenSetup.coinsB fun cB =>
     forceListBV8 rcprSetup.kyberPk fun kpk =>
     forceListBV8 rcprSetup.kyberSec fun ksec =>
      checkEventsCompat
        ⟨keygenSetup.alice, keygenSetup.bob, keygenSetup.aliceAddr, keygenSetup.bobAddr,
          keygenSetup.nA, keygenSetup.nB, cA, cB⟩
        ⟨rcprSetup.aliceId, rcprSetup.bobId, rcprSetup.spk, rcprSetup.spkSig, kpk,
          rcprSetup.kyberPkSig, ksec, rcprSetup.regIdA, rcprSetup.regIdB, rcprSetup.spkId,
          rcprSetup.kpkId, rcprSetup.kyberCts, rcprSetup.torsionShifts, rcprSetup.withOpk,
          rcprSetup.opkId, rcprSetup.opk⟩
        [.run rcprEv0, .run rcprEv1, .run rcprEv2, .run rcprEv3, .run rcprEv4,
         .env (.leak "alice" rcprLeakKey1Fast), .env (.leak "alice" rcprSpqrState1), .run rcprEv5]
        [CliEvent.run
          { party := "alice", cmd := .init ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩ "bundle",
            input := ev0InFast, coins := ev0CoinsFast, exit := some (0, []) },
         .run
          { party := "alice", cmd := .send ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩,
            input := ev1InFast, coins := ev1CoinsFast, exit := some (0, ev2InFast) },
         .run
          { party := "bob", cmd := .recv ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩,
            input := ev2InFast, coins := ev2CoinsFast, exit := some (0, ev1InFast) },
         .run
          { party := "bob", cmd := .send ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩,
            input := ev3InFast, coins := ev3CoinsFast, exit := some (0, ev4InFast) },
         .run
          { party := "alice", cmd := .recv ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩,
            input := ev4InFast, coins := ev4CoinsFast, exit := some (0, ev3InFast) },
         .env (.leak "alice" rcprLeakKey1Fast), .env (.leak "alice" rcprSpqrState1),
         .run rcprStopEv]) = true := by
  rfl_kernel

private theorem rcpr_events_compat :
    checkEventsCompat keygenSetup rcprSetup rcprEventsKg rcprTrace = true := by
  unfold rcprEventsKg
  rw [rcprTrace_eq_list,
      show ev 0 = _ from by rw [runEvent_eta (ev 0), ev0_cmd_and_exit.1, ev0_cmd_and_exit.2.1, ev0In_eq, ev0Coins_eq, ev0_cmd_and_exit.2.2.1],
      show ev 1 = _ from by rw [runEvent_eta (ev 1), ev1_party_cmd.1, ev1_party_cmd.2, ev1In_eq, ev1Coins_eq, ev1_to_ev2, ev2In_eq],
      show ev 2 = _ from by rw [runEvent_eta (ev 2), ev2_party_cmd.1, ev2_party_cmd.2, ev2In_eq, ev2Coins_eq, ev2_pt_eq_ev1, ev1In_eq],
      show ev 3 = _ from by rw [runEvent_eta (ev 3), ev3_party_cmd.1, ev3_party_cmd.2, ev3In_eq, ev3Coins_eq, ev3_to_ev4, ev4In_eq],
      show ev 4 = _ from by rw [runEvent_eta (ev 4), ev4_party_cmd.1, ev4_party_cmd.2, ev4In_eq, ev4Coins_eq, ev4_pt_eq_ev3, ev3In_eq],
      rcprLeakKey1_eq]
  have h := rcpr_events_compat_forced
  rw [forceListBV8_eq, forceListBV8_eq, forceListBV8_eq, forceListBV8_eq] at h
  exact h

private theorem rcpr_bobBk5 : checkBobBaseKeyConsistent keygenSetup evs5Kg = true := by rfl_kernel
private theorem rcpr_bobBk4 : checkBobBaseKeyConsistent keygenSetup evs4Kg = true := by rfl_kernel
private theorem rcpr_bobBk2 : checkBobBaseKeyConsistent keygenSetup evs2Kg = true := by rfl_kernel
private theorem rcprEv2_wire_check : checkPreKeyAligned rcprEv2.input ev2InFast = true := by rfl_kernel
private theorem rcprEv2_wire_aligned :
    ∃ pKg p0, DY.Libsignal.PQXDH.Refinement.parsePreKeyWire (ev 2).input = some p0 ∧
      PreKeyAligned rcprEv2.input pKg p0 := by
  have h := rcprEv2_wire_check
  rw [← ev2In_eq] at h
  exact preKeyAligned_exists_of_check h
private theorem activeBobBaseKey_evs2_none : activeBobBaseKeyKg keygenSetup evs2Kg = none := by rfl_kernel
private theorem rcprEv2_head_ne_whisper : rcprEv2.input.head? ≠ some wireWhisperTag := by decide +kernel
private theorem rcprEv1_input_lt32 : rcprEv1.input.length < 32 := by decide +kernel
private theorem rcprEv3_input_len32 : rcprEv3.input.length ≠ 32 := by decide +kernel
private theorem rcprEv3_input_len64 : rcprEv3.input.length ≠ 64 := by decide +kernel
private theorem rcprEv3_input_eq : rcprEv3.input = (ev 3).input := by rw [ev3In_eq]; decide +kernel
private theorem rcprEv4_input_eq : rcprEv4.input = (ev 4).input := by
  rw [ev4In_eq]; exact beq_iff_eq.mp (by rfl_kernel)
private theorem rcprEv4_input_head : rcprEv4.input = wireWhisperTag :: rcprEv4.input.tail :=
  eq_cons_tail_of_head? (by decide +kernel)

private theorem rcpr_ec5_list :
    checkEventsCompat keygenSetup rcprSetup evs5Kg
      [.run (ev 0), .run (ev 1), .run (ev 2), .run (ev 3), .run (ev 4)] = true := by
  have h := rcpr_events_compat; unfold rcprEventsKg at h; rw [rcprTrace_eq_list] at h
  exact checkEventsCompat_prefix_noClear
    (ys := [.env (.leak "alice" rcprLeakKey1), .env (.leak "alice" rcprSpqrState1), .run rcprEv5])
    (ys0 := [.env (.leak "alice" rcprLeakKey1), .env (.leak "alice" rcprSpqrState1), .run rcprStopEv])
    rfl rfl h

private theorem rcpr_ec5 : checkEventsCompat keygenSetup rcprSetup evs5Kg (rcprTrace.take 5) = true := by
  rw [show rcprTrace.take 5 = [.run (ev 0), .run (ev 1), .run (ev 2), .run (ev 3), .run (ev 4)] from by
    rw [rcprTrace_eq_list]; rfl]
  exact rcpr_ec5_list

private theorem rcpr_ec4_list :
    checkEventsCompat keygenSetup rcprSetup evs4Kg
      [.run (ev 0), .run (ev 1), .run (ev 2), .run (ev 3)] = true :=
  checkEventsCompat_prefix_noClear (ys := [.run rcprEv4]) (ys0 := [.run (ev 4)]) rfl rfl rcpr_ec5_list

private theorem rcpr_ec4 : checkEventsCompat keygenSetup rcprSetup evs4Kg (rcprTrace.take 4) = true := by
  rw [show rcprTrace.take 4 = [.run (ev 0), .run (ev 1), .run (ev 2), .run (ev 3)] from by
    rw [rcprTrace_eq_list]; rfl]
  exact rcpr_ec4_list

private theorem rcpr_ec3 :
    checkEventsCompat keygenSetup rcprSetup evs3Kg [.run (ev 0), .run (ev 1), .run (ev 2)] = true :=
  checkEventsCompat_prefix_noClear (ys := [.run rcprEv3]) (ys0 := [.run (ev 3)]) rfl rfl rcpr_ec4_list

private theorem rcpr_ec2 : checkEventsCompat keygenSetup rcprSetup evs2Kg (rcprTrace.take 2) = true := by
  rw [show rcprTrace.take 2 = [.run (ev 0), .run (ev 1)] from by rw [rcprTrace_eq_list]; rfl]
  exact checkEventsCompat_prefix_noClear (ys := [.run rcprEv2]) (ys0 := [.run (ev 2)]) rfl rfl rcpr_ec3

private theorem rcpr_filter_evs4 : evs4Kg.filter isRecvEvKg = [.run rcprEv2] := rfl
private theorem rcpr_clean2 : ∀ s ∈ ssClean cls₀ 2, IsCleanShiftStep s := stepsClean_of_bool (by decide)
private theorem rcpr_clean4 : ∀ s ∈ ssClean cls₀ 4, IsCleanShiftStep s := stepsClean_of_bool (by decide)
private theorem rcpr_net2 : StepsNetSafe (ssClean cls₀ 2) := stepsNetSafe_of_noNetBool rfl
private theorem rcpr_net4 : StepsNetSafe (ssClean cls₀ 4) := stepsNetSafe_of_noNetBool rfl
private theorem rcpr_net5 : StepsNetSafe (ssClean cls₀ 5) := stepsNetSafe_of_noNetBool rfl
private theorem rcpr_split4 :
    recvSplits (ssClean cls₀ 4) = [(ssClean cls₀ 2, s2Clean, [s3Clean cls₀])] := rfl

/-! ## 3. ELF-Independent Directory-Opaque `keygen` Specification Half -/

/-- `rcprEventsKg` admits no valid directory-opaque `keygen` symbolic explanation or collision
excuse under any real-primitive interpretation permitted by `KeygenFitsPinned`. -/
theorem spec_half_keygen (elf : ElfImage) :
    (cliCompShapeKeygen elf).SpecHalf
      (KeygenFitsPinned keygenSetup (filesOf rcprKgFilesA) (filesOf rcprKgFilesB) elf)
      rcprEventsKg := by
  refine specHalfKeygen_of_compat_and_noCol (keygenCompatLegacy_of_check rcpr_compat) rcpr_events_compat
    (fun interp' r0 S hf _ g0 ss0 vis0 hex0 =>
      not_explains_full_real (interp', DY.Libsignal.Composed.Refinement.Cli.realCliHooks) r0 S g0 ss0 vis0 hf hex0)
    fun interp {_} kb hwf hc hreal hcompat _ => ?_
  let interp' := patchedInterp interp rcprSetup keygenSetup
  let r0 := patchedRec interp rcprSetup keygenSetup
  let S0 := bridgeSem interp keygenSetup
  have hf := cliSetupMatchesRealPinned_of_keygen hc hreal hcompat
  have hSpqr := realSpqrMatch_bridgeSem interp keygenSetup
  have hrun2 : runTrace r0 (ssClean cls₀ 2) = trClean2 cls₀ :=
    (runTrace_eq_r0_real hf (ssClean cls₀ 2)).trans (summary_at_2 cls₀).1
  have hrun4 : runTrace r0 (ssClean cls₀ 4) = trClean4 cls₀ :=
    (runTrace_eq_r0_real hf (ssClean cls₀ 4)).trans (summary_at_4 cls₀).1
  have hsalts_eq2 : honestSaltsOf r0 (ssClean cls₀ 2) = [DY.Spqr.zeroKey, key0Clean cls₀] :=
    (honestSaltsOf_eq_r0_real hf (ssClean cls₀ 2)).trans (summary_at_2 cls₀).2.2.2
  have hsalts_eq4 : honestSaltsOf r0 (ssClean cls₀ 4) =
      [DY.Spqr.zeroKey, key0Clean cls₀, key1Clean cls₀] :=
    (honestSaltsOf_eq_r0_real hf (ssClean cls₀ 4)).trans (summary_at_4 cls₀).2.2.2.2
  obtain ⟨pKg2, p0_2, hp0_2, hAlign2⟩ := rcprEv2_wire_aligned
  have hst := rcpr_shiftTermOk_all; have hdk2 := rcpr_dhFlipKeysOk_call2; have hdk4 := rcpr_dhFlipKeysOk_call4
  unfold rcprEventsKg
  -- Call 0 (`alice init`)
  refine noCollisionFromKg_init rfl ?_
  simp only [List.nil_append]
  -- Call 1 (`alice send "m0"`, 2B)
  refine noCollisionFromKg_run (fun _ _ _ hex =>
    not_nextEventCollidesKeygen_send_lt32_of_noPriorSendRecv hc hreal hwf hcompat.2.2.2.2.1
      (Or.inl hcompat.2.2.2.2.2.1) (evs₁Kg := [.run rcprEv0]) rfl rfl rcprEv1_input_lt32 hex) ?_
  -- Call 2 (`bob recv` fresh PreKey 0, `bobStart`)
  refine noCollisionFromKg_run (fun _ _ _ hex => ?_) ?_
  · change ¬ NextEventCollidesKeygen interp CryptoGames.MLKEM.kyber1024KeyPair keygenSetup kb
        (realOpaqueSem interp) _ _ _ evs2Kg rcprEv2
    change ExplainsKeygen interp CryptoGames.MLKEM.kyber1024KeyPair keygenSetup kb
        (realOpaqueSem interp) _ _ _ evs2Kg at hex
    obtain ⟨_, hp2⟩ := explainsKeygen_to_legacy hc hreal hcompat rcpr_ec2 hex
    have hghost := ghostAndSemMatchSetup_gClean_real cls₀ hf hp2.hExp0.1
    have hex0_2 := explains_ssClean_le5_real (k := 2) (by decide) hf hSpqr hghost
    have hnotAct : ¬ ActiveBobBaseKeyMatchesKg (activeBobBaseKeyKg keygenSetup evs2Kg) pKg2 := by
      rw [activeBobBaseKey_evs2_none]; simp [ActiveBobBaseKeyMatchesKg]
    have hparse0 : DY.Libsignal.TripleRatchet.parseTrSignalMsg (m0Clean cls₀) =
        some (encSig stA0 (coins0Clean cls₀) (key0Clean cls₀) pt0Clean) := parse_encMsg _ _ _ _
    obtain ⟨hEx2, hDh2⟩ := extraAndDhDisjoint_rcpr_call2 hf hSpqr hghost hAlign2.2.2.2.2.2.2.2.2.2.2
    have hNew2 : ∀ u ∈ [o1.ek, o1.ct, m0Clean cls₀] ++
        (bobTrials r0 (runTrace r0 (ssClean cls₀ 2)) p0_2 ⟨o1.ek, o1.ct, m0Clean cls₀⟩
          (encSig stA0 (coins0Clean cls₀) (key0Clean cls₀) pt0Clean)).flatMap
          (trialTerms (honestSaltsOf r0 (ssClean cls₀ 2))
            (encSig stA0 (coins0Clean cls₀) (key0Clean cls₀) pt0Clean)),
        ShiftTermOk u ∧ DhFlipKeysOk (· ∈ rcprDhKeys2) u := by
      intro u hu
      rw [bobTrials_eq_r0_real hf, hrun2, hsalts_eq2] at hu
      rcases bobTrials_at_2 cls₀ (trClean2 cls₀) p0_2 hAlign2.2.2.2.2.2.2.2.2.2.2 with hbt | hbt <;> rw [hbt] at hu
      · simp only [List.flatMap_nil, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl
        · exact ⟨hst.1, hdk2.1⟩
        · exact ⟨hst.2.1, hdk2.2.1⟩
        · exact ⟨hst.2.2.1, hdk2.2.2.1⟩
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.flatMap_cons,
          List.flatMap_nil, List.append_nil] at hu
        rcases hu with (rfl | rfl | rfl) | htr
        · exact ⟨hst.1, hdk2.1⟩
        · exact ⟨hst.2.1, hdk2.2.1⟩
        · exact ⟨hst.2.2.1, hdk2.2.2.1⟩
        · exact ⟨hst.2.2.2.2.2.2.1 p0_2 u htr, hdk2.2.2.2.2.1 p0_2 u htr⟩
    exact noCol_prekey_start_shift_noOrd (dhKeys := rcprDhKeys2) hc hreal hwf hex.1 hcompat rcpr_ec2 rcpr_bobBk2
      rcpr_clean2 rcpr_net2 rfl rcprEv2_head_ne_whisper hAlign2 hnotAct hex0_2
      (not_readCollisionKeygen_of_no_recv_steps (noRecvSteps_of_bool rfl))
      ⟨hst.1, hst.2.1, hst.2.2.1⟩ hp0_2 (cleanPreKeyRep_mem_2_real hf hSpqr hghost).1
      (by rw [hrun2]; exact no_pqxdh_post_trClean2 cls₀) hparse0 macLenOk_m0Clean
      (fun u hu => (hNew2 u hu).1) (fun u hu => (hNew2 u hu).2)
      (fun u hu => by
        rw [(visClean_2_terms_real hf).2] at hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl <;> [exact hst.1; exact hst.2.1; exact hst.2.2.1])
      (fun u hu => by
        rw [(visClean_2_terms_real hf).2] at hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl <;> [exact hdk2.1; exact hdk2.2.1; exact hdk2.2.2.1])
      (fun ls hls => by
        rw [storedStates_eq_r0_real hf, hrun2, (summary_at_2 cls₀).2.1] at hls
        exact hst.2.2.2.2.2.2.2 ls (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hls ⊢; rcases hls with rfl | rfl <;> simp))
      (by rw [storedStates_eq_r0_real hf, hrun2, (summary_at_2 cls₀).2.1]; exact hdk2.2.2.2.2.2)
      (fun u hu => by rw [(visClean_2_terms_real hf).1, List.mem_singleton] at hu; subst hu; exact hst.2.2.2.2.1)
      (fun u hu => by rw [(visClean_2_terms_real hf).1, List.mem_singleton] at hu; subst hu; exact hdk2.2.2.2.1)
      (not_bobStartCollides_real hf hSpqr hghost hp0_2) hEx2 hDh2
  -- Call 3 (`bob send "m1"`, 2B)
  refine noCollisionFromKg_send_of_legacy hc hreal hcompat rcpr_ec3 rfl rcprEv3_input_len32 rcprEv3_input_len64
    (fun _ _ _ _ _ _ hf0 _ hex0 hσ => not_memoCollisionOn_ev3_rcpr hf0 hex0 (hσ.trans rcprEv3_input_eq)) ?_
  -- Call 4 (`alice recv` Whisper message 1)
  refine noCollisionFromKg_run (fun _ _ _ hex => ?_) ?_
  · change ¬ NextEventCollidesKeygen interp CryptoGames.MLKEM.kyber1024KeyPair keygenSetup kb
        (realOpaqueSem interp) _ _ _ evs4Kg rcprEv4
    change ExplainsKeygen interp CryptoGames.MLKEM.kyber1024KeyPair keygenSetup kb
        (realOpaqueSem interp) _ _ _ evs4Kg at hex
    obtain ⟨_, hp4⟩ := explainsKeygen_to_legacy hc hreal hcompat rcpr_ec4 hex
    have hghost := ghostAndSemMatchSetup_gClean_real cls₀ hf hp4.hExp0.1
    have hex0_2 := explains_ssClean_le5_real (k := 2) (by decide) hf hSpqr hghost
    have hex0_4 := explains_ssClean_le5_real (k := 4) (by decide) hf hSpqr hghost
    have hex0_5 := explains_ssClean_le5_real (k := 5) (by decide) hf hSpqr hghost
    obtain ⟨hr2, _⟩ := shift_context_of_explains hcompat rcpr_clean2 rcpr_net2 hex0_2
    have hNoRead4 := not_readCollisionKeygen_of_recvSplit_singleton
      (ss0 := ssClean cls₀ 4) (evsKg := evs4Kg) (target := rcprEv2) rcpr_split4 rcpr_filter_evs4 fun _ => by
        obtain ⟨hs25, hs26, hs37⟩ := trClean2_sent_eqs cls₀
        exact not_stepReadsCollision_bobStart_of_shift (x0 := ⟨o1.ek, o1.ct, m0Clean cls₀⟩)
          (hrun2 ▸ hr2) hAlign2.1 hs25 hs26 hs37
          (not_kyberMismatchOnKeygen_of_shift (x0 := ⟨o1.ek, o1.ct, m0Clean cls₀⟩)
            hc hreal hex.1 hcompat hghost hAlign2.2.2.2.2.2.2.2.2.1 hAlign2.2.2.1 hst.2.1.1 hst.2.1.2.2.1
            (not_kyberMismatchOn_o1_real hf rfl))
    have hparse1 : DY.Libsignal.TripleRatchet.parseTrSignalMsg (m1Clean cls₀) =
        some (encSig (stB2Clean cls₀) (coins1Clean cls₀) (key1Clean cls₀) pt1Clean) := parse_encMsg _ _ _ _
    have hwalk := walk_calls_0_to_3_real (pts := [randTerm (sendPtTs 0) 32, randTerm (sendPtTs 1) 32])
      hf hSpqr hghost List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    have hne29 : gamma interp' S0 (gClean r0 cls₀) (dhPk spkB) ≠ gamma interp' S0 (gClean r0 cls₀) (dhPk dhsB1Clean) := by
      rw [hwalk.hh.pk2.gamma_eq, hwalk.t_pk5.gamma_eq]; exact pk29_pk69_ne_pk116_real.1
    have hne69 : gamma interp' S0 (gClean r0 cls₀) (dhPk dhsA) ≠ gamma interp' S0 (gClean r0 cls₀) (dhPk dhsB1Clean) := by
      rw [hwalk.hh.pk4.gamma_eq, hwalk.t_pk5.gamma_eq]; exact pk29_pk69_ne_pk116_real.2
    obtain ⟨hEx4, hDh4⟩ := extraAndDhDisjoint_rcpr_call4 hf hSpqr hghost
    obtain ⟨hexKg4, hRepKg, hNoRecvKg, hNoReselKg⟩ :=
      shift_recv_bundle_noOrd (dhKeys := rcprDhKeys4) (body := rcprEv4.input.tail)
        hc hreal hwf hex.1 hcompat rcpr_ec4 rcpr_bobBk4 rcpr_clean4 rcpr_net4 hex0_4 hst.2.2.2.1 hparse1 macLenOk_m1Clean
        (by rw [← List.drop_one, rcprEv4_input_eq]; exact m1Clean_mem_recvRepresentationsOn_4_real hf hSpqr hghost)
      (by rw [hrun4]; exact no_pqxdh_post_trClean4 cls₀)
      (fun u hu => by
        rcases List.mem_cons.mp hu with rfl | htr
        · exact hst.2.2.2.1
        · rw [whisperTrials_eq_r0_real hf, hrun4, hsalts_eq4] at htr
          exact (rcpr_shiftTermOk_whisperTrials4 hne29 hne69 u htr).1)
      (fun u hu => by
        rcases List.mem_cons.mp hu with rfl | htr
        · exact hdk4.2.2.2.1
        · rw [whisperTrials_eq_r0_real hf, hrun4, hsalts_eq4] at htr
          exact (rcpr_shiftTermOk_whisperTrials4 hne29 hne69 u htr).2)
      (fun u hu => by
        rw [(visClean_4_terms_real hf).2] at hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl <;> [exact hst.1; exact hst.2.1; exact hst.2.2.1; exact hst.2.2.2.1])
      (fun u hu => by
        rw [(visClean_4_terms_real hf).2] at hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl <;> [exact hdk4.1; exact hdk4.2.1; exact hdk4.2.2.1; exact hdk4.2.2.2.1])
      (by rw [storedStates_eq_r0_real hf, hrun4, (summary_at_4 cls₀).2.1]; exact hst.2.2.2.2.2.2.2)
      (by rw [storedStates_eq_r0_real hf, hrun4, (summary_at_4 cls₀).2.1]; exact hdk4.2.2.2.2.2.2)
      (fun u hu => by
        rw [(visClean_4_terms_real hf).1] at hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl <;> [exact hst.2.2.2.2.1; exact hst.2.2.2.2.2.1])
      (fun u hu => by
        rw [(visClean_4_terms_real hf).1] at hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl <;> [exact hdk4.2.2.2.2.1; exact hdk4.2.2.2.2.2.1])
      (not_recvCollisionOn_real hf hSpqr hghost) hEx4 hDh4
      (fun rk hrk hgam => by
        rw [hrun4] at hrk
        rcases storedRatchetKeys_trClean4_real hf hrk with rfl | rfl
        · exact absurd hgam hne29
        · exact absurd hgam hne69)
    have hAccKg := modelAccepts_of_step_shift
      (g0 := gClean r0 cls₀) (g₁ := gClean r0 cls₀)
      (ss0 := ssClean cls₀ 4) (m := s4Clean) (msgIdx := 53)
      (evs₁Kg := evs4Kg) (evs₁0 := rcprTrace.take 4) (evKg := rcprEv4) (ev0 := ev 4) (t0 := m1Clean cls₀)
      hc hreal hwf hex.1 hcompat
      (by rw [← rcprTrace_take_succ (by decide : 4 < 5)]; exact rcpr_ec5) rcpr_bobBk5 rcpr_net5
      rfl rfl (fun _ _ => rfl) (by rw [hrun4]; exact trClean4_sent_53 cls₀)
      (by rw [← rcprTrace_take_succ (by decide : 4 < 5)]; exact hex0_5)
    exact not_nextEventCollidesKeygen_whisper_of_accepts rfl rcprEv4_input_head
      (parsePreKeyWire_whisper_none _) hexKg4 hNoRead4 hRepKg hAccKg hNoRecvKg hNoReselKg
  -- Leaks 0 and 1, then rejected Call 5 (`bob recv ""`)
  exact noCollisionFromKg_env (noCollisionFromKg_env
    (noCollisionFromKg_recv_rejected rfl (fun _ h => by cases h) noCollisionFromKg_nil))

end Symbolic.BugInjection.Disproofs.Impl.RecvChainPrivRetained.Nodes

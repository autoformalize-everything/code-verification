/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Framework.KeygenShape
public import BugInjection.Mutants.Natural.Bug39.Witness
public import BugInjection.Proofs.Binary.N39SignalMessageVersionLowNibbleMask.Files
import BugInjection.Proofs.Binary.NodesClean38Common
import BugInjection.Proofs.Binary.NodesCommon
import BugInjection.Proofs.Binary.NodesSpecKit
import BugInjection.Proofs.Binary.N39SignalMessageVersionLowNibbleMask.NodesHelper
import BugInjection.Proofs.Binary.N39SignalMessageVersionLowNibbleMask.NodesLeakCert
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.CliBridge
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.ImplTrace
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.RealDisproofCerts
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberLits
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.CleanLift
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ForwardProj
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3Call
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3CallCerts
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendLift
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftExplain
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoCol
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftSafe
import BugInjection.Proofs.Spec.Common443.CompRPlantWire
import BugInjection.Proofs.Spec.Common443.CompRX0SS38
import BugInjection.Proofs.Spec.Natural39SignalMessageVersionLowNibbleMask.Blobs
import BugInjection.Proofs.Spec.Natural39SignalMessageVersionLowNibbleMask.RealDisproof
import BugInjection.Proofs.Spec.NaturalRealCommon.Clean5Explain23209Real
import BugInjection.Proofs.Spec.NaturalRealCommon.Clean5Trace23209Real
import BugInjection.Proofs.Spec.NaturalRealCommon.RecvNoCollision23209Real
import BugInjection.Proofs.Spec.NaturalRealCommon.SpqrCert23209Real
import BugInjection.Proofs.Spec.RealPrims.NoCollision
import BugInjection.Proofs.Spec.RealPrims.PreKey3CallSpec
import BugInjection.Proofs.Spec.RealPrims.SpqrEval
import BugInjection.Proofs.Spec.SyntheticRecvCommon.Clean2BobStart7003
import BugInjection.Proofs.Spec.SyntheticRecvCommon.Dag7003Nodes
import BugInjection.Proofs.Spec.SyntheticVerifyMacSkip.RealDisproof
import Symbolic.Proofs.Tests.CliNonvacuity.Table.MkTerm
import Symbolic.Proofs.Tests.Shared.Composed.HonestSession
import Symbolic.Proofs.Tests.Shared.Composed.Runs

/-!
Machine-free directory-opaque `keygen` specification premise (`spec_half_keygen`, `(S)`) and coin
freshness (`coinsFresh_keygen`) of the direct-ELF `SignalSessionSecure` disproof for the
`N39SignalMessageVersionLowNibbleMaskCli` witness `traceKg` under
`natural-39-signal-message-version-low-nibble-mask`. The companion direct-ELF implementation half
lives in `NodesPlaced`.
-/

public section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 400000

namespace Symbolic.BugInjection.Disproofs.Impl.N39SignalMessageVersionLowNibbleMask.Nodes

open scoped DY.Libsignal.Composed
open scoped LibsignalBinary.Proofs.Common.RflKernel
open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (filesOf)
open DY.DiffieHellman (dhPk)
open DY.Libsignal.HwEvents (CliEvent EnvEvent RunEvent)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.Composed.Refinement (availableStates lastSent whisperTrials)
open DY.Libsignal.Composed.Refinement.Cli (realCliHooks)
open DY.Libsignal.Composed.Refinement.Keygen (CliEventKg CoinsFreshKeygen)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.NaturalMutants.Witnesses.N39SignalMessageVersionLowNibbleMaskCli
  (keygenSetup setup trace traceKg)
open Symbolic.BugInjection.Disproofs.Impl.N39SignalMessageVersionLowNibbleMask.Files
  (n39KgFilesA n39KgFilesB)
open BugInjection.Proofs.Binary.NodesCommon (pqxdhSerNameBytes_eq storedRatchetKeys_of_noSkippedKeys)
open BugInjection.Proofs.Binary.NodesClean38Common
open BugInjection.Proofs.Binary.NodesSpecKit
open Symbolic.BugInjection.Disproofs.Impl.N39SignalMessageVersionLowNibbleMask.NodesHelper
open Symbolic.BugInjection.Disproofs.Impl.N39SignalMessageVersionLowNibbleMask.NodesLeakCert
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (CliSetupMatchesRealPinned)
open Symbolic.BugInjection.Proofs.Common443.CompRPlantWire (hexDigit)
open Symbolic.BugInjection.Proofs.Common443.CompRX0SS38 (bunBytes_eq bunChars)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge (evInit evRecv evSend)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.RealDisproofCerts (sameSetupAsHB_hb)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8 forceListBV8_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits (compKyberPk compKyberSk)
open Symbolic.BugInjection.Proofs.Natural39SignalMessageVersionLowNibbleMask.Blobs
open Symbolic.BugInjection.Proofs.Natural39SignalMessageVersionLowNibbleMask.RealDisproof
open Symbolic.BugInjection.Proofs.NaturalRealCommon.SpqrCert23209Real
open Symbolic.BugInjection.Proofs.NaturalRealCommon.Clean5Trace23209Real
open Symbolic.BugInjection.Proofs.NaturalRealCommon.Clean5Explain23209Real
open Symbolic.BugInjection.Proofs.NaturalRealCommon.RecvNoCollision23209Real
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision (not_kyberMismatchOn_compKyberRow0)
open Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec (SameSetupAsHB)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval (RealSpqrSemantics)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Clean2BobStart7003
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Nodes
open Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof
open Symbolic.Proofs.Tests.CliNonvacuity.Table.MkTerm (tRnd)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession (t5_length)
open Symbolic.Proofs.Tests.Shared.Composed.Runs (aliceSt encSt ratchetState)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ForwardProj
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendLift
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.CleanLift
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3Call (cleanPrefix38EventsKg_of_check)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3CallCerts (ptBytes_lt32)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftSafe
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftExplain
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoCol

private def n39Ev0Kg : RunEvent := getRunEv traceKg 0
private def n39Ev1Kg : RunEvent := getRunEv traceKg 1
private def n39Ev2Kg : RunEvent := getRunEv traceKg 2
private def n39Leak0Kg : EnvEvent := match traceKg[3]? with | some (CliEventKg.env e) => e | _ => .leak "" []
private def n39Leak1Kg : EnvEvent := match traceKg[4]? with | some (CliEventKg.env e) => e | _ => .leak "" []
private def n39Ev3Kg : RunEvent := getRunEv traceKg 5

private def evs5Kg : List CliEventKg :=
  [.run n39Ev0Kg, .run n39Ev1Kg, .run n39Ev2Kg, .env n39Leak0Kg, .env n39Leak1Kg]

private theorem traceKg_eq :
    traceKg = [.run n39Ev0Kg, .run n39Ev1Kg, .run n39Ev2Kg,
      .env n39Leak0Kg, .env n39Leak1Kg, .run n39Ev3Kg] := rfl

attribute [local irreducible] Symbolic.BugInjection.natBytes in
private theorem setup_eq_hb :
    setup = Symbolic.BugInjection.Witnesses.Cheval26SmallSubgroupHighBitCli.setup := rfl

private theorem sameSetupAsHB_n39 : SameSetupAsHB setup :=
  setup_eq_hb.symm ▸ sameSetupAsHB_hb

set_option maxRecDepth 200000 in
/-- Dual-list coin freshness for `N39SignalMessageVersionLowNibbleMaskCli.keygenSetup` and
`traceKg`. -/
theorem coinsFresh_keygen : CoinsFreshKeygen keygenSetup traceKg := by decide +kernel

private theorem n39_compat :
    checkKeygenCompatLegacy keygenSetup setup (filesOf n39KgFilesA) (filesOf n39KgFilesB) = true := by
  rfl_kernel

private theorem n39_events_compat_forced :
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
        [CliEvent.run
          { party := "alice", cmd := .init ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩ "bundle",
            input := Symbolic.BugInjection.hexBytes.go hexDigit bunChars,
            coins := ssC0Coins, exit := some (0, []) },
         .run
          { party := "alice", cmd := .send ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩,
            input := ssC1Pt, coins := ssC1Coins, exit := some (0, ssC1Out) },
         .run
          { party := "bob", cmd := .recv ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩,
            input := ssC1Out, coins := ssC2Coins, exit := some (0, ssC2Out) },
         .env (.leak "alice" leakCk1Fast), .env (.leak "alice" leakSpqr1Fast),
         .run
          { party := "bob", cmd := .recv ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩,
            input := in3Fast, coins := coins3Fast, exit := some (0, out3Fast) }]) = true := by
  rfl_kernel

private theorem n39_events_compat :
    checkEventsCompat keygenSetup setup traceKg trace = true := by
  change checkEventsCompat keygenSetup setup traceKg n39WitnessTrace = true
  rw [← n39Events_eq]
  unfold n39Events ev0 ev1 ev2 ev3 evInit evSend evRecv
  rw [bunBytes_eq, cliCoins0_eq_ssC0Coins, ptB_eq_ssC1Pt, cB_eq_ssC1Coins,
    sentWirePlant_eq_ssC1Out, rngMsg39_eq_ssC2Coins, acceptMsg40_eq_ssC2Out]
  have h := n39_events_compat_forced
  rw [forceListBV8_eq, forceListBV8_eq, forceListBV8_eq, forceListBV8_eq] at h
  exact h

private theorem n39_prefix5_compat :
    checkEventsCompat keygenSetup setup evs5Kg prefix5Events23209 = true := by
  have h := n39_events_compat
  change checkEventsCompat keygenSetup setup traceKg n39WitnessTrace = true at h
  rw [traceKg_eq, ← n39Events_eq] at h; unfold n39Events at h
  unfold prefix5Events23209
  rw [← leakCk1Fast_eq_cksA1, ← leakSpqr1Fast_eq_spqrA1]
  exact checkEventsCompat_prefix_noClear (xs := evs5Kg) (ys := [.run n39Ev3Kg])
    (ys0 := [.run ev3]) rfl rfl h

private theorem n39_bobBk5 : checkBobBaseKeyConsistent keygenSetup evs5Kg = true := by rfl_kernel
private theorem n39_pre_check :
    checkCleanPrefix38EventsKg keygenSetup setup n39Ev0Kg n39Ev1Kg = true := by rfl_kernel
private theorem n39_recv_check : checkHonestRecv38Kg n39Ev2Kg = true := by rfl_kernel

private theorem n39_col_extra :
    (forceListBV8 keygenSetup.coinsA fun cA =>
     forceListBV8 keygenSetup.coinsB fun cB =>
      extraLeavesDisjointBool ((coreSingleCands38Val ++ tailDagCands38Val) ++ [])
        anchorSfxs38Val
        (extraSetupLeavesKg
          ⟨keygenSetup.alice, keygenSetup.bob, keygenSetup.aliceAddr, keygenSetup.bobAddr,
            keygenSetup.nA, keygenSetup.nB, cA, cB⟩)) = true := by
  unfold extraLeavesDisjointBool; rw [pqxdhSerNameBytes_eq]; rfl_kernel

private theorem n39_col_check : checkNoCollision38Kg [] keygenSetup = true :=
  checkNoCollision38Kg_of_forced allDagCands38_eq anchorSfxs38_eq
    (noCandCollisionHsBool_prefix_nil noCandCollisionHs38_vms) n39_col_extra

private theorem n39Ev3Kg_input_eq : n39Ev3Kg.input = wireWhisperTag :: body3Fast_n39 :=
  beq_iff_eq.mp (by rfl_kernel)
private theorem hbSetup_kyberPk_eq_comp : hbSetup.kyberPk = compKyberPk :=
  beq_iff_eq.mp (by rfl_kernel)
private theorem hbSetup_kyberSec_drop1_eq_comp : hbSetup.kyberSec.drop 1 = compKyberSk :=
  beq_iff_eq.mp (by rfl_kernel)
private theorem spkBPub_ne_dhsAPub_23209 : spkBPub_23209 ≠ dhsAPub_23209 :=
  bne_iff_ne.mp (by rfl_kernel)

/-- `N39SignalMessageVersionLowNibbleMaskCli.traceKg` admits no valid symbolic explanation or
collision excuse under `cliCompShapeKeygen` for any ELF image `elf`, interpretation, and record
state permitted by `KeygenFitsPinned keygenSetup (filesOf n39KgFilesA) (filesOf n39KgFilesB) elf`. -/
theorem spec_half_keygen (elf : ElfImage) :
    (cliCompShapeKeygen elf).SpecHalf
      (KeygenFitsPinned keygenSetup (filesOf n39KgFilesA) (filesOf n39KgFilesB) elf)
      traceKg := by
  refine specHalfKeygen_of_compat_and_noCol (keygenCompatLegacy_of_check n39_compat) n39_events_compat
    (fun _ _ _ _ _ _ _ _ hexp0 => not_explains_n39_real hexp0)
    fun interp {_} kb hwf hc hreal hcompat hNoFull => ?_
  have hpre := cleanPrefix38EventsKg_of_check n39_pre_check
  have hnB : keygenSetup.nB = 0 := by rw [hcompat.2.2.2.2.2.1, sameSetupAsHB_n39.hopk]; rfl
  rw [traceKg_eq]
  -- Call 0: `alice init`
  refine noCollisionFromKg_init hpre.2.1 ?_
  simp only [List.nil_append]
  -- Call 1: `alice send "hello bob"` (`len = 9 < 32`)
  refine noCollisionFromKg_run (fun _ _ _ hex =>
    not_nextEventCollidesKeygen_send_lt32_of_noPriorSendRecv hc hreal hwf hcompat.2.2.2.2.1
      (Or.inl hnB) (by unfold checkNoExit0SendRecv; rw [hpre.2.1]; rfl)
      hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (by rw [hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact ptBytes_lt32) hex) ?_
  -- Call 2: `bob recv` (canonical clean PreKey `encOut`, fresh `bobStart`)
  refine noCollisionFromKg_run (fun _ _ _ hex =>
    not_nextEventCollidesKeygen_honestRecv38 hc hreal hwf hcompat sameSetupAsHB_n39
      hpre n39_recv_check n39_col_check hex) ?_
  -- Leaks 0 and 1, then Call 3: `bob recv` forged `0x04` Whisper
  refine noCollisionFromKg_env (noCollisionFromKg_env (noCollisionFromKg_run (fun _ _ _ hex => ?_)
    noCollisionFromKg_nil))
  have hevs5_eq :
      ((([CliEventKg.run n39Ev0Kg] ++ [.run n39Ev1Kg]) ++ [.run n39Ev2Kg]) ++ [.env n39Leak0Kg]) ++
        [.env n39Leak1Kg] = evs5Kg := rfl
  rw [hevs5_eq] at hex ⊢
  let interp' := patchedInterp interp setup keygenSetup
  let r0 := patchedRec interp setup keygenSetup
  let S0 := bridgeSem interp keygenSetup
  have hf := cliSetupMatchesRealPinned_of_keygen hc hreal hcompat
  have hf_hb : CliSetupMatchesRealPinnedSpec hbSetup (interp', realCliHooks) r0 := by
    change CliSetupMatchesRealPinned hbSetup (interp', realCliHooks) r0
    dsimp only [hbSetup]; rw [← setup_eq_hb]; exact hf
  have hSpqr : RealSpqrSemantics S0 := realSpqrMatch_bridgeSem interp keygenSetup
  have hc0 := hf_hb.1.2.1; have hReal0 := hf_hb.1.2.2
  have ha : r0.alice = "alice" := hf_hb.2.2.1
  have hb : r0.bob = "bob" := hf_hb.2.2.2
  have hopk : r0.withOpk = false := hf_hb.1.1.2.1
  obtain ⟨_, hp5⟩ := explainsKeygen_to_legacy hc hreal hcompat n39_prefix5_compat hex
  obtain ⟨hgc, hkpk⟩ := ghostAndSemMatchSetup_gClean23209 hf_hb hp5.hExp0.1
  have hex0_5 := explains_clean5_23209_real hf_hb hSpqr hp5.hExp0.1
  have hex0_2 := explains_clean2_23209_real hf_hb hSpqr hp5.hExp0.1
  have htr0_5 : DY.Libsignal.Composed.Refinement.runTrace r0 (ssClean5 64) = t9Clean 64 :=
    runTrace_ssClean5 ha hb hopk 64
  have htr0_2 : DY.Libsignal.Composed.Refinement.runTrace r0 (ssClean2 64) = t6Clean 64 :=
    runTrace_ssClean2 ha hb hopk 64
  have hsalts0_5 : DY.Libsignal.Composed.Refinement.honestSaltsOf r0 (ssClean5 64) =
      [DY.Spqr.zeroKey, key0Pure] :=
    honestSaltsOf_ssClean5 ha hb hopk 64
  obtain ⟨hr2, _, _, _, _, _⟩ := shift_context_of_explains hcompat
    (stepsClean_of_bool (by decide)) (stepsNetSafe_of_noNetBool rfl) hex0_2
  have hNoRead5 := not_readCollisionKeygen_of_recvSplit_singleton
    (ss0 := ssClean5 64) (evsKg := evs5Kg) (target := n39Ev2Kg) rfl rfl fun _ => by
      obtain ⟨pKg, hpKg, hkpkId, hkc⟩ := checkHonestRecv38Kg_kpk n39_recv_check
      have hs37 : (t6Clean 64).getMessageSentAt 37 = some (encMsg1Pure 64) := by
        have hls := lastSent_t5_t6Clean 64; unfold lastSent at hls
        rw [(m1Clean_props 64).2.2.2.1] at hls
        simp only [show Symbolic.Proofs.Tests.Shared.Composed.HonestSession.t5.length <
            Symbolic.Proofs.Tests.Shared.Composed.HonestSession.t5.length + 7 by omega,
          ↓reduceIte] at hls
        simpa [t5_length] using hls
      have hNoKyber0 := not_kyberMismatchOn_compKyberRow0 (p := pSent23209) hReal0
        (show (xClean 64).ct = (DY.PQKem.kemEncap r0.pqpkPubTerm (tRnd 23 32)).1 by
          dsimp only [xClean, o1Pure, DY.Libsignal.PQXDH.aliceAgreement,
            DY.Libsignal.Composed.Refinement.ProtocolSetup.pqpkPubTerm]
          rw [Symbolic.Swarm.CREF.b1_setupPublic_6 r0 hf_hb.1.1.1.1]; rfl)
        (hf_hb.1.1.2.2.2.2.2.2.2.2.2.2.1.trans hbSetup_kyberPk_eq_comp)
        (by rw [hf_hb.1.1.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hbSetup_kyberSec_drop1_eq_comp)
        (gamma_gClean23209_rands interp' S0).2.2.2.2.2.1
      have hNoKyberKg := not_kyberMismatchOnKeygen_of_shift hc hreal hex.1 hcompat hgc
        hkpkId (hkc.trans cert_pSent23209_props.2.2.2.2.1.symm)
        (dhNormalized_kemEncap.mpr
          ⟨dhNormalized_kemPk.mpr (dhNormalized_randTerm 16 64), dhNormalized_randTerm 23 32⟩)
        (strictShiftSafe_kemEncap strictShiftSafe_kemPk_16
          (strictShiftSafe_randTerm_of_ge18 (by decide)))
        hNoKyber0
      exact not_stepReadsCollision_bobStart_of_shift (x0 := xClean 64)
        (by dsimp only [r0] at htr0_2; rw [← htr0_2]; exact hr2) hpKg
        (getMessageSentAt_le (m1Clean_props 64).2.2.2.2.1 t5_sent_25_26.1)
        (getMessageSentAt_le (m1Clean_props 64).2.2.2.2.1 t5_sent_25_26.2) hs37 hNoKyberKg
  have hwt : whisperTrials interp' r0 S0 gClean23209 (t9Clean 64) msgMut3_23209 = [] := rfl
  obtain ⟨hexKg5, hRepKg, hNoRecvKg, hNoReselKg⟩ :=
    shift_recv_bundle_noOrd (dhKeys := n39DhKeys) hc hreal hwf hex.1 hcompat n39_prefix5_compat
      n39_bobBk5 (stepsClean_of_bool (by decide)) (stepsNetSafe_of_noNetBool rfl) hex0_5
      n39_shiftTermOk_all.1 parseTrSignalMsg_tMut3_23209 macLenOk_msgMut3_23209
      (by rw [htr0_5]; exact tMut3_mem_recvReps_clean5_23209_real hc0 hReal0 hSpqr hkpk)
      (by rw [htr0_5]; exact no_pqxdh_post_t9Clean 64)
      (by rw [htr0_5, hwt, List.flatMap_nil]; intro u hu; rw [List.mem_singleton] at hu; subst hu; exact n39_shiftTermOk_all.1)
      (by rw [htr0_5, hwt, List.flatMap_nil]; intro u hu; rw [List.mem_singleton] at hu; subst hu; exact n39_dhFlipKeysOk_all.1)
      (by rw [sendTerms_visClean5]; exact n39_shiftTermOk_all.2.1)
      (by rw [sendTerms_visClean5]; exact n39_dhFlipKeysOk_all.2.1)
      (by rw [htr0_5, storedStates_t9Clean ha hb hopk]; exact n39_shiftTermOk_all.2.2.1)
      (by rw [htr0_5, storedStates_t9Clean ha hb hopk]; exact n39_dhFlipKeysOk_all.2.2.1)
      (by rw [plaintextTerms_visClean5]; intro u hu; rw [List.mem_singleton] at hu; subst hu; exact n39_shiftTermOk_all.2.2.2)
      (by rw [plaintextTerms_visClean5]; intro u hu; rw [List.mem_singleton] at hu; subst hu; exact n39_dhFlipKeysOk_all.2.2.2)
      (by rw [htr0_5, hsalts0_5]; exact not_recvCollisionOn_tMut3_clean5_23209_real hc0 hReal0 hSpqr hkpk ha hb hopk)
      (by rw [htr0_5, hwt, List.flatMap_nil]; exact (extraAndDhDisjoint_n39_clean5 hc hReal0 hc0 hSpqr hkpk ha hb hopk).1)
      (by rw [htr0_5, hwt, List.flatMap_nil]; exact (extraAndDhDisjoint_n39_clean5 hc hReal0 hc0 hSpqr hkpk ha hb hopk).2)
      (fun rk hrk hgam => by
        rw [htr0_5, storedRatchetKeys_of_noSkippedKeys (tr := t9Clean 64) (noSkippedKeys_t9Clean 64)] at hrk
        have hav : availableStates r0 (t9Clean 64) = [stA0Pure, stA1Pure 64, stB1Pure 64] := by
          unfold availableStates; rw [storedStates_t9Clean ha hb hopk]; rfl
        rw [hav] at hrk
        simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
          List.append_nil, List.map, stA0Pure, stA1Pure, stB1Pure, cB'Pure, encSt,
          ratchetState, cBPure, aliceSt, o1Pure, List.mem_cons, List.not_mem_nil, or_false] at hrk
        have hmrk : msgMut3_23209.ratchetKey = dhPk (tRnd 24 32) := rfl
        obtain ⟨_, _, hspk10, _, hdhs24, _⟩ := gamma_gClean23209_pks S0 hReal0
        rw [hmrk] at hgam ⊢
        rcases hrk with rfl | rfl | rfl
        · rw [hspk10, hdhs24] at hgam; exact absurd hgam spkBPub_ne_dhsAPub_23209
        · rw [hspk10, hdhs24] at hgam; exact absurd hgam spkBPub_ne_dhsAPub_23209
        · rfl)
  exact not_nextEventCollidesKeygen_whisper_of_noFullExplains rfl n39Ev3Kg_input_eq
    (parsePreKeyWire_whisper_none body3Fast_n39) hexKg5 hNoRead5 hRepKg
    (by simpa [evs5Kg, traceKg_eq] using hNoFull) hNoRecvKg hNoReselKg

end Symbolic.BugInjection.Disproofs.Impl.N39SignalMessageVersionLowNibbleMask.Nodes

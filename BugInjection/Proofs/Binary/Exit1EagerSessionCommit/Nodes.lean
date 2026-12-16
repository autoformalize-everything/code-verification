/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Framework.KeygenShape
public import BugInjection.Mutants.Synthetic.Bug16.Witness
public import BugInjection.Proofs.Binary.Exit1EagerSessionCommit.Files
import BugInjection.Proofs.Binary.NodesSpecKit
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendLift
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.CliBridge
import BugInjection.Proofs.Spec.Common443.CliCoinSplitClose
import BugInjection.Proofs.Spec.Common443.CompRX0SS38
import BugInjection.Proofs.Spec.SyntheticExit1EagerSessionCommit.Defs
import BugInjection.Proofs.Spec.SyntheticExit1EagerSessionCommit.ImplTrace
import BugInjection.Proofs.Spec.SyntheticExit1EagerSessionCommit.NoSendCollision

/-!
Machine-free directory-opaque `keygen` specification premise (`spec_half_keygen`, `(S)`) and coin
freshness (`coinsFresh_keygen`) of the direct-ELF `SignalSessionSecure` disproof for the
`Exit1EagerSessionCommitCli` witness `traceKg` under `synthetic-exit1-eager-session-commit`. The
companion direct-ELF implementation half lives in `NodesPlaced`.
-/

public section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 400000

namespace Symbolic.BugInjection.Disproofs.Impl.Exit1EagerSessionCommit.Nodes

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (filesOf)
open DY.Libsignal.HwEvents (RunEvent)
open DY.Libsignal.Composed.Refinement.Keygen (CoinsFreshKeygen)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.Synthetic.Witnesses.Exit1EagerSessionCommitCli
  (keygenSetup setup trace traceKg)
open Symbolic.BugInjection.Disproofs.Impl.Exit1EagerSessionCommit.Files
  (eescKgFilesA eescKgFilesB)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge
  (evInit nil_eq_hexBytes rngMsg39 rngMsg39_eq_hex)
open Symbolic.BugInjection.Proofs.Common443.CliCoinSplitClose (cliCoins0)
open Symbolic.BugInjection.Proofs.Common443.CompRX0SS38
  (bunBytes_eq bunFast cB cB_eq_hex ptB ptB_eq_hex)
open Symbolic.BugInjection.Proofs.SyntheticPrekeyStartV3Accept (hexBytes_ofList)
open Symbolic.BugInjection.Proofs.SyntheticExit1EagerSessionCommit
  (ev0 ev0_eq_hb_evInit ev1 ev1OutFast ev1_exit_eq_fast ev2Rej ev3BobSend
   explains_drop_rejected_recv not_explains_unpinned prefixTerms_memoInjNe9Excl_ev0_ev1_placed
   trace_eq_evs)
open Symbolic.BugInjection.Proofs.SyntheticExit1EagerSessionCommit.ImplTrace
  (eescC2Chars eescC2Msg eescC3Coins eescC3CoinsChars eescC3Out eescC3OutChars rawC2Msg
   rawC3Coins rawC3Out)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (checkEventsCompat checkKeygenCompatLegacy keygenCompatLegacy_of_check)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendLift
  (checkNoExit0SendRecv not_nextEventCollidesKeygen_send_lt32_of_noPriorSendRecv)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
  (noCollisionFromKg_init noCollisionFromKg_nil noCollisionFromKg_recv_rejected
   noCollisionFromKg_run noCollisionFromKg_send_of_legacy)
open BugInjection.Proofs.Binary.NodesSpecKit
  (checkEventsCompat_prefix_noClear getRunEv not_memoCollisionOn_send_of_prefixLenNe
   specHalfKeygen_of_compat_and_noCol)

private def eescEv0Kg : RunEvent := getRunEv traceKg 0
private def eescEv1Kg : RunEvent := getRunEv traceKg 1
private def eescEv2Kg : RunEvent := getRunEv traceKg 2
private def eescEv3Kg : RunEvent := getRunEv traceKg 3

private theorem eescTraceKg_eq :
    traceKg = [.run eescEv0Kg, .run eescEv1Kg, .run eescEv2Kg, .run eescEv3Kg] := rfl

private def eescEv0Fast : RunEvent :=
  ⟨"alice", .init ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩ "bundle", bunFast, cliCoins0, some (0, [])⟩
private def eescEv1Fast : RunEvent :=
  ⟨"alice", .send ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩, ptB, cB, some (0, ev1OutFast)⟩
private def eescEv2Fast : RunEvent :=
  ⟨"bob", .recv ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩, eescC2Msg, rngMsg39, some (1, [])⟩
private def eescEv3Fast : RunEvent :=
  ⟨"bob", .send ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩, ptB, eescC3Coins, some (0, eescC3Out)⟩

section FastEescEvents
attribute [local irreducible] Symbolic.BugInjection.hexBytes

private theorem eesc_trace_eq_fast :
    trace = [.run eescEv0Fast, .run eescEv1Fast, .run eescEv2Fast, .run eescEv3Fast] := by
  have h0 : ev0 = eescEv0Fast := by rw [ev0_eq_hb_evInit]; unfold evInit eescEv0Fast; rw [bunBytes_eq]; rfl
  have h1 : ev1 = eescEv1Fast := by
    have ha : ev1 = ⟨"alice", .send ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩,
        ev1.input, ev1.coins, ev1.exit⟩ := rfl
    rw [ha, ev1_exit_eq_fast, show ev1.input = ptB from ptB_eq_hex.symm,
      show ev1.coins = cB from cB_eq_hex.symm]; rfl
  have h2 : ev2Rej = eescEv2Fast := by
    have ha : ev2Rej = ⟨"bob", .recv ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩,
        rawC2Msg, ev2Rej.coins, some (1, Symbolic.BugInjection.hexBytes "")⟩ := rfl
    have hr : rawC2Msg = eescC2Msg := by
      rw [show rawC2Msg = Symbolic.BugInjection.hexBytes (String.ofList eescC2Chars) from rfl,
        hexBytes_ofList]; rfl
    rw [ha, hr, ← nil_eq_hexBytes, show ev2Rej.coins = rngMsg39 from rngMsg39_eq_hex.symm]; rfl
  have h3 : ev3BobSend = eescEv3Fast := by
    have ha : ev3BobSend = ⟨"bob", .send ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩,
        ev3BobSend.input, rawC3Coins, some (0, rawC3Out)⟩ := rfl
    have hc : rawC3Coins = eescC3Coins := by
      rw [show rawC3Coins = Symbolic.BugInjection.hexBytes (String.ofList eescC3CoinsChars) from rfl,
        hexBytes_ofList]; rfl
    have ho : rawC3Out = eescC3Out := by
      rw [show rawC3Out = Symbolic.BugInjection.hexBytes (String.ofList eescC3OutChars) from rfl,
        hexBytes_ofList]; rfl
    rw [ha, hc, ho, show ev3BobSend.input = ptB from ptB_eq_hex.symm]; rfl
  have htr : trace = [.run ev0, .run ev1, .run ev2Rej, .run ev3BobSend] := trace_eq_evs
  rw [htr, h0, h1, h2, h3]

end FastEescEvents

/-- Dual-list coin freshness for `Exit1EagerSessionCommitCli.keygenSetup` and
`Exit1EagerSessionCommitCli.traceKg`. -/
theorem coinsFresh_keygen : CoinsFreshKeygen keygenSetup traceKg := by decide +kernel

private theorem eesc_compat :
    checkKeygenCompatLegacy keygenSetup setup (filesOf eescKgFilesA) (filesOf eescKgFilesB) = true := by
  rfl_kernel

private theorem eesc_events_compat_full :
    checkEventsCompat keygenSetup setup traceKg trace = true := by
  rw [eesc_trace_eq_fast]; rfl_kernel

/-- `Exit1EagerSessionCommitCli.traceKg` admits no valid symbolic explanation or collision excuse
under `cliCompShapeKeygen` for any ELF image `elf`, interpretation, and record state permitted by
`KeygenFitsPinned keygenSetup (filesOf eescKgFilesA) (filesOf eescKgFilesB) elf`. -/
theorem spec_half_keygen (elf : ElfImage) :
    (cliCompShapeKeygen elf).SpecHalf
      (KeygenFitsPinned keygenSetup (filesOf eescKgFilesA) (filesOf eescKgFilesB) elf)
      traceKg := by
  refine specHalfKeygen_of_compat_and_noCol (keygenCompatLegacy_of_check eesc_compat)
    eesc_events_compat_full (fun _ _ _ _ _ _ _ _ hex0 => not_explains_unpinned hex0)
    fun interp {_} kb hwf hc hreal hcompat _ => ?_
  have hEc3 : checkEventsCompat keygenSetup setup
      [.run eescEv0Kg, .run eescEv1Kg, .run eescEv2Kg] [.run ev0, .run ev1, .run ev2Rej] = true :=
    checkEventsCompat_prefix_noClear (ys := [.run eescEv3Kg]) (ys0 := [.run ev3BobSend]) rfl rfl
      (by
        have h : checkEventsCompat keygenSetup setup traceKg
            Symbolic.BugInjection.Proofs.SyntheticExit1EagerSessionCommit.trace = true :=
          eesc_events_compat_full
        rwa [eescTraceKg_eq, trace_eq_evs] at h)
  rw [eescTraceKg_eq]
  refine noCollisionFromKg_init rfl ?_
  refine noCollisionFromKg_run (fun _ _ _ hex =>
    not_nextEventCollidesKeygen_send_lt32_of_noPriorSendRecv hc hreal hwf
      (rfl : keygenSetup.nA = 0) (Or.inl (rfl : keygenSetup.nB = 0))
      (rfl : checkNoExit0SendRecv [.run eescEv0Kg] = true) rfl
      (by decide : eescEv1Kg.input.length < 32) hex) ?_
  refine noCollisionFromKg_recv_rejected rfl (fun _ h => by cases h) ?_
  refine noCollisionFromKg_send_of_legacy hc hreal hcompat hEc3 rfl
    (by decide : eescEv3Kg.input.length ≠ 32) (by decide : eescEv3Kg.input.length ≠ 64)
    (fun _ _ _ _ _ _ hpinned _ hex0 hσ0 =>
      not_memoCollisionOn_send_of_prefixLenNe (n := 9) (by rw [hσ0]; decide)
        (fun t ht x hx hinj hnot =>
          prefixTerms_memoInjNe9Excl_ev0_ev1_placed hpinned.1.2.1 ⟨hpinned.1.2.2, rfl, rfl⟩
            hpinned.1.1.1 (explains_drop_rejected_recv hex0) t ht x hx hinj hnot))
    noCollisionFromKg_nil

end Symbolic.BugInjection.Disproofs.Impl.Exit1EagerSessionCommit.Nodes

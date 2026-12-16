/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Framework.KeygenShape
public import BugInjection.Historical.WeakState.Witness
public import BugInjection.Proofs.Binary.WeakState.Files
import BugInjection.Proofs.Binary.NodesSkrClean3Kit
import BugInjection.Proofs.Binary.NodesSpecKit
import BugInjection.Proofs.Binary.SkippedKeyReplay.NodesHelper
import BugInjection.Proofs.Binary.WeakState.NodesHelper
import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.CliBridge
import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.RealBsc
import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.TraceFacts
import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.Wire80
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ForwardProj
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendLift
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoOrd
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealStep2

/-!
Machine-free directory-opaque `keygen` specification premise (`spec_half_keygen`, `(S)`) and coin
freshness (`coinsFresh_keygen`) of the direct-ELF `SignalSessionSecure` disproof for the
`Cheval26WeakStateIdx1Cli` witness `traceKg` under `cheval26-weak-state`. The companion direct-ELF
implementation half lives in `NodesPlaced`.
-/

public section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Disproofs.Impl.WeakState.Nodes

open scoped LibsignalBinary.Proofs.Common.RflKernel
open scoped DY.Libsignal.Composed
open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (filesOf)
open DY.Libsignal.HwEvents (RunEvent)
open DY.Libsignal.PQXDH.Refinement (PreKeyFields parsePreKeyWire)
open DY.Libsignal.Composed.Refinement.Keygen (CoinsFreshKeygen)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.Witnesses.Cheval26WeakStateIdx1Cli
  (keygenSetup setup traceKg)
open Symbolic.BugInjection.Disproofs.Impl.WeakState.Files (wsKgFilesA wsKgFilesB)
open Symbolic.BugInjection.Disproofs.Impl.SkippedKeyReplay.NodesHelper
  (not_memoCollisionOn_ev2_real shiftTermOk_ct tr3Clean_net_25_26_44)
open Symbolic.BugInjection.Disproofs.Impl.WeakState.NodesHelper
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge (cliEvents_eq)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.TraceFacts (wire81Fast wireAt wireAt81_eq_fast)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.Wire80 (sendAt80_eq_fast wire80Fast)
open Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay
  (c1Fast c2Fast ev0CoinsLit ev0InFast ev0_coins_eq_lit ev0_input_eq_fast ev1_exit_eq_fast
   ev2_exit_eq_fast ev3_input_eq_fast explains_clean_ev012_real explains_prefix_real
   parsePreKeyWire_ev3 parse_m1Clean runTrace_ss3Clean ss3Clean)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ForwardProj
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendLift
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftExplain
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoCol
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftSafe
open BugInjection.Proofs.Binary.NodesSpecKit
open BugInjection.Proofs.Binary.NodesSkrClean3Kit

private def wsEv0Kg : RunEvent := getRunEv traceKg 0
private def wsEv1Kg : RunEvent := getRunEv traceKg 1
private def wsEv2Kg : RunEvent := getRunEv traceKg 2
private def wsEv3Kg : RunEvent := getRunEv traceKg 3
private def wsEv4Kg : RunEvent := getRunEv traceKg 5
private def wsEv5Kg : RunEvent := getRunEv traceKg 6
private def wsEv6Kg : RunEvent := getRunEv traceKg 7

private theorem traceKg_eq :
    traceKg = [.run wsEv0Kg, .run wsEv1Kg, .run wsEv2Kg, .run wsEv3Kg, .clear "alice",
      .run wsEv4Kg, .run wsEv5Kg, .run wsEv6Kg] := rfl

private abbrev wsEv0 := Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev0
private abbrev wsEv1 := Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev1
private abbrev wsEv2 := Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev2
private abbrev wsEv3 := Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev3
private abbrev wsEv4 := Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev4
private abbrev wsEv5 := Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev5
private abbrev wsEv6 := Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev6

set_option maxRecDepth 200000 in
/-- Dual-list coin freshness for `Cheval26WeakStateIdx1Cli.keygenSetup` and `traceKg`. -/
theorem coinsFresh_keygen : CoinsFreshKeygen keygenSetup traceKg := by decide +kernel

set_option maxRecDepth 400000 in
private theorem ws_compat :
    checkKeygenCompatLegacy keygenSetup setup (filesOf wsKgFilesA) (filesOf wsKgFilesB) = true := by
  rfl_kernel

private def wsEv0Fast : RunEvent := { wsEv0 with input := ev0InFast, coins := ev0CoinsLit }
private def wsEv1Fast : RunEvent := { wsEv1 with exit := some (0, c1Fast) }
private def wsEv2Fast : RunEvent := { wsEv2 with exit := some (0, c2Fast) }
private def wsEv3Fast : RunEvent := { wsEv3 with input := c2Fast }
private def wsEv4Fast : RunEvent := { wsEv4 with input := ev0InFast, coins := wsEv4CoinsLit }
private def wsEv5Fast : RunEvent := { wsEv5 with exit := some (0, wire80Fast) }
private def wsEv6Fast : RunEvent := { wsEv6 with input := wire81Fast }

set_option maxRecDepth 400000 in
private theorem ws_events_compat_full_fast :
    checkEventsCompat keygenSetup setup
      [.run wsEv0Kg, .run wsEv1Kg, .run wsEv2Kg, .run wsEv3Kg, .clear "alice",
       .run wsEv4Kg, .run wsEv5Kg, .run wsEv6Kg]
      [.run wsEv0Fast, .run wsEv1Fast, .run wsEv2Fast, .run wsEv3Fast,
       .run wsEv4Fast, .run wsEv5Fast, .run wsEv6Fast] = true := by
  rfl_kernel

attribute [local irreducible] Symbolic.BugInjection.hexBytes in
private theorem ws_events_compat_full :
    checkEventsCompat keygenSetup setup
      [.run wsEv0Kg, .run wsEv1Kg, .run wsEv2Kg, .run wsEv3Kg, .clear "alice",
       .run wsEv4Kg, .run wsEv5Kg, .run wsEv6Kg]
      [.run wsEv0, .run wsEv1, .run wsEv2, .run wsEv3, .run wsEv4, .run wsEv5, .run wsEv6] = true := by
  have h0 : wsEv0 = wsEv0Fast := by
    unfold wsEv0Fast
    rw [← show wsEv0.input = ev0InFast from ev0_input_eq_fast,
        ← show wsEv0.coins = ev0CoinsLit from ev0_coins_eq_lit]
  have h1 : wsEv1 = wsEv1Fast := by
    unfold wsEv1Fast; rw [← show wsEv1.exit = some (0, c1Fast) from ev1_exit_eq_fast]
  have h2 : wsEv2 = wsEv2Fast := by
    unfold wsEv2Fast; rw [← show wsEv2.exit = some (0, c2Fast) from ev2_exit_eq_fast]
  have h3 : wsEv3 = wsEv3Fast := by
    unfold wsEv3Fast; rw [← show wsEv3.input = c2Fast from ev3_input_eq_fast]
  have h4 : wsEv4 = wsEv4Fast := by
    unfold wsEv4Fast; rw [← wsEv4_input_eq_fast, ← wsEv4_coins_eq_lit]
  have h5 : wsEv5 = wsEv5Fast := by
    unfold wsEv5Fast
    rw [← show wsEv5.exit = some (0, wire80Fast) from congrArg (fun b => some (0, b)) sendAt80_eq_fast]
  have h6 : wsEv6 = wsEv6Fast := by
    unfold wsEv6Fast; rw [← show wsEv6.input = wire81Fast from wireAt81_eq_fast]
  rw [h0, h1, h2, h3, h4, h5, h6]; exact ws_events_compat_full_fast

private theorem wire81Fast_parses : (parsePreKeyWire wire81Fast).isSome = true := by rfl_kernel
private def p_81 : PreKeyFields := (parsePreKeyWire wire81Fast).get wire81Fast_parses
private theorem parse_wire81 : parsePreKeyWire (wireAt 81) = some p_81 := by
  rw [wireAt81_eq_fast]; exact (Option.some_get wire81Fast_parses).symm

private theorem ws_fresh3 :
    checkPreKeyFresh keygenSetup [.run wsEv0Kg, .run wsEv1Kg, .run wsEv2Kg]
      wsEv3Kg.input c2Fast = true := by rfl_kernel

private theorem ws_fresh6 :
    checkPreKeyFresh keygenSetup
      [.run wsEv0Kg, .run wsEv1Kg, .run wsEv2Kg, .run wsEv3Kg, .clear "alice",
       .run wsEv4Kg, .run wsEv5Kg]
      wsEv6Kg.input wire81Fast = true := by rfl_kernel

private theorem ws_bobBk_3 :
    checkBobBaseKeyConsistent keygenSetup [.run wsEv0Kg, .run wsEv1Kg, .run wsEv2Kg] = true := by
  rfl_kernel

private theorem ws_bobBk_6 :
    checkBobBaseKeyConsistent keygenSetup
      [.run wsEv0Kg, .run wsEv1Kg, .run wsEv2Kg, .run wsEv3Kg, .clear "alice",
       .run wsEv4Kg, .run wsEv5Kg] = true := by
  rfl_kernel

private theorem wsEv2Kg_inp_eq : wsEv2Kg.input = wsEv2.input := by decide +kernel
private theorem wsEv2Kg_len32 : wsEv2Kg.input.length ≠ 32 := by decide +kernel
private theorem wsEv2Kg_len64 : wsEv2Kg.input.length ≠ 64 := by decide +kernel
private theorem wsEv5Kg_inp_eq : wsEv5Kg.input = wsEv5.input := by decide +kernel
private theorem wsEv5Kg_len32 : wsEv5Kg.input.length ≠ 32 := by decide +kernel
private theorem wsEv5Kg_len64 : wsEv5Kg.input.length ≠ 64 := by decide +kernel

/-! ## `spec_half_keygen` -/

/-- `Cheval26WeakStateIdx1Cli.traceKg` admits no valid symbolic explanation or collision excuse
under `cliCompShapeKeygen` for any ELF image `elf`, interpretation, and record state permitted by
`KeygenFitsPinned keygenSetup (filesOf wsKgFilesA) (filesOf wsKgFilesB) elf`. -/
theorem spec_half_keygen (elf : ElfImage) :
    (cliCompShapeKeygen elf).SpecHalf
      (KeygenFitsPinned keygenSetup (filesOf wsKgFilesA) (filesOf wsKgFilesB) elf)
      traceKg := by
  refine specHalfKeygen_of_compat_and_noCol (keygenCompatLegacy_of_check ws_compat)
    (by rw [traceKg_eq, ← cliEvents_eq]; exact ws_events_compat_full)
    (fun interp' r0 S hfit0 hSpqr g0 ss0 vis0 hex0 =>
      (Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealBsc.spec_half_real_spqr
        (interp', DY.Libsignal.Composed.Refinement.Cli.realCliHooks) r0 hfit0).2
        S hSpqr (Or.inl ⟨g0, ss0, vis0, hex0⟩))
    fun interp {_} kb hKwf hc hreal hcompat _ => ?_
  have hfit0 := cliSetupMatchesRealPinned_of_keygen hc hreal hcompat
  have hp0 := fitsPins_of_ws hfit0
  have hSpqr0 := realSpqrMatch_bridgeSem interp keygenSetup
  have hc0 := hfit0.1.2.1; have hReal0 := hfit0.1.2.2
  have hEc3 : checkEventsCompat keygenSetup setup [.run wsEv0Kg, .run wsEv1Kg, .run wsEv2Kg]
      [.run wsEv0, .run wsEv1, .run wsEv2] = true :=
    checkEventsCompat_prefix_noClear
      (ys := [.run wsEv3Kg, .clear "alice", .run wsEv4Kg, .run wsEv5Kg, .run wsEv6Kg])
      (ys0 := [.run wsEv3, .run wsEv4, .run wsEv5, .run wsEv6]) rfl rfl ws_events_compat_full
  have hEc2 : checkEventsCompat keygenSetup setup [.run wsEv0Kg, .run wsEv1Kg]
      [.run wsEv0, .run wsEv1] = true :=
    checkEventsCompat_prefix_noClear (ys := [.run wsEv2Kg]) (ys0 := [.run wsEv2]) rfl rfl hEc3
  have hEc5 : checkEventsCompat keygenSetup setup
      [.run wsEv0Kg, .run wsEv1Kg, .run wsEv2Kg, .run wsEv3Kg, .clear "alice", .run wsEv4Kg]
      [.run wsEv0, .run wsEv1, .run wsEv2, .run wsEv3, .run wsEv4] = true := by
    have h := ws_events_compat_full
    simp only [checkEventsCompat, checkEventsCompatAt, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, trivial⟩
  have hEc6 : checkEventsCompat keygenSetup setup
      [.run wsEv0Kg, .run wsEv1Kg, .run wsEv2Kg, .run wsEv3Kg, .clear "alice",
       .run wsEv4Kg, .run wsEv5Kg]
      [.run wsEv0, .run wsEv1, .run wsEv2, .run wsEv3, .run wsEv4, .run wsEv5] = true := by
    have h := ws_events_compat_full
    simp only [checkEventsCompat, checkEventsCompatAt, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, trivial⟩
  obtain ⟨hhead3, p40Kg, hAlign3, hnotAct3⟩ :=
    preKeyFresh_of_check (ev3_input_eq_fast ▸ parsePreKeyWire_ev3) ws_fresh3
  obtain ⟨hhead6, p81Kg, hAlign6, hnotAct6⟩ :=
    preKeyFresh_of_check (wireAt81_eq_fast ▸ parse_wire81) ws_fresh6
  have hClean3 := stepsClean_of_bool (ss := ss3Clean 64 64) (by decide)
  have hNet3 := stepsNetSafe_of_noNetBool (ss := ss3Clean 64 64) rfl
  rw [traceKg_eq]
  -- Call 0 (`wsEv0Kg`, `.init`)
  refine noCollisionFromKg_init rfl ?_
  -- Call 1 (`wsEv1Kg`, `.send` `"first"`, 5B, zero prior send/recv)
  refine noCollisionFromKg_run (fun g ss vis hex =>
    not_nextEventCollidesKeygen_send_lt32_of_noPriorSendRecv hc hreal hKwf rfl (Or.inl rfl)
      (evs₁Kg := [.run wsEv0Kg]) (ev := wsEv1Kg) (by decide) rfl (by decide) hex) ?_
  -- Call 2 (`wsEv2Kg`, `.send` `"second"`, 6B)
  refine noCollisionFromKg_send_of_legacy hc hreal hcompat hEc2 rfl wsEv2Kg_len32 wsEv2Kg_len64
    (fun _ _ _ _ _ _ hfit' _ hex0 hσ =>
      not_memoCollisionOn_ev2_real (ws_setup_to_skr hfit') hex0 (hσ.trans wsEv2Kg_inp_eq)) ?_
  -- Call 3 (`wsEv3Kg`, fresh PreKey `wireAt 40`, `bobStart`)
  refine noCollisionFromKg_run (fun _ _ _ hex =>
    noCol_c2_bobStart_skr hc hreal hKwf hcompat rfl rfl hp0 hEc3 ws_bobBk_3 rfl hhead3 hAlign3 hnotAct3 hex) ?_
  -- `.clear "alice"` + Call 4 (`wsEv4Kg`, `.init`)
  refine noCollisionFromKg_clear (noCollisionFromKg_init rfl ?_)
  -- Call 5 (`wsEv5Kg`, `.send` `"other"`, 5B)
  refine noCollisionFromKg_send_of_legacy hc hreal hcompat hEc5 rfl wsEv5Kg_len32 wsEv5Kg_len64
    (fun _ _ _ _ _ _ hfit' _ hex0 hσ =>
      not_memoCollisionOn_ev5_ws_real hfit' hex0 (hσ.trans wsEv5Kg_inp_eq)) ?_
  -- Call 6 (`wsEv6Kg`, final fresh PreKey `wireAt 81`, `bobStart`)
  refine noCollisionFromKg_run (fun _ _ _ hex => ?_) noCollisionFromKg_nil
  obtain ⟨_, hp_proj6⟩ := explainsKeygen_to_legacy hc hreal hcompat hEc6 hex
  obtain ⟨_, _, hex0_3⟩ := explains_prefix_real
    (evs₁ := [.run wsEv0, .run wsEv1, .run wsEv2])
    (evs₂ := [.run wsEv3, .run wsEv4, .run wsEv5]) hp_proj6.hExp0
  have hexClean3 := (explains_clean_ev012_real hc0 hReal0 hSpqr0 hp0 hex0_3).1
  have hexClean6 := explains_clean6_ws_real hfit0 hSpqr0 hex0_3
  obtain ⟨hr3, _, _, _, _, _⟩ := shift_context_of_explains hcompat hClean3 hNet3 hexClean3
  have hNoKyber3 := not_kyberMismatchOnKeygen_of_shift hc hreal hex.1 hcompat hexClean6.1
    hAlign3.2.2.2.2.2.2.2.2.1 hAlign3.2.2.1 shiftTermOk_ct.1 shiftTermOk_ct.2.2.1
    (not_kyberMismatchOn_c2_gClean6_real hfit0 hex0_3.1)
  have hNoRead6 := not_readCollisionKeygen_of_recvSplit_singleton
    (ss0 := ss6WsClean) (target := wsEv3Kg)
    (evsKg := [.run wsEv0Kg, .run wsEv1Kg, .run wsEv2Kg, .run wsEv3Kg, .clear "alice",
      .run wsEv4Kg, .run wsEv5Kg]) rfl rfl fun _ =>
    not_stepReadsCollision_bobStart_of_shift hr3 hAlign3.1
      (by rw [runTrace_ss3Clean hp0]; exact tr3Clean_net_25_26_44.1)
      (by rw [runTrace_ss3Clean hp0]; exact tr3Clean_net_25_26_44.2.1)
      (by rw [runTrace_ss3Clean hp0]; exact tr3Clean_net_25_26_44.2.2) hNoKyber3
  exact noCol_prekey_start_shift_noOrd hc hreal hKwf hex.1 hcompat hEc6 ws_bobBk_6
    (stepsClean_of_bool (by decide)) (stepsNetSafe_of_noNetBool rfl) rfl hhead6 hAlign6 hnotAct6
    hexClean6 hNoRead6 shiftTermOk_x81Clean parse_wire81
    (by rw [runTrace_ss6WsClean hp0]; exact x81Clean_mem_preKeyReps_ws_real hfit0 hSpqr0 hex0_3.1)
    (fun i hi => by rw [runTrace_ss6WsClean hp0]; exact noPostPqSt_tr6WsClean i hi)
    (by rw [x81Clean_msg]; exact parse_m1Clean 64) (macLenOk_computeMac _ _ _ _)
    (by rw [runTrace_ss6WsClean hp0]; exact shiftTermOk_newTerms_ws6 hp0 parse_wire81)
    (by rw [runTrace_ss6WsClean hp0]; exact dhFlipKeysOk_newTerms_ws6 hp0 parse_wire81)
    shiftTermOk_sends_ws6 dhFlipKeysOk_sends_ws6
    (fun ls hls => by rw [runTrace_ss6WsClean hp0] at hls; exact shiftTermOk_storedStates_ws6 hp0 ls hls)
    (fun ls hls => by rw [runTrace_ss6WsClean hp0] at hls; exact dhFlipKeysOk_storedStates_ws6 hp0 ls hls)
    shiftTermOk_pts_ws6 dhFlipKeysOk_pts_ws6
    (by rw [runTrace_ss6WsClean hp0]; exact not_bobStartCollides_clean6_ws_real hfit0 hSpqr0 hex0_3.1 parse_wire81)
    (by rw [runTrace_ss6WsClean hp0]; exact extraLeavesDisjoint_ev6_ws_real hfit0 hSpqr0 hex0_3.1 parse_wire81)
    (by rw [runTrace_ss6WsClean hp0]; exact dhKeysDisjoint_ev6_ws_real hfit0 hSpqr0 hex0_3.1 parse_wire81)

end Symbolic.BugInjection.Disproofs.Impl.WeakState.Nodes

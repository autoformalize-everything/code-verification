/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Framework.KeygenShape
public import BugInjection.Mutants.Synthetic.Bug06.Witness
public import BugInjection.Proofs.Binary.PromotedPrekeyHeaders.Files
import BugInjection.Proofs.Binary.NodesSkrClean3Kit
import BugInjection.Proofs.Binary.NodesSpecKit
import BugInjection.Proofs.Spec.Common443.CompI0Laws
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendLift
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import BugInjection.Proofs.Spec.SyntheticPromotedPrekeyHeaders.PphRealClean
import BugInjection.Proofs.Spec.SyntheticPromotedPrekeyHeaders.PphSendNoCollision

/-!
Machine-free directory-opaque `keygen` specification premise (`spec_half_keygen`, `(S)`) and coin
freshness (`coinsFresh_keygen`) of the direct-ELF `SignalSessionSecure` disproof for the
`PromotedPrekeyHeadersCli` witness `traceKg` under `synthetic-promoted-prekey-headers`. The
companion direct-ELF implementation half lives in `NodesPlaced`.
-/

public section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Disproofs.Impl.PromotedPrekeyHeaders.Nodes

open scoped LibsignalBinary.Proofs.Common.RflKernel
open scoped DY.Libsignal.Composed
open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (filesOf)
open DY.Libsignal.HwEvents (RunEvent)
open DY.Libsignal.PQXDH.Refinement (PreKeyFields parsePreKeyWire wirePrekeyTag)
open DY.Libsignal.Composed.Refinement.Keygen
  (CoinsFreshKeygen NextEventCollidesKeygen activeBobBaseKeyKg keygenIkSec keygenLrKyberSeed)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.Synthetic.Witnesses.PromotedPrekeyHeadersCli
  (keygenSetup setup traceKg)
open Symbolic.BugInjection.Disproofs.Impl.PromotedPrekeyHeaders.Files (pphKgFilesA pphKgFilesB)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval (interp_x25519Pub_real)
open Symbolic.BugInjection.Proofs.SyntheticPromotedPrekeyHeaders
  (ev4Pph ev4PphFast ev4Pph_input_eq_fast not_explains_promoEvents_real p_mut p_mut_idKey_ne_alice
   pphRealPins_of_fits pphTrace_eq prefixTerms_memoInjGt7Excl_ev0_ev1_real)
open Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay hiding setup
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendLift
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftExplain (checkBobBaseKeyConsistent)
open BugInjection.Proofs.Binary.NodesSpecKit
open BugInjection.Proofs.Binary.NodesSkrClean3Kit

private def ev0Kg : RunEvent := getRunEv traceKg 0
private def ev1Kg : RunEvent := getRunEv traceKg 1
private def ev2Kg : RunEvent := getRunEv traceKg 2
private def ev3Kg : RunEvent := getRunEv traceKg 3
private def ev4Kg : RunEvent := getRunEv traceKg 4

private theorem traceKg_eq :
    traceKg = [.run ev0Kg, .run ev1Kg, .run ev2Kg, .run ev3Kg, .run ev4Kg] := rfl

set_option maxRecDepth 200000 in
/-- Dual-list coin freshness for `PromotedPrekeyHeadersCli.keygenSetup` and `traceKg`. -/
theorem coinsFresh_keygen : CoinsFreshKeygen keygenSetup traceKg := by decide +kernel

set_option maxRecDepth 400000 in
private theorem pph_compat :
    checkKeygenCompatLegacy keygenSetup setup (filesOf pphKgFilesA) (filesOf pphKgFilesB) = true := by
  rfl_kernel

private def ev0FastEv : RunEvent := { ev0 with input := ev0InFast, coins := ev0CoinsLit }
private def ev1FastEv : RunEvent := { ev1 with exit := some (0, c1Fast) }
private def ev2FastEv : RunEvent := { ev2 with exit := some (0, c2Fast) }
private def ev3FastEv : RunEvent := { ev3 with input := c2Fast }
private def ev4PphFastEv : RunEvent := { ev4Pph with input := ev4PphFast }

private theorem pph_events_compat_full_fast :
    checkEventsCompat keygenSetup setup
      [.run ev0Kg, .run ev1Kg, .run ev2Kg, .run ev3Kg, .run ev4Kg]
      [.run ev0FastEv, .run ev1FastEv, .run ev2FastEv, .run ev3FastEv, .run ev4PphFastEv] = true := by
  rfl_kernel

private theorem pph_events_compat_full :
    checkEventsCompat keygenSetup setup
      [.run ev0Kg, .run ev1Kg, .run ev2Kg, .run ev3Kg, .run ev4Kg]
      [.run ev0, .run ev1, .run ev2, .run ev3, .run ev4Pph] = true := by
  have h0 : ev0 = ev0FastEv := by unfold ev0FastEv; rw [← ev0_input_eq_fast, ← ev0_coins_eq_lit]
  have h1 : ev1 = ev1FastEv := by unfold ev1FastEv; rw [← ev1_exit_eq_fast]
  have h2 : ev2 = ev2FastEv := by unfold ev2FastEv; rw [← ev2_exit_eq_fast]
  have h3 : ev3 = ev3FastEv := by unfold ev3FastEv; rw [← ev3_input_eq_fast]
  have h4 : ev4Pph = ev4PphFastEv := by unfold ev4PphFastEv; rw [← ev4Pph_input_eq_fast]
  rw [h0, h1, h2, h3, h4]; exact pph_events_compat_full_fast

private theorem pph_fresh3 :
    checkPreKeyFresh keygenSetup [.run ev0Kg, .run ev1Kg, .run ev2Kg] ev3Kg.input c2Fast = true := by
  rfl_kernel

private theorem pph_bobBk_3 :
    checkBobBaseKeyConsistent keygenSetup [.run ev0Kg, .run ev1Kg, .run ev2Kg] = true := by
  rfl_kernel

private theorem ev4Kg_inp_cons : ev4Kg.input = wirePrekeyTag :: ev4Kg.input.tail := by rfl_kernel
private theorem parse_ev4Kg_isSome : (parsePreKeyWire (wirePrekeyTag :: ev4Kg.input.tail)).isSome = true := by
  rfl_kernel
private def p_mutKg : PreKeyFields :=
  (parsePreKeyWire (wirePrekeyTag :: ev4Kg.input.tail)).get parse_ev4Kg_isSome
private theorem parse_ev4Kg_cons : parsePreKeyWire (wirePrekeyTag :: ev4Kg.input.tail) = some p_mutKg :=
  (Option.some_get parse_ev4Kg_isSome).symm
private theorem p_mutKg_idKey_eq : p_mutKg.identityKey.take 33 = p_mut.identityKey.take 33 := by rfl_kernel
private theorem pph_act_4_bool :
    (activeBobBaseKeyKg keygenSetup [.run ev0Kg, .run ev1Kg, .run ev2Kg, .run ev3Kg] ==
      some (p_mutKg.baseKey.take 33)) = true := by rfl_kernel
private theorem p_mutKg_ver : p_mutKg.version = 4 := by rfl_kernel

private theorem ev2Kg_inp_eq : ev2Kg.input = ev2.input := by decide +kernel
private theorem ev2Kg_len32 : ev2Kg.input.length ≠ 32 := by decide +kernel
private theorem ev2Kg_len64 : ev2Kg.input.length ≠ 64 := by decide +kernel

private theorem fitsPins_of_pphRealPins {interp : CryptoProofLib.Refinement.ExternInterpretation}
    {r : DY.Libsignal.Composed.Refinement.ProtocolSetup}
    (hp : Symbolic.BugInjection.Proofs.SyntheticPromotedPrekeyHeaders.PphRealPins interp r) :
    FitsPins r :=
  { hwf := hp.hwf, ha := hp.ha, hb := hp.hb, hopk := hp.hopk,
    hregA := hp.hregA, hregB := hp.hregB, hspkId := hp.hspkId, hkpkId := hp.hkpkId,
    hsec0 := hp.hsec0, hsec1 := hp.hsec1, hsec2 := hp.hsec2,
    hsec3 := hp.hsec3, hsec4 := hp.hsec4, hsec5 := hp.hsec5,
    hspkSig := hp.hspkSig, hpqpkPub := hp.hpqpkPub, hpqpkSig := hp.hpqpkSig,
    hkyberSec := hp.hkyberSec,
    hkyberOk := Symbolic.BugInjection.Proofs.Common443.CompI0Laws.compI0_kyberCorrectOn r
      Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.setup.kyberCts }

/-! ## `spec_half_keygen` -/

/-- `PromotedPrekeyHeadersCli.traceKg` admits no valid symbolic explanation or collision excuse
under `cliCompShapeKeygen` for any ELF image `elf`, interpretation, and record state permitted by
`KeygenFitsPinned keygenSetup (filesOf pphKgFilesA) (filesOf pphKgFilesB) elf`. -/
theorem spec_half_keygen (elf : ElfImage) :
    (cliCompShapeKeygen elf).SpecHalf
      (KeygenFitsPinned keygenSetup (filesOf pphKgFilesA) (filesOf pphKgFilesB) elf)
      traceKg := by
  refine specHalfKeygen_of_compat_and_noCol (keygenCompatLegacy_of_check pph_compat)
    (by rw [traceKg_eq, pphTrace_eq]; exact pph_events_compat_full)
    (fun _ _ _ hfit0 _ _ _ _ hex0 => not_explains_promoEvents_real hfit0 hex0)
    fun interp {_} kb hKwf hc hreal hcompat _ => ?_
  have hfit0 := cliSetupMatchesRealPinned_of_keygen hc hreal hcompat
  have hp0 := fitsPins_of_pphRealPins (pphRealPins_of_fits hfit0)
  have hEc3 : checkEventsCompat keygenSetup setup
      [.run ev0Kg, .run ev1Kg, .run ev2Kg] [.run ev0, .run ev1, .run ev2] = true :=
    checkEventsCompat_prefix_noClear (ys := [.run ev3Kg, .run ev4Kg])
      (ys0 := [.run ev3, .run ev4Pph]) rfl rfl pph_events_compat_full
  have hEc2 : checkEventsCompat keygenSetup setup [.run ev0Kg, .run ev1Kg] [.run ev0, .run ev1] = true :=
    checkEventsCompat_prefix_noClear (ys := [.run ev2Kg]) (ys0 := [.run ev2]) rfl rfl hEc3
  rw [traceKg_eq]
  -- Call 0 (`ev0Kg`, `.init`)
  refine noCollisionFromKg_init rfl ?_
  -- Call 1 (`ev1Kg`, `.send` `"first"`, 5B, zero prior send/recv)
  refine noCollisionFromKg_run (fun g ss vis hex =>
    not_nextEventCollidesKeygen_send_lt32_of_noPriorSendRecv hc hreal hKwf rfl (Or.inl rfl)
      (evs₁Kg := [.run ev0Kg]) (ev := ev1Kg) (by decide) rfl (by decide) hex) ?_
  -- Call 2 (`ev2Kg`, `.send` `"second"`, 6B)
  refine noCollisionFromKg_send_of_legacy hc hreal hcompat hEc2 rfl ev2Kg_len32 ev2Kg_len64
    (fun _ _ _ _ _ _ hfit' _ hex0 hσ =>
      not_memoCollisionOn_send_of_prefixLenNe (n := 6)
        (by rw [hσ, ev2Kg_inp_eq, ev2_input_len])
        (fun t ht x hx hinj hnot => by
          have := prefixTerms_memoInjGt7Excl_ev0_ev1_real hfit'.1.2.1 hfit'.1.2.2 hfit'.1.1.1
            hex0 t ht x hx hinj hnot
          omega)) ?_
  -- Call 3 (`ev3Kg`, fresh PreKey `c2`, `bobStart`)
  refine noCollisionFromKg_run (fun _ _ _ hex => by
    obtain ⟨hhead3, _, hAlign3, hnotAct3⟩ :=
      preKeyFresh_of_check (ev3_input_eq_fast ▸ parsePreKeyWire_ev3) pph_fresh3
    exact noCol_c2_bobStart_skr hc hreal hKwf hcompat rfl rfl hp0 hEc3 pph_bobBk_3 rfl hhead3 hAlign3 hnotAct3 hex) ?_
  -- Call 4 (`ev4Kg`, forged outer `identityKey` on promoted PreKey `p_mutKg`)
  refine noCollisionFromKg_run (fun g ss vis _ hcol => ?_) noCollisionFromKg_nil
  unfold NextEventCollidesKeygen at hcol
  have hcmd4 : ev4Kg.cmd = .recv ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩ := rfl
  rw [hcmd4, ev4Kg_inp_cons] at hcol
  rcases hcol.2 with ⟨htag, _⟩ | ⟨p, hp_parse, hcases⟩
  · exact absurd htag (by decide)
  · have hp_eq : p = p_mutKg := Option.some.inj (hp_parse.symm.trans parse_ev4Kg_cons); subst hp_eq
    rcases hcases with ⟨_, _, hid_eq, _⟩ | ⟨hNotAct, _⟩
    · have hikA_pub :
          DY.Libsignal.Composed.Refinement.pubBytes interp (keygenIkSec keygenSetup.coinsA) =
            Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.x25519PubBytesFast setup.aliceId := by
        rw [hcompat.2.2.2.2.2.2.2.2.1,
            ← patchInterpForKeygen_pubBytes (w := setup) (seedB := keygenLrKyberSeed keygenSetup.coinsB)]
        exact interp_x25519Pub_real
          (patchInterpForKeygen_realPrimsMatch (w := setup) (seedB := keygenLrKyberSeed keygenSetup.coinsB) hreal)
          (by decide)
      rw [p_mutKg_idKey_eq, hikA_pub] at hid_eq
      exact p_mut_idKey_ne_alice hid_eq
    · exact hNotAct ⟨beq_iff_eq.mp pph_act_4_bool, p_mutKg_ver⟩

end Symbolic.BugInjection.Disproofs.Impl.PromotedPrekeyHeaders.Nodes

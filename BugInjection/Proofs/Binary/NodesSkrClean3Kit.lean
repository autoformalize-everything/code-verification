/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Binary.NodesSpecKit
public import BugInjection.Proofs.Binary.SkippedKeyReplay.NodesHelper
public import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealStep2

/-!
Shared Call-3 fresh PreKey `c2` `bobStart` non-collision helper for `SkippedKeyReplay`,
`WeakState`, and `PromotedPrekeyHeaders`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Binary.NodesSkrClean3Kit

open scoped DY.Libsignal.Composed
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (Address Inputs Outcome)
open DY.Libsignal.HwEvents (RunEvent)
open DY.Libsignal.PQXDH.Refinement (PreKeyFields)
open DY.Libsignal.Composed.Refinement (Ghost Step VisEntry)
open DY.Libsignal.Composed.Refinement.Keygen
  (ActiveBobBaseKeyMatchesKg CliEventKg ExplainsKeygen ExternContractsHoldKeygen KeygenBoot
   KeygenSetup KeygenSetupWF NextEventCollidesKeygen RealPrimsMatchKg activeBobBaseKeyKg
   realOpaqueSem)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open Symbolic.BugInjection (PQXDHSpqrSetup)
open Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay hiding setup
open Symbolic.BugInjection.Disproofs.Impl.SkippedKeyReplay.NodesHelper
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ForwardProj
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftExplain
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoCol
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftSafe
open BugInjection.Proofs.Binary.NodesSpecKit

/-- Discharges Call-3 fresh PreKey `c2` `bobStart` non-collision on the shared
`SyntheticSkippedKeyReplay` 3-call clean prefix (`SkippedKeyReplay`, `WeakState`,
`PromotedPrekeyHeaders`). -/
theorem noCol_c2_bobStart_skr {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {kb : KeygenBoot Rel ks} {evs3Kg : List CliEventKg} {ev3Kg : RunEvent}
    {peer : Address} {pKg : PreKeyFields} {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (hc : ExternContractsHoldKeygen interp) (hreal : RealPrimsMatchKg interp)
    (hKwf : KeygenSetupWF ks) (hcompat : KeygenCompatLegacy ks w kb.rawDirA kb.rawDirB)
    (hwOpk : w.withOpk = false)
    (hks : ks = Symbolic.BugInjection.Synthetic.Witnesses.SkippedKeyReplayCli.keygenSetup)
    (hp0 : FitsPins (patchedRec interp w ks))
    (hEc3 : checkEventsCompat ks w evs3Kg [.run ev0, .run ev1, .run ev2] = true)
    (hBob3 : checkBobBaseKeyConsistent ks evs3Kg = true)
    (hcmd : ev3Kg.cmd = .recv peer)
    (hhead : ev3Kg.input.head? ≠ some wireWhisperTag)
    (hAlign : PreKeyAligned ev3Kg.input pKg p_c2)
    (hnotAct : ¬ ActiveBobBaseKeyMatchesKg (activeBobBaseKeyKg ks evs3Kg) pKg)
    (hex : ExplainsKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks kb
      (realOpaqueSem interp) g ss vis evs3Kg) :
    ¬ NextEventCollidesKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks kb
        (realOpaqueSem interp) g ss vis evs3Kg ev3Kg := by
  subst hks
  have hfit0 := cliSetupMatchesRealPinned_of_keygen hc hreal hcompat
  have hc0 := hfit0.1.2.1; have hReal0 := hfit0.1.2.2
  have hSpqr0 := realSpqrMatch_bridgeSem interp
    Symbolic.BugInjection.Synthetic.Witnesses.SkippedKeyReplayCli.keygenSetup
  obtain ⟨_, hp_proj3⟩ := explainsKeygen_to_legacy hc hreal hcompat hEc3 hex
  obtain ⟨hexClean3, hrep0_3⟩ := explains_clean_ev012_real hc0 hReal0 hSpqr0 hp0 hp_proj3.hExp0
  exact noCol_prekey_start_shift_noOrd hc hreal hKwf hex.1 hcompat hEc3 hBob3
    (stepsClean_of_bool (ss := ss3Clean 64 64) (by decide))
    (stepsNetSafe_of_noNetBool (ss := ss3Clean 64 64) rfl)
    hcmd hhead hAlign hnotAct hexClean3
    (not_readCollisionKeygen_of_no_recv_steps (noRecvSteps_of_bool rfl))
    ⟨shiftTermOk_ek, shiftTermOk_ct, shiftTermOk_m2⟩ parsePreKeyWire_ev3 hrep0_3
    (fun i hi => by rw [runTrace_ss3Clean hp0]; exact noPostPqSt_tr3Clean i (by rwa [hwOpk] at hi))
    (parse_m2Clean 64 64) (macLenOk_computeMac _ _ _ _)
    (by rw [honestSaltsOf_ss3Clean hp0]; exact shiftTermOk_newTerms_ev3 hp0)
    (by rw [honestSaltsOf_ss3Clean hp0]; exact dhFlipKeysOk5_newTerms_ev3 hp0)
    (by rw [sendTerms_vis3Clean]; exact shiftTermOk_sends_clean)
    (by rw [sendTerms_vis3Clean]; exact dhFlipKeysOk5_sends_clean)
    (fun ls hls => by
      rw [runTrace_ss3Clean hp0, storedStates_eq_of_parties hp0.ha hp0.hb hp0.hopk,
          storedStates_tr3Clean_eq] at hls
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
      exact shiftTermOk_proxyRoots_all
        (by rcases hls with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))))
    (fun ls hls => by
      rw [runTrace_ss3Clean hp0, storedStates_eq_of_parties hp0.ha hp0.hb hp0.hopk,
          storedStates_tr3Clean_eq] at hls
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
      exact dhFlipKeysOk5_proxyRoots_a hls)
    (by rw [plaintextTerms_vis3Clean]; exact shiftTermOk_pts_clean)
    (by rw [plaintextTerms_vis3Clean]; exact dhFlipKeysOk5_pts_clean)
    (not_bobSessionStartCollides_c2_real hc0 hReal0 hSpqr0 hp0 hp_proj3.hExp0.1)
    (by rw [runTrace_ss3Clean hp0, honestSaltsOf_ss3Clean hp0, hwOpk]
        exact extraLeavesDisjoint_ev3_real hc0 hReal0 hSpqr0 hp0 hp_proj3.hExp0.1)
    (by rw [runTrace_ss3Clean hp0, honestSaltsOf_ss3Clean hp0, hwOpk]
        exact dhKeysDisjoint_ev3_real hc0 hReal0 hSpqr0 hp0 hp_proj3.hExp0.1)

end BugInjection.Proofs.Binary.NodesSkrClean3Kit

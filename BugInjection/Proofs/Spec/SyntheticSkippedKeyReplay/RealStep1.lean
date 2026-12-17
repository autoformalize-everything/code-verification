/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.Step1Ev2

/-!
# Real-Primitive Prefix Plaintext Collision Refutation (`ev1` and `ev2`) for `SkippedKeyReplayCli`

Generalizes `not_nextEventCollides_ev1` (`"first"`, 5 bytes) and `not_nextEventCollides_ev2`
(`"second"`, 6 bytes) from `compI0` to any `interp : ExternInterpretation` satisfying
`ExternContractsHoldCli interp` and `RealPrimsMatch interp`, delegating to
`BugInjection.Proofs.Spec.Common.SendStepShared`.
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay

open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.Composed.Refinement
  (Explains Ghost OpaqueSymbolSemantics ProtocolSetup ProtocolSetupWF Step VisEntry
   prefixTerms runTrace)
open DY.Libsignal.Composed.Refinement.Cli
  (ExternContractsHoldCli NextEventCollides RealPrimsMatch)
open Symbolic.BugInjection.Proofs.Common.SendStepShared
  (MemoInjSubterm not_nextEventCollides_send_of_memoLen_excl
   prefixTerms_memoInjGt_ev0 prefixTerms_memoInjSubterm_ev0_ev1)

@[expose] public section

def MemoInjNe6At (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (t : DY.Bytes) : Prop :=
  MemoInjSubterm (fun _ n => n ≠ 6) interp S g t

theorem not_nextEventCollides_ev1_real
    {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    {ss : List Step} {vis : List VisEntry}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hwf : ProtocolSetupWF r)
    (hex : Explains interp r S g ss vis [.run ev0]) :
    ¬ NextEventCollides interp r S g ss vis [.run ev0] ev1 :=
  not_nextEventCollides_send_of_memoLen_excl
    (addr := ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩)
    rfl ev1_input_len hex fun t ht x hx hinj _ => by
      have hgt := prefixTerms_memoInjGt_ev0 hc.1 hReal (k := 7) (by decide) hwf
        (addr₀ := ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩) (pth₀ := "bundle")
        rfl no_runRejected_ev0 ev0_input_getElem4_ne_one hex t ht x hx hinj
      omega

theorem prefixTerms_memoInjNe6At_ev0_ev1
    {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    {ss : List Step} {vis : List VisEntry}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hwf : ProtocolSetupWF r)
    (hex : Explains interp r S g ss vis [.run ev0, .run ev1]) :
    ∀ t ∈ prefixTerms r (runTrace r ss) vis, MemoInjNe6At interp S g t :=
  prefixTerms_memoInjSubterm_ev0_ev1 (Q := fun _ _ n => n ≠ 6)
    hc.1 hReal (k := 7) (by decide) hwf
    (addr₀ := ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩) (pth₀ := "bundle")
    rfl no_runRejected_ev0 ev0_input_getElem4_ne_one
    (addr₁ := ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩)
    rfl no_runRejected_ev1 runWrapped_ev1_fast
    (fun _ _ h => by omega) (fun _ => by decide)
    (fun _ _ h => by omega) (fun _ => by decide)
    (fun _ _ hσ => by rw [hσ, ev1_input_len]; decide)
    hex

theorem not_nextEventCollides_ev2_real
    {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    {ss : List Step} {vis : List VisEntry}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hwf : ProtocolSetupWF r)
    (hex : Explains interp r S g ss vis [.run ev0, .run ev1]) :
    ¬ NextEventCollides interp r S g ss vis [.run ev0, .run ev1] ev2 :=
  not_nextEventCollides_send_of_memoLen_excl
    (addr := ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩)
    rfl ev2_input_len hex fun t ht x hx hinj _ =>
      prefixTerms_memoInjNe6At_ev0_ev1 hc hReal hwf hex t ht x hx hinj

end
end Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay

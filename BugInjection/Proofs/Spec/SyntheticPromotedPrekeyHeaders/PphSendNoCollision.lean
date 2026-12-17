/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.Step1Ev2
public import BugInjection.Proofs.Spec.Common.RealPrimsMemoInjGt
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealStep1

/-!
# Call-0, Call-1, and Call-2 Collision Discharge for `PromotedPrekeyHeadersCli`

Discharges `¬ NextEventCollides` at `ev0` (`.init`), `ev1` (`"first"`, 5-byte `.send`),
and `ev2` (`"second"`, 6-byte `.send`) under arbitrary `(interp, S)` satisfying
`ExternContractsHoldCli interp` and `RealPrimsMatch interp`, delegating to
`BugInjection.Proofs.Spec.Common.SendStepShared`.
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticPromotedPrekeyHeaders

open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.Composed.Refinement
  (Explains Ghost OpaqueSymbolSemantics ProtocolSetup ProtocolSetupWF Step VisEntry
   plaintextTerms prefixTerms runTrace)
open DY.Libsignal.Composed.Refinement.Cli
  (ExternContractsHoldCli NextEventCollides RealPrimsMatch)
open Symbolic.BugInjection.Proofs.Common.SendStepShared
  (MemoInjSubterm prefixTerms_memoInjSubterm_ev0_ev1)
open Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay

@[expose] public section

/-- Split 0 (`ev0`, `.init`): `NextEventCollides` on `.init` is `False`. -/
theorem not_nextEventCollides_ev0_real
    {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    {ss : List Step} {vis : List VisEntry} :
    ¬ NextEventCollides interp r S g ss vis [] ev0 := by
  intro hcol
  have hcmd : ev0.cmd = .init ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩ "bundle" := rfl
  unfold NextEventCollides at hcol
  rw [hcmd] at hcol
  exact hcol

/-- Every `assumedInjective` memo entry of `t` whose subterm is not in `excl` has byte length `> 7`. -/
def MemoInjGt7Excl (interp : ExternInterpretation) (excl : List DY.Bytes)
    (S : OpaqueSymbolSemantics) (g : Ghost) (t : DY.Bytes) : Prop :=
  MemoInjSubterm (fun u n => u ∉ excl → 7 < n) interp S g t

/-- Split 1 (`ev1`, `"first"`, 5B `.send`): delegated to `SyntheticSkippedKeyReplay`. -/
theorem not_nextEventCollides_ev1_real
    {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    {ss : List Step} {vis : List VisEntry}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hwf : ProtocolSetupWF r)
    (hex : Explains interp r S g ss vis [.run ev0]) :
    ¬ NextEventCollides interp r S g ss vis [.run ev0] ev1 :=
  Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.not_nextEventCollides_ev1_real
    hc hReal hwf hex

/-- Every `prefixTerms` term after `[.run ev0, .run ev1]` satisfies
`MemoInjGt7Excl interp (plaintextTerms vis) S g`. -/
theorem prefixTerms_memoInjGt7Excl_ev0_ev1_real
    {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    {ss : List Step} {vis : List VisEntry}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hwf : ProtocolSetupWF r)
    (hex : Explains interp r S g ss vis [.run ev0, .run ev1]) :
    ∀ t ∈ prefixTerms r (runTrace r ss) vis,
      MemoInjGt7Excl interp (plaintextTerms vis) S g t :=
  prefixTerms_memoInjSubterm_ev0_ev1
    (Q := fun vis u n => u ∉ plaintextTerms vis → 7 < n)
    hc.1 hReal (k := 7) (by decide) hwf
    (addr₀ := ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩) (pth₀ := "bundle")
    rfl no_runRejected_ev0 ev0_input_getElem4_ne_one
    (addr₁ := ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩)
    rfl no_runRejected_ev1 runWrapped_ev1_fast
    (fun _ _ h _ => h) (fun _ _ => by decide)
    (fun _ _ h _ => by omega) (fun _ _ => by decide)
    (fun _ hm _ hnot => False.elim <| hnot <|
      List.mem_flatMap.mpr ⟨_, List.mem_filter.mpr ⟨hm, rfl⟩, List.mem_singleton.mpr rfl⟩)
    hex

/-- Split 2 (`ev2`, `"second"`, 6B `.send`): delegated to `SyntheticSkippedKeyReplay`. -/
theorem not_nextEventCollides_ev2_real
    {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    {ss : List Step} {vis : List VisEntry}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hwf : ProtocolSetupWF r)
    (hex : Explains interp r S g ss vis [.run ev0, .run ev1]) :
    ¬ NextEventCollides interp r S g ss vis [.run ev0, .run ev1] ev2 :=
  Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.not_nextEventCollides_ev2_real
    hc hReal hwf hex

end

end Symbolic.BugInjection.Proofs.SyntheticPromotedPrekeyHeaders

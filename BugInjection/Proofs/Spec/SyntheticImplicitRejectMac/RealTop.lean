/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Proofs.Spec.Common.CoinsFresh
public import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf
public import BugInjection.Proofs.Spec.SyntheticImplicitRejectMac.Defs
import BugInjection.Proofs.Spec.SyntheticVerifyMacSkip.RealDisproof

/-!
# Real-Primitive Spec-Half (`SpecHalf`) Disproof for `ImplicitRejectMacCli` (`implicit-reject-mac`)

Proves `cliCompShapeRealSpec.SpecHalf` (`RealSpqrMatch S`), satisfiability
`cliSetupMatchesRealPinned_satisfiable`, coin freshness `coinsFresh_realPinned_implicitRejectMacCli`,
and `not_signalSessionSecureReal_of_implHalf` for `Witnesses.ImplicitRejectMacCli` against
`SignalSessionSecureLegacy` (`C1 + C2`), delegating the bad-MAC 3-call real-primitives proof to
`SyntheticVerifyMacSkip.RealDisproof.spec_half_real_badMac`.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticImplicitRejectMac.RealTop

open DY.Libsignal.Composed.Refinement.Cli (CoinsFresh)
open Symbolic.BugInjection
  (cliCompShapeReal cliCompShapeRealSpec not_signalSessionSecureReal_of_realSpec_witness)
open Symbolic.BugInjection.Synthetic
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (CliSetupMatchesRealPinned)
open Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec (SameSetupAsHB)
open Symbolic.BugInjection.Proofs.SyntheticImplicitRejectMac.Defs
  (cliEventsIR_eq msg38IrFast msg38_ir msg38_ir_eq_fast msg38_ir_props zeros8)
open Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof
  (sameSetupAsHB_vms spec_half_real_badMac)

private theorem sameSetupAsHB_ir : SameSetupAsHB Witnesses.ImplicitRejectMacCli.setup :=
  sameSetupAsHB_vms

theorem cliSetupMatchesRealPinned_satisfiable :
    ∃ iw r, CliSetupMatchesRealPinned Witnesses.ImplicitRejectMacCli.setup iw r :=
  Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf.cliSetupMatchesRealPinned_satisfiable
    Witnesses.ImplicitRejectMacCli.setup (by decide +kernel)

theorem coinsFresh_realPinned_implicitRejectMacCli :
    ∀ iw r, CliSetupMatchesRealPinned Witnesses.ImplicitRejectMacCli.setup iw r →
      CoinsFresh r Witnesses.ImplicitRejectMacCli.trace :=
  fun _ _ hf =>
    Symbolic.BugInjection.Proofs.Common.CoinsFresh.coinsFresh_of_compFits hf.1.1 (by decide +kernel)

attribute [local irreducible] Symbolic.BugInjection.hexBytes in
/-- Real-primitive spec-half disproof (`cliCompShapeRealSpec.SpecHalf`, carrying `RealSpqrMatch S`)
on `ImplicitRejectMacCli` at `CliSetupMatchesRealPinned`. -/
theorem spec_half_real_pinned :
    cliCompShapeRealSpec.SpecHalf
      (CliSetupMatchesRealPinned Witnesses.ImplicitRejectMacCli.setup)
      Witnesses.ImplicitRejectMacCli.trace := by
  rw [← cliEventsIR_eq]
  exact spec_half_real_badMac (badMac := zeros8) sameSetupAsHB_ir msg38_ir_eq_fast
    msg38_ir_props.1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- Refutes `SignalSessionSecureLegacy bytes` from a real-primitive direct-ELF `ImplHalf` on
`ImplicitRejectMacCli`. -/
theorem not_signalSessionSecureReal_of_implHalf {bytes : List (BitVec 8)}
    (hi : ∀ (elf : Arm64.Process.ElfImage) (addrs : CryptoVerification.SignalSession.CliElfAddrs),
      Arm64.Process.ElfImage.parse bytes = .ok elf →
      CryptoVerification.SignalSession.resolveCliElfAddrs bytes elf = .ok addrs →
      (cliCompShapeReal addrs).ImplHalf
        (CliSetupMatchesRealPinned Witnesses.ImplicitRejectMacCli.setup) elf
        Witnesses.ImplicitRejectMacCli.trace) :
    ¬ DY.Libsignal.Composed.Security.SignalSessionSecureLegacy bytes :=
  not_signalSessionSecureReal_of_realSpec_witness spec_half_real_pinned hi
    coinsFresh_realPinned_implicitRejectMacCli

end Symbolic.BugInjection.Proofs.SyntheticImplicitRejectMac.RealTop

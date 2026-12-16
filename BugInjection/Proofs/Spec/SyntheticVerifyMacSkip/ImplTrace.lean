/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Proofs.Spec.SyntheticVerifyMacSkip.Defs
public import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.ImplTrace
import BugInjection.Proofs.Spec.Common.ImplTraceRealKit

/-!
# Direct-ELF 3-Call CLI Implementation Inputs, Outputs, and Call-2 Bridges for `VerifyMacSkipCli`

Defines the three CLI call inputs and outcomes (`vmsInp0`, `vmsInp1`, `vmsInp2` → `vmsOut0`,
`vmsOut1`, `vmsOut2`) and Call-2 `PqFromHonest` / `runEventOf` bridges for carrier trace
`cliEventsVMS` (`plaintext = "hello bob"`).
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.ImplTrace

open CryptoVerification.SignalSession (Inputs Outcome)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement (PqFromHonest parsePreKeyWire sentBody)
open DY.Libsignal.Composed.Refinement.Cli (runEventOf runInput)
open Symbolic.BugInjection.Synthetic
open Symbolic.BugInjection.Proofs.Common.ImplTraceRealKit
  (pqFromHonest_of_pqRatchetMatches pqRatchetMatches)
open Symbolic.BugInjection.Proofs.Common443.CompSmallSubgroupTrace (sentWireBytes)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge (evRecv)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace
  (acceptMsg40_eq_ssC2Out rngMsg39_eq_ssC2Coins ssC2Coins ssC2Out ssCall2 ssInp0 ssInp1 ssInp2
   ssOut0 ssOut1 ssOut2)
open Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.Defs
  (evRecvVMS msg38VmsFast msg38_vms_eq_fast)

def vmsC2Msg : HwBytes := msg38VmsFast

def vmsInp0 : Inputs := ssInp0 Witnesses.VerifyMacSkipCli.setup
def vmsInp1 (files0 : List (String × HwBytes)) : Inputs := ssInp1 files0
def vmsInp2 : Inputs := ssInp2 Witnesses.VerifyMacSkipCli.setup vmsC2Msg ssC2Coins

def vmsOut0 (files0 : List (String × HwBytes)) : Outcome := ssOut0 files0
def vmsOut1 (files1 : List (String × HwBytes)) : Outcome := ssOut1 files1
def vmsOut2 (files2 : List (String × HwBytes)) : Outcome := ssOut2 ssC2Out files2

theorem vms_pqFromHonest :
    ∀ q, parsePreKeyWire vmsC2Msg = some q →
      PqFromHonest (sentBody sentWireBytes).toList q.message :=
  pqFromHonest_of_pqRatchetMatches (by decide +kernel : pqRatchetMatches vmsC2Msg = true)

attribute [local irreducible] Symbolic.BugInjection.hexBytes in
theorem vms_ev2_eq :
    runEventOf (ssCall2 vmsC2Msg ssC2Coins) (some (0, ssC2Out)) = evRecvVMS := by
  unfold runEventOf runInput ssCall2 evRecvVMS evRecv vmsC2Msg
  rw [← msg38_vms_eq_fast, rngMsg39_eq_ssC2Coins, acceptMsg40_eq_ssC2Out]
  rfl

end Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.ImplTrace

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Proofs.Spec.SyntheticImplicitRejectMac.Defs
public import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.ImplTrace
public import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.ImplTraceElf
public import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf
meta import LibsignalBinary.Proofs.Common.RflKernel
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.PartyStates
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.ShaGuard
import BugInjection.Proofs.Spec.Common.CompHooks0Eq
import BugInjection.Proofs.Spec.Common.ImplTraceRealKit
import BugInjection.Proofs.Spec.CliExec.CompHooks0Guard
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealGuard

/-!
# Direct-ELF 3-Call CLI Implementation Trace Builder for `ImplicitRejectMacCli`

Reduces `(cliCompShapeElf addrs).ImplHalf` at `CliSetupMatchesPinned Witnesses.ImplicitRejectMacCli.setup`
on any `H : Arm64.Process.ElfImage` to three `cliRunElf H addrs` call outcomes (`irInp0`, `irInp1`,
`irInp2` → `irOut0`, `irOut1`, `irOut2`) validated by `ValidCall0Files`.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticImplicitRejectMac.ImplTrace

open CryptoGames.HKDF (bytesToKey32)
open CryptoVerification.E2E (PreKeyMessageFields wirePrekey)
open CryptoVerification.SignalSession (CliElfAddrs Inputs Outcome cliRunElf pqRecvInputs)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement (PqFromHonest parsePreKeyWire sentBody)
open DY.Libsignal.Composed.Refinement.Cli (InputsEquiv RealHooksAgreeOnInput runEventOf runInput)
open DY.Libsignal.Composed.Refinement.Cli.ElfGuard (preKeyOfBody?)
open scoped LibsignalBinary.Proofs.Common.RflKernel
open Symbolic.BugInjection (cliCompShapeElf cliCompShapeReal)
open Symbolic.BugInjection.Synthetic
open Symbolic.BugInjection.Proofs.Common.CompFitsSatisfiable (CliSetupMatchesPinned compHooks0)
open Symbolic.BugInjection.Proofs.Common.ImplTraceRealKit
  (inputsEquiv_of_eq pqFromHonest_of_pqRatchetMatches pqRatchetMatches)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf
  (CliSetupMatchesRealPinned RealPubKeysMatchTable realPubKeysMatchTable_hb
   ss_impl_half_real_pinned_of_three_calls_elf)
open Symbolic.BugInjection.Proofs.Common.CompHooks0Eq (compHooks0_eq)
open Symbolic.BugInjection.Proofs.Common443.CompSmallSubgroupTrace (bundleFast sentWireBytes)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace
  (ValidCall0Files ValidCall1Files hbInp0 rngMsg39_eq_ssC2Coins ssBundle ssC2Coins ssCall2
   ssInp0 ssInp1 ssInp2 ssOut0 ssOut1 ssOut2)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTraceElf
  (ss_impl_half_pinned_of_three_calls_elf)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.PartyStates (hbBob0)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ShaGuard
  (realHooksAgreeOnInput_hbInp0 realHooksAgreeOnInput_hbInp1)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard
  (compP0 pqRecvInputsFast pqRecvInputs_eq_fast)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealGuard
  (realHooksAgreeOnInput_of_pqRecvPrekey_none)
open Symbolic.BugInjection.Proofs.SyntheticImplicitRejectMac.Defs
  (cliEventsIR_eq evRecvIR msg38IrFast msg38_ir_eq_fast)

def irC2Msg : HwBytes := msg38IrFast

def irInp0 : Inputs := ssInp0 Witnesses.ImplicitRejectMacCli.setup
def irInp1 (files0 : List (String × HwBytes)) : Inputs := ssInp1 files0
def irInp2 : Inputs := ssInp2 Witnesses.ImplicitRejectMacCli.setup irC2Msg ssC2Coins

def irOut0 (files0 : List (String × HwBytes)) : Outcome := ssOut0 files0
def irOut1 (files1 : List (String × HwBytes)) : Outcome := ssOut1 files1
def irOut2 (files2 : List (String × HwBytes)) : Outcome := ssOut2 [] files2

private theorem irBundle_blob_eq :
    DY.Libsignal.Composed.Refinement.Cli.bundleBlob (ssBundle Witnesses.ImplicitRejectMacCli.setup) =
      bundleFast := by
  decide +kernel

private theorem ir_pqFromHonest :
    ∀ q, parsePreKeyWire irC2Msg = some q →
      PqFromHonest (sentBody sentWireBytes).toList q.message :=
  pqFromHonest_of_pqRatchetMatches (by decide +kernel)

private def irBody2 : HwBytes := irC2Msg.drop 1

private def irDummyMsg : PreKeyMessageFields where
  regId := 0
  opkId := none
  spkId := 0
  kpkId := 0
  kyberCt := List.Vector.replicate 1568 0#8
  baseKey := List.Vector.replicate 32 0#8
  idPub := List.Vector.replicate 32 0#8
  inner := []

private def irMsg2 : PreKeyMessageFields := (preKeyOfBody? irBody2).getD irDummyMsg
private def irRc2 : BitVec 256 := bytesToKey32 ssC2Coins

theorem realHooksAgreeOnInput_irInp2 : RealHooksAgreeOnInput compHooks0 irInp2 := by
  rw [← compHooks0_eq]
  have heq : InputsEquiv irInp2 (pqRecvInputs compP0 hbBob0 (wirePrekey :: irBody2) irRc2) :=
    inputsEquiv_of_eq (pqRecvInputs_eq_fast compP0 hbBob0 (wirePrekey :: irBody2) irRc2)
      ⟨by rfl_kernel, by rfl_kernel, by rfl_kernel,
       fun p => congrArg (fun fs => CryptoVerification.SignalSession.filesOf fs p)
         (by rfl_kernel : irInp2.files =
           (pqRecvInputsFast compP0 hbBob0 (wirePrekey :: irBody2) irRc2).files)⟩
  exact realHooksAgreeOnInput_of_pqRecvPrekey_none
    (st₀ := hbBob0) (body₀ := irBody2) (m₀ := irMsg2) (rc₀ := irRc2)
    (by rfl_kernel) rfl (by rfl_kernel) heq (by rfl_kernel) (by rfl_kernel)

attribute [local irreducible] Symbolic.BugInjection.hexBytes in
private theorem ir_ev2_eq :
    runEventOf (ssCall2 irC2Msg ssC2Coins) (some (0, [])) = evRecvIR := by
  unfold runEventOf runInput ssCall2 evRecvIR irC2Msg
  rw [← msg38_ir_eq_fast, rngMsg39_eq_ssC2Coins]; rfl

private theorem ir_ssInp0_eq_hbInp0 :
    ssInp0 Witnesses.ImplicitRejectMacCli.setup = hbInp0 := by rfl_kernel

/-- Direct-ELF pinned `ImplHalf` for `ImplicitRejectMacCli` from three concrete CLI runs. -/
theorem impl_half_pinned_of_three_calls_elf
    (H : Arm64.Process.ElfImage) (addrs : CliElfAddrs)
    (files0 files1 files2 : List (String × HwBytes))
    (hValid0 : ValidCall0Files files0 = true)
    (hValid1 : ValidCall1Files files1 = true)
    (hRun0 : cliRunElf H addrs irInp0 = some (irOut0 files0))
    (hRun1 : cliRunElf H addrs (irInp1 files0) = some (irOut1 files1))
    (hRun2 : cliRunElf H addrs irInp2 = some (irOut2 files2)) :
    (cliCompShapeElf addrs).ImplHalf
      (CliSetupMatchesPinned Witnesses.ImplicitRejectMacCli.setup)
      H Witnesses.ImplicitRejectMacCli.trace :=
  ss_impl_half_pinned_of_three_calls_elf
    (w := Witnesses.ImplicitRejectMacCli.setup)
    (by decide +kernel) (fun _ h => nomatch h) rfl rfl irBundle_blob_eq
    (c2Msg := irC2Msg) (c2Out := []) (ev2 := evRecvIR)
    (by decide +kernel) (by decide +kernel) ir_pqFromHonest ir_ev2_eq cliEventsIR_eq
    H addrs files0 files1 files2 hValid0 hValid1 hRun0 hRun1 hRun2
    (ir_ssInp0_eq_hbInp0 ▸ realHooksAgreeOnInput_hbInp0)
    (realHooksAgreeOnInput_hbInp1 hValid0)
    realHooksAgreeOnInput_irInp2

theorem realPubKeysMatchTable_ir :
    RealPubKeysMatchTable Witnesses.ImplicitRejectMacCli.setup :=
  realPubKeysMatchTable_hb

/-- Direct-ELF real-primitive pinned `ImplHalf` (`elfRel`, zero `RealHooksAgreeOnInput` guards)
for `ImplicitRejectMacCli` from three concrete CLI runs. -/
theorem impl_half_real_pinned_of_three_calls_elf
    (H : Arm64.Process.ElfImage) (addrs : CliElfAddrs)
    (files0 files1 files2 : List (String × HwBytes))
    (hValid0 : ValidCall0Files files0 = true)
    (hValid1 : ValidCall1Files files1 = true)
    (hRun0 : cliRunElf H addrs irInp0 = some (irOut0 files0))
    (hRun1 : cliRunElf H addrs (irInp1 files0) = some (irOut1 files1))
    (hRun2 : cliRunElf H addrs irInp2 = some (irOut2 files2)) :
    (cliCompShapeReal addrs).ImplHalf
      (CliSetupMatchesRealPinned Witnesses.ImplicitRejectMacCli.setup)
      H Witnesses.ImplicitRejectMacCli.trace :=
  ss_impl_half_real_pinned_of_three_calls_elf
    (w := Witnesses.ImplicitRejectMacCli.setup)
    (by decide +kernel) realPubKeysMatchTable_ir rfl rfl irBundle_blob_eq
    (c2Msg := irC2Msg) (c2Out := []) (ev2 := evRecvIR)
    (by decide +kernel) (by decide +kernel) ir_pqFromHonest ir_ev2_eq cliEventsIR_eq
    H addrs files0 files1 files2 hValid0 hValid1 hRun0 hRun1 hRun2

end Symbolic.BugInjection.Proofs.SyntheticImplicitRejectMac.ImplTrace

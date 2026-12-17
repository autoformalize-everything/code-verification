/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Proofs.Spec.SyntheticZeroBaseKeyPqxdh.Defs
public import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.ImplTrace
meta import LibsignalBinary.Proofs.Common.RflKernel
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.ImplTraceElf
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.PartyStates
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.ShaGuard
import BugInjection.Proofs.Spec.Common.CompHooks0Eq
import BugInjection.Proofs.Spec.Common.ImplTraceRealKit
import BugInjection.Proofs.Spec.CliExec.CompHooks0Guard
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealGuard

/-!
# Direct-ELF 3-Call CLI Implementation Trace Builder for `ZeroBaseKeyPqxdhCli`

Reduces `(cliCompShapeElf addrs).ImplHalf` at `CliSetupMatchesPinned Witnesses.ZeroBaseKeyPqxdhCli.setup`
on any `H : Arm64.Process.ElfImage` to three `cliRunElf H addrs` call outcomes (`zbkInp0`, `zbkInp1`,
`zbkInp2` → `zbkOut0`, `zbkOut1`, `zbkOut2`) validated by `ValidCall0Files`.
-/

namespace Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.ImplTrace

open CryptoGames.HKDF (bytesToKey32)
open CryptoVerification.E2E (PreKeyMessageFields wirePrekey)
open CryptoVerification.SignalSession (CliElfAddrs Inputs Outcome cliRunElf pqRecvInputs)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement (PqFromHonest parsePreKeyWire sentBody)
open DY.Libsignal.Composed.Refinement.Cli (InputsEquiv RealHooksAgreeOnInput runEventOf runInput)
open DY.Libsignal.Composed.Refinement.Cli.ElfGuard (preKeyOfBody?)
open scoped LibsignalBinary.Proofs.Common.RflKernel
open Symbolic.BugInjection (cliCompShapeElf)
open Symbolic.BugInjection.Proofs.Common.CompFitsSatisfiable (CliSetupMatchesPinned compHooks0)
open Symbolic.BugInjection.Proofs.Common.CompHooks0Eq (compHooks0_eq)
open Symbolic.BugInjection.Proofs.Common.ImplTraceRealKit
  (inputsEquiv_of_eq pqFromHonest_of_pqRatchetMatches pqRatchetMatches)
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
open Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Defs
  (cliEventsZbk_eq evRecvZbk forgedPt9 msg38ZbkFast msg38_zbk_eq_fast)

public section

set_option autoImplicit false
set_option maxRecDepth 200000

@[expose] def zbkC2Msg : HwBytes := msg38ZbkFast
@[expose] def zbkC2Out : HwBytes := forgedPt9

@[expose] def zbkInp0 : Inputs :=
  ssInp0 Symbolic.BugInjection.Synthetic.Witnesses.ZeroBaseKeyPqxdhCli.setup
@[expose] def zbkInp1 (files0 : List (String × HwBytes)) : Inputs := ssInp1 files0
@[expose] def zbkInp2 : Inputs :=
  ssInp2 Symbolic.BugInjection.Synthetic.Witnesses.ZeroBaseKeyPqxdhCli.setup zbkC2Msg ssC2Coins

@[expose] def zbkOut0 (files0 : List (String × HwBytes)) : Outcome := ssOut0 files0
@[expose] def zbkOut1 (files1 : List (String × HwBytes)) : Outcome := ssOut1 files1
@[expose] def zbkOut2 (files2 : List (String × HwBytes)) : Outcome := ssOut2 zbkC2Out files2

theorem zbkBundle_blob_eq :
    DY.Libsignal.Composed.Refinement.Cli.bundleBlob
      (ssBundle Symbolic.BugInjection.Synthetic.Witnesses.ZeroBaseKeyPqxdhCli.setup) =
      bundleFast := by
  decide +kernel

theorem zbk_pqFromHonest :
    ∀ q, parsePreKeyWire zbkC2Msg = some q →
      PqFromHonest (sentBody sentWireBytes).toList q.message :=
  pqFromHonest_of_pqRatchetMatches (by decide +kernel)

private def zbkBody2 : HwBytes := zbkC2Msg.drop 1

private def zbkDummyMsg : PreKeyMessageFields where
  regId := 0
  opkId := none
  spkId := 0
  kpkId := 0
  kyberCt := List.Vector.replicate 1568 0#8
  baseKey := List.Vector.replicate 32 0#8
  idPub := List.Vector.replicate 32 0#8
  inner := []

private def zbkMsg2 : PreKeyMessageFields := (preKeyOfBody? zbkBody2).getD zbkDummyMsg
private def zbkRc2 : BitVec 256 := bytesToKey32 ssC2Coins

theorem realHooksAgreeOnInput_zbkInp2 : RealHooksAgreeOnInput compHooks0 zbkInp2 := by
  rw [← compHooks0_eq]
  have heq : InputsEquiv zbkInp2 (pqRecvInputs compP0 hbBob0 (wirePrekey :: zbkBody2) zbkRc2) :=
    inputsEquiv_of_eq (pqRecvInputs_eq_fast compP0 hbBob0 (wirePrekey :: zbkBody2) zbkRc2)
      ⟨by rfl_kernel, by rfl_kernel, by rfl_kernel,
       fun p => congrArg (fun fs => CryptoVerification.SignalSession.filesOf fs p)
         (by rfl_kernel : zbkInp2.files =
           (pqRecvInputsFast compP0 hbBob0 (wirePrekey :: zbkBody2) zbkRc2).files)⟩
  exact realHooksAgreeOnInput_of_pqRecvPrekey_none
    (st₀ := hbBob0) (body₀ := zbkBody2) (m₀ := zbkMsg2) (rc₀ := zbkRc2)
    (by rfl_kernel) rfl (by rfl_kernel) heq (by rfl_kernel) (by rfl_kernel)

attribute [local irreducible] Symbolic.BugInjection.hexBytes in
theorem zbk_ev2_eq :
    runEventOf (ssCall2 zbkC2Msg ssC2Coins) (some (0, zbkC2Out)) = evRecvZbk := by
  unfold runEventOf runInput ssCall2 evRecvZbk zbkC2Msg zbkC2Out
  rw [← msg38_zbk_eq_fast, rngMsg39_eq_ssC2Coins]; rfl

private theorem zbk_ssInp0_eq_hbInp0 :
    ssInp0 Symbolic.BugInjection.Synthetic.Witnesses.ZeroBaseKeyPqxdhCli.setup = hbInp0 := by
  rfl_kernel

/-- Direct-ELF pinned `ImplHalf` for `ZeroBaseKeyPqxdhCli` from three concrete CLI runs. -/
theorem impl_half_pinned_of_three_calls_elf
    (H : Arm64.Process.ElfImage) (addrs : CliElfAddrs)
    (files0 files1 files2 : List (String × HwBytes))
    (hValid0 : ValidCall0Files files0 = true)
    (hValid1 : ValidCall1Files files1 = true)
    (hRun0 : cliRunElf H addrs zbkInp0 = some (zbkOut0 files0))
    (hRun1 : cliRunElf H addrs (zbkInp1 files0) = some (zbkOut1 files1))
    (hRun2 : cliRunElf H addrs zbkInp2 = some (zbkOut2 files2)) :
    (cliCompShapeElf addrs).ImplHalf
      (CliSetupMatchesPinned Symbolic.BugInjection.Synthetic.Witnesses.ZeroBaseKeyPqxdhCli.setup)
      H Symbolic.BugInjection.Synthetic.Witnesses.ZeroBaseKeyPqxdhCli.trace :=
  ss_impl_half_pinned_of_three_calls_elf
    (w := Symbolic.BugInjection.Synthetic.Witnesses.ZeroBaseKeyPqxdhCli.setup)
    (by decide +kernel) (fun _ h => nomatch h) rfl rfl zbkBundle_blob_eq
    (c2Msg := zbkC2Msg) (c2Out := zbkC2Out) (ev2 := evRecvZbk)
    (by decide +kernel) (by decide +kernel) zbk_pqFromHonest zbk_ev2_eq cliEventsZbk_eq
    H addrs files0 files1 files2 hValid0 hValid1 hRun0 hRun1 hRun2
    (zbk_ssInp0_eq_hbInp0 ▸ realHooksAgreeOnInput_hbInp0)
    (realHooksAgreeOnInput_hbInp1 hValid0)
    realHooksAgreeOnInput_zbkInp2

end

end Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.ImplTrace

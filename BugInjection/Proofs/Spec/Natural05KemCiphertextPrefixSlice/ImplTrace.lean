/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Mutants.Natural.Bug05.Witness
public import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf
public import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.ImplTrace
public import BugInjection.Proofs.Spec.Natural05KemCiphertextPrefixSlice.Defs
import BugInjection.Proofs.Spec.Common.ImplTraceRealKit

/-!
# Real-Primitive Direct-ELF 3-Call CLI Implementation Trace Builder for `N05KemCiphertextPrefixSliceCli`

Reduces `(cliCompShapeReal addrs).ImplHalf` at
`CliSetupMatchesRealPinned NaturalMutants.Witnesses.N05KemCiphertextPrefixSliceCli.setup` on any
`H : Arm64.Process.ElfImage` to three `cliRunElf H addrs` call outcomes (`n05Inp0`, `n05Inp1`,
`n05Inp2` → `n05Out0`, `n05Out1`, `n05Out2`) validated by `ValidRealCall0Files` (or
`ValidCall0Files`), over `elfRel` with zero `RealHooksAgreeOnInput` side-conditions.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.Natural05KemCiphertextPrefixSlice.ImplTrace

open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (CliElfAddrs Inputs Outcome cliRunElf filesOf)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement.Cli (bundleBlob runEventOf runInput)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open Symbolic.BugInjection (cliCompShapeReal hexBytes)
open Symbolic.BugInjection.Proofs.Common.ImplTraceRealKit
  (pqFromHonest_ssC1Out_of_pqRatchetMatches pqRatchetMatches
   ss_impl_half_real_pinned_three_calls_head_ne)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf
  (CliSetupMatchesRealPinned RealPubKeysMatchTable ValidRealCall0Files realPubKeysMatchTable_hb
   validRealCall0Files_of_validCall0Files)
open Symbolic.BugInjection.Proofs.Common443.CompSmallSubgroupTrace (bundleFast)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge (evRecv)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace
  (ValidCall0Files ValidCall1Files acceptMsg40_eq_ssC2Out rngMsg39_eq_ssC2Coins ssBundle ssC2Coins
   ssC2Out ssCall2 ssInp0 ssInp1 ssInp2 ssOut0 ssOut1 ssOut2)
open Symbolic.BugInjection.Proofs.Natural05KemCiphertextPrefixSlice.Defs
  (cliEventsN05_eq msg38N05Fast msg38_n05 msg38_n05_eq_fast msg38_n05_props setup trace)

@[expose] def n05C2Msg : HwBytes := msg38N05Fast

@[expose] def n05Inp0 : Inputs := ssInp0 setup
@[expose] def n05Inp1 (files0 : List (String × HwBytes)) : Inputs := ssInp1 files0
@[expose] def n05Inp2 : Inputs := ssInp2 setup n05C2Msg ssC2Coins

@[expose] def n05Out0 (files0 : List (String × HwBytes)) : Outcome := ssOut0 files0
@[expose] def n05Out1 (files1 : List (String × HwBytes)) : Outcome := ssOut1 files1
@[expose] def n05Out2 (files2 : List (String × HwBytes)) : Outcome := ssOut2 ssC2Out files2

theorem n05C2Out_eq : (hexBytes "68656c6c6f20626f62" : HwBytes) = ssC2Out := rfl

theorem realPubKeysMatchTable_n05 : RealPubKeysMatchTable setup :=
  realPubKeysMatchTable_hb

private theorem n05Bundle_blob_eq : bundleBlob (ssBundle setup) = bundleFast := by
  decide +kernel

private theorem n05C2Msg_head_ne_whisper : n05C2Msg.head? ≠ some wireWhisperTag := by
  unfold n05C2Msg; rw [← msg38_n05_eq_fast]; exact msg38_n05_props.2.1

private theorem n05PqRatchetMatches_ok : pqRatchetMatches n05C2Msg = true := by
  decide +kernel

attribute [local irreducible] Symbolic.BugInjection.hexBytes in
private theorem n05_ev2_eq :
    runEventOf (ssCall2 n05C2Msg ssC2Coins) (some (0, ssC2Out)) = evRecv msg38_n05 := by
  unfold runEventOf runInput ssCall2 evRecv n05C2Msg
  rw [← msg38_n05_eq_fast, rngMsg39_eq_ssC2Coins, acceptMsg40_eq_ssC2Out]; rfl

/-- Real-primitive direct-ELF `ImplHalf` for `N05KemCiphertextPrefixSliceCli` from
`ValidRealCall0Files` and three concrete CLI runs. -/
theorem impl_half_real_of_three_calls_validReal
    (H : ElfImage) (addrs : CliElfAddrs)
    (files0 files1 files2 : List (String × HwBytes))
    (hValidR0 : ValidRealCall0Files files0 = true)
    (hRun0 : cliRunElf H addrs n05Inp0 = some (n05Out0 files0))
    (hRun1 : cliRunElf H addrs (n05Inp1 files0) = some (n05Out1 files1))
    (hRun2 : cliRunElf H addrs n05Inp2 = some (n05Out2 files2)) :
    (cliCompShapeReal addrs).ImplHalf
      (CliSetupMatchesRealPinned setup) H trace :=
  ss_impl_half_real_pinned_three_calls_head_ne
    (w := setup) (by decide +kernel) realPubKeysMatchTable_n05 rfl rfl n05Bundle_blob_eq
    n05C2Msg_head_ne_whisper (by decide +kernel)
    (pqFromHonest_ssC1Out_of_pqRatchetMatches n05PqRatchetMatches_ok)
    n05_ev2_eq cliEventsN05_eq H addrs files0 (filesOf files1) (filesOf files2)
    hValidR0 hRun0 hRun1 hRun2

/-- Real-primitive direct-ELF `ImplHalf` for `N05KemCiphertextPrefixSliceCli` from `ValidCall0Files`
and three concrete CLI runs. -/
theorem impl_half_real_pinned_of_three_calls_elf
    (H : ElfImage) (addrs : CliElfAddrs)
    (files0 files1 files2 : List (String × HwBytes))
    (hValid0 : ValidCall0Files files0 = true)
    (_hValid1 : ValidCall1Files files1 = true)
    (hRun0 : cliRunElf H addrs n05Inp0 = some (n05Out0 files0))
    (hRun1 : cliRunElf H addrs (n05Inp1 files0) = some (n05Out1 files1))
    (hRun2 : cliRunElf H addrs n05Inp2 = some (n05Out2 files2)) :
    (cliCompShapeReal addrs).ImplHalf
      (CliSetupMatchesRealPinned setup) H trace :=
  impl_half_real_of_three_calls_validReal H addrs files0 files1 files2
    (validRealCall0Files_of_validCall0Files hValid0) hRun0 hRun1 hRun2

end Symbolic.BugInjection.Proofs.Natural05KemCiphertextPrefixSlice.ImplTrace

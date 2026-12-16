/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Mutants.Natural.Bug25.Witness
public import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf
public import BugInjection.Proofs.Spec.Natural25SignalMessageMacOmitsVersionByte.ImplTraceReal
import BugInjection.Proofs.Spec.Common.CoinsFresh
import BugInjection.Proofs.Spec.NaturalRealCommon.InitSend23209Real

/-!
# Real-Primitive `SpecHalf`, `CoinsFresh`, and `SignalSessionSecureLegacy` Disproof for `natural-25-signal-message-mac-omits-version-byte`

Proves `spec_half_real`, `coinsFresh_real`, `cliSetupMatchesRealPinned_satisfiable`, and
`not_signalSessionSecureReal_of_implHalf` for `N25SignalMessageMacOmitsVersionByteCli`
(`setup_seed = 23209`, `rng_seed = 41`, omitting the leading `0x44` version byte from the
`SignalMessage` MAC input).
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.Natural25SignalMessageMacOmitsVersionByte.Top

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (CliElfAddrs cliRunElf)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement (parsePreKeyWire)
open DY.Libsignal.Composed.Refinement.Cli (CoinsFresh)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open Symbolic.BugInjection
  (cliCompShapeReal cliCompShapeSpqr not_signalSessionSecureReal_of_spqr_witness)
open Symbolic.BugInjection.NaturalMutants.Witnesses.N25SignalMessageMacOmitsVersionByteCli
  (setup trace)
open Symbolic.BugInjection.Proofs.Common.CoinsFresh (coinsFresh_of_compFits)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf
  (CliSetupMatchesRealPinned ValidRealCall0Files)
open Symbolic.BugInjection.Proofs.NaturalRealCommon.InitSend23209Real
  (candMatchesInnerMsg hbSetup localWhisperMessageKeysBytes spec_half_real_init_send_23209
   utf8HwBytes)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision
  (computeTrMacFast whisperMessageKeysBytes)
open Symbolic.BugInjection.Proofs.Natural25SignalMessageMacOmitsVersionByte.ImplTraceReal
  (fits_eq_hb impl_half_real_of_two_calls_validReal n25C1Out n25Ev0_eq_evInit n25Ev1_cmd
   n25Ev1_exit n25Ev1_input n25Ev1_party n25Inp0 n25Inp1 n25Out0 n25Out1 trace_eq_two)

/-- Non-vacuity of `CliSetupMatchesRealPinned setup`. -/
theorem cliSetupMatchesRealPinned_satisfiable :
    ∃ iw r, CliSetupMatchesRealPinned setup iw r := by
  rw [fits_eq_hb]
  exact Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf.cliSetupMatchesRealPinned_satisfiable
    hbSetup (by decide +kernel)

/-- Coin freshness for `N25SignalMessageMacOmitsVersionByteCli` under `CliSetupMatchesRealPinned`. -/
theorem coinsFresh_real :
    ∀ iw r, CliSetupMatchesRealPinned setup iw r → CoinsFresh r trace :=
  fun _ _ hf => coinsFresh_of_compFits hf.1.1 (by decide +kernel)

private theorem n25C1Out_head_ne_whisper : n25C1Out.head? ≠ some wireWhisperTag := by
  decide +kernel

private theorem n25C1Out_lt_2pow63 : n25C1Out.length < 2 ^ 63 := by
  decide +kernel

private theorem n25C1Out_parse_isSome : (parsePreKeyWire n25C1Out).isSome = true := by
  rfl_kernel

private theorem whisperMessageKeysBytes_eq_utf8 :
    whisperMessageKeysBytes = localWhisperMessageKeysBytes := by
  unfold whisperMessageKeysBytes localWhisperMessageKeysBytes
    DY.Libsignal.Composed.Refinement.ofByteArray utf8HwBytes
  conv_lhs => rw [← String.ofList_toList (s := "WhisperMessageKeys")]
  rw [String.toUTF8_eq_toByteArray, String.toByteArray_ofList, List.utf8Encode,
    List.data_toByteArray]

private theorem n25_candMatches_alice_false :
    candMatchesInnerMsg hbSetup.aliceId
      (((parsePreKeyWire n25C1Out).map (·.message)).getD []) = false := by
  unfold candMatchesInnerMsg
    Symbolic.BugInjection.Proofs.NaturalRealCommon.InitSend23209Real.candMatchesInnerMsgGen
  rw [Bool.and_eq_false_iff]
  right
  unfold computeTrMacFast
  rw [whisperMessageKeysBytes_eq_utf8]
  rfl_kernel

private theorem n25_candMatches_bob_false :
    candMatchesInnerMsg hbSetup.bobId
      (((parsePreKeyWire n25C1Out).map (·.message)).getD []) = false := by
  unfold candMatchesInnerMsg
    Symbolic.BugInjection.Proofs.NaturalRealCommon.InitSend23209Real.candMatchesInnerMsgGen
  rw [Bool.and_eq_false_iff]
  left
  rfl_kernel

/-- Real-primitive `SpecHalf` (`cliCompShapeSpqr.SpecHalf`) for
`natural-25-signal-message-mac-omits-version-byte` at `CliSetupMatchesRealPinned setup`. -/
theorem spec_half_real :
    cliCompShapeSpqr.SpecHalf (CliSetupMatchesRealPinned setup) trace := by
  rw [fits_eq_hb]
  exact spec_half_real_init_send_23209 rfl trace_eq_two n25Ev0_eq_evInit
    n25Ev1_party n25Ev1_cmd n25Ev1_input n25Ev1_exit
    n25C1Out_head_ne_whisper n25C1Out_lt_2pow63 n25C1Out_parse_isSome
    n25_candMatches_alice_false n25_candMatches_bob_false

/-- Top-level `SignalSessionSecureLegacy` disproof bridge for
`natural-25-signal-message-mac-omits-version-byte`. -/
theorem not_signalSessionSecureReal_of_implHalf {bytes : List (BitVec 8)}
    (hi : ∀ (elf : ElfImage) (addrs : CliElfAddrs),
      ElfImage.parse bytes = .ok elf →
      CryptoVerification.SignalSession.resolveCliElfAddrs bytes elf = .ok addrs →
      (cliCompShapeReal addrs).ImplHalf (CliSetupMatchesRealPinned setup) elf trace) :
    ¬ DY.Libsignal.Composed.Security.SignalSessionSecureLegacy bytes :=
  not_signalSessionSecureReal_of_spqr_witness spec_half_real hi coinsFresh_real

/-- Direct 2-call run wrapper refuting `SignalSessionSecureLegacy bytes` for
`natural-25-signal-message-mac-omits-version-byte`. -/
theorem not_signalSessionSecureReal_of_runs {bytes : List (BitVec 8)}
    (hRuns : ∀ (elf : ElfImage) (addrs : CliElfAddrs),
      ElfImage.parse bytes = .ok elf →
      CryptoVerification.SignalSession.resolveCliElfAddrs bytes elf = .ok addrs →
      ∃ files0 files1,
        ValidRealCall0Files files0 = true ∧
        cliRunElf elf addrs n25Inp0 = some (n25Out0 files0) ∧
        cliRunElf elf addrs (n25Inp1 files0) = some (n25Out1 files1)) :
    ¬ DY.Libsignal.Composed.Security.SignalSessionSecureLegacy bytes :=
  not_signalSessionSecureReal_of_implHalf fun elf addrs hp hr => by
    obtain ⟨files0, files1, hv0, hr0, hr1⟩ := hRuns elf addrs hp hr
    exact impl_half_real_of_two_calls_validReal elf addrs files0 files1 hv0 hr0 hr1

end Symbolic.BugInjection.Proofs.Natural25SignalMessageMacOmitsVersionByte.Top

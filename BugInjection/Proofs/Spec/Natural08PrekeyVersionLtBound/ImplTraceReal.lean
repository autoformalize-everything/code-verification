/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Mutants.Natural.Bug08.Witness
public import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf
public import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.ImplTrace
public import BugInjection.Proofs.Spec.SyntheticPrekeyStartV3Accept.Defs
import BugInjection.Proofs.Spec.Common.ImplTraceRealKit
import BugInjection.Proofs.Spec.Common443.CliCoinSplitClose
import BugInjection.Proofs.Spec.Common443.CompRX0SS38

/-!
# Real-Primitive Direct-ELF 3-Call CLI Implementation Trace Builder for `N08PrekeyVersionLtBoundCli`

Reduces `(cliCompShapeReal addrs).ImplHalf` at
`CliSetupMatchesRealPinned NaturalMutants.Witnesses.N08PrekeyVersionLtBoundCli.setup` on any
`H : Arm64.Process.ElfImage` to three `cliRunElf H addrs` call outcomes (`n08Inp0`, `n08Inp1`,
`n08Inp2` → `n08Out0`, `n08Out1`, `n08Out2`) validated by `ValidRealCall0Files` (or
`ValidCall0Files`), over `elfRel` with zero `RealHooksAgreeOnInput` side-conditions.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.Natural08PrekeyVersionLtBound.ImplTraceReal

open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (CliElfAddrs Inputs Outcome cliRunElf filesOf)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent)
open DY.Libsignal.Composed.Refinement.Cli (bundleBlob runEventOf runInput)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open Symbolic.BugInjection (cliCompShapeReal)
open Symbolic.BugInjection.NaturalMutants.Witnesses.N08PrekeyVersionLtBoundCli (setup trace)
open Symbolic.BugInjection.Proofs.Common.ImplTraceRealKit
  (pqFromHonest_ssC1Out_of_pqRatchetMatches pqRatchetMatches
   ss_impl_half_real_pinned_three_calls_head_ne)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf
  (CliSetupMatchesRealPinned RealPubKeysMatchTable ValidRealCall0Files realPubKeysMatchTable_hb
   validRealCall0Files_of_validCall0Files)
open Symbolic.BugInjection.Proofs.Common443.CliCoinSplitClose (cliCoins0)
open Symbolic.BugInjection.Proofs.Common443.CompRX0SS38
  (bunBytes_eq_hex cB_eq_hex ptB_eq_hex sentWireBytes_eq_hex)
open Symbolic.BugInjection.Proofs.Common443.CompSmallSubgroupTrace (bundleFast)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge
  (acceptMsg40_eq_hex evInit evRecv evSend nil_eq_hexBytes rngMsg39_eq_hex)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace
  (ValidCall0Files ValidCall1Files acceptMsg40_eq_ssC2Out rngMsg39_eq_ssC2Coins ssBundle ssC2Coins
   ssC2Out ssCall2 ssInp0 ssInp1 ssInp2 ssOut0 ssOut1 ssOut2)
open Symbolic.BugInjection.Proofs.SyntheticPrekeyStartV3Accept
  (wireMut wireMutFast wireMutFast_head? wireMut_eq_fast)

@[expose] def n08C2Msg : HwBytes := wireMutFast

@[expose] def n08Inp0 : Inputs := ssInp0 setup
@[expose] def n08Inp1 (files0 : List (String × HwBytes)) : Inputs := ssInp1 files0
@[expose] def n08Inp2 : Inputs := ssInp2 setup n08C2Msg ssC2Coins

@[expose] def n08Out0 (files0 : List (String × HwBytes)) : Outcome := ssOut0 files0
@[expose] def n08Out1 (files1 : List (String × HwBytes)) : Outcome := ssOut1 files1
@[expose] def n08Out2 (files2 : List (String × HwBytes)) : Outcome := ssOut2 ssC2Out files2

attribute [local irreducible] Symbolic.BugInjection.natBytes in
theorem setup_eq_hb :
    setup = Symbolic.BugInjection.Witnesses.Cheval26SmallSubgroupHighBitCli.setup := rfl

attribute [local irreducible] Symbolic.BugInjection.natBytes in
theorem setup_eq_v3 :
    setup = Symbolic.BugInjection.Synthetic.Witnesses.PrekeyStartV3AcceptCli.setup := rfl

attribute [local irreducible] Symbolic.BugInjection.hexBytes in
theorem trace_eq_v3 :
    trace = Symbolic.BugInjection.Synthetic.Witnesses.PrekeyStartV3AcceptCli.trace := rfl

private theorem n08Bundle_blob_eq : bundleBlob (ssBundle setup) = bundleFast := by
  decide +kernel

private theorem n08C2Msg_head_ne_whisper : n08C2Msg.head? ≠ some wireWhisperTag := by
  unfold n08C2Msg; rw [wireMutFast_head?]; decide

private theorem n08PqRatchetMatches_ok : pqRatchetMatches n08C2Msg = true := by
  decide +kernel

attribute [local irreducible] Symbolic.BugInjection.hexBytes in
private theorem n08_ev2_eq :
    runEventOf (ssCall2 n08C2Msg ssC2Coins) (some (0, ssC2Out)) = evRecv wireMut := by
  unfold runEventOf runInput ssCall2 evRecv n08C2Msg
  rw [← wireMut_eq_fast, rngMsg39_eq_ssC2Coins, acceptMsg40_eq_ssC2Out]; rfl

attribute [local irreducible] Symbolic.BugInjection.hexBytes in
private theorem n08_cliEvents_eq :
    [CliEvent.run evInit, .run evSend, .run (evRecv wireMut)] = trace := by
  rw [trace_eq_v3]
  unfold evInit evSend evRecv cliCoins0 wireMut
    Symbolic.BugInjection.Proofs.SyntheticPrekeyStartV3Accept.ev2
    Symbolic.BugInjection.Synthetic.Witnesses.PrekeyStartV3AcceptCli.trace
  rw [bunBytes_eq_hex, ptB_eq_hex, cB_eq_hex, sentWireBytes_eq_hex,
    rngMsg39_eq_hex, acceptMsg40_eq_hex, nil_eq_hexBytes]

/-- Real-primitive direct-ELF `ImplHalf` for `N08PrekeyVersionLtBoundCli` from `ValidRealCall0Files`
and three concrete CLI runs. -/
theorem impl_half_real_of_three_calls_validReal
    (H : ElfImage) (addrs : CliElfAddrs)
    (files0 files1 files2 : List (String × HwBytes))
    (hValidR0 : ValidRealCall0Files files0 = true)
    (hRun0 : cliRunElf H addrs n08Inp0 = some (n08Out0 files0))
    (hRun1 : cliRunElf H addrs (n08Inp1 files0) = some (n08Out1 files1))
    (hRun2 : cliRunElf H addrs n08Inp2 = some (n08Out2 files2)) :
    (cliCompShapeReal addrs).ImplHalf
      (CliSetupMatchesRealPinned setup) H trace :=
  ss_impl_half_real_pinned_three_calls_head_ne
    (w := setup) (by decide +kernel) (setup_eq_hb ▸ realPubKeysMatchTable_hb) rfl rfl
    n08Bundle_blob_eq n08C2Msg_head_ne_whisper (by decide +kernel)
    (pqFromHonest_ssC1Out_of_pqRatchetMatches n08PqRatchetMatches_ok)
    n08_ev2_eq n08_cliEvents_eq H addrs files0 (filesOf files1) (filesOf files2)
    hValidR0 hRun0 hRun1 hRun2

/-- Real-primitive direct-ELF `ImplHalf` for `N08PrekeyVersionLtBoundCli` from `ValidCall0Files`
and three concrete CLI runs (drop-in signature matching Stage 4 `ImplTrace`). -/
theorem impl_half_real_of_three_calls_elf
    (H : ElfImage) (addrs : CliElfAddrs)
    (files0 files1 files2 : List (String × HwBytes))
    (hValid0 : ValidCall0Files files0 = true)
    (_hValid1 : ValidCall1Files files1 = true)
    (hRun0 : cliRunElf H addrs n08Inp0 = some (n08Out0 files0))
    (hRun1 : cliRunElf H addrs (n08Inp1 files0) = some (n08Out1 files1))
    (hRun2 : cliRunElf H addrs n08Inp2 = some (n08Out2 files2)) :
    (cliCompShapeReal addrs).ImplHalf
      (CliSetupMatchesRealPinned setup) H trace :=
  impl_half_real_of_three_calls_validReal H addrs files0 files1 files2
    (validRealCall0Files_of_validCall0Files hValid0) hRun0 hRun1 hRun2

end Symbolic.BugInjection.Proofs.Natural08PrekeyVersionLtBound.ImplTraceReal

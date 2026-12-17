/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Proofs.Spec.SyntheticPrekeyStartV3Accept.Defs
public import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.ImplTrace
meta import LibsignalBinary.Proofs.Common.RflKernel
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.CliBridge
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.ImplTraceElf
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.PartyStates
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.ShaGuard
import BugInjection.Proofs.Spec.Common.CompHooks0Eq
import BugInjection.Proofs.Spec.Common.ImplTraceRealKit
import BugInjection.Proofs.Spec.CliExec.CompHooks0Guard
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealGuard

/-!
# Direct-ELF 3-Call CLI Implementation Trace Builder for `PrekeyStartV3AcceptCli`

Reduces `(cliCompShapeElf addrs).ImplHalf` at
`CliSetupMatchesPinned Witnesses.PrekeyStartV3AcceptCli.setup` on any `H : Arm64.Process.ElfImage`
to three `cliRunElf H addrs` call outcomes (`v3Inp0`, `v3Inp1`, `v3Inp2` → `v3Out0`, `v3Out1`,
`v3Out2`) validated by `ValidCall0Files`, delegating the 3-call trace assembly to
`ImplTraceElf.ss_impl_half_pinned_of_three_calls_dirs_head_ne_elf`.
-/

namespace Symbolic.BugInjection.Proofs.SyntheticPrekeyStartV3Accept.ImplTrace

open CryptoGames.HKDF (bytesToKey32)
open CryptoVerification.E2E (wirePrekey)
open CryptoVerification.SignalSession (CliElfAddrs Inputs Outcome cliRunElf filesOf pqRecvInputs)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent)
open DY.Libsignal.Composed.Refinement (PqFromHonest parsePreKeyWire sentBody)
open DY.Libsignal.Composed.Refinement.Cli
  (InputsEquiv RealHooksAgreeOnInput bundleBlob runEventOf runInput)
open DY.Libsignal.Composed.Refinement.Cli.ElfGuard (ModelAgreesOnInput preKeyOfBody?)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open scoped LibsignalBinary.Proofs.Common.RflKernel
open Symbolic.BugInjection (cliCompShapeElf)
open Symbolic.BugInjection.Proofs.Common.CompFitsSatisfiable (CliSetupMatchesPinned compHooks0)
open Symbolic.BugInjection.Proofs.Common.CompHooks0Eq (compHooks0_eq)
open Symbolic.BugInjection.Proofs.Common.ImplTraceRealKit
  (inputsEquiv_of_eq pqFromHonest_of_pqRatchetMatches pqRatchetMatches)
open Symbolic.BugInjection.Proofs.Common443.CliCoinSplitClose (cliCoins0)
open Symbolic.BugInjection.Proofs.Common443.CompRX0SS38
  (bunBytes_eq_hex cB_eq_hex ptB_eq_hex sentWireBytes_eq_hex)
open Symbolic.BugInjection.Proofs.Common443.CompSmallSubgroupTrace (bundleFast sentWireBytes)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge
  (acceptMsg40_eq_hex evInit evRecv evSend nil_eq_hexBytes rngMsg39_eq_hex)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace
  (ValidCall0Files ValidCall1Files acceptMsg40_eq_ssC2Out hbInp0 rngMsg39_eq_ssC2Coins
   ssBundle ssC2Coins ssC2Out ssCall2 ssInp0 ssInp1 ssInp2 ssOut0 ssOut1 ssOut2)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTraceElf
  (ss_impl_half_pinned_of_three_calls_dirs_head_ne_elf)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.PartyStates (hbBob0)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ShaGuard
  (realHooksAgreeOnInput_hbInp0 realHooksAgreeOnInput_hbInp1)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard
  (checkPartyWF compP0 extract_pqRecvPrekey_args inputsEquiv_symm inputsEquiv_trans
   pqPartyEquiv_of_checkPartyWF pqRecvInputsFast pqRecvInputs_eq_fast)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealGuard
  (dirsAgreeOnInput_of_pqRecvPrekey_none realP0)
open Symbolic.BugInjection.Proofs.SyntheticPrekeyStartV3Accept
  (wireMut wireMutFast wireMutFast_head? wireMut_eq_fast)

public section

set_option autoImplicit false
set_option maxRecDepth 200000

@[expose] def v3C2Msg : HwBytes := wireMutFast

@[expose] def v3Inp0 : Inputs :=
  ssInp0 Symbolic.BugInjection.Synthetic.Witnesses.PrekeyStartV3AcceptCli.setup
@[expose] def v3Inp1 (files0 : List (String × HwBytes)) : Inputs := ssInp1 files0
@[expose] def v3Inp2 : Inputs :=
  ssInp2 Symbolic.BugInjection.Synthetic.Witnesses.PrekeyStartV3AcceptCli.setup v3C2Msg ssC2Coins

@[expose] def v3Out0 (files0 : List (String × HwBytes)) : Outcome := ssOut0 files0
@[expose] def v3Out1 (files1 : List (String × HwBytes)) : Outcome := ssOut1 files1
@[expose] def v3Out2 (files2 : List (String × HwBytes)) : Outcome := ssOut2 ssC2Out files2

private theorem v3Bundle_blob_eq :
    bundleBlob (ssBundle Symbolic.BugInjection.Synthetic.Witnesses.PrekeyStartV3AcceptCli.setup) =
      bundleFast := by
  decide +kernel

private theorem v3C2Msg_head_ne_whisper : v3C2Msg.head? ≠ some wireWhisperTag := by
  change wireMutFast.head? ≠ some wireWhisperTag
  rw [wireMutFast_head?]
  decide

private theorem v3_pqFromHonest :
    ∀ q, parsePreKeyWire v3C2Msg = some q →
      PqFromHonest (sentBody sentWireBytes).toList q.message :=
  pqFromHonest_of_pqRatchetMatches (by decide +kernel : pqRatchetMatches v3C2Msg = true)

private def v3Body2 : HwBytes := v3C2Msg.drop 1

private def v3Rc2 : BitVec 256 := bytesToKey32 ssC2Coins

private theorem v3Body2_head? : v3Body2.head? = some 0x33#8 := by
  rfl_kernel

private theorem v3Body2_preKeyOfBody?_none : preKeyOfBody? v3Body2 = none := by
  rfl_kernel

private theorem modelAgreesOnInput_v3Inp2
    (heq₀ : InputsEquiv v3Inp2 (pqRecvInputs compP0 hbBob0 (wirePrekey :: v3Body2) v3Rc2)) :
    ModelAgreesOnInput compP0 realP0 v3Inp2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ _ _ _ _ heq
    have h0 : (some "recv" : Option String) = some "init" :=
      congrArg List.head? (inputsEquiv_trans (inputsEquiv_symm heq₀) heq).1
    nomatch h0
  · intro _ _ _ _ _ heq
    have h0 : (some "recv" : Option String) = some "send" :=
      congrArg List.head? (inputsEquiv_trans (inputsEquiv_symm heq₀) heq).1
    nomatch h0
  · intro _ _ _ _ _ heq
    exact absurd (List.cons.inj (inputsEquiv_trans (inputsEquiv_symm heq₀) heq).2.2.1).1
      (by decide)
  · intro _ _ body m _ _ _ hbody heq
    obtain ⟨hb_eq, _, _⟩ := extract_pqRecvPrekey_args (inputsEquiv_trans (inputsEquiv_symm heq₀) heq)
    subst hb_eq
    exfalso
    rcases hbody with hbytes | ⟨_, hm⟩
    · have hh : v3Body2.head? = m.bytes.head? := congrArg List.head? hbytes
      rw [v3Body2_head?] at hh
      have hmb : m.bytes.head? = some 0x44#8 := rfl
      rw [hmb] at hh
      exact absurd hh (by decide)
    · rw [v3Body2_preKeyOfBody?_none] at hm
      cases hm
  · intro _ _ _ _ _ _ hwf hs _ _ _ heq
    obtain ⟨_, _, hfiles⟩ := extract_pqRecvPrekey_args (inputsEquiv_trans (inputsEquiv_symm heq₀) heq)
    have hrel :=
      (pqPartyEquiv_of_checkPartyWF hwf (by rfl_kernel : checkPartyWF compP0 hbBob0 = true)
        (fun p => (hfiles p).symm)).session_rel
    rw [hs] at hrel
    have hb0 : hbBob0.session = none := rfl
    rw [hb0] at hrel
    cases hrel

/-- Per-call primitive agreement guard for Call 2 (`v3Inp2`): `DirsAgreeOnInput` holds via
`dirsAgreeOnInput_of_pqRecvPrekey_none`, and `ModelAgreesOnInput` is vacuously satisfied because
`v3Body2` begins with `0x33` (version 3 ≠ 4), `preKeyOfBody? v3Body2 = none`, and
`hbBob0.session = none`. -/
theorem realHooksAgreeOnInput_v3Inp2 : RealHooksAgreeOnInput compHooks0 v3Inp2 := by
  rw [← compHooks0_eq]
  have heq : InputsEquiv v3Inp2 (pqRecvInputs compP0 hbBob0 (wirePrekey :: v3Body2) v3Rc2) :=
    inputsEquiv_of_eq (pqRecvInputs_eq_fast compP0 hbBob0 (wirePrekey :: v3Body2) v3Rc2)
      ⟨by rfl_kernel, by rfl_kernel, by rfl_kernel,
       fun p => congrArg (fun fs => filesOf fs p)
         (by rfl_kernel : v3Inp2.files =
           (pqRecvInputsFast compP0 hbBob0 (wirePrekey :: v3Body2) v3Rc2).files)⟩
  exact ⟨dirsAgreeOnInput_of_pqRecvPrekey_none
      (st₀ := hbBob0) (body₀ := v3Body2) (rc₀ := v3Rc2)
      (by rfl_kernel) rfl (by rfl_kernel) heq,
    modelAgreesOnInput_v3Inp2 heq⟩

attribute [local irreducible] Symbolic.BugInjection.hexBytes in
private theorem v3_ev2_eq :
    runEventOf (ssCall2 v3C2Msg ssC2Coins) (some (0, ssC2Out)) = evRecv wireMut := by
  unfold runEventOf runInput ssCall2 evRecv v3C2Msg
  rw [← wireMut_eq_fast, rngMsg39_eq_ssC2Coins, acceptMsg40_eq_ssC2Out]
  rfl

attribute [local irreducible] Symbolic.BugInjection.hexBytes in
private theorem v3_cliEvents_eq :
    [CliEvent.run evInit, .run evSend, .run (evRecv wireMut)] =
      Symbolic.BugInjection.Synthetic.Witnesses.PrekeyStartV3AcceptCli.trace := by
  unfold evInit evSend evRecv cliCoins0 wireMut
    Symbolic.BugInjection.Proofs.SyntheticPrekeyStartV3Accept.ev2
    Symbolic.BugInjection.Synthetic.Witnesses.PrekeyStartV3AcceptCli.trace
  rw [bunBytes_eq_hex, ptB_eq_hex, cB_eq_hex, sentWireBytes_eq_hex,
    rngMsg39_eq_hex, acceptMsg40_eq_hex, nil_eq_hexBytes]

private theorem v3_ssInp0_eq_hbInp0 : v3Inp0 = hbInp0 := by
  rfl_kernel

/-- Direct-ELF pinned `ImplHalf` for `PrekeyStartV3AcceptCli` from three concrete CLI runs. -/
theorem impl_half_pinned_of_three_calls_elf
    (H : Arm64.Process.ElfImage) (addrs : CliElfAddrs)
    (files0 files1 files2 : List (String × HwBytes))
    (hValid0 : ValidCall0Files files0 = true)
    (_hValid1 : ValidCall1Files files1 = true)
    (hRun0 : cliRunElf H addrs v3Inp0 = some (v3Out0 files0))
    (hRun1 : cliRunElf H addrs (v3Inp1 files0) = some (v3Out1 files1))
    (hRun2 : cliRunElf H addrs v3Inp2 = some (v3Out2 files2)) :
    (cliCompShapeElf addrs).ImplHalf
      (CliSetupMatchesPinned Symbolic.BugInjection.Synthetic.Witnesses.PrekeyStartV3AcceptCli.setup)
      H Symbolic.BugInjection.Synthetic.Witnesses.PrekeyStartV3AcceptCli.trace :=
  ss_impl_half_pinned_of_three_calls_dirs_head_ne_elf
    (w := Symbolic.BugInjection.Synthetic.Witnesses.PrekeyStartV3AcceptCli.setup)
    (by decide +kernel) (fun _ h => nomatch h) rfl rfl v3Bundle_blob_eq
    v3C2Msg_head_ne_whisper (by decide +kernel) v3_pqFromHonest v3_ev2_eq v3_cliEvents_eq
    H addrs files0 (filesOf files1) (filesOf files2) hValid0 hRun0 hRun1 hRun2
    (by change RealHooksAgreeOnInput compHooks0 v3Inp0; rw [v3_ssInp0_eq_hbInp0]
        exact realHooksAgreeOnInput_hbInp0)
    (realHooksAgreeOnInput_hbInp1 hValid0)
    realHooksAgreeOnInput_v3Inp2

end

end Symbolic.BugInjection.Proofs.SyntheticPrekeyStartV3Accept.ImplTrace

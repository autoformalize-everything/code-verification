/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf
public import BugInjection.Proofs.Spec.Natural31PqxdhOtpkIdentityKeyDh.ImplTraceReal
import BugInjection.Proofs.Spec.Common.PtSymKemShared

/-!
# Real-Primitive Plaintext Non-Collision on `.send` for `natural-31-pqxdh-otpk-identity-key-dh-cli`
-/

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.Natural31PqxdhOtpkIdentityKeyDh.PtNoCollisionReal

open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.Composed.Refinement
  (Explains Ghost OpaqueSymbolSemantics ProtocolSetup Step VisEntry)
open DY.Libsignal.Composed.Refinement.Cli (NextEventCollides)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (CliSetupMatchesRealPinned)
open Symbolic.BugInjection.Proofs.Natural31PqxdhOtpkIdentityKeyDh.ImplTraceReal
  (n31Ev0 n31Ev1 n31Setup n31Trace n31Trace_eq)

private theorem n31SendInputsValid_eq_true :
    Symbolic.BugInjection.Proofs.Common.PtSymKemShared.sendInputsValid n31Trace = true := by
  rw [n31Trace_eq]; decide +kernel

/-- Refutes `NextEventCollides` on any `.send` event in `n31Trace` under
`CliSetupMatchesRealPinned n31Setup`. -/
public theorem not_nextEventCollides_send_n31_real
    (iw : ExternInterpretation × CryptoVerification.SignalSession.CliHooks)
    (r : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost)
    (ss : List Step) (vis : List VisEntry)
    (evs₁ : List CliEvent) (ev : RunEvent) (evs₂ : List CliEvent)
    (hfit : CliSetupMatchesRealPinned n31Setup iw r)
    (hsplit : n31Trace = evs₁ ++ .run ev :: evs₂)
    (hex : Explains iw.1 r S g ss vis evs₁)
    (hsend : ∃ peer, ev.cmd = .send peer) :
    ¬ NextEventCollides iw.1 r S g ss vis evs₁ ev :=
  Symbolic.BugInjection.Proofs.Common.PtSymKemShared.not_nextEventCollides_send_real_of
    hfit.1.1.1 hfit.1.2.1.1 hfit.1.2.2 n31SendInputsValid_eq_true hsplit hex hsend

end Symbolic.BugInjection.Proofs.Natural31PqxdhOtpkIdentityKeyDh.PtNoCollisionReal

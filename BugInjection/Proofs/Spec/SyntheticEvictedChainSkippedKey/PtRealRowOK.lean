/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.LegacyFromInit.TraceExplanation
import BugInjection.Proofs.Spec.Common.PtSymKemShared

/-!
# Real-Primitive Memo-Row Length Invariant on Explained Prefix Terms

Delegates `prefixTerms_realRowOK` directly to `PtSymKemShared.prefixTerms_symKemOK`.
-/

public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.PtRealRowOK

open DY
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent)
open DY.Libsignal.Composed.Refinement
  (Explains Ghost OpaqueSymbolSemantics ProtocolSetup ProtocolSetupWF Step VisEntry gamma gamma'
   prefixTerms runTrace)

/-- Memo-row input-length invariant for `SymEnc`, `PQKem.Encap`, and `PQKem.SharedSecret`. -/
@[expose] def RealRowOK (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (T : ExecTrace) (x : DY.Bytes × DY.Bytes × HwBytes) : Prop :=
  (∀ e : DY.SymEnc.Enc.SubF DY.Bytes, x.1 = e.pack →
    x.1.AttackerKnows T ∨
      ((gamma i S g e.key).length = 32 ∧ 16 ≤ (gamma i S g e.iv).length)) ∧
  (∀ c : DY.PQKem.Encap.SubF DY.Bytes, x.1 = c.pack →
    x.1.AttackerKnows T ∨ (gamma i S g c.pk).length = 1568) ∧
  (∀ s : DY.PQKem.SharedSecret.SubF DY.Bytes, x.1 = s.pack →
    x.1.AttackerKnows T ∨ (gamma i S g s.pk).length = 1568)

/-- Every memo row of `gamma' i S g b` satisfies `RealRowOK i S g T`. -/
@[expose] def TermRealOK (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (T : ExecTrace) (b : DY.Bytes) : Prop :=
  ∀ x ∈ (gamma' i S g b).memo, RealRowOK i S g T x

theorem prefixTerms_realRowOK
    {i : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ss : List Step} {vis : List VisEntry} {evs₁ : List CliEvent}
    (hwf : ProtocolSetupWF r)
    (hex : Explains i r S g ss vis evs₁)
    {t : DY.Bytes} (ht : t ∈ prefixTerms r (runTrace r ss) vis) :
    TermRealOK i S g (runTrace r ss) t :=
  Symbolic.BugInjection.Proofs.Common.PtSymKemShared.prefixTerms_symKemOK hwf hex ht

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.PtRealRowOK

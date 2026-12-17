/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.RealPrims.NoCollision

/-!
# Real-Primitive `KyberMismatchOn`, `MacTagForgery`, `gamma_spqr*`, and `CandEntry` Collision Helpers

Re-exports the shared real-primitive collision helpers from `RealPrims.NoCollision`, plus
`gamma_spqrRecvKey_real`.
-/

public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealHelpers

export Symbolic.BugInjection.Proofs.RealPrims.NoCollision (
  CandEntry EntryCovered ListCovers assumedInjective_concat assumedInjective_lit
  assumedInjective_trWireMsg candPairSafe candPairSafe_sound computeTrMacFast
  gamma_computeMac_trMsgKeys_real gamma_hkdfBlock1_real gamma_hkdfBlock2_real
  gamma_hkdfBlock3_real gamma_litByte_eq gamma_literalToBytes_eq kemEncap_fst_inj
  listCovers_append listCovers_cons listCovers_nil noCandCollisionHsBool
  not_kyberMismatchOn_of_kemEncap_bounded not_macTagForgeryOrCollision_of_ne
  not_memoCollisionOn_of_candHsBool whisperMessageKeysBytes
)

open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.Composed
open DY.Libsignal.Composed.Refinement (Ghost OpaqueSymbolSemantics gamma spqrKeyBytes)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval
  (RealSpqrSemantics gamma'_spqrRecvKey_real spqrRecvFuelOk spqrRecvKeyFast)

theorem gamma_spqrRecvKey_real (interp : ExternInterpretation) {S : OpaqueSymbolSemantics}
    (g : Ghost) (hSpqr : RealSpqrSemantics S) {maxExtra : Nat} {st msg : DY.Bytes}
    (hok : spqrRecvFuelOk maxExtra (gamma interp S g st) (gamma interp S g msg) = true) :
    gamma interp S g (({ st := st, msg := msg } : DY.Spqr.RecvKey.SubF DY.Bytes).pack) =
      spqrKeyBytes (spqrRecvKeyFast maxExtra (gamma interp S g st) (gamma interp S g msg)) := by
  conv_lhs => unfold gamma
  rw [gamma'_spqrRecvKey_real interp g hSpqr hok]; rfl

end Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealHelpers

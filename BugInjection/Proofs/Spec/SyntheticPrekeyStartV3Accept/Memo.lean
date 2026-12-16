/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module
public import BugInjection.Proofs.Spec.SyntheticPrekeyStartV3Accept.Defs
public import BugInjection.Proofs.Spec.Common.SendStepShared

/-!
# Handshake Memo Length Bounds for `synthetic-prekey-start-v3-accept`

Re-exports shared `localAliceStartTr` stepping and basic `gamma'` / `assumedInjective`
helpers from `BugInjection.Proofs.Spec.Common.SendStepShared`.
-/

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.SyntheticPrekeyStartV3Accept

@[expose] public section

export Symbolic.BugInjection.Proofs.Common.SendStepShared
  (bytes_rec_gAll gamma'_randTerm assumedInjective_lit assumedInjective_concat
   length_flatMap_toBEBytes4 length_byteSpecs_hmacWith
   localAliceStartState localAliceStartTr length_append_entry at?_append_eq_of_eq
   newIndices_localAliceStartTr newRandoms_localAliceStartTr
   getEventAt_pq_localAliceStartTr getEventAt_tr_localAliceStartTr
   eventIdx_isAliceDone_localAliceStartTr aliceVis_localAliceStartTr
   exposures_localAliceStartTr isSome_bind_local
   bind_aliceHandshake_at_local aliceStart_ok_eq_localAliceStartTr)

end
end Symbolic.BugInjection.Proofs.SyntheticPrekeyStartV3Accept

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.Step1Ev1

/-!
# Call-2 Send Collision Discharge (`¬ NextEventCollides` at `ev2`)

Re-exports shared `localEncTr`, `messageEncrypt_ok_eq_localEncTr`, and `NoAliceDone`
helpers from `BugInjection.Proofs.Spec.Common.SendStepShared`.
-/

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay

@[expose] public section

export Symbolic.BugInjection.Proofs.Common.SendStepShared
  (assumedInjective_trWire localEncState localEncMsg localEncTr
   newIndices_localEncTr newRandoms_localEncTr exposures_localEncTr
   lastSent_localEncTr receiveMessage_run messageEncrypt_ok_eq_localEncTr
   NoAliceDone noAliceDone_setupTrace aliceDone_on_tr2_eq)

end
end Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.LibsignalSpqrV1.MlKem

/-!
# SPQR V1 Initialization and Ideal ML-KEM Witness Definitions

**Checked by Lean.** Pure definitions for SPQR V1 initialization and ML-KEM non-vacuity (`MlKem.ideal`).
-/

public section

set_option autoImplicit false

namespace CryptoVerification.LibsignalSpqrV1

/-- An idealized ML-KEM: all keys, ciphertexts and secrets are zero, so decapsulation always
returns the encapsulated secret. Used only to show that `CorrectWith K 0` is satisfiable. -/
@[expose] def MlKem.ideal : MlKem where
  keyPair _ := List.Vector.replicate 2400 0
  encaps1 _ _ := some (List.Vector.replicate 960 0, List.Vector.replicate 2080 0,
    List.Vector.replicate 32 0)
  encaps2 _ _ := List.Vector.replicate 128 0
  decaps _ _ _ := List.Vector.replicate 32 0
  validPk _ _ := true

end CryptoVerification.LibsignalSpqrV1

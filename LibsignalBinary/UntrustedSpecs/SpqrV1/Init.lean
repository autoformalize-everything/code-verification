/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.UntrustedSpecs.SpqrV1.InitDefs
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Init
public import LibsignalBinary.Specifications.LibsignalSpqrV1.KemFailFind
public import LibsignalBinary.Specifications.LibsignalSpqrV1.MlKemCorrect
import LibsignalBinary.Proofs.SpqrV1.InitFacts
import LibsignalBinary.Proofs.SpqrV1.MlKemCorrectFacts

/-!
# SPQR V1 Initialization and ML-KEM Correctness Facts

**Checked by Lean.** Public theorem facade for `spqrV1Init_eq` and `MlKem.CorrectWith`
non-vacuity/monotonicity facts, delegating proofs privately to
`LibsignalBinary.Proofs.SpqrV1.{InitFacts, MlKemCorrectFacts}`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.UntrustedSpecs.SpqrV1.Init

open ENNReal
open CryptoGames.LibsignalSession (ShaCompress SpqrDirection)
open CryptoVerification.LibsignalSpqrV1

/-- The V1 initial state of a libsignal session exists and is nonempty. -/
theorem initialState_libsignal_ok (F : ShaCompress) (K : MlKem) (dir : SpqrDirection)
    (k : BitVec 256) :
    ∃ st, initialState (spqrDeps F K) (libsignalSpqrParams false dir k) = .ok st ∧ st ≠ [] :=
  CryptoVerification.LibsignalSpqrV1.initialState_libsignal_ok F K dir k

/-- `spqrV1Init F K dir k` equals the nonempty state returned by `initialState`. -/
theorem spqrV1Init_eq (F : ShaCompress) (K : MlKem) (dir : SpqrDirection) (k : BitVec 256) :
    ∃ st, initialState (spqrDeps F K) (libsignalSpqrParams false dir k) = .ok st ∧
      spqrV1Init F K dir k = st ∧ st ≠ [] :=
  CryptoVerification.LibsignalSpqrV1.spqrV1Init_eq F K dir k

/-- `CorrectWith K 1` holds for every `K`: a probability is at most `1`. -/
theorem MlKem.correctWith_one (K : MlKem) : K.CorrectWith 1 :=
  CryptoVerification.LibsignalSpqrV1.MlKem.correctWith_one K

/-- `CorrectWith` is monotone in `δ`. -/
theorem MlKem.CorrectWith.mono {K : MlKem} {δ δ' : ℝ≥0∞} (h : K.CorrectWith δ) (hδ : δ ≤ δ') :
    K.CorrectWith δ' :=
  CryptoVerification.LibsignalSpqrV1.MlKem.CorrectWith.mono h hδ

/-- The idealized ML-KEM never fails an honest exchange. -/
theorem MlKem.ideal_honestFail (seed : List.Vector (BitVec 8) 64)
    (m : List.Vector (BitVec 8) 32) : MlKem.ideal.honestExchangeFails seed m = false :=
  CryptoVerification.LibsignalSpqrV1.MlKem.ideal_honestFail seed m

end LibsignalBinary.UntrustedSpecs.SpqrV1.Init

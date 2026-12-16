/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Specifications.LibsignalSpqrV1.MlKem
public import LibsignalBinary.UntrustedSpecs.SpqrV1.Encaps1TotalDefs
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs

/-!
# ML-KEM-768 Incremental Totality & Kyber-1024 Re-Exports

**Checked by Lean.** Public interface exposing `kyber1024EncapsVec`, `kyber1024DecapsVec`,
`mlkem768Incremental`, and unconditional `encaps1` totality for `mlkem768Incremental`,
delegating proofs privately to `LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.UntrustedSpecs.Crypto.MlKem

open CryptoVerification.SpqrV1Sync.SendTotal (Encaps1Total)
open CryptoGames.MLKEM (mlkem768Incremental)

export CryptoGames.MLKEM (kyber1024EncapsVec kyber1024DecapsVec mlkem768Incremental)

/-- `Encaps1Total mlkem768Incremental` holds unconditionally (`0` termination premises). -/
theorem mlkem768Incremental_encaps1Total : Encaps1Total mlkem768Incremental :=
  LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs.mlkem768Incremental_encaps1Total

/-- Exact two-conjunct totality witness matching
`MlKemEncaps1SucceedsOn64ByteHeaderAndSeeds mlkem768Incremental`. -/
theorem mlkem768Incremental_encaps1SucceedsOn64ByteHeaderAndSeeds :
    Encaps1Total mlkem768Incremental ∧
    ∀ (s : List.Vector (BitVec 8) 64) (r : List.Vector (BitVec 8) 32),
      (mlkem768Incremental.encaps1 (mlkem768Incremental.fromSeed s).1.toList r).isSome = true :=
  LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs.mlkem768Incremental_encaps1SucceedsOn64ByteHeaderAndSeeds

end LibsignalBinary.UntrustedSpecs.Crypto.MlKem

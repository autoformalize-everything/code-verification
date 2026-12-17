/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqSingleStage  -- proof-setup: allow-public-import

/-! # Length-first equality extension code (`PqMinEq`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqMinEq

open _root_.ReductionDsl (pqAtomicOps)
open ExprCompile (ExtCode)
open MacroWord.Ser (sEnc)
open Templates.BlobEqW (withBlobEqE atomicPureBlobEq?)
open PqSingleStage (pqE)

@[expose] def pqEMin (w : Nat) (hw : 64 ≤ w) : ExtCode pqAtomicOps :=
  withBlobEqE w sEnc (pqE w hw) (atomicPureBlobEq? 0 Empty)

end Computational.Proofs.WordRAM.Compile.PqMinEq

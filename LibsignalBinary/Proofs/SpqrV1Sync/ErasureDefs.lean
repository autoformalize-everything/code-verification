/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.UntrustedSpecs.SpqrV1.SyncCalibDefs
public import Mathlib.LinearAlgebra.Lagrange
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.SpqrV1Sync.GF16Field -- proof-setup: allow-public-import

set_option warningAsError false

/-!
# Specification Definitions for the SPQR V1 Polynomial Erasure Code

Mathematical specification objects for the 16-lane `GF(2 ^ 16)` polynomial erasure code in
`LibsignalBinary.Specifications.LibsignalSpqrV1.Poly`:

An even-length message `msg` (`L = msg.length`) is split into `L / 2` big-endian `u16` field
elements `msgVal msg i`, striped across 16 polynomials (`j = i % 16`, node index `k = i / 16`).
Polynomial `j` (`msgPoly msg j`) is the degree-`< needed L j` Lagrange interpolant through
`(idxPt k, msgVal msg (16 * k + j))`, where `idxPt k = GF16.new (BitVec.ofNat 16 k)` uses the raw
16-bit pattern of `k` rather than `Nat.cast`. Chunk `idx` carries all 16 evaluations at
`idxPt idx.toNat` packed big-endian into 32 bytes (`chunkData msg idx`).
-/

public section

namespace CryptoVerification.SpqrV1Sync.Erasure

open CryptoVerification.LibsignalSpqrV1
open CryptoVerification.SpqrV1Sync.GF16Field
open Polynomial

/-! ## Decoder point-count equivalence -/

section MoveCompat
theorem necessaryPoints_eq (dec : PolyDecoder) (len : Nat) (h : dec.ptsNeeded = len / 2) (j : Nat) :
    dec.necessaryPoints j = needed len j := by
  simp only [PolyDecoder.necessaryPoints, needed, h]

end MoveCompat

end CryptoVerification.SpqrV1Sync.Erasure

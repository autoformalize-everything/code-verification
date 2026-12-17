/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.Curve25519
public import Mathlib.Data.Vector.Defs

/-!
# Ed25519 Montgomery-to-Edwards Vector Lift Definition

**Checked by Lean.** Isolated `montLiftEd` helper taking a `List.Vector (BitVec 8) 32`, separated
from `EdwardsPointDefs.lean` so Mathlib-free curve proofs (`Math.Edwards`, `Math.PointCodec`) do
not pull in `Mathlib.Data.Vector.Defs`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.UntrustedSpecs.Crypto.EdwardsPoint

open VerifiedLibraries.Common (
  p25519 fpAdd fpSub fpNeg fpMul fpInv leBytesToNat EdPoint recoverXEven)

/-- Birational lift from a 32-byte little-endian Montgomery `u`-coordinate (RFC 7748 §5 bit-255
masked, reduced mod `p = 2^255 - 19`) and low sign bit `sign &&& 1` to the affine twisted Edwards
curve. -/
@[expose] def montLiftEd (uBytes : List.Vector (BitVec 8) 32) (sign : BitVec 8) :
    Option EdPoint :=
  let u := (leBytesToNat uBytes.toList % (2 ^ 255)) % p25519
  if u == p25519 - 1 then none
  else
    let y := fpMul (fpSub u 1) (fpInv (fpAdd u 1))
    (recoverXEven y).map fun xEven =>
      ⟨if (sign &&& 1#8) == 1#8 then fpNeg xEven else xEven, y⟩

end LibsignalBinary.UntrustedSpecs.Crypto.EdwardsPoint

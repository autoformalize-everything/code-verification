/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.Curve25519
public import LibsignalBinary.UntrustedSpecs.Crypto.EdwardsPointDefs

/-!
# Pure Curve25519 / Montgomery Lift Definitions (`CurveSpecs`)

Re-exports pure mathematical definitions (`a24`, `decodeU255`, `montToEdwards`, `isCanonicalX25519`,
`lowOrderUs`) from `LibsignalBinary.UntrustedSpecs.Crypto.EdwardsPointDefs` together with
`fpPow_two_eq_fpSq`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.CurveSpecs

open VerifiedLibraries.Common (p25519 fpMul fpSq fpPow modPow modPowLoop)

export LibsignalBinary.UntrustedSpecs.Crypto.EdwardsPoint (
  a24 decodeU255 montToEdwards isCanonicalX25519 lowOrderUs)

theorem fpPow_two_eq_fpSq (x : Nat) : fpPow x 2 = fpSq x := by
  unfold fpPow modPow fpSq fpMul
  rw [modPowLoop, modPowLoop, modPowLoop]
  change (1 * (x % p25519 * (x % p25519) % p25519) % p25519) % p25519 =
    x % p25519 * (x % p25519) % p25519
  simp only [Nat.mod_mod, Nat.one_mul]

end LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.CurveSpecs

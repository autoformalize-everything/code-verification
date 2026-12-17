/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulPow2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulBaseWrappers -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulScalar -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulTorsion -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulVartime -- proof-setup: allow-public-import

/-!
# Umbrella Module for `EdwardsPoint` Scalar & Basepoint Multiplication (`EdwardsMul`)

Re-exports all 7 `0-sorry` `CodeAtom` `AbiCallOk` contracts and `iterEdDouble` group-law lemmas
for `LibsignalBinary` under
`namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMul`:

1. `edwards_mul_by_pow_2_atom_ok` (`EdwardsMulPow2`) + `iterEdDouble_eq_edNatSmul`,
   `iterEdDouble_eq_edSmul` (`EdwardsMulMath`).
2. `edwards_basepoint_table_mul_base_atom_ok` (`EdwardsMulBase`).
3. `edwards_mul_base_clamped_atom_ok` (`EdwardsMulBaseWrappers`).
4. `edwards_scalar_mul_basepoint_table_atom_ok` (`EdwardsMulBaseWrappers`).
5. `edwards_mul_scalar_atom_ok` (`EdwardsMulScalar`).
6. `edwards_is_torsion_free_atom_ok` (`EdwardsMulTorsion`).
7. `edwards_vartime_double_scalar_mul_atom_ok` (`EdwardsMulVartime`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMul

export LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath (
  iterEdDouble_eq_edNatSmul
  iterEdDouble_eq_edSmul
)

export LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulPow2 (
  mulByPow2CallOffsets
  edwards_mul_by_pow_2_atom_ok
)

export LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulBase (
  mulBaseCallOffsets
  edwards_basepoint_table_mul_base_atom_ok
)

export LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulBaseWrappers (
  edwards_mul_base_clamped_atom_ok
  edwards_scalar_mul_basepoint_table_atom_ok
)

export LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulScalar (
  mulScalarCallOffsets
  edwards_mul_scalar_atom_ok
)

export LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulTorsion (
  isTorsionFreeCallOffsets
  edwards_is_torsion_free_atom_ok
)

export LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulVartime (
  vartimeCallOffsets
  edwards_vartime_double_scalar_mul_atom_ok
)

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMul

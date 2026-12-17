/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Mathlib.Algebra.Field.Defs
public import LibsignalBinary.Specifications.LibsignalSpqrV1.GF16
import LibsignalBinary.Proofs.SpqrV1Sync.GF16Laws

/-!
# Mathlib `Field GF16` Instance

**Checked by Lean.** Equips `LibsignalSpqrV1.GF16` (`GF(2 ^ 16)`) with a Mathlib `Field` instance
backed directly by the model operations (`GF16.add`, `GF16.mul`, `GF16.div`, `GF16.ZERO`,
`GF16.ONE`, `-a = a`, and `a⁻¹ = GF16.div GF16.ONE a`), delegating the algebraic field-axiom proofs
privately to `LibsignalBinary.Proofs.SpqrV1Sync.GF16Laws`.
-/

public section

namespace CryptoVerification.SpqrV1Sync.GF16Field

open CryptoVerification.LibsignalSpqrV1

instance : Zero GF16 := ⟨GF16.ZERO⟩

instance : One GF16 := ⟨GF16.ONE⟩

instance : Add GF16 := ⟨GF16.add⟩

instance : Mul GF16 := ⟨GF16.mul⟩

/-- Characteristic 2: negation is the identity. -/
instance : Neg GF16 := ⟨id⟩

instance : Sub GF16 := ⟨GF16.sub⟩

/-- Multiplicative inverse `a⁻¹ = GF16.div GF16.ONE a` (sending `0⁻¹` to `0`). -/
instance : Inv GF16 := ⟨fun a => GF16.div GF16.ONE a⟩

instance : Div GF16 := ⟨GF16.div⟩

/-- Mathlib `Field` structure on `GF16` backed by the model operations. -/
instance instField : Field GF16 where
  add_assoc := by exact add_assoc'
  zero_add := by exact zero_add'
  add_zero := by exact add_zero'
  add_comm := by exact add_comm'
  neg_add_cancel := by exact add_self'
  sub_eq_add_neg := fun _ _ => rfl
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc := by exact mul_assoc'
  one_mul := by exact one_mul'
  mul_one := by exact mul_one'
  zero_mul := by exact zero_mul'
  mul_zero := by exact mul_zero'
  mul_comm := by exact mul_comm'
  left_distrib := by exact left_distrib'
  right_distrib := by exact right_distrib'
  exists_pair_ne := ⟨GF16.ZERO, GF16.ONE, by exact zero_ne_one'⟩
  mul_inv_cancel := by exact mul_inv_cancel'
  inv_zero := by exact inv_zero'
  div_eq_mul_inv := by exact div_eq_mul_inv'
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

@[simp] theorem add_eq (a b : GF16) : a + b = GF16.add a b := rfl

@[simp] theorem mul_eq (a b : GF16) : a * b = GF16.mul a b := rfl

@[simp] theorem div_eq (a b : GF16) : a / b = GF16.div a b := rfl

@[simp] theorem zero_eq : (0 : GF16) = GF16.ZERO := rfl

@[simp] theorem one_eq : (1 : GF16) = GF16.ONE := rfl

@[simp] theorem neg_eq (a : GF16) : -a = a := rfl

@[simp] theorem sub_eq (a b : GF16) : a - b = GF16.add a b := rfl

@[simp] theorem inv_eq (a : GF16) : a⁻¹ = GF16.div GF16.ONE a := rfl

end CryptoVerification.SpqrV1Sync.GF16Field

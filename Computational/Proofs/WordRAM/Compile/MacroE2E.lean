/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CompXBExact  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWordAtomic  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileSim  -- proof-setup: allow-public-import

/-! # G5 end-to-end slope constant & codec arithmetic (`MacroE2E`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.MacroE2E

/-- Honest slope of the word-codec macro table at `Kn = 54`: `2 * 15581`. -/
@[expose] def kappa54 : Nat := 31162

theorem codec_const_le (q n cC0 : Nat) : (q + 2) * cC0 ≤ 2 * cC0 * (q + 1) * (n + 1) := by
  have h1 : (q + 2) * cC0 ≤ 2 * (q + 1) * cC0 := Nat.mul_le_mul_right _ (by omega)
  exact (h1.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos n))).trans_eq
    (by rw [Nat.mul_right_comm 2 (q + 1) cC0])

end Computational.Proofs.WordRAM.Compile.MacroE2E

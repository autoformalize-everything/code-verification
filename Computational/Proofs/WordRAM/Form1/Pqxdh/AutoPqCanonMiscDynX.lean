/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscRen  -- proof-setup: allow-public-import

/-!
# `csSup` Bound Compatibility Export (`AutoPqCanonMiscDynX`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).
Retains `csSup_image_le_const` for downstream KeyInd callers.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscDynX

theorem csSup_image_le_const {α : Type} {S : Set α} {f : α → Nat} {c : Nat}
    (hf : ∀ x ∈ S, f x ≤ c) : sSup (f '' S) ≤ c := by
  by_cases hne : (f '' S).Nonempty
  · exact csSup_le hne fun _ ⟨x, hx, hfx⟩ => hfx ▸ hf x hx
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]; exact Nat.zero_le c

end Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscDynX

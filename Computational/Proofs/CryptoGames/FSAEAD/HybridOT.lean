/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.CryptoGames.FSAEAD.HybridWith
public import Computational.Proofs.CryptoGames.FSAEAD.Lazy -- proof-setup: allow-public-import

/-!
# Joint State for OT-CCA Hybrid Steps

**Checked by Lean.**

Defines the joint hybrid and indexed OT-CCA state `JSt` and support-guarded `DEq` bind congruence.
-/

public section

open OracleComp OracleSpec CryptoGames.Lazy

namespace CryptoGames.FSAEAD.Thm5

/-- Joint state pairing the hybrid state with an indexed OT-CCA state. -/
abbrev JSt (CK MK AD M C : Type) := HSt CK MK AD M C × IndexedOtccaState MK AD C

theorem DEq.bind_right_supp {α β : Type} (x : ProbComp α) {f g : α → ProbComp β}
    (h : ∀ a ∈ support x, DEq (f a) (g a)) : DEq (x >>= f) (x >>= g) := fun F => by
  simp only [bind_assoc]
  exact evalDist_bind_congr_of_support x _ _ fun a ha => h a ha F

end CryptoGames.FSAEAD.Thm5

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.MainSecurity.OracleWordRAM

/-!
# Shared `Fig8Atomic` word-budget predicates (`Fig8OpCerts`)

**Not trusted.** Word-budget predicates (`Fig8Budget`, `Fig8LoopBudget`) shared by the OuterDF
CKA/PRNG query-cert layers.
-/

public section

set_option autoImplicit false

open MainSecurity (Fits)

namespace Computational.Proofs.WordRAM.Session.Fig8OpCerts

/-- Word budget for the `Fig8Atomic` operator walkers. -/
@[expose] def Fig8Budget (w K N ℓ : ℕ) : Prop :=
  64 ≤ w ∧ Fits w (768 * (K + ℓ) + N + 16 * w * 64 + 2 ^ 20) ∧ 16 * w * (8 * K + ℓ + 4096) < 2 ^ w

/-- Extra loop budget for `fsRecvExpr` (bounded `maxForwardJumps = 25000` skip loop). -/
@[expose] def Fig8LoopBudget (w K ℓ : ℕ) : Prop :=
  16 * w * (8 * K + ℓ + 2 ^ 20) < 2 ^ w ∧ 768 * (K + ℓ) + 2 ^ 30 < 2 ^ w

end Computational.Proofs.WordRAM.Session.Fig8OpCerts

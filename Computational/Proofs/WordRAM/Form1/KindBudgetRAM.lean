/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.KindFuel  -- proof-setup: allow-public-import transitive signature types

/-!
# Form-1 per-kind budgets within `ramTime` (`KindBudgetRAM`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.KindBudgetRAM

open _root_.MainSecurity (OracleRAMTransducer)
open _root_.MainSecurity.RAMBound (ramTime ramKindIO RAMKindBudget)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels ramKindBudget_two)

/-- **`RAMKindBudget` at `K = 2` within `ramTime cS q n`** (one-stage). -/
theorem ramKindBudget_two_ramTime (P : OracleRAMTransducer) (a b w n q cS : Nat)
    (counts : Fin 2 → Nat) {M cF ca cb XF Xa Xb : Nat} (hM : M ≤ 65536)
    (hfix : P.tInit + P.tFin ≤ M * cF + XF)
    (ha : a ≤ M * ca + Xa) (hb : b ≤ M * cb + Xb)
    (hcost : cF + counts 0 * ca + counts 1 * cb ≤ cS)
    (hio : XF + counts 0 * (Xa + ramKindIO w n) + counts 1 * (Xb + ramKindIO w n) ≤
      1024 * ((q + 1) * (n + 1)) + 1024) :
    RAMKindBudget (withKindFuels P [a, b]) w n 2 counts (ramTime cS q n) := by
  refine ramKindBudget_two P a b w n counts _ ?_
  have h0 := Nat.mul_le_mul_left (counts 0) (Nat.add_le_add_right ha (ramKindIO w n))
  have h1 := Nat.mul_le_mul_left (counts 1) (Nat.add_le_add_right hb (ramKindIO w n))
  have hc : M * cF + counts 0 * (M * ca) + counts 1 * (M * cb) ≤ 65536 * cS := by
    rw [show M * cF + counts 0 * (M * ca) + counts 1 * (M * cb) =
      M * (cF + counts 0 * ca + counts 1 * cb) by ring]
    exact Nat.mul_le_mul hM hcost
  have e0 : counts 0 * (M * ca + Xa + ramKindIO w n) =
      counts 0 * (M * ca) + counts 0 * (Xa + ramKindIO w n) := by ring
  have e1 : counts 1 * (M * cb + Xb + ramKindIO w n) =
      counts 1 * (M * cb) + counts 1 * (Xb + ramKindIO w n) := by ring
  have e2 : ramTime cS q n = 65536 * cS + 1024 * ((q + 1) * (n + 1)) + 1024 := rfl
  rw [e2]; omega

/-- `ramKindIO w n ≤ 18 (n + 1)` for `64 ≤ w`, `512 ≤ n`. -/
theorem ramKindIO_le (w n : Nat) (hw : 64 ≤ w) (hn : 512 ≤ n) : ramKindIO w n ≤ 18 * (n + 1) := by
  have h1 : n / w ≤ n / 64 := Nat.div_le_div_left hw (by norm_num)
  have h2 : 64 * (n / 64) ≤ n := Nat.mul_div_le n 64
  simp only [ramKindIO, MainSecurity.runnerIOK]; omega

/-- **The I/O side condition `hio` for linearly `n`-scaled extra fuels.** -/
theorem hio_of_scaled (w n q : Nat) (counts : Fin 2 → Nat) {XF Xa Xb kF kF0 kA kB : Nat}
    (hw : 64 ≤ w) (hn : 512 ≤ n) (hc0 : counts 0 ≤ q) (hc1 : counts 1 ≤ q)
    (hXF : XF ≤ kF * ((q + 1) * (n + 1)) + kF0) (hXa : Xa ≤ kA * (n + 1))
    (hXb : Xb ≤ kB * (n + 1)) (hk : kF + kA + kB + 36 ≤ 1024) (hk0 : kF0 ≤ 1024) :
    XF + counts 0 * (Xa + ramKindIO w n) + counts 1 * (Xb + ramKindIO w n) ≤
      1024 * ((q + 1) * (n + 1)) + 1024 := by
  have hio := ramKindIO_le w n hw hn
  have ha : counts 0 * (Xa + ramKindIO w n) ≤ q * ((kA + 18) * (n + 1)) :=
    Nat.mul_le_mul hc0 (by rw [Nat.add_mul]; omega)
  have hb : counts 1 * (Xb + ramKindIO w n) ≤ q * ((kB + 18) * (n + 1)) :=
    Nat.mul_le_mul hc1 (by rw [Nat.add_mul]; omega)
  have hq : q * ((kA + 18) * (n + 1)) + q * ((kB + 18) * (n + 1)) ≤
      (kA + kB + 36) * ((q + 1) * (n + 1)) := by
    rw [show q * ((kA + 18) * (n + 1)) + q * ((kB + 18) * (n + 1)) =
      (kA + kB + 36) * (q * (n + 1)) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_succ q))
  have hK := Nat.mul_le_mul_right ((q + 1) * (n + 1)) hk
  have e3 : kF * ((q + 1) * (n + 1)) + (kA + kB + 36) * ((q + 1) * (n + 1)) =
      (kF + kA + kB + 36) * ((q + 1) * (n + 1)) := by ring
  omega

end Computational.Proofs.WordRAM.Form1.KindBudgetRAM

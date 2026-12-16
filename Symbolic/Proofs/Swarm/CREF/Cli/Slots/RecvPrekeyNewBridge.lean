/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.LegacyFromInit.Statement

/-!
# Non-Empty Coin Guard for Fresh Pre-Key `recv`

Proves that a 32-byte coin list is non-empty.
-/

public section

set_option autoImplicit false

namespace Symbolic.Swarm.CREF.Cli.Slots

theorem coins_ne_nil_of_len_32 {coins : DY.Libsignal.HwBytes} (hlen : coins.length = 32) :
    coins ≠ [] := by
  intro h; rw [h] at hlen; cases hlen

end Symbolic.Swarm.CREF.Cli.Slots

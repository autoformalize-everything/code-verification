/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.BV.FlagsCore
public import Arm64.Trusted.ISA.Eval

/-!
# Condition Flag Characterizations (`ProofLib.BV.Flags`)

- **Layer / Role**: Untrusted proof infrastructure (`ProofLib:Proof`, compatibility barrel).
- **Purpose**: Re-exports all architecture-neutral `AddWithCarry`, symbolic flag carrier
  (`subPState`, `addPState`, `adcVal`, `adcPState`, `sbcVal`, `sbcPState`, `logicalPState`),
  and `@[simp]` `ConditionHolds` characterizations from `ProofLib.BV.FlagsCore` alongside
  `Arm64.Trusted.ISA.Eval`.
-/

public section

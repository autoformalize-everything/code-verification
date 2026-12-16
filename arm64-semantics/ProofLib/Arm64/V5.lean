/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V5
public import ProofLib.Arm64.V5.Arm64Bridge
public import ProofLib.Arm64.V5.Arm64RawStep

/-!
# AArch64 ProofLib V5 Umbrella (`ProofLib.Arm64.V5`)

Single root module for `ProofLibArm64V5` inside `ProofLib/Arm64`, re-exporting
`ProofLib.Core.V5` (`CorePureEval`, Tier 0 `MidProg`, Tier 1 `Mem2Reg` + `BufReaches`)
and the consolidated AArch64 bridge (`ProofLib.Arm64.V5.Arm64Bridge`).

See [`V5/COOKBOOK.md`](V5/COOKBOOK.md) for the tier selection guide, tactic reference, and
V1/V2/V4 `FnSpecAt`/`AbiCallOk` composition recipes.
-/

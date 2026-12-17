/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Surface.FileBytes
public meta import AsmCore.Surface.FileBytes

/-!
# Compile-Time SHA-256-Pinned File Elaborator `file_bytes%` (`Arm64.Trusted.Surface.FileBytes`)

- **Layer / Role**: `Arm64` Trusted Surface Specification Support (`Role::Spec`, definitions and
  elaboration-time file loader only, 0 theorems).
- **Purpose & Key Exports**: Re-exports `elabFileBytes` and the `file_bytes% "path" sha256 "<hex>"`
  term elaborator from `AsmCore.Surface.FileBytes` under `Arm64.Process`.
-/

@[expose] public meta section

namespace Arm64.Process
export AsmCore.Process (elabFileBytes elabFileBytesTerm)
end Arm64.Process

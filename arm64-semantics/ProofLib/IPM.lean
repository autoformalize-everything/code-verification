/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.IPM.CorePkg
public import ProofLib.IPM.Arm64
public meta import ProofLib.IPM.CorePkg
public meta import ProofLib.IPM.Arm64

/-!
# Deterministic Iris Proof Mode Umbrella (`ProofLib.IPM`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, `0` TCB edits).
- Re-exports the architecture-neutral IPM stack (`ProofLib.IPM.CorePkg`) together with the
  AArch64 `AtomSep.SepProp` instantiation and registration (`ProofLib.IPM.Arm64`).
  Architecture-neutral and non-ARM64 backends should import `ProofLib.IPM.CorePkg` directly.
-/

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Io.DefaultReadToEndStep

/-!
# `std::io::default_read_to_end::<Stdin>` Initial `ReadMaxInv` Helper (`DefaultReadToEndRead`)

Provides `ReadMaxInv_init` for `default_read_to_end::<sys::stdio::unix::Stdin>`.
The machine-code proof itself lives in ProofLib V4 (`DefaultReadToEndV4`, `DefaultReadToEndV4Wp`,
and `DefaultReadToEnd`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

theorem ReadMaxInv_init {cap : Nat} (h : cap ≤ 32) : ReadMaxInv cap 8192#64 :=
  Or.inl ⟨h, rfl⟩

end VerifiedLibraries.RustStd

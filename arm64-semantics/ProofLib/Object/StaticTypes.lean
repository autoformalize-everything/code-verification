/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Object.StaticTypesCore
public import ProofLib.Object.Types

/-!
# Declarative Static ELF64 Carving Descriptors (`ProofLib.Object.StaticTypes`)

- **Layer / Role**: Untrusted proof infrastructure (`ProofLib.Object`, thin compatibility facade
  re-exporting `ProofLib.Object.StaticTypesCore`).
- **Purpose & Key Exports**: Re-exports `StaticAtomKind`, `StaticAtomEntry`, and
  `StaticElfConfig` in `AtomSep.ObjLink` and `Carbon.ObjLink` for generated `<Prefix>Placement.lean`
  modules and `elab_static_carve`.
-/

public section


end

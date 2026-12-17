/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Surface.IncludeBytes
public meta import AsmCore.Surface.IncludeBytes

/-!
# Compile-Time Binary Slice Elaborator (`Arm64.Trusted.Surface.IncludeBytes`)

Re-exports `include_bytes% "path" off len`, `IncludeBytes.cons16`, and the `IncludeBytes.*`
`Expr` helpers from `AsmCore.Surface.IncludeBytes` under `Arm64`.
-/

@[expose] public section

namespace Arm64.IncludeBytes
export AsmCore.IncludeBytes (cons16)
end Arm64.IncludeBytes

meta section

namespace Arm64.IncludeBytes
export AsmCore.IncludeBytes (
  read bv8Exprs toListExpr bv64Expr listExpr chunkSize toCons16TailExpr elabBytes
)
end Arm64.IncludeBytes

namespace Arm64
export AsmCore (includeBytesCache elabIncludeBytes)
end Arm64

end
end

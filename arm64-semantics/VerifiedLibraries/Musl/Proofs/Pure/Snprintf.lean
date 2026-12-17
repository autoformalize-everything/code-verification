/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure

/-!
# Pure Musl `snprintf` Format Models (`VerifiedLibraries.Musl.Proofs.Pure.Snprintf`)

ISA-free pure models for bounded musl `snprintf` formatting:
- `hexUpperByte`: uppercase ASCII hexadecimal digit (`'0'..'9'`, `'A'..'F'`) for `n < 16`
- `u04XFmtBytes`: NUL-terminated 9-byte format string `"<U+%.4X>\0"`
- `u04XBodyBytes` / `u04XBytes`: formatted 8-byte body `"<U+00XX>"` and 9-byte NUL-terminated
  result `"<U+00XX>\0"` for control characters `c.toNat ≤ 0x1F`

Imports **only** `ProofLib.Pure` (`pure-import-boundary`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Pure

public section

/-- Uppercase ASCII hexadecimal digit (`'0'..'9'`, `'A'..'F'`) for `n < 16`. -/
@[expose] def hexUpperByte (n : Nat) : BitVec 8 :=
  if n < 10 then BitVec.ofNat 8 (0x30 + n) else BitVec.ofNat 8 (0x41 + (n - 10))

/-- The 9-byte NUL-terminated format string `"<U+%.4X>\0"`. -/
@[expose] def u04XFmtBytes : List (BitVec 8) :=
  [0x3c#8, 0x55#8, 0x2b#8, 0x25#8, 0x2e#8, 0x34#8, 0x58#8, 0x3e#8, 0x00#8]

/-- The 8 formatted ASCII bytes `"<U+00XX>"` (without trailing NUL) for `c.toNat ≤ 0x1F`. -/
@[expose] def u04XBodyBytes (c : BitVec 32) : List (BitVec 8) :=
  [0x3c#8, 0x55#8, 0x2b#8, 0x30#8, 0x30#8,
   hexUpperByte (c.toNat / 16), hexUpperByte (c.toNat % 16), 0x3e#8]

/-- The 9-byte NUL-terminated result `"<U+00XX>\0"` written by `snprintf(buf, 9, "<U+%.4X>", c)`. -/
@[expose] def u04XBytes (c : BitVec 32) : List (BitVec 8) :=
  u04XBodyBytes c ++ [0x00#8]

theorem u04XBodyBytes_length (c : BitVec 32) : (u04XBodyBytes c).length = 8 := rfl

theorem u04XBytes_length (c : BitVec 32) : (u04XBytes c).length = 9 := rfl

end

end VerifiedLibraries.Musl.Pure

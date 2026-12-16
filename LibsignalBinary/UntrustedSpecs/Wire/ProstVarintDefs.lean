/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

/-!
# Untrusted Spec Definitions for `prost` 0.14.4 Varint Decoding

**Checked by Lean.** Pure zero-dependency reference semantics (`varintSlowAux`, `varintSlow`) for
compiled `prost` 0.14.4 `prost::encoding::varint::decode_varint_slow::<&mut &[u8]>`. Kept in a
standalone zero-import leaf so downstream ARM64/SPQR varint proofs do not pull in Mathlib.
-/

public section

namespace CryptoVerification.LibsignalTripleRatchet

/-- prost's `decode_varint_slow` on the bytes `l` (at most the first 10 are read): the value and
the number of bytes read, or `none` (`InvalidVarint`). `count` is the number of bytes read so far
and `acc` the value so far (`varint.rs:159–171`). -/
@[expose] def varintSlowAux : Nat → BitVec 64 → List (BitVec 8) → Option (BitVec 64 × Nat)
  | _, _, [] => none
  | count, acc, b :: rest =>
    let acc := acc ||| ((b &&& 0x7f#8).zeroExtend 64 <<< (7 * count))
    if b.toNat ≤ 0x7f then
      if count = 9 ∧ 2 ≤ b.toNat then none else some (acc, count + 1)
    else varintSlowAux (count + 1) acc rest

/-- prost's `decode_varint_slow` on a buffer whose first `min(10, remaining)` bytes are `l`. -/
@[expose] def varintSlow (l : List (BitVec 8)) : Option (BitVec 64 × Nat) :=
  varintSlowAux 0 0#64 (l.take 10)

end CryptoVerification.LibsignalTripleRatchet

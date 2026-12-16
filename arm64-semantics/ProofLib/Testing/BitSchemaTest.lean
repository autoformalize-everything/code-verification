/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Solvers

/-!
# Regression & Axiom-Hygiene Tests for `BitSchema` & `bit_schema_solve` (`ProofLib.Testing.BitSchemaTest`)

- **Layer / Role**: Untrusted tactic regression test suite (`ProofLib:Testing`).
- **Purpose**: Exercises declarative `BitSchema` combinators (fixed-width `BitVec`/nat fields,
  length-prefixed and delimited `List Bool` / `List (BitVec 8)` payloads, `Prod`, `Option`, `Sum`,
  `iso`, `refine`), prefix-free roundtrip, exact/bounded length, chained prefix uniqueness /
  injectivity, bridge to `cursor_solve`/`list_solve`/`bound_solve`, negative `#guard_msgs`, and
  `std3`-only axioms.
-/

set_option autoImplicit false

public section

namespace ProofLib.Testing.BitSchemaTest

open AtomSep.Solvers

/-! ## 1. Composed Bit & Byte Wire Schemas -/

def pktSchema : BitSchema Bool (BitVec 8 × Option (BitVec 16) × (Nat ⊕ List (BitVec 8))) :=
  (BitSchema.bitVec 8).prod
    ((BitSchema.bitOption (BitSchema.bitVec 16)).prod
      (BitSchema.bitSum BitSchema.framedNat (BitSchema.bitList (BitSchema.bitVec 8))))

def byteMsgSchema : BitSchema (BitVec 8) (BitVec 8 × List (BitVec 8)) :=
  BitSchema.byte.prod (BitSchema.listDelim 0#8 1#8 (by decide) BitSchema.byte)

def lenPrefixedBitsSchema : BitSchema Bool (List Bool) :=
  BitSchema.listPrefixed BitSchema.framedNat BitSchema.bool

/-! ## 2. Prefix-Free Roundtrip Tests -/

theorem pkt_roundtrip (p : BitVec 8 × Option (BitVec 16) × (Nat ⊕ List (BitVec 8)))
    (rest : List Bool) :
    pktSchema.decode (pktSchema.encode p ++ rest) = some (p, rest) := by
  bit_schema_solve

theorem len_prefixed_bits_roundtrip (bs rest : List Bool) :
    lenPrefixedBitsSchema.decode (lenPrefixedBitsSchema.encode bs ++ rest) = some (bs, rest) := by
  bit_schema_solve

theorem byte_msg_decode_full (m : BitVec 8 × List (BitVec 8)) :
    byteMsgSchema.decode (byteMsgSchema.encode m) = some (m, []) := by
  bit_schema_solve

/-! ## 3. Exact & Bounded Encoded Lengths -/

theorem fixed_header_exact_len :
    ((BitSchema.bitVec 8).prod ((BitSchema.bitVec 16).prod (BitSchema.fixedNat 32))).FixedLen 56 := by
  bit_schema_solve

theorem pkt_some_bytes_len (tag : BitVec 8) (hdr : BitVec 16) (bs : List (BitVec 8)) :
    (pktSchema.encode (tag, some hdr, .inr bs)).length = 8 + 17 + (9 * bs.length + 2) := by
  have hbytes := BitSchema.listDelim_length_of_fixedLen false true (by decide)
    (BitSchema.bitVec_fixedLen 8) bs
  bit_schema_solve [pktSchema, hbytes]

theorem pkt_none_nat_bound (tag : BitVec 8) (n : Nat) (hn : n < 2 ^ 60) :
    (pktSchema.encode (tag, none, .inl n)).length ≤ 132 := by
  bit_schema_solve [pktSchema]

theorem len_prefixed_bits_len_bound (bs : List Bool) (h : bs.length < 2 ^ 16) :
    (lenPrefixedBitsSchema.encode bs).length ≤ 34 + bs.length := by
  have h1 := BitSchema.listPrefixed_length_of_fixedLen BitSchema.framedNat
    (BitSchema.atom_fixedLen (γ := Bool)) bs
  bit_schema_solve [lenPrefixedBitsSchema, h1]

/-! ## 4. Chained Prefix Uniqueness & Injectivity -/

theorem chained_prefix_unique (a₁ a₂ : BitVec 8) (n₁ n₂ : Nat) (r₁ r₂ : List Bool)
    (h : (BitSchema.bitVec 8).encode a₁ ++ BitSchema.framedNat.encode n₁ ++ r₁ =
         (BitSchema.bitVec 8).encode a₂ ++ BitSchema.framedNat.encode n₂ ++ r₂) :
    a₁ = a₂ ∧ n₁ = n₂ ∧ r₁ = r₂ := by
  bit_schema_solve

theorem pkt_encode_injective (p₁ p₂ : BitVec 8 × Option (BitVec 16) × (Nat ⊕ List (BitVec 8)))
    (h : pktSchema.encode p₁ = pktSchema.encode p₂) :
    p₁ = p₂ := by
  bit_schema_solve

/-! ## 5. Struct `iso` Adapter & `EncCursor` / `ListSlice` Bridge -/

structure MiniHdr where
  ver : BitVec 8
  flags : BitVec 8
  deriving DecidableEq

def miniHdrSchema : BitSchema Bool MiniHdr :=
  ((BitSchema.bitVec 8).prod (BitSchema.bitVec 8)).iso
    (fun h => (h.ver, h.flags))
    (fun p => ⟨p.1, p.2⟩)
    (fun _ => rfl)

theorem miniHdr_fixed_and_take (h : MiniHdr) (rest : List Bool) :
    (miniHdrSchema.encode h).length = 16 ∧
    (miniHdrSchema.encode h ++ rest).take 16 = miniHdrSchema.encode h := by
  constructor
  · bit_schema_solve [miniHdrSchema]
  · bit_schema_solve [miniHdrSchema]

/-! ## 6. Negative Test (`#guard_msgs`) -/

/--
error: bit_schema_solve: could not close goal
  a = b
-/
#guard_msgs in
example (a b : BitVec 8) : a = b := by
  bit_schema_solve

/-! ## 7. Strict Axiom Cone Audit (`std3`-only, Zero `ofReduceBool`) -/

/--
info: 'ProofLib.Testing.BitSchemaTest.pkt_roundtrip' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms pkt_roundtrip

/--
info: 'ProofLib.Testing.BitSchemaTest.chained_prefix_unique' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms chained_prefix_unique

end ProofLib.Testing.BitSchemaTest

end

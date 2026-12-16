/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Wire

/-!
# Sealed Combinator Wire Codecs (`MathSpec.WireCodec`)

**Checked by Lean.** Opt-in sealed bidirectional wire codec combinator specification
(`Enc β α`) and concrete protobuf / SPQR wire codec instances; not imported by promoted headlines.

Provides:
* `Enc β α`: paired total encoder `α → List β` and prefix-parsing decoder
  `List β → Option (α × List β)`;
* `LawfulEnc E`: universal round-trip contract `E.decode (E.encode a ++ rest) = some (a, rest)`;
* Compositional combinators `Enc.pure`, `Enc.elem`, `Enc.constBytes`, `Enc.fixedBytes`, `Enc.seq`,
  `Enc.bind`, `Enc.guard`;
* Concrete codec instantiations `protoVarint`, `protoKey`, `protoLengthDelimited`, `spqrVarint`,
  and `spqrNonEmptyPreamble`.

Machine-checked `LawfulEnc` proofs and exact equivalences to
`LibsignalProtoCodec.{encodeVarint, decodeVarint, encodeKey, decodeKey}` and
`LibsignalSpqrV1.{encode_varint, decode_varint, msg_preamble}` live in
`LibsignalBinary/Proofs/SpecLemmas/MathSpec/WireCodec.lean`.
-/

set_option autoImplicit false

@[expose] public section

namespace CryptoVerification.MathSpec.WireCodec

open CryptoVerification.LibsignalProtoCodec (
  WireType decodeVarint encodeVarint decodeKey encodeKey
)
open CryptoVerification.LibsignalSpqrV1 (
  encode_varint decodeVarintLoop
)

/-- Sealed bidirectional streaming codec pairing a total encoder with a prefix-consuming decoder. -/
structure Enc (β α : Type) where
  encode : α → List β
  decode : List β → Option (α × List β)

/-- Round-trip soundness contract for a streaming codec `E : Enc β α`: decoding any encoded value
followed by an arbitrary suffix `rest` recovers the value and exact unconsumed suffix. -/
structure LawfulEnc {β α : Type} (E : Enc β α) : Prop where
  decode_encode : ∀ (a : α) (rest : List β), E.decode (E.encode a ++ rest) = some (a, rest)

namespace Enc

/-- Constant/unit codec emitting no tokens and consuming none. -/
def pure {β α : Type} (a : α) : Enc β α where
  encode _ := []
  decode bs := some (a, bs)

/-- Single-token identity codec (`Enc β β`). -/
def elem {β : Type} : Enc β β where
  encode b := [b]
  decode
    | [] => none
    | b :: rest => some (b, rest)

/-- Exact constant-prefix codec verifying a literal token sequence `tag`. -/
def constBytes {β : Type} [DecidableEq β] (tag : List β) : Enc β Unit where
  encode _ := tag
  decode bs :=
    if bs.take tag.length = tag then some ((), bs.drop tag.length) else none

/-- Fixed-length `n`-token vector codec. -/
def fixedBytes {β : Type} (n : Nat) : Enc β (List.Vector β n) where
  encode v := v.toList
  decode bs :=
    if h : n ≤ bs.length then
      some (⟨bs.take n, by simp [h]⟩, bs.drop n)
    else none

/-- Sequential product codec `E₁ ⊗ E₂` (encoding concatenates; decoding threads the remainder). -/
def seq {β α₁ α₂ : Type} (E₁ : Enc β α₁) (E₂ : Enc β α₂) : Enc β (α₁ × α₂) where
  encode p := E₁.encode p.1 ++ E₂.encode p.2
  decode bs := do
    let (a₁, rest₁) ← E₁.decode bs
    let (a₂, rest₂) ← E₂.decode rest₁
    some ((a₁, a₂), rest₂)

/-- Dependent sequential codec `Σ a : α, B a` (e.g. length-prefixed frames). -/
def bind {β α : Type} {B : α → Type} (E₁ : Enc β α) (E₂ : (a : α) → Enc β (B a)) :
    Enc β (Sigma B) where
  encode s := E₁.encode s.1 ++ (E₂ s.1).encode s.2
  decode bs := do
    let (a, rest₁) ← E₁.decode bs
    let (b, rest₂) ← (E₂ a).decode rest₁
    some (⟨a, b⟩, rest₂)

/-- Predicate-guarded codec restricting valid decoded values to `{a // P a}`. -/
def guard {β α : Type} (E : Enc β α) (P : α → Prop) [DecidablePred P] :
    Enc β {a : α // P a} where
  encode s := E.encode s.val
  decode bs := do
    let (a, rest) ← E.decode bs
    if h : P a then some (⟨a, h⟩, rest) else none

end Enc

/-! ## Concrete Protobuf & SPQR Wire Codec Instantiations -/

/-- Protobuf unsigned 64-bit LEB128 varint codec (`LibsignalProtoCodec`). -/
def protoVarint : Enc (BitVec 8) (BitVec 64) where
  encode := encodeVarint
  decode := decodeVarint

/-- Protobuf field key `(tag, wireType)` codec (`LibsignalProtoCodec`). -/
def protoKey : Enc (BitVec 8) (Nat × WireType) where
  encode p := encodeKey p.1 p.2
  decode := decodeKey

/-- Protobuf length-delimited byte-slice codec (varint length prefix followed by payload bytes). -/
def protoLengthDelimited : Enc (BitVec 8) (List (BitVec 8)) where
  encode payload := encodeVarint (BitVec.ofNat 64 payload.length) ++ payload
  decode bs := do
    let (lenBv, rest) ← decodeVarint bs
    let n := lenBv.toNat
    if n ≤ rest.length then some (rest.take n, rest.drop n) else none

/-- SPQR unsigned 64-bit LEB128 varint codec (`LibsignalSpqrV1.Wire`). -/
def spqrVarint : Enc (BitVec 8) (BitVec 64) where
  encode v := encode_varint v []
  decode bs := decodeVarintLoop 0 0#64 bs

/-- Non-empty SPQR message preamble fields `(version, epoch ≠ 0, index < 2^32)`. -/
structure SpqrPreambleFields where
  version : BitVec 8
  epoch : { e : BitVec 64 // e ≠ 0#64 }
  index : { i : BitVec 64 // i.toNat < 2 ^ 32 }
  deriving DecidableEq

/-- Compositional sealed codec for non-empty SPQR message preambles (`version || epoch || index`),
built purely from `Enc.elem`, `spqrVarint`, `Enc.guard`, and `Enc.seq`. -/
def spqrNonEmptyPreamble : Enc (BitVec 8) SpqrPreambleFields :=
  let raw :=
    Enc.seq Enc.elem
      (Enc.seq (Enc.guard spqrVarint (fun e => e ≠ 0#64))
               (Enc.guard spqrVarint (fun i => i.toNat < 2 ^ 32)))
  { encode p := raw.encode (p.version, (p.epoch, p.index))
    decode bs := (raw.decode bs).map fun ((v, (e, i)), rest) => (⟨v, e, i⟩, rest) }

end CryptoVerification.MathSpec.WireCodec

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Specifications.Model.EquationalTheory.TrWireMsg
public import DY.Bytes.AttackerKnowledgeTheorem

public section

set_option autoImplicit false

/-!
# Destructor and attacker-knowledge lemmas for `TrWire`

Proves `trWireMsgFields?` round-trip and inversion and attacker-knowledge introduction and
projection rules for `trWireMsg`.
-/

namespace DY.TrWire

section Constructors

variable [BytesFunctor] [BytesFunctor.Has SubF]

theorem trWireMsgFields?_trWireMsg (v : UInt8) (rk : Bytes) (c pc : UInt32) (ct pq : Bytes)
    (ev : EncodingVariation) :
    trWireMsgFields? (trWireMsg v rk c pc ct pq ev) = some ⟨v, rk, c, pc, ct, pq, ev⟩ := by
  simp only [trWireMsgFields?, trWireMsg]
  grind

theorem trWireMsg_of_fields? {b : Bytes} {x : TrWireMsg.SubF Bytes}
    (h : trWireMsgFields? b = some x) :
    b = trWireMsg x.version x.senderRatchetKey x.counter x.previousCounter x.ciphertext
      x.pqRatchet x.encodingVariation := by
  have := Bytes.pack_view? TrWireMsg.SubF b
  simp only [trWireMsgFields?] at h
  simp only [h] at this
  exact this.symm

end Constructors

section AttackerKnowledge

variable [BytesFunctor] [BytesFunctor.Has SubF]
variable [ExecTraceTypes] [BaseAttackerKnowledge]
variable [AttackerKnowledge] [AttackerKnowledge.Has attackerKnowledge]

theorem attacker_knows_trWireMsg (v : UInt8) (rk : Bytes) (c pc : UInt32) (ct pq : Bytes)
    (ev : EncodingVariation) (tr : ExecTrace) :
    rk.AttackerKnows tr → ct.AttackerKnows tr → pq.AttackerKnows tr →
    (trWireMsg v rk c pc ct pq ev).AttackerKnows tr := fun h1 h2 h3 =>
  Bytes.AttackerKnows.prove trWireMsg.attackerKnowledge _ tr ⟨⟨v, rk, c, pc, ct, pq, ev⟩, rfl, h1, h2, h3⟩

theorem attacker_knows_trWireMsg_args (v : UInt8) (rk : Bytes) (c pc : UInt32) (ct pq : Bytes)
    (ev : EncodingVariation) (tr : ExecTrace) (h : (trWireMsg v rk c pc ct pq ev).AttackerKnows tr) :
    rk.AttackerKnows tr ∧ ct.AttackerKnows tr ∧ pq.AttackerKnows tr :=
  have arg : ∀ out, (out = rk ∨ out = ct ∨ out = pq) → out.AttackerKnows tr := fun out hout =>
    Bytes.AttackerKnows.prove trWireMsgArg.attackerKnowledge _ tr ⟨⟨v, rk, c, pc, ct, pq, ev⟩, h, hout⟩
  ⟨arg _ (by simp), arg _ (by simp), arg _ (by simp)⟩

end AttackerKnowledge

end DY.TrWire

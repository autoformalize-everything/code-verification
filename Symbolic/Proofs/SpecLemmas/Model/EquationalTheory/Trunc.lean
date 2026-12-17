/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Specifications.Model.EquationalTheory.Trunc
public import DY.Bytes.AttackerKnowledgeTheorem

/-!
# Truncation Equational Theory Lemmas

Symbolic injectivity, length, and attacker-knowledge lemmas for 8-byte truncation `DY.Trunc.trunc8`.
-/

public section

namespace DY.Trunc

section Constructors

variable [BytesFunctor] [BytesFunctor.Has SubF]

theorem trunc8_inj (inp1 inp2 : Bytes) : trunc8 inp1 = trunc8 inp2 → inp1 = inp2 := by
  simp only [trunc8]
  grind

@[simp]
theorem length_trunc8 [BytesLength] [BytesLength.Has SubF.length] (inp : Bytes) :
    Bytes.length (trunc8 inp) = Nat.min inp.length trunc8Length := by
  simp only [trunc8]
  grind [Trunc8.SubF.length]

end Constructors

section AttackerKnowledge

variable [BytesFunctor] [BytesFunctor.Has SubF]
variable [ExecTraceTypes] [BaseAttackerKnowledge]
variable [AttackerKnowledge] [AttackerKnowledge.Has attackerKnowledge]

theorem attacker_knows_trunc8 (inp : Bytes) (tr : ExecTrace) :
    inp.AttackerKnows tr → (trunc8 inp).AttackerKnows tr := by
  intro h_inp
  apply Bytes.AttackerKnows.prove trunc8.attackerKnowledge
  simp only [trunc8.attackerKnowledge]
  grind

end AttackerKnowledge

end DY.Trunc

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Specifications.Model.EquationalTheory.SymEnc
public import DY.Bytes.AttackerKnowledgeTheorem

/-!
# Equational and attacker-knowledge lemmas for `SymEnc`

Proves decryption round-trip and inversion (`symDec_symEnc`, `symDec_eq_some`) and
attacker-knowledge closure (`attacker_knows_symEnc`, `attacker_knows_symDec`).
-/

public section

namespace DY.SymEnc

section Constructors

variable [BytesFunctor] [BytesFunctor.Has SubF]

theorem symDec_symEnc (key iv msg : Bytes) : symDec key iv (symEnc key iv msg) = some msg := by
  simp only [symEnc, symDec]
  grind

theorem symDec_eq_some (key iv ct msg : Bytes) :
    symDec key iv ct = some msg → ct = symEnc key iv msg := by
  simp only [symEnc, symDec]
  split
  · rename_i key' iv' msg' heq
    have := Bytes.pack_view? Enc.SubF ct
    simp only [heq] at this
    split <;> grind
  · grind

end Constructors

section AttackerKnowledge

variable [BytesFunctor] [BytesFunctor.Has SubF]
variable [ExecTraceTypes] [BaseAttackerKnowledge]
variable [AttackerKnowledge] [AttackerKnowledge.Has attackerKnowledge]

theorem attacker_knows_symEnc (key iv msg : Bytes) (tr : ExecTrace) :
    key.AttackerKnows tr → iv.AttackerKnows tr → msg.AttackerKnows tr →
    (symEnc key iv msg).AttackerKnows tr := by
  intro h_key h_iv h_msg
  apply Bytes.AttackerKnows.prove symEnc.attackerKnowledge
  simp only [symEnc.attackerKnowledge]
  grind

theorem attacker_knows_symDec (key iv ct msg : Bytes) (tr : ExecTrace) :
    key.AttackerKnows tr → iv.AttackerKnows tr → ct.AttackerKnows tr →
    symDec key iv ct = some msg → msg.AttackerKnows tr := by
  intro h_key h_iv h_ct h_dec
  apply Bytes.AttackerKnows.prove symDec.attackerKnowledge
  exact ⟨key, iv, ct, h_dec.symm, h_key, h_iv, h_ct⟩

end AttackerKnowledge

end DY.SymEnc

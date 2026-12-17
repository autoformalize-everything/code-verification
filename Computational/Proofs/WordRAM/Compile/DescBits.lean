/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.MainSecurity.OracleWordRAM
public import Computational.Proofs.IntermediateSpecs.ReductionDsl.Core

/-! # Description length of compiled word-RAM programs (`DescBits`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.DescBits

open _root_.MainSecurity (natToBits natFieldBits RAMInstr RAMProgram ramInstrBits ramProgramBits)
open _root_.ReductionDsl (bits)

/-! ## 1. `natToBits` / `natFieldBits` / `bits` -/

theorem natToBits_length_le_iff (n m : Nat) : (natToBits n).length ≤ m ↔ n < 2 ^ m := by
  induction n using Nat.strongRecOn generalizing m with
  | ind n ih =>
    cases n with
    | zero => simp [natToBits]
    | succ k =>
      rw [natToBits, List.length_cons]
      have hdiv : (k + 1) / 2 < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by omega)
      cases m with
      | zero => simp
      | succ m =>
        have h := ih ((k + 1) / 2) hdiv m
        rw [Nat.pow_succ]; constructor <;> intro hl <;> [have := h.1 (by omega); have := h.2 (by omega)] <;> omega

theorem natToBits_length_mono {n n' : Nat} (h : n ≤ n') :
    (natToBits n).length ≤ (natToBits n').length :=
  (natToBits_length_le_iff n _).2 (Nat.lt_of_le_of_lt h ((natToBits_length_le_iff n' _).1 le_rfl))

theorem natToBits_length_two_pow (k : Nat) : (natToBits (2 ^ k)).length = k + 1 := by
  apply le_antisymm
  · exact (natToBits_length_le_iff _ _).2 (Nat.pow_lt_pow_right (by decide) (by omega))
  · by_contra hc; have := (natToBits_length_le_iff (2 ^ k) k).1 (by omega); omega

theorem lt_two_pow_bits (n : Nat) : n < 2 ^ bits n := Nat.lt_pow_succ_log_self (by decide) n

theorem one_le_bits (n : Nat) : 1 ≤ bits n := by unfold bits; omega

theorem natToBits_length_le_bits (n : Nat) : (natToBits n).length ≤ bits n :=
  (natToBits_length_le_iff n _).2 (lt_two_pow_bits n)

theorem bits_mono {n n' : Nat} (h : n ≤ n') : bits n ≤ bits n' :=
  Nat.add_le_add_right (Nat.log_mono_right h) 1

theorem bits_two_pow (k : Nat) : bits (2 ^ k) = k + 1 := by unfold bits; rw [Nat.log_pow (by decide)]

theorem natFieldBits_mono {n n' : Nat} (h : n ≤ n') : natFieldBits n ≤ natFieldBits n' := by
  unfold natFieldBits; have := natToBits_length_mono h; omega

theorem natFieldBits_le_bits (n : Nat) : natFieldBits n ≤ 2 * bits n + 2 := by
  unfold natFieldBits; have := natToBits_length_le_bits n; omega

theorem natFieldBits_two_pow (k : Nat) : natFieldBits (2 ^ k) = 2 * k + 4 := by
  unfold natFieldBits; rw [natToBits_length_two_pow]; omega

/-! ## 2. Field bounds & program description bits -/

variable {r : Nat}

@[expose] def InstrFieldsLe (N : Nat) : RAMInstr r → Prop
  | .const d v => d.val ≤ N ∧ v ≤ N
  | .copy d s | .load d s | .store d s | .rand d s | .halt d s => d.val ≤ N ∧ s.val ≤ N
  | .bin _ d i j => d.val ≤ N ∧ i.val ≤ N ∧ j.val ≤ N
  | .jump t => t ≤ N
  | .branch (.eq i j) t | .branch (.lt i j) t => i.val ≤ N ∧ j.val ≤ N ∧ t ≤ N
  | .query p l o n => p.val ≤ N ∧ l.val ≤ N ∧ o.val ≤ N ∧ n.val ≤ N
  | .macro m p l o n => m ≤ N ∧ p.val ≤ N ∧ l.val ≤ N ∧ o.val ≤ N ∧ n.val ≤ N

theorem InstrFieldsLe.mono {N N' : Nat} (hN : N ≤ N') {i : RAMInstr r}
    (h : InstrFieldsLe N i) : InstrFieldsLe N' i := by
  rcases i with _ | _ | _ | _ | _ | _ | ⟨_ | _⟩ | _ | _ | _ | _ <;>
    simp only [InstrFieldsLe] at h ⊢ <;> omega

theorem ramInstrBits_le {N : Nat} {i : RAMInstr r} (h : InstrFieldsLe N i) :
    ramInstrBits i ≤ 8 + 5 * natFieldBits N := by
  rcases i with ⟨d, v⟩ | ⟨d, s⟩ | ⟨_, d, i, j⟩ | ⟨d, a⟩ | ⟨a, s⟩ | t | ⟨⟨i, j⟩ | ⟨i, j⟩, t⟩ |
      ⟨d, s⟩ | ⟨p, l, o, n⟩ | ⟨m, p, l, o, n⟩ | ⟨p, l⟩ <;>
    simp only [InstrFieldsLe] at h <;> simp only [ramInstrBits]
  all_goals first
    | (have := natFieldBits_mono h.1; have := natFieldBits_mono h.2; omega)
    | (have := natFieldBits_mono h.1; have := natFieldBits_mono h.2.1; have := natFieldBits_mono h.2.2; omega)
    | (have := natFieldBits_mono h.1; have := natFieldBits_mono h.2.1; have := natFieldBits_mono h.2.2.1
       have := natFieldBits_mono h.2.2.2; omega)
    | (have := natFieldBits_mono h.1; have := natFieldBits_mono h.2.1; have := natFieldBits_mono h.2.2.1
       have := natFieldBits_mono h.2.2.2.1; have := natFieldBits_mono h.2.2.2.2; omega)
    | (have := natFieldBits_mono h; omega)

@[expose] def ProgFieldsLe (N : Nat) (p : RAMProgram r) : Prop := ∀ i ∈ p, InstrFieldsLe N i

theorem ProgFieldsLe.mono {N N' : Nat} (hN : N ≤ N') {p : RAMProgram r}
    (h : ProgFieldsLe N p) : ProgFieldsLe N' p := fun i hi => (h i hi).mono hN

theorem progFieldsLe_cons {N : Nat} {i : RAMInstr r} {p : RAMProgram r} :
    ProgFieldsLe N (i :: p) ↔ InstrFieldsLe N i ∧ ProgFieldsLe N p := by simp [ProgFieldsLe]

theorem instrBitsSum_le {N : Nat} {p : RAMProgram r} (h : ProgFieldsLe N p) :
    (p.map ramInstrBits).sum ≤ p.length * (8 + 5 * natFieldBits N) := by
  induction p with
  | nil => simp
  | cons i p ih =>
    rw [progFieldsLe_cons] at h
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have := ramInstrBits_le h.1; have := ih h.2; omega

theorem ramProgramBits_le {N : Nat} {p : RAMProgram r} (h : ProgFieldsLe N p) :
    ramProgramBits p ≤ natFieldBits r + natFieldBits p.length + p.length * (8 + 5 * natFieldBits N) := by
  unfold ramProgramBits; have := instrBitsSum_le h; omega

end Computational.Proofs.WordRAM.Compile.DescBits

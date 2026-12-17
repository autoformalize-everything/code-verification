/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.DescBits  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Interface  -- proof-setup: allow-public-import

/-! # Compiled code size → `ramProgramBits` (`CodeSize`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CodeSize

open _root_.MainSecurity (natFieldBits RAMInstr RAMProgram ramInstrBits ramProgramBits)
open _root_.ReductionDsl (Sig Ty Ops Expr Comp Iface bits)
open DescBits (InstrFieldsLe ramInstrBits_le natFieldBits_mono natFieldBits_le_bits one_le_bits)
open Interface (exprSize compSize)

section Instr
variable {r : Nat}

@[expose] def fmax : RAMInstr r → Nat
  | .const d v => max d.val v
  | .copy d s | .load d s | .store d s | .rand d s | .halt d s => max d.val s.val
  | .bin _ d i j => max d.val (max i.val j.val)
  | .jump t => t
  | .branch (.eq i j) t | .branch (.lt i j) t => max i.val (max j.val t)
  | .query p l o n => max p.val (max l.val (max o.val n.val))
  | .macro m p l o n => max m (max p.val (max l.val (max o.val n.val)))

private theorem instrFieldsLe_fmax (i : RAMInstr r) : InstrFieldsLe (fmax i) i := by
  rcases i with _ | _ | _ | _ | _ | _ | ⟨_ | _⟩ | _ | _ | _ | _ <;>
    simp only [InstrFieldsLe, fmax] <;> omega

@[expose] def wideBits (N : Nat) (i : RAMInstr r) : Nat :=
  if fmax i ≤ N then 0 else natFieldBits (fmax i)

theorem wideBits_le (N : Nat) (i : RAMInstr r) : wideBits N i ≤ natFieldBits (fmax i) := by
  unfold wideBits; split <;> omega

theorem wideBits_eq_zero {N : Nat} {i : RAMInstr r} (h : InstrFieldsLe N i) : wideBits N i = 0 := by
  have : fmax i ≤ N := by
    rcases i with _ | _ | _ | _ | _ | _ | ⟨_ | _⟩ | _ | _ | _ | _ <;>
      simp only [InstrFieldsLe, fmax] at h ⊢ <;> omega
  simp [wideBits, this]

private theorem ramInstrBits_le_wide (N : Nat) (i : RAMInstr r) :
    ramInstrBits i ≤ 8 + 5 * natFieldBits N + 5 * wideBits N i := by
  unfold wideBits; split
  · rename_i h; have := ramInstrBits_le ((instrFieldsLe_fmax i).mono h); omega
  · have := ramInstrBits_le (instrFieldsLe_fmax i); omega

@[expose] def wideSum (N : Nat) (p : RAMProgram r) : Nat := (p.map (wideBits N)).sum

theorem wideSum_append (N : Nat) (p q : RAMProgram r) :
    wideSum N (p ++ q) = wideSum N p + wideSum N q := by
  simp [wideSum, List.map_append, List.sum_append]

theorem wideSum_cons (N : Nat) (i : RAMInstr r) (p : RAMProgram r) :
    wideSum N (i :: p) = wideBits N i + wideSum N p := by simp [wideSum]

private theorem instrBitsSum_le_wide (N : Nat) (p : RAMProgram r) :
    (p.map ramInstrBits).sum ≤ p.length * (8 + 5 * natFieldBits N) + 5 * wideSum N p := by
  induction p with
  | nil => simp [wideSum]
  | cons i p ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, wideSum_cons, Nat.add_mul, Nat.one_mul]
    have := ramInstrBits_le_wide N i; omega

theorem ramProgramBits_le_wide (N : Nat) (p : RAMProgram r) :
    ramProgramBits p ≤ 28 * (p.length + 2) * bits (p.length + r + N) + 5 * wideSum N p := by
  have hp : ramProgramBits p ≤ natFieldBits r + natFieldBits p.length +
      p.length * (8 + 5 * natFieldBits N) + 5 * wideSum N p := by
    unfold ramProgramBits; have := instrBitsSum_le_wide N p; omega
  set M := p.length + r + N
  have fb {k : Nat} (hk : k ≤ M) : natFieldBits k ≤ 2 * bits M + 2 :=
    (natFieldBits_mono hk).trans (natFieldBits_le_bits M)
  have := fb (by omega : r ≤ M); have := fb (by omega : p.length ≤ M)
  have := fb (by omega : N ≤ M); have := one_le_bits M
  have hmul : p.length * (8 + 5 * natFieldBits N) ≤ p.length * (28 * bits M) :=
    Nat.mul_le_mul_left _ (by omega)
  have : 28 * (p.length + 2) * bits M = p.length * (28 * bits M) + 56 * bits M := by ring
  omega
end Instr

section Size
variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

@[expose] def exprLitW : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Nat
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil => 0
  | _, _, .nat n => 2 * bits n + 2
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b =>
      exprLitW a + exprLitW b
  | _, _, .mulK k a | _, _, .divK k a | _, _, .modK k a => 2 * bits k + 2 + exprLitW a
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .op _ a | _, _, .len a | _, _, .tconst a => exprLitW a
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .tset a b c =>
      exprLitW a + exprLitW b + exprLitW c
  | _, _, .appendL K a b | _, _, .findB K a b | _, _, .anyB K a b | _, _, .mapB K a b =>
      2 * bits K + 2 + exprLitW a + exprLitW b
  | _, _, .foldrB K l z f => 2 * bits K + 2 + exprLitW l + exprLitW z + exprLitW f

@[expose] def exprNodes : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Nat
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => 1
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .take a b
  | _, _, .appendL _ a b | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b
  | _, _, .tget a b => 1 + exprNodes a + exprNodes b
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .op _ a
  | _, _, .len a | _, _, .tconst a => 1 + exprNodes a
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c
  | _, _, .foldrB _ a b c | _, _, .tset a b c => 1 + exprNodes a + exprNodes b + exprNodes c

theorem exprLitW_le {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) : exprLitW e ≤ 2 * exprSize e := by
  induction e <;> simp only [exprLitW, exprSize] <;> omega

theorem exprNodes_le {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) : exprNodes e ≤ exprSize e := by
  induction e <;> simp only [exprNodes, exprSize] <;> omega

@[expose] def compLitW : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Nat
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => exprLitW e
  | _, _, .bind c k => compLitW c + compLitW k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => exprLitW b + compLitW c + compLitW d
  | _, _, .iter n e b | _, _, .findM n e b | _, _, .anyM n e b | _, _, .mapM n e b =>
      2 * bits n + 2 + exprLitW e + compLitW b
  | _, _, .consumeFirstM K l p mk => 2 * bits K + 2 + exprLitW l + compLitW p + exprLitW mk
  | _, _, .foldM K l z f => 2 * bits K + 2 + exprLitW l + exprLitW z + compLitW f

@[expose] def compNodes : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Nat
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => 1 + exprNodes e
  | _, _, .bind c k => 1 + compNodes c + compNodes k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => 1 + exprNodes b + compNodes c + compNodes d
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b =>
      1 + exprNodes e + compNodes b
  | _, _, .consumeFirstM _ l p mk => 1 + exprNodes l + compNodes p + exprNodes mk
  | _, _, .foldM _ l z f => 1 + exprNodes l + exprNodes z + compNodes f

theorem compLitW_le : ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), compLitW c ≤ 2 * compSize c
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => by
      have := exprLitW_le e; simp [compLitW, compSize]; omega
  | _, _, .bind c k => by
      have := compLitW_le c; have := compLitW_le k; simp [compLitW, compSize]; omega
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      have := exprLitW_le b; have := compLitW_le c; have := compLitW_le d; simp [compLitW, compSize]; omega
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      have := exprLitW_le e; have := compLitW_le b; simp [compLitW, compSize]; omega
  | _, _, .consumeFirstM _ l p mk => by
      have := exprLitW_le l; have := compLitW_le p; have := exprLitW_le mk; simp [compLitW, compSize]; omega
  | _, _, .foldM _ l z f => by
      have := exprLitW_le l; have := exprLitW_le z; have := compLitW_le f; simp [compLitW, compSize]; omega

theorem compNodes_le : ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), compNodes c ≤ compSize c
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => by
      have := exprNodes_le e; simp [compNodes, compSize]; omega
  | _, _, .bind c k => by
      have := compNodes_le c; have := compNodes_le k; simp [compNodes, compSize]; omega
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      have := exprNodes_le b; have := compNodes_le c; have := compNodes_le d; simp [compNodes, compSize]; omega
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      have := exprNodes_le e; have := compNodes_le b; simp [compNodes, compSize]; omega
  | _, _, .consumeFirstM _ l p mk => by
      have := exprNodes_le l; have := compNodes_le p; have := exprNodes_le mk; simp [compNodes, compSize]; omega
  | _, _, .foldM _ l z f => by
      have := exprNodes_le l; have := exprNodes_le z; have := compNodes_le f; simp [compNodes, compSize]; omega
end Size

end Computational.Proofs.WordRAM.Compile.CodeSize

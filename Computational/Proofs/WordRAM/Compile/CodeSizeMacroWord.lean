/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CodeSizeCompile  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWord.DesComp  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWord.OpIface  -- proof-setup: allow-public-import

/-! # Smallness of flat word-codec blocks (`CodeSizeMacroWord`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CodeSizeMacroWord

open _root_.MainSecurity (RAMInstr RAMCond)
open _root_.ReductionDsl (Sig Ty)
open Interface (numRegs)
open CodeSizeCompile (SmallP SmallF smallP_append)
open MacroWord.Nav (navCode navSteps navStep copyLoop copyLoop_length copyBody)
open MacroWord.Ser (serCode iteC iteC_length basePre)
open MacroWord.Des (desCode dstCode)

section Small
variable {S : Sig}

theorem sp_navSteps (N : Nat) : ∀ π : List Bool, SmallP N (navSteps π)
  | [] => trivial
  | b :: π => by
      have ih := sp_navSteps N π
      simp only [navSteps, List.flatMap_cons] at ih ⊢
      exact smallP_append.mpr ⟨by cases b <;> simp [navStep, SmallP, SmallF], ih⟩

theorem sp_navCode (N : Nat) (π : List Bool) : SmallP N (navCode π) := ⟨trivial, sp_navSteps N π⟩

theorem sp_basePre (N : Nat) : SmallP N basePre := by simp [basePre, SmallP, SmallF]

theorem sp_copyLoop {N o : Nat} (h : o + 7 ≤ N) : SmallP N (copyLoop o) := by
  simp only [copyLoop, copyBody, SmallP, SmallF, List.cons_append, List.nil_append,
    List.length_cons, List.length_nil, true_and, and_true]; omega

theorem sp_iteC {N o : Nat} {cnd : RAMCond numRegs} {E T : Nat → List (RAMInstr numRegs)}
    (hE : SmallP N (E (o + 1))) (hT : SmallP N (T (o + (E (o + 1)).length + 2)))
    (h : o + (iteC cnd o E T).length ≤ N) : SmallP N (iteC cnd o E T) := by
  rw [iteC_length] at h; simp only [iteC]
  exact ⟨by simp only [SmallF]; omega, smallP_append.mpr ⟨hE, by simp only [SmallP, SmallF]; exact ⟨by omega, hT⟩⟩⟩

theorem sp_dstCode (N : Nat) (ρ : List Bool) (b : Bool) : SmallP N (dstCode ρ b) := by
  simp only [dstCode]; exact smallP_append.mpr ⟨sp_navCode N ρ, by cases b <;> simp [SmallP, SmallF]⟩

theorem sp_serCode (N : Nat) : ∀ (t : Ty S) (o : Nat) (π : List Bool),
    o + (serCode t o π).length ≤ N → SmallP N (serCode t o π)
  | .unit, _, _, _ | .list _, _, _, _ | .tbl _, _, _, _ => trivial
  | .bool, _, π, _ | .nat, _, π, _ =>
      smallP_append.mpr ⟨sp_navCode N π, by simp [SmallP, SmallF]⟩
  | .base _, o, π, h => by
      simp only [serCode, List.length_append, copyLoop_length] at h ⊢
      rw [smallP_append, smallP_append]; exact ⟨⟨sp_navCode N π, sp_basePre N⟩, sp_copyLoop (by omega)⟩
  | .opt t, o, π, h => by
      simp only [serCode, List.length_append] at h ⊢
      refine smallP_append.mpr ⟨sp_navCode N π, sp_iteC ?_ (by simp [SmallP, SmallF]) (by omega)⟩
      rw [iteC_length] at h; simp only [List.length_append, List.length_cons, List.length_nil] at h
      exact smallP_append.mpr ⟨by simp [SmallP, SmallF], sp_serCode N t _ _ (by omega)⟩
  | .sum t u, o, π, h => by
      simp only [serCode, List.length_append, List.length_cons] at h ⊢
      refine smallP_append.mpr ⟨sp_navCode N π, trivial, sp_iteC ?_ ?_ (by omega)⟩ <;>
        (rw [iteC_length] at h; simp only [List.length_append, List.length_cons, List.length_nil] at h ⊢
         exact smallP_append.mpr ⟨by simp [SmallP, SmallF], sp_serCode N _ _ _ (by omega)⟩)
  | .prod t u, o, π, h => by
      simp only [serCode, List.length_append] at h ⊢
      exact smallP_append.mpr ⟨sp_serCode N t _ _ (by omega), sp_serCode N u _ _ (by omega)⟩

theorem sp_desCode (N : Nat) : ∀ (t : Ty S) (o : Nat) (ρ : List Bool) (b : Bool),
    o + (desCode t o ρ b).length ≤ N → SmallP N (desCode t o ρ b)
  | .unit, _, ρ, b, _ | .bool, _, ρ, b, _ | .nat, _, ρ, b, _ =>
      smallP_append.mpr ⟨sp_dstCode N ρ b, by simp [SmallP, SmallF]⟩
  | .base _, o, ρ, b, h => by
      simp only [desCode, List.length_append, List.length_cons, List.length_nil, copyLoop_length] at h ⊢
      rw [smallP_append, smallP_append, smallP_append, smallP_append]
      exact ⟨sp_dstCode N ρ b, ⟨⟨⟨by simp [SmallP, SmallF], sp_basePre N⟩, sp_copyLoop (by omega)⟩, by simp [SmallP, SmallF]⟩⟩
  | .opt t, o, ρ, b, h => by
      simp only [desCode, List.length_append, List.length_cons, List.length_nil] at h ⊢
      rw [smallP_append, smallP_append]
      refine ⟨sp_dstCode N ρ b, by simp [SmallP, SmallF], sp_iteC ?_ (by simp [SmallP, SmallF]) (by omega)⟩
      rw [iteC_length] at h; simp only [List.length_append, List.length_cons, List.length_nil] at h
      exact smallP_append.mpr ⟨by simp [SmallP, SmallF], sp_desCode N t _ _ _ (by omega)⟩
  | .sum t u, o, ρ, b, h => by
      simp only [desCode, List.length_append, List.length_cons, List.length_nil] at h ⊢
      rw [smallP_append, smallP_append]
      refine ⟨sp_dstCode N ρ b, by simp [SmallP, SmallF], sp_iteC ?_ ?_ (by omega)⟩ <;>
        (rw [iteC_length] at h; exact sp_desCode N _ _ _ _ (by omega))
  | .prod t u, o, ρ, b, h => by
      simp only [desCode, List.length_append, List.length_cons, List.length_nil] at h ⊢
      rw [smallP_append, smallP_append, smallP_append]
      exact ⟨sp_dstCode N ρ b, by simp [SmallP, SmallF],
        sp_desCode N t _ _ _ (by omega), sp_desCode N u _ _ _ (by omega)⟩
  | .list _, _, _, _, _ | .tbl _, _, _, _, _ => trivial

end Small

end Computational.Proofs.WordRAM.Compile.CodeSizeMacroWord

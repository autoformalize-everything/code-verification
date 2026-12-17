/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.LoopBaseExt  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodeSizeDepth  -- proof-setup: allow-public-import

/-! # Code-size facts of the loop base (`LoopBaseW`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.LoopBaseW

open _root_.MainSecurity (RAMInstr)
open _root_.ReductionDsl (Sig Ops bits)
open Interface (regFp)
open ExprCompile (Gen)
open CodeSize (wideSum wideSum_append)
open CodeSizeCompile
  (SmallF SmallP wideSum_of_smallP wideSum_lit wideSum_branch GenW offs_cons ExtW ExtL)
open CodeSizeDepth (ExtWOp genW_mono_L)
open Templates.ListSearch
  (codeFindB findBLen findBReq codeAnyB anyBLen anyBReq entryB postB anyExit
   entryB_length postB_length anyExit_length r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13)
open Templates.ListMap (genW_mapB genW_foldrB)
open LoopBaseExt (loopBase)

local macro "sp_tac" : tactic =>
  `(tactic| (simp only [SmallP, SmallF, List.cons_append, List.nil_append, List.append_assoc,
      true_and, and_true] <;> omega))

private theorem genW_findB {N : Nat} (hN : 15 ≤ N) (K : Nat) (gl : Gen) (ll rl Ll : Nat)
    (gq : Gen) (lq rq Lq : Nat) (hL : GenW N gl ll rl Ll) (hQ : GenW N gq lq rq Lq) :
    GenW N (codeFindB K gl ll gq lq) (findBLen K ll lq) (findBReq K rl rq)
      (2 * bits K + 2 + Ll + Lq) := fun offs dst o ho hd hl => by
  simp only [findBLen, findBReq] at hd hl ⊢
  obtain ⟨h1, h2⟩ := hL offs (dst + 1) o ho (by omega) (by omega)
  obtain ⟨h3, h4⟩ := hQ ((dst + 3) :: offs) (dst + 4) (o + ll + 22) (offs_cons (by omega) ho) (by omega) (by omega)
  have eE : wideSum N (entryB K dst) ≤ 2 * bits K + 2 := by
    have heq : entryB K dst =
        [.const r2 dst, .bin .add r2 regFp r2, .const r11 1, .bin .add r3 r2 r11,
         .bin .add r4 r3 r11, .bin .add r5 r4 r11, .load r6 r3, .load r7 r6,
         .bin .add r8 r6 r11, .load r8 r8] ++ [RAMInstr.const r12 K, .bin .sub r10 r12 r7] ++
        [.bin .sub r10 r12 r10, .bin .div r13 r10 r10, .bin .mul r9 r13 r8, .load r9 r9,
         .const r13 0, .store r2 r13, .store r3 r8, .store r4 r10, .store r5 r9] := rfl
    rw [heq]; exact wideSum_lit hN r12 K (by sp_tac) trivial (by sp_tac)
  have eB0 := wideSum_branch hN (.lt r10 r11) (t := o + ll + lq + 49) (by omega)
  have eP : wideSum N (postB dst) = 0 := wideSum_of_smallP hN (by simp only [postB]; sp_tac)
  have eB1 := wideSum_branch hN (.lt r11 r10) (t := o + ll + 22) (by omega)
  simp only [codeFindB, List.length_append, List.length_cons, List.length_nil, wideSum_append,
    h1, h3, entryB_length, postB_length, eB0, eP, eB1]
  exact ⟨by omega, by omega⟩

private theorem genW_anyB {N : Nat} (hN : 15 ≤ N) (K : Nat) (gl : Gen) (ll rl Ll : Nat)
    (gq : Gen) (lq rq Lq : Nat) (hL : GenW N gl ll rl Ll) (hQ : GenW N gq lq rq Lq) :
    GenW N (codeAnyB K gl ll gq lq) (anyBLen K ll lq) (anyBReq K rl rq)
      (2 * bits K + 2 + Ll + Lq) := fun offs dst o ho hd hl => by
  simp only [anyBLen, anyBReq] at hd hl ⊢
  obtain ⟨h1, h2⟩ := genW_findB hN K gl ll rl Ll gq lq rq Lq hL hQ offs dst o ho
    (by simp only [findBReq]; omega) (by simp only [findBLen]; omega)
  have eX : wideSum N (anyExit dst) = 0 := wideSum_of_smallP hN (by simp only [anyExit]; sp_tac)
  simp only [findBLen] at h1
  show (codeFindB K gl ll gq lq offs dst o ++ anyExit dst).length = _ ∧
    wideSum N (codeFindB K gl ll gq lq offs dst o ++ anyExit dst) ≤ _
  rw [List.length_append, wideSum_append, h1, anyExit_length, eX]; exact ⟨by omega, by omega⟩

variable {S : Sig} (O : Ops S)

/-- `ExtW` of the loop base (its `.op` placeholder emits nothing). -/
theorem loopBase_extW {N : Nat} (hN : 15 ≤ N) : ExtW N (loopBase O) where
  findB K ga la ra La gb lb rb Lb hA hB := genW_findB hN K ga la ra La gb lb rb Lb hA hB
  anyB K ga la ra La gb lb rb Lb hA hB := genW_anyB hN K ga la ra La gb lb rb Lb hA hB
  mapB K ga la ra La gb lb rb Lb hA hB := genW_mapB hN K ga la ra La gb lb rb Lb hA hB
  foldrB K ga la ra La gb lb rb Lb gc lc rc Lc hA hB hC :=
    genW_foldrB hN K ga la ra La gb lb rb Lb gc lc rc Lc hA hB hC
  op _ _ _ _ _ hA := hA

/-- `ExtWOp` of the loop base, for any `opW`. -/
theorem loopBase_extWOp {N : Nat} (hN : 15 ≤ N) (opW : O.Op → Nat) : ExtWOp N opW (loopBase O) where
  findB := (loopBase_extW O hN).findB
  anyB := (loopBase_extW O hN).anyB
  mapB := (loopBase_extW O hN).mapB
  foldrB := (loopBase_extW O hN).foldrB
  op o _ _ _ _ hA := genW_mono_L hA (Nat.le_add_left _ (opW o))

/-- `ExtL` of the loop base (`52 ≤ C`). -/
theorem loopBase_extL {C : Nat} (hC : 52 ≤ C) : ExtL C (loopBase O) where
  findB _ la lb := by show la + lb + 49 ≤ _; omega
  anyB _ la lb := by show la + lb + 52 ≤ _; omega
  mapB _ la lb := by show la + lb + 52 ≤ _; omega
  foldrB _ la lb lc := by show la + lb + lc + 38 ≤ _; omega
  op _ la := by show la ≤ _; omega

end Computational.Proofs.WordRAM.Compile.LoopBaseW

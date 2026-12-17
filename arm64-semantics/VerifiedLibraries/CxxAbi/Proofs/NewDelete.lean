/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Logic
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.Mallocng.Proofs.AlignedAllocBase
public import VerifiedLibraries.CxxAbi.Generated.CxxAbiAtoms

import ProofLib.ABI.DeriveFnSpecs
import ProofLib.ABI.FrameAuto
import ProofLib.Arm64.V4.Upper
import ProofLib.BV.Solve
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics
import VerifiedLibraries.CxxAbi.Proofs.CcTable
import VerifiedLibraries.CxxAbi.Proofs.ShallowHelpers
import VerifiedLibraries.CxxAbi.Generated.OperatorNewDecomp
import VerifiedLibraries.CxxAbi.Generated.OperatorNewNothrowDecomp
import VerifiedLibraries.CxxAbi.Generated.OperatorNewArrayNothrowDecomp
import VerifiedLibraries.CxxAbi.Generated.OperatorNewAlignedDecomp
import VerifiedLibraries.CxxAbi.Generated.OperatorNewAlignedNothrowDecomp
import VerifiedLibraries.CxxAbi.Generated.OperatorNewArrayAlignedNothrowDecomp

/-!
# Itanium C++ ABI `operator new` / `operator delete` Proofs (`VerifiedLibraries.CxxAbi.Proofs.NewDelete`)

Verifies all 20 `operator new` / `operator delete` atoms in `VerifiedLibraries.CxxAbi` via
ProofLib V4 (`Generated/*Decomp.lean` + `wpFnTerm` for the 6 non-trampoline `operator new` atoms) and
`ProofLib.Core.ObjUnit.tail_atom_jump26_addend` (for the 14 single-instruction `b` trampolines):
1. Unaligned `operator new` (4 atoms: `_Znwm`, `_Znam`, `_ZnwmRKSt9nothrow_t`, `_ZnamRKSt9nothrow_t`),
   parameterized over any non-OOM `mallocNonOomSpec` contract (`cxxNewNonOomSpec`).
2. Aligned `operator new` (4 atoms: `_ZnwmSt11align_val_t`, `_ZnamSt11align_val_t`,
   `_ZnwmSt11align_val_tRKSt9nothrow_t`, `_ZnamSt11align_val_tRKSt9nothrow_t`),
   parameterized over any non-OOM `alignedAllocNonOomSpec` contract (`cxxNewAlignedNonOomSpec`).
3. All 12 `operator delete` / `operator delete[]` overloads (single-instruction `b free`
   tail-call trampolines), lifted generically via `cxx_delete_tailcall_free_ok` over ANY
   `free` `AbiSpec` (both `freeSpec` and `freeNullSpec`, or custom allocator contracts).
-/

set_option autoImplicit false

namespace VerifiedLibraries.CxxAbi

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2 VerifiedLibraries.Mallocng
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 VerifiedLibraries.CxxAbi.V4
open VerifiedLibraries.CxxAbi.Generated.OperatorNewDecomp
open VerifiedLibraries.CxxAbi.Generated.OperatorNewNothrowDecomp
open VerifiedLibraries.CxxAbi.Generated.OperatorNewArrayNothrowDecomp
open VerifiedLibraries.CxxAbi.Generated.OperatorNewAlignedDecomp
open VerifiedLibraries.CxxAbi.Generated.OperatorNewAlignedNothrowDecomp
open VerifiedLibraries.CxxAbi.Generated.OperatorNewArrayAlignedNothrowDecomp

public section

/-! ## 1. Specifications (`cxxNewNonOomSpec`, `cxxNewAlignedNonOomSpec`) -/

/-- Non-OOM AAPCS64 `operator new(size)` / `operator new[](size)` (throwing and `nothrow`)
    contract parameterized over any `heap`/`block` allocator predicates.
    Following C++ `[basic.stc.dynamic.allocation]`, a zero-byte request (`rb.x0 = 0#64`)
    clamps to `req = max rb.x0.toNat 1 = 1` and returns a non-null 16-byte-aligned pointer. -/
@[expose] def cxxNewNonOomSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let req := max rb.x0.toNat 1
    ⌜req ≤ Pure.MAX_MALLOC_REQ ∧
      Pure.mallocPhysCost req ≤ physAvail ∧
      Pure.mallocSlotsCost req ≤ slotsAvail⌝ ∗
    heap physAvail slotsAvail
  post := fun rb rb' =>
    let req := max rb.x0.toNat 1
    let ptr := rb'.x0
    ⌜ptr ≠ 0#64 ∧
      ptr.toNat % 16 = 0 ∧
      ptr.toNat + req ≤ USER_VA_LIMIT ∧
      ptr.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit ptr req ∗
    block ptr req ∗
    heap (physAvail - Pure.mallocPhysCost req) (slotsAvail - Pure.mallocSlotsCost req)

#derive_abi_frames cxxNewNonOomSpec

/-- Non-OOM AAPCS64 aligned `operator new(size, align)` / `operator new[](size, align)`
    (throwing and `nothrow`) contract for `align ∈ {1, 2, 4, 8, 16}` (`rb.x0 = size`,
    `rb.x1 = align`), clamping zero-byte requests to `req = max rb.x0.toNat 1` and
    delegating to `aligned_alloc(align, req)`. -/
@[expose] def cxxNewAlignedNonOomSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (physAvail slotsAvail : Nat)
    (maxReq : Nat := Pure.MMAP_THRESHOLD - 1) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let align := rb.x1.toNat
    let req := max rb.x0.toNat 1
    ⌜(align = 1 ∨ align = 2 ∨ align = 4 ∨ align = 8 ∨ align = 16) ∧
      req ≤ maxReq ∧
      Pure.mallocPhysCost req ≤ physAvail ∧
      Pure.mallocSlotsCost req ≤ slotsAvail⌝ ∗
    heap physAvail slotsAvail
  post := fun rb rb' =>
    let align := rb.x1.toNat
    let req := max rb.x0.toNat 1
    let ptr := rb'.x0
    ⌜ptr ≠ 0#64 ∧
      ptr.toNat % 16 = 0 ∧
      ptr.toNat % align = 0 ∧
      ptr.toNat + req ≤ USER_VA_LIMIT ∧
      ptr.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit ptr req ∗
    block ptr req ∗
    heap (physAvail - Pure.mallocPhysCost req) (slotsAvail - Pure.mallocSlotsCost req)

#derive_abi_frames cxxNewAlignedNonOomSpec

end -- public section

/-! ## 2. Private V4 Specs, Clamp Lemmas, & Generic Tail-Call Helper -/

private def mallocV4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail : Nat) : V4CallSpec SepProp where
  cc := cc1_1
  pre := fun
    | [.int .w64 req] =>
        ⌜1 ≤ req.toNat ∧
          req.toNat ≤ Pure.MAX_MALLOC_REQ ∧
          Pure.mallocPhysCost req.toNat ≤ physAvail ∧
          Pure.mallocSlotsCost req.toNat ≤ slotsAvail⌝ ∗
        heap physAvail slotsAvail
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 req], [.int .w64 ptr] =>
        ⌜ptr ≠ 0#64 ∧
          ptr.toNat % 16 = 0 ∧
          ptr.toNat + req.toNat ≤ USER_VA_LIMIT ∧
          ptr.toNat + req.toNat ≤ 2 ^ 64⌝ ∗
        ptsToUninit ptr req.toNat ∗
        block ptr req.toNat ∗
        heap (physAvail - Pure.mallocPhysCost req.toNat) (slotsAvail - Pure.mallocSlotsCost req.toNat)
    | _, _ => ⌜False⌝

private def cxxNewV4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail : Nat) : V4CallSpec SepProp where
  cc := cc1_1
  pre := fun
    | [.int .w64 sz] =>
        let req := max sz.toNat 1
        ⌜req ≤ Pure.MAX_MALLOC_REQ ∧
          Pure.mallocPhysCost req ≤ physAvail ∧
          Pure.mallocSlotsCost req ≤ slotsAvail⌝ ∗
        heap physAvail slotsAvail
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 sz], [.int .w64 ptr] =>
        let req := max sz.toNat 1
        ⌜ptr ≠ 0#64 ∧
          ptr.toNat % 16 = 0 ∧
          ptr.toNat + req ≤ USER_VA_LIMIT ∧
          ptr.toNat + req ≤ 2 ^ 64⌝ ∗
        ptsToUninit ptr req ∗
        block ptr req ∗
        heap (physAvail - Pure.mallocPhysCost req) (slotsAvail - Pure.mallocSlotsCost req)
    | _, _ => ⌜False⌝

private def alignedAllocV4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail maxReq : Nat) : V4CallSpec SepProp where
  cc := cc2_1
  pre := fun
    | [.int .w64 al, .int .w64 req] =>
        ⌜(al.toNat = 1 ∨ al.toNat = 2 ∨ al.toNat = 4 ∨ al.toNat = 8 ∨ al.toNat = 16) ∧
          1 ≤ req.toNat ∧
          req.toNat ≤ maxReq ∧
          Pure.mallocPhysCost req.toNat ≤ physAvail ∧
          Pure.mallocSlotsCost req.toNat ≤ slotsAvail⌝ ∗
        heap physAvail slotsAvail
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 al, .int .w64 req], [.int .w64 ptr] =>
        ⌜ptr ≠ 0#64 ∧
          ptr.toNat % 16 = 0 ∧
          ptr.toNat % al.toNat = 0 ∧
          ptr.toNat + req.toNat ≤ USER_VA_LIMIT ∧
          ptr.toNat + req.toNat ≤ 2 ^ 64⌝ ∗
        ptsToUninit ptr req.toNat ∗
        block ptr req.toNat ∗
        heap (physAvail - Pure.mallocPhysCost req.toNat) (slotsAvail - Pure.mallocSlotsCost req.toNat)
    | _, _ => ⌜False⌝

private def cxxNewAlignedV4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail maxReq : Nat) : V4CallSpec SepProp where
  cc := cc2_1
  pre := fun
    | [.int .w64 sz, .int .w64 al] =>
        let req := max sz.toNat 1
        ⌜(al.toNat = 1 ∨ al.toNat = 2 ∨ al.toNat = 4 ∨ al.toNat = 8 ∨ al.toNat = 16) ∧
          req ≤ maxReq ∧
          Pure.mallocPhysCost req ≤ physAvail ∧
          Pure.mallocSlotsCost req ≤ slotsAvail⌝ ∗
        heap physAvail slotsAvail
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 sz, .int .w64 al], [.int .w64 ptr] =>
        let req := max sz.toNat 1
        ⌜ptr ≠ 0#64 ∧
          ptr.toNat % 16 = 0 ∧
          ptr.toNat % al.toNat = 0 ∧
          ptr.toNat + req ≤ USER_VA_LIMIT ∧
          ptr.toNat + req ≤ 2 ^ 64⌝ ∗
        ptsToUninit ptr req ∗
        block ptr req ∗
        heap (physAvail - Pure.mallocPhysCost req) (slotsAvail - Pure.mallocSlotsCost req)
    | _, _ => ⌜False⌝

private theorem clamp_ult_toNat (sz : BitVec 64) :
    (if (1#64 : BitVec 64).ult sz = true then sz else 1#64).toNat = max sz.toNat 1 := by
  by_cases h : (1#64 : BitVec 64).ult sz = true
  · simp only [h, ↓reduceIte]
    have hlt : 1 < sz.toNat := by
      simpa [BitVec.ult] using h
    omega
  · simp only [h]
    have hle : sz.toNat ≤ 1 := by
      have hnl : ¬ (1 < sz.toNat) := fun hlt => h (by simpa [BitVec.ult] using hlt)
      omega
    exact (Nat.max_eq_right hle).symm

private def singleCallEnvCtx (spec : V4CallSpec SepProp) : Arm64EnvCtx where
  symAddr := fun _ => 0#64
  calls := fun _ _ s => s = spec
  callsInd := fun _ _ _ => False

private theorem wp_operator_new_throwing (onExit : ProcessOutcome → Prop)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail : Nat) (args : List Val) (ab : AllocaId → BitVec 64) :
    ((cxxNewV4Spec heap block physAvail slotsAvail).pre args ∗ allocaRes operatorNew_l2.allocas ab) ⊢
      wpFnTerm arm64V4Arch .erased
        (singleCallEnvCtx (mallocV4Spec heap block physAvail slotsAvail))
        { tlsBase := 0#64 } operatorNew_l2 ab
        (fun rets => |==> (allocaRes operatorNew_l2.allocas ab ∗
          (cxxNewV4Spec heap block physAvail slotsAvail).post args rets))
        (fun rets => |==> (allocaRes operatorNew_l2.allocas ab ∗
          (cxxNewV4Spec heap block physAvail slotsAvail).post args rets))
        (fun out _ => onExit out) args := by
  match args with
  | [.int .w64 sz] =>
      dsimp only [cxxNewV4Spec]
      rw [show operatorNew_l2.allocas = [] from rfl, allocaRes_nil, sepConj_emp]
      refine pure_sepConj_elim_left fun ⟨hmax, hphys, hslots⟩ => ?_
      wp_erased_steps
      wp_erased_call (show (singleCallEnvCtx (mallocV4Spec heap block physAvail slotsAvail)).calls 0 1
        (mallocV4Spec heap block physAvail slotsAvail) from rfl) with emp
      · simp only [mallocV4Spec, sepConj_emp]
        have hreq := clamp_ult_toNat sz
        have hreq1 : 1 ≤ (if (1#64 : BitVec 64).ult sz = true then sz else 1#64).toNat := by omega
        exact pure_sepConj_intro_left ⟨hreq1, by omega, by rwa [hreq], by rwa [hreq]⟩ (Entails.refl _)
      · intro retVals
        rw [sepConj_emp]
        match retVals with
        | [.int .w64 ptr] =>
            dsimp only [mallocV4Spec]
            refine pure_sepConj_elim_left fun ⟨hptr_nz, hptr_al, hptr_va, hptr_64⟩ => ?_
            wp_erased_steps
            change _ ⊢ wpTerm _ _ _ _ _ _ _ (.condBr 0 2 [] 1 [2]) _
            wp_erased_term
            have hne : (ptr == 0#64) = false := beq_false_of_ne hptr_nz
            simp only [hne, Bool.false_eq_true, ↓reduceIte]
            wp_erased_steps
            refine wpTerm_ret_bupd ?_
            dsimp only [envGetList, List.reverse, List.reverseAux, List.map, envGet, List.getD,
              List.getElem?_cons_zero, Option.getD_some]
            have hreq := clamp_ult_toNat sz
            rw [hreq] at hptr_va hptr_64 ⊢
            rw [emp_sepConj]
            exact pure_sepConj_intro_left ⟨hptr_nz, hptr_al, hptr_va, hptr_64⟩ (Entails.refl _)
        | [] | _ :: _ :: _ | [.int .w8 _] | [.int .w16 _] | [.int .w32 _] | [.v128 _] | [.bool _] =>
            simp only [mallocV4Spec]
            exact pure_elim False.elim
  | [] | _ :: _ :: _ | [.int .w8 _] | [.int .w16 _] | [.int .w32 _] | [.v128 _] | [.bool _] =>
      simp only [cxxNewV4Spec]
      exact pure_sepConj_elim_left False.elim

private theorem wp_operator_new_nothrow (onExit : ProcessOutcome → Prop)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail : Nat) (args : List Val) (ab : AllocaId → BitVec 64) :
    ((cxxNewV4Spec heap block physAvail slotsAvail).pre args ∗ allocaRes operatorNewNothrow_l2.allocas ab) ⊢
      wpFnTerm arm64V4Arch .erased
        (singleCallEnvCtx (mallocV4Spec heap block physAvail slotsAvail))
        { tlsBase := 0#64 } operatorNewNothrow_l2 ab
        (fun rets => |==> (allocaRes operatorNewNothrow_l2.allocas ab ∗
          (cxxNewV4Spec heap block physAvail slotsAvail).post args rets))
        (fun rets => |==> (allocaRes operatorNewNothrow_l2.allocas ab ∗
          (cxxNewV4Spec heap block physAvail slotsAvail).post args rets))
        (fun out _ => onExit out) args := by
  match args with
  | [.int .w64 sz] =>
      dsimp only [cxxNewV4Spec]
      rw [show operatorNewNothrow_l2.allocas = [] from rfl, allocaRes_nil, sepConj_emp]
      refine pure_sepConj_elim_left fun ⟨hmax, hphys, hslots⟩ => ?_
      wp_erased_steps
      rw [← sepConj_emp (heap physAvail slotsAvail)]
      refine wpTerm_tailCall_step (envCtx := singleCallEnvCtx (mallocV4Spec heap block physAvail slotsAvail))
        (spec := mallocV4Spec heap block physAvail slotsAvail) rfl ?_ ?_
      · simp only [envGetList, List.reverse, List.reverseAux, List.map, envGet, List.getD,
          List.getElem?_cons_zero, Option.getD_some, mallocV4Spec]
        have hreq := clamp_ult_toNat sz
        have hreq1 : 1 ≤ (if (1#64 : BitVec 64).ult sz = true then sz else 1#64).toNat := by omega
        exact pure_sepConj_intro_left ⟨hreq1, by omega, by rwa [hreq], by rwa [hreq]⟩ (Entails.refl _)
      · intro retVals
        simp only [envGetList, List.reverse, List.reverseAux, List.map, envGet, List.getD,
          List.getElem?_cons_zero, Option.getD_some]
        match retVals with
        | [.int .w64 ptr] =>
            dsimp only [mallocV4Spec]
            have hreq := clamp_ult_toNat sz
            rw [hreq]
            exact Entails.trans (by sep_perm) (bupd_intro _)
        | [] | _ :: _ :: _ | [.int .w8 _] | [.int .w16 _] | [.int .w32 _] | [.v128 _] | [.bool _] =>
            simp only [mallocV4Spec]
            exact pure_sepConj_elim_left False.elim
  | [] | _ :: _ :: _ | [.int .w8 _] | [.int .w16 _] | [.int .w32 _] | [.v128 _] | [.bool _] =>
      simp only [cxxNewV4Spec]
      exact pure_sepConj_elim_left False.elim

private theorem wp_operator_new_aligned_throwing (onExit : ProcessOutcome → Prop)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail maxReq : Nat) (args : List Val) (ab : AllocaId → BitVec 64) :
    ((cxxNewAlignedV4Spec heap block physAvail slotsAvail maxReq).pre args ∗
      allocaRes operatorNewAligned_l2.allocas ab) ⊢
      wpFnTerm arm64V4Arch .erased
        (singleCallEnvCtx (alignedAllocV4Spec heap block physAvail slotsAvail maxReq))
        { tlsBase := 0#64 } operatorNewAligned_l2 ab
        (fun rets => |==> (allocaRes operatorNewAligned_l2.allocas ab ∗
          (cxxNewAlignedV4Spec heap block physAvail slotsAvail maxReq).post args rets))
        (fun rets => |==> (allocaRes operatorNewAligned_l2.allocas ab ∗
          (cxxNewAlignedV4Spec heap block physAvail slotsAvail maxReq).post args rets))
        (fun out _ => onExit out) args := by
  match args with
  | [.int .w64 sz, .int .w64 al] =>
      dsimp only [cxxNewAlignedV4Spec]
      rw [show operatorNewAligned_l2.allocas = [] from rfl, allocaRes_nil, sepConj_emp]
      refine pure_sepConj_elim_left fun ⟨halign, hmax, hphys, hslots⟩ => ?_
      wp_erased_steps
      wp_erased_call (show (singleCallEnvCtx (alignedAllocV4Spec heap block physAvail slotsAvail maxReq)).calls 0 1
        (alignedAllocV4Spec heap block physAvail slotsAvail maxReq) from rfl) with emp
      · simp only [alignedAllocV4Spec, BitVec.zero_or, sepConj_emp]
        have hreq := clamp_ult_toNat sz
        have hreq1 : 1 ≤ (if (1#64 : BitVec 64).ult sz = true then sz else 1#64).toNat := by omega
        exact pure_sepConj_intro_left ⟨halign, hreq1, by omega, by rwa [hreq], by rwa [hreq]⟩ (Entails.refl _)
      · intro retVals
        rw [sepConj_emp]
        match retVals with
        | [.int .w64 ptr] =>
            dsimp only [alignedAllocV4Spec]
            refine pure_sepConj_elim_left fun ⟨hptr_nz, hptr_al16, hptr_al, hptr_va, hptr_64⟩ => ?_
            wp_erased_steps
            change _ ⊢ wpTerm _ _ _ _ _ _ _ (.condBr 0 2 [] 1 [2]) _
            wp_erased_term
            have hne : (ptr == 0#64) = false := beq_false_of_ne hptr_nz
            simp only [hne, Bool.false_eq_true, ↓reduceIte]
            wp_erased_steps
            refine wpTerm_ret_bupd ?_
            dsimp only [envGetList, List.reverse, List.reverseAux, List.map, envGet, List.getD,
              List.getElem?_cons_zero, Option.getD_some]
            have hreq := clamp_ult_toNat sz
            rw [hreq] at hptr_va hptr_64 ⊢
            rw [BitVec.zero_or] at hptr_al
            rw [emp_sepConj]
            exact pure_sepConj_intro_left ⟨hptr_nz, hptr_al16, hptr_al, hptr_va, hptr_64⟩ (Entails.refl _)
        | [] | _ :: _ :: _ | [.int .w8 _] | [.int .w16 _] | [.int .w32 _] | [.v128 _] | [.bool _] =>
            simp only [alignedAllocV4Spec]
            exact pure_elim False.elim
  | [] | [_] | _ :: _ :: _ :: _
  | [.int .w8 _, _] | [.int .w16 _, _] | [.int .w32 _, _] | [.v128 _, _] | [.bool _, _]
  | [.int .w64 _, .int .w8 _] | [.int .w64 _, .int .w16 _] | [.int .w64 _, .int .w32 _]
  | [.int .w64 _, .v128 _] | [.int .w64 _, .bool _] =>
      simp only [cxxNewAlignedV4Spec]
      exact pure_sepConj_elim_left False.elim

private theorem wp_operator_new_aligned_nothrow (onExit : ProcessOutcome → Prop)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail maxReq : Nat) (args : List Val) (ab : AllocaId → BitVec 64) :
    ((cxxNewAlignedV4Spec heap block physAvail slotsAvail maxReq).pre args ∗
      allocaRes operatorNewAlignedNothrow_l2.allocas ab) ⊢
      wpFnTerm arm64V4Arch .erased
        (singleCallEnvCtx (alignedAllocV4Spec heap block physAvail slotsAvail maxReq))
        { tlsBase := 0#64 } operatorNewAlignedNothrow_l2 ab
        (fun rets => |==> (allocaRes operatorNewAlignedNothrow_l2.allocas ab ∗
          (cxxNewAlignedV4Spec heap block physAvail slotsAvail maxReq).post args rets))
        (fun rets => |==> (allocaRes operatorNewAlignedNothrow_l2.allocas ab ∗
          (cxxNewAlignedV4Spec heap block physAvail slotsAvail maxReq).post args rets))
        (fun out _ => onExit out) args := by
  match args with
  | [.int .w64 sz, .int .w64 al] =>
      dsimp only [cxxNewAlignedV4Spec]
      rw [show operatorNewAlignedNothrow_l2.allocas = [] from rfl, allocaRes_nil, sepConj_emp]
      refine pure_sepConj_elim_left fun ⟨halign, hmax, hphys, hslots⟩ => ?_
      wp_erased_steps
      rw [← sepConj_emp (heap physAvail slotsAvail)]
      refine wpTerm_tailCall_step (envCtx := singleCallEnvCtx (alignedAllocV4Spec heap block physAvail slotsAvail maxReq))
        (spec := alignedAllocV4Spec heap block physAvail slotsAvail maxReq) rfl ?_ ?_
      · simp only [envGetList, List.reverse, List.reverseAux, List.map, envGet, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
          BitVec.zero_or, alignedAllocV4Spec]
        have hreq := clamp_ult_toNat sz
        have hreq1 : 1 ≤ (if (1#64 : BitVec 64).ult sz = true then sz else 1#64).toNat := by omega
        exact pure_sepConj_intro_left ⟨halign, hreq1, by omega, by rwa [hreq], by rwa [hreq]⟩ (Entails.refl _)
      · intro retVals
        simp only [envGetList, List.reverse, List.reverseAux, List.map, envGet, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, BitVec.zero_or]
        match retVals with
        | [.int .w64 ptr] =>
            dsimp only [alignedAllocV4Spec]
            have hreq := clamp_ult_toNat sz
            rw [hreq]
            exact Entails.trans (by sep_perm) (bupd_intro _)
        | [] | _ :: _ :: _ | [.int .w8 _] | [.int .w16 _] | [.int .w32 _] | [.v128 _] | [.bool _] =>
            simp only [alignedAllocV4Spec]
            exact pure_sepConj_elim_left False.elim
  | [] | [_] | _ :: _ :: _ :: _
  | [.int .w8 _, _] | [.int .w16 _, _] | [.int .w32 _, _] | [.v128 _, _] | [.bool _, _]
  | [.int .w64 _, .int .w8 _] | [.int .w64 _, .int .w16 _] | [.int .w64 _, .int .w32 _]
  | [.int .w64 _, .v128 _] | [.int .w64 _, .bool _] =>
      simp only [cxxNewAlignedV4Spec]
      exact pure_sepConj_elim_left False.elim

private theorem tailcall_jump26_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom} {targetSym : String}
    {spec : AbiSpec}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : pl.veneerAt atom.id 0 = none)
    (hcallee : AbiCallOk onExit (pl.symAddr targetSym) ctx spec)
    (hrel : relocSiteAt atom.relocs 0 =
      some { offset := 0, kind := .jump26, target := .sym targetSym false, addend := 0 } := by decide)
    (hw0 : (word32OfBytesLE atom.bytes 0) &&& 0xfc000000#32 = 0x14000000#32 := by decide)
    (halign : Nat.max atom.align 4 % 4 = 0 := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx spec := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  have hpc : pl.atomAddr atom.id = pl.atomAddr atom.id + BitVec.ofNat 64 0 := by simp
  rw [hpc]
  refine tail_atom_jump26_addend
    (r := { offset := 0, kind := .jump26, target := .sym targetSym false, addend := 0 })
    hcode hrel rfl rfl hw0 halign hsp (Nat.le_refl _) ?_
  simpa [LinkPlacement.callTargetAddend_noVeneer pl atom.id 0 _ 0 hven,
    LinkPlacement.resolveTarget] using hcallee

public section

/-! ## 3. Unaligned `operator new` / `operator new[]` (4 Atoms) -/

/-- `_Znwm` (`operator new(unsigned long)`): clamps `size == 0` to `1`, calls `malloc`, and
    returns the non-null pointer without reaching `abort`. -/
theorem operator_new_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {physAvail slotsAvail mallocStack : Nat}
    (hcode : ctx ⊢ CodeAtomLoaded operator_newAtom pl)
    (hven : pl.veneerAt operator_newAtom.id 0x10 = none)
    (hmalloc : AbiCallOk onExit (pl.symAddr "malloc") ctx
      (mallocNonOomSpec heap block physAvail slotsAvail mallocStack)) :
    AbiCallOk onExit (pl.atomAddr operator_newAtom.id) ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail (mallocStack + 16)) := by
  let pl' := maskDeadSymVeneer pl operator_newAtom.id 0x20 "abort"
  have hCode' : ctx ⊢ CodeAtomLoaded operator_newAtom pl' :=
    codeAtomLoaded_maskDeadSymVeneer operator_newAtom pl 0x10 0x20 "malloc" "abort"
      (by decide) (by decide) (by decide) hcode
  have hVen' : ctx ⊢ AtomVeneersLoaded operator_newAtom pl' :=
    atomVeneersLoaded_maskDeadSymVeneer operator_newAtom pl 0x10 0x20 "malloc" "abort"
      hven (by decide)
  have hLower := (operatorNew_lowerSoundWith onExit pl' ctx
    (singleCallEnvCtx (mallocV4Spec heap block physAvail slotsAvail))
    mallocStack (fun _ => mallocStack) hCode' hVen' (fun _ _ => Nat.le_refl _)
    (fun desc calleeCc sig spec hMem hCc hSig hEq => by
      subst hEq
      simp only [operatorNew_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      subst hMem
      have hCcEq : calleeCc = aapcs64CallConv 1 1 0 0 false := (Option.some.inj hCc).symm
      subst hCcEq
      rw [callConvToCallSig?_aapcs64_c 1 1 mallocStack (by omega) (by omega)] at hSig
      have hSigEq : sig = CallSig.c 1 1 mallocStack .sysv := (Option.some.inj hSig).symm
      subst hSigEq
      refine ⟨rfl, ?_⟩
      simpa [pl', maskDeadSymVeneer, LinkPlacement.resolveTarget, LinkPlacement.targetBase] using
        fnSpecAt_of_abiCallOk_v4_sysv
          (callConvToCallSig?_aapcs64_c 1 1 mallocStack (by omega) (by omega))
          (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hmalloc)).forget
  exact abiCallOk_of_v4_noTpidr (cc := operatorNew_cc)
    (v4Spec := cxxNewV4Spec heap block physAvail slotsAvail)
    (by dsimp only [cxxNewNonOomSpec, operatorNew_hints]; omega)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hLower
    (wp_operator_new_throwing onExit heap block physAvail slotsAvail)

#derive_fn_specs sym "_Znwm" from operator_new_atom_ok as operator_new_sym_ok

/-- `_Znam` (`operator new[](unsigned long)`): 1-instruction `b _Znwm` tail-call trampoline. -/
theorem operator_new_array_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {physAvail slotsAvail newStack : Nat}
    (hcode : ctx ⊢ CodeAtomLoaded operator_new_arrayAtom pl)
    (hven : pl.veneerAt operator_new_arrayAtom.id 0 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack)) :
    AbiCallOk onExit (pl.atomAddr operator_new_arrayAtom.id) ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack) :=
  tailcall_jump26_atom_ok hcode hven hnew

#derive_fn_specs sym "_Znam" from operator_new_array_atom_ok as operator_new_array_sym_ok

/-- `_ZnwmRKSt9nothrow_t` (`operator new(unsigned long, std::nothrow_t const&)`):
    clamps `size == 0` to `1` and tail-calls `malloc`. -/
theorem operator_new_nothrow_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {physAvail slotsAvail mallocStack : Nat}
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_newAtom pl)
    (hven : pl.veneerAt cxx_abi_operator_newAtom.id 0x08 = none)
    (hmalloc : AbiCallOk onExit (pl.symAddr "malloc") ctx
      (mallocNonOomSpec heap block physAvail slotsAvail mallocStack)) :
    AbiCallOk onExit (pl.atomAddr cxx_abi_operator_newAtom.id) ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail mallocStack) := by
  have hLower := (operatorNewNothrow_lowerSoundWith onExit pl ctx
    (singleCallEnvCtx (mallocV4Spec heap block physAvail slotsAvail))
    mallocStack (fun _ => mallocStack) hcode
    (atomVeneersLoaded_of_single_none cxx_abi_operator_newAtom pl 0x08 hven)
    (fun _ _ => Nat.le_refl _)
    (fun desc calleeCc sig spec hMem hCc hSig hEq => by
      subst hEq
      simp only [operatorNewNothrow_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      subst hMem
      have hCcEq : calleeCc = aapcs64CallConv 1 1 0 0 false := (Option.some.inj hCc).symm
      subst hCcEq
      rw [callConvToCallSig?_aapcs64_c 1 1 mallocStack (by omega) (by omega)] at hSig
      have hSigEq : sig = CallSig.c 1 1 mallocStack .sysv := (Option.some.inj hSig).symm
      subst hSigEq
      refine ⟨rfl, ?_⟩
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using
        fnSpecAt_of_abiCallOk_v4_sysv
          (callConvToCallSig?_aapcs64_c 1 1 mallocStack (by omega) (by omega))
          (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hmalloc)).forget
  exact abiCallOk_of_v4_noTpidr (cc := operatorNewNothrow_cc)
    (v4Spec := cxxNewV4Spec heap block physAvail slotsAvail)
    (by dsimp only [cxxNewNonOomSpec, operatorNewNothrow_hints]; omega)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hLower
    (wp_operator_new_nothrow onExit heap block physAvail slotsAvail)

#derive_fn_specs sym "_ZnwmRKSt9nothrow_t" from operator_new_nothrow_atom_ok as operator_new_nothrow_sym_ok

/-- `_ZnamRKSt9nothrow_t` (`operator new[](unsigned long, std::nothrow_t const&)`):
    clamps `size == 0` to `1` and tail-calls `malloc`. -/
theorem operator_new_array_nothrow_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {physAvail slotsAvail mallocStack : Nat}
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_new_arrayAtom pl)
    (hven : pl.veneerAt cxx_abi_operator_new_arrayAtom.id 0x08 = none)
    (hmalloc : AbiCallOk onExit (pl.symAddr "malloc") ctx
      (mallocNonOomSpec heap block physAvail slotsAvail mallocStack)) :
    AbiCallOk onExit (pl.atomAddr cxx_abi_operator_new_arrayAtom.id) ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail mallocStack) := by
  have hLower := (operatorNewArrayNothrow_lowerSoundWith onExit pl ctx
    (singleCallEnvCtx (mallocV4Spec heap block physAvail slotsAvail))
    mallocStack (fun _ => mallocStack) hcode
    (atomVeneersLoaded_of_single_none cxx_abi_operator_new_arrayAtom pl 0x08 hven)
    (fun _ _ => Nat.le_refl _)
    (fun desc calleeCc sig spec hMem hCc hSig hEq => by
      subst hEq
      simp only [operatorNewArrayNothrow_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      subst hMem
      have hCcEq : calleeCc = aapcs64CallConv 1 1 0 0 false := (Option.some.inj hCc).symm
      subst hCcEq
      rw [callConvToCallSig?_aapcs64_c 1 1 mallocStack (by omega) (by omega)] at hSig
      have hSigEq : sig = CallSig.c 1 1 mallocStack .sysv := (Option.some.inj hSig).symm
      subst hSigEq
      refine ⟨rfl, ?_⟩
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using
        fnSpecAt_of_abiCallOk_v4_sysv
          (callConvToCallSig?_aapcs64_c 1 1 mallocStack (by omega) (by omega))
          (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hmalloc)).forget
  exact abiCallOk_of_v4_noTpidr (cc := operatorNewArrayNothrow_cc)
    (v4Spec := cxxNewV4Spec heap block physAvail slotsAvail)
    (by dsimp only [cxxNewNonOomSpec, operatorNewArrayNothrow_hints]; omega)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hLower
    (wp_operator_new_nothrow onExit heap block physAvail slotsAvail)

#derive_fn_specs sym "_ZnamRKSt9nothrow_t" from operator_new_array_nothrow_atom_ok as operator_new_array_nothrow_sym_ok

/-! ## 4. Aligned `operator new` / `operator new[]` (4 Atoms) -/

/-- `_ZnwmSt11align_val_t` (`operator new(unsigned long, std::align_val_t)`):
    swaps `(size, align)` to `(align, max size 1)`, calls `aligned_alloc`, and returns
    the non-null aligned pointer without reaching `abort`. -/
theorem operator_new_aligned_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {physAvail slotsAvail maxReq alignedStack : Nat}
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_new_s5Atom pl)
    (hven : pl.veneerAt cxx_abi_operator_new_s5Atom.id 0x18 = none)
    (haligned : AbiCallOk onExit (pl.symAddr "aligned_alloc") ctx
      (alignedAllocNonOomSpec heap block physAvail slotsAvail maxReq alignedStack)) :
    AbiCallOk onExit (pl.atomAddr cxx_abi_operator_new_s5Atom.id) ctx
      (cxxNewAlignedNonOomSpec heap block physAvail slotsAvail maxReq (alignedStack + 16)) := by
  let pl' := maskDeadSymVeneer pl cxx_abi_operator_new_s5Atom.id 0x28 "abort"
  have hCode' : ctx ⊢ CodeAtomLoaded cxx_abi_operator_new_s5Atom pl' :=
    codeAtomLoaded_maskDeadSymVeneer cxx_abi_operator_new_s5Atom pl 0x18 0x28 "aligned_alloc" "abort"
      (by decide) (by decide) (by decide) hcode
  have hVen' : ctx ⊢ AtomVeneersLoaded cxx_abi_operator_new_s5Atom pl' :=
    atomVeneersLoaded_maskDeadSymVeneer cxx_abi_operator_new_s5Atom pl 0x18 0x28 "aligned_alloc" "abort"
      hven (by decide)
  have hLower := (operatorNewAligned_lowerSoundWith onExit pl' ctx
    (singleCallEnvCtx (alignedAllocV4Spec heap block physAvail slotsAvail maxReq))
    alignedStack (fun _ => alignedStack) hCode' hVen' (fun _ _ => Nat.le_refl _)
    (fun desc calleeCc sig spec hMem hCc hSig hEq => by
      subst hEq
      simp only [operatorNewAligned_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      subst hMem
      have hCcEq : calleeCc = aapcs64CallConv 2 1 0 0 false := (Option.some.inj hCc).symm
      subst hCcEq
      rw [callConvToCallSig?_aapcs64_c 2 1 alignedStack (by omega) (by omega)] at hSig
      have hSigEq : sig = CallSig.c 2 1 alignedStack .sysv := (Option.some.inj hSig).symm
      subst hSigEq
      refine ⟨rfl, ?_⟩
      simpa [pl', maskDeadSymVeneer, LinkPlacement.resolveTarget, LinkPlacement.targetBase] using
        fnSpecAt_of_abiCallOk_v4_sysv
          (callConvToCallSig?_aapcs64_c 2 1 alignedStack (by omega) (by omega))
          (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) haligned)).forget
  exact abiCallOk_of_v4_noTpidr (cc := operatorNewAligned_cc)
    (v4Spec := cxxNewAlignedV4Spec heap block physAvail slotsAvail maxReq)
    (by dsimp only [cxxNewAlignedNonOomSpec, operatorNewAligned_hints]; omega)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hLower
    (wp_operator_new_aligned_throwing onExit heap block physAvail slotsAvail maxReq)

#derive_fn_specs sym "_ZnwmSt11align_val_t" from operator_new_aligned_atom_ok as operator_new_aligned_sym_ok

/-- `_ZnamSt11align_val_t` (`operator new[](unsigned long, std::align_val_t)`):
    1-instruction `b _ZnwmSt11align_val_t` tail-call trampoline. -/
theorem operator_new_array_aligned_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {physAvail slotsAvail maxReq newStack : Nat}
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_new_array_s6Atom pl)
    (hven : pl.veneerAt cxx_abi_operator_new_array_s6Atom.id 0 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_ZnwmSt11align_val_t") ctx
      (cxxNewAlignedNonOomSpec heap block physAvail slotsAvail maxReq newStack)) :
    AbiCallOk onExit (pl.atomAddr cxx_abi_operator_new_array_s6Atom.id) ctx
      (cxxNewAlignedNonOomSpec heap block physAvail slotsAvail maxReq newStack) :=
  tailcall_jump26_atom_ok hcode hven hnew

#derive_fn_specs sym "_ZnamSt11align_val_t" from operator_new_array_aligned_atom_ok as operator_new_array_aligned_sym_ok

/-- `_ZnwmSt11align_val_tRKSt9nothrow_t`
    (`operator new(unsigned long, std::align_val_t, std::nothrow_t const&)`):
    swaps `(size, align)` to `(align, max size 1)` and tail-calls `aligned_alloc`. -/
theorem operator_new_aligned_nothrow_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {physAvail slotsAvail maxReq alignedStack : Nat}
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_new_s7Atom pl)
    (hven : pl.veneerAt cxx_abi_operator_new_s7Atom.id 0x10 = none)
    (haligned : AbiCallOk onExit (pl.symAddr "aligned_alloc") ctx
      (alignedAllocNonOomSpec heap block physAvail slotsAvail maxReq alignedStack)) :
    AbiCallOk onExit (pl.atomAddr cxx_abi_operator_new_s7Atom.id) ctx
      (cxxNewAlignedNonOomSpec heap block physAvail slotsAvail maxReq alignedStack) := by
  have hLower := (operatorNewAlignedNothrow_lowerSoundWith onExit pl ctx
    (singleCallEnvCtx (alignedAllocV4Spec heap block physAvail slotsAvail maxReq))
    alignedStack (fun _ => alignedStack) hcode
    (atomVeneersLoaded_of_single_none cxx_abi_operator_new_s7Atom pl 0x10 hven)
    (fun _ _ => Nat.le_refl _)
    (fun desc calleeCc sig spec hMem hCc hSig hEq => by
      subst hEq
      simp only [operatorNewAlignedNothrow_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      subst hMem
      have hCcEq : calleeCc = aapcs64CallConv 2 1 0 0 false := (Option.some.inj hCc).symm
      subst hCcEq
      rw [callConvToCallSig?_aapcs64_c 2 1 alignedStack (by omega) (by omega)] at hSig
      have hSigEq : sig = CallSig.c 2 1 alignedStack .sysv := (Option.some.inj hSig).symm
      subst hSigEq
      refine ⟨rfl, ?_⟩
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using
        fnSpecAt_of_abiCallOk_v4_sysv
          (callConvToCallSig?_aapcs64_c 2 1 alignedStack (by omega) (by omega))
          (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) haligned)).forget
  exact abiCallOk_of_v4_noTpidr (cc := operatorNewAlignedNothrow_cc)
    (v4Spec := cxxNewAlignedV4Spec heap block physAvail slotsAvail maxReq)
    (by dsimp only [cxxNewAlignedNonOomSpec, operatorNewAlignedNothrow_hints]; omega)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hLower
    (wp_operator_new_aligned_nothrow onExit heap block physAvail slotsAvail maxReq)

#derive_fn_specs sym "_ZnwmSt11align_val_tRKSt9nothrow_t" from operator_new_aligned_nothrow_atom_ok as operator_new_aligned_nothrow_sym_ok

/-- `_ZnamSt11align_val_tRKSt9nothrow_t`
    (`operator new[](unsigned long, std::align_val_t, std::nothrow_t const&)`):
    swaps `(size, align)` to `(align, max size 1)` and tail-calls `aligned_alloc`. -/
theorem operator_new_array_aligned_nothrow_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {physAvail slotsAvail maxReq alignedStack : Nat}
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_new_array_s8Atom pl)
    (hven : pl.veneerAt cxx_abi_operator_new_array_s8Atom.id 0x10 = none)
    (haligned : AbiCallOk onExit (pl.symAddr "aligned_alloc") ctx
      (alignedAllocNonOomSpec heap block physAvail slotsAvail maxReq alignedStack)) :
    AbiCallOk onExit (pl.atomAddr cxx_abi_operator_new_array_s8Atom.id) ctx
      (cxxNewAlignedNonOomSpec heap block physAvail slotsAvail maxReq alignedStack) := by
  have hLower := (operatorNewArrayAlignedNothrow_lowerSoundWith onExit pl ctx
    (singleCallEnvCtx (alignedAllocV4Spec heap block physAvail slotsAvail maxReq))
    alignedStack (fun _ => alignedStack) hcode
    (atomVeneersLoaded_of_single_none cxx_abi_operator_new_array_s8Atom pl 0x10 hven)
    (fun _ _ => Nat.le_refl _)
    (fun desc calleeCc sig spec hMem hCc hSig hEq => by
      subst hEq
      simp only [operatorNewArrayAlignedNothrow_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      subst hMem
      have hCcEq : calleeCc = aapcs64CallConv 2 1 0 0 false := (Option.some.inj hCc).symm
      subst hCcEq
      rw [callConvToCallSig?_aapcs64_c 2 1 alignedStack (by omega) (by omega)] at hSig
      have hSigEq : sig = CallSig.c 2 1 alignedStack .sysv := (Option.some.inj hSig).symm
      subst hSigEq
      refine ⟨rfl, ?_⟩
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using
        fnSpecAt_of_abiCallOk_v4_sysv
          (callConvToCallSig?_aapcs64_c 2 1 alignedStack (by omega) (by omega))
          (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) haligned)).forget
  exact abiCallOk_of_v4_noTpidr (cc := operatorNewArrayAlignedNothrow_cc)
    (v4Spec := cxxNewAlignedV4Spec heap block physAvail slotsAvail maxReq)
    (by dsimp only [cxxNewAlignedNonOomSpec, operatorNewArrayAlignedNothrow_hints]; omega)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hLower
    (wp_operator_new_aligned_nothrow onExit heap block physAvail slotsAvail maxReq)

#derive_fn_specs sym "_ZnamSt11align_val_tRKSt9nothrow_t" from operator_new_array_aligned_nothrow_atom_ok as operator_new_array_aligned_nothrow_sym_ok

/-! ## 5. All 12 `operator delete` / `operator delete[]` Overloads -/

/-- Generic 1-instruction `b free` tail-call lifter for any `operator delete` / `operator delete[]`
    trampoline atom. Works for ANY `free` contract `spec : AbiSpec` (both `freeSpec` and
    `freeNullSpec`, or custom allocator contracts). -/
theorem cxx_delete_tailcall_free_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom} {spec : AbiSpec}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : pl.veneerAt atom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec)
    (hrel : relocSiteAt atom.relocs 0 =
      some { offset := 0, kind := .jump26, target := .sym "free" false, addend := 0 } := by decide)
    (hw0 : (word32OfBytesLE atom.bytes 0) &&& 0xfc000000#32 = 0x14000000#32 := by decide)
    (halign : Nat.max atom.align 4 % 4 = 0 := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx spec :=
  tailcall_jump26_atom_ok hcode hven hfree hrel hw0 halign

/-- `_ZdlPv` (`operator delete(void*)`). -/
theorem operator_delete_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hcode : ctx ⊢ CodeAtomLoaded operator_deleteAtom pl)
    (hven : pl.veneerAt operator_deleteAtom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.atomAddr operator_deleteAtom.id) ctx spec :=
  cxx_delete_tailcall_free_ok hcode hven hfree

@[fn_spec "_ZdlPv"]
theorem operator_delete_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hsym : pl.symAddr "_ZdlPv" = pl.atomAddr operator_deleteAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded operator_deleteAtom pl)
    (hven : pl.veneerAt operator_deleteAtom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.symAddr "_ZdlPv") ctx spec :=
  hsym ▸ operator_delete_atom_ok hcode hven hfree

/-- `_ZdlPvm` (`operator delete(void*, unsigned long)`). -/
theorem operator_delete_sized_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_deleteAtom pl)
    (hven : pl.veneerAt cxx_abi_operator_deleteAtom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.atomAddr cxx_abi_operator_deleteAtom.id) ctx spec :=
  cxx_delete_tailcall_free_ok hcode hven hfree

@[fn_spec "_ZdlPvm"]
theorem operator_delete_sized_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hsym : pl.symAddr "_ZdlPvm" = pl.atomAddr cxx_abi_operator_deleteAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_deleteAtom pl)
    (hven : pl.veneerAt cxx_abi_operator_deleteAtom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx spec :=
  hsym ▸ operator_delete_sized_atom_ok hcode hven hfree

/-- `_ZdaPv` (`operator delete[](void*)`). -/
theorem operator_delete_array_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hcode : ctx ⊢ CodeAtomLoaded operator_delete_arrayAtom pl)
    (hven : pl.veneerAt operator_delete_arrayAtom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.atomAddr operator_delete_arrayAtom.id) ctx spec :=
  cxx_delete_tailcall_free_ok hcode hven hfree

@[fn_spec "_ZdaPv"]
theorem operator_delete_array_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hsym : pl.symAddr "_ZdaPv" = pl.atomAddr operator_delete_arrayAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded operator_delete_arrayAtom pl)
    (hven : pl.veneerAt operator_delete_arrayAtom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.symAddr "_ZdaPv") ctx spec :=
  hsym ▸ operator_delete_array_atom_ok hcode hven hfree

/-- `_ZdaPvm` (`operator delete[](void*, unsigned long)`). -/
theorem operator_delete_array_sized_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_delete_arrayAtom pl)
    (hven : pl.veneerAt cxx_abi_operator_delete_arrayAtom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.atomAddr cxx_abi_operator_delete_arrayAtom.id) ctx spec :=
  cxx_delete_tailcall_free_ok hcode hven hfree

@[fn_spec "_ZdaPvm"]
theorem operator_delete_array_sized_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hsym : pl.symAddr "_ZdaPvm" = pl.atomAddr cxx_abi_operator_delete_arrayAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_delete_arrayAtom pl)
    (hven : pl.veneerAt cxx_abi_operator_delete_arrayAtom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.symAddr "_ZdaPvm") ctx spec :=
  hsym ▸ operator_delete_array_sized_atom_ok hcode hven hfree

/-- `_ZdlPvRKSt9nothrow_t` (`operator delete(void*, std::nothrow_t const&)`). -/
theorem operator_delete_nothrow_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_delete_s13Atom pl)
    (hven : pl.veneerAt cxx_abi_operator_delete_s13Atom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.atomAddr cxx_abi_operator_delete_s13Atom.id) ctx spec :=
  cxx_delete_tailcall_free_ok hcode hven hfree

@[fn_spec "_ZdlPvRKSt9nothrow_t"]
theorem operator_delete_nothrow_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hsym : pl.symAddr "_ZdlPvRKSt9nothrow_t" = pl.atomAddr cxx_abi_operator_delete_s13Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_delete_s13Atom pl)
    (hven : pl.veneerAt cxx_abi_operator_delete_s13Atom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.symAddr "_ZdlPvRKSt9nothrow_t") ctx spec :=
  hsym ▸ operator_delete_nothrow_atom_ok hcode hven hfree

/-- `_ZdaPvRKSt9nothrow_t` (`operator delete[](void*, std::nothrow_t const&)`). -/
theorem operator_delete_array_nothrow_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_delete_array_s14Atom pl)
    (hven : pl.veneerAt cxx_abi_operator_delete_array_s14Atom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.atomAddr cxx_abi_operator_delete_array_s14Atom.id) ctx spec :=
  cxx_delete_tailcall_free_ok hcode hven hfree

@[fn_spec "_ZdaPvRKSt9nothrow_t"]
theorem operator_delete_array_nothrow_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hsym : pl.symAddr "_ZdaPvRKSt9nothrow_t" = pl.atomAddr cxx_abi_operator_delete_array_s14Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_delete_array_s14Atom pl)
    (hven : pl.veneerAt cxx_abi_operator_delete_array_s14Atom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.symAddr "_ZdaPvRKSt9nothrow_t") ctx spec :=
  hsym ▸ operator_delete_array_nothrow_atom_ok hcode hven hfree

/-- `_ZdlPvSt11align_val_t` (`operator delete(void*, std::align_val_t)`). -/
theorem operator_delete_aligned_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_delete_s15Atom pl)
    (hven : pl.veneerAt cxx_abi_operator_delete_s15Atom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.atomAddr cxx_abi_operator_delete_s15Atom.id) ctx spec :=
  cxx_delete_tailcall_free_ok hcode hven hfree

@[fn_spec "_ZdlPvSt11align_val_t"]
theorem operator_delete_aligned_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hsym : pl.symAddr "_ZdlPvSt11align_val_t" = pl.atomAddr cxx_abi_operator_delete_s15Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_delete_s15Atom pl)
    (hven : pl.veneerAt cxx_abi_operator_delete_s15Atom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.symAddr "_ZdlPvSt11align_val_t") ctx spec :=
  hsym ▸ operator_delete_aligned_atom_ok hcode hven hfree

/-- `_ZdaPvSt11align_val_t` (`operator delete[](void*, std::align_val_t)`). -/
theorem operator_delete_array_aligned_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_delete_array_s16Atom pl)
    (hven : pl.veneerAt cxx_abi_operator_delete_array_s16Atom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.atomAddr cxx_abi_operator_delete_array_s16Atom.id) ctx spec :=
  cxx_delete_tailcall_free_ok hcode hven hfree

@[fn_spec "_ZdaPvSt11align_val_t"]
theorem operator_delete_array_aligned_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hsym : pl.symAddr "_ZdaPvSt11align_val_t" = pl.atomAddr cxx_abi_operator_delete_array_s16Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_delete_array_s16Atom pl)
    (hven : pl.veneerAt cxx_abi_operator_delete_array_s16Atom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.symAddr "_ZdaPvSt11align_val_t") ctx spec :=
  hsym ▸ operator_delete_array_aligned_atom_ok hcode hven hfree

/-- `_ZdlPvmSt11align_val_t` (`operator delete(void*, unsigned long, std::align_val_t)`). -/
theorem operator_delete_sized_aligned_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_delete_s17Atom pl)
    (hven : pl.veneerAt cxx_abi_operator_delete_s17Atom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.atomAddr cxx_abi_operator_delete_s17Atom.id) ctx spec :=
  cxx_delete_tailcall_free_ok hcode hven hfree

@[fn_spec "_ZdlPvmSt11align_val_t"]
theorem operator_delete_sized_aligned_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hsym : pl.symAddr "_ZdlPvmSt11align_val_t" = pl.atomAddr cxx_abi_operator_delete_s17Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_delete_s17Atom pl)
    (hven : pl.veneerAt cxx_abi_operator_delete_s17Atom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.symAddr "_ZdlPvmSt11align_val_t") ctx spec :=
  hsym ▸ operator_delete_sized_aligned_atom_ok hcode hven hfree

/-- `_ZdaPvmSt11align_val_t` (`operator delete[](void*, unsigned long, std::align_val_t)`). -/
theorem operator_delete_array_sized_aligned_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_delete_array_s18Atom pl)
    (hven : pl.veneerAt cxx_abi_operator_delete_array_s18Atom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.atomAddr cxx_abi_operator_delete_array_s18Atom.id) ctx spec :=
  cxx_delete_tailcall_free_ok hcode hven hfree

@[fn_spec "_ZdaPvmSt11align_val_t"]
theorem operator_delete_array_sized_aligned_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hsym : pl.symAddr "_ZdaPvmSt11align_val_t" = pl.atomAddr cxx_abi_operator_delete_array_s18Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_delete_array_s18Atom pl)
    (hven : pl.veneerAt cxx_abi_operator_delete_array_s18Atom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.symAddr "_ZdaPvmSt11align_val_t") ctx spec :=
  hsym ▸ operator_delete_array_sized_aligned_atom_ok hcode hven hfree

/-- `_ZdlPvSt11align_val_tRKSt9nothrow_t`
    (`operator delete(void*, std::align_val_t, std::nothrow_t const&)`). -/
theorem operator_delete_aligned_nothrow_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_delete_s19Atom pl)
    (hven : pl.veneerAt cxx_abi_operator_delete_s19Atom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.atomAddr cxx_abi_operator_delete_s19Atom.id) ctx spec :=
  cxx_delete_tailcall_free_ok hcode hven hfree

@[fn_spec "_ZdlPvSt11align_val_tRKSt9nothrow_t"]
theorem operator_delete_aligned_nothrow_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hsym : pl.symAddr "_ZdlPvSt11align_val_tRKSt9nothrow_t" =
      pl.atomAddr cxx_abi_operator_delete_s19Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_delete_s19Atom pl)
    (hven : pl.veneerAt cxx_abi_operator_delete_s19Atom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.symAddr "_ZdlPvSt11align_val_tRKSt9nothrow_t") ctx spec :=
  hsym ▸ operator_delete_aligned_nothrow_atom_ok hcode hven hfree

/-- `_ZdaPvSt11align_val_tRKSt9nothrow_t`
    (`operator delete[](void*, std::align_val_t, std::nothrow_t const&)`). -/
theorem operator_delete_array_aligned_nothrow_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_delete_array_s20Atom pl)
    (hven : pl.veneerAt cxx_abi_operator_delete_array_s20Atom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.atomAddr cxx_abi_operator_delete_array_s20Atom.id) ctx spec :=
  cxx_delete_tailcall_free_ok hcode hven hfree

@[fn_spec "_ZdaPvSt11align_val_tRKSt9nothrow_t"]
theorem operator_delete_array_aligned_nothrow_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hsym : pl.symAddr "_ZdaPvSt11align_val_tRKSt9nothrow_t" =
      pl.atomAddr cxx_abi_operator_delete_array_s20Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_delete_array_s20Atom pl)
    (hven : pl.veneerAt cxx_abi_operator_delete_array_s20Atom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.symAddr "_ZdaPvSt11align_val_tRKSt9nothrow_t") ctx spec :=
  hsym ▸ operator_delete_array_aligned_nothrow_atom_ok hcode hven hfree

end

end VerifiedLibraries.CxxAbi

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Arm64.Trusted.Process.Semantics
import Arm64.Trusted.Surface.IncludeBytes
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import ProofLib.Object.Kcfi
import ProofLib.Process.StaticCarve
import ProofLib.Process.ElfInit
import ProofLib.SymExec.Stepper
import ProofLib.Arm64.Testing.V4.KcfiDemo.KcfiDemoAtoms
import ProofLib.Arm64.Testing.V4.KcfiDemo.KcfiDemoPlacement
import ProofLib.Arm64.Testing.V4.KcfiDemo.AddOpV4
import ProofLib.Arm64.Testing.V4.KcfiDemo.SubOpV4
import ProofLib.Arm64.Testing.V4.KcfiDemo.XorDirectV4
import ProofLib.Arm64.Testing.V4.KcfiDemo.ApplyTailV4
import ProofLib.Arm64.Testing.V4.KcfiDemo.ApplyTwiceV4
import ProofLib.Arm64.Testing.V4.KcfiDemo.DispatchV4
meta import Lean
meta import ProofLib.Process.StaticCarve

/-!
# End-to-End Clang `-fsanitize=kcfi` Verification Prototype (`KcfiPrototypeTests`)

Verifies a real Clang 22 `-O2 -ffunction-sections -fsanitize=kcfi` AArch64 static ELF binary
(`KcfiDemo/kcfi_demo.elf`) end-to-end with zero `sorry` and standard axioms only:
1. **Cert 1 + Cert 2 + L2 `MOVK` folding**: confirms non-zero entry offsets (`entryOff = 4` on
   KCFI-prefixed global and address-taken `static` functions, `entryOff = 0` on non-address-taken
   `static` functions), `NoTpidr`, and complete L2 elimination of `Op.undef` from LLVM's
   `movk w17, #lo16; movk w17, #hi16, lsl #16` type-hash materialization.
2. **Placement-generic `FnSpecAt` + `KcfiTagAt`**: proves `add_op`, `sub_op`, `xor_direct`,
   `apply_tail` (tail indirect `br x3` with KCFI check + `brk #0x8223`), `apply_twice` (two
   indirect `blr x21` calls reusing persistent `KcfiTagAt` + direct `bl xor_direct`), and
   `dispatch` over abstract `pl : LinkPlacement`.
3. **Closed whole-binary `ElfRunsTo`**: carves `kcfi_demo.elf` via `elab_static_carve`, proves
   `_start` (behind its own `+4` KCFI prefix word), and closes `ElfRunsTo` proving exit code `38`.
-/

set_option autoImplicit false

open _root_.Arm64 _root_.Arm64.Obj _root_.Arm64.Process
open AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.Process
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Arm64.Testing.V4.KcfiDemo
open ProofLib.Arm64.Testing.V4.KcfiDemo.AddOpV4
open ProofLib.Arm64.Testing.V4.KcfiDemo.SubOpV4
open ProofLib.Arm64.Testing.V4.KcfiDemo.XorDirectV4
open ProofLib.Arm64.Testing.V4.KcfiDemo.ApplyTailV4
open ProofLib.Arm64.Testing.V4.KcfiDemo.ApplyTwiceV4
open ProofLib.Arm64.Testing.V4.KcfiDemo.DispatchV4

namespace ProofLib.Arm64.Testing.V4.KcfiPrototypeTests

/-! ## 1. Cert 1/2, `entryOff`, & L2 `MOVK`-`undef` Elimination Checks -/

private def hasUndefOp (fn : V4Fn) : Bool :=
  fn.blocks.any fun blk => blk.ops.any fun
    | .undef _ => true
    | _ => false

theorem kcfi_entry_offsets_ok :
    add_op_hints.entryOff = 4 ∧
    sub_op_hints.entryOff = 4 ∧
    xor_direct_hints.entryOff = 0 ∧
    apply_tail_hints.entryOff = 4 ∧
    apply_twice_hints.entryOff = 4 ∧
    dispatch_hints.entryOff = 4 := by
  decide +kernel

theorem kcfi_l2_eliminates_movk_undef :
    hasUndefOp apply_tail_l1 = true ∧
    hasUndefOp apply_tail_l2 = false ∧
    hasUndefOp apply_twice_l1 = true ∧
    hasUndefOp apply_twice_l2 = false := by
  decide +kernel

/-! ## 2. Kernel-Reduced L2 Block Witnesses -/

private theorem add_op_l2_blk0 :
    add_op_l2.blocks[0]? = add_op_l1.blocks[0]? := by
  decide +kernel

private theorem sub_op_l2_blk0 :
    sub_op_l2.blocks[0]? = sub_op_l1.blocks[0]? := by
  decide +kernel

private theorem xor_direct_l2_blk0 :
    xor_direct_l2.blocks[0]? = xor_direct_l1.blocks[0]? := by
  decide +kernel

private theorem apply_tail_l2_blk0 :
    apply_tail_l2.blocks[0]? = some {
      params := [.int .w64, .int .w64, .int .w64],
      ops := [
        .pure (.const .w64 0#64) [],
        .pure (.bin .or .w64) [0, 3],
        .pure (.const .w64 0#64) [],
        .pure (.bin .or .w64) [0, 4],
        .pure (.const .w64 0#64) [],
        .pure (.bin .or .w64) [0, 5],
        .pure (.const .w64 0xfffffffffffffffc#64) [],
        .pure (.bin .add .w64) [5, 0],
        .load .w32 0,
        .pure (.const .w32 0x82b061ec#32) [],
        .pure (.cmp .eq .w32) [1, 0],
      ],
      term := .condBr 0 2 [7, 5, 9] 1 []
    } := by
  decide +kernel

private theorem apply_tail_l2_blk2 :
    apply_tail_l2.blocks[2]? = some {
      params := [.int .w64, .int .w64, .int .w64],
      ops := [],
      term := .tailCallInd 0 1 [2, 1]
    } := by
  decide +kernel

private theorem apply_twice_l2_blk0 :
    apply_twice_l2.blocks[0]? = some {
      params := [.int .w64, .int .w64, .int .w64],
      ops := [
        .pure (.const .w64 0#64) [],
        .pure (.bin .or .w64) [0, 2],
        .pure (.const .w64 0#64) [],
        .pure (.bin .or .w64) [0, 5],
        .pure (.const .w64 0#64) [],
        .pure (.bin .or .w64) [0, 6],
        .pure (.const .w64 0#64) [],
        .pure (.bin .or .w64) [0, 7],
        .pure (.const .w64 0#64) [],
        .pure (.bin .or .w64) [0, 9],
        .pure (.const .w64 0xfffffffffffffffc#64) [],
        .pure (.bin .add .w64) [7, 0],
        .load .w32 0,
        .pure (.const .w32 0x82b061ec#32) [],
        .pure (.cmp .eq .w32) [1, 0],
      ],
      term := .condBr 0 2 [9, 7, 5, 13, 11] 1 []
    } := by
  decide +kernel

private theorem apply_twice_l2_blk2 :
    apply_twice_l2.blocks[2]? = some {
      params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64],
      ops := [
        .callInd 0 1 [4, 3],
        .pure (.const .w64 0#64) [],
        .pure (.bin .or .w64) [0, 4],
        .pure (.const .w64 0xfffffffffffffffc#64) [],
        .pure (.bin .add .w64) [4, 0],
        .load .w32 0,
        .pure (.const .w32 0x82b061ec#32) [],
        .pure (.cmp .eq .w32) [1, 0],
      ],
      term := .condBr 0 4 [7, 5, 10, 9, 8] 3 []
    } := by
  decide +kernel

private theorem apply_twice_l2_blk4 :
    apply_twice_l2.blocks[4]? = some {
      params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64],
      ops := [
        .callInd 0 1 [4, 3],
        .pure (.const .w64 0#64) [],
        .pure (.bin .or .w64) [0, 1],
        .pure (.const .w64 0#64) [],
        .pure (.bin .or .w64) [0, 5],
        .pure (.const .w64 0#64) [],
        .pure (.bin .or .w64) [0, 8],
        .call 0 2 [2, 0],
        .pure (.bin .add .w64) [0, 5],
      ],
      term := .ret [0]
    } := by
  decide +kernel

private theorem dispatch_l2_blk0 :
    dispatch_l2.blocks[0]? = some {
      params := [.int .w64, .int .w64, .int .w64],
      ops := [
        .pure (.allocaAddr 0 0) [],
        .pure (.symAddr 0 0) [],
        .pure (.const .w64 1#64) [],
        .pure (.bin .and .w64) [5, 0],
        .pure (.const .w64 0#64) [],
        .pure (.cmp .slt .w64) [1, 0],
        .pure (.cmp .eq .w64) [2, 1],
        .pure (.constBool false) [],
        .pure (.symAddr 1 0) [],
        .pure (.const .w64 0#64) [],
        .pure (.bin .or .w64) [0, 10],
        .pure (.select (.int .w64)) [4, 2, 9],
        .pure (.const .w64 0#64) [],
        .pure (.bin .or .w64) [0, 14],
        .pure (.const .w64 0#64) [],
        .pure (.bin .or .w64) [0, 3],
        .call 2 1 [4, 17, 16],
        .pure (.const .w64 0#64) [],
        .pure (.bin .or .w64) [0, 1],
        .pure (.const .w64 0#64) [],
        .pure (.bin .or .w64) [0, 8],
        .pure (.const .w64 0#64) [],
        .pure (.bin .or .w64) [0, 8],
        .pure (.const .w64 0#64) [],
        .pure (.bin .or .w64) [0, 13],
        .call 3 1 [4, 2, 0],
        .pure (.bin .add .w64) [0, 7],
      ],
      term := .ret [0]
    } := by
  decide +kernel

/-! ## 3. Placement-Generic `KcfiTagAt` & V4 `FnSpecAt` Proofs -/

private abbrev kcfiBinOpHash : BitVec 32 := 0x82b061ec#32

private theorem entails_emp_any (P : SepProp) : P ⊢ emp :=
  Entails.trans (Entails.of_eq (sepConj_emp P).symm) (sepConj_elim_right P emp)

private theorem elim_ret1_sep {rets : List Val} {P : List (BitVec 64) → Prop} {R : SepProp}
    (Q : List Val → SepProp)
    (h : ∀ r : BitVec 64, P [r] → R ⊢ Q [.int .w64 r]) :
    (matchGprList 1 rets (fun rs => ⌜P rs⌝) ∗ R) ⊢ Q rets := by
  rcases rets with _ | ⟨vr, _ | _⟩
  · exact pure_sepConj_elim_left False.elim
  · cases vr with
    | int w r =>
      cases w <;> try exact pure_sepConj_elim_left False.elim
      exact pure_sepConj_elim_left (h r)
    | _ => exact pure_sepConj_elim_left False.elim
  · cases vr with
    | int w _ => cases w <;> exact pure_sepConj_elim_left False.elim
    | _ => exact pure_sepConj_elim_left False.elim

private theorem elim_ret1 {rets : List Val} {P : List (BitVec 64) → Prop}
    (Q : List Val → SepProp)
    (h : ∀ r : BitVec 64, P [r] → emp ⊢ Q [.int .w64 r]) :
    matchGprList 1 rets (fun rs => ⌜P rs⌝) ⊢ Q rets := by
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
  exact elim_ret1_sep Q h

/-- Shared V4 specification for a pure 2-arg `uint64_t → uint64_t → uint64_t` callback. -/
private def binOpV4Spec (g : BitVec 64 → BitVec 64 → BitVec 64) : V4CallSpec SepProp :=
  mkV4GprSpec 1 2 1 (fun _ => emp) (fun xs rs =>
    ⌜xs.length = 2 ∧ rs = [g (xs.getD 0 0#64) (xs.getD 1 0#64)]⌝)

private abbrev binOpCallSpec (g : BitVec 64 → BitVec 64 → BitVec 64) (stack : Nat := 0) :
    CallSpec :=
  V4CallSpec.toCallSpec (CallSig.c 2 1 stack .sysv) (binOpV4Spec g)

/-- Shared V4 specification for a 3-arg `(fnPtr, a, b) → r` indirect-call wrapper whose
    first argument is a function pointer carrying persistent `KcfiTagAt` and `FnSpecAt`. -/
private def wrap3V4Spec (f : BitVec 64) (outFn : BitVec 64 → BitVec 64 → BitVec 64) :
    V4CallSpec SepProp :=
  mkV4GprSpec 0 3 1
    (fun xs => ⌜xs.getD 0 0#64 = f⌝ ∗ KcfiTagAt f kcfiBinOpHash)
    (fun xs rs => ⌜rs = [outFn (xs.getD 1 0#64) (xs.getD 2 0#64)]⌝)

private abbrev wrap3CallSpec (f : BitVec 64) (outFn : BitVec 64 → BitVec 64 → BitVec 64)
    (stack : Nat) : CallSpec :=
  V4CallSpec.toCallSpec (CallSig.c 3 1 stack .sysv) (wrap3V4Spec f outFn)

private def dispatchV4Spec : V4CallSpec SepProp :=
  mkV4GprSpec 0 3 1
    (fun _ => emp)
    (fun xs rs =>
      let sel := xs.getD 0 0#64
      let a := xs.getD 1 0#64
      let b := xs.getD 2 0#64
      let g := if (sel &&& 1#64) == 0#64 then (fun x y => x - y) else (fun x y => x + y)
      ⌜rs = [g a b + (g (g a b) b + (a ^^^ b))]⌝)

private abbrev dispatchCallSpec : CallSpec :=
  V4CallSpec.toCallSpec (CallSig.c 3 1 96 .sysv) dispatchV4Spec

/-- Derive persistent `KcfiTagAt` for `add_op` (`+4`) from `CodeAtomLoaded add_opAtom pl`. -/
theorem add_op_kcfiTag (pl : LinkPlacement) :
    CodeAtomLoaded add_opAtom pl ⊢
      |==> KcfiTagAt (pl.atomAddr add_opAtomId + 4#64) kcfiBinOpHash :=
  codeAtomLoaded_kcfiTag (entryOff := 4) (hash := kcfiBinOpHash)

/-- Derive persistent `KcfiTagAt` for `sub_op` (`+4`) from `CodeAtomLoaded sub_opAtom pl`. -/
theorem sub_op_kcfiTag (pl : LinkPlacement) :
    CodeAtomLoaded sub_opAtom pl ⊢
      |==> KcfiTagAt (pl.atomAddr sub_opAtomId + 4#64) kcfiBinOpHash :=
  codeAtomLoaded_kcfiTag (entryOff := 4) (hash := kcfiBinOpHash)

/-- Placement-generic `FnSpecAt` for `add_op` at `pl.atomAddr add_opAtomId + 4#64`. -/
theorem add_op_spec (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded add_opAtom pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr add_opAtomId + 4#64) (binOpCallSpec (· + ·) 0) := by
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64, calls := fun _ _ _ => False, callsInd := fun _ _ _ => False }
  have hVen : ctx ⊢ AtomVeneersLoaded add_opAtom pl :=
    Entails.trans (entails_emp_any ctx) (atomVeneersLoaded_of_noRelocs rfl)
  have hLower := add_op_lowerSound onExit pl ctx envCtx hCode hVen
  refine fnSpecAt_of_abiLowerSoundTermNoTpidr_noAllocas (hAlloc := rfl)
    (callConvToCallSig?_aapcs64C 2 1 0) hLower fun args ab => ?_
  dsimp only [binOpV4Spec, mkV4GprSpec]
  refine matchGprList_elim2 (Q := fun vs => wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 }
    add_op_l2 ab ((binOpV4Spec (· + ·)).post vs) ((binOpV4Spec (· + ·)).post vs) (fun out _ => onExit out) vs)
    fun a b => ?_
  wp_erased_enter with add_op_l2_blk0
  wp_erased_steps
  dsimp only [binOpV4Spec, mkV4GprSpec, matchGprList, List.getD]
  refine pure_intro ⟨rfl, ?_⟩
  simp [BitVec.add_comm]

/-- Placement-generic `FnSpecAt` for `sub_op` (`STB_LOCAL`, `+4`) at `pl.atomAddr sub_opAtomId + 4#64`. -/
theorem sub_op_spec (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded sub_opAtom pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr sub_opAtomId + 4#64) (binOpCallSpec (· - ·) 0) := by
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64, calls := fun _ _ _ => False, callsInd := fun _ _ _ => False }
  have hVen : ctx ⊢ AtomVeneersLoaded sub_opAtom pl :=
    Entails.trans (entails_emp_any ctx) (atomVeneersLoaded_of_noRelocs rfl)
  have hLower := sub_op_lowerSound onExit pl ctx envCtx hCode hVen
  refine fnSpecAt_of_abiLowerSoundTermNoTpidr_noAllocas (hAlloc := rfl)
    (callConvToCallSig?_aapcs64C 2 1 0) hLower fun args ab => ?_
  dsimp only [binOpV4Spec, mkV4GprSpec]
  refine matchGprList_elim2 (Q := fun vs => wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 }
    sub_op_l2 ab ((binOpV4Spec (· - ·)).post vs) ((binOpV4Spec (· - ·)).post vs) (fun out _ => onExit out) vs)
    fun a b => ?_
  wp_erased_enter with sub_op_l2_blk0
  wp_erased_steps
  dsimp only [binOpV4Spec, mkV4GprSpec, matchGprList, List.getD]
  exact pure_intro ⟨rfl, rfl⟩

/-- Placement-generic `FnSpecAt` for `xor_direct` (non-address-taken `STB_LOCAL`, `+0`). -/
theorem xor_direct_spec (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded xor_directAtom pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr xor_directAtomId) (binOpCallSpec (· ^^^ ·) 0) := by
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64, calls := fun _ _ _ => False, callsInd := fun _ _ _ => False }
  have hVen : ctx ⊢ AtomVeneersLoaded xor_directAtom pl :=
    Entails.trans (entails_emp_any ctx) (atomVeneersLoaded_of_noRelocs rfl)
  have hLower := xor_direct_lowerSound onExit pl ctx envCtx hCode hVen
  refine fnSpecAt_of_abiLowerSoundTermNoTpidr_noAllocas (hAlloc := rfl)
    (callConvToCallSig?_aapcs64C 2 1 0) hLower fun args ab => ?_
  dsimp only [binOpV4Spec, mkV4GprSpec]
  refine matchGprList_elim2 (Q := fun vs => wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 }
    xor_direct_l2 ab ((binOpV4Spec (· ^^^ ·)).post vs) ((binOpV4Spec (· ^^^ ·)).post vs) (fun out _ => onExit out) vs)
    fun a b => ?_
  wp_erased_enter with xor_direct_l2_blk0
  wp_erased_steps
  dsimp only [binOpV4Spec, mkV4GprSpec, matchGprList, List.getD]
  refine pure_intro ⟨rfl, ?_⟩
  simp [BitVec.xor_comm]

/-- Placement-generic `FnSpecAt` for `apply_tail` (KCFI-checked tail indirect `br x3`).
    Steps through `LDUR w16, [x3, #-4]`, `CMP`, `B.EQ` (discharging `BRK #0x8223` unreachable),
    and `BR x3` tail call using persistent `KcfiTagAt`. -/
theorem apply_tail_spec (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (f : BitVec 64) (g : BitVec 64 → BitVec 64 → BitVec 64)
    (hCode : ctx ⊢ CodeAtomLoaded apply_tailAtom pl)
    (hCallee : ctx ⊢ FnSpecAt onExit f (binOpCallSpec g 0)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr apply_tailAtomId + 4#64) (wrap3CallSpec f g 0) := by
  let envCtx : Arm64EnvCtx := {
    symAddr := fun _ => 0#64
    calls := fun _ _ _ => False
    callsInd := fun targetPc ccId spec =>
      targetPc = f ∧ ccId = 1 ∧ spec = binOpV4Spec g
  }
  have hVen : ctx ⊢ AtomVeneersLoaded apply_tailAtom pl :=
    Entails.trans (entails_emp_any ctx) (atomVeneersLoaded_of_noRelocs rfl)
  have hLower := apply_tail_lowerSound onExit pl ctx envCtx hCode hVen
    (hIndCalls := fun desc calleeCc targetPc spec hMem hLk hInd => by
      rcases hInd with ⟨rfl, _, rfl⟩
      have hDesc : desc = { offset := 0x28, ccId := 1, flavor := .sysv, isTail := true } := by
        simpa [apply_tail_hints] using hMem
      subst hDesc
      have hCc : calleeCc = aapcs64CallConv 2 1 0 0 false := by
        have hLk' : some (aapcs64CallConv 2 1 0 0 false) = some calleeCc := hLk
        exact (Option.some.inj hLk').symm
      subst hCc
      exact ⟨0, CallSig.c 2 1 0 .sysv, Nat.le_refl 0,
        callConvToCallSig?_aapcs64C 2 1 0, hCallee⟩)
  refine fnSpecAt_of_abiLowerSoundTermNoTpidr_noAllocas (hAlloc := rfl)
    (callConvToCallSig?_aapcs64C 3 1 0) hLower fun args ab => ?_
  dsimp only [wrap3V4Spec, mkV4GprSpec]
  refine matchGprList_elim3 (Q := fun vs => wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 }
    apply_tail_l2 ab ((wrap3V4Spec f g).post vs) ((wrap3V4Spec f g).post vs) (fun out _ => onExit out) vs)
    fun fv a b => ?_
  refine pure_sepConj_elim_left fun hfeq => ?_
  simp only [List.getD] at hfeq
  subst hfeq
  rw [kcfiTagAt_eq_ptsTo_add_neg4]
  wp_erased_enter with apply_tail_l2_blk0
  wp_erased_pure
  simp only [BitVec.zero_or]
  -- KCFI check: load 4-byte hash word at `f - 4` (`LDUR w16, [x3, #-4]`)
  wp_erased_load
  wp_erased_pure
  dsimp only [wpOps]
  simp only [kcfiBinOpHash, beq_self_eq_true]
  -- Branch on `hash == 0x82b061ec` (true branch only; trap `BRK #0x8223` never taken)
  wp_erased_term
  wp_erased_enter with apply_tail_l2_blk2
  dsimp only [wpOps]
  have hInd : arm64V4Arch.hasCallInd envCtx fv 1 (binOpV4Spec g) := ⟨rfl, rfl, rfl⟩
  wp_erased_call hInd
  intro rets
  dsimp only [binOpV4Spec, mkV4GprSpec, matchGprList]
  refine elim_ret1_sep (fun rs => (wrap3V4Spec fv g).post [.int .w64 fv, .int .w64 a, .int .w64 b] rs)
    fun r ⟨_, hRet⟩ => ?_
  simp only [List.getD] at hRet
  dsimp only [wrap3V4Spec, mkV4GprSpec, matchGprList, List.getD]
  exact Entails.trans (entails_emp_any _) (pure_intro hRet)

/-- Placement-generic `FnSpecAt` for `apply_twice`: two KCFI-checked `BLR x21` calls reusing the
    exact same persistent `KcfiTagAt`, followed by a direct `BL xor_direct` call. -/
theorem apply_twice_spec (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (f : BitVec 64) (g : BitVec 64 → BitVec 64 → BitVec 64)
    (hCode : ctx ⊢ CodeAtomLoaded apply_twiceAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded apply_twiceAtom pl)
    (hCallee : ctx ⊢ FnSpecAt onExit f (binOpCallSpec g 0))
    (hXor : ctx ⊢ FnSpecAt onExit (pl.atomAddr xor_directAtomId) (binOpCallSpec (· ^^^ ·) 0)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr apply_twiceAtomId + 4#64)
      (wrap3CallSpec f (fun a b => g (g a b) b + (a ^^^ b)) 48) := by
  let envCtx : Arm64EnvCtx := {
    symAddr := fun _ => 0#64
    calls := fun sym ccId spec =>
      sym = 0 ∧ ccId = 2 ∧ spec = binOpV4Spec (· ^^^ ·)
    callsInd := fun targetPc ccId spec =>
      targetPc = f ∧ ccId = 1 ∧ spec = binOpV4Spec g
  }
  have hLower := apply_twice_lowerSound onExit pl ctx envCtx hCode hVen
    (hCalls := fun desc calleeCc sig spec hMem hLk hSig hCall => by
      rcases hCall with ⟨_, _, rfl⟩
      have hDesc : desc = { sym := 0, target := .atom xor_directAtomId 0, addend := 0, ccId := 2, stackNeed := 0, flavor := .sysv } := by
        simpa [apply_twice_hints] using hMem
      subst hDesc
      have hCc : calleeCc = aapcs64CallConv 2 1 0 0 false := by
        have hLk' : some (aapcs64CallConv 2 1 0 0 false) = some calleeCc := hLk
        exact (Option.some.inj hLk').symm
      subst hCc
      have hSigEq : sig = CallSig.c 2 1 0 .sysv :=
        Option.some.inj (hSig.symm.trans (callConvToCallSig?_aapcs64C 2 1 0))
      subst hSigEq
      refine ⟨rfl, ?_⟩
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hXor)
    (hIndCalls := fun desc calleeCc targetPc spec hMem hLk hInd => by
      rcases hInd with ⟨rfl, _, rfl⟩
      have hDesc : desc = { offset := 0x40, ccId := 1, flavor := .sysv, isTail := false } ∨
          desc = { offset := 0x60, ccId := 1, flavor := .sysv, isTail := false } := by
        simpa [apply_twice_hints] using hMem
      rcases hDesc with rfl | rfl <;> (
        have hCc : calleeCc = aapcs64CallConv 2 1 0 0 false := by
          have hLk' : some (aapcs64CallConv 2 1 0 0 false) = some calleeCc := hLk
          exact (Option.some.inj hLk').symm
        subst hCc
        exact ⟨0, CallSig.c 2 1 0 .sysv, Nat.le_refl 0,
          callConvToCallSig?_aapcs64C 2 1 0, hCallee⟩))
  refine fnSpecAt_of_abiLowerSoundTermNoTpidr_noAllocas (hAlloc := rfl)
    (callConvToCallSig?_aapcs64C 3 1 48) hLower fun args ab => ?_
  dsimp only [wrap3V4Spec, mkV4GprSpec]
  refine matchGprList_elim3 (Q := fun vs => wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 }
    apply_twice_l2 ab
    ((wrap3V4Spec f (fun a b => g (g a b) b + (a ^^^ b))).post vs)
    ((wrap3V4Spec f (fun a b => g (g a b) b + (a ^^^ b))).post vs)
    (fun out _ => onExit out) vs) fun fv a b => ?_
  refine pure_sepConj_elim_left fun hfeq => ?_
  simp only [List.getD] at hfeq
  subst hfeq
  rw [kcfiTagAt_eq_ptsTo_add_neg4]
  -- 1st KCFI check (`LDUR w16, [x21, #-4]`, `CMP`, `B.EQ` past `BRK #0x8235`)
  wp_erased_enter with apply_twice_l2_blk0
  wp_erased_pure
  simp only [BitVec.zero_or]
  wp_erased_load
  wp_erased_pure
  dsimp only [wpOps]
  simp only [kcfiBinOpHash, beq_self_eq_true]
  wp_erased_term
  -- 1st indirect call `BLR x21` (frame persistent `ptsTo (f - 4)` across call!)
  wp_erased_enter with apply_twice_l2_blk2
  have hInd : arm64V4Arch.hasCallInd envCtx fv 1 (binOpV4Spec g) := ⟨rfl, rfl, rfl⟩
  v4_call_with hInd with (ptsTo (fv + 0xfffffffffffffffc#64) .discarded (leBytes32 kcfiBinOpHash))
  · dsimp only [binOpV4Spec, mkV4GprSpec, matchGprList]
    exact Entails.of_eq (emp_sepConj _).symm
  · intro rets1
    dsimp only [binOpV4Spec, mkV4GprSpec, matchGprList]
    refine elim_ret1_sep (fun rs => wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab
      (fun out _ => onExit out) _ (rs.reverse ++ _) _) fun r1 ⟨_, hEq1⟩ => ?_
    simp only [List.getD, List.cons.injEq, and_true] at hEq1
    subst hEq1
    -- 2nd KCFI check reuses the exact same persistent `KcfiTagAt`!
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    wp_erased_pure
    simp only [BitVec.zero_or]
    wp_erased_load
    wp_erased_pure
    dsimp only [wpOps]
    simp only [kcfiBinOpHash, beq_self_eq_true]
    wp_erased_term
    -- 2nd indirect call `BLR x21`
    wp_erased_enter with apply_twice_l2_blk4
    wp_erased_call hInd
    intro rets2
    dsimp only [binOpV4Spec, mkV4GprSpec, matchGprList]
    refine elim_ret1_sep (fun rs => wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab
      (fun out _ => onExit out) _ (rs.reverse ++ _) _) fun r2 ⟨_, hEq2⟩ => ?_
    simp only [List.getD, List.cons.injEq, and_true] at hEq2
    subst hEq2
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    wp_erased_pure
    -- Direct call `BL xor_direct`
    have hDir : arm64V4Arch.hasCall envCtx 0 2 (binOpV4Spec (· ^^^ ·)) := ⟨rfl, rfl, rfl⟩
    wp_erased_call hDir
    intro rets3
    dsimp only [binOpV4Spec, mkV4GprSpec, matchGprList]
    refine elim_ret1_sep (fun rs => wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab
      (fun out _ => onExit out) _ (rs.reverse ++ _) _) fun r3 ⟨_, hEq3⟩ => ?_
    simp only [List.getD, List.cons.injEq, and_true] at hEq3
    subst hEq3
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    wp_erased_pure
    dsimp only [wpOps]
    wp_erased_term
    dsimp only [wrap3V4Spec, mkV4GprSpec, matchGprList, List.getD]
    refine Entails.trans (entails_emp_any _) (pure_intro ?_)
    simp [BitVec.zero_or, BitVec.add_comm]

/-- Placement-generic `FnSpecAt` for `dispatch` composing `add_op`, `sub_op`, `KcfiTagAt`,
    `apply_tail`, and `apply_twice`. -/
theorem dispatch_spec (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded dispatchAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded dispatchAtom pl)
    (hAddAddr : pl.symAddr "add_op" = pl.atomAddr add_opAtomId + 4#64)
    (hTailAddr : pl.symAddr "apply_tail" = pl.atomAddr apply_tailAtomId + 4#64)
    (hTwiceAddr : pl.symAddr "apply_twice" = pl.atomAddr apply_twiceAtomId + 4#64)
    (hAddTag : ctx ⊢ KcfiTagAt (pl.atomAddr add_opAtomId + 4#64) kcfiBinOpHash)
    (hSubTag : ctx ⊢ KcfiTagAt (pl.atomAddr sub_opAtomId + 4#64) kcfiBinOpHash)
    (hTailAdd : ctx ⊢ FnSpecAt onExit (pl.atomAddr apply_tailAtomId + 4#64)
      (wrap3CallSpec (pl.atomAddr add_opAtomId + 4#64) (· + ·) 0))
    (hTailSub : ctx ⊢ FnSpecAt onExit (pl.atomAddr apply_tailAtomId + 4#64)
      (wrap3CallSpec (pl.atomAddr sub_opAtomId + 4#64) (· - ·) 0))
    (hTwiceAdd : ctx ⊢ FnSpecAt onExit (pl.atomAddr apply_twiceAtomId + 4#64)
      (wrap3CallSpec (pl.atomAddr add_opAtomId + 4#64) (fun a b => (a + b) + b + (a ^^^ b)) 48))
    (hTwiceSub : ctx ⊢ FnSpecAt onExit (pl.atomAddr apply_twiceAtomId + 4#64)
      (wrap3CallSpec (pl.atomAddr sub_opAtomId + 4#64) (fun a b => (a - b) - b + (a ^^^ b)) 48)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr dispatchAtomId + 4#64) dispatchCallSpec := by
  let addPc := pl.atomAddr add_opAtomId + 4#64
  let subPc := pl.atomAddr sub_opAtomId + 4#64
  let envCtx : Arm64EnvCtx := {
    symAddr := fun s => if s == 0 then addPc else subPc
    calls := fun sym ccId spec =>
      ccId = 1 ∧
        ((sym = 2 ∧ (spec = wrap3V4Spec addPc (· + ·) ∨ spec = wrap3V4Spec subPc (· - ·))) ∨
         (sym = 3 ∧ (spec = wrap3V4Spec addPc (fun a b => (a + b) + b + (a ^^^ b)) ∨
                     spec = wrap3V4Spec subPc (fun a b => (a - b) - b + (a ^^^ b)))))
    callsInd := fun _ _ _ => False
  }
  have hLowerWith := dispatch_lowerSoundWith onExit pl ctx envCtx 48 (fun d => if d.sym == 2 then 0 else 48)
    hCode hVen
    (hStackLe := fun d hMem => by
      have hD : d = { sym := 2, target := .sym "apply_tail" false, addend := 0, ccId := 1, stackNeed := 0, flavor := .sysv } ∨
          d = { sym := 3, target := .sym "apply_twice" false, addend := 0, ccId := 1, stackNeed := 0, flavor := .sysv } := by
        simpa [dispatch_hints] using hMem
      rcases hD with rfl | rfl <;> decide)
    (hCalls := fun desc calleeCc sig spec hMem hLk hSig hCall => by
      have hD : desc = { sym := 2, target := .sym "apply_tail" false, addend := 0, ccId := 1, stackNeed := 0, flavor := .sysv } ∨
          desc = { sym := 3, target := .sym "apply_twice" false, addend := 0, ccId := 1, stackNeed := 0, flavor := .sysv } := by
        simpa [dispatch_hints] using hMem
      rcases hD with rfl | rfl
      · have hCc : calleeCc = aapcs64CallConv 3 1 0 0 false := by
          have hLk' : some (aapcs64CallConv 3 1 0 0 false) = some calleeCc := hLk
          exact (Option.some.inj hLk').symm
        subst hCc
        have hSigEq : sig = CallSig.c 3 1 0 .sysv :=
          Option.some.inj (hSig.symm.trans (callConvToCallSig?_aapcs64C 3 1 0))
        subst hSigEq
        rcases hCall with ⟨_, ⟨_, hSpec⟩ | ⟨hContra, _⟩⟩
        · refine ⟨rfl, ?_⟩
          have hRes : pl.resolveTarget (.sym "apply_tail" false) 0 = pl.atomAddr apply_tailAtomId + 4#64 := by
            simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hTailAddr
          rw [hRes]
          rcases hSpec with rfl | rfl
          · exact hTailAdd
          · exact hTailSub
        · cases hContra
      · have hCc : calleeCc = aapcs64CallConv 3 1 0 0 false := by
          have hLk' : some (aapcs64CallConv 3 1 0 0 false) = some calleeCc := hLk
          exact (Option.some.inj hLk').symm
        subst hCc
        have hSigEq : sig = CallSig.c 3 1 48 .sysv :=
          Option.some.inj (hSig.symm.trans (callConvToCallSig?_aapcs64C 3 1 48))
        subst hSigEq
        rcases hCall with ⟨_, ⟨hContra, _⟩ | ⟨_, hSpec⟩⟩
        · cases hContra
        · refine ⟨rfl, ?_⟩
          have hRes : pl.resolveTarget (.sym "apply_twice" false) 0 = pl.atomAddr apply_twiceAtomId + 4#64 := by
            simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hTwiceAddr
          rw [hRes]
          rcases hSpec with rfl | rfl
          · exact hTwiceAdd
          · exact hTwiceSub)
    (hSyms := fun desc hMem => by
      have hS : desc = { sym := 0, target := .sym "add_op" false, addend := 0 } ∨
          desc = { sym := 1, target := .atom sub_opAtomId 0, addend := 4 } := by
        simpa [dispatch_hints] using hMem
      rcases hS with rfl | rfl
      · simpa [envCtx, addPc, LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hAddAddr.symm
      · simp [envCtx, subPc, LinkPlacement.resolveTarget, LinkPlacement.targetBase])
  have hLower := hLowerWith.forget
  -- Thread persistent `hAddTag` / `hSubTag` from `ctx` into `dispatch_l2`
  refine fnSpecAt_of_abiCallOk (by
    rw [AbiCallOk.def_iff]
    intro rb cap hsp hcap
    have hAbi := abiCallOk_of_abiLowerSoundTermNoTpidr_noAllocas (hAlloc := rfl)
      (spec := {
        cc := 0
        pre := fun args => dispatchV4Spec.pre args ∗ KcfiTagAt addPc kcfiBinOpHash ∗ KcfiTagAt subPc kcfiBinOpHash
        post := dispatchV4Spec.post
      }) hLower fun args ab => ?_
    · rw [AbiCallOk.def_iff] at hAbi
      have hRun := hAbi rb cap hsp hcap
      refine Reaches.mono_pre ?_ hRun
      have hTags : ctx ⊢ (ctx ∗ KcfiTagAt addPc kcfiBinOpHash ∗ KcfiTagAt subPc kcfiBinOpHash) := by
        refine Entails.trans (Entails.of_eq (pers_dup ctx)) ?_
        refine sepConj_mono_right ctx ?_
        refine Entails.trans (Entails.of_eq (pers_dup ctx)) ?_
        exact sepConj_mono hAddTag hSubTag
      refine Entails.trans (sepConj_mono_left _ hTags) ?_
      have hPreEq : dispatchCallSpec.pre (dispatchCallSpec.sig.readArgs rb) =
          dispatchV4Spec.pre (readCallConvArgs dispatch_cc rb) := rfl
      dsimp only [V4CallSpec.toCallSpec, CallSpec.toAbiSpec, V4CallSpec.toAbiSpec]
      rw [hPreEq]
      sep_perm
    -- V4 WP proof of `dispatch_l2`
    dsimp only [dispatchV4Spec, mkV4GprSpec]
    refine matchGprList_sep_elim 3 args _ _ (fun vs => wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 }
      dispatch_l2 ab (dispatchV4Spec.post vs) (dispatchV4Spec.post vs) (fun out _ => onExit out) vs) fun xs hLen => ?_
    rcases xs with _ | ⟨sel, _ | ⟨a, _ | ⟨b, _ | _⟩⟩⟩ <;> simp at hLen
    dsimp only [List.map]
    wp_erased_enter with dispatch_l2_blk0
    wp_erased_pure
    have hSym0 : arm64V4Arch.symAddr envCtx 0 = addPc := rfl
    have hSym1 : arm64V4Arch.symAddr envCtx 1 = subPc := rfl
    simp only [hSym0, hSym1, BitVec.zero_or]
    have hPureIntro : ∀ {P : SepProp} {φ : Prop}, φ → P ⊢ (⌜φ⌝ ∗ P) := fun hφ =>
      Entails.trans (Entails.of_eq (emp_sepConj _).symm) (sepConj_mono_left _ (pure_intro hφ))
    by_cases hSel : (sel &&& 1#64) == 0#64
    · -- Even selector -> `sub_op`
      have hCall1 : arm64V4Arch.hasCall envCtx 2 1 (wrap3V4Spec subPc (· - ·)) :=
        ⟨rfl, Or.inl ⟨rfl, Or.inr rfl⟩⟩
      have hCall2 : arm64V4Arch.hasCall envCtx 3 1
          (wrap3V4Spec subPc (fun x y => (x - y) - y + (x ^^^ y))) :=
        ⟨rfl, Or.inr ⟨rfl, Or.inr rfl⟩⟩
      v4_call_with hCall1 with (KcfiTagAt subPc kcfiBinOpHash)
      · dsimp only [wrap3V4Spec, mkV4GprSpec, matchGprList, List.getD]
        simp only [hSel, ↓reduceIte]
        refine Entails.trans (sepConj_elim_right _ _) ?_
        refine Entails.trans (sepConj_elim_right _ _) ?_
        exact Entails.trans (Entails.of_eq (pers_dup _))
          (sepConj_mono_left _ (hPureIntro rfl))
      · intro rets1
        dsimp only [wrap3V4Spec, mkV4GprSpec, matchGprList]
        refine elim_ret1_sep (fun rs => wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab
          (fun out _ => onExit out) _ (rs.reverse ++ _) _) fun r1 hEq1 => ?_
        simp only [List.getD, List.cons.injEq, and_true] at hEq1
        subst hEq1
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
        wp_erased_pure
        simp only [hSel, ↓reduceIte, BitVec.zero_or]
        v4_call_with hCall2 with emp
        · dsimp only [wrap3V4Spec, mkV4GprSpec, matchGprList, List.getD]
          exact Entails.trans (Entails.of_eq (sepConj_emp _).symm) (sepConj_mono_left _ (hPureIntro rfl))
        · intro rets2
          dsimp only [wrap3V4Spec, mkV4GprSpec, matchGprList]
          refine elim_ret1_sep (fun rs => wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab
            (fun out _ => onExit out) _ (rs.reverse ++ _) _) fun r2 hEq2 => ?_
          simp only [List.getD, List.cons.injEq, and_true] at hEq2
          subst hEq2
          simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
          wp_erased_pure
          dsimp only [wpOps]
          wp_erased_term
          dsimp only [dispatchV4Spec, mkV4GprSpec, matchGprList, List.getD]
          refine pure_intro ?_
          simp [hSel, BitVec.add_comm]
    · -- Odd selector -> `add_op`
      have hCall1 : arm64V4Arch.hasCall envCtx 2 1 (wrap3V4Spec addPc (· + ·)) :=
        ⟨rfl, Or.inl ⟨rfl, Or.inl rfl⟩⟩
      have hCall2 : arm64V4Arch.hasCall envCtx 3 1
          (wrap3V4Spec addPc (fun x y => (x + y) + y + (x ^^^ y))) :=
        ⟨rfl, Or.inr ⟨rfl, Or.inl rfl⟩⟩
      v4_call_with hCall1 with (KcfiTagAt addPc kcfiBinOpHash)
      · dsimp only [wrap3V4Spec, mkV4GprSpec, matchGprList, List.getD]
        simp only [hSel]
        refine Entails.trans (sepConj_elim_right _ _) ?_
        refine Entails.trans (sepConj_elim_left _ _) ?_
        exact Entails.trans (Entails.of_eq (pers_dup _))
          (sepConj_mono_left _ (hPureIntro rfl))
      · intro rets1
        dsimp only [wrap3V4Spec, mkV4GprSpec, matchGprList]
        refine elim_ret1_sep (fun rs => wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab
          (fun out _ => onExit out) _ (rs.reverse ++ _) _) fun r1 hEq1 => ?_
        simp only [List.getD, List.cons.injEq, and_true] at hEq1
        subst hEq1
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
        wp_erased_pure
        simp only [hSel, BitVec.zero_or]
        v4_call_with hCall2 with emp
        · dsimp only [wrap3V4Spec, mkV4GprSpec, matchGprList, List.getD]
          exact Entails.trans (Entails.of_eq (sepConj_emp _).symm) (sepConj_mono_left _ (hPureIntro rfl))
        · intro rets2
          dsimp only [wrap3V4Spec, mkV4GprSpec, matchGprList]
          refine elim_ret1_sep (fun rs => wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab
            (fun out _ => onExit out) _ (rs.reverse ++ _) _) fun r2 hEq2 => ?_
          simp only [List.getD, List.cons.injEq, and_true] at hEq2
          subst hEq2
          simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
          wp_erased_pure
          dsimp only [wpOps]
          wp_erased_term
          dsimp only [dispatchV4Spec, mkV4GprSpec, matchGprList, List.getD]
          refine pure_intro ?_
          simp [hSel, BitVec.add_comm])

/-! ## 4. Closed Whole-Binary `ElfRunsTo` on Real Clang 22 `-O2 -fsanitize=kcfi` Static ELF -/

/-- The real Clang 22 `-O2 -ffunction-sections -fsanitize=kcfi` + `ld.lld` static AArch64 ELF. -/
private def kcfiDemoElfBytes : List (BitVec 8) :=
  file_bytes% "KcfiDemo/kcfi_demo.elf"
    sha256 "66e8081fbb068d29b387936b24ff835f047028241679a9fad3f55e56546579cc"

elab_static_carve kcfiDemo from kcfiDemoElfBytes using kcfiDemoStaticConfig

/-- Derive persistent `KcfiTagAt` for `add_op` and `sub_op` alongside `kcfiDemoLoadedCtx`. -/
private def kcfiDemoCtx : SepProp :=
  kcfiDemoLoadedCtx ∗
    KcfiTagAt (kcfiDemoPl.atomAddr add_opAtomId + 4#64) kcfiBinOpHash ∗
    KcfiTagAt (kcfiDemoPl.atomAddr sub_opAtomId + 4#64) kcfiBinOpHash

private instance : SepPersistent kcfiDemoCtx := by
  unfold kcfiDemoCtx
  infer_instance

private theorem kcfiDemoLoadedCtx_to_kcfiDemoCtx :
    kcfiDemoLoadedCtx ⊢ |==> kcfiDemoCtx := by
  have hAddCode : kcfiDemoLoadedCtx ⊢ CodeAtomLoaded add_opAtom kcfiDemoPl :=
    kcfiDemoLoadedCtx_extract _
  have hSubCode : kcfiDemoLoadedCtx ⊢ CodeAtomLoaded sub_opAtom kcfiDemoPl :=
    kcfiDemoLoadedCtx_extract _
  have hAddTag : kcfiDemoLoadedCtx ⊢
      |==> KcfiTagAt (kcfiDemoPl.atomAddr add_opAtomId + 4#64) kcfiBinOpHash :=
    Entails.trans hAddCode (add_op_kcfiTag kcfiDemoPl)
  have hSubTag : kcfiDemoLoadedCtx ⊢
      |==> KcfiTagAt (kcfiDemoPl.atomAddr sub_opAtomId + 4#64) kcfiBinOpHash :=
    Entails.trans hSubCode (sub_op_kcfiTag kcfiDemoPl)
  unfold kcfiDemoCtx
  refine Entails.trans (Entails.of_eq (pers_dup kcfiDemoLoadedCtx)) ?_
  refine Entails.trans (sepConj_mono_right kcfiDemoLoadedCtx
    (Entails.trans (Entails.of_eq (pers_dup kcfiDemoLoadedCtx))
      (bupd_sep_pair hAddTag hSubTag))) ?_
  exact bupd_frame_l _ _

private theorem kcfiDemo_dispatch_abi (onExit : ProcessOutcome → Prop) :
    AbiCallOk onExit (kcfiDemoPl.atomAddr dispatchAtomId + 4#64) kcfiDemoCtx
      dispatchCallSpec.toAbiSpec .sysv := by
  have hAddCode : kcfiDemoCtx ⊢ CodeAtomLoaded add_opAtom kcfiDemoPl :=
    Entails.trans (sepConj_elim_left _ _) (kcfiDemoLoadedCtx_extract _)
  have hSubCode : kcfiDemoCtx ⊢ CodeAtomLoaded sub_opAtom kcfiDemoPl :=
    Entails.trans (sepConj_elim_left _ _) (kcfiDemoLoadedCtx_extract _)
  have hXorCode : kcfiDemoCtx ⊢ CodeAtomLoaded xor_directAtom kcfiDemoPl :=
    Entails.trans (sepConj_elim_left _ _) (kcfiDemoLoadedCtx_extract _)
  have hTailCode : kcfiDemoCtx ⊢ CodeAtomLoaded apply_tailAtom kcfiDemoPl :=
    Entails.trans (sepConj_elim_left _ _) (kcfiDemoLoadedCtx_extract _)
  have hTwiceCode : kcfiDemoCtx ⊢ CodeAtomLoaded apply_twiceAtom kcfiDemoPl :=
    Entails.trans (sepConj_elim_left _ _) (kcfiDemoLoadedCtx_extract _)
  have hDispCode : kcfiDemoCtx ⊢ CodeAtomLoaded dispatchAtom kcfiDemoPl :=
    Entails.trans (sepConj_elim_left _ _) (kcfiDemoLoadedCtx_extract _)
  have hTwiceVen : kcfiDemoCtx ⊢ AtomVeneersLoaded apply_twiceAtom kcfiDemoPl :=
    Entails.trans (entails_emp_any _) (atomVeneersLoaded_of_noVeneers (fun _ => rfl))
  have hDispVen : kcfiDemoCtx ⊢ AtomVeneersLoaded dispatchAtom kcfiDemoPl :=
    Entails.trans (entails_emp_any _) (atomVeneersLoaded_of_noVeneers (fun _ => rfl))
  have hAddTag : kcfiDemoCtx ⊢ KcfiTagAt (kcfiDemoPl.atomAddr add_opAtomId + 4#64) kcfiBinOpHash :=
    Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)
  have hSubTag : kcfiDemoCtx ⊢ KcfiTagAt (kcfiDemoPl.atomAddr sub_opAtomId + 4#64) kcfiBinOpHash :=
    Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _)
  have hAdd := add_op_spec onExit kcfiDemoPl kcfiDemoCtx hAddCode
  have hSub := sub_op_spec onExit kcfiDemoPl kcfiDemoCtx hSubCode
  have hXor := xor_direct_spec onExit kcfiDemoPl kcfiDemoCtx hXorCode
  have hTailAdd := apply_tail_spec onExit kcfiDemoPl kcfiDemoCtx _ _ hTailCode hAdd
  have hTailSub := apply_tail_spec onExit kcfiDemoPl kcfiDemoCtx _ _ hTailCode hSub
  have hTwiceAdd := apply_twice_spec onExit kcfiDemoPl kcfiDemoCtx _ _ hTwiceCode hTwiceVen hAdd hXor
  have hTwiceSub := apply_twice_spec onExit kcfiDemoPl kcfiDemoCtx _ _ hTwiceCode hTwiceVen hSub hXor
  have hDisp := dispatch_spec onExit kcfiDemoPl kcfiDemoCtx hDispCode hDispVen
    (by decide) (by decide) (by decide) hAddTag hSubTag hTailAdd hTailSub hTwiceAdd hTwiceSub
  exact abiCallOk_of_fnSpecAt hDisp

/-- Closed whole-binary `ElfRunsTo` theorem for the real Clang 22 `-O2 -fsanitize=kcfi`
    static AArch64 ELF binary `kcfi_demo.elf`: for every valid Linux process input, execution
    passes all KCFI type-hash checks and exits cleanly with exit code `38`. -/
theorem kcfiDemo_elfRunsTo :
    ElfRunsTo kcfiDemoElfBytes
      ProcessInputs.Valid
      (fun _ out => out.exitCode = 38#64 ∧ out.signal = none)
      (fun _ _ => False)
      Program.pureMem := by
  obtain ⟨img, hparse, _, hentry, hphdr, hphent, hphnum, hbrk⟩ := kcfiDemo_parse_ok
  refine elfRunsTo_of_loadState_reaches hparse hbrk (fun _ h => h) fun inputs s0 hvalid hload => ?_
  obtain ⟨_, _, _, _, hspAl, hcap10k, _, _, _, _, _, _, _, _, _⟩ :=
    loadState_state_props hvalid hbrk hload
  have hWorld := kcfiDemo_world_init hparse hentry hphdr hphent hphnum hbrk hvalid hload
  refine Reaches.bupd_left hWorld ?_
  refine Reaches.bupd_left (Entails.trans (sepConj_mono_left _ kcfiDemoLoadedCtx_to_kcfiDemoCtx) (bupd_frame_r _ _)) ?_
  have hStartCode : kcfiDemoCtx ⊢ CodeAtomLoaded startAtom kcfiDemoPl :=
    Entails.trans (sepConj_elim_left _ _) (kcfiDemoLoadedCtx_extract _)
  have hDispAbi := kcfiDemo_dispatch_abi (fun out => out.exitCode = 38#64 ∧ out.signal = none)
  have hEntryEq : img.entry = kcfiDemoPl.atomAddr startAtomId + 4#64 := by
    rw [hentry]; decide
  rw [hEntryEq]
  let cap := s0.sp.toNat - execveStackBaseNat inputs
  have hCapGe : 16 + 96 ≤ cap := by omega
  refine Reaches.mono_pre
    (Entails.trans
      (show _ ⊢ (kcfiDemoCtx ∗ regsOwn (initMachineRegs s0.sp) ∗ StackBelow s0.sp cap ∗
        stdoutStream [] ∗ stderrStream [] ∗ fsEntries .full (initFsState inputs).entries) ∗
        (ExecveStackLayout s0.sp inputs 0x200040#64 56 4 0x210348#64 ∗
         kcfiDemoWritableInit ∗ tpidrOwn .full 0#64 ∗ brkOwn img.brkStart img.brkStart ∗
         physMem inputs.init.physMemAvail ∗ fdCredit (FsState.maxOpenFds - 3) ∗ vaSlots 3998 ∗
         sigAltStackOwn {} ∗ stdinStream inputs.stdin ∗
         fdOwn 1#64 .full stdioOutFdEntry ∗ fdOwn 2#64 .full stdioOutFdEntry) by sep_perm)
      (sepConj_elim_left _ _)) ?_
  sym_stack_alloc 16
  dsimp only [initMachineRegs]
  sym_steps 5
  have hDispTarget : kcfiDemoPl.callTarget startAtom.id 24 (.sym "dispatch" false) =
      kcfiDemoPl.atomAddr dispatchAtomId + 4#64 := by decide
  rw [← hDispTarget] at hDispAbi
  let dispSimpleSpec : AbiSpec := {
    stackNeed := 96
    pre := fun _ => emp
    post := fun rb rb' => ⌜rb.x0 = 1#64 → rb.x1 = 10#64 → rb.x2 = 3#64 → rb'.x0 = 38#64⌝
  }
  have hDispSimple :
      AbiCallOk (fun out => out.exitCode = 38#64 ∧ out.signal = none)
        (kcfiDemoPl.callTarget startAtom.id 24 (.sym "dispatch" false)) kcfiDemoCtx
        dispSimpleSpec .sysv := by
    rw [AbiCallOk.def_iff] at hDispAbi ⊢
    intro rb cap' hsp' hcap'
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ (hDispAbi rb cap' hsp' hcap'))
    · dsimp only [dispSimpleSpec, dispatchCallSpec, dispatchV4Spec, mkV4GprSpec,
        V4CallSpec.toCallSpec, CallSpec.toAbiSpec, CallSig.c, CallSig.readArgs,
        abiValToValExact, matchGprList]
      exact Entails.rfl
    · intro pc'
      refine sepConj_mono_right _ (sepExists_mono fun rb' =>
        sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      dsimp only [dispSimpleSpec, dispatchCallSpec, dispatchV4Spec, mkV4GprSpec,
        V4CallSpec.toCallSpec, CallSpec.toAbiSpec, CallSig.c, CallSig.readArgs, CallSig.readRets,
        abiValToValExact, matchGprList, List.getD]
      refine pure_elim fun hEq => pure_intro fun hx0 hx1 hx2 => ?_
      simp only [readGpr8, hx0, hx1, hx2, List.cons.injEq, and_true] at hEq
      rw [hEq]
      decide
  sym_call hDispSimple
  sym_steps 1
  have hPull : ∀ (A B C D : SepProp) (φ : Prop),
      (A ∗ B ∗ C ∗ ⌜φ⌝ ∗ D) ⊢ (⌜φ⌝ ∗ (A ∗ B ∗ C ∗ D)) := fun _ _ _ _ _ => by sep_perm
  refine Reaches.mono_pre (hPull _ _ _ _ _) (Reaches.pure_left fun hPost => ?_)
  have hPullSvc : ∀ (A B C P1 Out Err Fs : SepProp),
      (A ∗ B ∗ C ∗ P1 ∗ Out ∗ Err ∗ Fs) ⊢ (A ∗ B ∗ Out ∗ Err ∗ Fs ∗ (C ∗ P1)) :=
    fun _ _ _ _ _ _ _ => by sep_perm
  refine Reaches.mono_pre (hPullSvc _ _ _ _ _ _ _) ?_
  exact step_atom_svc_exit_group_noReloc (atom := startAtom) (pl := kcfiDemoPl) (off := 0x20)
    hStartCode (hnr := by simp [SYS_EXIT_GROUP])
    (hexit := fun _ _ => ⟨by dsimp only; rw [hPost (by decide) (by decide) (by decide)]; rfl, rfl⟩)

/-- info: '_private.ProofLib.Arm64.Testing.V4.KcfiPrototypeTests.0.ProofLib.Arm64.Testing.V4.KcfiPrototypeTests.kcfiDemo_elfRunsTo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms kcfiDemo_elfRunsTo

end ProofLib.Arm64.Testing.V4.KcfiPrototypeTests


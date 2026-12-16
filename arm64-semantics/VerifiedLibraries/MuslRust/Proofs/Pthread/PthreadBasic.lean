/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms

/-!
# Lightweight Musl & Pthread Leaves (`VerifiedLibraries.MuslRust.Proofs.Pthread.PthreadBasic`)

Placement-generic `AbiCallOk` specifications for lightweight musl/pthread leaves:
- `__aio_close` (`4 B`, identity `ret`, `aioCloseSpec`)
- `pthread_self` (`12 B`, `mrs x0, tpidr_el0; sub x0, x0, #0xc8`)
- `pthread_attr_destroy` (`8 B`, returns `0`)
- `pthread_attr_getguardsize` (`20 B`, reads `[attr + 8]`, stores to `*guardsize`, returns `0`)
- `pthread_attr_getstack` (`40 B`, returns `EINVAL` if `[attr + 16] == 0`, else stores base & size)
- `pause` (`52 B`, parametric over `__syscall_cp(73)` and `__syscall_ret`)
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

public section

/-- `AbiSpec` for `__aio_close(fd)` (`4 B` dummy `ret`): returns `x0` unchanged. -/
@[expose] def aioCloseSpec : AbiSpec where
  stackNeed := 0
  pre _ := emp
  post rb rb' := ⌜rb'.x0 = rb.x0⌝

theorem aio_close_musl_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr aio_closeAtom.id)
      (CodeAtomLoaded aio_closeAtom pl) aioCloseSpec := by
  apply AbiCallOk.of_exact_stack
  intro rb0 _hsp
  dsimp only [aioCloseSpec]
  sym_steps
  sym_ret!

theorem aio_close_musl_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__aio_close" = pl.atomAddr aio_closeAtom.id) :
    AbiCallOk onExit (pl.symAddr "__aio_close")
      (CodeAtomLoaded aio_closeAtom pl) aioCloseSpec := by
  rw [hsym]
  exact aio_close_musl_atom_ok onExit pl

/-- `AbiSpec` for `pthread_self()` (`12 B`): returns `tp - 0xc8#64` in `x0`. -/
@[expose] def pthreadSelfSpec (tp : BitVec 64) (dqTp : Dfrac) : AbiSpec where
  stackNeed := 0
  pre _ := tpidrOwn dqTp tp
  post _ rb' := ⌜rb'.x0 = tp - 0xc8#64⌝ ∗ tpidrOwn dqTp tp

theorem pthread_self_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (tp : BitVec 64) (dqTp : Dfrac) :
    AbiCallOk onExit (pl.atomAddr pthread_selfAtom.id)
      (CodeAtomLoaded pthread_selfAtom pl) (pthreadSelfSpec tp dqTp) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 _hsp
  dsimp only [pthreadSelfSpec]
  sym_steps
  sym_ret!

@[fn_spec "pthread_self"]
theorem pthread_self_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (tp : BitVec 64) (dqTp : Dfrac)
    (hsym : pl.symAddr "pthread_self" = pl.atomAddr pthread_selfAtom.id) :
    AbiCallOk onExit (pl.symAddr "pthread_self")
      (CodeAtomLoaded pthread_selfAtom pl) (pthreadSelfSpec tp dqTp) := by
  rw [hsym]
  exact pthread_self_atom_ok onExit pl tp dqTp

/-- `AbiSpec` for `pthread_attr_destroy(attr)` (`8 B`): no-op returning `0`. -/
@[expose] def pthreadAttrDestroySpec : AbiSpec where
  stackNeed := 0
  pre _ := emp
  post _ rb' := ⌜rb'.x0 = 0#64⌝

theorem pthread_attr_destroy_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr pthread_attr_destroyAtom.id)
      (CodeAtomLoaded pthread_attr_destroyAtom pl) pthreadAttrDestroySpec := by
  apply AbiCallOk.of_exact_stack
  intro rb0 _hsp
  dsimp only [pthreadAttrDestroySpec]
  sym_steps
  sym_ret!

@[fn_spec "pthread_attr_destroy"]
theorem pthread_attr_destroy_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "pthread_attr_destroy" = pl.atomAddr pthread_attr_destroyAtom.id) :
    AbiCallOk onExit (pl.symAddr "pthread_attr_destroy")
      (CodeAtomLoaded pthread_attr_destroyAtom pl) pthreadAttrDestroySpec := by
  rw [hsym]
  exact pthread_attr_destroy_atom_ok onExit pl

/-- `AbiSpec` for `pthread_attr_getguardsize(attr, out)` (`20 B`). -/
@[expose] def pthreadAttrGetguardsizeSpec (attrPtr outPtr guardSize oldOut : BitVec 64)
    (dqAttr : Dfrac) : AbiSpec where
  stackNeed := 0
  pre rb :=
    ⌜rb.x0 = attrPtr ∧ rb.x1 = outPtr ∧ (attrPtr + 8#64).toNat % 8 = 0 ∧ outPtr.toNat % 8 = 0⌝ ∗
    ptsToU64 (attrPtr + 8#64) dqAttr guardSize ∗
    ptsToU64 outPtr .full oldOut
  post _ rb' :=
    ⌜rb'.x0 = 0#64⌝ ∗
    ptsToU64 (attrPtr + 8#64) dqAttr guardSize ∗
    ptsToU64 outPtr .full guardSize

theorem pthread_attr_getguardsize_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (attrPtr outPtr guardSize oldOut : BitVec 64) (dqAttr : Dfrac) :
    AbiCallOk onExit (pl.atomAddr pthread_attr_getguardsizeAtom.id)
      (CodeAtomLoaded pthread_attr_getguardsizeAtom pl)
      (pthreadAttrGetguardsizeSpec attrPtr outPtr guardSize oldOut dqAttr) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 _hsp
  dsimp only [pthreadAttrGetguardsizeSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = attrPtr ∧ rb0.x1 = outPtr ∧ (attrPtr + 8#64).toNat % 8 = 0 ∧ outPtr.toNat % 8 = 0⌝ ∗
      (CodeAtomLoaded pthread_attr_getguardsizeAtom pl ∗ regsOwn rb0 ∗ StackBelow rb0.sp 0 ∗
        ptsToU64 (attrPtr + 8#64) dqAttr guardSize ∗ ptsToU64 outPtr .full oldOut))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hal1, hal2⟩ => ?_)
  sym_steps
  sym_ret!

@[fn_spec "pthread_attr_getguardsize"]
theorem pthread_attr_getguardsize_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (attrPtr outPtr guardSize oldOut : BitVec 64) (dqAttr : Dfrac)
    (hsym : pl.symAddr "pthread_attr_getguardsize" = pl.atomAddr pthread_attr_getguardsizeAtom.id) :
    AbiCallOk onExit (pl.symAddr "pthread_attr_getguardsize")
      (CodeAtomLoaded pthread_attr_getguardsizeAtom pl)
      (pthreadAttrGetguardsizeSpec attrPtr outPtr guardSize oldOut dqAttr) := by
  rw [hsym]
  exact pthread_attr_getguardsize_atom_ok onExit pl attrPtr outPtr guardSize oldOut dqAttr

/-- `AbiSpec` for `pthread_attr_getstack(attr, stackAddrOut, stackSizeOut)` (`40 B`). -/
@[expose] def pthreadAttrGetstackSpec (attrPtr addrOut sizeOut stackSize stackTop oldAddr oldSize : BitVec 64)
    (dqAttr : Dfrac) : AbiSpec where
  stackNeed := 0
  pre rb :=
    ⌜rb.x0 = attrPtr ∧ rb.x1 = addrOut ∧ rb.x2 = sizeOut ∧
     attrPtr.toNat % 8 = 0 ∧ (attrPtr + 16#64).toNat % 8 = 0 ∧
     addrOut.toNat % 8 = 0 ∧ sizeOut.toNat % 8 = 0⌝ ∗
    ptsToU64 attrPtr dqAttr stackSize ∗
    ptsToU64 (attrPtr + 16#64) dqAttr stackTop ∗
    ptsToU64 addrOut .full oldAddr ∗
    ptsToU64 sizeOut .full oldSize
  post _ rb' :=
    ⌜rb'.x0 = (if stackTop == 0#64 then 22#64 else 0#64)⌝ ∗
    ptsToU64 attrPtr dqAttr stackSize ∗
    ptsToU64 (attrPtr + 16#64) dqAttr stackTop ∗
    ptsToU64 addrOut .full (if stackTop == 0#64 then oldAddr else stackTop - stackSize) ∗
    ptsToU64 sizeOut .full (if stackTop == 0#64 then oldSize else stackSize)

theorem pthread_attr_getstack_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (attrPtr addrOut sizeOut stackSize stackTop oldAddr oldSize : BitVec 64) (dqAttr : Dfrac) :
    AbiCallOk onExit (pl.atomAddr pthread_attr_getstackAtom.id)
      (CodeAtomLoaded pthread_attr_getstackAtom pl)
      (pthreadAttrGetstackSpec attrPtr addrOut sizeOut stackSize stackTop oldAddr oldSize dqAttr) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 _hsp
  dsimp only [pthreadAttrGetstackSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = attrPtr ∧ rb0.x1 = addrOut ∧ rb0.x2 = sizeOut ∧
      attrPtr.toNat % 8 = 0 ∧ (attrPtr + 16#64).toNat % 8 = 0 ∧
      addrOut.toNat % 8 = 0 ∧ sizeOut.toNat % 8 = 0⌝ ∗
      (CodeAtomLoaded pthread_attr_getstackAtom pl ∗ regsOwn rb0 ∗ StackBelow rb0.sp 0 ∗
        ptsToU64 attrPtr dqAttr stackSize ∗ ptsToU64 (attrPtr + 16#64) dqAttr stackTop ∗
        ptsToU64 addrOut .full oldAddr ∗ ptsToU64 sizeOut .full oldSize))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx2, hal0, hal16, halA, halS⟩ => ?_)
  sym_steps
  sym_branch hzero
  · have hz : (stackTop == 0#64) = true := by simpa using hzero
    rw [hz]; simp only [↓reduceIte]
    sym_steps
    sym_ret!
  · have hnz : (stackTop == 0#64) = false := by simpa using hzero
    rw [hnz]; simp only [Bool.false_eq_true, ↓reduceIte]
    sym_steps
    sym_ret!

@[fn_spec "pthread_attr_getstack"]
theorem pthread_attr_getstack_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (attrPtr addrOut sizeOut stackSize stackTop oldAddr oldSize : BitVec 64) (dqAttr : Dfrac)
    (hsym : pl.symAddr "pthread_attr_getstack" = pl.atomAddr pthread_attr_getstackAtom.id) :
    AbiCallOk onExit (pl.symAddr "pthread_attr_getstack")
      (CodeAtomLoaded pthread_attr_getstackAtom pl)
      (pthreadAttrGetstackSpec attrPtr addrOut sizeOut stackSize stackTop oldAddr oldSize dqAttr) := by
  rw [hsym]
  exact pthread_attr_getstack_atom_ok onExit pl attrPtr addrOut sizeOut stackSize stackTop oldAddr oldSize dqAttr

/-- Parametric `AbiSpec` for `pause()` (`52 B`), delegating to `__syscall_cp(73, 0..0)` and
    `__syscall_ret`. -/
@[expose] def pauseParamSpec (cpStack retStack : Nat) (P Q : SepProp) (retVal : BitVec 64) : AbiSpec where
  stackNeed := 16 + Nat.max cpStack retStack
  pre _ := P
  post _ rb' := ⌜rb'.x0 = retVal⌝ ∗ Q

theorem pause_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (cpStack retStack : Nat) (P Mid Q : SepProp) (rawRet retVal : BitVec 64)
    (hcode : ctx ⊢ CodeAtomLoaded pauseAtom pl)
    (hven_cp : pl.veneerAt pauseAtom.id 0x24 = none)
    (hven_ret : pl.veneerAt pauseAtom.id 0x28 = none)
    (hcp : AbiCallOk onExit (pl.symAddr "__syscall_cp") ctx
      { stackNeed := cpStack
        pre := fun rb => ⌜rb.x0 = 73#64 ∧ rb.x1 = 0#64 ∧ rb.x2 = 0#64 ∧ rb.x3 = 0#64 ∧
                          rb.x4 = 0#64 ∧ rb.x5 = 0#64 ∧ rb.x6 = 0#64⌝ ∗ P
        post := fun _ rb' => ⌜rb'.x0 = rawRet⌝ ∗ Mid })
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx
      { stackNeed := retStack
        pre := fun rb => ⌜rb.x0 = rawRet⌝ ∗ Mid
        post := fun _ rb' => ⌜rb'.x0 = retVal⌝ ∗ Q }) :
    AbiCallOk onExit (pl.atomAddr pauseAtom.id) ctx
      (pauseParamSpec cpStack retStack P Q retVal) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [pauseParamSpec]
  sym_stack_alloc 16
  sym_steps
  sym_call (hcp)
  sym_call (hret)
  sym_steps
  sym_stack_free
  sym_ret!

@[fn_spec "pause"]
theorem pause_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (cpStack retStack : Nat) (P Mid Q : SepProp) (rawRet retVal : BitVec 64)
    (hsym : pl.symAddr "pause" = pl.atomAddr pauseAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded pauseAtom pl)
    (hven_cp : pl.veneerAt pauseAtom.id 0x24 = none)
    (hven_ret : pl.veneerAt pauseAtom.id 0x28 = none)
    (hcp : AbiCallOk onExit (pl.symAddr "__syscall_cp") ctx
      { stackNeed := cpStack
        pre := fun rb => ⌜rb.x0 = 73#64 ∧ rb.x1 = 0#64 ∧ rb.x2 = 0#64 ∧ rb.x3 = 0#64 ∧
                          rb.x4 = 0#64 ∧ rb.x5 = 0#64 ∧ rb.x6 = 0#64⌝ ∗ P
        post := fun _ rb' => ⌜rb'.x0 = rawRet⌝ ∗ Mid })
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx
      { stackNeed := retStack
        pre := fun rb => ⌜rb.x0 = rawRet⌝ ∗ Mid
        post := fun _ rb' => ⌜rb'.x0 = retVal⌝ ∗ Q }) :
    AbiCallOk onExit (pl.symAddr "pause") ctx
      (pauseParamSpec cpStack retStack P Q retVal) := by
  rw [hsym]
  exact pause_atom_ok cpStack retStack P Mid Q rawRet retVal hcode hven_cp hven_ret hcp hret

end

end VerifiedLibraries.MuslRust

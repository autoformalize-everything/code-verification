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
# Musl `pthread_*attr_get*` Getter Leaves (`VerifiedLibraries.MuslRust.Proofs.Pthread.AttrGetters`)

Placement-generic `AtomSep` specifications for all 14 straight-line musl
`pthread_*attr_get*` attribute getters.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace VerifiedLibraries.MuslRust

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

public section

@[expose] def pthreadAttrGetU32OffSpec (off : BitVec 64) (attrPtr outPtr : BitVec 64)
    (adq : Dfrac) (val old : BitVec 32) (f : BitVec 32 → BitVec 32) : AbiSpec where
  stackNeed := 0
  pre rb := ⌜rb.x0 = attrPtr ∧ rb.x1 = outPtr⌝ ∗ ptsToU32 (attrPtr + off) adq val ∗ ptsToU32 outPtr .full old
  post _ rb := ⌜rb.x0.truncate 32 = 0#32⌝ ∗ ptsToU32 (attrPtr + off) adq val ∗ ptsToU32 outPtr .full (f val)

@[expose] def pthreadAttrGetU32ZeroOffSpec (attrPtr outPtr : BitVec 64)
    (adq : Dfrac) (val old : BitVec 32) (f : BitVec 32 → BitVec 32) : AbiSpec where
  stackNeed := 0
  pre rb := ⌜rb.x0 = attrPtr ∧ rb.x1 = outPtr⌝ ∗ ptsToU32 attrPtr adq val ∗ ptsToU32 outPtr .full old
  post _ rb := ⌜rb.x0.truncate 32 = 0#32⌝ ∗ ptsToU32 attrPtr adq val ∗ ptsToU32 outPtr .full (f val)

@[expose] def pthreadAttrGetScopeSpec (outPtr : BitVec 64) (old : BitVec 32) : AbiSpec where
  stackNeed := 0
  pre rb := ⌜rb.x1 = outPtr⌝ ∗ ptsToU32 outPtr .full old
  post _ rb := ⌜rb.x0.truncate 32 = 0#32⌝ ∗ ptsToU32 outPtr .full 0#32

@[expose] def pthreadAttrGetStacksizeSpec (attrPtr outPtr : BitVec 64)
    (adq : Dfrac) (val old : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre rb := ⌜rb.x0 = attrPtr ∧ rb.x1 = outPtr⌝ ∗ ptsToU64 attrPtr adq val ∗ ptsToU64 outPtr .full old
  post _ rb := ⌜rb.x0.truncate 32 = 0#32⌝ ∗ ptsToU64 attrPtr adq val ∗ ptsToU64 outPtr .full val

end

@[fn_spec "pthread_attr_getdetachstate"]
public theorem pthread_attr_getdetachstate_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (attrPtr outPtr : BitVec 64) (adq : Dfrac) (val old : BitVec 32)
    (hsym : pl.symAddr "pthread_attr_getdetachstate" = pl.atomAddr pthread_attr_getdetachstateAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded pthread_attr_getdetachstateAtom pl) :
    AbiCallOk onExit (pl.symAddr "pthread_attr_getdetachstate") ctx
      (pthreadAttrGetU32OffSpec 0x18#64 attrPtr outPtr adq val old id) := by
  rw [hsym]; apply AbiCallOk.of_exact_stack; intro rb0 _; dsimp only [pthreadAttrGetU32OffSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = attrPtr ∧ rb0.x1 = outPtr⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 0 ∗ ptsToU32 (attrPtr + 0x18#64) adq val ∗ ptsToU32 outPtr .full old))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1⟩ => ?_)
  rw [← hx0, ← hx1]; sym_steps; sym_ret!

@[fn_spec "pthread_attr_getinheritsched"]
public theorem pthread_attr_getinheritsched_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (attrPtr outPtr : BitVec 64) (adq : Dfrac) (val old : BitVec 32)
    (hsym : pl.symAddr "pthread_attr_getinheritsched" = pl.atomAddr pthread_attr_getinheritschedAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded pthread_attr_getinheritschedAtom pl) :
    AbiCallOk onExit (pl.symAddr "pthread_attr_getinheritsched") ctx
      (pthreadAttrGetU32OffSpec 0x1c#64 attrPtr outPtr adq val old id) := by
  rw [hsym]; apply AbiCallOk.of_exact_stack; intro rb0 _; dsimp only [pthreadAttrGetU32OffSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = attrPtr ∧ rb0.x1 = outPtr⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 0 ∗ ptsToU32 (attrPtr + 0x1c#64) adq val ∗ ptsToU32 outPtr .full old))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1⟩ => ?_)
  rw [← hx0, ← hx1]; sym_steps; sym_ret!

@[fn_spec "pthread_attr_getschedparam"]
public theorem pthread_attr_getschedparam_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (attrPtr outPtr : BitVec 64) (adq : Dfrac) (val old : BitVec 32)
    (hsym : pl.symAddr "pthread_attr_getschedparam" = pl.atomAddr pthread_attr_getschedparamAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded pthread_attr_getschedparamAtom pl) :
    AbiCallOk onExit (pl.symAddr "pthread_attr_getschedparam") ctx
      (pthreadAttrGetU32OffSpec 0x24#64 attrPtr outPtr adq val old id) := by
  rw [hsym]; apply AbiCallOk.of_exact_stack; intro rb0 _; dsimp only [pthreadAttrGetU32OffSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = attrPtr ∧ rb0.x1 = outPtr⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 0 ∗ ptsToU32 (attrPtr + 0x24#64) adq val ∗ ptsToU32 outPtr .full old))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1⟩ => ?_)
  rw [← hx0, ← hx1]; sym_steps; sym_ret!

@[fn_spec "pthread_attr_getschedpolicy"]
public theorem pthread_attr_getschedpolicy_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (attrPtr outPtr : BitVec 64) (adq : Dfrac) (val old : BitVec 32)
    (hsym : pl.symAddr "pthread_attr_getschedpolicy" = pl.atomAddr pthread_attr_getschedpolicyAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded pthread_attr_getschedpolicyAtom pl) :
    AbiCallOk onExit (pl.symAddr "pthread_attr_getschedpolicy") ctx
      (pthreadAttrGetU32OffSpec 0x20#64 attrPtr outPtr adq val old id) := by
  rw [hsym]; apply AbiCallOk.of_exact_stack; intro rb0 _; dsimp only [pthreadAttrGetU32OffSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = attrPtr ∧ rb0.x1 = outPtr⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 0 ∗ ptsToU32 (attrPtr + 0x20#64) adq val ∗ ptsToU32 outPtr .full old))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1⟩ => ?_)
  rw [← hx0, ← hx1]; sym_steps; sym_ret!

@[fn_spec "pthread_attr_getscope"]
public theorem pthread_attr_getscope_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (outPtr : BitVec 64) (old : BitVec 32)
    (hsym : pl.symAddr "pthread_attr_getscope" = pl.atomAddr pthread_attr_getscopeAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded pthread_attr_getscopeAtom pl) :
    AbiCallOk onExit (pl.symAddr "pthread_attr_getscope") ctx
      (pthreadAttrGetScopeSpec outPtr old) := by
  rw [hsym]; apply AbiCallOk.of_exact_stack; intro rb0 _; dsimp only [pthreadAttrGetScopeSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x1 = outPtr⌝ ∗ (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 0 ∗ ptsToU32 outPtr .full old))
    (by sep_perm) (Reaches.pure_left fun hx1 => ?_)
  rw [← hx1]; sym_steps; sym_ret!

@[fn_spec "pthread_attr_getstacksize"]
public theorem pthread_attr_getstacksize_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (attrPtr outPtr : BitVec 64) (adq : Dfrac) (val old : BitVec 64)
    (hsym : pl.symAddr "pthread_attr_getstacksize" = pl.atomAddr pthread_attr_getstacksizeAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded pthread_attr_getstacksizeAtom pl) :
    AbiCallOk onExit (pl.symAddr "pthread_attr_getstacksize") ctx
      (pthreadAttrGetStacksizeSpec attrPtr outPtr adq val old) := by
  rw [hsym]; apply AbiCallOk.of_exact_stack; intro rb0 _; dsimp only [pthreadAttrGetStacksizeSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = attrPtr ∧ rb0.x1 = outPtr⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 0 ∗ ptsToU64 attrPtr adq val ∗ ptsToU64 outPtr .full old))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1⟩ => ?_)
  rw [← hx0, ← hx1]; sym_steps; sym_ret!

@[fn_spec "pthread_barrierattr_getpshared"]
public theorem pthread_barrierattr_getpshared_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (attrPtr outPtr : BitVec 64) (adq : Dfrac) (val old : BitVec 32)
    (hsym : pl.symAddr "pthread_barrierattr_getpshared" = pl.atomAddr pthread_barrierattr_getpsharedAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded pthread_barrierattr_getpsharedAtom pl) :
    AbiCallOk onExit (pl.symAddr "pthread_barrierattr_getpshared") ctx
      (pthreadAttrGetU32ZeroOffSpec attrPtr outPtr adq val old (fun v => if v == 0#32 then 0#32 else 1#32)) := by
  rw [hsym]; apply AbiCallOk.of_exact_stack; intro rb0 _; dsimp only [pthreadAttrGetU32ZeroOffSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = attrPtr ∧ rb0.x1 = outPtr⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 0 ∗ ptsToU32 attrPtr adq val ∗ ptsToU32 outPtr .full old))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1⟩ => ?_)
  rw [← hx0, ← hx1]; sym_steps
  have hv : BitVec.truncate 32
      (if (val == BitVec.truncate 32 0#64) = true then BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)
       else BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64) =
      (if val == 0#32 then 0#32 else 1#32) := by
    by_cases h : val == 0#32 <;> simp [h] <;> decide
  rw [hv]; sym_ret!

@[fn_spec "pthread_condattr_getclock"]
public theorem pthread_condattr_getclock_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (attrPtr outPtr : BitVec 64) (adq : Dfrac) (val old : BitVec 32)
    (hsym : pl.symAddr "pthread_condattr_getclock" = pl.atomAddr pthread_condattr_getclockAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded pthread_condattr_getclockAtom pl) :
    AbiCallOk onExit (pl.symAddr "pthread_condattr_getclock") ctx
      (pthreadAttrGetU32ZeroOffSpec attrPtr outPtr adq val old (fun v => v &&& 0x7fffffff#32)) := by
  rw [hsym]; apply AbiCallOk.of_exact_stack; intro rb0 _; dsimp only [pthreadAttrGetU32ZeroOffSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = attrPtr ∧ rb0.x1 = outPtr⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 0 ∗ ptsToU32 attrPtr adq val ∗ ptsToU32 outPtr .full old))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1⟩ => ?_)
  rw [← hx0, ← hx1]; sym_steps
  sym_ret!

@[fn_spec "pthread_condattr_getpshared"]
public theorem pthread_condattr_getpshared_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (attrPtr outPtr : BitVec 64) (adq : Dfrac) (val old : BitVec 32)
    (hsym : pl.symAddr "pthread_condattr_getpshared" = pl.atomAddr pthread_condattr_getpsharedAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded pthread_condattr_getpsharedAtom pl) :
    AbiCallOk onExit (pl.symAddr "pthread_condattr_getpshared") ctx
      (pthreadAttrGetU32ZeroOffSpec attrPtr outPtr adq val old (fun v => v >>> 31)) := by
  rw [hsym]; apply AbiCallOk.of_exact_stack; intro rb0 _; dsimp only [pthreadAttrGetU32ZeroOffSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = attrPtr ∧ rb0.x1 = outPtr⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 0 ∗ ptsToU32 attrPtr adq val ∗ ptsToU32 outPtr .full old))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1⟩ => ?_)
  rw [← hx0, ← hx1]; sym_steps
  have hcond : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
  simp only [hcond, ↓reduceIte]
  have hv : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 val >>> 31))) =
      val >>> 31 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow]
    have := val.isLt; omega
  rw [hv]; sym_ret!

private theorem trunc32_zext_shr_and1 (val : BitVec 32) (k : Nat) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 val >>> k &&& BitVec.ofNat 64 (Nat.shiftLeft 1 1 - 1)) =
      (val >>> k) &&& 1#32 := by
  apply BitVec.eq_of_toNat_eq
  have h1 : Nat.shiftLeft 1 1 - 1 = 1 := rfl
  rw [h1]
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_and,
    BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have hv := val.isLt
  have hle : (val.toNat / 2 ^ k) &&& 1 ≤ 1 := Nat.and_le_right
  rw [Nat.mod_eq_of_lt (by omega : val.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : (val.toNat / 2 ^ k &&& 1) < 2 ^ 32)]

@[fn_spec "pthread_mutexattr_getprotocol"]
public theorem pthread_mutexattr_getprotocol_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (attrPtr outPtr : BitVec 64) (adq : Dfrac) (val old : BitVec 32)
    (hsym : pl.symAddr "pthread_mutexattr_getprotocol" = pl.atomAddr pthread_mutexattr_getprotocolAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded pthread_mutexattr_getprotocolAtom pl) :
    AbiCallOk onExit (pl.symAddr "pthread_mutexattr_getprotocol") ctx
      (pthreadAttrGetU32ZeroOffSpec attrPtr outPtr adq val old (fun v => (v >>> 3) &&& 1#32)) := by
  rw [hsym]; apply AbiCallOk.of_exact_stack; intro rb0 _; dsimp only [pthreadAttrGetU32ZeroOffSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = attrPtr ∧ rb0.x1 = outPtr⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 0 ∗ ptsToU32 attrPtr adq val ∗ ptsToU32 outPtr .full old))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1⟩ => ?_)
  rw [← hx0, ← hx1]; sym_steps
  rw [trunc32_zext_shr_and1 val 3]; sym_ret!

@[fn_spec "pthread_mutexattr_getpshared"]
public theorem pthread_mutexattr_getpshared_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (attrPtr outPtr : BitVec 64) (adq : Dfrac) (val old : BitVec 32)
    (hsym : pl.symAddr "pthread_mutexattr_getpshared" = pl.atomAddr pthread_mutexattr_getpsharedAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded pthread_mutexattr_getpsharedAtom pl) :
    AbiCallOk onExit (pl.symAddr "pthread_mutexattr_getpshared") ctx
      (pthreadAttrGetU32ZeroOffSpec attrPtr outPtr adq val old (fun v => (v >>> 7) &&& 1#32)) := by
  rw [hsym]; apply AbiCallOk.of_exact_stack; intro rb0 _; dsimp only [pthreadAttrGetU32ZeroOffSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = attrPtr ∧ rb0.x1 = outPtr⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 0 ∗ ptsToU32 attrPtr adq val ∗ ptsToU32 outPtr .full old))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1⟩ => ?_)
  rw [← hx0, ← hx1]; sym_steps
  rw [trunc32_zext_shr_and1 val 7]; sym_ret!

@[fn_spec "pthread_mutexattr_getrobust"]
public theorem pthread_mutexattr_getrobust_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (attrPtr outPtr : BitVec 64) (adq : Dfrac) (val old : BitVec 32)
    (hsym : pl.symAddr "pthread_mutexattr_getrobust" = pl.atomAddr pthread_mutexattr_getrobustAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded pthread_mutexattr_getrobustAtom pl) :
    AbiCallOk onExit (pl.symAddr "pthread_mutexattr_getrobust") ctx
      (pthreadAttrGetU32ZeroOffSpec attrPtr outPtr adq val old (fun v => (v >>> 2) &&& 1#32)) := by
  rw [hsym]; apply AbiCallOk.of_exact_stack; intro rb0 _; dsimp only [pthreadAttrGetU32ZeroOffSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = attrPtr ∧ rb0.x1 = outPtr⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 0 ∗ ptsToU32 attrPtr adq val ∗ ptsToU32 outPtr .full old))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1⟩ => ?_)
  rw [← hx0, ← hx1]; sym_steps
  rw [trunc32_zext_shr_and1 val 2]; sym_ret!

@[fn_spec "pthread_mutexattr_gettype"]
public theorem pthread_mutexattr_gettype_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (attrPtr outPtr : BitVec 64) (adq : Dfrac) (val old : BitVec 32)
    (hsym : pl.symAddr "pthread_mutexattr_gettype" = pl.atomAddr pthread_mutexattr_gettypeAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded pthread_mutexattr_gettypeAtom pl) :
    AbiCallOk onExit (pl.symAddr "pthread_mutexattr_gettype") ctx
      (pthreadAttrGetU32ZeroOffSpec attrPtr outPtr adq val old (fun v => v &&& 3#32)) := by
  rw [hsym]; apply AbiCallOk.of_exact_stack; intro rb0 _; dsimp only [pthreadAttrGetU32ZeroOffSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = attrPtr ∧ rb0.x1 = outPtr⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 0 ∗ ptsToU32 attrPtr adq val ∗ ptsToU32 outPtr .full old))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1⟩ => ?_)
  rw [← hx0, ← hx1]; sym_steps
  sym_ret!

@[fn_spec "pthread_rwlockattr_getpshared"]
public theorem pthread_rwlockattr_getpshared_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (attrPtr outPtr : BitVec 64) (adq : Dfrac) (val old : BitVec 32)
    (hsym : pl.symAddr "pthread_rwlockattr_getpshared" = pl.atomAddr pthread_rwlockattr_getpsharedAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded pthread_rwlockattr_getpsharedAtom pl) :
    AbiCallOk onExit (pl.symAddr "pthread_rwlockattr_getpshared") ctx
      (pthreadAttrGetU32ZeroOffSpec attrPtr outPtr adq val old id) := by
  rw [hsym]; apply AbiCallOk.of_exact_stack; intro rb0 _; dsimp only [pthreadAttrGetU32ZeroOffSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = attrPtr ∧ rb0.x1 = outPtr⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 0 ∗ ptsToU32 attrPtr adq val ∗ ptsToU32 outPtr .full old))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1⟩ => ?_)
  rw [← hx0, ← hx1]; sym_steps; sym_ret!

end VerifiedLibraries.MuslRust

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Logic
public import ProofLib.Core.ObjUnit
public import VerifiedLibraries.CxxAbi.Proofs.Vtable
public import VerifiedLibraries.Libcxx.Proofs.Containers.ElemRep
public import VerifiedLibraries.Libcxx.Generated.LibcxxAtoms

import ProofLib.ABI.DeriveFnSpecs
import ProofLib.Sep.Tactics
import ProofLib.BV.Solve
import ProofLib.ABI.FrameAuto
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.Libcxx.Proofs.CcTable
import VerifiedLibraries.Libcxx.Proofs.ShallowHelpers
import VerifiedLibraries.Libcxx.Generated.SharedCountDtorD2Decomp
import VerifiedLibraries.Libcxx.Generated.SharedCountDtorD0Decomp
import VerifiedLibraries.Libcxx.Generated.SharedWeakCountDtorD0Decomp
import VerifiedLibraries.Libcxx.Generated.SharedCountAddSharedDecomp
import VerifiedLibraries.Libcxx.Generated.SharedWeakCountAddSharedDecomp
import VerifiedLibraries.Libcxx.Generated.SharedWeakCountAddWeakDecomp
import VerifiedLibraries.Libcxx.Generated.SharedWeakCountGetDeleterDecomp
import VerifiedLibraries.Libcxx.Generated.SharedWeakCountLockDecomp
import VerifiedLibraries.Libcxx.Generated.StdAlignDecomp
import VerifiedLibraries.Libcxx.Generated.SharedWeakCountReleaseWeakDecomp
import VerifiedLibraries.Libcxx.Generated.SharedCountReleaseSharedDecomp
import VerifiedLibraries.Libcxx.Generated.SharedWeakCountReleaseSharedDecomp

set_option autoImplicit false

/-!
# LLVM `libc++` Control-Block & Alignment Runtime Proofs (`VerifiedLibraries.Libcxx.Proofs.Runtime.SharedCount`)

Verifies all 12 `memory.cpp` runtime atoms in `VerifiedLibraries.Libcxx.Generated.LibcxxAtoms`
(compiled single-threaded with `-D_LIBCPP_HAS_NO_THREADS -fno-exceptions -fno-rtti`):

1. `~__shared_count()` D2/D1 & `~__shared_weak_count()` D2/D1 (`std_1_shared_count_shared_countAtom`)
   and unreachable deleting destructors D0 (`memory_std_1_shared_count_shared_countAtom`,
   `std_1_shared_weak_count_shared_weak_countAtom`)
2. `__shared_count::__add_shared()` (`std_1_shared_count_add_sharedAtom`)
3. `__shared_weak_count::__add_shared()` (`std_1_shared_weak_count_add_sharedAtom`)
4. `__shared_weak_count::__add_weak()` (`std_1_shared_weak_count_add_weakAtom`)
5. `__shared_weak_count::__get_deleter()` (`std_1_shared_weak_count_get_deleterAtom`)
6. `__shared_weak_count::lock()` (`std_1_shared_weak_count_lockAtom`)
7. `__shared_weak_count::__release_weak()` (`std_1_shared_weak_count_release_weakAtom`)
8. `__shared_count::__release_shared()` (`std_1_shared_count_release_sharedAtom`) &
   `__shared_weak_count::__release_shared()` (`std_1_shared_weak_count_release_sharedAtom`)
9. `std::__1::align()` (`std_1_alignAtom`)
-/

public section

namespace VerifiedLibraries.Libcxx

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2 VerifiedLibraries.CxxAbi
open ProofLib.V4 ProofLib.V4.L2 ProofLib.V4.Tactics ProofLib.Arm64.V4
open VerifiedLibraries.Libcxx.Generated.SharedCountDtorD2Decomp
open VerifiedLibraries.Libcxx.Generated.SharedCountDtorD0Decomp
open VerifiedLibraries.Libcxx.Generated.SharedWeakCountDtorD0Decomp
open VerifiedLibraries.Libcxx.Generated.SharedCountAddSharedDecomp
open VerifiedLibraries.Libcxx.Generated.SharedWeakCountAddSharedDecomp
open VerifiedLibraries.Libcxx.Generated.SharedWeakCountAddWeakDecomp
open VerifiedLibraries.Libcxx.Generated.SharedWeakCountGetDeleterDecomp
open VerifiedLibraries.Libcxx.Generated.SharedWeakCountLockDecomp
open VerifiedLibraries.Libcxx.Generated.StdAlignDecomp
open VerifiedLibraries.Libcxx.Generated.SharedWeakCountReleaseWeakDecomp
open VerifiedLibraries.Libcxx.Generated.SharedCountReleaseSharedDecomp
open VerifiedLibraries.Libcxx.Generated.SharedWeakCountReleaseSharedDecomp

private theorem readCallConvArgs_lcxxCc1_0 (rb : MachineRegs) :
    readCallConvArgs lcxxCc1_0 rb = [.int .w64 rb.x0] := rfl
private theorem readCallConvRets_lcxxCc1_0 (rb' : MachineRegs) :
    readCallConvRets lcxxCc1_0 rb' = [] := rfl

private theorem codeAtomLoaded_veneers_noRelocs {atom : CodeAtom} {pl : LinkPlacement}
    (hNoRel : atom.relocs = []) :
    CodeAtomLoaded atom pl ⊢ AtomVeneersLoaded atom pl :=
  Entails.trans (by sep_perm : CodeAtomLoaded atom pl ⊢ CodeAtomLoaded atom pl ∗ emp)
    (Entails.trans (sepConj_elim_right _ _) (atomVeneersLoaded_of_noRelocs hNoRel))

/-! ## Shared Virtual-Callback Helper -/

/-- AAPCS64 contract for a `void` virtual member function taking `this` in `x0`
    (such as `__on_zero_shared` at vtable slot `2` or `__on_zero_shared_weak` at slot `4`). -/
@[expose] def cxxVoidThisMethodSpec (stackNeed : Nat)
    (pre post : BitVec 64 → SepProp) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb => pre rb.x0
  post := fun rb _ => post rb.x0

#derive_abi_frames cxxVoidThisMethodSpec

private abbrev cxxVoidThisMethodV4Spec (pre post : BitVec 64 → SepProp) : V4CallSpec SepProp where
  cc := 1
  pre := fun args =>
    match args with
    | [.int .w64 p] => pre p
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 p], [] => post p
    | _, _ => ⌜False⌝

private theorem fnSpecAt_of_cxxVoidThisMethod {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {stackNeed : Nat}
    {pre post : BitVec 64 → SepProp}
    (hOk : AbiCallOk onExit entry ctx (cxxVoidThisMethodSpec stackNeed pre post)) :
    ctx ⊢ FnSpecAt onExit entry
      (V4CallSpec.toCallSpec (CallSig.c 1 0 stackNeed .sysv) (cxxVoidThisMethodV4Spec pre post)) := by
  refine fnSpecAt_of_abiCallOk_v4_sysv (cc := lcxxCc1_0) (stackNeed := stackNeed)
    (callConvToCallSig?_lcxxCc1_0 stackNeed) (Nat.le_refl _) ?_ ?_ hOk
  · intro rb
    dsimp only [cxxVoidThisMethodV4Spec, cxxVoidThisMethodSpec]
    rw [readCallConvArgs_lcxxCc1_0]
    exact Entails.refl _
  · intro rb _
    dsimp only [cxxVoidThisMethodV4Spec, cxxVoidThisMethodSpec]
    rw [readCallConvArgs_lcxxCc1_0, readCallConvRets_lcxxCc1_0]
    exact Entails.refl _

private theorem abiCallOk_dup_pers_ctx {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {outerCtx vctx : SepProp} [SepPersistent vctx] {spec : AbiSpec}
    (h : AbiCallOk onExit entry (outerCtx ∗ vctx) (AbiSpec.withPersCtx vctx spec)) :
    AbiCallOk onExit entry (outerCtx ∗ vctx) spec :=
  AbiCallOk.mono_ctx
    (Entails.trans
      (sepConj_mono (Entails.refl outerCtx) (Entails.of_eq (pers_dup vctx)))
      (by sep_perm))
    (AbiCallOk.absorb_pers_ctx h)

/-! ## 1. Base & Deleting Destructors (`~__shared_count`, `~__shared_weak_count`) -/

/-- AAPCS64 contract for base/complete destructors `~__shared_count()` / `~__shared_weak_count()`
    (`stackNeed := 0`): immediate `ret` no-op. -/
@[expose] def sharedCountDtorD2Spec : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun _ _ => emp

#derive_abi_frames sharedCountDtorD2Spec

private abbrev sharedCountDtorD2V4Spec : V4CallSpec SepProp where
  cc := 0
  pre := fun _ => emp
  post := fun _ _ => emp

/-- `std_1_shared_count_shared_countAtom` satisfies `sharedCountDtorD2Spec`. -/
theorem shared_count_dtor_d2_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr std_1_shared_count_shared_countAtom.id)
      (CodeAtomLoaded std_1_shared_count_shared_countAtom pl)
      sharedCountDtorD2Spec := by
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) sharedCountDtorD2_ccTable
  have hLower := sharedCountDtorD2_lowerSound onExit pl
    (CodeAtomLoaded std_1_shared_count_shared_countAtom pl) envCtx
    (Entails.refl _) (codeAtomLoaded_veneers_noRelocs rfl)
  refine abiCallOk_of_v4_noTpidr (v4Spec := sharedCountDtorD2V4Spec) (by decide)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hLower ?_
  intro args ab
  rw [show sharedCountDtorD2_l2.allocas = [] from rfl, allocaRes_nil]
  wp_erased_steps
  conv => rhs; arg 8; whnf
  wp_erased_term
  exact Entails.trans (by sep_perm) (bupd_intro _)

#derive_fn_specs sym "_ZNSt3__114__shared_countD2Ev" from shared_count_dtor_d2_atom_ok as shared_count_dtor_d2_sym_ok
#derive_fn_specs sym "_ZNSt3__114__shared_countD1Ev" from shared_count_dtor_d2_atom_ok as shared_count_dtor_d1_sym_ok
#derive_fn_specs sym "_ZNSt3__119__shared_weak_countD2Ev" from shared_count_dtor_d2_atom_ok as shared_weak_count_dtor_d2_sym_ok
#derive_fn_specs sym "_ZNSt3__119__shared_weak_countD1Ev" from shared_count_dtor_d2_atom_ok as shared_weak_count_dtor_d1_sym_ok

/-- AAPCS64 contract for unreachable abstract-base deleting destructors (`brk #0x1`). -/
@[expose] def sharedCountDtorD0Spec : AbiSpec where
  stackNeed := 0
  pre := fun _ => ⌜False⌝
  post := fun _ _ => ⌜False⌝

#derive_abi_frames sharedCountDtorD0Spec

private abbrev sharedCountDtorD0V4Spec : V4CallSpec SepProp where
  cc := 0
  pre := fun _ => ⌜False⌝
  post := fun _ _ => ⌜False⌝

/-- `memory_std_1_shared_count_shared_countAtom` (`__shared_count::~__shared_count()` D0,
    `brk #0x1`) satisfies `sharedCountDtorD0Spec`. -/
theorem shared_count_dtor_d0_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr memory_std_1_shared_count_shared_countAtom.id)
      (CodeAtomLoaded memory_std_1_shared_count_shared_countAtom pl)
      sharedCountDtorD0Spec := by
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) sharedCountDtorD0_ccTable
  have hLower := sharedCountDtorD0_lowerSound onExit pl
    (CodeAtomLoaded memory_std_1_shared_count_shared_countAtom pl) envCtx
    (Entails.refl _) (codeAtomLoaded_veneers_noRelocs rfl)
  refine abiCallOk_of_v4_noTpidr (v4Spec := sharedCountDtorD0V4Spec) (by decide)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hLower ?_
  intro _ _
  exact pure_sepConj_elim_left False.elim

#derive_fn_specs sym "_ZNSt3__114__shared_countD0Ev" from shared_count_dtor_d0_atom_ok as shared_count_dtor_d0_sym_ok

/-- `std_1_shared_weak_count_shared_weak_countAtom` (`__shared_weak_count::~__shared_weak_count()`
    D0, `brk #0x1`) satisfies `sharedCountDtorD0Spec`. -/
theorem shared_weak_count_dtor_d0_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr std_1_shared_weak_count_shared_weak_countAtom.id)
      (CodeAtomLoaded std_1_shared_weak_count_shared_weak_countAtom pl)
      sharedCountDtorD0Spec := by
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) sharedWeakCountDtorD0_ccTable
  have hLower := sharedWeakCountDtorD0_lowerSound onExit pl
    (CodeAtomLoaded std_1_shared_weak_count_shared_weak_countAtom pl) envCtx
    (Entails.refl _) (codeAtomLoaded_veneers_noRelocs rfl)
  refine abiCallOk_of_v4_noTpidr (v4Spec := sharedCountDtorD0V4Spec) (by decide)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hLower ?_
  intro _ _
  exact pure_sepConj_elim_left False.elim

#derive_fn_specs sym "_ZNSt3__119__shared_weak_countD0Ev" from shared_weak_count_dtor_d0_atom_ok as shared_weak_count_dtor_d0_sym_ok

/-! ## 2 & 3. `__shared_count::__add_shared()` & `__shared_weak_count::__add_shared()` -/

/-- AAPCS64 contract for single-threaded `__add_shared()` (`stackNeed := 0`):
    increments `__shared_owners_` at `[x0, #8]` by `1#64`. -/
@[expose] def sharedCountAddSharedSpec (sharedOwners : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre := fun rb => ptsToU64 (rb.x0 + 8#64) .full sharedOwners
  post := fun rb _ => ptsToU64 (rb.x0 + 8#64) .full (sharedOwners + 1#64)

#derive_abi_frames sharedCountAddSharedSpec

private abbrev addFieldV4Spec (off v : BitVec 64) : V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    match args with
    | [.int .w64 p] => ptsToU64 (p + off) .full v
    | _ => ⌜False⌝
  post := fun args _ =>
    match args with
    | [.int .w64 p] => ptsToU64 (p + off) .full (v + 1#64)
    | _ => ⌜False⌝

private theorem addField_v4_ok {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {fn : V4Fn}
    (off v : BitVec 64)
    (hStack : stackNeed ≤ 0)
    (hArgs : ∀ rb : MachineRegs, readCallConvArgs cc rb = [.int .w64 rb.x0])
    (hAlloc : fn.allocas = [])
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed .sysv fn)
    (hWp : ∀ (p : BitVec 64) (ab : AllocaId → BitVec 64),
      ptsToU64 (p + off) .full v ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (fun _ => |==> (emp ∗ ptsToU64 (p + off) .full (v + 1#64)))
          (fun _ => |==> (emp ∗ ptsToU64 (p + off) .full (v + 1#64)))
          (fun out _ => onExit out) [.int .w64 p]) :
    AbiCallOk onExit entry ctx
      { stackNeed := 0
        pre := fun rb => ptsToU64 (rb.x0 + off) .full v
        post := fun rb _ => ptsToU64 (rb.x0 + off) .full (v + 1#64) } := by
  refine abiCallOk_of_v4_noTpidr (v4Spec := addFieldV4Spec off v) hStack ?_ ?_ hLower ?_
  · intro rb
    dsimp only [addFieldV4Spec]
    rw [hArgs]
    exact Entails.refl _
  · intro rb _
    dsimp only [addFieldV4Spec]
    rw [hArgs]
    exact Entails.refl _
  · intro args ab
    rw [hAlloc, allocaRes_nil]
    cases args with
    | nil => exact pure_sepConj_elim_left False.elim
    | cons a rest =>
      cases a with
      | int w p =>
        cases w with
        | w64 =>
          cases rest with
          | nil =>
            dsimp only [addFieldV4Spec]
            refine Entails.trans (by sep_perm) (hWp p ab)
          | cons _ _ => exact pure_sepConj_elim_left False.elim
        | _ => exact pure_sepConj_elim_left False.elim
      | _ => exact pure_sepConj_elim_left False.elim

/-- `std_1_shared_count_add_sharedAtom` satisfies `sharedCountAddSharedSpec`. -/
theorem shared_count_add_shared_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (sharedOwners : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr std_1_shared_count_add_sharedAtom.id)
      (CodeAtomLoaded std_1_shared_count_add_sharedAtom pl)
      (sharedCountAddSharedSpec sharedOwners) := by
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) sharedCountAddShared_ccTable
  have hLower := sharedCountAddShared_lowerSound onExit pl
    (CodeAtomLoaded std_1_shared_count_add_sharedAtom pl) envCtx
    (Entails.refl _) (codeAtomLoaded_veneers_noRelocs rfl)
  refine addField_v4_ok 8#64 sharedOwners (by decide) (fun _ => rfl) rfl hLower fun p ab => ?_
  wp_erased_steps
  conv => rhs; arg 8; whnf
  wp_erased_term
  exact Entails.trans (by sep_perm) (bupd_intro _)

#derive_fn_specs sym "_ZNSt3__114__shared_count12__add_sharedEv" from shared_count_add_shared_atom_ok as shared_count_add_shared_sym_ok

/-- `std_1_shared_weak_count_add_sharedAtom` satisfies `sharedCountAddSharedSpec`. -/
theorem shared_weak_count_add_shared_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (sharedOwners : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr std_1_shared_weak_count_add_sharedAtom.id)
      (CodeAtomLoaded std_1_shared_weak_count_add_sharedAtom pl)
      (sharedCountAddSharedSpec sharedOwners) := by
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) sharedWeakCountAddShared_ccTable
  have hLower := sharedWeakCountAddShared_lowerSound onExit pl
    (CodeAtomLoaded std_1_shared_weak_count_add_sharedAtom pl) envCtx
    (Entails.refl _) (codeAtomLoaded_veneers_noRelocs rfl)
  refine addField_v4_ok 8#64 sharedOwners (by decide) (fun _ => rfl) rfl hLower fun p ab => ?_
  wp_erased_steps
  conv => rhs; arg 8; whnf
  wp_erased_term
  exact Entails.trans (by sep_perm) (bupd_intro _)

#derive_fn_specs sym "_ZNSt3__119__shared_weak_count12__add_sharedEv" from shared_weak_count_add_shared_atom_ok as shared_weak_count_add_shared_sym_ok

/-! ## 4. `__shared_weak_count::__add_weak()` -/

/-- AAPCS64 contract for single-threaded `__shared_weak_count::__add_weak()` (`stackNeed := 0`):
    increments `__shared_weak_owners_` at `[x0, #16]` by `1#64`. -/
@[expose] def sharedWeakCountAddWeakSpec (weakOwners : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre := fun rb => ptsToU64 (rb.x0 + 16#64) .full weakOwners
  post := fun rb _ => ptsToU64 (rb.x0 + 16#64) .full (weakOwners + 1#64)

#derive_abi_frames sharedWeakCountAddWeakSpec

/-- `std_1_shared_weak_count_add_weakAtom` satisfies `sharedWeakCountAddWeakSpec`. -/
theorem shared_weak_count_add_weak_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (weakOwners : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr std_1_shared_weak_count_add_weakAtom.id)
      (CodeAtomLoaded std_1_shared_weak_count_add_weakAtom pl)
      (sharedWeakCountAddWeakSpec weakOwners) := by
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) sharedWeakCountAddWeak_ccTable
  have hLower := sharedWeakCountAddWeak_lowerSound onExit pl
    (CodeAtomLoaded std_1_shared_weak_count_add_weakAtom pl) envCtx
    (Entails.refl _) (codeAtomLoaded_veneers_noRelocs rfl)
  refine addField_v4_ok 16#64 weakOwners (by decide) (fun _ => rfl) rfl hLower fun p ab => ?_
  wp_erased_steps
  conv => rhs; arg 8; whnf
  wp_erased_term
  exact Entails.trans (by sep_perm) (bupd_intro _)

#derive_fn_specs sym "_ZNSt3__119__shared_weak_count10__add_weakEv" from shared_weak_count_add_weak_atom_ok as shared_weak_count_add_weak_sym_ok

/-! ## 5. `__shared_weak_count::__get_deleter()` -/

/-- AAPCS64 contract for `__shared_weak_count::__get_deleter(const type_info&)` (`stackNeed := 0`):
    returns `nullptr` (`0#64`) without touching memory. -/
@[expose] def sharedWeakCountGetDeleterSpec : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun _ rb' => ⌜rb'.x0 = 0#64⌝

#derive_abi_frames sharedWeakCountGetDeleterSpec

private abbrev sharedWeakCountGetDeleterV4Spec : V4CallSpec SepProp where
  cc := 0
  pre := fun _ => emp
  post := fun _ rets => ⌜rets = [.int .w64 0#64]⌝

/-- `std_1_shared_weak_count_get_deleterAtom` satisfies `sharedWeakCountGetDeleterSpec`. -/
theorem shared_weak_count_get_deleter_atom_ok (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr std_1_shared_weak_count_get_deleterAtom.id)
      (CodeAtomLoaded std_1_shared_weak_count_get_deleterAtom pl)
      sharedWeakCountGetDeleterSpec := by
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) sharedWeakCountGetDeleter_ccTable
  have hLower := sharedWeakCountGetDeleter_lowerSound onExit pl
    (CodeAtomLoaded std_1_shared_weak_count_get_deleterAtom pl) envCtx
    (Entails.refl _) (codeAtomLoaded_veneers_noRelocs rfl)
  refine abiCallOk_of_v4_noTpidr (v4Spec := sharedWeakCountGetDeleterV4Spec) (by decide)
    (fun _ => Entails.refl _) ?_ hLower ?_
  · intro _ rb'
    rw [show readCallConvRets sharedWeakCountGetDeleter_cc rb' = [.int .w64 rb'.x0] from rfl]
    refine pure_elim fun h => ?_
    have hx0 : rb'.x0 = 0#64 := by injection h with h1; injection h1
    exact pure_intro hx0
  · intro args ab
    rw [show sharedWeakCountGetDeleter_l2.allocas = [] from rfl, allocaRes_nil]
    wp_erased_steps
    conv => rhs; arg 8; whnf
    wp_erased_term
    refine Entails.trans ?_ (bupd_intro _)
    refine Entails.trans (by sep_perm : emp ∗ emp ⊢ emp ∗ emp) ?_
    exact sepConj_mono_right emp (pure_intro rfl)

#derive_fn_specs sym "_ZNKSt3__119__shared_weak_count13__get_deleterERKSt9type_info" from shared_weak_count_get_deleter_atom_ok as shared_weak_count_get_deleter_sym_ok

/-! ## 6. `__shared_weak_count::lock()` -/

/-- AAPCS64 contract for single-threaded `__shared_weak_count::lock()` (`stackNeed := 0`):
    if `__shared_owners_ = -1#64` (expired), leaves `__shared_owners_` unchanged and returns `0#64`;
    otherwise increments `__shared_owners_` by `1#64` and returns `this` (`rb.x0`). -/
@[expose] def sharedWeakCountLockSpec (sharedOwners : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre := fun rb => ptsToU64 (rb.x0 + 8#64) .full sharedOwners
  post := fun rb rb' =>
    ⌜rb'.x0 = (if sharedOwners = (-1#64) then 0#64 else rb.x0)⌝ ∗
    ptsToU64 (rb.x0 + 8#64) .full
      (if sharedOwners = (-1#64) then sharedOwners else sharedOwners + 1#64)

#derive_abi_frames sharedWeakCountLockSpec

private abbrev sharedWeakCountLockV4Spec (sharedOwners : BitVec 64) : V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    match args with
    | [.int .w64 p] => ptsToU64 (p + 8#64) .full sharedOwners
    | _ => ⌜False⌝
  post := fun args rets =>
    match args with
    | [.int .w64 p] =>
      ⌜rets = [.int .w64 (if sharedOwners = (-1#64) then 0#64 else p)]⌝ ∗
      ptsToU64 (p + 8#64) .full
        (if sharedOwners = (-1#64) then sharedOwners else sharedOwners + 1#64)
    | _ => ⌜False⌝

/-- `std_1_shared_weak_count_lockAtom` satisfies `sharedWeakCountLockSpec`. -/
theorem shared_weak_count_lock_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (sharedOwners : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr std_1_shared_weak_count_lockAtom.id)
      (CodeAtomLoaded std_1_shared_weak_count_lockAtom pl)
      (sharedWeakCountLockSpec sharedOwners) := by
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) sharedWeakCountLock_ccTable
  have hLower := sharedWeakCountLock_lowerSound onExit pl
    (CodeAtomLoaded std_1_shared_weak_count_lockAtom pl) envCtx
    (Entails.refl _) (codeAtomLoaded_veneers_noRelocs rfl)
  refine abiCallOk_of_v4_noTpidr (v4Spec := sharedWeakCountLockV4Spec sharedOwners)
    (Nat.le_refl 0) ?_ ?_ hLower ?_
  · intro rb
    dsimp only [sharedWeakCountLockSpec, sharedWeakCountLockV4Spec]
    rw [show readCallConvArgs sharedWeakCountLock_cc rb = [.int .w64 rb.x0] from rfl]
    exact Entails.refl _
  · intro rb rb'
    dsimp only [sharedWeakCountLockSpec, sharedWeakCountLockV4Spec]
    rw [show readCallConvArgs sharedWeakCountLock_cc rb = [.int .w64 rb.x0] from rfl,
        show readCallConvRets sharedWeakCountLock_cc rb' = [.int .w64 rb'.x0] from rfl]
    refine pure_sepConj_elim_left fun hret => ?_
    have hx0 : rb'.x0 = (if sharedOwners = (-1#64) then 0#64 else rb.x0) := by
      injection hret with h1; injection h1
    exact pure_sepConj_intro_left hx0 (Entails.refl _)
  · intro args ab
    rw [show sharedWeakCountLock_l2.allocas = [] from rfl, allocaRes_nil]
    cases args with
    | nil => exact pure_sepConj_elim_left False.elim
    | cons a rest =>
      cases a with
      | int w p =>
        cases w with
        | w64 =>
          cases rest with
          | nil =>
            refine Entails.trans (by sep_perm :
              ptsToU64 (p + 8#64) .full sharedOwners ∗ emp ⊢
              ptsToU64 (p + 8#64) .full sharedOwners) ?_
            wp_erased_steps
            conv => rhs; arg 8; whnf
            wp_erased_term
            wp_erased_split hBr
            · wp_erased_steps
              conv => rhs; arg 8; whnf
              wp_erased_term
              have hneg1 : sharedOwners = (-1#64) := by
                have h0 : sharedOwners + 1#64 = 0#64 := beq_iff_eq.mp hBr
                bv_omega
              subst hneg1
              refine Entails.trans ?_ (bupd_intro _)
              refine Entails.trans (by sep_perm) (sepConj_mono_right emp ?_)
              exact pure_sepConj_intro_left rfl (Entails.refl _)
            · wp_erased_steps
              conv => rhs; arg 8; whnf
              wp_erased_term
              have hne : sharedOwners ≠ (-1#64) := by
                intro h
                subst h
                simp at hBr
              refine Entails.trans ?_ (bupd_intro _)
              refine Entails.trans (by sep_perm) (sepConj_mono_right emp ?_)
              simp only [hne, ↓reduceIte]
              exact pure_sepConj_intro_left trivial (Entails.refl _)
          | cons _ _ => exact pure_sepConj_elim_left False.elim
        | _ => exact pure_sepConj_elim_left False.elim
      | _ => exact pure_sepConj_elim_left False.elim

#derive_fn_specs sym "_ZNSt3__119__shared_weak_count4lockEv" from shared_weak_count_lock_atom_ok as shared_weak_count_lock_sym_ok

/-! ## 7. `__shared_weak_count::__release_weak()` -/

/-- AAPCS64 contract for single-threaded `__shared_weak_count::__release_weak()`:
    when `weakOwners ≠ 0#64`, decrements `__shared_weak_owners_` at `[x0, #16]` (`stackNeed := 0`);
    when `weakOwners = 0#64`, tail-calls virtual `__on_zero_shared_weak()` at vtable slot `4`
    (`[vtable, #32]`) transferring `[x0]` (`vptr`), `[x0, #16]` (`0#64`), and `extraPre x0`. -/
@[expose] def sharedWeakCountReleaseWeakSpec
    (vtablePtr : BitVec 64) (dqVptr : Dfrac) (weakOwners : BitVec 64)
    (onZeroWeakStack : Nat) (extraPre zeroWeakPost : BitVec 64 → SepProp) : AbiSpec where
  stackNeed := if weakOwners = 0#64 then onZeroWeakStack else 0
  pre := fun rb =>
    ptsToU64 (rb.x0 + 16#64) .full weakOwners ∗
    (if weakOwners = 0#64 then ptsToU64 rb.x0 dqVptr vtablePtr ∗ extraPre rb.x0 else emp)
  post := fun rb _ =>
    if weakOwners = 0#64 then
      zeroWeakPost rb.x0
    else
      ptsToU64 (rb.x0 + 16#64) .full (weakOwners - 1#64)

#derive_abi_frames sharedWeakCountReleaseWeakSpec

private theorem sharedWeakCountReleaseWeak_lower_l2
    {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (maxCalleeStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded std_1_shared_weak_count_release_weakAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded std_1_shared_weak_count_release_weakAtom pl)
    (hIndCalls : ∀ (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      envCtx.callsInd targetPc 0 spec →
      ∃ (indStack : Nat),
        indStack ≤ maxCalleeStack ∧
        (ctx ⊢ FnSpecAt onExit targetPc
          (V4CallSpec.toCallSpec (CallSig.c 1 0 indStack .sysv) spec))) :
    Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr std_1_shared_weak_count_release_weakAtom.id)
      ctx envCtx sharedWeakCountReleaseWeak_cc maxCalleeStack .sysv
      sharedWeakCountReleaseWeak_l2 := by
  have hLower1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith onExit
    std_1_shared_weak_count_release_weakAtom pl ctx sharedWeakCountReleaseWeak_ccTable
    sharedWeakCountReleaseWeak_cc sharedWeakCountReleaseWeak_hints sharedWeakCountReleaseWeak_l1
    envCtx maxCalleeStack (fun _ => 0) rfl (fun _ h => h) hCode hVen
    sharedWeakCountReleaseWeak_atom_ok sharedWeakCountReleaseWeak_no_tpidr
    (by intro _ h; cases h)
    (by intro _ _ _ _ h; cases h)
    (by intro _ h; cases h)
    (by
      intro desc calleeCc targetPc spec hMem hCc hCall
      simp only [sharedWeakCountReleaseWeak_hints, List.mem_singleton] at hMem
      subst hMem
      have hLu : sharedWeakCountReleaseWeak_ccTable.lookup 0 =
          some sharedWeakCountReleaseWeak_cc := rfl
      rw [hLu] at hCc
      injection hCc with hCc
      subst hCc
      obtain ⟨indStack, hLe, hFn⟩ := hIndCalls targetPc spec hCall
      exact ⟨indStack, CallSig.c 1 0 indStack .sysv,
        by simpa [sharedWeakCountReleaseWeak_hints] using hLe, rfl, hFn⟩)
  have hRef := ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx
    (inferInstance : SepPersistent ctx) sharedWeakCountReleaseWeak_l1 L2Hints.default
    (by simp [RodataCtxOk, L2Hints.default])
    (by simp [RawTableConsistent, rawTableLookup, L2Hints.default])
  have hL2 := (Arm64AbiLowerSoundTermNoTpidrWith.of_refines
    (fnHi := sharedWeakCountReleaseWeak_l2) (fnLo := sharedWeakCountReleaseWeak_l1) rfl
    (Entails.refl _) hRef hLower1).forget
  simpa [sharedWeakCountReleaseWeak_hints] using hL2

/-- `std_1_shared_weak_count_release_weakAtom` satisfies `sharedWeakCountReleaseWeakSpec`,
    lifting any virtual-method contract for `__on_zero_shared_weak` at vtable slot `4`. -/
theorem shared_weak_count_release_weak_atom_ok (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement)
    (vctx : SepProp) [SepPersistent vctx]
    (vtablePtr : BitVec 64) (dqVptr : Dfrac) (slots : List (BitVec 64))
    (weakOwners : BitVec 64) (onZeroWeakStack : Nat)
    (extraPre zeroWeakPost : BitVec 64 → SepProp)
    (hvtable : vctx ⊢ CxxVtableAt vtablePtr .discarded slots)
    (hslot4 : 4 < slots.length)
    (honZeroWeak : AbiCallOk onExit (slots[4]'hslot4) vctx
      (cxxVoidThisMethodSpec onZeroWeakStack
        (fun p => ptsToU64 p dqVptr vtablePtr ∗ ptsToU64 (p + 16#64) .full 0#64 ∗ extraPre p)
        zeroWeakPost)) :
    AbiCallOk onExit (pl.atomAddr std_1_shared_weak_count_release_weakAtom.id)
      (CodeAtomLoaded std_1_shared_weak_count_release_weakAtom pl ∗ vctx)
      (sharedWeakCountReleaseWeakSpec vtablePtr dqVptr weakOwners onZeroWeakStack
        extraPre zeroWeakPost) := by
  by_cases hzero : weakOwners = 0#64
  · subst hzero
    apply abiCallOk_dup_pers_ctx
    let slot4Pc : BitVec 64 := slots[4]'hslot4
    let onZeroWeakV4 : V4CallSpec SepProp :=
      cxxVoidThisMethodV4Spec
        (fun p => ptsToU64 p dqVptr vtablePtr ∗ ptsToU64 (p + 16#64) .full 0#64 ∗ extraPre p)
        zeroWeakPost
    let envCtx : Arm64EnvCtx :=
      { Arm64EnvCtx.empty (fun _ => 0#64) sharedWeakCountReleaseWeak_ccTable with
        callsInd := fun pc cc spec => pc = slot4Pc ∧ cc = 0 ∧ spec = onZeroWeakV4 }
    have hLower := sharedWeakCountReleaseWeak_lower_l2 (onExit := onExit) pl
      (CodeAtomLoaded std_1_shared_weak_count_release_weakAtom pl ∗ vctx) envCtx onZeroWeakStack
      (sepConj_elim_left _ _)
      (Entails.trans (sepConj_elim_left _ _) (codeAtomLoaded_veneers_noRelocs rfl))
      (by
        intro targetPc spec hCall
        rcases hCall with ⟨rfl, _, rfl⟩
        exact ⟨onZeroWeakStack, Nat.le_refl _,
          Entails.trans (sepConj_elim_right _ _) (fnSpecAt_of_cxxVoidThisMethod honZeroWeak)⟩)
    let v4Spec : V4CallSpec SepProp :=
      { cc := 0
        pre := fun args =>
          match args with
          | [v0] =>
            match v0 with
            | .int .w64 p =>
              ptsToU64 (p + 16#64) .full 0#64 ∗
              ptsToU64 p dqVptr vtablePtr ∗
              ptsToU64 (vtablePtr + 32#64) .discarded slot4Pc ∗
              extraPre p
            | _ => ⌜False⌝
          | _ => ⌜False⌝
        post := fun args _ =>
          match args with
          | [v0] =>
            match v0 with
            | .int .w64 p => zeroWeakPost p
            | _ => ⌜False⌝
          | _ => ⌜False⌝ }
    refine abiCallOk_of_v4_noTpidr (v4Spec := v4Spec)
      (by simp [sharedWeakCountReleaseWeakSpec, AbiSpec.withPersCtx]) ?_ ?_ hLower ?_
    · intro rb
      dsimp only [AbiSpec.withPersCtx, sharedWeakCountReleaseWeakSpec, v4Spec]
      simp only [↓reduceIte]
      rw [show readCallConvArgs sharedWeakCountReleaseWeak_cc rb = [.int .w64 rb.x0] from rfl]
      dsimp only []
      have hSlot : vctx ⊢ ptsToU64 (vtablePtr + 32#64) .discarded slot4Pc :=
        Entails.trans hvtable (cxxVtableAt_slot_extract hslot4)
      exact Entails.trans (sepConj_mono_left _ hSlot) (by sep_perm)
    · intro rb _
      dsimp only [AbiSpec.withPersCtx, sharedWeakCountReleaseWeakSpec, v4Spec]
      simp only [↓reduceIte]
      rw [show readCallConvArgs sharedWeakCountReleaseWeak_cc rb = [.int .w64 rb.x0] from rfl]
      exact Entails.refl _
    · intro args ab
      dsimp only [v4Spec]
      rw [show sharedWeakCountReleaseWeak_l2.allocas = [] from rfl, allocaRes_nil]
      rcases args with _ | ⟨v0, _ | _⟩
      · exact pure_sepConj_elim_left False.elim
      · rcases v0 with ⟨w0, p⟩ | _ | _ | _ <;> try exact pure_sepConj_elim_left False.elim
        cases w0 <;> try exact pure_sepConj_elim_left False.elim
        refine Entails.trans (by sep_perm :
          (ptsToU64 (p + 16#64) .full 0#64 ∗ ptsToU64 p dqVptr vtablePtr ∗
            ptsToU64 (vtablePtr + 32#64) .discarded slot4Pc ∗ extraPre p) ∗ emp ⊢
          ptsToU64 (p + 16#64) .full 0#64 ∗ ptsToU64 p dqVptr vtablePtr ∗
            ptsToU64 (vtablePtr + 32#64) .discarded slot4Pc ∗ extraPre p) ?_
        wp_erased_steps
        conv => rhs; arg 8; whnf
        wp_erased_term
        wp_erased_split hBr
        · wp_erased_steps
          conv => rhs; arg 8; whnf
          have hCallInd : envCtx.callsInd slot4Pc 0 onZeroWeakV4 := ⟨rfl, rfl, rfl⟩
          wp_erased_call hCallInd with (ptsToU64 (vtablePtr + 32#64) .discarded slot4Pc)
          · dsimp only [onZeroWeakV4, cxxVoidThisMethodV4Spec]
            sep_perm
          · intro rets
            dsimp only [onZeroWeakV4, cxxVoidThisMethodV4Spec]
            cases rets with
            | nil =>
              dsimp only []
              exact Entails.trans (sepConj_elim_left _ _)
                (Entails.trans (by sep_perm) (bupd_intro _))
            | cons _ _ => exact pure_sepConj_elim_left False.elim
        · simp at hBr
      · exact pure_sepConj_elim_left False.elim
  · let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) sharedWeakCountReleaseWeak_ccTable
    have hLower := sharedWeakCountReleaseWeak_lower_l2 (onExit := onExit) pl
      (CodeAtomLoaded std_1_shared_weak_count_release_weakAtom pl ∗ vctx) envCtx 0
      (sepConj_elim_left _ _)
      (Entails.trans (sepConj_elim_left _ _) (codeAtomLoaded_veneers_noRelocs rfl))
      (by intro _ _ h; exact False.elim h)
    let v4Spec : V4CallSpec SepProp :=
      { cc := 0
        pre := fun args =>
          match args with
          | [v0] =>
            match v0 with
            | .int .w64 p => ptsToU64 (p + 16#64) .full weakOwners
            | _ => ⌜False⌝
          | _ => ⌜False⌝
        post := fun args _ =>
          match args with
          | [v0] =>
            match v0 with
            | .int .w64 p => ptsToU64 (p + 16#64) .full (weakOwners - 1#64)
            | _ => ⌜False⌝
          | _ => ⌜False⌝ }
    refine abiCallOk_of_v4_noTpidr (v4Spec := v4Spec)
      (by simp [sharedWeakCountReleaseWeakSpec, hzero]) ?_ ?_ hLower ?_
    · intro rb
      dsimp only [sharedWeakCountReleaseWeakSpec, v4Spec]
      simp only [hzero, ↓reduceIte]
      rw [show readCallConvArgs sharedWeakCountReleaseWeak_cc rb = [.int .w64 rb.x0] from rfl]
      dsimp only []
      sep_perm
    · intro rb _
      dsimp only [sharedWeakCountReleaseWeakSpec, v4Spec]
      simp only [hzero, ↓reduceIte]
      rw [show readCallConvArgs sharedWeakCountReleaseWeak_cc rb = [.int .w64 rb.x0] from rfl]
      exact Entails.refl _
    · intro args ab
      dsimp only [v4Spec]
      rw [show sharedWeakCountReleaseWeak_l2.allocas = [] from rfl, allocaRes_nil]
      rcases args with _ | ⟨v0, _ | _⟩
      · exact pure_sepConj_elim_left False.elim
      · rcases v0 with ⟨w0, p⟩ | _ | _ | _ <;> try exact pure_sepConj_elim_left False.elim
        cases w0 <;> try exact pure_sepConj_elim_left False.elim
        refine Entails.trans (by sep_perm :
          ptsToU64 (p + 16#64) .full weakOwners ∗ emp ⊢
          ptsToU64 (p + 16#64) .full weakOwners) ?_
        wp_erased_steps
        conv => rhs; arg 8; whnf
        wp_erased_term
        wp_erased_split hBr
        · exact False.elim (hzero (beq_iff_eq.mp hBr))
        · wp_erased_steps
          conv => rhs; arg 8; whnf
          wp_erased_term
          exact Entails.trans (by sep_perm) (bupd_intro _)
      · exact pure_sepConj_elim_left False.elim

#derive_fn_specs sym "_ZNSt3__119__shared_weak_count14__release_weakEv" from shared_weak_count_release_weak_atom_ok as shared_weak_count_release_weak_sym_ok

/-! ## 8a. `__shared_count::__release_shared()` -/

/-- AAPCS64 contract for single-threaded `__shared_count::__release_shared()`:
    decrements `__shared_owners_` at `[x0, #8]`; if the prior value was `0#64`, invokes virtual
    `__on_zero_shared()` at vtable slot `2` (`[vtable, #16]`) and returns `1#64` (`true`), else
    returns `0#64` (`false`). -/
@[expose] def sharedCountReleaseSharedSpec
    (vtablePtr : BitVec 64) (dqVptr : Dfrac) (sharedOwners : BitVec 64)
    (onZeroSharedStack : Nat) (extraPre zeroSharedPost : BitVec 64 → SepProp) : AbiSpec where
  stackNeed := if sharedOwners = 0#64 then onZeroSharedStack + 32 else 32
  pre := fun rb =>
    ptsToU64 (rb.x0 + 8#64) .full sharedOwners ∗
    (if sharedOwners = 0#64 then ptsToU64 rb.x0 dqVptr vtablePtr ∗ extraPre rb.x0 else emp)
  post := fun rb rb' =>
    ⌜rb'.x0 = (if sharedOwners = 0#64 then 1#64 else 0#64)⌝ ∗
    (if sharedOwners = 0#64 then
      zeroSharedPost rb.x0
    else
      ptsToU64 (rb.x0 + 8#64) .full (sharedOwners - 1#64))

#derive_abi_frames sharedCountReleaseSharedSpec

private theorem sharedCountReleaseShared_lower_l2
    {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (maxCalleeStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded std_1_shared_count_release_sharedAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded std_1_shared_count_release_sharedAtom pl)
    (hIndCalls : ∀ (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      envCtx.callsInd targetPc 1 spec →
      ∃ (indStack : Nat),
        indStack ≤ maxCalleeStack ∧
        (ctx ⊢ FnSpecAt onExit targetPc
          (V4CallSpec.toCallSpec (CallSig.c 1 0 indStack .sysv) spec))) :
    Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr std_1_shared_count_release_sharedAtom.id)
      ctx envCtx sharedCountReleaseShared_cc (32 + maxCalleeStack) .sysv
      sharedCountReleaseShared_l2 := by
  have hLower1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith onExit
    std_1_shared_count_release_sharedAtom pl ctx sharedCountReleaseShared_ccTable
    sharedCountReleaseShared_cc sharedCountReleaseShared_hints sharedCountReleaseShared_l1
    envCtx maxCalleeStack (fun _ => 0) rfl (fun _ h => h) hCode hVen
    sharedCountReleaseShared_atom_ok sharedCountReleaseShared_no_tpidr
    (by intro _ h; cases h)
    (by intro _ _ _ _ h; cases h)
    (by intro _ h; cases h)
    (by
      intro desc calleeCc targetPc spec hMem hCc hCall
      simp only [sharedCountReleaseShared_hints, List.mem_singleton] at hMem
      subst hMem
      dsimp only [sharedCountReleaseShared_ccTable, sharedCountReleaseShared_ccEntries,
        CallConvTable.lookup, List.find?] at hCc
      injection hCc with hCc
      subst hCc
      obtain ⟨indStack, hLe, hFn⟩ := hIndCalls targetPc spec hCall
      exact ⟨indStack, CallSig.c 1 0 indStack .sysv, hLe, rfl, hFn⟩)
  have hRef := ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx
    (inferInstance : SepPersistent ctx) sharedCountReleaseShared_l1 L2Hints.default
    (by simp [RodataCtxOk, L2Hints.default])
    (by simp [RawTableConsistent, rawTableLookup, L2Hints.default])
  have hL2 := (Arm64AbiLowerSoundTermNoTpidrWith.of_refines
    (fnHi := sharedCountReleaseShared_l2) (fnLo := sharedCountReleaseShared_l1) rfl
    (Entails.refl _) hRef hLower1).forget
  simpa [sharedCountReleaseShared_hints] using hL2

/-- `std_1_shared_count_release_sharedAtom` satisfies `sharedCountReleaseSharedSpec`,
    lifting any virtual-method contract for `__on_zero_shared` at vtable slot `2`. -/
theorem shared_count_release_shared_atom_ok (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement)
    (vctx : SepProp) [SepPersistent vctx]
    (vtablePtr : BitVec 64) (dqVptr : Dfrac) (slots : List (BitVec 64))
    (sharedOwners : BitVec 64) (onZeroSharedStack : Nat)
    (extraPre zeroSharedPost : BitVec 64 → SepProp)
    (hvtable : vctx ⊢ CxxVtableAt vtablePtr .discarded slots)
    (hslot2 : 2 < slots.length)
    (honZeroShared : AbiCallOk onExit (slots[2]'hslot2) vctx
      (cxxVoidThisMethodSpec onZeroSharedStack
        (fun p => ptsToU64 p dqVptr vtablePtr ∗ ptsToU64 (p + 8#64) .full (-1#64) ∗ extraPre p)
        zeroSharedPost)) :
    AbiCallOk onExit (pl.atomAddr std_1_shared_count_release_sharedAtom.id)
      (CodeAtomLoaded std_1_shared_count_release_sharedAtom pl ∗ vctx)
      (sharedCountReleaseSharedSpec vtablePtr dqVptr sharedOwners onZeroSharedStack
        extraPre zeroSharedPost) := by
  by_cases hzero : sharedOwners = 0#64
  · subst hzero
    apply abiCallOk_dup_pers_ctx
    let slot2Pc : BitVec 64 := slots[2]'hslot2
    let onZeroSharedV4 : V4CallSpec SepProp :=
      cxxVoidThisMethodV4Spec
        (fun p => ptsToU64 p dqVptr vtablePtr ∗ ptsToU64 (p + 8#64) .full (-1#64) ∗ extraPre p)
        zeroSharedPost
    let envCtx : Arm64EnvCtx :=
      { Arm64EnvCtx.empty (fun _ => 0#64) sharedCountReleaseShared_ccTable with
        callsInd := fun pc cc spec => pc = slot2Pc ∧ cc = 1 ∧ spec = onZeroSharedV4 }
    have hLower := sharedCountReleaseShared_lower_l2 (onExit := onExit) pl
      (CodeAtomLoaded std_1_shared_count_release_sharedAtom pl ∗ vctx) envCtx onZeroSharedStack
      (sepConj_elim_left _ _)
      (Entails.trans (sepConj_elim_left _ _) (codeAtomLoaded_veneers_noRelocs rfl))
      (by
        intro targetPc spec hCall
        rcases hCall with ⟨rfl, _, rfl⟩
        exact ⟨onZeroSharedStack, Nat.le_refl _,
          Entails.trans (sepConj_elim_right _ _) (fnSpecAt_of_cxxVoidThisMethod honZeroShared)⟩)
    let v4Spec : V4CallSpec SepProp :=
      { cc := 0
        pre := fun args =>
          match args with
          | [v0] =>
            match v0 with
            | .int .w64 p =>
              ptsToU64 (p + 8#64) .full 0#64 ∗
              ptsToU64 p dqVptr vtablePtr ∗
              ptsToU64 (vtablePtr + 16#64) .discarded slot2Pc ∗
              extraPre p
            | _ => ⌜False⌝
          | _ => ⌜False⌝
        post := fun args rets =>
          match args with
          | [v0] =>
            match v0 with
            | .int .w64 p => ⌜rets = [.int .w64 1#64]⌝ ∗ zeroSharedPost p
            | _ => ⌜False⌝
          | _ => ⌜False⌝ }
    refine abiCallOk_of_v4_noTpidr (v4Spec := v4Spec)
      (by simp only [AbiSpec.withPersCtx, sharedCountReleaseSharedSpec, ↓reduceIte]; omega)
      ?_ ?_ hLower ?_
    · intro rb
      dsimp only [AbiSpec.withPersCtx, sharedCountReleaseSharedSpec, v4Spec]
      simp only [↓reduceIte]
      rw [show readCallConvArgs sharedCountReleaseShared_cc rb = [.int .w64 rb.x0] from rfl]
      dsimp only []
      have hSlot : vctx ⊢ ptsToU64 (vtablePtr + 16#64) .discarded slot2Pc :=
        Entails.trans hvtable (cxxVtableAt_slot_extract hslot2)
      exact Entails.trans (sepConj_mono_left _ hSlot) (by sep_perm)
    · intro rb rb'
      dsimp only [AbiSpec.withPersCtx, sharedCountReleaseSharedSpec, v4Spec]
      simp only [↓reduceIte]
      rw [show readCallConvArgs sharedCountReleaseShared_cc rb = [.int .w64 rb.x0] from rfl,
          show readCallConvRets sharedCountReleaseShared_cc rb' = [.int .w64 rb'.x0] from rfl]
      refine pure_sepConj_elim_left fun hret => ?_
      have hx0 : rb'.x0 = 1#64 := by injection hret with h1; injection h1
      exact pure_sepConj_intro_left hx0 (Entails.refl _)
    · intro args ab
      dsimp only [v4Spec]
      rw [show sharedCountReleaseShared_l2.allocas = [] from rfl, allocaRes_nil]
      rcases args with _ | ⟨v0, _ | _⟩
      · exact pure_sepConj_elim_left False.elim
      · rcases v0 with ⟨w0, p⟩ | _ | _ | _ <;> try exact pure_sepConj_elim_left False.elim
        cases w0 <;> try exact pure_sepConj_elim_left False.elim
        refine Entails.trans (by sep_perm :
          (ptsToU64 (p + 8#64) .full 0#64 ∗ ptsToU64 p dqVptr vtablePtr ∗
            ptsToU64 (vtablePtr + 16#64) .discarded slot2Pc ∗ extraPre p) ∗ emp ⊢
          ptsToU64 (p + 8#64) .full 0#64 ∗ ptsToU64 p dqVptr vtablePtr ∗
            ptsToU64 (vtablePtr + 16#64) .discarded slot2Pc ∗ extraPre p) ?_
        wp_erased_steps
        conv => rhs; arg 8; whnf
        wp_erased_term
        wp_erased_split hBr
        · simp at hBr
        · wp_erased_steps
          have hCallInd : envCtx.callsInd slot2Pc 1 onZeroSharedV4 := ⟨rfl, rfl, rfl⟩
          wp_erased_call hCallInd with (ptsToU64 (vtablePtr + 16#64) .discarded slot2Pc)
          · dsimp only [onZeroSharedV4, cxxVoidThisMethodV4Spec]
            sep_perm
          · intro rets
            dsimp only [onZeroSharedV4, cxxVoidThisMethodV4Spec]
            cases rets with
            | nil =>
              dsimp only []
              wp_erased_steps
              conv => rhs; arg 8; whnf
              wp_erased_term
              wp_erased_steps
              conv => rhs; arg 8; whnf
              wp_erased_term
              refine Entails.trans (sepConj_elim_left _ _) ?_
              refine Entails.trans ?_ (bupd_intro _)
              refine Entails.trans (by sep_perm) (sepConj_mono_right emp ?_)
              exact pure_sepConj_intro_left rfl (Entails.refl _)
            | cons _ _ => exact pure_sepConj_elim_left False.elim
      · exact pure_sepConj_elim_left False.elim
  · let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) sharedCountReleaseShared_ccTable
    have hLower := sharedCountReleaseShared_lower_l2 (onExit := onExit) pl
      (CodeAtomLoaded std_1_shared_count_release_sharedAtom pl ∗ vctx) envCtx 0
      (sepConj_elim_left _ _)
      (Entails.trans (sepConj_elim_left _ _) (codeAtomLoaded_veneers_noRelocs rfl))
      (by intro _ _ h; exact False.elim h)
    let v4Spec : V4CallSpec SepProp :=
      { cc := 0
        pre := fun args =>
          match args with
          | [v0] =>
            match v0 with
            | .int .w64 p => ptsToU64 (p + 8#64) .full sharedOwners
            | _ => ⌜False⌝
          | _ => ⌜False⌝
        post := fun args rets =>
          match args with
          | [v0] =>
            match v0 with
            | .int .w64 p =>
              ⌜rets = [.int .w64 0#64]⌝ ∗ ptsToU64 (p + 8#64) .full (sharedOwners - 1#64)
            | _ => ⌜False⌝
          | _ => ⌜False⌝ }
    refine abiCallOk_of_v4_noTpidr (v4Spec := v4Spec)
      (by simp [sharedCountReleaseSharedSpec, hzero]) ?_ ?_ hLower ?_
    · intro rb
      dsimp only [sharedCountReleaseSharedSpec, v4Spec]
      simp only [hzero, ↓reduceIte]
      rw [show readCallConvArgs sharedCountReleaseShared_cc rb = [.int .w64 rb.x0] from rfl]
      dsimp only []
      sep_perm
    · intro rb rb'
      dsimp only [sharedCountReleaseSharedSpec, v4Spec]
      simp only [hzero, ↓reduceIte]
      rw [show readCallConvArgs sharedCountReleaseShared_cc rb = [.int .w64 rb.x0] from rfl,
          show readCallConvRets sharedCountReleaseShared_cc rb' = [.int .w64 rb'.x0] from rfl]
      refine pure_sepConj_elim_left fun hret => ?_
      have hx0 : rb'.x0 = 0#64 := by injection hret with h1; injection h1
      exact pure_sepConj_intro_left hx0 (Entails.refl _)
    · intro args ab
      dsimp only [v4Spec]
      rw [show sharedCountReleaseShared_l2.allocas = [] from rfl, allocaRes_nil]
      rcases args with _ | ⟨v0, _ | _⟩
      · exact pure_sepConj_elim_left False.elim
      · rcases v0 with ⟨w0, p⟩ | _ | _ | _ <;> try exact pure_sepConj_elim_left False.elim
        cases w0 <;> try exact pure_sepConj_elim_left False.elim
        refine Entails.trans (by sep_perm :
          ptsToU64 (p + 8#64) .full sharedOwners ∗ emp ⊢
          ptsToU64 (p + 8#64) .full sharedOwners) ?_
        wp_erased_steps
        conv => rhs; arg 8; whnf
        wp_erased_term
        wp_erased_split hBr
        · wp_erased_steps
          conv => rhs; arg 8; whnf
          wp_erased_term
          refine Entails.trans ?_ (bupd_intro _)
          refine Entails.trans (by sep_perm) (sepConj_mono_right emp ?_)
          exact pure_sepConj_intro_left (by simp [hBr]; rfl) (Entails.refl _)
        · exact False.elim (hzero (bne_eq_false_iff_eq.mp hBr))
      · exact pure_sepConj_elim_left False.elim

#derive_fn_specs sym "_ZNSt3__114__shared_count16__release_sharedEv" from shared_count_release_shared_atom_ok as shared_count_release_shared_sym_ok

/-! ## 8b. `__shared_weak_count::__release_shared()` -/

/-- AAPCS64 contract for single-threaded `__shared_weak_count::__release_shared()`:
    1. Decrements `__shared_owners_` at `[x0, #8]`; if the prior value was non-zero, returns.
    2. If the prior value was `0#64`, calls virtual `__on_zero_shared()` at vtable slot `2`
       (`[vtable, #16]`), leaving `[x0]` (`vptr`), `[x0, #16]` (`weakAfter`), and `afterSharedRes x0`.
    3. Inspects `__shared_weak_owners_` (`weakAfter`): if non-zero, decrements it and returns;
       if `0#64`, frees the 32-byte frame and tail-calls virtual `__on_zero_shared_weak()` at
       vtable slot `4` (`[vtable, #32]`). -/
@[expose] def sharedWeakCountReleaseSharedSpec
    (vtablePtr : BitVec 64) (dqVptr : Dfrac)
    (sharedOwners weakAfter : BitVec 64)
    (onZeroSharedStack onZeroWeakStack : Nat)
    (extraPre afterSharedRes zeroWeakPost : BitVec 64 → SepProp) : AbiSpec where
  stackNeed :=
    if sharedOwners = 0#64 then
      if weakAfter = 0#64 then Nat.max (onZeroSharedStack + 32) onZeroWeakStack
      else onZeroSharedStack + 32
    else 32
  pre := fun rb =>
    ptsToU64 (rb.x0 + 8#64) .full sharedOwners ∗
    (if sharedOwners = 0#64 then ptsToU64 rb.x0 dqVptr vtablePtr ∗ extraPre rb.x0 else emp)
  post := fun rb _ =>
    if sharedOwners = 0#64 then
      if weakAfter = 0#64 then zeroWeakPost rb.x0
      else ptsToU64 rb.x0 dqVptr vtablePtr ∗
        ptsToU64 (rb.x0 + 16#64) .full (weakAfter - 1#64) ∗ afterSharedRes rb.x0
    else ptsToU64 (rb.x0 + 8#64) .full (sharedOwners - 1#64)

#derive_abi_frames sharedWeakCountReleaseSharedSpec

private theorem sharedWeakCountReleaseShared_lower_l2
    {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (maxCalleeStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded std_1_shared_weak_count_release_sharedAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded std_1_shared_weak_count_release_sharedAtom pl)
    (hBlrCalls : ∀ (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      envCtx.callsInd targetPc 1 spec →
      ∃ (indStack : Nat),
        indStack ≤ maxCalleeStack ∧
        (ctx ⊢ FnSpecAt onExit targetPc
          (V4CallSpec.toCallSpec (CallSig.c 1 0 indStack .sysv) spec)))
    (hBrCalls : ∀ (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      envCtx.callsInd targetPc 0 spec →
      ∃ (indStack : Nat),
        indStack ≤ 32 + maxCalleeStack ∧
        (ctx ⊢ FnSpecAt onExit targetPc
          (V4CallSpec.toCallSpec (CallSig.c 1 0 indStack .sysv) spec))) :
    Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr std_1_shared_weak_count_release_sharedAtom.id)
      ctx envCtx sharedWeakCountReleaseShared_cc (32 + maxCalleeStack) .sysv
      sharedWeakCountReleaseShared_l2 := by
  have hLower1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith onExit
    std_1_shared_weak_count_release_sharedAtom pl ctx sharedWeakCountReleaseShared_ccTable
    sharedWeakCountReleaseShared_cc sharedWeakCountReleaseShared_hints
    sharedWeakCountReleaseShared_l1 envCtx maxCalleeStack (fun _ => 0) rfl (fun _ h => h) hCode hVen
    sharedWeakCountReleaseShared_atom_ok sharedWeakCountReleaseShared_no_tpidr
    (by intro _ h; cases h)
    (by intro _ _ _ _ h; cases h)
    (by intro _ h; cases h)
    (by
      intro desc calleeCc targetPc spec hMem hCc hCall
      simp only [sharedWeakCountReleaseShared_hints, List.mem_cons, List.not_mem_nil,
        or_false] at hMem
      rcases hMem with rfl | rfl
      · dsimp only [sharedWeakCountReleaseShared_ccTable, sharedWeakCountReleaseShared_ccEntries,
          CallConvTable.lookup, List.find?] at hCc
        injection hCc with hCc
        subst hCc
        obtain ⟨indStack, hLe, hFn⟩ := hBlrCalls targetPc spec hCall
        exact ⟨indStack, CallSig.c 1 0 indStack .sysv, hLe, rfl, hFn⟩
      · dsimp only [sharedWeakCountReleaseShared_ccTable, sharedWeakCountReleaseShared_ccEntries,
          CallConvTable.lookup, List.find?] at hCc
        injection hCc with hCc
        subst hCc
        obtain ⟨indStack, hLe, hFn⟩ := hBrCalls targetPc spec hCall
        exact ⟨indStack, CallSig.c 1 0 indStack .sysv,
          by simpa [sharedWeakCountReleaseShared_hints] using hLe, rfl, hFn⟩)
  have hRef := ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx
    (inferInstance : SepPersistent ctx) sharedWeakCountReleaseShared_l1 L2Hints.default
    (by simp [RodataCtxOk, L2Hints.default])
    (by simp [RawTableConsistent, rawTableLookup, L2Hints.default])
  have hL2 := (Arm64AbiLowerSoundTermNoTpidrWith.of_refines
    (fnHi := sharedWeakCountReleaseShared_l2) (fnLo := sharedWeakCountReleaseShared_l1) rfl
    (Entails.refl _) hRef hLower1).forget
  simpa [sharedWeakCountReleaseShared_hints] using hL2

private theorem shared_weak_count_release_shared_zero_zero_ok (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement)
    (vctx : SepProp) [SepPersistent vctx]
    (vtablePtr : BitVec 64) (dqVptr : Dfrac) (slots : List (BitVec 64))
    (onZeroSharedStack onZeroWeakStack : Nat)
    (extraPre afterSharedRes zeroWeakPost : BitVec 64 → SepProp)
    (hvtable : vctx ⊢ CxxVtableAt vtablePtr .discarded slots)
    (hslot2 : 2 < slots.length)
    (hslot4 : 4 < slots.length)
    (honZeroShared : AbiCallOk onExit (slots[2]'hslot2) vctx
      (cxxVoidThisMethodSpec onZeroSharedStack
        (fun p => ptsToU64 p dqVptr vtablePtr ∗ ptsToU64 (p + 8#64) .full (-1#64) ∗ extraPre p)
        (fun p => ptsToU64 p dqVptr vtablePtr ∗ ptsToU64 (p + 16#64) .full 0#64 ∗
          afterSharedRes p)))
    (honZeroWeak : AbiCallOk onExit (slots[4]'hslot4) vctx
      (cxxVoidThisMethodSpec onZeroWeakStack
        (fun p => ptsToU64 p dqVptr vtablePtr ∗ ptsToU64 (p + 16#64) .full 0#64 ∗
          afterSharedRes p)
        zeroWeakPost)) :
    AbiCallOk onExit (pl.atomAddr std_1_shared_weak_count_release_sharedAtom.id)
      (CodeAtomLoaded std_1_shared_weak_count_release_sharedAtom pl ∗ vctx)
      (sharedWeakCountReleaseSharedSpec vtablePtr dqVptr 0#64 0#64
        onZeroSharedStack onZeroWeakStack extraPre afterSharedRes zeroWeakPost) := by
  apply abiCallOk_dup_pers_ctx
  let slot2Pc : BitVec 64 := slots[2]'hslot2
  let slot4Pc : BitVec 64 := slots[4]'hslot4
  let onZeroSharedV4 : V4CallSpec SepProp :=
    cxxVoidThisMethodV4Spec
      (fun p => ptsToU64 p dqVptr vtablePtr ∗ ptsToU64 (p + 8#64) .full (-1#64) ∗ extraPre p)
      (fun p => ptsToU64 p dqVptr vtablePtr ∗ ptsToU64 (p + 16#64) .full 0#64 ∗
        afterSharedRes p)
  let onZeroWeakV4 : V4CallSpec SepProp :=
    cxxVoidThisMethodV4Spec
      (fun p => ptsToU64 p dqVptr vtablePtr ∗ ptsToU64 (p + 16#64) .full 0#64 ∗
        afterSharedRes p)
      zeroWeakPost
  let maxCallee : Nat := Nat.max onZeroSharedStack (onZeroWeakStack - 32)
  let envCtx : Arm64EnvCtx :=
    { Arm64EnvCtx.empty (fun _ => 0#64) sharedWeakCountReleaseShared_ccTable with
      callsInd := fun pc cc spec =>
        (pc = slot2Pc ∧ cc = 1 ∧ spec = onZeroSharedV4) ∨
        (pc = slot4Pc ∧ cc = 0 ∧ spec = onZeroWeakV4) }
  have hLower := sharedWeakCountReleaseShared_lower_l2 (onExit := onExit) pl
    (CodeAtomLoaded std_1_shared_weak_count_release_sharedAtom pl ∗ vctx) envCtx maxCallee
    (sepConj_elim_left _ _)
    (Entails.trans (sepConj_elim_left _ _) (codeAtomLoaded_veneers_noRelocs rfl))
    (by
      intro targetPc spec hCall
      rcases hCall with ⟨rfl, _, rfl⟩ | ⟨_, hNe, _⟩
      · exact ⟨onZeroSharedStack, Nat.le_max_left _ _,
          Entails.trans (sepConj_elim_right _ _) (fnSpecAt_of_cxxVoidThisMethod honZeroShared)⟩
      · cases hNe)
    (by
      intro targetPc spec hCall
      rcases hCall with ⟨_, hNe, _⟩ | ⟨rfl, _, rfl⟩
      · cases hNe
      · exact ⟨onZeroWeakStack,
          by simp only [maxCallee, Nat.max_def]; split <;> omega,
          Entails.trans (sepConj_elim_right _ _) (fnSpecAt_of_cxxVoidThisMethod honZeroWeak)⟩)
  let v4Spec : V4CallSpec SepProp :=
    { cc := 0
      pre := fun args =>
        match args with
        | [v0] =>
          match v0 with
          | .int .w64 p =>
            ptsToU64 (p + 8#64) .full 0#64 ∗
            ptsToU64 p dqVptr vtablePtr ∗
            ptsToU64 (vtablePtr + 16#64) .discarded slot2Pc ∗
            ptsToU64 (vtablePtr + 32#64) .discarded slot4Pc ∗
            extraPre p
          | _ => ⌜False⌝
        | _ => ⌜False⌝
      post := fun args _ =>
        match args with
        | [v0] =>
          match v0 with
          | .int .w64 p => zeroWeakPost p
          | _ => ⌜False⌝
        | _ => ⌜False⌝ }
  refine abiCallOk_of_v4_noTpidr (v4Spec := v4Spec)
    (by
      simp only [AbiSpec.withPersCtx, sharedWeakCountReleaseSharedSpec, ↓reduceIte, maxCallee,
        Nat.max_def]
      split <;> split <;> omega)
    ?_ ?_ hLower ?_
  · intro rb
    dsimp only [AbiSpec.withPersCtx, sharedWeakCountReleaseSharedSpec, v4Spec]
    simp only [↓reduceIte]
    rw [show readCallConvArgs sharedWeakCountReleaseShared_cc rb = [.int .w64 rb.x0] from rfl]
    dsimp only []
    have hSlot2 : vctx ⊢ ptsToU64 (vtablePtr + 16#64) .discarded slot2Pc :=
      Entails.trans hvtable (cxxVtableAt_slot_extract hslot2)
    have hSlot4 : vctx ⊢ ptsToU64 (vtablePtr + 32#64) .discarded slot4Pc :=
      Entails.trans hvtable (cxxVtableAt_slot_extract hslot4)
    have hSlots : vctx ⊢
        ptsToU64 (vtablePtr + 16#64) .discarded slot2Pc ∗
        ptsToU64 (vtablePtr + 32#64) .discarded slot4Pc :=
      Entails.trans (Entails.of_eq (pers_dup vctx)) (sepConj_mono hSlot2 hSlot4)
    exact Entails.trans (sepConj_mono_left _ hSlots) (by sep_perm)
  · intro rb _
    dsimp only [AbiSpec.withPersCtx, sharedWeakCountReleaseSharedSpec, v4Spec]
    simp only [↓reduceIte]
    rw [show readCallConvArgs sharedWeakCountReleaseShared_cc rb = [.int .w64 rb.x0] from rfl]
    exact Entails.refl _
  · intro args ab
    dsimp only [v4Spec]
    rw [show sharedWeakCountReleaseShared_l2.allocas = [] from rfl, allocaRes_nil]
    rcases args with _ | ⟨v0, _ | _⟩
    · exact pure_sepConj_elim_left False.elim
    · rcases v0 with ⟨w0, p⟩ | _ | _ | _ <;> try exact pure_sepConj_elim_left False.elim
      cases w0 <;> try exact pure_sepConj_elim_left False.elim
      refine Entails.trans (by sep_perm :
        (ptsToU64 (p + 8#64) .full 0#64 ∗ ptsToU64 p dqVptr vtablePtr ∗
          ptsToU64 (vtablePtr + 16#64) .discarded slot2Pc ∗
          ptsToU64 (vtablePtr + 32#64) .discarded slot4Pc ∗ extraPre p) ∗ emp ⊢
        ptsToU64 (p + 8#64) .full 0#64 ∗ ptsToU64 p dqVptr vtablePtr ∗
          ptsToU64 (vtablePtr + 16#64) .discarded slot2Pc ∗
          ptsToU64 (vtablePtr + 32#64) .discarded slot4Pc ∗ extraPre p) ?_
      wp_erased_steps
      conv => rhs; arg 8; whnf
      wp_erased_term
      wp_erased_split hBr
      · simp at hBr
      · wp_erased_steps
        have hCall1 : envCtx.callsInd slot2Pc 1 onZeroSharedV4 := Or.inl ⟨rfl, rfl, rfl⟩
        wp_erased_call hCall1 with
          (ptsToU64 (vtablePtr + 16#64) .discarded slot2Pc ∗
            ptsToU64 (vtablePtr + 32#64) .discarded slot4Pc)
        · dsimp only [onZeroSharedV4, cxxVoidThisMethodV4Spec]
          sep_perm
        · intro rets
          dsimp only [onZeroSharedV4, cxxVoidThisMethodV4Spec]
          cases rets with
          | nil =>
            dsimp only []
            simp only [BitVec.zero_or]
            wp_erased_steps
            conv => rhs; arg 8; whnf
            wp_erased_term
            wp_erased_split hBr2
            · wp_erased_steps
              conv => rhs; arg 8; whnf
              have hCall2 : envCtx.callsInd slot4Pc 0 onZeroWeakV4 := Or.inr ⟨rfl, rfl, rfl⟩
              wp_erased_call hCall2 with
                (ptsToU64 (vtablePtr + 16#64) .discarded slot2Pc ∗
                  ptsToU64 (vtablePtr + 32#64) .discarded slot4Pc)
              · dsimp only [onZeroWeakV4, cxxVoidThisMethodV4Spec]
                simp only [BitVec.zero_or]
                sep_perm
              · intro rets2
                dsimp only [onZeroWeakV4, cxxVoidThisMethodV4Spec]
                cases rets2 with
                | nil =>
                  dsimp only []
                  simp only [BitVec.zero_or]
                  exact Entails.trans (sepConj_elim_left _ _)
                    (Entails.trans (by sep_perm) (bupd_intro _))
                | cons _ _ => exact pure_sepConj_elim_left False.elim
            · simp at hBr2
          | cons _ _ => exact pure_sepConj_elim_left False.elim
    · exact pure_sepConj_elim_left False.elim

private theorem shared_weak_count_release_shared_zero_nz_ok (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement)
    (vctx : SepProp) [SepPersistent vctx]
    (vtablePtr : BitVec 64) (dqVptr : Dfrac) (slots : List (BitVec 64))
    (weakAfter : BitVec 64) (hweak : weakAfter ≠ 0#64)
    (onZeroSharedStack onZeroWeakStack : Nat)
    (extraPre afterSharedRes zeroWeakPost : BitVec 64 → SepProp)
    (hvtable : vctx ⊢ CxxVtableAt vtablePtr .discarded slots)
    (hslot2 : 2 < slots.length)
    (honZeroShared : AbiCallOk onExit (slots[2]'hslot2) vctx
      (cxxVoidThisMethodSpec onZeroSharedStack
        (fun p => ptsToU64 p dqVptr vtablePtr ∗ ptsToU64 (p + 8#64) .full (-1#64) ∗ extraPre p)
        (fun p => ptsToU64 p dqVptr vtablePtr ∗ ptsToU64 (p + 16#64) .full weakAfter ∗
          afterSharedRes p))) :
    AbiCallOk onExit (pl.atomAddr std_1_shared_weak_count_release_sharedAtom.id)
      (CodeAtomLoaded std_1_shared_weak_count_release_sharedAtom pl ∗ vctx)
      (sharedWeakCountReleaseSharedSpec vtablePtr dqVptr 0#64 weakAfter
        onZeroSharedStack onZeroWeakStack extraPre afterSharedRes zeroWeakPost) := by
  apply abiCallOk_dup_pers_ctx
  let slot2Pc : BitVec 64 := slots[2]'hslot2
  let onZeroSharedV4 : V4CallSpec SepProp :=
    cxxVoidThisMethodV4Spec
      (fun p => ptsToU64 p dqVptr vtablePtr ∗ ptsToU64 (p + 8#64) .full (-1#64) ∗ extraPre p)
      (fun p => ptsToU64 p dqVptr vtablePtr ∗ ptsToU64 (p + 16#64) .full weakAfter ∗
        afterSharedRes p)
  let envCtx : Arm64EnvCtx :=
    { Arm64EnvCtx.empty (fun _ => 0#64) sharedWeakCountReleaseShared_ccTable with
      callsInd := fun pc cc spec => pc = slot2Pc ∧ cc = 1 ∧ spec = onZeroSharedV4 }
  have hLower := sharedWeakCountReleaseShared_lower_l2 (onExit := onExit) pl
    (CodeAtomLoaded std_1_shared_weak_count_release_sharedAtom pl ∗ vctx) envCtx
    onZeroSharedStack
    (sepConj_elim_left _ _)
    (Entails.trans (sepConj_elim_left _ _) (codeAtomLoaded_veneers_noRelocs rfl))
    (by
      intro targetPc spec hCall
      rcases hCall with ⟨rfl, _, rfl⟩
      exact ⟨onZeroSharedStack, Nat.le_refl _,
        Entails.trans (sepConj_elim_right _ _) (fnSpecAt_of_cxxVoidThisMethod honZeroShared)⟩)
    (by intro _ _ h; rcases h with ⟨_, hNe, _⟩; cases hNe)
  let v4Spec : V4CallSpec SepProp :=
    { cc := 0
      pre := fun args =>
        match args with
        | [v0] =>
          match v0 with
          | .int .w64 p =>
            ptsToU64 (p + 8#64) .full 0#64 ∗
            ptsToU64 p dqVptr vtablePtr ∗
            ptsToU64 (vtablePtr + 16#64) .discarded slot2Pc ∗
            extraPre p
          | _ => ⌜False⌝
        | _ => ⌜False⌝
      post := fun args _ =>
        match args with
        | [v0] =>
          match v0 with
          | .int .w64 p =>
            ptsToU64 p dqVptr vtablePtr ∗
            ptsToU64 (p + 16#64) .full (weakAfter - 1#64) ∗
            afterSharedRes p
          | _ => ⌜False⌝
        | _ => ⌜False⌝ }
  refine abiCallOk_of_v4_noTpidr (v4Spec := v4Spec)
    (by simp only [AbiSpec.withPersCtx, sharedWeakCountReleaseSharedSpec, hweak, ↓reduceIte]; omega)
    ?_ ?_ hLower ?_
  · intro rb
    dsimp only [AbiSpec.withPersCtx, sharedWeakCountReleaseSharedSpec, v4Spec]
    simp only [↓reduceIte]
    rw [show readCallConvArgs sharedWeakCountReleaseShared_cc rb = [.int .w64 rb.x0] from rfl]
    dsimp only []
    have hSlot2 : vctx ⊢ ptsToU64 (vtablePtr + 16#64) .discarded slot2Pc :=
      Entails.trans hvtable (cxxVtableAt_slot_extract hslot2)
    exact Entails.trans (sepConj_mono_left _ hSlot2) (by sep_perm)
  · intro rb _
    dsimp only [AbiSpec.withPersCtx, sharedWeakCountReleaseSharedSpec, v4Spec]
    simp only [hweak, ↓reduceIte]
    rw [show readCallConvArgs sharedWeakCountReleaseShared_cc rb = [.int .w64 rb.x0] from rfl]
    exact Entails.refl _
  · intro args ab
    dsimp only [v4Spec]
    rw [show sharedWeakCountReleaseShared_l2.allocas = [] from rfl, allocaRes_nil]
    rcases args with _ | ⟨v0, _ | _⟩
    · exact pure_sepConj_elim_left False.elim
    · rcases v0 with ⟨w0, p⟩ | _ | _ | _ <;> try exact pure_sepConj_elim_left False.elim
      cases w0 <;> try exact pure_sepConj_elim_left False.elim
      refine Entails.trans (by sep_perm :
        (ptsToU64 (p + 8#64) .full 0#64 ∗ ptsToU64 p dqVptr vtablePtr ∗
          ptsToU64 (vtablePtr + 16#64) .discarded slot2Pc ∗ extraPre p) ∗ emp ⊢
        ptsToU64 (p + 8#64) .full 0#64 ∗ ptsToU64 p dqVptr vtablePtr ∗
          ptsToU64 (vtablePtr + 16#64) .discarded slot2Pc ∗ extraPre p) ?_
      wp_erased_steps
      conv => rhs; arg 8; whnf
      wp_erased_term
      wp_erased_split hBr
      · simp at hBr
      · wp_erased_steps
        have hCall1 : envCtx.callsInd slot2Pc 1 onZeroSharedV4 := ⟨rfl, rfl, rfl⟩
        wp_erased_call hCall1 with (ptsToU64 (vtablePtr + 16#64) .discarded slot2Pc)
        · dsimp only [onZeroSharedV4, cxxVoidThisMethodV4Spec]
          sep_perm
        · intro rets
          dsimp only [onZeroSharedV4, cxxVoidThisMethodV4Spec]
          cases rets with
          | nil =>
            dsimp only []
            simp only [BitVec.zero_or]
            wp_erased_steps
            conv => rhs; arg 8; whnf
            wp_erased_term
            wp_erased_split hBr2
            · exact False.elim (hweak (beq_iff_eq.mp hBr2))
            · wp_erased_steps
              conv => rhs; arg 8; whnf
              wp_erased_term
              wp_erased_steps
              conv => rhs; arg 8; whnf
              wp_erased_term
              change (ptsToU64 (p + 16#64) .full (weakAfter - 1#64) ∗
                (ptsToU64 p dqVptr vtablePtr ∗ afterSharedRes p) ∗
                ptsToU64 (vtablePtr + 16#64) .discarded slot2Pc) ⊢ _
              refine Entails.trans (by sep_perm :
                ptsToU64 (p + 16#64) .full (weakAfter - 1#64) ∗
                  (ptsToU64 p dqVptr vtablePtr ∗ afterSharedRes p) ∗
                  ptsToU64 (vtablePtr + 16#64) .discarded slot2Pc ⊢
                ptsToU64 (vtablePtr + 16#64) .discarded slot2Pc ∗
                  (ptsToU64 p dqVptr vtablePtr ∗
                    ptsToU64 (p + 16#64) .full (weakAfter - 1#64) ∗ afterSharedRes p)) ?_
              exact Entails.trans (sepConj_elim_right _ _)
                (Entails.trans (by sep_perm) (bupd_intro _))
          | cons _ _ => exact pure_sepConj_elim_left False.elim
    · exact pure_sepConj_elim_left False.elim

private theorem shared_weak_count_release_shared_nz_ok (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement)
    (vctx : SepProp) [SepPersistent vctx]
    (vtablePtr : BitVec 64) (dqVptr : Dfrac)
    (sharedOwners weakAfter : BitVec 64) (hzero : sharedOwners ≠ 0#64)
    (onZeroSharedStack onZeroWeakStack : Nat)
    (extraPre afterSharedRes zeroWeakPost : BitVec 64 → SepProp) :
    AbiCallOk onExit (pl.atomAddr std_1_shared_weak_count_release_sharedAtom.id)
      (CodeAtomLoaded std_1_shared_weak_count_release_sharedAtom pl ∗ vctx)
      (sharedWeakCountReleaseSharedSpec vtablePtr dqVptr sharedOwners weakAfter
        onZeroSharedStack onZeroWeakStack extraPre afterSharedRes zeroWeakPost) := by
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) sharedWeakCountReleaseShared_ccTable
  have hLower := sharedWeakCountReleaseShared_lower_l2 (onExit := onExit) pl
    (CodeAtomLoaded std_1_shared_weak_count_release_sharedAtom pl ∗ vctx) envCtx 0
    (sepConj_elim_left _ _)
    (Entails.trans (sepConj_elim_left _ _) (codeAtomLoaded_veneers_noRelocs rfl))
    (by intro _ _ h; exact False.elim h)
    (by intro _ _ h; exact False.elim h)
  let v4Spec : V4CallSpec SepProp :=
    { cc := 0
      pre := fun args =>
        match args with
        | [v0] =>
          match v0 with
          | .int .w64 p => ptsToU64 (p + 8#64) .full sharedOwners
          | _ => ⌜False⌝
        | _ => ⌜False⌝
      post := fun args _ =>
        match args with
        | [v0] =>
          match v0 with
          | .int .w64 p => ptsToU64 (p + 8#64) .full (sharedOwners - 1#64)
          | _ => ⌜False⌝
        | _ => ⌜False⌝ }
  refine abiCallOk_of_v4_noTpidr (v4Spec := v4Spec)
    (by simp [sharedWeakCountReleaseSharedSpec, hzero]) ?_ ?_ hLower ?_
  · intro rb
    dsimp only [sharedWeakCountReleaseSharedSpec, v4Spec]
    simp only [hzero, ↓reduceIte]
    rw [show readCallConvArgs sharedWeakCountReleaseShared_cc rb = [.int .w64 rb.x0] from rfl]
    dsimp only []
    sep_perm
  · intro rb _
    dsimp only [sharedWeakCountReleaseSharedSpec, v4Spec]
    simp only [hzero, ↓reduceIte]
    rw [show readCallConvArgs sharedWeakCountReleaseShared_cc rb = [.int .w64 rb.x0] from rfl]
    exact Entails.refl _
  · intro args ab
    dsimp only [v4Spec]
    rw [show sharedWeakCountReleaseShared_l2.allocas = [] from rfl, allocaRes_nil]
    rcases args with _ | ⟨v0, _ | _⟩
    · exact pure_sepConj_elim_left False.elim
    · rcases v0 with ⟨w0, p⟩ | _ | _ | _ <;> try exact pure_sepConj_elim_left False.elim
      cases w0 <;> try exact pure_sepConj_elim_left False.elim
      refine Entails.trans (by sep_perm :
        ptsToU64 (p + 8#64) .full sharedOwners ∗ emp ⊢
        ptsToU64 (p + 8#64) .full sharedOwners) ?_
      wp_erased_steps
      conv => rhs; arg 8; whnf
      wp_erased_term
      wp_erased_split hBr
      · wp_erased_steps
        conv => rhs; arg 8; whnf
        wp_erased_term
        exact Entails.trans (by sep_perm) (bupd_intro _)
      · exact False.elim (hzero (bne_eq_false_iff_eq.mp hBr))
    · exact pure_sepConj_elim_left False.elim

/-- `std_1_shared_weak_count_release_sharedAtom` satisfies `sharedWeakCountReleaseSharedSpec`,
    lifting virtual-method contracts for `__on_zero_shared` (slot `2`) and
    `__on_zero_shared_weak` (slot `4`). -/
theorem shared_weak_count_release_shared_atom_ok (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement)
    (vctx : SepProp) [SepPersistent vctx]
    (vtablePtr : BitVec 64) (dqVptr : Dfrac) (slots : List (BitVec 64))
    (sharedOwners weakAfter : BitVec 64)
    (onZeroSharedStack onZeroWeakStack : Nat)
    (extraPre afterSharedRes zeroWeakPost : BitVec 64 → SepProp)
    (hvtable : vctx ⊢ CxxVtableAt vtablePtr .discarded slots)
    (hslot2 : 2 < slots.length)
    (hslot4 : 4 < slots.length)
    (honZeroShared : AbiCallOk onExit (slots[2]'hslot2) vctx
      (cxxVoidThisMethodSpec onZeroSharedStack
        (fun p => ptsToU64 p dqVptr vtablePtr ∗ ptsToU64 (p + 8#64) .full (-1#64) ∗ extraPre p)
        (fun p => ptsToU64 p dqVptr vtablePtr ∗ ptsToU64 (p + 16#64) .full weakAfter ∗
          afterSharedRes p)))
    (honZeroWeak : AbiCallOk onExit (slots[4]'hslot4) vctx
      (cxxVoidThisMethodSpec onZeroWeakStack
        (fun p => ptsToU64 p dqVptr vtablePtr ∗ ptsToU64 (p + 16#64) .full 0#64 ∗
          afterSharedRes p)
        zeroWeakPost)) :
    AbiCallOk onExit (pl.atomAddr std_1_shared_weak_count_release_sharedAtom.id)
      (CodeAtomLoaded std_1_shared_weak_count_release_sharedAtom pl ∗ vctx)
      (sharedWeakCountReleaseSharedSpec vtablePtr dqVptr sharedOwners weakAfter
        onZeroSharedStack onZeroWeakStack extraPre afterSharedRes zeroWeakPost) := by
  by_cases hzero : sharedOwners = 0#64
  · subst hzero
    by_cases hweak : weakAfter = 0#64
    · subst hweak
      exact shared_weak_count_release_shared_zero_zero_ok onExit pl vctx vtablePtr dqVptr slots
        onZeroSharedStack onZeroWeakStack extraPre afterSharedRes zeroWeakPost hvtable hslot2 hslot4
        honZeroShared honZeroWeak
    · exact shared_weak_count_release_shared_zero_nz_ok onExit pl vctx vtablePtr dqVptr slots
        weakAfter hweak onZeroSharedStack onZeroWeakStack extraPre afterSharedRes zeroWeakPost
        hvtable hslot2 honZeroShared
  · exact shared_weak_count_release_shared_nz_ok onExit pl vctx vtablePtr dqVptr sharedOwners
      weakAfter hzero onZeroSharedStack onZeroWeakStack extraPre afterSharedRes zeroWeakPost

#derive_fn_specs sym "_ZNSt3__119__shared_weak_count16__release_sharedEv" from shared_weak_count_release_shared_atom_ok as shared_weak_count_release_shared_sym_ok

/-! ## 9. `std::__1::align(size_t alignment, size_t size, void*& ptr, size_t& space)` -/

/-- Pure success predicate of LLVM `libc++`'s `std::__1::align(alignment, size, ptr, space)`:
    `true` iff `size ≤u space` and the alignment advance `aligned - ptr ≤u space - size`. -/
@[expose] def cxxAlignOk (alignment size ptr space : BitVec 64) : Bool :=
  let aligned := (ptr + alignment - 1#64) &&& (0#64 - alignment)
  !(space.ult size) && !((space - size).ult (aligned - ptr))

/-- AAPCS64 contract for `std::__1::align(alignment, size, void*& ptr, size_t& space)`
    (`stackNeed := 0`): returns `aligned` and updates `*(&ptr)` and `*(&space)` when
    `cxxAlignOk` holds, or returns `0#64` leaving `*(&ptr)` and `*(&space)` unchanged. -/
@[expose] def stdAlignSpec (ptr space : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre := fun rb => ptsToU64 rb.x2 .full ptr ∗ ptsToU64 rb.x3 .full space
  post := fun rb rb' =>
    let aligned := (ptr + rb.x0 - 1#64) &&& (0#64 - rb.x0)
    let ok := cxxAlignOk rb.x0 rb.x1 ptr space
    ⌜rb'.x0 = (if ok then aligned else 0#64)⌝ ∗
    ptsToU64 rb.x2 .full (if ok then aligned else ptr) ∗
    ptsToU64 rb.x3 .full (if ok then space - (aligned - ptr) else space)

#derive_abi_frames stdAlignSpec

private abbrev stdAlignV4Spec (ptr space : BitVec 64) : V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    match args with
    | [v0, v1, v2, v3] =>
      match v0, v1, v2, v3 with
      | .int .w64 _, .int .w64 _, .int .w64 pPtr, .int .w64 sPtr =>
        ptsToU64 pPtr .full ptr ∗ ptsToU64 sPtr .full space
      | _, _, _, _ => ⌜False⌝
    | _ => ⌜False⌝
  post := fun args rets =>
    match args with
    | [v0, v1, v2, v3] =>
      match v0, v1, v2, v3 with
      | .int .w64 a, .int .w64 sz, .int .w64 pPtr, .int .w64 sPtr =>
        let aligned := (ptr + a - 1#64) &&& (0#64 - a)
        let ok := cxxAlignOk a sz ptr space
        ⌜rets = [.int .w64 (if ok then aligned else 0#64)]⌝ ∗
        ptsToU64 pPtr .full (if ok then aligned else ptr) ∗
        ptsToU64 sPtr .full (if ok then space - (aligned - ptr) else space)
      | _, _, _, _ => ⌜False⌝
    | _ => ⌜False⌝

private theorem bv64_ule_eq_not_ult (x y : BitVec 64) : x.ule y = !(y.ult x) := by
  by_cases h : x.toNat ≤ y.toNat
  · have h1 : x.ule y = true := BitVec.ule_iff_le.mpr (BitVec.le_def.mpr h)
    have h2 : y.ult x = false := Bool.eq_false_iff.mpr (fun hu => by
      have := BitVec.lt_def.mp (BitVec.ult_iff_lt.mp hu); omega)
    simp [h1, h2]
  · have h1 : x.ule y = false := Bool.eq_false_iff.mpr (fun hu => by
      have := BitVec.le_def.mp (BitVec.ule_iff_le.mp hu); omega)
    have h2 : y.ult x = true := BitVec.ult_iff_lt.mpr (BitVec.lt_def.mpr (by omega))
    simp [h1, h2]

/-- `std_1_alignAtom` satisfies `stdAlignSpec`. -/
theorem std_align_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ptr space : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr std_1_alignAtom.id)
      (CodeAtomLoaded std_1_alignAtom pl)
      (stdAlignSpec ptr space) := by
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) stdAlign_ccTable
  have hLower := stdAlign_lowerSound onExit pl
    (CodeAtomLoaded std_1_alignAtom pl) envCtx
    (Entails.refl _) (codeAtomLoaded_veneers_noRelocs rfl)
  refine abiCallOk_of_v4_noTpidr (v4Spec := stdAlignV4Spec ptr space)
    (Nat.le_refl 0) ?_ ?_ hLower ?_
  · intro rb
    dsimp only [stdAlignSpec, stdAlignV4Spec]
    rw [show readCallConvArgs stdAlign_cc rb =
      [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3] from rfl]
    exact Entails.refl _
  · intro rb rb'
    dsimp only [stdAlignSpec, stdAlignV4Spec]
    rw [show readCallConvArgs stdAlign_cc rb =
          [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3] from rfl,
        show readCallConvRets stdAlign_cc rb' = [.int .w64 rb'.x0] from rfl]
    refine pure_sepConj_elim_left fun hret => ?_
    have hx0 : rb'.x0 = (if cxxAlignOk rb.x0 rb.x1 ptr space
        then (ptr + rb.x0 - 1#64) &&& (0#64 - rb.x0) else 0#64) := by
      injection hret with h1; injection h1
    exact pure_sepConj_intro_left hx0 (Entails.refl _)
  · intro args ab
    dsimp only [stdAlignV4Spec]
    rw [show stdAlign_l2.allocas = [] from rfl, allocaRes_nil]
    rcases args with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩
    · exact pure_sepConj_elim_left False.elim
    · exact pure_sepConj_elim_left False.elim
    · exact pure_sepConj_elim_left False.elim
    · exact pure_sepConj_elim_left False.elim
    · rcases v0 with ⟨w0, a⟩ | _ | _ | _ <;> try exact pure_sepConj_elim_left False.elim
      cases w0 <;> try exact pure_sepConj_elim_left False.elim
      rcases v1 with ⟨w1, sz⟩ | _ | _ | _ <;> try exact pure_sepConj_elim_left False.elim
      cases w1 <;> try exact pure_sepConj_elim_left False.elim
      rcases v2 with ⟨w2, pPtr⟩ | _ | _ | _ <;> try exact pure_sepConj_elim_left False.elim
      cases w2 <;> try exact pure_sepConj_elim_left False.elim
      rcases v3 with ⟨w3, sPtr⟩ | _ | _ | _ <;> try exact pure_sepConj_elim_left False.elim
      cases w3 <;> try exact pure_sepConj_elim_left False.elim
      refine Entails.trans (by sep_perm :
        (ptsToU64 pPtr .full ptr ∗ ptsToU64 sPtr .full space) ∗ emp ⊢
        ptsToU64 pPtr .full ptr ∗ ptsToU64 sPtr .full space) ?_
      let aligned : BitVec 64 := (ptr + a - 1#64) &&& (0#64 - a)
      wp_erased_steps
      conv => rhs; arg 8; whnf
      wp_erased_term
      wp_erased_split hGe
      · have hGe' : space.ult sz = false := by
          have h : (!space.ult sz) = true := by
            simpa [L2.cmpPredInvert, bv64_ule_eq_not_ult] using hGe
          cases hb : space.ult sz <;> simp_all
        wp_erased_steps
        conv => rhs; arg 8; whnf
        wp_erased_term
        wp_erased_split hLe
        · have hLe' : (space - sz).ult (aligned - ptr) = false := by
            have h : (!(space - sz).ult (aligned - ptr)) = true := by
              simpa [L2.cmpPredInvert, aligned, bv64_ule_eq_not_ult] using hLe
            cases hb : (space - sz).ult (aligned - ptr) <;> simp_all
          have hok : cxxAlignOk a sz ptr space = true := by
            dsimp only [cxxAlignOk]
            rw [hGe', hLe']; rfl
          wp_erased_steps
          conv => rhs; arg 8; whnf
          wp_erased_term
          refine Entails.trans ?_ (bupd_intro _)
          refine Entails.trans (by sep_perm) (sepConj_mono_right emp ?_)
          simp only [hok, ↓reduceIte]
          exact pure_sepConj_intro_left trivial (by sep_perm)
        · have hGt' : (space - sz).ult (aligned - ptr) = true := by
            have h : (!(space - sz).ult (aligned - ptr)) = false := by
              simpa [L2.cmpPredInvert, aligned, bv64_ule_eq_not_ult] using hLe
            cases hb : (space - sz).ult (aligned - ptr) <;> simp_all
          have hok : cxxAlignOk a sz ptr space = false := by
            dsimp only [cxxAlignOk]
            rw [hGe', hGt']; rfl
          wp_erased_steps
          conv => rhs; arg 8; whnf
          wp_erased_term
          refine Entails.trans ?_ (bupd_intro _)
          refine Entails.trans (by sep_perm) (sepConj_mono_right emp ?_)
          simp only [hok, Bool.false_eq_true, ↓reduceIte]
          exact pure_sepConj_intro_left rfl (by sep_perm)
      · have hLt' : space.ult sz = true := by
          have h : (!space.ult sz) = false := by
            simpa [L2.cmpPredInvert, bv64_ule_eq_not_ult] using hGe
          cases hb : space.ult sz <;> simp_all
        have hok : cxxAlignOk a sz ptr space = false := by
          dsimp only [cxxAlignOk]
          rw [hLt']; rfl
        wp_erased_steps
        conv => rhs; arg 8; whnf
        wp_erased_term
        refine Entails.trans ?_ (bupd_intro _)
        refine Entails.trans (by sep_perm) (sepConj_mono_right emp ?_)
        simp only [hok, Bool.false_eq_true, ↓reduceIte]
        exact pure_sepConj_intro_left rfl (by sep_perm)
    · exact pure_sepConj_elim_left False.elim

#derive_fn_specs sym "_ZNSt3__15alignEmmRPvRm" from std_align_atom_ok as std_align_sym_ok

/-! ## `CxxSharedWeakCountAt` Convenience Lifting Lemmas -/

/-- Lift `__shared_weak_count::__add_shared()` over a full `CxxSharedWeakCountAt` control block. -/
theorem shared_weak_count_add_shared_ctrl_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (vtablePtr : BitVec 64) (slots : List (BitVec 64))
    (sharedOwners weakOwners : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr std_1_shared_weak_count_add_sharedAtom.id)
      (CodeAtomLoaded std_1_shared_weak_count_add_sharedAtom pl)
      { stackNeed := 0
        pre := fun rb => CxxSharedWeakCountAt rb.x0 vtablePtr slots sharedOwners weakOwners
        post := fun rb _ =>
          CxxSharedWeakCountAt rb.x0 vtablePtr slots (sharedOwners + 1#64) weakOwners } := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  let F : SepProp :=
    ⌜rb.x0 ≠ 0#64 ∧ rb.x0.toNat % 8 = 0 ∧ rb.x0.toNat + 24 ≤ 2 ^ 64⌝ ∗
    ptsToU64 rb.x0 .full vtablePtr ∗
    ptsToU64 (rb.x0 + 16#64) .full weakOwners ∗
    CxxVtableAt vtablePtr .discarded slots
  have h := Reaches.frame F
    ((AbiCallOk.def_iff.mp (shared_weak_count_add_shared_atom_ok onExit pl sharedOwners))
      rb cap hsp hcap)
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ h)
  · dsimp only [CxxSharedWeakCountAt, sharedCountAddSharedSpec, F]; sep_perm
  · intro pc'
    refine Entails.trans (by sep_perm :
      (⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor .sysv rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp cap ∗ (sharedCountAddSharedSpec sharedOwners).post rb rb') ∗ F ⊢
      ⌜pc' = rb.x30⌝ ∗ (∃ₛ rb', ⌜CalleeSavedPreservedFor .sysv rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp cap ∗ (sharedCountAddSharedSpec sharedOwners).post rb rb') ∗ F) ?_
    refine sepConj_mono_right _ ?_
    refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) (sepExists_mono fun rb' => ?_)
    dsimp only [CxxSharedWeakCountAt, sharedCountAddSharedSpec, F]; sep_perm

/-- Lift `__shared_weak_count::__add_weak()` over a full `CxxSharedWeakCountAt` control block. -/
theorem shared_weak_count_add_weak_ctrl_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (vtablePtr : BitVec 64) (slots : List (BitVec 64))
    (sharedOwners weakOwners : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr std_1_shared_weak_count_add_weakAtom.id)
      (CodeAtomLoaded std_1_shared_weak_count_add_weakAtom pl)
      { stackNeed := 0
        pre := fun rb => CxxSharedWeakCountAt rb.x0 vtablePtr slots sharedOwners weakOwners
        post := fun rb _ =>
          CxxSharedWeakCountAt rb.x0 vtablePtr slots sharedOwners (weakOwners + 1#64) } := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  let F : SepProp :=
    ⌜rb.x0 ≠ 0#64 ∧ rb.x0.toNat % 8 = 0 ∧ rb.x0.toNat + 24 ≤ 2 ^ 64⌝ ∗
    ptsToU64 rb.x0 .full vtablePtr ∗
    ptsToU64 (rb.x0 + 8#64) .full sharedOwners ∗
    CxxVtableAt vtablePtr .discarded slots
  have h := Reaches.frame F
    ((AbiCallOk.def_iff.mp (shared_weak_count_add_weak_atom_ok onExit pl weakOwners))
      rb cap hsp hcap)
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ h)
  · dsimp only [CxxSharedWeakCountAt, sharedWeakCountAddWeakSpec, F]; sep_perm
  · intro pc'
    refine Entails.trans (by sep_perm :
      (⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor .sysv rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp cap ∗ (sharedWeakCountAddWeakSpec weakOwners).post rb rb') ∗ F ⊢
      ⌜pc' = rb.x30⌝ ∗ (∃ₛ rb', ⌜CalleeSavedPreservedFor .sysv rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp cap ∗ (sharedWeakCountAddWeakSpec weakOwners).post rb rb') ∗ F) ?_
    refine sepConj_mono_right _ ?_
    refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) (sepExists_mono fun rb' => ?_)
    dsimp only [CxxSharedWeakCountAt, sharedWeakCountAddWeakSpec, F]; sep_perm

end VerifiedLibraries.Libcxx

end

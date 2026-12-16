/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
import ProofLib.Pure.Bytes

/-!
# `core::io::error::os_functions::set_functions_inner`, `StringError` Trait Methods, & OS-Error Formatter (`VerifiedLibraries.RustStd.Proofs.Io.ErrorOsFunctions`)

Placement-generic `AtomSep` specifications for:
1. `core::io::error::os_functions::set_functions::set_functions_inner`
2. `StringError::{description, cause, provide, type_id}`
3. `std::io::Error::from_raw_os_error::FUNCTIONS::{closure}::call_once`
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

private theorem uninit_of_ptsTo_eof {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {bs : List (BitVec 8)} {n : Nat} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsTo addr .full bs ∗ R) (hlen : bs.length = n)
    (h : Reaches onExit pc (ptsToUninit addr n ∗ R) post) : Reaches onExit pc P post := by
  subst hlen
  exact Reaches.bupd_left (Entails.trans hperm
    (Entails.trans (sepConj_mono (ptsTo_uninit_of_full addr bs) Entails.rfl) (bupd_frame_r _ _))) h

public section

/-! ## 1. `core::io::error::os_functions::set_functions::set_functions_inner` -/

abbrev setOsFunctionsSym : String :=
  "_RNvNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions13set_functions19set_functions_inner"

/-- `set_functions_inner(fnPtr)` writes `x0` into `*GOT[OS_FUNCTIONS]`. -/
@[expose] def setOsFunctionsSpec (gotAddr osFnAddr oldVal : BitVec 64) (dqGot : Dfrac) : AbiSpec where
  stackNeed := 0
  pre := fun _ =>
    ptsToU64 gotAddr dqGot osFnAddr ∗
    ptsToU64 osFnAddr .full oldVal
  post := fun rb _ =>
    ptsToU64 gotAddr dqGot osFnAddr ∗
    ptsToU64 osFnAddr .full rb.x0

#derive_abi_frames setOsFunctionsSpec

@[fn_spec "_RNvNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions13set_functions19set_functions_inner"]
theorem set_os_functions_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (oldVal : BitVec 64) :
    AbiCallOk onExit
      (pl.atomAddr rNvNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions13set_functions19set_functions_innerAtom.id)
      (CodeAtomLoaded rNvNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions13set_functions19set_functions_innerAtom pl ∗
        GotSlotFrozen pl (.sym "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS" false))
      (setOsFunctionsSpec
        (pl.gotSlot (.sym "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS" false))
        (pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS")
        oldVal .discarded) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [setOsFunctionsSpec]
  sym_steps
  sym_ret!

theorem set_os_functions_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (oldVal : BitVec 64)
    (hsym : pl.symAddr setOsFunctionsSym =
      pl.atomAddr rNvNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions13set_functions19set_functions_innerAtom.id) :
    AbiCallOk onExit
      (pl.symAddr setOsFunctionsSym)
      (CodeAtomLoaded rNvNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions13set_functions19set_functions_innerAtom pl ∗
        GotSlotFrozen pl (.sym "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS" false))
      (setOsFunctionsSpec
        (pl.gotSlot (.sym "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS" false))
        (pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS")
        oldVal .discarded) := by
  rw [hsym]; exact set_os_functions_atom_ok onExit pl oldVal

/-! ## 2. `StringError` Trait Methods (`description`, `cause`, `provide`, `type_id`) -/

/-- `StringError::description` returns the static 40-byte description slice. -/
@[expose] def stringErrorDescSpec (descAddr : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun _ rb' => ⌜rb'.x0 = descAddr ∧ rb'.x1 = 40#64⌝

#derive_abi_frames stringErrorDescSpec

@[fn_spec "_RNvYNtNvXsf_NtNtCshlmZ2E5RoO1_5alloc5boxed7convertINtBc_3BoxDNtNtCs2kXltWtc1W_4core5error5ErrorNtNtB11_6marker4SendNtB1x_4SyncEL_EINtNtB11_7convert4FromNtNtBe_6string6StringE4from11StringErrorBX_11descriptionCsiKaSbYLw9fL_3std"]
theorem string_error_description_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit
      (pl.atomAddr rNvYNtNvXsf_NtNtCshlmZ2E5RoO1_5alloc5boxed7convertINtBc_3BoxDNtNtCs2kXltWtc1W_4core5error5ErrorNtNtB11_6marker4SendNtB1x_4SyncEL_EINtNtB11_7convert4FromNtNtBe_6string6StringE4from11StringErrorBX_11descriptionCsiKaSbYLw9fL_3stdAtom.id)
      (CodeAtomLoaded rNvYNtNvXsf_NtNtCshlmZ2E5RoO1_5alloc5boxed7convertINtBc_3BoxDNtNtCs2kXltWtc1W_4core5error5ErrorNtNtB11_6marker4SendNtB1x_4SyncEL_EINtNtB11_7convert4FromNtNtBe_6string6StringE4from11StringErrorBX_11descriptionCsiKaSbYLw9fL_3stdAtom pl)
      (stringErrorDescSpec (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_862AtomId)) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [stringErrorDescSpec]
  sym_steps
  sym_ret!

/-- `StringError::cause` returns `None` (`x0 = 0`). -/
@[expose] def stringErrorCauseSpec : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun _ rb' => ⌜rb'.x0 = 0#64⌝

#derive_abi_frames stringErrorCauseSpec

@[fn_spec "_RNvYNtNvXsf_NtNtCshlmZ2E5RoO1_5alloc5boxed7convertINtBc_3BoxDNtNtCs2kXltWtc1W_4core5error5ErrorNtNtB11_6marker4SendNtB1x_4SyncEL_EINtNtB11_7convert4FromNtNtBe_6string6StringE4from11StringErrorBX_5causeCsiKaSbYLw9fL_3std"]
theorem string_error_cause_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit
      (pl.atomAddr rNvYNtNvXsf_NtNtCshlmZ2E5RoO1_5alloc5boxed7convertINtBc_3BoxDNtNtCs2kXltWtc1W_4core5error5ErrorNtNtB11_6marker4SendNtB1x_4SyncEL_EINtNtB11_7convert4FromNtNtBe_6string6StringE4from11StringErrorBX_5causeCsiKaSbYLw9fL_3stdAtom.id)
      (CodeAtomLoaded rNvYNtNvXsf_NtNtCshlmZ2E5RoO1_5alloc5boxed7convertINtBc_3BoxDNtNtCs2kXltWtc1W_4core5error5ErrorNtNtB11_6marker4SendNtB1x_4SyncEL_EINtNtB11_7convert4FromNtNtBe_6string6StringE4from11StringErrorBX_5causeCsiKaSbYLw9fL_3stdAtom pl)
      stringErrorCauseSpec := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [stringErrorCauseSpec]
  sym_steps
  sym_ret!

/-- `StringError::provide` is a 1-instruction no-op (`ret`). -/
@[expose] def stringErrorProvideSpec : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun _ _ => emp

#derive_abi_frames stringErrorProvideSpec

@[fn_spec "_RNvYNtNvXsf_NtNtCshlmZ2E5RoO1_5alloc5boxed7convertINtBc_3BoxDNtNtCs2kXltWtc1W_4core5error5ErrorNtNtB11_6marker4SendNtB1x_4SyncEL_EINtNtB11_7convert4FromNtNtBe_6string6StringE4from11StringErrorBX_7provideCsiKaSbYLw9fL_3std"]
theorem string_error_provide_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit
      (pl.atomAddr rNvYNtNvXsf_NtNtCshlmZ2E5RoO1_5alloc5boxed7convertINtBc_3BoxDNtNtCs2kXltWtc1W_4core5error5ErrorNtNtB11_6marker4SendNtB1x_4SyncEL_EINtNtB11_7convert4FromNtNtBe_6string6StringE4from11StringErrorBX_7provideCsiKaSbYLw9fL_3stdAtom.id)
      (CodeAtomLoaded rNvYNtNvXsf_NtNtCshlmZ2E5RoO1_5alloc5boxed7convertINtBc_3BoxDNtNtCs2kXltWtc1W_4core5error5ErrorNtNtB11_6marker4SendNtB1x_4SyncEL_EINtNtB11_7convert4FromNtNtBe_6string6StringE4from11StringErrorBX_7provideCsiKaSbYLw9fL_3stdAtom pl)
      stringErrorProvideSpec := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [stringErrorProvideSpec]
  sym_steps
  sym_ret!

/-- `StringError::type_id` writes the 16-byte `TypeId` constant (`std_io_error_cst16_off150Atom`) to `[x8]`. -/
@[expose] def stringErrorTypeIdSpec (typeIdBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb => ptsToUninit rb.x8 16
  post := fun rb _ => ptsTo rb.x8 .full typeIdBytes

#derive_abi_frames stringErrorTypeIdSpec

@[fn_spec "_RNvYNtNvXsf_NtNtCshlmZ2E5RoO1_5alloc5boxed7convertINtBc_3BoxDNtNtCs2kXltWtc1W_4core5error5ErrorNtNtB11_6marker4SendNtB1x_4SyncEL_EINtNtB11_7convert4FromNtNtBe_6string6StringE4from11StringErrorBX_7type_idCsiKaSbYLw9fL_3std"]
theorem string_error_type_id_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit
      (pl.atomAddr rNvYNtNvXsf_NtNtCshlmZ2E5RoO1_5alloc5boxed7convertINtBc_3BoxDNtNtCs2kXltWtc1W_4core5error5ErrorNtNtB11_6marker4SendNtB1x_4SyncEL_EINtNtB11_7convert4FromNtNtBe_6string6StringE4from11StringErrorBX_7type_idCsiKaSbYLw9fL_3stdAtom.id)
      (CodeAtomLoaded rNvYNtNvXsf_NtNtCshlmZ2E5RoO1_5alloc5boxed7convertINtBc_3BoxDNtNtCs2kXltWtc1W_4core5error5ErrorNtNtB11_6marker4SendNtB1x_4SyncEL_EINtNtB11_7convert4FromNtNtBe_6string6StringE4from11StringErrorBX_7type_idCsiKaSbYLw9fL_3stdAtom pl ∗
        RODataAtomLoaded std_io_error_cst16_off150Atom pl)
      (stringErrorTypeIdSpec std_io_error_cst16_off150Atom.bytes) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [stringErrorTypeIdSpec]
  sym_steps
  sym_ret!

/-! ## 3. `std::io::Error::from_raw_os_error::FUNCTIONS::{closure}::call_once` -/

abbrev osErrFmtCallOnceSym : String :=
  "_RNvYNCNvNvMNtNtCsiKaSbYLw9fL_3std2io5errorNtNtNtCs2kXltWtc1W_4core2io5error5Error17from_raw_os_error9FUNCTIONS0INtNtNtBK_3ops8function6FnOnceTlQNtNtBK_3fmt9FormatterEE9call_onceBd_"

abbrev osErrFmtCallOnceAtom : CodeAtom :=
  rNvYNCNvNvMNtNtCsiKaSbYLw9fL_3std2io5errorNtNtNtCs2kXltWtc1W_4core2io5error5Error17from_raw_os_error9FUNCTIONS0INtNtNtBK_3ops8function6FnOnceTlQNtNtBK_3fmt9FormatterEE9call_onceBdAtom

@[expose] def osErrFmtCallOnceCode (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded osErrFmtCallOnceAtom pl

instance instSepPersistentOsErrFmtCallOnceCode (pl : LinkPlacement) :
    SepPersistent (osErrFmtCallOnceCode pl) := by
  unfold osErrFmtCallOnceCode; infer_instance

@[expose] def osErrFmtCallOncePlacementOk (pl : LinkPlacement) : Prop :=
  pl.symAddr osErrFmtCallOnceSym = pl.atomAddr osErrFmtCallOnceAtom.id ∧
  pl.veneerAt osErrFmtCallOnceAtom.id 0x30 = none ∧
  pl.veneerAt osErrFmtCallOnceAtom.id 0x3c = none ∧
  pl.veneerAt osErrFmtCallOnceAtom.id 0x4c = none ∧
  pl.veneerAt osErrFmtCallOnceAtom.id 0x58 = none ∧
  pl.veneerAt osErrFmtCallOnceAtom.id 0x68 = none ∧
  pl.veneerAt osErrFmtCallOnceAtom.id 0x80 = none

/-- `from_raw_os_error::FUNCTIONS::{closure}::call_once(errno, fmtPtr)`:
    formats OS error `errno` via `__xpg_strerror_r` into a 128-byte stack buffer, measures
    its `strlen`, converts via `String::from_utf8_lossy` + `String::from(Cow)`, writes to
    `fmtPtr`, deallocates the owned `String` if `cap ≠ 0`, and returns the `fmt::Result` tag. -/
@[expose] def osErrFmtCallOnceSpec (innerStack : Nat)
    (errno : BitVec 32) (fmtPtr retTag : BitVec 64)
    (preState postState : SepProp) : AbiSpec where
  stackNeed := 224 + innerStack
  pre := fun rb =>
    ⌜rb.x0.truncate 32 = errno ∧ rb.x1 = fmtPtr⌝ ∗ preState
  post := fun _ rb' =>
    ⌜rb'.x0.truncate 32 = retTag.truncate 32⌝ ∗ postState

#derive_abi_frames osErrFmtCallOnceSpec

@[fn_spec "_RNvYNCNvNvMNtNtCsiKaSbYLw9fL_3std2io5errorNtNtNtCs2kXltWtc1W_4core2io5error5Error17from_raw_os_error9FUNCTIONS0INtNtNtBK_3ops8function6FnOnceTlQNtNtBK_3fmt9FormatterEE9call_onceBd_"]
theorem os_err_fmt_call_once_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (innerStack : Nat) (errno : BitVec 32)
    (fmtPtr strLen strCap strPtr strOwnedLen retTag : BitVec 64)
    (preState mid1 mid2 mid3 mid4 mid5 postState : SepProp)
    (hpl : osErrFmtCallOncePlacementOk pl)
    (hcode : ctx ⊢ osErrFmtCallOnceCode pl)
    (hstrerror : ∀ (bufPtr : BitVec 64),
      AbiCallOk onExit (pl.symAddr "__xpg_strerror_r") ctx
        { stackNeed := innerStack
          pre := fun rb =>
            ⌜rb.x0.truncate 32 = errno ∧ rb.x1 = bufPtr ∧ rb.x2 = 128#64⌝ ∗
            ptsTo bufPtr .full (List.replicate 128 0#8) ∗ preState
          post := fun _ rb' =>
            ⌜rb'.x0.truncate 32 = 0#32⌝ ∗ mid1 })
    (hstrlen : ∀ (bufPtr : BitVec 64),
      AbiCallOk onExit (pl.symAddr "strlen") ctx
        { stackNeed := innerStack
          pre := fun rb => ⌜rb.x0 = bufPtr⌝ ∗ mid1
          post := fun _ rb' => ⌜rb'.x0 = strLen⌝ ∗ mid2 })
    (hlossy : ∀ (bufPtr cowPtr : BitVec 64),
      AbiCallOk onExit (pl.symAddr "_RNvMNtCshlmZ2E5RoO1_5alloc6stringNtB2_6String15from_utf8_lossy") ctx
        { stackNeed := innerStack
          pre := fun rb => ⌜rb.x8 = cowPtr ∧ rb.x0 = bufPtr ∧ rb.x1 = strLen⌝ ∗
            ptsToUninit cowPtr 24 ∗ mid2
          post := fun _ _ => mid3 })
    (hfrom : ∀ (cowPtr strOutPtr : BitVec 64),
      AbiCallOk onExit (pl.symAddr "_RNvXsP_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringINtNtCs2kXltWtc1W_4core7convert4FromINtNtB7_6borrow3CoweEE4from") ctx
        { stackNeed := innerStack
          pre := fun rb => ⌜rb.x8 = strOutPtr ∧ rb.x0 = cowPtr⌝ ∗
            ptsToUninit strOutPtr 24 ∗ mid3
          post := fun _ _ =>
            ptsToU64 strOutPtr .full strCap ∗
            ptsTo (strOutPtr + 8#64) .full (leBytes64 strPtr ++ leBytes64 strOwnedLen) ∗
            ptsToUninit cowPtr 24 ∗ ptsToUninit (strOutPtr + 24#64) 128 ∗ mid4 })
    (hwrite : AbiCallOk onExit (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_str") ctx
      { stackNeed := innerStack
        pre := fun rb => ⌜rb.x0 = fmtPtr ∧ rb.x1 = strPtr ∧ rb.x2 = strOwnedLen⌝ ∗ mid4
        post := fun _ rb' => ⌜rb'.x0 = retTag⌝ ∗ mid5 })
    (hdealloc : strCap ≠ 0#64 →
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc") ctx
        { stackNeed := innerStack
          pre := fun rb => ⌜rb.x0 = strPtr ∧ rb.x1 = strCap ∧ rb.x2 = 1#64⌝ ∗ mid5
          post := fun _ _ => postState })
    (hdealloc0 : strCap = 0#64 → mid5 ⊢ postState) :
    AbiCallOk onExit (pl.symAddr osErrFmtCallOnceSym) ctx
      (osErrFmtCallOnceSpec innerStack errno fmtPtr retTag preState postState) := by
  obtain ⟨hsym, hven30, hven3c, hven4c, hven58, hven68, hven80⟩ := hpl
  unfold osErrFmtCallOnceCode at hcode
  rw [hsym]
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [osErrFmtCallOnceSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0.truncate 32 = errno ∧ rb0.x1 = fmtPtr⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (224 + innerStack) ∗ preState))
    (by sep_perm) (Reaches.pure_left fun ⟨herr, hfmt⟩ => ?_)
  sym_stack_alloc 224
  sym_steps
  -- Merge the four 32-byte zeroed chunks `[sp+0x20..sp+0xa0)` into a single 128-byte buffer.
  have hq32 : leBytes128 0#128 ++ leBytes128 0#128 = List.replicate 32 0#8 := by decide
  have hrep128 :
      ptsTo (rb0.sp - 224#64 + 32#64) .full (List.replicate 32 0#8) ∗
      ptsTo (rb0.sp - 224#64 + 64#64) .full (List.replicate 32 0#8) ∗
      ptsTo (rb0.sp - 224#64 + 64#64 + 32#64) .full (List.replicate 32 0#8) ∗
      ptsTo (rb0.sp - 224#64 + 64#64 + 32#64 + 32#64) .full (List.replicate 32 0#8) ⊢
      ptsTo (rb0.sp - 224#64 + 32#64) .full (List.replicate 128 0#8) := by
    have h64 : rb0.sp - 224#64 + 32#64 + 32#64 = rb0.sp - 224#64 + 64#64 := by bv_omega
    have h96 : rb0.sp - 224#64 + 32#64 + 64#64 = rb0.sp - 224#64 + 64#64 + 32#64 := by bv_omega
    have h128 : rb0.sp - 224#64 + 32#64 + 96#64 = rb0.sp - 224#64 + 64#64 + 32#64 + 32#64 := by bv_omega
    have p1 := ptsTo_append (addr := rb0.sp - 224#64 + 32#64) (dq := .full)
      (bs1 := List.replicate 32 0#8) (bs2 := List.replicate 32 0#8) (by simp)
    have p2 := ptsTo_append (addr := rb0.sp - 224#64 + 32#64) (dq := .full)
      (bs1 := List.replicate 64 0#8) (bs2 := List.replicate 32 0#8) (by simp)
    have p3 := ptsTo_append (addr := rb0.sp - 224#64 + 32#64) (dq := .full)
      (bs1 := List.replicate 96 0#8) (bs2 := List.replicate 32 0#8) (by simp)
    have r64 : List.replicate 32 (0#8) ++ List.replicate 32 (0#8) = List.replicate 64 0#8 := by decide
    have r96 : List.replicate 64 (0#8) ++ List.replicate 32 (0#8) = List.replicate 96 0#8 := by decide
    have r128 : List.replicate 96 (0#8) ++ List.replicate 32 (0#8) = List.replicate 128 0#8 := by decide
    simp only [r64, List.length_replicate] at p1
    simp only [r96, List.length_replicate] at p2
    simp only [r128, List.length_replicate] at p3
    rw [h64] at p1; rw [h96] at p2; rw [h128] at p3
    rw [p3, p2, p1]; sep_perm
  simp only [hq32]
  refine Reaches.mono_pre
    (P' := ptsTo (rb0.sp - 224#64 + 32#64) .full (List.replicate 128 0#8) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono hrep128 Entails.rfl)) ?_
  have hse := hstrerror (rb0.sp - 224#64 + 32#64)
  sym_call (hse)
  apply Reaches.assert_pure (φ := rb_ret.x0.truncate 32 = 0#32) (by sep_frame); intro hserr
  have hbit : rb_ret.x0.getLsbD 31 = false := by
    have h32 := congrArg (fun v : BitVec 32 => v.getLsbD 31) hserr
    simpa [BitVec.getLsbD_setWidth] using h32
  sym_branch htbnz
  sym_steps
  have hsl := hstrlen (rb0.sp - 224#64 + 32#64)
  sym_call (hsl)
  apply Reaches.assert_pure (φ := rb_ret.x0 = strLen) (by sep_frame); intro hslen
  rw [hslen]
  sym_steps
  have hcow_addr : rb0.sp - 224#64 + 192#64 - 24#64 = rb0.sp - 224#64 + 168#64 := by bv_omega
  have hsp160 : rb0.sp - 224#64 + 64#64 + 32#64 + 32#64 + 32#64 = rb0.sp - 224#64 + 160#64 := by bv_omega
  have hsp168 : rb0.sp - 224#64 + 160#64 + 8#64 = rb0.sp - 224#64 + 168#64 := by bv_omega
  have hsplit_cow : ptsToUninit (rb0.sp - 224#64 + 160#64) 32 =
      ptsToUninit (rb0.sp - 224#64 + 160#64) 8 ∗ ptsToUninit (rb0.sp - 224#64 + 168#64) 24 := by
    rw [← hsp168]; exact ptsToUninit_split (rb0.sp - 224#64 + 160#64) 8 24 (by omega)
  have hsplit_str : ptsToUninit (rb0.sp - 224#64) 32 =
      ptsToUninit (rb0.sp - 224#64) 8 ∗ ptsToUninit (rb0.sp - 224#64 + 8#64) 24 :=
    ptsToUninit_split (rb0.sp - 224#64) 8 24 (by omega)
  rw [hcow_addr, hsp160, hsplit_cow, hsplit_str]
  have hlo := hlossy (rb0.sp - 224#64 + 32#64) (rb0.sp - 224#64 + 168#64)
  sym_call (hlo)
  sym_steps
  rw [hcow_addr]
  have hfr := hfrom (rb0.sp - 224#64 + 168#64) (rb0.sp - 224#64 + 8#64)
  sym_call (hfr)
  sym_steps
  rw [hfmt]
  sym_call (hwrite)
  apply Reaches.assert_pure (φ := rb_ret.x0 = retTag) (by sep_frame); intro hwret
  rw [hwret]
  sym_steps
  have hmerge_stack :
      ptsToUninit (rb0.sp - 224#64) 8 ∗
      ptsToUninit (rb0.sp - 224#64 + 8#64) 8 ∗
      ptsToUninit (rb0.sp - 224#64 + 8#64 + 8#64) 16 ∗
      ptsToUninit (rb0.sp - 224#64 + 8#64 + 24#64) 128 ∗
      ptsToUninit (rb0.sp - 224#64 + 160#64) 8 ∗
      ptsToUninit (rb0.sp - 224#64 + 168#64) 24 ⊢
      ptsToUninit (rb0.sp - 224#64) 192 := by
    have m1 := (ptsToUninit_split (rb0.sp - 224#64) 8 8 (by omega)).symm
    have m2 : ptsToUninit (rb0.sp - 224#64) 16 ∗ ptsToUninit (rb0.sp - 224#64 + 8#64 + 8#64) 16 =
        ptsToUninit (rb0.sp - 224#64) 32 := by
      have ha : rb0.sp - 224#64 + 8#64 + 8#64 = rb0.sp - 224#64 + 16#64 := by bv_omega
      rw [ha]; exact (ptsToUninit_split (rb0.sp - 224#64) 16 16 (by omega)).symm
    have m3 : ptsToUninit (rb0.sp - 224#64) 32 ∗ ptsToUninit (rb0.sp - 224#64 + 8#64 + 24#64) 128 =
        ptsToUninit (rb0.sp - 224#64) 160 := by
      have ha : rb0.sp - 224#64 + 8#64 + 24#64 = rb0.sp - 224#64 + 32#64 := by bv_omega
      rw [ha]; exact (ptsToUninit_split (rb0.sp - 224#64) 32 128 (by omega)).symm
    have m4 := (ptsToUninit_split (rb0.sp - 224#64) 160 8 (by omega)).symm
    have m5 := (ptsToUninit_split (rb0.sp - 224#64) 168 24 (by omega)).symm
    rw [← m5, ← m4, ← m3, ← m2, ← m1]; sep_perm
  sym_branch hcbz
  · sym_steps
    have hm := hdealloc0 (beq_iff_eq.mp hcbz)
    refine Reaches.mono_pre (Entails.trans (by sep_perm) (sepConj_mono hm Entails.rfl)) ?_
    refine uninit_of_ptsTo_eof (addr := rb0.sp - 224#64 + 8#64) (bs := leBytes64 strCap) (n := 8)
      (by simp only [ptsToU64]; sep_perm) (by simp [leBytes64]) ?_
    refine uninit_of_ptsTo_eof (addr := rb0.sp - 224#64 + 8#64 + 8#64)
      (bs := leBytes64 strPtr ++ leBytes64 strOwnedLen) (n := 16)
      (by sep_perm) (by simp [leBytes64]) ?_
    refine Reaches.mono_pre (P' := ptsToUninit (rb0.sp - 224#64) 192 ∗ _)
      (Entails.trans (by sep_perm) (sepConj_mono hmerge_stack Entails.rfl)) ?_
    sym_stack_free
    sym_ret!
  · have hcap_ne : strCap ≠ 0#64 := by simpa using hcbz
    sym_steps
    have hd := hdealloc hcap_ne
    sym_call (hd)
    sym_steps
    refine uninit_of_ptsTo_eof (addr := rb0.sp - 224#64 + 8#64) (bs := leBytes64 strCap) (n := 8)
      (by simp only [ptsToU64]; sep_perm) (by simp [leBytes64]) ?_
    refine uninit_of_ptsTo_eof (addr := rb0.sp - 224#64 + 8#64 + 8#64)
      (bs := leBytes64 strPtr ++ leBytes64 strOwnedLen) (n := 16)
      (by sep_perm) (by simp [leBytes64]) ?_
    refine Reaches.mono_pre (P' := ptsToUninit (rb0.sp - 224#64) 192 ∗ _)
      (Entails.trans (by sep_perm) (sepConj_mono hmerge_stack Entails.rfl)) ?_
    sym_stack_free
    sym_ret!

end

end VerifiedLibraries.RustStd

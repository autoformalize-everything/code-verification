/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Env.GetenvClosure

/-!
# `run_with_cstr_allocating<Option<OsString>>` (`VerifiedLibraries.RustStd.Proofs.Env.GetenvCstr`)

Placement-generic `AtomSep` specification and proof for the slow-path allocating helper
`std::sys::helpers::small_c_string::run_with_cstr_allocating<Option<OsString>>` (`176 B`,
`Ok(CString)` path) invoked by `std::sys::env::unix::getenv` for keys exceeding the stack buffer.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-! ## `run_with_cstr_allocating<Option<OsString>>` (`176 B`) -/

public section

abbrev runWithCstrEnvSym : String :=
  "_RINvNtNtNtCsiKaSbYLw9fL_3std3sys7helpers14small_c_string24run_with_cstr_allocatingINtNtCs2kXltWtc1W_4core6option6OptionNtNtNtB8_3ffi6os_str8OsStringEEB8_"

@[expose] def runWithCstrEnvCode (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rINvNtNtNtCsiKaSbYLw9fL_3std3sys7helpers14small_c_string24run_with_cstr_allocatingINtNtCs2kXltWtc1W_4core6option6OptionNtNtNtB8_3ffi6os_str8OsStringEEB8Atom pl

instance runWithCstrEnvCode_persistent (pl : LinkPlacement) : SepPersistent (runWithCstrEnvCode pl) :=
  inferInstanceAs (SepPersistent (CodeAtomLoaded rINvNtNtNtCsiKaSbYLw9fL_3std3sys7helpers14small_c_string24run_with_cstr_allocatingINtNtCs2kXltWtc1W_4core6option6OptionNtNtNtB8_3ffi6os_str8OsStringEEB8Atom pl))

@[expose] def runWithCstrEnvPlacementOk (pl : LinkPlacement) : Prop :=
  pl.symAddr runWithCstrEnvSym = pl.atomAddr rINvNtNtNtCsiKaSbYLw9fL_3std3sys7helpers14small_c_string24run_with_cstr_allocatingINtNtCs2kXltWtc1W_4core6option6OptionNtNtNtB8_3ffi6os_str8OsStringEEB8Atom.id ∧
  pl.atomAddr rNCNvNtNtNtCsiKaSbYLw9fL_3std3sys3env4unix6getenv0B9Atom.id = pl.symAddr getenvClosureSym ∧
  pl.veneerAt rINvNtNtNtCsiKaSbYLw9fL_3std3sys7helpers14small_c_string24run_with_cstr_allocatingINtNtCs2kXltWtc1W_4core6option6OptionNtNtNtB8_3ffi6os_str8OsStringEEB8Atom.id 0x24 = none ∧
  pl.veneerAt rINvNtNtNtCsiKaSbYLw9fL_3std3sys7helpers14small_c_string24run_with_cstr_allocatingINtNtCs2kXltWtc1W_4core6option6OptionNtNtNtB8_3ffi6os_str8OsStringEEB8Atom.id 0x5c = none ∧
  pl.veneerAt rINvNtNtNtCsiKaSbYLw9fL_3std3sys7helpers14small_c_string24run_with_cstr_allocatingINtNtCs2kXltWtc1W_4core6option6OptionNtNtNtB8_3ffi6os_str8OsStringEEB8Atom.id 0x74 = none

@[expose] def runWithCstrEnvSpec (innerStack : Nat) (outPtr keyPtr keyLen : BitVec 64)
    (preState postState : SepProp) : AbiSpec where
  stackNeed := 80 + innerStack
  pre := fun rb => ⌜rb.x0 = outPtr ∧ rb.x1 = keyPtr ∧ rb.x2 = keyLen⌝ ∗ preState
  post := fun _ _ => postState

#derive_abi_frames runWithCstrEnvSpec

@[fn_spec "_RINvNtNtNtCsiKaSbYLw9fL_3std3sys7helpers14small_c_string24run_with_cstr_allocatingINtNtCs2kXltWtc1W_4core6option6OptionNtNtNtB8_3ffi6os_str8OsStringEEB8_"]
theorem run_with_cstr_env_ok_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (innerStack : Nat) (outPtr keyPtr keyLen cstrPtr cstrLen : BitVec 64)
    (preState midCstr midCall postState : SepProp) (b0 : BitVec 8)
    (hcstr_nz : cstrLen ≠ 0#64)
    (hpl : runWithCstrEnvPlacementOk pl)
    (hcode : ctx ⊢ runWithCstrEnvCode pl)
    (hnew : ∀ sretPtr : BitVec 64,
      AbiCallOk onExit (pl.symAddr "_RNvXs_NvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtB9_7CString3newRShNtB4_11SpecNewImpl13spec_new_impl") ctx
        { stackNeed := innerStack
          pre := fun rb => ⌜rb.x0 = keyPtr ∧ rb.x1 = keyLen ∧ rb.x8 = sretPtr⌝ ∗
            ptsToUninit sretPtr 24 ∗ preState
          post := fun _ _ =>
            ptsToU64 sretPtr .full (-1#64) ∗
            ptsToU64 (sretPtr + 8#64) .full cstrPtr ∗
            ptsToU64 (sretPtr + 16#64) .full cstrLen ∗ midCstr })
    (hclos : AbiCallOk onExit (pl.symAddr getenvClosureSym) ctx
      { stackNeed := innerStack
        pre := fun rb => ⌜rb.x1 = cstrPtr ∧ rb.x8 = outPtr⌝ ∗ midCstr
        post := fun _ _ => ptsToU8 cstrPtr .full b0 ∗ midCall })
    (hdealloc : AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc") ctx
      { stackNeed := innerStack
        pre := fun rb => ⌜rb.x0 = cstrPtr ∧ rb.x1 = cstrLen ∧ rb.x2.truncate 32 = 1#32⌝ ∗
          ptsToU8 cstrPtr .full 0#8 ∗ midCall
        post := fun _ _ => postState }) :
    AbiCallOk onExit (pl.symAddr runWithCstrEnvSym) ctx
      (runWithCstrEnvSpec innerStack outPtr keyPtr keyLen preState postState) := by
  obtain ⟨hsym, hclos_addr, hven24, hven5c, hven74⟩ := hpl
  unfold runWithCstrEnvCode at hcode; rw [hsym]
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [runWithCstrEnvSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = outPtr ∧ rb0.x1 = keyPtr ∧ rb0.x2 = keyLen⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (80 + innerStack) ∗ preState))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx2⟩ => ?_)
  sym_stack_alloc 80
  sym_steps
  have hsp_split : ptsToUninit (rb0.sp - 80#64) 32 =
      ptsToUninit (rb0.sp - 80#64) 24 ∗ ptsToUninit (rb0.sp - 80#64 + 24#64) 8 :=
    ptsToUninit_split (rb0.sp - 80#64) 24 8 (by omega)
  refine Reaches.mono_pre
    (Entails.trans (by sep_perm : _ ⊢ ptsToUninit (rb0.sp - 80#64) 32 ∗ _)
      (Entails.trans (sepConj_mono (Entails.of_eq hsp_split) Entails.rfl) (by sep_perm))) ?_
  rw [hx1, hx2]
  sym_call (hnew (rb0.sp - 80#64))
  sym_steps 2
  sym_branch
  sym_steps 3
  rw [hx0]
  rw [← hclos_addr] at hclos
  change AbiCallOk onExit (pl.atomAddr rNCNvNtNtNtCsiKaSbYLw9fL_3std3sys3env4unix6getenv0B9AtomId) _ _ at hclos
  sym_call (hclos)
  sym_steps 1
  sym_branch hzero
  · exfalso; exact hcstr_nz (beq_iff_eq.mp hzero)
  · sym_steps 3
    sym_call (hdealloc)
    sym_steps
    sym_stack_free
    sym_ret!

end

end VerifiedLibraries.RustStd

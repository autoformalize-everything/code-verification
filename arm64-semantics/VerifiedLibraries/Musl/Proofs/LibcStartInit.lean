/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Interfaces
public import VerifiedLibraries.Musl.Proofs.InitDummy
import ProofLib.Sep.Tactics

/-!
# Musl `__libc_start_init` Proof (`VerifiedLibraries.Musl.Proofs.LibcStartInit`)

Verifies `libc_start_initAtom` (`__libc_start_init`) when `__init_array_start = __init_array_end`
directly via `sym_*` + `step_atom_call26` / `step_atom_single_adrpGot` / `step_atom_single_gotLdr`
(`libcStartInitEmptySpec`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

public section

/-- Persistent code and GOT context required by `libc_start_initAtom`. -/
@[expose] def libcStartInitCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded libc_start_initAtom pl ∗
  CodeAtomLoaded initAtom pl ∗
  GotSlotFrozen pl (.sym "__init_array_end" true) ∗
  GotSlotFrozen pl (.sym "__init_array_start" true)

instance instSepPersistentLibcStartInitCtx (pl : LinkPlacement) :
    SepPersistent (libcStartInitCtx pl) := by
  unfold libcStartInitCtx
  infer_instance

/-- `libc_start_initAtom` satisfies `libcStartInitEmptySpec` when `__init_array_start = __init_array_end`. -/
theorem libc_start_init_empty_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hinit : pl.symAddr "_init" = pl.atomAddr initAtom.id)
    (hndef_init : pl.undefWeak "_init" = false)
    (hven_init : pl.veneerAt libc_start_initAtom.id 0x0c = none)
    (hempty : pl.symAddr "__init_array_start" = pl.symAddr "__init_array_end") :
    AbiCallOk onExit (pl.atomAddr libc_start_initAtom.id)
      (libcStartInitCtx pl) libcStartInitEmptySpec := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [libcStartInitEmptySpec]
  have hCodeInit : libcStartInitCtx pl ⊢ CodeAtomLoaded initAtom pl :=
    Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)
  have hCallInit : AbiCallOk onExit (pl.symAddr "_init") (libcStartInitCtx pl) dummyNoopSpec :=
    (init_sym_ok (onExit := onExit) hinit).mono_ctx hCodeInit
  sym_stack_alloc 32
  sym_steps
  sym_call hCallInit
  sym_steps
  sym_branch
  · sym_steps
    sym_stack_free
    sym_ret
  · exfalso; simp [hempty] at *

@[fn_spec "__libc_start_init"]
theorem libc_start_init_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__libc_start_init" = pl.atomAddr libc_start_initAtom.id)
    (hinit : pl.symAddr "_init" = pl.atomAddr initAtom.id)
    (hndef_init : pl.undefWeak "_init" = false)
    (hven_init : pl.veneerAt libc_start_initAtom.id 0x0c = none)
    (hempty : pl.symAddr "__init_array_start" = pl.symAddr "__init_array_end") :
    AbiCallOk onExit (pl.symAddr "__libc_start_init")
      (libcStartInitCtx pl) libcStartInitEmptySpec := by
  rw [hsym]
  exact libc_start_init_empty_ok onExit pl hinit hndef_init hven_init hempty

end

end VerifiedLibraries.Musl

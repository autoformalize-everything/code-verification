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
# Musl `__libc_exit_fini` Proof (`VerifiedLibraries.Musl.Proofs.ExitFini`)

Verifies `libc_exit_finiAtom` (`__libc_exit_fini`) when `__fini_array_start = __fini_array_end`
directly via `sym_*` + `step_atom_single_adrpGot` / `step_atom_single_gotLdr` /
`step_atom_tail_jump26_conseq` (`libcExitFiniEmptySpec`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

public section

/-- Persistent code and GOT context required by `libc_exit_finiAtom`. -/
@[expose] def libcExitFiniCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded libc_exit_finiAtom pl ∗
  CodeAtomLoaded funcs_on_exitAtom pl ∗
  GotSlotFrozen pl (.sym "__fini_array_start" true) ∗
  GotSlotFrozen pl (.sym "__fini_array_end" true)

instance instSepPersistentLibcExitFiniCtx (pl : LinkPlacement) :
    SepPersistent (libcExitFiniCtx pl) := by
  unfold libcExitFiniCtx
  infer_instance

/-- `libc_exit_finiAtom` satisfies `libcExitFiniEmptySpec` when `__fini_array_start = __fini_array_end`. -/
theorem libc_exit_fini_empty_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hfini : pl.symAddr "_fini" = pl.atomAddr funcs_on_exitAtom.id)
    (hndef_fini : pl.undefWeak "_fini" = false)
    (hven_fini : pl.veneerAt libc_exit_finiAtom.id 0x44 = none)
    (hempty : pl.symAddr "__fini_array_start" = pl.symAddr "__fini_array_end") :
    AbiCallOk onExit (pl.atomAddr libc_exit_finiAtom.id)
      (libcExitFiniCtx pl) libcExitFiniEmptySpec := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [libcExitFiniEmptySpec]
  have hCode : libcExitFiniCtx pl ⊢ CodeAtomLoaded libc_exit_finiAtom pl :=
    sepConj_elim_left _ _
  have hCodeFini : libcExitFiniCtx pl ⊢ CodeAtomLoaded funcs_on_exitAtom pl :=
    Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)
  sym_stack_alloc 32
  sym_steps
  sym_branch
  · sym_steps
    sym_stack_free
    refine Reaches.mono_pre ?_
      (step_atom_tail_jump26_conseq (atom := libc_exit_finiAtom) (off := 0x44)
        (rb := { rb with
          x8 := pl.symAddr "__fini_array_end",
          pstate := subPState (pl.symAddr "__fini_array_end") (pl.symAddr "__fini_array_start") })
        (spec := dummyNoopSpec) (R := emp) hCode rfl
        (hndef := hndef_fini) (hx30_eq := rfl) (hcs0 := by constructor <;> rfl)
        (hsp := hsp) (hcap := Nat.zero_le 32)
        (hok := by
          have hTgt : pl.callTarget libc_exit_finiAtom.id 0x44 (.sym "_fini" true) =
              pl.symAddr "_fini" := by
            simp [LinkPlacement.callTarget, hven_fini, LinkPlacement.targetBase]
          rw [hTgt]
          exact (fini_sym_ok (onExit := onExit) hfini).mono_ctx hCodeFini)
        (hpost := fun _ _ => by dsimp only [dummyNoopSpec]; sep_perm))
    dsimp only [dummyNoopSpec]; sep_perm
  · exfalso; simp [hempty] at *

@[fn_spec "__libc_exit_fini"]
theorem libc_exit_fini_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__libc_exit_fini" = pl.atomAddr libc_exit_finiAtom.id)
    (hfini : pl.symAddr "_fini" = pl.atomAddr funcs_on_exitAtom.id)
    (hndef_fini : pl.undefWeak "_fini" = false)
    (hven_fini : pl.veneerAt libc_exit_finiAtom.id 0x44 = none)
    (hempty : pl.symAddr "__fini_array_start" = pl.symAddr "__fini_array_end") :
    AbiCallOk onExit (pl.symAddr "__libc_exit_fini")
      (libcExitFiniCtx pl) libcExitFiniEmptySpec := by
  rw [hsym]
  exact libc_exit_fini_empty_ok onExit pl hfini hndef_fini hven_fini hempty

end

end VerifiedLibraries.Musl

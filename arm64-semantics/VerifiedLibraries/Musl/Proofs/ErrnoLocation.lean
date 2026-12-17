/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Interfaces
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.Musl.Generated.ErrnoLocationV4
import VerifiedLibraries.Musl.Proofs.ShallowHelpers

/-!
# Musl `__errno_location` Proof (`VerifiedLibraries.Musl.Proofs.ErrnoLocation`)

Verifies `errno_locationAtom` (`mrs x8, TPIDR_EL0; sub x0, x8, #0xa4; ret`) against
`errnoLocationSpec` using the out-of-source generated V4 certificate (`Generated/ErrnoLocationV4`)
and `wp_erased_steps`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.Musl.Generated.ErrnoLocationV4

private def errnoLocationV4Spec (tp : BitVec 64) : V4CallSpec SepProp where
  cc := 0
  pre := fun _ => emp
  post := fun _ rs => match rs with | [r] => ⌜r = Val.int .w64 (tp - 0xa4#64)⌝ | _ => ⌜False⌝

public section

/-- `errno_locationAtom` satisfies `errnoLocationSpec tp`. -/
theorem errno_location_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (tp : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr errno_locationAtom.id)
      (CodeAtomLoaded errno_locationAtom pl) (errnoLocationSpec tp) := by
  let ctx : SepProp := CodeAtomLoaded errno_locationAtom pl
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) errnoLocation_ccTable
  have hLower := errnoLocation_lowerSound onExit pl ctx envCtx (Entails.refl _)
    (Entails.trans (affine_elim _) (atomVeneersLoaded_of_noRelocs rfl))
  have hAbi := abiCallOk_of_abiLowerSoundTermTpidr_withTpidr (tp := tp)
    (spec := errnoLocationV4Spec tp) hLower fun args ab => by
    rw [show errnoLocation_l2.allocas = [] from rfl, allocaRes_nil, sepConj_emp]
    wp_erased_steps
    refine Entails.trans ?_ (bupd_intro _)
    rw [emp_sepConj]
    exact Entails.trans (affine_elim _) (pure_intro rfl)
  refine AbiCallOk.conseq (Nat.le_refl 0) ?_ ?_ hAbi
  · intro rb
    dsimp only [errnoLocationSpec, errnoLocationV4Spec, readCallConvArgs, errnoLocation_cc]
    exact Entails.of_eq (sepConj_emp _).symm
  · intro rb rb'
    dsimp only [errnoLocationSpec, errnoLocationV4Spec, readCallConvArgs, readCallConvRets,
      errnoLocation_cc, Arm64Loc.readMachineRegs, List.map, MachineRegs.readGpr]
    simp only [Val.int.injEq, heq_eq_eq, true_and]
    sep_perm

@[fn_spec "__errno_location"]
theorem errno_location_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (tp : BitVec 64)
    (hsym : pl.symAddr "__errno_location" = pl.atomAddr errno_locationAtom.id) :
    AbiCallOk onExit (pl.symAddr "__errno_location")
      (CodeAtomLoaded errno_locationAtom pl) (errnoLocationSpec tp) := by
  rw [hsym]; exact errno_location_atom_ok onExit pl tp

@[fn_spec "___errno_location"]
theorem errno_location_alias_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (tp : BitVec 64)
    (hsym : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id) :
    AbiCallOk onExit (pl.symAddr "___errno_location")
      (CodeAtomLoaded errno_locationAtom pl) (errnoLocationSpec tp) := by
  rw [hsym]; exact errno_location_atom_ok onExit pl tp

end

end VerifiedLibraries.Musl

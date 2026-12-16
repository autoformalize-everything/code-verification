/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
import VerifiedLibraries.MuslRust.Proofs.V4.ShallowHelpers
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics
import VerifiedLibraries.MuslRust.Generated.ErrnoLocationDecomp

/-!
# MuslRust `__errno_location` Proof (`VerifiedLibraries.MuslRust.Proofs.Leaves.ErrnoLocation`)

Verifies `errno_locationAtom` (`mrs x0, TPIDR_EL0; sub x0, x0, #0xa4; ret`) against
`errnoLocationSpec` via ProofLib V4.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open AtomSep.ABI.V2
open ProofLib.V4
open ProofLib.V4.Tactics
open ProofLib.Arm64.V4
open ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.MuslRust.V4
open VerifiedLibraries.MuslRust.Generated.ErrnoLocationDecomp

private def errnoLocV4Spec (tp : BitVec 64) : V4CallSpec SepProp where
  cc := 0
  pre := fun _ => emp
  post := fun _ rets => ⌜rets = [.int .w64 (tp - 0xa4#64)]⌝

private def errnoLocEmptyEnvCtx : Arm64EnvCtx where
  symAddr := fun _ => 0#64
  calls := fun _ _ _ => False
  callsInd := fun _ _ _ => False

private theorem wp_errnoLocation (onExit : ProcessOutcome → Prop)
    (tp : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64) :
    ((errnoLocV4Spec tp).pre args ∗ tpidrOwn .discarded tp ∗ allocaRes errnoLocation_l2.allocas ab) ⊢
      wpFnTerm arm64V4Arch .erased errnoLocEmptyEnvCtx { tlsBase := tp } errnoLocation_l2 ab
        (fun rets => |==> (allocaRes errnoLocation_l2.allocas ab ∗ (errnoLocV4Spec tp).post args rets))
        (fun rets => |==> (allocaRes errnoLocation_l2.allocas ab ∗ (errnoLocV4Spec tp).post args rets))
        (fun out _ => onExit out) args := by
  wp_erased_enter
  wp_erased_steps
  dsimp only [errnoLocV4Spec]
  refine Entails.trans ?_ (bupd_intro _)
  exact Entails.trans (by sep_cancel :
    (emp ∗ tpidrOwn .discarded tp ∗ allocaRes errnoLocation_l2.allocas ab) ⊢
      allocaRes errnoLocation_l2.allocas ab ∗ emp)
    (sepConj_mono (Entails.refl _) (pure_intro rfl))

public section

/-- `errno_locationAtom` satisfies `errnoLocationSpec tp`. -/
theorem errno_location_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (tp : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr errno_locationAtom.id)
      (CodeAtomLoaded errno_locationAtom pl) (errnoLocationSpec tp) := by
  have hOk := abiCallOk_of_abiLowerSoundTermTpidr_withTpidr tp (errnoLocV4Spec tp)
    (errnoLocation_lowerSound onExit pl _ errnoLocEmptyEnvCtx (Entails.refl _)
      (Entails.trans (affine_elim _) (atomVeneersLoaded_of_relocs fun r hr _ => by cases hr)))
    (wp_errnoLocation onExit tp)
  refine AbiCallOk.conseq (Nat.le_refl 0) ?_ ?_ hOk
  · intro _
    dsimp only [errnoLocationSpec, errnoLocV4Spec]
    sep_perm
  · intro _ rb'
    change (tpidrOwn .discarded tp ∗ ⌜[Val.int .w64 rb'.x0] = [Val.int .w64 (tp - 0xa4#64)]⌝) ⊢
      (tpidrOwn .discarded tp ∗ ⌜rb'.x0 = tp - 0xa4#64⌝)
    refine sepConj_mono_right _ (pure_elim fun h => pure_intro (by simpa using h))

@[fn_spec "__errno_location"]
theorem errno_location_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (tp : BitVec 64)
    (hsym : pl.symAddr "__errno_location" = pl.atomAddr errno_locationAtom.id) :
    AbiCallOk onExit (pl.symAddr "__errno_location")
      (CodeAtomLoaded errno_locationAtom pl) (errnoLocationSpec tp) := by
  rw [hsym]
  exact errno_location_atom_ok onExit pl tp

@[fn_spec "___errno_location"]
theorem errno_location_alias_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (tp : BitVec 64)
    (hsym : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id) :
    AbiCallOk onExit (pl.symAddr "___errno_location")
      (CodeAtomLoaded errno_locationAtom pl) (errnoLocationSpec tp) := by
  rw [hsym]
  exact errno_location_atom_ok onExit pl tp

end -- public section

end VerifiedLibraries.MuslRust

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics
import VerifiedLibraries.MuslRust.Proofs.V4.ShallowHelpers
import VerifiedLibraries.MuslRust.Generated.VmWaitDecomp
import VerifiedLibraries.MuslRust.Generated.MremapVmWaitDecomp
import VerifiedLibraries.MuslRust.Generated.MunmapVmWaitDecomp

/-!
# MuslRust `__vm_wait` Dummy Proofs (`VerifiedLibraries.MuslRust.Proofs.Leaves.VmWaitDummy`)

Verifies musl's 1-instruction `ret` weak `__vm_wait` atoms (`vm_waitAtom`, `mremap_vm_waitAtom`,
and `munmap_vm_waitAtom`) against `dummyNoopSpec` via ProofLib V4 (`NoTpidr`) and registers
`@[fn_spec "__vm_wait"]`.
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
open VerifiedLibraries.MuslRust.Generated.VmWaitDecomp
open VerifiedLibraries.MuslRust.Generated.MremapVmWaitDecomp
open VerifiedLibraries.MuslRust.Generated.MunmapVmWaitDecomp

private def dummyNoopV4Spec : V4CallSpec SepProp where
  cc := 0
  pre := fun _ => emp
  post := fun _ _ => emp

private def vmWaitEmptyEnvCtx : Arm64EnvCtx where
  symAddr := fun _ => 0#64
  calls := fun _ _ _ => False
  callsInd := fun _ _ _ => False

private theorem wp_vmWait (onExit : ProcessOutcome → Prop)
    (args : List Val) (ab : AllocaId → BitVec 64) :
    dummyNoopV4Spec.pre args ⊢
      wpFnTerm arm64V4Arch .erased vmWaitEmptyEnvCtx { tlsBase := 0#64 } vmWait_l2 ab
        (dummyNoopV4Spec.post args) (dummyNoopV4Spec.post args)
        (fun out _ => onExit out) args := by
  wp_erased_enter
  wp_erased_steps
  exact wpTerm_ret_erased (A := arm64V4Arch) (Entails.refl _)

private theorem wp_mremapVmWait (onExit : ProcessOutcome → Prop)
    (args : List Val) (ab : AllocaId → BitVec 64) :
    dummyNoopV4Spec.pre args ⊢
      wpFnTerm arm64V4Arch .erased vmWaitEmptyEnvCtx { tlsBase := 0#64 } mremapVmWait_l2 ab
        (dummyNoopV4Spec.post args) (dummyNoopV4Spec.post args)
        (fun out _ => onExit out) args := by
  wp_erased_enter
  wp_erased_steps
  exact wpTerm_ret_erased (A := arm64V4Arch) (Entails.refl _)

private theorem wp_munmapVmWait (onExit : ProcessOutcome → Prop)
    (args : List Val) (ab : AllocaId → BitVec 64) :
    dummyNoopV4Spec.pre args ⊢
      wpFnTerm arm64V4Arch .erased vmWaitEmptyEnvCtx { tlsBase := 0#64 } munmapVmWait_l2 ab
        (dummyNoopV4Spec.post args) (dummyNoopV4Spec.post args)
        (fun out _ => onExit out) args := by
  wp_erased_enter
  wp_erased_steps
  exact wpTerm_ret_erased (A := arm64V4Arch) (Entails.refl _)

public section

/-- `vm_waitAtom` (`⟨"mmap", 3⟩`) satisfies `dummyNoopSpec`. -/
theorem vm_wait_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr vm_waitAtom.id) (CodeAtomLoaded vm_waitAtom pl) dummyNoopSpec :=
  abiCallOk_of_v4_noTpidr_noAllocas (v4Spec := dummyNoopV4Spec)
    (by rw [vmWait_l2, (ProofLib.V4.L2.raiseFn_meta _ _ _).2.2]; rfl) (Nat.le_refl 0)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (vmWait_lowerSound onExit pl _ vmWaitEmptyEnvCtx (Entails.refl _)
      (Entails.trans (affine_elim _) (atomVeneersLoaded_of_relocs fun r hr _ => by cases hr)))
    (wp_vmWait onExit)

/-- `mremap_vm_waitAtom` (`⟨"mremap", 3⟩`) satisfies `dummyNoopSpec`. -/
theorem mremap_vm_wait_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr mremap_vm_waitAtom.id) (CodeAtomLoaded mremap_vm_waitAtom pl)
      dummyNoopSpec :=
  abiCallOk_of_v4_noTpidr_noAllocas (v4Spec := dummyNoopV4Spec)
    (by rw [mremapVmWait_l2, (ProofLib.V4.L2.raiseFn_meta _ _ _).2.2]; rfl) (Nat.le_refl 0)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (mremapVmWait_lowerSound onExit pl _ vmWaitEmptyEnvCtx (Entails.refl _)
      (Entails.trans (affine_elim _) (atomVeneersLoaded_of_relocs fun r hr _ => by cases hr)))
    (wp_mremapVmWait onExit)

/-- `munmap_vm_waitAtom` (`⟨"munmap", 3⟩`) satisfies `dummyNoopSpec`. -/
theorem munmap_vm_wait_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr munmap_vm_waitAtom.id) (CodeAtomLoaded munmap_vm_waitAtom pl)
      dummyNoopSpec :=
  abiCallOk_of_v4_noTpidr_noAllocas (v4Spec := dummyNoopV4Spec)
    (by rw [munmapVmWait_l2, (ProofLib.V4.L2.raiseFn_meta _ _ _).2.2]; rfl) (Nat.le_refl 0)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (munmapVmWait_lowerSound onExit pl _ vmWaitEmptyEnvCtx (Entails.refl _)
      (Entails.trans (affine_elim _) (atomVeneersLoaded_of_relocs fun r hr _ => by cases hr)))
    (wp_munmapVmWait onExit)

@[fn_spec "__vm_wait"]
theorem vm_wait_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__vm_wait" = pl.atomAddr vm_waitAtom.id) :
    AbiCallOk onExit (pl.symAddr "__vm_wait") (CodeAtomLoaded vm_waitAtom pl) dummyNoopSpec := by
  rw [hsym]
  exact vm_wait_atom_ok onExit pl

end -- public section

end VerifiedLibraries.MuslRust

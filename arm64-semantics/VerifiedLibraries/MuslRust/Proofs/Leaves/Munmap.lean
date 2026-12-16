/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
import VerifiedLibraries.MuslRust.Proofs.V4.VmSyscallsV4

/-!
# Musl `munmap` Proof (`VerifiedLibraries.MuslRust.Proofs.Leaves.Munmap`)

Verifies `munmapAtom` (`munmap(addr, len)`) via ProofLib V4 (`munmap_v4_generic`) against
`munmapSpec P refund` (`stackNeed := 64`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open VerifiedLibraries.MuslRust.V4

/-- `munmapAtom` satisfies `munmapSpec P refund`. -/
theorem munmap_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (P : SepProp) (refund : Nat)
    (hsym_vw : pl.symAddr "__vm_wait" = pl.atomAddr vm_waitAtom.id)
    (hndef_vw : pl.undefWeak "__vm_wait" = false)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_vw : pl.veneerAt munmapAtom.id 0x14 = none)
    (hven_ret : pl.veneerAt munmapAtom.id 0x28 = none) :
    AbiCallOk onExit (pl.atomAddr munmapAtom.id)
      (CodeAtomLoaded munmapAtom pl ∗ CodeAtomLoaded vm_waitAtom pl ∗
        CodeAtomLoaded syscall_retAtom pl)
      (munmapSpec P refund) := by
  refine munmap_v4_generic pl (munmapSpec P refund)
    (φ := fun rb => rb.x0.toNat % PAGE_SIZE = 0 ∧ 0 < rb.x1.toNat ∧
      rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT ∧
      MunmapRegion P rb.x0 (Arm64.pageAlignUp rb.x1.toNat) refund)
    (preR := fun _ => P)
    (postR := fun _ => physMem refund)
    hsym_vw hndef_vw hsym_ret hven_vw hven_ret (Nat.le_refl _)
    (fun _ => by dsimp only [munmapSpec]; exact Entails.refl _)
    (fun _ ⟨_, _, _, hreg⟩ => MunmapRegion.sepNoTpidr hreg)
    (fun _ _ => inferInstance)
    (fun _ _ _ => by dsimp only [munmapSpec]; exact Entails.refl _)
    (fun pc0 rb rbE hpc ⟨hpg, hlen_pos, hlim, hreg⟩ hx8 hx0 hx1 => by
      have hstep := Reaches.step_sys_munmap (onExit := onExit) (pc := pc0) (rb := rb)
        (P := P) (refund := refund) hpc hx8
        (by rw [hx0]; exact hpg) (by rw [hx1]; exact hlen_pos)
        (by rw [hx0, hx1]; exact hlim) (by rw [hx0, hx1]; exact hreg)
      exact Reaches.mono_pre (by sep_perm) (Reaches.mono_post (fun _ => by sep_perm) hstep))

@[fn_spec "munmap"]
theorem munmap_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (P : SepProp) (refund : Nat)
    (hsym : pl.symAddr "munmap" = pl.atomAddr munmapAtom.id)
    (hsym_vw : pl.symAddr "__vm_wait" = pl.atomAddr vm_waitAtom.id)
    (hndef_vw : pl.undefWeak "__vm_wait" = false)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_vw : pl.veneerAt munmapAtom.id 0x14 = none)
    (hven_ret : pl.veneerAt munmapAtom.id 0x28 = none) :
    AbiCallOk onExit (pl.symAddr "munmap")
      (CodeAtomLoaded munmapAtom pl ∗ CodeAtomLoaded vm_waitAtom pl ∗
        CodeAtomLoaded syscall_retAtom pl)
      (munmapSpec P refund) := by
  rw [hsym]
  exact munmap_atom_ok onExit pl P refund hsym_vw hndef_vw hsym_ret hven_vw hven_ret

end VerifiedLibraries.MuslRust
end

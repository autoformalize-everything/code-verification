/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
import VerifiedLibraries.MuslRust.Proofs.Pure.Mem
import VerifiedLibraries.MuslRust.Proofs.V4.VmSyscallsV4

/-!
# Musl `mremap` Proof (`VerifiedLibraries.MuslRust.Proofs.Leaves.Mremap`)

Verifies `mremapAtom` (`mremap(old_addr, old_len, new_len, MREMAP_MAYMOVE)`) via ProofLib V4
(`mremap_v4_generic`) against `mremapMaymoveSpec bs` (`stackNeed := 144`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open VerifiedLibraries.MuslRust.V4

private theorem ne_neg1_of_add_one_ne_zero {x : BitVec 64} (h : x + 1#64 ≠ 0#64) :
    x ≠ -1#64 := by
  intro heq; rw [heq] at h; exact h (by decide)

/-- `mremapAtom` satisfies `mremapMaymoveSpec bs`. -/
theorem mremap_maymove_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (bs : List (BitVec 8))
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hsym_errno : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id)
    (hven_ret : pl.veneerAt mremapAtom.id 0x34 = none)
    (hven_errno : pl.veneerAt syscall_retAtom.id 0x24 = none) :
    AbiCallOk onExit (pl.atomAddr mremapAtom.id)
      (CodeAtomLoaded mremapAtom pl ∗
        (CodeAtomLoaded syscall_retAtom pl ∗ CodeAtomLoaded errno_locationAtom pl))
      (mremapMaymoveSpec bs) := by
  let oldAligned (rb : MachineRegs) := Arm64.pageAlignUp rb.x1.toNat
  let newAligned (rb : MachineRegs) := Arm64.pageAlignUp rb.x2.toNat
  let preRes (rb : MachineRegs) : SepProp :=
    ptsTo rb.x0 .full bs ∗
    ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned rb - bs.length) ∗
    anonRange rb.x0 (oldAligned rb) ∗
    physMem (newAligned rb - oldAligned rb) ∗
    vaSlots 2
  refine mremap_v4_generic pl (mremapMaymoveSpec bs)
    (φ := fun rb => rb.x0.toNat % PAGE_SIZE = 0 ∧ 0 < rb.x1.toNat ∧ 0 < rb.x2.toNat ∧
      oldAligned rb ≤ newAligned rb ∧ newAligned rb ≤ 2 ^ 36 ∧
      rb.x0.toNat + oldAligned rb ≤ USER_VA_LIMIT ∧
      bs.length ≤ oldAligned rb ∧ rb.x3.truncate 32 = 1#32)
    (preR := preRes)
    (postOk := fun rb newBase =>
      ⌜newBase ≠ -1#64 ∧ MMAP_MIN_ADDR ≤ newBase.toNat ∧
        newBase.toNat % PAGE_SIZE = 0 ∧
        newBase.toNat + newAligned rb ≤ USER_VA_LIMIT⌝ ∗
      ptsTo newBase .full bs ∗
      ptsToUninit (newBase + BitVec.ofNat 64 bs.length) (newAligned rb - bs.length) ∗
      anonRange newBase (newAligned rb))
    (postErr := preRes)
    hsym_ret hsym_errno hven_ret hven_errno (Nat.le_refl _)
    (fun rb => by dsimp only [mremapMaymoveSpec, preRes, oldAligned, newAligned]; sep_perm)
    (fun rb ⟨_, _, _, _, hnew36, _, _, hflags⟩ => by
      refine ⟨?_, hflags⟩
      have hle : rb.x2.toNat ≤ Arm64.pageAlignUp rb.x2.toNat := by
        unfold Arm64.pageAlignUp PAGE_SIZE; omega
      have h36 : (2 ^ 36 : Nat) ≤ USER_VA_LIMIT := by decide
      dsimp only [newAligned] at hnew36
      omega)
    (fun rb rb' _ => by
      dsimp only [mremapMaymoveSpec, oldAligned, newAligned]
      refine Entails.trans (by sep_perm : (ErrnoOwn ∗ _) ⊢ ErrnoOwn ∗ _) ?_
      exact sepConj_mono_right ErrnoOwn (sepOr_intro_left _ _))
    (fun rb rb' _ hx0 => by
      dsimp only [mremapMaymoveSpec, preRes, oldAligned, newAligned]
      refine sepConj_mono_right ErrnoOwn ?_
      exact Entails.trans (pure_sepConj_intro_left hx0 (Entails.refl _)) (sepOr_intro_right _ _))
    (fun pc0 rb rbE hpc ⟨hpg, hold_pos, hnew_pos, hgrow, hnew36, hold_lim, hbs_le, _⟩
        hx8 hx0 hx1 hx2 hx3 _ => by
      have hstep := Reaches.step_sys_mremap_maymove (onExit := onExit) (pc := pc0) (rb := rb)
        (bs := bs) hpc hx8 (by simpa [MREMAP_MAYMOVE] using hx3)
        (by rw [hx0]; exact hpg) (by rw [hx1]; exact hold_pos) (by rw [hx2]; exact hnew_pos)
        (by rw [hx1, hx2]; exact hgrow) (by rw [hx2]; exact hnew36)
        (by rw [hx0, hx1]; exact hold_lim) (by rw [hx1]; exact hbs_le)
      dsimp only at hstep
      refine Reaches.mono_post (fun pc' => sepConj_mono_right _ (sepOr_elim ?_ ?_))
        (Reaches.mono_pre (by
          dsimp only [preRes, oldAligned, newAligned]; rw [hx0, hx1, hx2]; sep_perm) hstep)
      · refine sepExists_elim fun newBase =>
          pure_sepConj_elim_left fun ⟨hmin, hnew_pg, hnew_lim⟩ => ?_
        rw [hx2] at hnew_lim
        have ⟨hlt_err, _, hne_neg1⟩ := Pure.user_va_mmap_facts hmin
          (Nat.le_trans (Nat.le_add_right _ _) hnew_lim)
        refine Entails.trans ?_ (sepExists_intro _ newBase)
        refine sepConj_mono_right _ (Entails.trans ?_ (sepOr_intro_left _ _))
        refine pure_sepConj_intro_left hlt_err ?_
        rw [hx2]
        exact pure_sepConj_intro_left
          ⟨ne_neg1_of_add_one_ne_zero hne_neg1, hmin, hnew_pg, hnew_lim⟩ (Entails.refl _)
      · refine sepExists_elim fun errRet =>
          pure_sepConj_elim_left fun herr => ?_
        have hnlt : ¬ errRet < syscallErrThreshold := by rcases herr with rfl | rfl <;> decide
        refine Entails.trans ?_ (sepExists_intro _ errRet)
        refine sepConj_mono_right _ (Entails.trans ?_ (sepOr_intro_right _ _))
        rw [hx0, hx1, hx2]
        exact pure_sepConj_intro_left hnlt (by dsimp only [preRes, oldAligned, newAligned]; sep_perm))

@[fn_spec "mremap"]
theorem mremap_maymove_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (bs : List (BitVec 8))
    (hsym : pl.symAddr "mremap" = pl.atomAddr mremapAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hsym_errno : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id)
    (hven_ret : pl.veneerAt mremapAtom.id 0x34 = none)
    (hven_errno : pl.veneerAt syscall_retAtom.id 0x24 = none) :
    AbiCallOk onExit (pl.symAddr "mremap")
      (CodeAtomLoaded mremapAtom pl ∗
        (CodeAtomLoaded syscall_retAtom pl ∗ CodeAtomLoaded errno_locationAtom pl))
      (mremapMaymoveSpec bs) := by
  rw [hsym]
  exact mremap_maymove_atom_ok onExit pl bs hsym_ret hsym_errno hven_ret hven_errno

end VerifiedLibraries.MuslRust
end

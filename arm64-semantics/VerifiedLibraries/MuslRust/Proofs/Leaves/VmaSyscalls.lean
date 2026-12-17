/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.VmaContracts
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
import VerifiedLibraries.MuslRust.Proofs.Pure.Mem
import VerifiedLibraries.MuslRust.Proofs.V4.VmSyscallsV4

/-!
# Redeemable-`vmaToken` Syscall Proofs (`VerifiedLibraries.MuslRust.Proofs.Leaves.VmaSyscalls`)

Verifies `mmapAtom`, `munmapAtom`, and `mremapAtom` via ProofLib V4 (`VmSyscallsV4`) against the
redeemable-`vmaToken` contracts in `VerifiedLibraries.MuslRust.Proofs.VmaContracts`:
- `mmap_anon_rw_vma_atom_ok` / `mmap_anon_rw_vma_sym_ok` (`mmapAnonRwVmaSpec`)
- `mmap_anon_rw_zero_vma_atom_ok` / `mmap_anon_rw_zero_vma_sym_ok` (`mmapAnonRwZeroVmaSpec`)
- `munmap_vma_atom_ok` / `munmap_vma_sym_ok` (`munmapVmaSpec`)
- `mremap_maymove_vma_atom_ok` / `mremap_maymove_vma_sym_ok` (`mremapMaymoveVmaSpec`)
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open VerifiedLibraries.MuslRust.V4

private theorem le_user_va_limit_of_pageAlignUp_le_2_36 {n : Nat}
    (h : Arm64.pageAlignUp n ≤ 2 ^ 36) : n ≤ USER_VA_LIMIT := by
  have hle : n ≤ Arm64.pageAlignUp n := by unfold Arm64.pageAlignUp PAGE_SIZE; omega
  have h36 : (2 ^ 36 : Nat) ≤ USER_VA_LIMIT := by decide
  omega

private theorem ne_neg1_of_add_one_ne_zero {x : BitVec 64} (h : x + 1#64 ≠ 0#64) :
    x ≠ -1#64 := by
  intro heq; rw [heq] at h; exact h (by decide)

/-! ### 1. `mmapAnonRwVmaSpec` -/

/-- `mmapAtom` satisfies `mmapAnonRwVmaSpec` (minting redeemable `vmaToken`). -/
theorem mmap_anon_rw_vma_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none) :
    AbiCallOk onExit (pl.atomAddr mmapAtom.id)
      (CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      mmapAnonRwVmaSpec := by
  refine mmap_anon_v4_generic pl mmapAnonRwVmaSpec
    (φ := fun rb => rb.x0 = 0#64 ∧ 0 < rb.x1.toNat ∧ Arm64.pageAlignUp rb.x1.toNat ≤ 2 ^ 36 ∧
      rb.x2.truncate 32 = 3#32 ∧
      (rb.x3.truncate 32 = 0x22#32 ∨ rb.x3.truncate 32 = 0x20022#32) ∧
      rb.x4.truncate 32 = 0xffffffff#32 ∧ rb.x5 = 0#64)
    (preR := fun rb => physMem (Arm64.pageAlignUp rb.x1.toNat) ∗ vaSlots 2)
    (postR := fun rb base =>
      let pgLen := Arm64.pageAlignUp rb.x1.toNat
      ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
        base.toNat + pgLen ≤ USER_VA_LIMIT⌝ ∗
      ptsToUninit base pgLen ∗ anonRange base pgLen ∗ vmaToken base pgLen)
    3#32 hsym_ret hven_ret (Nat.le_refl _)
    (fun _ => by dsimp only [mmapAnonRwVmaSpec]; exact Entails.refl _)
    (fun _ ⟨hx0, _, h36, hprot, hflg, hfd, hoff⟩ =>
      ⟨hx0, le_user_va_limit_of_pageAlignUp_le_2_36 h36, hprot, hflg, hfd, hoff⟩)
    (fun _ _ => inferInstance)
    (fun _ _ _ => inferInstance)
    (fun _ _ _ => by dsimp only [mmapAnonRwVmaSpec]; exact Entails.refl _)
    (fun pc0 rb rbE hpc ⟨_, hpos, h36, _, _, _, _⟩ hx8 _ hx1 hx2 hflg _ hx5 => by
      have hstep := Reaches.step_sys_mmap_anon_rw_vma (onExit := onExit) (pc := pc0) (rb := rb)
        hpc hx8 (by rw [hx1]; exact hpos) (by rw [hx1]; exact h36)
        (by simpa [MMAP_PROT_RW] using hx2) hflg hx5
      dsimp only at hstep
      refine Reaches.mono_post (fun pc' => sepConj_mono_right _ (sepExists_elim fun base =>
        pure_sepConj_elim_left fun ⟨hmin, hpg, hlim⟩ => ?_))
        (Reaches.mono_pre (by rw [hx1]; sep_perm) hstep)
      rw [hx1] at hlim
      refine Entails.trans ?_ (sepExists_intro _ base)
      refine pure_sepConj_intro_left ⟨hmin, Nat.le_trans (Nat.le_add_right _ _) hlim⟩ ?_
      rw [hx1]
      exact sepConj_mono_right _ (pure_sepConj_intro_left ⟨hmin, hpg, hlim⟩ (Entails.refl _)))

@[fn_spec "mmap"]
theorem mmap_anon_rw_vma_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "mmap" = pl.atomAddr mmapAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none) :
    AbiCallOk onExit (pl.symAddr "mmap")
      (CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      mmapAnonRwVmaSpec := by
  rw [hsym]
  exact mmap_anon_rw_vma_atom_ok onExit pl hsym_ret hven_ret

/-! ### 2. `mmapAnonRwZeroVmaSpec` -/

/-- `mmapAtom` satisfies `mmapAnonRwZeroVmaSpec` (zero-filled pages + redeemable `vmaToken`). -/
theorem mmap_anon_rw_zero_vma_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none) :
    AbiCallOk onExit (pl.atomAddr mmapAtom.id)
      (CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      mmapAnonRwZeroVmaSpec := by
  refine mmap_anon_v4_generic pl mmapAnonRwZeroVmaSpec
    (φ := fun rb => rb.x0 = 0#64 ∧ 0 < rb.x1.toNat ∧ Arm64.pageAlignUp rb.x1.toNat ≤ 2 ^ 36 ∧
      rb.x2.truncate 32 = 3#32 ∧
      (rb.x3.truncate 32 = 0x22#32 ∨ rb.x3.truncate 32 = 0x20022#32) ∧
      rb.x4.truncate 32 = 0xffffffff#32 ∧ rb.x5 = 0#64)
    (preR := fun rb => physMem (Arm64.pageAlignUp rb.x1.toNat) ∗ vaSlots 2)
    (postR := fun rb base =>
      let pgLen := Arm64.pageAlignUp rb.x1.toNat
      ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
        base.toNat + pgLen ≤ USER_VA_LIMIT⌝ ∗
      ptsTo base .full (List.replicate pgLen 0#8) ∗ anonRange base pgLen ∗ vmaToken base pgLen)
    3#32 hsym_ret hven_ret (Nat.le_refl _)
    (fun _ => by dsimp only [mmapAnonRwZeroVmaSpec]; exact Entails.refl _)
    (fun _ ⟨hx0, _, h36, hprot, hflg, hfd, hoff⟩ =>
      ⟨hx0, le_user_va_limit_of_pageAlignUp_le_2_36 h36, hprot, hflg, hfd, hoff⟩)
    (fun _ _ => inferInstance)
    (fun _ _ _ => inferInstance)
    (fun _ _ _ => by dsimp only [mmapAnonRwZeroVmaSpec]; exact Entails.refl _)
    (fun pc0 rb rbE hpc ⟨_, hpos, h36, _, _, _, _⟩ hx8 _ hx1 hx2 hflg _ hx5 => by
      have hstep := Reaches.step_sys_mmap_anon_rw_zero_vma (onExit := onExit) (pc := pc0) (rb := rb)
        hpc hx8 (by rw [hx1]; exact hpos) (by rw [hx1]; exact h36)
        (by simpa [MMAP_PROT_RW] using hx2) hflg hx5
      dsimp only at hstep
      refine Reaches.mono_post (fun pc' => sepConj_mono_right _ (sepExists_elim fun base =>
        pure_sepConj_elim_left fun ⟨hmin, hpg, hlim⟩ => ?_))
        (Reaches.mono_pre (by rw [hx1]; sep_perm) hstep)
      rw [hx1] at hlim
      refine Entails.trans ?_ (sepExists_intro _ base)
      refine pure_sepConj_intro_left ⟨hmin, Nat.le_trans (Nat.le_add_right _ _) hlim⟩ ?_
      rw [hx1]
      exact sepConj_mono_right _ (pure_sepConj_intro_left ⟨hmin, hpg, hlim⟩ (Entails.refl _)))

@[fn_spec "mmap"]
theorem mmap_anon_rw_zero_vma_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "mmap" = pl.atomAddr mmapAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none) :
    AbiCallOk onExit (pl.symAddr "mmap")
      (CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      mmapAnonRwZeroVmaSpec := by
  rw [hsym]
  exact mmap_anon_rw_zero_vma_atom_ok onExit pl hsym_ret hven_ret

/-! ### 3. `munmapVmaSpec` -/

/-- `munmapAtom` satisfies `munmapVmaSpec P_mem refund` (redeeming `vmaToken` into `vaSlots 2`). -/
theorem munmap_vma_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (P_mem : SepProp) (refund : Nat)
    (hsym_vw : pl.symAddr "__vm_wait" = pl.atomAddr vm_waitAtom.id)
    (hndef_vw : pl.undefWeak "__vm_wait" = false)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_vw : pl.veneerAt munmapAtom.id 0x14 = none)
    (hven_ret : pl.veneerAt munmapAtom.id 0x28 = none) :
    AbiCallOk onExit (pl.atomAddr munmapAtom.id)
      (CodeAtomLoaded munmapAtom pl ∗ CodeAtomLoaded vm_waitAtom pl ∗
        CodeAtomLoaded syscall_retAtom pl)
      (munmapVmaSpec P_mem refund) := by
  refine munmap_v4_generic pl (munmapVmaSpec P_mem refund)
    (φ := fun rb => rb.x0.toNat % PAGE_SIZE = 0 ∧ 0 < rb.x1.toNat ∧
      rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT ∧
      MunmapRegion P_mem rb.x0 (Arm64.pageAlignUp rb.x1.toNat) refund)
    (preR := fun rb => P_mem ∗ vmaToken rb.x0 (Arm64.pageAlignUp rb.x1.toNat))
    (postR := fun _ => physMem refund ∗ vaSlots 2)
    hsym_vw hndef_vw hsym_ret hven_vw hven_ret (Nat.le_refl _)
    (fun _ => by dsimp only [munmapVmaSpec]; exact Entails.refl _)
    (fun _ ⟨_, _, _, hreg⟩ => @sepNoTpidr_sepConj _ _ (MunmapRegion.sepNoTpidr hreg) inferInstance)
    (fun _ _ => inferInstance)
    (fun _ _ _ => by dsimp only [munmapVmaSpec]; exact Entails.refl _)
    (fun pc0 rb rbE hpc ⟨hpg, hlen_pos, hlim, hreg⟩ hx8 hx0 hx1 => by
      have hstep := Reaches.step_sys_munmap_vma (onExit := onExit) (pc := pc0) (rb := rb)
        (P := P_mem) (refund := refund) hpc hx8
        (by rw [hx0]; exact hpg) (by rw [hx1]; exact hlen_pos)
        (by rw [hx0, hx1]; exact hlim) (by rw [hx0, hx1]; exact hreg)
      dsimp only at hstep
      exact Reaches.mono_pre (by rw [hx0, hx1]; sep_perm)
        (Reaches.mono_post (fun _ => by sep_perm) hstep))

@[fn_spec "munmap"]
theorem munmap_vma_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (P_mem : SepProp) (refund : Nat)
    (hsym : pl.symAddr "munmap" = pl.atomAddr munmapAtom.id)
    (hsym_vw : pl.symAddr "__vm_wait" = pl.atomAddr vm_waitAtom.id)
    (hndef_vw : pl.undefWeak "__vm_wait" = false)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_vw : pl.veneerAt munmapAtom.id 0x14 = none)
    (hven_ret : pl.veneerAt munmapAtom.id 0x28 = none) :
    AbiCallOk onExit (pl.symAddr "munmap")
      (CodeAtomLoaded munmapAtom pl ∗ CodeAtomLoaded vm_waitAtom pl ∗
        CodeAtomLoaded syscall_retAtom pl)
      (munmapVmaSpec P_mem refund) := by
  rw [hsym]
  exact munmap_vma_atom_ok onExit pl P_mem refund hsym_vw hndef_vw hsym_ret hven_vw hven_ret

/-! ### 4. `mremapMaymoveVmaSpec` -/

/-- `mremapAtom` satisfies `mremapMaymoveVmaSpec bs` (transferring `vmaToken` with `0` net
    `vaSlots` consumed on success). -/
theorem mremap_maymove_vma_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (bs : List (BitVec 8))
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hsym_errno : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id)
    (hven_ret : pl.veneerAt mremapAtom.id 0x34 = none)
    (hven_errno : pl.veneerAt syscall_retAtom.id 0x24 = none) :
    AbiCallOk onExit (pl.atomAddr mremapAtom.id)
      (CodeAtomLoaded mremapAtom pl ∗
        (CodeAtomLoaded syscall_retAtom pl ∗ CodeAtomLoaded errno_locationAtom pl))
      (mremapMaymoveVmaSpec bs) := by
  let oldAligned (rb : MachineRegs) := Arm64.pageAlignUp rb.x1.toNat
  let newAligned (rb : MachineRegs) := Arm64.pageAlignUp rb.x2.toNat
  let preRes (rb : MachineRegs) : SepProp :=
    ptsTo rb.x0 .full bs ∗
    ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned rb - bs.length) ∗
    anonRange rb.x0 (oldAligned rb) ∗
    vmaToken rb.x0 (oldAligned rb) ∗
    physMem (newAligned rb - oldAligned rb) ∗
    vaSlots 2
  refine mremap_v4_generic pl (mremapMaymoveVmaSpec bs)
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
      anonRange newBase (newAligned rb) ∗
      vmaToken newBase (newAligned rb) ∗
      vaSlots 2)
    (postErr := preRes)
    hsym_ret hsym_errno hven_ret hven_errno (Nat.le_refl _)
    (fun rb => by dsimp only [mremapMaymoveVmaSpec, preRes, oldAligned, newAligned]; sep_perm)
    (fun rb ⟨_, _, _, _, hnew36, _, _, hflags⟩ =>
      ⟨le_user_va_limit_of_pageAlignUp_le_2_36 hnew36, hflags⟩)
    (fun rb rb' _ => by
      dsimp only [mremapMaymoveVmaSpec, oldAligned, newAligned]
      refine Entails.trans (by sep_perm : (ErrnoOwn ∗ _) ⊢ ErrnoOwn ∗ _) ?_
      exact sepConj_mono_right ErrnoOwn (sepOr_intro_left _ _))
    (fun rb rb' _ hx0 => by
      dsimp only [mremapMaymoveVmaSpec, preRes, oldAligned, newAligned]
      refine sepConj_mono_right ErrnoOwn ?_
      exact Entails.trans (pure_sepConj_intro_left hx0 (Entails.refl _)) (sepOr_intro_right _ _))
    (fun pc0 rb rbE hpc ⟨hpg, hold_pos, hnew_pos, hgrow, hnew36, hold_lim, hbs_le, _⟩
        hx8 hx0 hx1 hx2 hx3 _ => by
      have hstep := Reaches.step_sys_mremap_maymove_vma (onExit := onExit) (pc := pc0) (rb := rb)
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
theorem mremap_maymove_vma_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (bs : List (BitVec 8))
    (hsym : pl.symAddr "mremap" = pl.atomAddr mremapAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hsym_errno : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id)
    (hven_ret : pl.veneerAt mremapAtom.id 0x34 = none)
    (hven_errno : pl.veneerAt syscall_retAtom.id 0x24 = none) :
    AbiCallOk onExit (pl.symAddr "mremap")
      (CodeAtomLoaded mremapAtom pl ∗
        (CodeAtomLoaded syscall_retAtom pl ∗ CodeAtomLoaded errno_locationAtom pl))
      (mremapMaymoveVmaSpec bs) := by
  rw [hsym]
  exact mremap_maymove_vma_atom_ok onExit pl bs hsym_ret hsym_errno hven_ret hven_errno

end VerifiedLibraries.MuslRust
end

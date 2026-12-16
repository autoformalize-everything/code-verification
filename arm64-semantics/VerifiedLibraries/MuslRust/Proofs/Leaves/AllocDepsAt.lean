/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Proofs.VmaContracts
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
public import VerifiedLibraries.MuslRust.Proofs.Leaves.AllocDeps
import VerifiedLibraries.MuslRust.Proofs.Pure.Mem
import VerifiedLibraries.MuslRust.Proofs.V4.VmSyscallsV4
import VerifiedLibraries.MuslRust.Proofs.Leaves.ErrnoLocation
import VerifiedLibraries.MuslRust.Proofs.Leaves.Lock
import VerifiedLibraries.MuslRust.Proofs.Leaves.Memcpy
import VerifiedLibraries.MuslRust.Proofs.Leaves.Mmap
import VerifiedLibraries.MuslRust.Proofs.Leaves.Mprotect
import VerifiedLibraries.MuslRust.Proofs.Leaves.Munmap

/-!
# Granularity-Parameterized `AllocDepsAt` (`VerifiedLibraries.MuslRust.Proofs.Leaves.AllocDepsAt`)

Verifies `vg : VaGranularity` generalizations of the `MuslRust` virtual-memory leaf contracts via
ProofLib V4 (`VmSyscallsV4`) (`mmapAnonRwSpecAt`, `mmapAnonRwZeroSpecAt`, `mmapAnonProtNoneSpecAt`,
`mremapMaymoveSpecAt`, `mmapAnonRwVmaSpecAt`, `mmapAnonRwZeroVmaSpecAt`,
`mmapAnonRwZeroVmaLargeSpecAt`, `munmapVmaSpecAt`, `munmapVmaExactSpecAt`,
`mremapMaymoveVmaSpecAt`, `mremapMaymoveVmaLargeSpecAt`) and packages them into
`MuslAllocDepsIfaceAt vg onExit pl`, `MuslAllocVmaDepsIfaceAt vg onExit pl`,
`MuslAllocCoreDepsIfaceAt vg onExit pl`, and `MuslAllocCoreVmaDepsIfaceAt vg onExit pl`.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

public section

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open VerifiedLibraries.MuslRust.V4

private theorem le_user_va_limit_of_pageAlignUp_le_maxVma (vg : VaGranularity) {n : Nat}
    (h : Arm64.pageAlignUp n ≤ vg.maxVmaBytes) : n ≤ USER_VA_LIMIT := by
  have hle : n ≤ Arm64.pageAlignUp n := by unfold Arm64.pageAlignUp PAGE_SIZE; omega
  have hvg : vg.maxVmaBytes ≤ USER_VA_LIMIT := by cases vg <;> decide
  omega

private theorem le_user_va_limit_of_pageAlignUp_le_maxLarge (vg : VaGranularity) {n : Nat}
    (h : Arm64.pageAlignUp n ≤ vg.maxLargeVmaBytes) : n ≤ USER_VA_LIMIT := by
  have hle : n ≤ Arm64.pageAlignUp n := by unfold Arm64.pageAlignUp PAGE_SIZE; omega
  have hvg : vg.maxLargeVmaBytes ≤ USER_VA_LIMIT := by cases vg <;> decide
  omega

private theorem le_user_va_limit_of_pageAlignUp_le_slot (vg : VaGranularity) {n : Nat}
    (h : Arm64.pageAlignUp n ≤ vg.slotBytes) : n ≤ USER_VA_LIMIT :=
  le_user_va_limit_of_pageAlignUp_le_maxVma vg (Nat.le_trans h vg.slotBytes_le_maxVmaBytes)

private theorem ne_neg1_of_add_one_ne_zero {x : BitVec 64} (h : x + 1#64 ≠ 0#64) :
    x ≠ -1#64 := by
  intro heq; rw [heq] at h; exact h (by decide)

/-! ## 1. `mmap` Granularity-Parameterized Contracts -/

/-- `mmapAtom` satisfies `mmapAnonRwVmaSpecAt vg`. -/
theorem mmap_anon_rw_vma_at_atom_ok (vg : VaGranularity) (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none) :
    AbiCallOk onExit (pl.atomAddr mmapAtom.id)
      (CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (mmapAnonRwVmaSpecAt vg) := by
  refine mmap_anon_v4_generic pl (mmapAnonRwVmaSpecAt vg)
    (φ := fun rb => rb.x0 = 0#64 ∧ 0 < rb.x1.toNat ∧ Arm64.pageAlignUp rb.x1.toNat ≤ vg.maxVmaBytes ∧
      rb.x2.truncate 32 = 3#32 ∧
      (rb.x3.truncate 32 = 0x22#32 ∨ rb.x3.truncate 32 = 0x20022#32) ∧
      rb.x4.truncate 32 = 0xffffffff#32 ∧ rb.x5 = 0#64)
    (preR := fun rb => physMem (Arm64.pageAlignUp rb.x1.toNat) ∗ vaSlotsAt vg 2)
    (postR := fun rb base =>
      let pgLen := Arm64.pageAlignUp rb.x1.toNat
      ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
        base.toNat + pgLen ≤ USER_VA_LIMIT⌝ ∗
      ptsToUninit base pgLen ∗ anonRange base pgLen ∗ vmaTokenAt vg base pgLen)
    3#32 hsym_ret hven_ret (Nat.le_refl _)
    (fun _ => by dsimp only [mmapAnonRwVmaSpecAt]; exact Entails.refl _)
    (fun _ ⟨hx0, _, hmax, hprot, hflg, hfd, hoff⟩ =>
      ⟨hx0, le_user_va_limit_of_pageAlignUp_le_maxVma vg hmax, hprot, hflg, hfd, hoff⟩)
    (fun _ _ => inferInstance)
    (fun _ _ _ => inferInstance)
    (fun _ _ _ => by dsimp only [mmapAnonRwVmaSpecAt]; exact Entails.refl _)
    (fun pc0 rb rbE hpc ⟨_, hpos, hmax, _, _, _, _⟩ hx8 _ hx1 hx2 hflg _ hx5 => by
      have hstep := Reaches.step_sys_mmap_anon_rw_vma_max_at vg (onExit := onExit) (pc := pc0)
        (rb := rb) hpc hx8 (by rw [hx1]; exact hpos) (by rw [hx1]; exact hmax)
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
theorem mmap_anon_rw_vma_at_sym_ok (vg : VaGranularity) {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    (hsym : pl.symAddr "mmap" = pl.atomAddr mmapAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none) :
    AbiCallOk onExit (pl.symAddr "mmap")
      (CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (mmapAnonRwVmaSpecAt vg) := by
  rw [hsym]
  exact mmap_anon_rw_vma_at_atom_ok vg onExit pl hsym_ret hven_ret

/-- `mmapAtom` satisfies `mmapAnonRwSpecAt vg` (forgetting `vmaTokenAt vg`). -/
theorem mmap_anon_rw_at_atom_ok (vg : VaGranularity) (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none) :
    AbiCallOk onExit (pl.atomAddr mmapAtom.id)
      (CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (mmapAnonRwSpecAt vg) := by
  refine AbiCallOk.conseq (spec := mmapAnonRwVmaSpecAt vg) (spec' := mmapAnonRwSpecAt vg)
    (Nat.le_refl _)
    (fun rb => by
      dsimp only [mmapAnonRwSpecAt, mmapAnonRwVmaSpecAt]
      refine pure_sepConj_elim_left fun ⟨h0, h1, h2, h3, h4, h5, h6⟩ => ?_
      exact pure_sepConj_intro_left
        ⟨h0, h1, Nat.le_trans h2 vg.slotBytes_le_maxVmaBytes, h3, h4, h5, h6⟩ (Entails.refl _))
    (fun rb rb' => by
      dsimp only [mmapAnonRwSpecAt, mmapAnonRwVmaSpecAt]
      exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_elim_left _ _)))
    (mmap_anon_rw_vma_at_atom_ok vg onExit pl hsym_ret hven_ret)

@[fn_spec "mmap"]
theorem mmap_anon_rw_at_sym_ok (vg : VaGranularity) {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    (hsym : pl.symAddr "mmap" = pl.atomAddr mmapAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none) :
    AbiCallOk onExit (pl.symAddr "mmap")
      (CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (mmapAnonRwSpecAt vg) := by
  rw [hsym]
  exact mmap_anon_rw_at_atom_ok vg onExit pl hsym_ret hven_ret

/-- `mmapAtom` satisfies `mmapAnonRwZeroVmaSpecAt vg`. -/
theorem mmap_anon_rw_zero_vma_at_atom_ok (vg : VaGranularity) (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none) :
    AbiCallOk onExit (pl.atomAddr mmapAtom.id)
      (CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (mmapAnonRwZeroVmaSpecAt vg) := by
  refine mmap_anon_v4_generic pl (mmapAnonRwZeroVmaSpecAt vg)
    (φ := fun rb => rb.x0 = 0#64 ∧ 0 < rb.x1.toNat ∧ Arm64.pageAlignUp rb.x1.toNat ≤ vg.maxVmaBytes ∧
      rb.x2.truncate 32 = 3#32 ∧
      (rb.x3.truncate 32 = 0x22#32 ∨ rb.x3.truncate 32 = 0x20022#32) ∧
      rb.x4.truncate 32 = 0xffffffff#32 ∧ rb.x5 = 0#64)
    (preR := fun rb => physMem (Arm64.pageAlignUp rb.x1.toNat) ∗ vaSlotsAt vg 2)
    (postR := fun rb base =>
      let pgLen := Arm64.pageAlignUp rb.x1.toNat
      ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
        base.toNat + pgLen ≤ USER_VA_LIMIT⌝ ∗
      ptsTo base .full (List.replicate pgLen 0#8) ∗ anonRange base pgLen ∗ vmaTokenAt vg base pgLen)
    3#32 hsym_ret hven_ret (Nat.le_refl _)
    (fun _ => by dsimp only [mmapAnonRwZeroVmaSpecAt]; exact Entails.refl _)
    (fun _ ⟨hx0, _, hmax, hprot, hflg, hfd, hoff⟩ =>
      ⟨hx0, le_user_va_limit_of_pageAlignUp_le_maxVma vg hmax, hprot, hflg, hfd, hoff⟩)
    (fun _ _ => inferInstance)
    (fun _ _ _ => inferInstance)
    (fun _ _ _ => by dsimp only [mmapAnonRwZeroVmaSpecAt]; exact Entails.refl _)
    (fun pc0 rb rbE hpc ⟨_, hpos, hmax, _, _, _, _⟩ hx8 _ hx1 hx2 hflg _ hx5 => by
      have hstep := Reaches.step_sys_mmap_anon_rw_zero_vma_max_at vg (onExit := onExit) (pc := pc0)
        (rb := rb) hpc hx8 (by rw [hx1]; exact hpos) (by rw [hx1]; exact hmax)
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
theorem mmap_anon_rw_zero_vma_at_sym_ok (vg : VaGranularity) {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    (hsym : pl.symAddr "mmap" = pl.atomAddr mmapAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none) :
    AbiCallOk onExit (pl.symAddr "mmap")
      (CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (mmapAnonRwZeroVmaSpecAt vg) := by
  rw [hsym]
  exact mmap_anon_rw_zero_vma_at_atom_ok vg onExit pl hsym_ret hven_ret

/-- `mmapAtom` satisfies `mmapAnonRwZeroSpecAt vg` (forgetting `vmaTokenAt vg`). -/
theorem mmap_anon_rw_zero_at_atom_ok (vg : VaGranularity) (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none) :
    AbiCallOk onExit (pl.atomAddr mmapAtom.id)
      (CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (mmapAnonRwZeroSpecAt vg) := by
  refine AbiCallOk.conseq (spec := mmapAnonRwZeroVmaSpecAt vg) (spec' := mmapAnonRwZeroSpecAt vg)
    (Nat.le_refl _)
    (fun rb => by
      dsimp only [mmapAnonRwZeroSpecAt, mmapAnonRwZeroVmaSpecAt]
      refine pure_sepConj_elim_left fun ⟨h0, h1, h2, h3, h4, h5, h6⟩ => ?_
      exact pure_sepConj_intro_left
        ⟨h0, h1, Nat.le_trans h2 vg.slotBytes_le_maxVmaBytes, h3, h4, h5, h6⟩ (Entails.refl _))
    (fun rb rb' => by
      dsimp only [mmapAnonRwZeroSpecAt, mmapAnonRwZeroVmaSpecAt]
      exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_elim_left _ _)))
    (mmap_anon_rw_zero_vma_at_atom_ok vg onExit pl hsym_ret hven_ret)

@[fn_spec "mmap"]
theorem mmap_anon_rw_zero_at_sym_ok (vg : VaGranularity) {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    (hsym : pl.symAddr "mmap" = pl.atomAddr mmapAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none) :
    AbiCallOk onExit (pl.symAddr "mmap")
      (CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (mmapAnonRwZeroSpecAt vg) := by
  rw [hsym]
  exact mmap_anon_rw_zero_at_atom_ok vg onExit pl hsym_ret hven_ret

/-- `mmapAtom` satisfies `mmapAnonRwZeroVmaLargeSpecAt vg k` (multi-slot large anonymous `mmap`). -/
theorem mmap_anon_rw_zero_vma_large_at_atom_ok (vg : VaGranularity) (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (k : Nat)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none) :
    AbiCallOk onExit (pl.atomAddr mmapAtom.id)
      (CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (mmapAnonRwZeroVmaLargeSpecAt vg k) := by
  refine mmap_anon_v4_generic pl (mmapAnonRwZeroVmaLargeSpecAt vg k)
    (φ := fun rb =>
      let pgLen := Arm64.pageAlignUp rb.x1.toNat
      rb.x0 = 0#64 ∧ 0 < rb.x1.toNat ∧ pgLen ≤ vg.maxLargeVmaBytes ∧
      vg.largeMmapReserve pgLen ≤ k + vmaTokenSlotCost vg pgLen ∧
      rb.x2.truncate 32 = 3#32 ∧
      (rb.x3.truncate 32 = 0x22#32 ∨ rb.x3.truncate 32 = 0x20022#32) ∧
      rb.x4.truncate 32 = 0xffffffff#32 ∧ rb.x5 = 0#64)
    (preR := fun rb =>
      let pgLen := Arm64.pageAlignUp rb.x1.toNat
      physMem pgLen ∗ vaSlotsAt vg (k + vmaTokenSlotCost vg pgLen))
    (postR := fun rb base =>
      let pgLen := Arm64.pageAlignUp rb.x1.toNat
      ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
        base.toNat + pgLen ≤ USER_VA_LIMIT⌝ ∗
      ptsTo base .full (List.replicate pgLen 0#8) ∗ anonRange base pgLen ∗
      vmaTokenAt vg base pgLen ∗ vaSlotsAt vg k)
    3#32 hsym_ret hven_ret (Nat.le_refl _)
    (fun _ => by dsimp only [mmapAnonRwZeroVmaLargeSpecAt]; exact Entails.refl _)
    (fun _ ⟨hx0, _, hmax, _, hprot, hflg, hfd, hoff⟩ =>
      ⟨hx0, le_user_va_limit_of_pageAlignUp_le_maxLarge vg hmax, hprot, hflg, hfd, hoff⟩)
    (fun _ _ => inferInstance)
    (fun _ _ _ => inferInstance)
    (fun _ _ _ => by dsimp only [mmapAnonRwZeroVmaLargeSpecAt]; exact Entails.refl _)
    (fun pc0 rb rbE hpc ⟨_, hpos, hmax, hres, _, _, _, _⟩ hx8 _ hx1 hx2 hflg _ hx5 => by
      have hstep := Reaches.step_sys_mmap_anon_rw_zero_vma_large_at vg (onExit := onExit)
        (pc := pc0) (rb := rb) (k := k) hpc hx8 (by rw [hx1]; exact hpos)
        (by rw [hx1]; exact hmax) (by simpa [MMAP_PROT_RW] using hx2) hflg hx5
        (by rw [hx1]; exact hres)
      dsimp only at hstep
      refine Reaches.mono_post (fun pc' => sepConj_mono_right _ (sepExists_elim fun base =>
        pure_sepConj_elim_left fun ⟨hmin, hpg, hlim⟩ => ?_))
        (Reaches.mono_pre (by dsimp only; rw [hx1]; sep_perm) hstep)
      rw [hx1] at hlim
      refine Entails.trans ?_ (sepExists_intro _ base)
      refine pure_sepConj_intro_left ⟨hmin, Nat.le_trans (Nat.le_add_right _ _) hlim⟩ ?_
      rw [hx1]
      exact sepConj_mono_right _ (pure_sepConj_intro_left ⟨hmin, hpg, hlim⟩ (Entails.refl _)))

@[fn_spec "mmap"]
theorem mmap_anon_rw_zero_vma_large_at_sym_ok (vg : VaGranularity) {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (k : Nat)
    (hsym : pl.symAddr "mmap" = pl.atomAddr mmapAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none) :
    AbiCallOk onExit (pl.symAddr "mmap")
      (CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (mmapAnonRwZeroVmaLargeSpecAt vg k) := by
  rw [hsym]
  exact mmap_anon_rw_zero_vma_large_at_atom_ok vg onExit pl k hsym_ret hven_ret

/-- `mmapAtom` satisfies `mmapAnonProtNoneSpecAt vg`. -/
theorem mmap_anon_protNone_at_atom_ok (vg : VaGranularity) (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none) :
    AbiCallOk onExit (pl.atomAddr mmapAtom.id)
      (CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (mmapAnonProtNoneSpecAt vg) := by
  refine mmap_anon_v4_generic pl (mmapAnonProtNoneSpecAt vg)
    (φ := fun rb => rb.x0 = 0#64 ∧ 0 < rb.x1.toNat ∧ Arm64.pageAlignUp rb.x1.toNat ≤ vg.slotBytes ∧
      rb.x2.truncate 32 = 0#32 ∧
      (rb.x3.truncate 32 = 0x22#32 ∨ rb.x3.truncate 32 = 0x20022#32) ∧
      rb.x4.truncate 32 = 0xffffffff#32 ∧ rb.x5 = 0#64)
    (preR := fun _ => vaSlotsAt vg 2)
    (postR := fun rb base =>
      let pgLen := Arm64.pageAlignUp rb.x1.toNat
      ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
        base.toNat + pgLen ≤ USER_VA_LIMIT⌝ ∗
      protNoneRange base pgLen ∗ anonRange base pgLen)
    0#32 hsym_ret hven_ret (Nat.le_refl _)
    (fun _ => by dsimp only [mmapAnonProtNoneSpecAt]; exact Entails.refl _)
    (fun _ ⟨hx0, _, hslot, hprot, hflg, hfd, hoff⟩ =>
      ⟨hx0, le_user_va_limit_of_pageAlignUp_le_slot vg hslot, hprot, hflg, hfd, hoff⟩)
    (fun _ _ => inferInstance)
    (fun _ _ _ => inferInstance)
    (fun _ _ _ => by dsimp only [mmapAnonProtNoneSpecAt]; exact Entails.refl _)
    (fun pc0 rb rbE hpc ⟨_, hpos, hslot, _, _, _, _⟩ hx8 _ hx1 hx2 hflg _ hx5 => by
      have hstep := Reaches.step_sys_mmap_anon_protNone_at vg (onExit := onExit) (pc := pc0)
        (rb := rb) hpc hx8 (by rw [hx1]; exact hpos) (by rw [hx1]; exact hslot)
        (by simpa [MMAP_PROT_NONE] using hx2) hflg hx5
      dsimp only at hstep
      refine Reaches.mono_post (fun pc' => sepConj_mono_right _ (sepExists_elim fun base =>
        pure_sepConj_elim_left fun ⟨hmin, hpg, hlim⟩ => ?_))
        (Reaches.mono_pre (by sep_perm) hstep)
      rw [hx1] at hlim
      refine Entails.trans ?_ (sepExists_intro _ base)
      refine pure_sepConj_intro_left ⟨hmin, Nat.le_trans (Nat.le_add_right _ _) hlim⟩ ?_
      rw [hx1]
      exact sepConj_mono_right _ (pure_sepConj_intro_left ⟨hmin, hpg, hlim⟩ (Entails.refl _)))

@[fn_spec "mmap"]
theorem mmap_anon_protNone_at_sym_ok (vg : VaGranularity) {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    (hsym : pl.symAddr "mmap" = pl.atomAddr mmapAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none) :
    AbiCallOk onExit (pl.symAddr "mmap")
      (CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (mmapAnonProtNoneSpecAt vg) := by
  rw [hsym]
  exact mmap_anon_protNone_at_atom_ok vg onExit pl hsym_ret hven_ret

/-! ## 2. `munmap` Granularity-Parameterized Contracts -/

/-- `munmapAtom` satisfies `munmapVmaSpecAt vg P_mem refund`. -/
theorem munmap_vma_at_atom_ok (vg : VaGranularity) (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (P_mem : SepProp) (refund : Nat)
    (hsym_vw : pl.symAddr "__vm_wait" = pl.atomAddr vm_waitAtom.id)
    (hndef_vw : pl.undefWeak "__vm_wait" = false)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_vw : pl.veneerAt munmapAtom.id 0x14 = none)
    (hven_ret : pl.veneerAt munmapAtom.id 0x28 = none) :
    AbiCallOk onExit (pl.atomAddr munmapAtom.id)
      (CodeAtomLoaded munmapAtom pl ∗ CodeAtomLoaded vm_waitAtom pl ∗
        CodeAtomLoaded syscall_retAtom pl)
      (munmapVmaSpecAt vg P_mem refund) := by
  refine munmap_v4_generic pl (munmapVmaSpecAt vg P_mem refund)
    (φ := fun rb => rb.x0.toNat % PAGE_SIZE = 0 ∧ 0 < rb.x1.toNat ∧
      rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT ∧
      MunmapRegion P_mem rb.x0 (Arm64.pageAlignUp rb.x1.toNat) refund)
    (preR := fun rb => P_mem ∗ vmaTokenAt vg rb.x0 (Arm64.pageAlignUp rb.x1.toNat))
    (postR := fun _ => physMem refund ∗ vaSlotsAt vg 2)
    hsym_vw hndef_vw hsym_ret hven_vw hven_ret (Nat.le_refl _)
    (fun _ => by dsimp only [munmapVmaSpecAt]; exact Entails.refl _)
    (fun _ ⟨_, _, _, hreg⟩ => @sepNoTpidr_sepConj _ _ (MunmapRegion.sepNoTpidr hreg) inferInstance)
    (fun _ _ => inferInstance)
    (fun _ _ _ => by dsimp only [munmapVmaSpecAt]; exact Entails.refl _)
    (fun pc0 rb rbE hpc ⟨hpg, hlen_pos, hlim, hreg⟩ hx8 hx0 hx1 => by
      have hstep := Reaches.step_sys_munmap_vma_at vg (onExit := onExit) (pc := pc0) (rb := rb)
        (P := P_mem) (refund := refund) hpc hx8
        (by rw [hx0]; exact hpg) (by rw [hx1]; exact hlen_pos)
        (by rw [hx0, hx1]; exact hlim) (by rw [hx0, hx1]; exact hreg)
      dsimp only at hstep
      exact Reaches.mono_pre (by rw [hx0, hx1]; sep_perm)
        (Reaches.mono_post (fun _ => by sep_perm) hstep))

@[fn_spec "munmap"]
theorem munmap_vma_at_sym_ok (vg : VaGranularity) {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (P_mem : SepProp) (refund : Nat)
    (hsym : pl.symAddr "munmap" = pl.atomAddr munmapAtom.id)
    (hsym_vw : pl.symAddr "__vm_wait" = pl.atomAddr vm_waitAtom.id)
    (hndef_vw : pl.undefWeak "__vm_wait" = false)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_vw : pl.veneerAt munmapAtom.id 0x14 = none)
    (hven_ret : pl.veneerAt munmapAtom.id 0x28 = none) :
    AbiCallOk onExit (pl.symAddr "munmap")
      (CodeAtomLoaded munmapAtom pl ∗ CodeAtomLoaded vm_waitAtom pl ∗
        CodeAtomLoaded syscall_retAtom pl)
      (munmapVmaSpecAt vg P_mem refund) := by
  rw [hsym]
  exact munmap_vma_at_atom_ok vg onExit pl P_mem refund hsym_vw hndef_vw hsym_ret hven_vw hven_ret

/-- `munmapAtom` satisfies `munmapVmaExactSpecAt vg P_mem refund` (refunding exact
    `vmaTokenSlotCost vg pgLen` slots). -/
theorem munmap_vma_exact_at_atom_ok (vg : VaGranularity) (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (P_mem : SepProp) (refund : Nat)
    (hsym_vw : pl.symAddr "__vm_wait" = pl.atomAddr vm_waitAtom.id)
    (hndef_vw : pl.undefWeak "__vm_wait" = false)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_vw : pl.veneerAt munmapAtom.id 0x14 = none)
    (hven_ret : pl.veneerAt munmapAtom.id 0x28 = none) :
    AbiCallOk onExit (pl.atomAddr munmapAtom.id)
      (CodeAtomLoaded munmapAtom pl ∗ CodeAtomLoaded vm_waitAtom pl ∗
        CodeAtomLoaded syscall_retAtom pl)
      (munmapVmaExactSpecAt vg P_mem refund) := by
  refine munmap_v4_generic pl (munmapVmaExactSpecAt vg P_mem refund)
    (φ := fun rb => rb.x0.toNat % PAGE_SIZE = 0 ∧ 0 < rb.x1.toNat ∧
      rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT ∧
      MunmapRegion P_mem rb.x0 (Arm64.pageAlignUp rb.x1.toNat) refund)
    (preR := fun rb => P_mem ∗ vmaTokenAt vg rb.x0 (Arm64.pageAlignUp rb.x1.toNat))
    (postR := fun rb => physMem refund ∗ vaSlotsAt vg (vmaTokenSlotCost vg (Arm64.pageAlignUp rb.x1.toNat)))
    hsym_vw hndef_vw hsym_ret hven_vw hven_ret (Nat.le_refl _)
    (fun _ => by dsimp only [munmapVmaExactSpecAt]; exact Entails.refl _)
    (fun _ ⟨_, _, _, hreg⟩ => @sepNoTpidr_sepConj _ _ (MunmapRegion.sepNoTpidr hreg) inferInstance)
    (fun _ _ => inferInstance)
    (fun _ _ _ => by dsimp only [munmapVmaExactSpecAt]; exact Entails.refl _)
    (fun pc0 rb rbE hpc ⟨hpg, hlen_pos, hlim, hreg⟩ hx8 hx0 hx1 => by
      have hstep := Reaches.step_sys_munmap_vma_exact_at vg (onExit := onExit) (pc := pc0)
        (rb := rb) (P := P_mem) (refund := refund) hpc hx8
        (by rw [hx0]; exact hpg) (by rw [hx1]; exact hlen_pos)
        (by rw [hx0, hx1]; exact hlim) (by rw [hx0, hx1]; exact hreg)
      dsimp only at hstep
      exact Reaches.mono_pre (by rw [hx0, hx1]; sep_perm)
        (Reaches.mono_post (fun _ => by rw [hx1]; sep_perm) hstep))

@[fn_spec "munmap"]
theorem munmap_vma_exact_at_sym_ok (vg : VaGranularity) {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (P_mem : SepProp) (refund : Nat)
    (hsym : pl.symAddr "munmap" = pl.atomAddr munmapAtom.id)
    (hsym_vw : pl.symAddr "__vm_wait" = pl.atomAddr vm_waitAtom.id)
    (hndef_vw : pl.undefWeak "__vm_wait" = false)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_vw : pl.veneerAt munmapAtom.id 0x14 = none)
    (hven_ret : pl.veneerAt munmapAtom.id 0x28 = none) :
    AbiCallOk onExit (pl.symAddr "munmap")
      (CodeAtomLoaded munmapAtom pl ∗ CodeAtomLoaded vm_waitAtom pl ∗
        CodeAtomLoaded syscall_retAtom pl)
      (munmapVmaExactSpecAt vg P_mem refund) := by
  rw [hsym]
  exact munmap_vma_exact_at_atom_ok vg onExit pl P_mem refund hsym_vw hndef_vw hsym_ret hven_vw hven_ret

/-! ## 3. `mremap` Granularity-Parameterized Contracts -/

/-- `mremapAtom` satisfies `mremapMaymoveSpecAt vg bs`. -/
theorem mremap_maymove_at_atom_ok (vg : VaGranularity) (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (bs : List (BitVec 8))
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hsym_errno : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id)
    (hven_ret : pl.veneerAt mremapAtom.id 0x34 = none)
    (hven_errno : pl.veneerAt syscall_retAtom.id 0x24 = none) :
    AbiCallOk onExit (pl.atomAddr mremapAtom.id)
      (CodeAtomLoaded mremapAtom pl ∗
        (CodeAtomLoaded syscall_retAtom pl ∗ CodeAtomLoaded errno_locationAtom pl))
      (mremapMaymoveSpecAt vg bs) := by
  let oldAligned (rb : MachineRegs) := Arm64.pageAlignUp rb.x1.toNat
  let newAligned (rb : MachineRegs) := Arm64.pageAlignUp rb.x2.toNat
  let preRes (rb : MachineRegs) : SepProp :=
    ptsTo rb.x0 .full bs ∗
    ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned rb - bs.length) ∗
    anonRange rb.x0 (oldAligned rb) ∗
    physMem (newAligned rb - oldAligned rb) ∗
    vaSlotsAt vg 2
  refine mremap_v4_generic pl (mremapMaymoveSpecAt vg bs)
    (φ := fun rb => rb.x0.toNat % PAGE_SIZE = 0 ∧ 0 < rb.x1.toNat ∧ 0 < rb.x2.toNat ∧
      oldAligned rb ≤ newAligned rb ∧ newAligned rb ≤ vg.slotBytes ∧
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
    (fun rb => by dsimp only [mremapMaymoveSpecAt, preRes, oldAligned, newAligned]; sep_perm)
    (fun rb ⟨_, _, _, _, hslot, _, _, hflags⟩ =>
      ⟨le_user_va_limit_of_pageAlignUp_le_slot vg hslot, hflags⟩)
    (fun rb rb' _ => by
      dsimp only [mremapMaymoveSpecAt, oldAligned, newAligned]
      refine Entails.trans (by sep_perm : (ErrnoOwn ∗ _) ⊢ ErrnoOwn ∗ _) ?_
      exact sepConj_mono_right ErrnoOwn (sepOr_intro_left _ _))
    (fun rb rb' _ hx0 => by
      dsimp only [mremapMaymoveSpecAt, preRes, oldAligned, newAligned]
      refine sepConj_mono_right ErrnoOwn ?_
      exact Entails.trans (pure_sepConj_intro_left hx0 (Entails.refl _)) (sepOr_intro_right _ _))
    (fun pc0 rb rbE hpc ⟨hpg, hold_pos, hnew_pos, hgrow, hslot, hold_lim, hbs_le, _⟩
        hx8 hx0 hx1 hx2 hx3 _ => by
      have hstep := Reaches.step_sys_mremap_maymove_at vg (onExit := onExit) (pc := pc0) (rb := rb)
        (bs := bs) hpc hx8 (by simpa [MREMAP_MAYMOVE] using hx3)
        (by rw [hx0]; exact hpg) (by rw [hx1]; exact hold_pos) (by rw [hx2]; exact hnew_pos)
        (by rw [hx1, hx2]; exact hgrow) (by rw [hx2]; exact hslot)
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
theorem mremap_maymove_at_sym_ok (vg : VaGranularity) {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (bs : List (BitVec 8))
    (hsym : pl.symAddr "mremap" = pl.atomAddr mremapAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hsym_errno : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id)
    (hven_ret : pl.veneerAt mremapAtom.id 0x34 = none)
    (hven_errno : pl.veneerAt syscall_retAtom.id 0x24 = none) :
    AbiCallOk onExit (pl.symAddr "mremap")
      (CodeAtomLoaded mremapAtom pl ∗
        (CodeAtomLoaded syscall_retAtom pl ∗ CodeAtomLoaded errno_locationAtom pl))
      (mremapMaymoveSpecAt vg bs) := by
  rw [hsym]
  exact mremap_maymove_at_atom_ok vg onExit pl bs hsym_ret hsym_errno hven_ret hven_errno

/-- `mremapAtom` satisfies `mremapMaymoveVmaSpecAt vg bs`. -/
theorem mremap_maymove_vma_at_atom_ok (vg : VaGranularity) (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (bs : List (BitVec 8))
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hsym_errno : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id)
    (hven_ret : pl.veneerAt mremapAtom.id 0x34 = none)
    (hven_errno : pl.veneerAt syscall_retAtom.id 0x24 = none) :
    AbiCallOk onExit (pl.atomAddr mremapAtom.id)
      (CodeAtomLoaded mremapAtom pl ∗
        (CodeAtomLoaded syscall_retAtom pl ∗ CodeAtomLoaded errno_locationAtom pl))
      (mremapMaymoveVmaSpecAt vg bs) := by
  let oldAligned (rb : MachineRegs) := Arm64.pageAlignUp rb.x1.toNat
  let newAligned (rb : MachineRegs) := Arm64.pageAlignUp rb.x2.toNat
  let preRes (rb : MachineRegs) : SepProp :=
    ptsTo rb.x0 .full bs ∗
    ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned rb - bs.length) ∗
    anonRange rb.x0 (oldAligned rb) ∗
    vmaTokenAt vg rb.x0 (oldAligned rb) ∗
    physMem (newAligned rb - oldAligned rb) ∗
    vaSlotsAt vg 2
  refine mremap_v4_generic pl (mremapMaymoveVmaSpecAt vg bs)
    (φ := fun rb => rb.x0.toNat % PAGE_SIZE = 0 ∧ 0 < rb.x1.toNat ∧ 0 < rb.x2.toNat ∧
      oldAligned rb ≤ newAligned rb ∧ newAligned rb ≤ vg.maxVmaBytes ∧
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
      vmaTokenAt vg newBase (newAligned rb) ∗
      vaSlotsAt vg 2)
    (postErr := preRes)
    hsym_ret hsym_errno hven_ret hven_errno (Nat.le_refl _)
    (fun rb => by dsimp only [mremapMaymoveVmaSpecAt, preRes, oldAligned, newAligned]; sep_perm)
    (fun rb ⟨_, _, _, _, hmax, _, _, hflags⟩ =>
      ⟨le_user_va_limit_of_pageAlignUp_le_maxVma vg hmax, hflags⟩)
    (fun rb rb' _ => by
      dsimp only [mremapMaymoveVmaSpecAt, oldAligned, newAligned]
      refine Entails.trans (by sep_perm : (ErrnoOwn ∗ _) ⊢ ErrnoOwn ∗ _) ?_
      exact sepConj_mono_right ErrnoOwn (sepOr_intro_left _ _))
    (fun rb rb' _ hx0 => by
      dsimp only [mremapMaymoveVmaSpecAt, preRes, oldAligned, newAligned]
      refine sepConj_mono_right ErrnoOwn ?_
      exact Entails.trans (pure_sepConj_intro_left hx0 (Entails.refl _)) (sepOr_intro_right _ _))
    (fun pc0 rb rbE hpc ⟨hpg, hold_pos, hnew_pos, hgrow, hmax, hold_lim, hbs_le, _⟩
        hx8 hx0 hx1 hx2 hx3 _ => by
      have hstep := Reaches.step_sys_mremap_maymove_vma_max_at vg (onExit := onExit) (pc := pc0)
        (rb := rb) (bs := bs) hpc hx8 (by simpa [MREMAP_MAYMOVE] using hx3)
        (by rw [hx0]; exact hpg) (by rw [hx1]; exact hold_pos) (by rw [hx2]; exact hnew_pos)
        (by rw [hx1, hx2]; exact hgrow) (by rw [hx2]; exact hmax)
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
theorem mremap_maymove_vma_at_sym_ok (vg : VaGranularity) {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (bs : List (BitVec 8))
    (hsym : pl.symAddr "mremap" = pl.atomAddr mremapAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hsym_errno : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id)
    (hven_ret : pl.veneerAt mremapAtom.id 0x34 = none)
    (hven_errno : pl.veneerAt syscall_retAtom.id 0x24 = none) :
    AbiCallOk onExit (pl.symAddr "mremap")
      (CodeAtomLoaded mremapAtom pl ∗
        (CodeAtomLoaded syscall_retAtom pl ∗ CodeAtomLoaded errno_locationAtom pl))
      (mremapMaymoveVmaSpecAt vg bs) := by
  rw [hsym]
  exact mremap_maymove_vma_at_atom_ok vg onExit pl bs hsym_ret hsym_errno hven_ret hven_errno

/-- `mremapAtom` satisfies `mremapMaymoveVmaLargeSpecAt vg bs k`. -/
theorem mremap_maymove_vma_large_at_atom_ok (vg : VaGranularity) (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (bs : List (BitVec 8)) (k : Nat)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hsym_errno : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id)
    (hven_ret : pl.veneerAt mremapAtom.id 0x34 = none)
    (hven_errno : pl.veneerAt syscall_retAtom.id 0x24 = none) :
    AbiCallOk onExit (pl.atomAddr mremapAtom.id)
      (CodeAtomLoaded mremapAtom pl ∗
        (CodeAtomLoaded syscall_retAtom pl ∗ CodeAtomLoaded errno_locationAtom pl))
      (mremapMaymoveVmaLargeSpecAt vg bs k) := by
  let oldAligned (rb : MachineRegs) := Arm64.pageAlignUp rb.x1.toNat
  let newAligned (rb : MachineRegs) := Arm64.pageAlignUp rb.x2.toNat
  let delta (rb : MachineRegs) := vmaTokenSlotCost vg (newAligned rb) - vmaTokenSlotCost vg (oldAligned rb)
  let preRes (rb : MachineRegs) : SepProp :=
    ptsTo rb.x0 .full bs ∗
    ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned rb - bs.length) ∗
    anonRange rb.x0 (oldAligned rb) ∗
    vmaTokenAt vg rb.x0 (oldAligned rb) ∗
    physMem (newAligned rb - oldAligned rb) ∗
    vaSlotsAt vg (k + delta rb)
  refine mremap_v4_generic pl (mremapMaymoveVmaLargeSpecAt vg bs k)
    (φ := fun rb => rb.x0.toNat % PAGE_SIZE = 0 ∧ 0 < rb.x1.toNat ∧ 0 < rb.x2.toNat ∧
      oldAligned rb ≤ newAligned rb ∧ newAligned rb ≤ vg.maxLargeVmaBytes ∧
      2 ≤ k + delta rb ∧ vg.largeMmapReserve (newAligned rb) ≤ k + delta rb ∧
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
      vmaTokenAt vg newBase (newAligned rb) ∗
      vaSlotsAt vg k)
    (postErr := preRes)
    hsym_ret hsym_errno hven_ret hven_errno (Nat.le_refl _)
    (fun rb => by dsimp only [mremapMaymoveVmaLargeSpecAt, preRes, oldAligned, newAligned, delta]; sep_perm)
    (fun rb ⟨_, _, _, _, hmax, _, _, _, _, hflags⟩ =>
      ⟨le_user_va_limit_of_pageAlignUp_le_maxLarge vg hmax, hflags⟩)
    (fun rb rb' _ => by
      dsimp only [mremapMaymoveVmaLargeSpecAt, oldAligned, newAligned, delta]
      refine Entails.trans (by sep_perm : (ErrnoOwn ∗ _) ⊢ ErrnoOwn ∗ _) ?_
      exact sepConj_mono_right ErrnoOwn (sepOr_intro_left _ _))
    (fun rb rb' _ hx0 => by
      dsimp only [mremapMaymoveVmaLargeSpecAt, preRes, oldAligned, newAligned, delta]
      refine sepConj_mono_right ErrnoOwn ?_
      exact Entails.trans (pure_sepConj_intro_left hx0 (Entails.refl _)) (sepOr_intro_right _ _))
    (fun pc0 rb rbE hpc ⟨hpg, hold_pos, hnew_pos, hgrow, hmax, hk2, hres, hold_lim, hbs_le, _⟩
        hx8 hx0 hx1 hx2 hx3 _ => by
      have hk_pos : 0 < k + (vmaTokenSlotCost vg (Arm64.pageAlignUp rb.x2.toNat) -
          vmaTokenSlotCost vg (Arm64.pageAlignUp rb.x1.toNat)) := by
        rw [hx1, hx2]; dsimp only [delta, oldAligned, newAligned] at hk2; omega
      have hstep := Reaches.step_sys_mremap_maymove_vma_large_at vg (onExit := onExit) (pc := pc0)
        (rb := rb) (bs := bs) (k := k) hpc hx8 (by simpa [MREMAP_MAYMOVE] using hx3)
        (by rw [hx0]; exact hpg) (by rw [hx1]; exact hold_pos) (by rw [hx2]; exact hnew_pos)
        (by rw [hx1, hx2]; exact hgrow) (by rw [hx2]; exact hmax) hk_pos
        (by rw [hx1, hx2]; exact hres) (by rw [hx0, hx1]; exact hold_lim)
        (by rw [hx1]; exact hbs_le)
      dsimp only at hstep
      refine Reaches.mono_post (fun pc' => sepConj_mono_right _ (sepOr_elim ?_ ?_))
        (Reaches.mono_pre (by
          dsimp only [preRes, oldAligned, newAligned, delta]; rw [hx0, hx1, hx2]; sep_perm) hstep)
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
        exact pure_sepConj_intro_left hnlt
          (by dsimp only [preRes, oldAligned, newAligned, delta]; sep_perm))

@[fn_spec "mremap"]
theorem mremap_maymove_vma_large_at_sym_ok (vg : VaGranularity) {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (bs : List (BitVec 8)) (k : Nat)
    (hsym : pl.symAddr "mremap" = pl.atomAddr mremapAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hsym_errno : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id)
    (hven_ret : pl.veneerAt mremapAtom.id 0x34 = none)
    (hven_errno : pl.veneerAt syscall_retAtom.id 0x24 = none) :
    AbiCallOk onExit (pl.symAddr "mremap")
      (CodeAtomLoaded mremapAtom pl ∗
        (CodeAtomLoaded syscall_retAtom pl ∗ CodeAtomLoaded errno_locationAtom pl))
      (mremapMaymoveVmaLargeSpecAt vg bs k) := by
  rw [hsym]
  exact mremap_maymove_vma_large_at_atom_ok vg onExit pl bs k hsym_ret hsym_errno hven_ret hven_errno

/-! ## 4. `MuslAllocDepsIfaceAt` & `MuslAllocVmaDepsIfaceAt` Instantiations -/

/-- Instantiate `MuslAllocDepsIfaceAt vg onExit pl` over `MuslAllocDepsCtx pl`. -/
def muslAllocDepsIfaceAt (vg : VaGranularity) (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hsym_errno : pl.symAddr "__errno_location" = pl.atomAddr errno_locationAtom.id := by rfl)
    (hsym_errno_alias : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id := by rfl)
    (hsym_lock : pl.symAddr "__lock" = pl.atomAddr lockAtom.id := by rfl)
    (hsym_unlock : pl.symAddr "__unlock" = pl.atomAddr unlockAtom.id := by rfl)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id := by rfl)
    (hsym_vw : pl.symAddr "__vm_wait" = pl.atomAddr vm_waitAtom.id := by rfl)
    (hndef_vw : pl.undefWeak "__vm_wait" = false := by rfl)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id := by rfl)
    (hsym_mmap : pl.symAddr "mmap" = pl.atomAddr mmapAtom.id := by rfl)
    (hsym_mprotect : pl.symAddr "mprotect" = pl.atomAddr mprotectAtom.id := by rfl)
    (hsym_munmap : pl.symAddr "munmap" = pl.atomAddr munmapAtom.id := by rfl)
    (hsym_mremap : pl.symAddr "mremap" = pl.atomAddr mremapAtom.id := by rfl)
    (hven_mmap_ret : pl.veneerAt mmapAtom.id 0x78 = none := by rfl)
    (hven_mmap_vw : pl.veneerAt mmapAtom.id 0xac = none := by rfl)
    (hven_mprotect_ret : pl.veneerAt mprotectAtom.id 0x3c = none := by rfl)
    (hven_munmap_vw : pl.veneerAt munmapAtom.id 0x14 = none := by rfl)
    (hven_munmap_ret : pl.veneerAt munmapAtom.id 0x28 = none := by rfl)
    (hven_mremap_ret : pl.veneerAt mremapAtom.id 0x34 = none := by rfl)
    (hven_syscall_ret_errno : pl.veneerAt syscall_retAtom.id 0x24 = none := by rfl) :
    MuslAllocDepsIfaceAt vg onExit pl where
  Ctx := MuslAllocDepsCtx pl
  errno_location_ok tp := AbiCallOk.mono_ctx (by unfold MuslAllocDepsCtx; sep_cancel) (errno_location_sym_ok tp hsym_errno)
  lock_ok dqLibc := AbiCallOk.mono_ctx (by unfold MuslAllocDepsCtx; sep_cancel) (lock_sym_ok dqLibc hsym_lock)
  unlock_ok dqLock := AbiCallOk.mono_ctx (by unfold MuslAllocDepsCtx; sep_cancel) (unlock_sym_ok dqLock hsym_unlock)
  memcpy_uninit_ok dq srcBs := AbiCallOk.mono_ctx (by unfold MuslAllocDepsCtx; sep_cancel) (memcpy_uninit_sym_ok dq srcBs hsym_memcpy)
  memcpy_ok dq dstBs srcBs := AbiCallOk.mono_ctx (by unfold MuslAllocDepsCtx; sep_cancel) (memcpy_sym_ok dq dstBs srcBs hsym_memcpy)
  mmap_anon_rw_ok := AbiCallOk.mono_ctx (by unfold MuslAllocDepsCtx; sep_cancel) (mmap_anon_rw_at_sym_ok vg hsym_mmap hsym_ret hven_mmap_ret)
  mmap_anon_rw_zero_ok := AbiCallOk.mono_ctx (by unfold MuslAllocDepsCtx; sep_cancel) (mmap_anon_rw_zero_at_sym_ok vg hsym_mmap hsym_ret hven_mmap_ret)
  mmap_anon_protNone_ok := AbiCallOk.mono_ctx (by unfold MuslAllocDepsCtx; sep_cancel) (mmap_anon_protNone_at_sym_ok vg hsym_mmap hsym_ret hven_mmap_ret)
  mmap_anon_protNone_flex_ok _ extraSlots := AbiCallOk.mono_ctx (by unfold MuslAllocDepsCtx; sep_cancel) (mmap_anon_protNone_flex_sym_ok extraSlots hsym_mmap hsym_ret hven_mmap_ret)
  mmap_fixed_protNone_ok P refund := AbiCallOk.mono_ctx (by unfold MuslAllocDepsCtx; sep_cancel)
    (mmap_fixed_protNone_sym_ok P refund hsym_mmap hsym_vw hndef_vw hsym_ret hven_mmap_vw hven_mmap_ret)
  mprotect_uninit_to_protNone_ok dqLibc := AbiCallOk.mono_ctx (by unfold MuslAllocDepsCtx; sep_cancel)
    (mprotect_uninit_to_protNone_sym_ok dqLibc hsym_mprotect hsym_ret hven_mprotect_ret)
  mprotect_protNone_to_uninit_ok dqLibc := AbiCallOk.mono_ctx (by unfold MuslAllocDepsCtx; sep_cancel)
    (mprotect_protNone_to_uninit_sym_ok dqLibc hsym_mprotect hsym_ret hven_mprotect_ret)
  munmap_ok P refund := AbiCallOk.mono_ctx (by unfold MuslAllocDepsCtx; sep_cancel)
    (munmap_sym_ok P refund hsym_munmap hsym_vw hndef_vw hsym_ret hven_munmap_vw hven_munmap_ret)
  mremap_maymove_ok bs := AbiCallOk.mono_ctx (by unfold MuslAllocDepsCtx; sep_cancel)
    (mremap_maymove_at_sym_ok vg bs hsym_mremap hsym_ret hsym_errno_alias hven_mremap_ret hven_syscall_ret_errno)

@[simp] theorem muslAllocDepsIfaceAt_ctx (vg : VaGranularity) (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {e1 e2 lk ul mc vw nvw rt mm mp mu mr v1 v2 v3 v4 v5 v6 v7} :
    (muslAllocDepsIfaceAt vg onExit pl e1 e2 lk ul mc vw nvw rt mm mp mu mr v1 v2 v3 v4 v5 v6 v7).Ctx =
      MuslAllocDepsCtx pl := by unfold muslAllocDepsIfaceAt; rfl

/-- Alias of `muslAllocDepsIfaceAt` matching `mkMuslAllocDeps` naming. -/
def mkMuslAllocDepsAt (vg : VaGranularity) (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hsym_errno : pl.symAddr "__errno_location" = pl.atomAddr errno_locationAtom.id := by rfl)
    (hsym_errno_alias : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id := by rfl)
    (hsym_lock : pl.symAddr "__lock" = pl.atomAddr lockAtom.id := by rfl)
    (hsym_unlock : pl.symAddr "__unlock" = pl.atomAddr unlockAtom.id := by rfl)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id := by rfl)
    (hsym_vw : pl.symAddr "__vm_wait" = pl.atomAddr vm_waitAtom.id := by rfl)
    (hndef_vw : pl.undefWeak "__vm_wait" = false := by rfl)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id := by rfl)
    (hsym_mmap : pl.symAddr "mmap" = pl.atomAddr mmapAtom.id := by rfl)
    (hsym_mprotect : pl.symAddr "mprotect" = pl.atomAddr mprotectAtom.id := by rfl)
    (hsym_munmap : pl.symAddr "munmap" = pl.atomAddr munmapAtom.id := by rfl)
    (hsym_mremap : pl.symAddr "mremap" = pl.atomAddr mremapAtom.id := by rfl)
    (hven_mmap_ret : pl.veneerAt mmapAtom.id 0x78 = none := by rfl)
    (hven_mmap_vw : pl.veneerAt mmapAtom.id 0xac = none := by rfl)
    (hven_mprotect_ret : pl.veneerAt mprotectAtom.id 0x3c = none := by rfl)
    (hven_munmap_vw : pl.veneerAt munmapAtom.id 0x14 = none := by rfl)
    (hven_munmap_ret : pl.veneerAt munmapAtom.id 0x28 = none := by rfl)
    (hven_mremap_ret : pl.veneerAt mremapAtom.id 0x34 = none := by rfl)
    (hven_syscall_ret_errno : pl.veneerAt syscall_retAtom.id 0x24 = none := by rfl) :
    MuslAllocDepsIfaceAt vg onExit pl :=
  muslAllocDepsIfaceAt vg onExit pl hsym_errno hsym_errno_alias hsym_lock hsym_unlock hsym_memcpy
    hsym_vw hndef_vw hsym_ret hsym_mmap hsym_mprotect hsym_munmap hsym_mremap hven_mmap_ret
    hven_mmap_vw hven_mprotect_ret hven_munmap_vw hven_munmap_ret hven_mremap_ret hven_syscall_ret_errno

@[simp] theorem mkMuslAllocDepsAt_ctx (vg : VaGranularity) (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {e1 e2 lk ul mc vw nvw rt mm mp mu mr v1 v2 v3 v4 v5 v6 v7} :
    (mkMuslAllocDepsAt vg onExit pl e1 e2 lk ul mc vw nvw rt mm mp mu mr v1 v2 v3 v4 v5 v6 v7).Ctx =
      MuslAllocDepsCtx pl := by unfold mkMuslAllocDepsAt muslAllocDepsIfaceAt; rfl

/-- Instantiate `MuslAllocVmaDepsIfaceAt vg onExit pl` over `MuslAllocDepsCtx pl`. -/
def muslAllocVmaDepsIfaceAt (vg : VaGranularity) (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hsym_errno : pl.symAddr "__errno_location" = pl.atomAddr errno_locationAtom.id := by rfl)
    (hsym_errno_alias : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id := by rfl)
    (hsym_lock : pl.symAddr "__lock" = pl.atomAddr lockAtom.id := by rfl)
    (hsym_unlock : pl.symAddr "__unlock" = pl.atomAddr unlockAtom.id := by rfl)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id := by rfl)
    (hsym_vw : pl.symAddr "__vm_wait" = pl.atomAddr vm_waitAtom.id := by rfl)
    (hndef_vw : pl.undefWeak "__vm_wait" = false := by rfl)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id := by rfl)
    (hsym_mmap : pl.symAddr "mmap" = pl.atomAddr mmapAtom.id := by rfl)
    (hsym_mprotect : pl.symAddr "mprotect" = pl.atomAddr mprotectAtom.id := by rfl)
    (hsym_munmap : pl.symAddr "munmap" = pl.atomAddr munmapAtom.id := by rfl)
    (hsym_mremap : pl.symAddr "mremap" = pl.atomAddr mremapAtom.id := by rfl)
    (hven_mmap_ret : pl.veneerAt mmapAtom.id 0x78 = none := by rfl)
    (hven_mmap_vw : pl.veneerAt mmapAtom.id 0xac = none := by rfl)
    (hven_mprotect_ret : pl.veneerAt mprotectAtom.id 0x3c = none := by rfl)
    (hven_munmap_vw : pl.veneerAt munmapAtom.id 0x14 = none := by rfl)
    (hven_munmap_ret : pl.veneerAt munmapAtom.id 0x28 = none := by rfl)
    (hven_mremap_ret : pl.veneerAt mremapAtom.id 0x34 = none := by rfl)
    (hven_syscall_ret_errno : pl.veneerAt syscall_retAtom.id 0x24 = none := by rfl) :
    MuslAllocVmaDepsIfaceAt vg onExit pl where
  toMuslAllocDepsIfaceAt := muslAllocDepsIfaceAt vg onExit pl hsym_errno hsym_errno_alias hsym_lock
    hsym_unlock hsym_memcpy hsym_vw hndef_vw hsym_ret hsym_mmap hsym_mprotect hsym_munmap hsym_mremap
    hven_mmap_ret hven_mmap_vw hven_mprotect_ret hven_munmap_vw hven_munmap_ret hven_mremap_ret hven_syscall_ret_errno
  mmap_anon_rw_vma_ok := AbiCallOk.mono_ctx (by rw [muslAllocDepsIfaceAt_ctx]; unfold MuslAllocDepsCtx; sep_cancel)
    (mmap_anon_rw_vma_at_sym_ok vg hsym_mmap hsym_ret hven_mmap_ret)
  mmap_anon_rw_zero_vma_ok := AbiCallOk.mono_ctx (by rw [muslAllocDepsIfaceAt_ctx]; unfold MuslAllocDepsCtx; sep_cancel)
    (mmap_anon_rw_zero_vma_at_sym_ok vg hsym_mmap hsym_ret hven_mmap_ret)
  munmap_vma_ok P_mem refund := AbiCallOk.mono_ctx (by rw [muslAllocDepsIfaceAt_ctx]; unfold MuslAllocDepsCtx; sep_cancel)
    (munmap_vma_at_sym_ok vg P_mem refund hsym_munmap hsym_vw hndef_vw hsym_ret hven_munmap_vw hven_munmap_ret)
  mremap_maymove_vma_ok bs := AbiCallOk.mono_ctx (by rw [muslAllocDepsIfaceAt_ctx]; unfold MuslAllocDepsCtx; sep_cancel)
    (mremap_maymove_vma_at_sym_ok vg bs hsym_mremap hsym_ret hsym_errno_alias hven_mremap_ret hven_syscall_ret_errno)
  mmap_anon_rw_zero_vma_large_ok k := AbiCallOk.mono_ctx (by rw [muslAllocDepsIfaceAt_ctx]; unfold MuslAllocDepsCtx; sep_cancel)
    (mmap_anon_rw_zero_vma_large_at_sym_ok vg k hsym_mmap hsym_ret hven_mmap_ret)
  munmap_vma_exact_ok P_mem refund := AbiCallOk.mono_ctx (by rw [muslAllocDepsIfaceAt_ctx]; unfold MuslAllocDepsCtx; sep_cancel)
    (munmap_vma_exact_at_sym_ok vg P_mem refund hsym_munmap hsym_vw hndef_vw hsym_ret hven_munmap_vw hven_munmap_ret)
  mremap_maymove_vma_large_ok bs k := AbiCallOk.mono_ctx (by rw [muslAllocDepsIfaceAt_ctx]; unfold MuslAllocDepsCtx; sep_cancel)
    (mremap_maymove_vma_large_at_sym_ok vg bs k hsym_mremap hsym_ret hsym_errno_alias hven_mremap_ret hven_syscall_ret_errno)

@[simp] theorem muslAllocVmaDepsIfaceAt_ctx (vg : VaGranularity) (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {e1 e2 lk ul mc vw nvw rt mm mp mu mr v1 v2 v3 v4 v5 v6 v7} :
    (muslAllocVmaDepsIfaceAt vg onExit pl e1 e2 lk ul mc vw nvw rt mm mp mu mr v1 v2 v3 v4 v5 v6 v7).Ctx =
      MuslAllocDepsCtx pl := by unfold muslAllocVmaDepsIfaceAt muslAllocDepsIfaceAt; rfl

/-- Alias of `muslAllocVmaDepsIfaceAt` matching `mkMuslAllocVmaDeps` naming. -/
def mkMuslAllocVmaDepsAt (vg : VaGranularity) (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hsym_errno : pl.symAddr "__errno_location" = pl.atomAddr errno_locationAtom.id := by rfl)
    (hsym_errno_alias : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id := by rfl)
    (hsym_lock : pl.symAddr "__lock" = pl.atomAddr lockAtom.id := by rfl)
    (hsym_unlock : pl.symAddr "__unlock" = pl.atomAddr unlockAtom.id := by rfl)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id := by rfl)
    (hsym_vw : pl.symAddr "__vm_wait" = pl.atomAddr vm_waitAtom.id := by rfl)
    (hndef_vw : pl.undefWeak "__vm_wait" = false := by rfl)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id := by rfl)
    (hsym_mmap : pl.symAddr "mmap" = pl.atomAddr mmapAtom.id := by rfl)
    (hsym_mprotect : pl.symAddr "mprotect" = pl.atomAddr mprotectAtom.id := by rfl)
    (hsym_munmap : pl.symAddr "munmap" = pl.atomAddr munmapAtom.id := by rfl)
    (hsym_mremap : pl.symAddr "mremap" = pl.atomAddr mremapAtom.id := by rfl)
    (hven_mmap_ret : pl.veneerAt mmapAtom.id 0x78 = none := by rfl) (hven_mmap_vw : pl.veneerAt mmapAtom.id 0xac = none := by rfl)
    (hven_mprotect_ret : pl.veneerAt mprotectAtom.id 0x3c = none := by rfl) (hven_munmap_vw : pl.veneerAt munmapAtom.id 0x14 = none := by rfl)
    (hven_munmap_ret : pl.veneerAt munmapAtom.id 0x28 = none := by rfl) (hven_mremap_ret : pl.veneerAt mremapAtom.id 0x34 = none := by rfl)
    (hven_syscall_ret_errno : pl.veneerAt syscall_retAtom.id 0x24 = none := by rfl) :
    MuslAllocVmaDepsIfaceAt vg onExit pl :=
  muslAllocVmaDepsIfaceAt vg onExit pl hsym_errno hsym_errno_alias hsym_lock hsym_unlock hsym_memcpy
    hsym_vw hndef_vw hsym_ret hsym_mmap hsym_mprotect hsym_munmap hsym_mremap hven_mmap_ret
    hven_mmap_vw hven_mprotect_ret hven_munmap_vw hven_munmap_ret hven_mremap_ret hven_syscall_ret_errno

@[simp] theorem mkMuslAllocVmaDepsAt_ctx (vg : VaGranularity) (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {e1 e2 lk ul mc vw nvw rt mm mp mu mr v1 v2 v3 v4 v5 v6 v7} :
    (mkMuslAllocVmaDepsAt vg onExit pl e1 e2 lk ul mc vw nvw rt mm mp mu mr v1 v2 v3 v4 v5 v6 v7).Ctx =
      MuslAllocDepsCtx pl := by unfold mkMuslAllocVmaDepsAt muslAllocVmaDepsIfaceAt muslAllocDepsIfaceAt; rfl

/-! ## 5. Non-`mremap` Core `MuslAllocCoreDepsCtx` & `mkMuslAllocCoreVmaDepsAt` -/

/-- Persistent code-loading context for the non-`mremap` core `MuslRust` leaf atoms required by
    `MuslAllocCoreDepsIfaceAt` / `MuslAllocCoreVmaDepsIfaceAt`. -/
@[expose] def MuslAllocCoreDepsCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded errno_locationAtom pl ∗
  CodeAtomLoaded lockAtom pl ∗
  CodeAtomLoaded unlockAtom pl ∗
  CodeAtomLoaded memcpyAtom pl ∗
  CodeAtomLoaded vm_waitAtom pl ∗
  CodeAtomLoaded syscall_retAtom pl ∗
  CodeAtomLoaded mmapAtom pl ∗
  CodeAtomLoaded mprotectAtom pl ∗
  CodeAtomLoaded munmapAtom pl

instance instSepPersistentMuslAllocCoreDepsCtx (pl : LinkPlacement) :
    SepPersistent (MuslAllocCoreDepsCtx pl) := by
  unfold MuslAllocCoreDepsCtx
  infer_instance

theorem MuslAllocDepsCtx_to_core (pl : LinkPlacement) :
    MuslAllocDepsCtx pl ⊢ MuslAllocCoreDepsCtx pl := by
  unfold MuslAllocDepsCtx MuslAllocCoreDepsCtx
  sep_cancel

/-- Instantiate `MuslAllocCoreDepsIfaceAt vg onExit pl` over `MuslAllocCoreDepsCtx pl`. -/
def muslAllocCoreDepsIfaceAt (vg : VaGranularity) (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hsym_errno : pl.symAddr "__errno_location" = pl.atomAddr errno_locationAtom.id := by rfl)
    (hsym_errno_alias : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id := by rfl)
    (hsym_lock : pl.symAddr "__lock" = pl.atomAddr lockAtom.id := by rfl)
    (hsym_unlock : pl.symAddr "__unlock" = pl.atomAddr unlockAtom.id := by rfl)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id := by rfl)
    (hsym_vw : pl.symAddr "__vm_wait" = pl.atomAddr vm_waitAtom.id := by rfl)
    (hndef_vw : pl.undefWeak "__vm_wait" = false := by rfl)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id := by rfl)
    (hsym_mmap : pl.symAddr "mmap" = pl.atomAddr mmapAtom.id := by rfl)
    (hsym_mprotect : pl.symAddr "mprotect" = pl.atomAddr mprotectAtom.id := by rfl)
    (hsym_munmap : pl.symAddr "munmap" = pl.atomAddr munmapAtom.id := by rfl)
    (hven_mmap_ret : pl.veneerAt mmapAtom.id 0x78 = none := by rfl)
    (hven_mmap_vw : pl.veneerAt mmapAtom.id 0xac = none := by rfl)
    (hven_mprotect_ret : pl.veneerAt mprotectAtom.id 0x3c = none := by rfl)
    (hven_munmap_vw : pl.veneerAt munmapAtom.id 0x14 = none := by rfl)
    (hven_munmap_ret : pl.veneerAt munmapAtom.id 0x28 = none := by rfl)
    (hven_syscall_ret_errno : pl.veneerAt syscall_retAtom.id 0x24 = none := by rfl) :
    MuslAllocCoreDepsIfaceAt vg onExit pl :=
  let _ : True := by
    have _ := hsym_errno_alias
    have _ := hven_syscall_ret_errno
    trivial
  { Ctx := MuslAllocCoreDepsCtx pl
    errno_location_ok := fun tp =>
      AbiCallOk.mono_ctx (by unfold MuslAllocCoreDepsCtx; sep_cancel) (errno_location_sym_ok tp hsym_errno)
    lock_ok := fun dqLibc =>
      AbiCallOk.mono_ctx (by unfold MuslAllocCoreDepsCtx; sep_cancel) (lock_sym_ok dqLibc hsym_lock)
    unlock_ok := fun dqLock =>
      AbiCallOk.mono_ctx (by unfold MuslAllocCoreDepsCtx; sep_cancel) (unlock_sym_ok dqLock hsym_unlock)
    memcpy_uninit_ok := fun dq srcBs =>
      AbiCallOk.mono_ctx (by unfold MuslAllocCoreDepsCtx; sep_cancel) (memcpy_uninit_sym_ok dq srcBs hsym_memcpy)
    memcpy_ok := fun dq dstBs srcBs =>
      AbiCallOk.mono_ctx (by unfold MuslAllocCoreDepsCtx; sep_cancel) (memcpy_sym_ok dq dstBs srcBs hsym_memcpy)
    mmap_anon_rw_ok :=
      AbiCallOk.mono_ctx (by unfold MuslAllocCoreDepsCtx; sep_cancel) (mmap_anon_rw_at_sym_ok vg hsym_mmap hsym_ret hven_mmap_ret)
    mmap_anon_rw_zero_ok :=
      AbiCallOk.mono_ctx (by unfold MuslAllocCoreDepsCtx; sep_cancel) (mmap_anon_rw_zero_at_sym_ok vg hsym_mmap hsym_ret hven_mmap_ret)
    mmap_anon_protNone_ok :=
      AbiCallOk.mono_ctx (by unfold MuslAllocCoreDepsCtx; sep_cancel) (mmap_anon_protNone_at_sym_ok vg hsym_mmap hsym_ret hven_mmap_ret)
    mmap_anon_protNone_flex_ok := fun _ extraSlots =>
      AbiCallOk.mono_ctx (by unfold MuslAllocCoreDepsCtx; sep_cancel) (mmap_anon_protNone_flex_sym_ok extraSlots hsym_mmap hsym_ret hven_mmap_ret)
    mmap_fixed_protNone_ok := fun P refund =>
      AbiCallOk.mono_ctx (by unfold MuslAllocCoreDepsCtx; sep_cancel)
        (mmap_fixed_protNone_sym_ok P refund hsym_mmap hsym_vw hndef_vw hsym_ret hven_mmap_vw hven_mmap_ret)
    mprotect_uninit_to_protNone_ok := fun dqLibc =>
      AbiCallOk.mono_ctx (by unfold MuslAllocCoreDepsCtx; sep_cancel)
        (mprotect_uninit_to_protNone_sym_ok dqLibc hsym_mprotect hsym_ret hven_mprotect_ret)
    mprotect_protNone_to_uninit_ok := fun dqLibc =>
      AbiCallOk.mono_ctx (by unfold MuslAllocCoreDepsCtx; sep_cancel)
        (mprotect_protNone_to_uninit_sym_ok dqLibc hsym_mprotect hsym_ret hven_mprotect_ret)
    munmap_ok := fun P refund =>
      AbiCallOk.mono_ctx (by unfold MuslAllocCoreDepsCtx; sep_cancel)
        (munmap_sym_ok P refund hsym_munmap hsym_vw hndef_vw hsym_ret hven_munmap_vw hven_munmap_ret) }

@[simp] theorem muslAllocCoreDepsIfaceAt_ctx (vg : VaGranularity) (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) {e1 e2 lk ul mc vw nvw rt mm mp mu v1 v2 v3 v4 v5 v7} :
    (muslAllocCoreDepsIfaceAt vg onExit pl e1 e2 lk ul mc vw nvw rt mm mp mu v1 v2 v3 v4 v5 v7).Ctx =
      MuslAllocCoreDepsCtx pl := by unfold muslAllocCoreDepsIfaceAt; rfl

/-- Instantiate `MuslAllocCoreVmaDepsIfaceAt vg onExit pl` over `MuslAllocCoreDepsCtx pl`. -/
def muslAllocCoreVmaDepsIfaceAt (vg : VaGranularity) (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hsym_errno : pl.symAddr "__errno_location" = pl.atomAddr errno_locationAtom.id := by rfl)
    (hsym_errno_alias : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id := by rfl)
    (hsym_lock : pl.symAddr "__lock" = pl.atomAddr lockAtom.id := by rfl)
    (hsym_unlock : pl.symAddr "__unlock" = pl.atomAddr unlockAtom.id := by rfl)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id := by rfl)
    (hsym_vw : pl.symAddr "__vm_wait" = pl.atomAddr vm_waitAtom.id := by rfl)
    (hndef_vw : pl.undefWeak "__vm_wait" = false := by rfl)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id := by rfl)
    (hsym_mmap : pl.symAddr "mmap" = pl.atomAddr mmapAtom.id := by rfl)
    (hsym_mprotect : pl.symAddr "mprotect" = pl.atomAddr mprotectAtom.id := by rfl)
    (hsym_munmap : pl.symAddr "munmap" = pl.atomAddr munmapAtom.id := by rfl)
    (hven_mmap_ret : pl.veneerAt mmapAtom.id 0x78 = none := by rfl)
    (hven_mmap_vw : pl.veneerAt mmapAtom.id 0xac = none := by rfl)
    (hven_mprotect_ret : pl.veneerAt mprotectAtom.id 0x3c = none := by rfl)
    (hven_munmap_vw : pl.veneerAt munmapAtom.id 0x14 = none := by rfl)
    (hven_munmap_ret : pl.veneerAt munmapAtom.id 0x28 = none := by rfl)
    (hven_syscall_ret_errno : pl.veneerAt syscall_retAtom.id 0x24 = none := by rfl) :
    MuslAllocCoreVmaDepsIfaceAt vg onExit pl where
  toMuslAllocCoreDepsIfaceAt := muslAllocCoreDepsIfaceAt vg onExit pl hsym_errno hsym_errno_alias hsym_lock
    hsym_unlock hsym_memcpy hsym_vw hndef_vw hsym_ret hsym_mmap hsym_mprotect hsym_munmap
    hven_mmap_ret hven_mmap_vw hven_mprotect_ret hven_munmap_vw hven_munmap_ret hven_syscall_ret_errno
  mmap_anon_rw_vma_ok := AbiCallOk.mono_ctx (by rw [muslAllocCoreDepsIfaceAt_ctx]; unfold MuslAllocCoreDepsCtx; sep_cancel)
    (mmap_anon_rw_vma_at_sym_ok vg hsym_mmap hsym_ret hven_mmap_ret)
  mmap_anon_rw_zero_vma_ok := AbiCallOk.mono_ctx (by rw [muslAllocCoreDepsIfaceAt_ctx]; unfold MuslAllocCoreDepsCtx; sep_cancel)
    (mmap_anon_rw_zero_vma_at_sym_ok vg hsym_mmap hsym_ret hven_mmap_ret)
  munmap_vma_ok P_mem refund := AbiCallOk.mono_ctx (by rw [muslAllocCoreDepsIfaceAt_ctx]; unfold MuslAllocCoreDepsCtx; sep_cancel)
    (munmap_vma_at_sym_ok vg P_mem refund hsym_munmap hsym_vw hndef_vw hsym_ret hven_munmap_vw hven_munmap_ret)
  mmap_anon_rw_zero_vma_large_ok k := AbiCallOk.mono_ctx (by rw [muslAllocCoreDepsIfaceAt_ctx]; unfold MuslAllocCoreDepsCtx; sep_cancel)
    (mmap_anon_rw_zero_vma_large_at_sym_ok vg k hsym_mmap hsym_ret hven_mmap_ret)
  munmap_vma_exact_ok P_mem refund := AbiCallOk.mono_ctx (by rw [muslAllocCoreDepsIfaceAt_ctx]; unfold MuslAllocCoreDepsCtx; sep_cancel)
    (munmap_vma_exact_at_sym_ok vg P_mem refund hsym_munmap hsym_vw hndef_vw hsym_ret hven_munmap_vw hven_munmap_ret)

@[simp] theorem muslAllocCoreVmaDepsIfaceAt_ctx (vg : VaGranularity) (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) {e1 e2 lk ul mc vw nvw rt mm mp mu v1 v2 v3 v4 v5 v7} :
    (muslAllocCoreVmaDepsIfaceAt vg onExit pl e1 e2 lk ul mc vw nvw rt mm mp mu v1 v2 v3 v4 v5 v7).Ctx =
      MuslAllocCoreDepsCtx pl := by unfold muslAllocCoreVmaDepsIfaceAt muslAllocCoreDepsIfaceAt; rfl

/-- Alias of `muslAllocCoreVmaDepsIfaceAt` matching `mkMuslAllocVmaDepsAt` naming. -/
def mkMuslAllocCoreVmaDepsAt (vg : VaGranularity) (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hsym_errno : pl.symAddr "__errno_location" = pl.atomAddr errno_locationAtom.id := by rfl)
    (hsym_errno_alias : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id := by rfl)
    (hsym_lock : pl.symAddr "__lock" = pl.atomAddr lockAtom.id := by rfl)
    (hsym_unlock : pl.symAddr "__unlock" = pl.atomAddr unlockAtom.id := by rfl)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id := by rfl)
    (hsym_vw : pl.symAddr "__vm_wait" = pl.atomAddr vm_waitAtom.id := by rfl)
    (hndef_vw : pl.undefWeak "__vm_wait" = false := by rfl)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id := by rfl)
    (hsym_mmap : pl.symAddr "mmap" = pl.atomAddr mmapAtom.id := by rfl)
    (hsym_mprotect : pl.symAddr "mprotect" = pl.atomAddr mprotectAtom.id := by rfl)
    (hsym_munmap : pl.symAddr "munmap" = pl.atomAddr munmapAtom.id := by rfl)
    (hven_mmap_ret : pl.veneerAt mmapAtom.id 0x78 = none := by rfl)
    (hven_mmap_vw : pl.veneerAt mmapAtom.id 0xac = none := by rfl)
    (hven_mprotect_ret : pl.veneerAt mprotectAtom.id 0x3c = none := by rfl)
    (hven_munmap_vw : pl.veneerAt munmapAtom.id 0x14 = none := by rfl)
    (hven_munmap_ret : pl.veneerAt munmapAtom.id 0x28 = none := by rfl)
    (hven_syscall_ret_errno : pl.veneerAt syscall_retAtom.id 0x24 = none := by rfl) :
    MuslAllocCoreVmaDepsIfaceAt vg onExit pl :=
  muslAllocCoreVmaDepsIfaceAt vg onExit pl hsym_errno hsym_errno_alias hsym_lock hsym_unlock hsym_memcpy
    hsym_vw hndef_vw hsym_ret hsym_mmap hsym_mprotect hsym_munmap hven_mmap_ret
    hven_mmap_vw hven_mprotect_ret hven_munmap_vw hven_munmap_ret hven_syscall_ret_errno

@[simp] theorem mkMuslAllocCoreVmaDepsAt_ctx (vg : VaGranularity) (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) {e1 e2 lk ul mc vw nvw rt mm mp mu v1 v2 v3 v4 v5 v7} :
    (mkMuslAllocCoreVmaDepsAt vg onExit pl e1 e2 lk ul mc vw nvw rt mm mp mu v1 v2 v3 v4 v5 v7).Ctx =
      MuslAllocCoreDepsCtx pl := by unfold mkMuslAllocCoreVmaDepsAt muslAllocCoreVmaDepsIfaceAt muslAllocCoreDepsIfaceAt; rfl

end VerifiedLibraries.MuslRust
end

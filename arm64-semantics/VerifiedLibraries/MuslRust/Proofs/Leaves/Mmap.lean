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
# MuslRust `mmap` Proofs (`VerifiedLibraries.MuslRust.Proofs.Leaves.Mmap`)

Verifies `mmapAtom` against:
- `mmapAnonRwSpec` (`mmap(NULL, len, PROT_READ|PROT_WRITE, 0x22|0x20022, -1, 0)`)
- `mmapAnonRwZeroSpec` (zero-filled `mmap(NULL, len, PROT_READ|PROT_WRITE, 0x22|0x20022, -1, 0)`)
- `mmapAnonProtNoneSpec` (`mmap(NULL, len, PROT_NONE, 0x22|0x20022, -1, 0)`)
- `mmapAnonProtNoneOomSpec` (OOM-mode unlimited-size `PROT_NONE` `mmap`)
- `mmapAnonProtNoneFlexSpec` (strict/OOM-adaptive `PROT_NONE` `mmap`)
- `mmapFixedProtNoneSpec` (`mmap(addr, len, PROT_NONE, 0x32, -1, 0)` calling `__vm_wait`)

All contracts instantiate the shared 0-TCB ProofLib V4 generic theorems
`V4.mmap_anon_v4_generic` and `V4.mmap_fixed_v4_generic` from `VmSyscallsV4.lean`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink

/-- `mmapAtom` satisfies `mmapAnonRwSpec`. -/
theorem mmap_anon_rw_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none) :
    AbiCallOk onExit (pl.atomAddr mmapAtom.id)
      (CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      mmapAnonRwSpec := by
  refine V4.mmap_anon_v4_generic pl mmapAnonRwSpec
    (fun rb => rb.x0 = 0#64 ∧ 0 < rb.x1.toNat ∧ Arm64.pageAlignUp rb.x1.toNat ≤ 2 ^ 36 ∧
      rb.x2.truncate 32 = 3#32 ∧ (rb.x3.truncate 32 = 0x22#32 ∨ rb.x3.truncate 32 = 0x20022#32) ∧
      rb.x4.truncate 32 = 0xffffffff#32 ∧ rb.x5 = 0#64)
    (fun rb => physMem (Arm64.pageAlignUp rb.x1.toNat) ∗ vaSlots 2)
    (fun rb base =>
      let pgLen := Arm64.pageAlignUp rb.x1.toNat
      ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
        base.toNat + pgLen ≤ USER_VA_LIMIT⌝ ∗
      ptsToUninit base pgLen ∗ anonRange base pgLen)
    3#32
    hsym_ret hven_ret (Nat.le_refl 64)
    (fun _ => Entails.refl _)
    (fun rb ⟨hx0, _, h36, hp, hfl, hfd, hoff⟩ =>
      ⟨hx0, by
        have hle : rb.x1.toNat ≤ Arm64.pageAlignUp rb.x1.toNat := by
          unfold Arm64.pageAlignUp PAGE_SIZE; omega
        have : 2 ^ 36 ≤ USER_VA_LIMIT := by decide
        omega, hp, hfl, hfd, hoff⟩)
    (fun _ _ => inferInstance)
    (fun _ _ _ => inferInstance)
    (fun _ _ _ => Entails.refl _)
    (fun pc0 rb rbE hpc ⟨_, hpos, h36, _, _, _, _⟩ hx8 _ hx1 hx2 hx3 _ hx5 => by
      have hstep := Reaches.step_sys_mmap_anon_rw (onExit := onExit) (pc := pc0) (rb := rb)
        hpc hx8 (by rw [hx1]; exact hpos) (by rw [hx1]; exact h36) hx2 hx3 hx5
      refine Reaches.mono_pre (by rw [hx1]; sep_perm) (Reaches.mono_post (fun pc' => ?_) hstep)
      refine sepConj_mono_right _ (sepExists_elim fun base => ?_)
      refine Entails.trans ?_ (sepExists_intro _ base)
      dsimp only; rw [hx1]
      refine pure_sepConj_elim_left fun hb => ?_
      have hmin : MMAP_MIN_ADDR ≤ base.toNat := hb.1
      have hlim : base.toNat ≤ USER_VA_LIMIT := Nat.le_trans (Nat.le_add_right _ _) hb.2.2
      refine pure_sepConj_intro_left ⟨hmin, hlim⟩ ?_
      exact sepConj_mono_right _ (pure_sepConj_intro_left hb (Entails.refl _)))

@[fn_spec "mmap"]
theorem mmap_anon_rw_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "mmap" = pl.atomAddr mmapAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none) :
    AbiCallOk onExit (pl.symAddr "mmap")
      (CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      mmapAnonRwSpec := by
  rw [hsym]; exact mmap_anon_rw_atom_ok onExit pl hsym_ret hven_ret

/-- `mmapAtom` satisfies `mmapAnonRwZeroSpec` (zero-filled pages). -/
theorem mmap_anon_rw_zero_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none) :
    AbiCallOk onExit (pl.atomAddr mmapAtom.id)
      (CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      mmapAnonRwZeroSpec := by
  refine V4.mmap_anon_v4_generic pl mmapAnonRwZeroSpec
    (fun rb => rb.x0 = 0#64 ∧ 0 < rb.x1.toNat ∧ Arm64.pageAlignUp rb.x1.toNat ≤ 2 ^ 36 ∧
      rb.x2.truncate 32 = 3#32 ∧ (rb.x3.truncate 32 = 0x22#32 ∨ rb.x3.truncate 32 = 0x20022#32) ∧
      rb.x4.truncate 32 = 0xffffffff#32 ∧ rb.x5 = 0#64)
    (fun rb => physMem (Arm64.pageAlignUp rb.x1.toNat) ∗ vaSlots 2)
    (fun rb base =>
      let pgLen := Arm64.pageAlignUp rb.x1.toNat
      ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
        base.toNat + pgLen ≤ USER_VA_LIMIT⌝ ∗
      ptsTo base .full (List.replicate pgLen 0#8) ∗ anonRange base pgLen)
    3#32
    hsym_ret hven_ret (Nat.le_refl 64)
    (fun _ => Entails.refl _)
    (fun rb ⟨hx0, _, h36, hp, hfl, hfd, hoff⟩ =>
      ⟨hx0, by
        have hle : rb.x1.toNat ≤ Arm64.pageAlignUp rb.x1.toNat := by
          unfold Arm64.pageAlignUp PAGE_SIZE; omega
        have : 2 ^ 36 ≤ USER_VA_LIMIT := by decide
        omega, hp, hfl, hfd, hoff⟩)
    (fun _ _ => inferInstance)
    (fun _ _ _ => inferInstance)
    (fun _ _ _ => Entails.refl _)
    (fun pc0 rb rbE hpc ⟨_, hpos, h36, _, _, _, _⟩ hx8 _ hx1 hx2 hx3 _ hx5 => by
      have hstep := Reaches.step_sys_mmap_anon_rw_zero (onExit := onExit) (pc := pc0) (rb := rb)
        hpc hx8 (by rw [hx1]; exact hpos) (by rw [hx1]; exact h36) hx2 hx3 hx5
      refine Reaches.mono_pre (by rw [hx1]; sep_perm) (Reaches.mono_post (fun pc' => ?_) hstep)
      refine sepConj_mono_right _ (sepExists_elim fun base => ?_)
      refine Entails.trans ?_ (sepExists_intro _ base)
      dsimp only; rw [hx1]
      refine pure_sepConj_elim_left fun hb => ?_
      have hmin : MMAP_MIN_ADDR ≤ base.toNat := hb.1
      have hlim : base.toNat ≤ USER_VA_LIMIT := Nat.le_trans (Nat.le_add_right _ _) hb.2.2
      refine pure_sepConj_intro_left ⟨hmin, hlim⟩ ?_
      exact sepConj_mono_right _ (pure_sepConj_intro_left hb (Entails.refl _)))

@[fn_spec "mmap"]
theorem mmap_anon_rw_zero_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "mmap" = pl.atomAddr mmapAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none) :
    AbiCallOk onExit (pl.symAddr "mmap")
      (CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      mmapAnonRwZeroSpec := by
  rw [hsym]; exact mmap_anon_rw_zero_atom_ok onExit pl hsym_ret hven_ret

/-- `mmapAtom` satisfies `mmapAnonProtNoneSpec`. -/
theorem mmap_anon_protNone_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none) :
    AbiCallOk onExit (pl.atomAddr mmapAtom.id)
      (CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      mmapAnonProtNoneSpec := by
  refine V4.mmap_anon_v4_generic pl mmapAnonProtNoneSpec
    (fun rb => rb.x0 = 0#64 ∧ 0 < rb.x1.toNat ∧ Arm64.pageAlignUp rb.x1.toNat ≤ 2 ^ 36 ∧
      rb.x2.truncate 32 = 0#32 ∧ (rb.x3.truncate 32 = 0x22#32 ∨ rb.x3.truncate 32 = 0x20022#32) ∧
      rb.x4.truncate 32 = 0xffffffff#32 ∧ rb.x5 = 0#64)
    (fun _ => vaSlots 2)
    (fun rb base =>
      let pgLen := Arm64.pageAlignUp rb.x1.toNat
      ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
        base.toNat + pgLen ≤ USER_VA_LIMIT⌝ ∗
      protNoneRange base pgLen ∗ anonRange base pgLen)
    0#32
    hsym_ret hven_ret (Nat.le_refl 64)
    (fun _ => Entails.refl _)
    (fun rb ⟨hx0, _, h36, hp, hfl, hfd, hoff⟩ =>
      ⟨hx0, by
        have hle : rb.x1.toNat ≤ Arm64.pageAlignUp rb.x1.toNat := by
          unfold Arm64.pageAlignUp PAGE_SIZE; omega
        have : 2 ^ 36 ≤ USER_VA_LIMIT := by decide
        omega, hp, hfl, hfd, hoff⟩)
    (fun _ _ => inferInstance)
    (fun _ _ _ => inferInstance)
    (fun _ _ _ => Entails.refl _)
    (fun pc0 rb rbE hpc ⟨_, hpos, h36, _, _, _, _⟩ hx8 _ hx1 hx2 hx3 _ hx5 => by
      have hstep := Reaches.step_sys_mmap_anon_protNone (onExit := onExit) (pc := pc0) (rb := rb)
        hpc hx8 (by rw [hx1]; exact hpos) (by rw [hx1]; exact h36) hx2 hx3 hx5
      refine Reaches.mono_pre (by sep_perm) (Reaches.mono_post (fun pc' => ?_) hstep)
      refine sepConj_mono_right _ (sepExists_elim fun base => ?_)
      refine Entails.trans ?_ (sepExists_intro _ base)
      dsimp only; rw [hx1]
      refine pure_sepConj_elim_left fun hb => ?_
      have hmin : MMAP_MIN_ADDR ≤ base.toNat := hb.1
      have hlim : base.toNat ≤ USER_VA_LIMIT := Nat.le_trans (Nat.le_add_right _ _) hb.2.2
      refine pure_sepConj_intro_left ⟨hmin, hlim⟩ ?_
      exact sepConj_mono_right _ (pure_sepConj_intro_left hb (Entails.refl _)))

@[fn_spec "mmap"]
theorem mmap_anon_protNone_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "mmap" = pl.atomAddr mmapAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none) :
    AbiCallOk onExit (pl.symAddr "mmap")
      (CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      mmapAnonProtNoneSpec := by
  rw [hsym]; exact mmap_anon_protNone_atom_ok onExit pl hsym_ret hven_ret

/-- `mmapAtom` satisfies `mmapAnonProtNoneFlexSpec extraSlots`, branching at `svc #0` via
    `Reaches.vaSlots_le_or_oom` between the strict `≤ 2^36` rule and the unlimited OOM rule. -/
theorem mmap_anon_protNone_flex_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (extraSlots : Nat)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none) :
    AbiCallOk onExit (pl.atomAddr mmapAtom.id)
      (CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (mmapAnonProtNoneFlexSpec extraSlots) := by
  refine V4.mmap_anon_v4_generic pl (mmapAnonProtNoneFlexSpec extraSlots)
    (fun rb => rb.x0 = 0#64 ∧ 0 < rb.x1.toNat ∧ rb.x1.toNat ≤ USER_VA_LIMIT ∧
      (extraSlots + 2 ≤ VaGranularity.gib64.numSlots → Arm64.pageAlignUp rb.x1.toNat ≤ 2 ^ 36) ∧
      rb.x2.truncate 32 = 0#32 ∧ (rb.x3.truncate 32 = 0x22#32 ∨ rb.x3.truncate 32 = 0x20022#32) ∧
      rb.x4.truncate 32 = 0xffffffff#32 ∧ rb.x5 = 0#64)
    (fun _ => vaSlots (extraSlots + 2))
    (fun rb base =>
      let pgLen := Arm64.pageAlignUp rb.x1.toNat
      ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
        base.toNat + pgLen ≤ USER_VA_LIMIT⌝ ∗
      vaSlots extraSlots ∗
      protNoneRange base pgLen ∗
      anonRange base pgLen)
    0#32
    hsym_ret hven_ret (Nat.le_refl 64)
    (fun _ => Entails.refl _)
    (fun _ ⟨hx0, _, hlim, _, hp, hfl, hfd, hoff⟩ => ⟨hx0, hlim, hp, hfl, hfd, hoff⟩)
    (fun _ _ => inferInstance)
    (fun _ _ _ => inferInstance)
    (fun _ _ _ => Entails.refl _)
    (fun pc0 rb rbE hpc ⟨_, hpos, _, hcond, _, _, _, _⟩ hx8 _ hx1 hx2 hx3 _ hx5 => by
      refine Reaches.mono_pre (by sep_perm) (Reaches.vaSlots_le_or_oom
        (k := extraSlots + 2)
        (P := codeAt pc0 (Arm64.leBytes32 AtomSep.svc0InstrWord) ∗ regsOwn rb)
        (fun hle => ?_) ?_)
      · have h36 : Arm64.pageAlignUp rb.x1.toNat ≤ 2 ^ 36 := by
          rw [hx1]; exact hcond hle
        have hstep := Reaches.step_sys_mmap_anon_protNone (onExit := onExit) (pc := pc0) (rb := rb)
          hpc hx8 (by rw [hx1]; exact hpos) h36 hx2 hx3 hx5
        have hfr := Reaches.frame (vaSlots extraSlots) hstep
        refine Reaches.mono_pre (by rw [vaSlots_add extraSlots 2]; sep_perm)
          (Reaches.mono_post (fun pc' => ?_) hfr)
        refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (sepConj_mono_right _ ?_)
        refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) (sepExists_elim fun base => ?_)
        refine Entails.trans ?_ (sepExists_intro _ base)
        dsimp only; rw [hx1]
        refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun hb => ?_)
        have hmin : MMAP_MIN_ADDR ≤ base.toNat := hb.1
        have hlim' : base.toNat ≤ USER_VA_LIMIT := Nat.le_trans (Nat.le_add_right _ _) hb.2.2
        refine pure_sepConj_intro_left ⟨hmin, hlim'⟩ ?_
        refine Entails.trans (by sep_perm) (sepConj_mono_right _ (pure_sepConj_intro_left hb (Entails.refl _)))
      · have hstep := Reaches.step_sys_mmap_anon_protNone_oom (onExit := onExit) (pc := pc0)
          (rb := rb) hpc hx8 (by rw [hx1]; exact hpos) hx2 hx3 hx5
        have hfr := Reaches.frame (vaSlots extraSlots) hstep
        refine Reaches.mono_pre ?_ (Reaches.mono_post (fun pc' => ?_) hfr)
        · rw [vaSlots_add extraSlots 2, show (2 : Nat) = 1 + 1 from rfl, vaSlots_add 1 1]
          sep_cancel
        · refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (sepConj_mono_right _ ?_)
          refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) (sepExists_elim fun base => ?_)
          refine Entails.trans ?_ (sepExists_intro _ base)
          dsimp only; rw [hx1]
          refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun hb => ?_)
          have hmin : MMAP_MIN_ADDR ≤ base.toNat := hb.1
          have hlim' : base.toNat ≤ USER_VA_LIMIT := Nat.le_trans (Nat.le_add_right _ _) hb.2.2
          refine pure_sepConj_intro_left ⟨hmin, hlim'⟩ ?_
          refine Entails.trans (by sep_cancel)
            (sepConj_mono_right _ (pure_sepConj_intro_left hb (Entails.refl _))))

@[fn_spec "mmap"]
theorem mmap_anon_protNone_flex_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (extraSlots : Nat)
    (hsym : pl.symAddr "mmap" = pl.atomAddr mmapAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none) :
    AbiCallOk onExit (pl.symAddr "mmap")
      (CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (mmapAnonProtNoneFlexSpec extraSlots) := by
  rw [hsym]; exact mmap_anon_protNone_flex_atom_ok onExit pl extraSlots hsym_ret hven_ret

/-- `mmapAtom` satisfies `mmapAnonProtNoneOomSpec` (unlimited-size OOM-mode `PROT_NONE` `mmap`),
    derived via `mmap_anon_protNone_flex_atom_ok` and `oomAllowed_mint_vaSlots`. -/
theorem mmap_anon_protNone_oom_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none) :
    AbiCallOk onExit (pl.atomAddr mmapAtom.id)
      (CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      mmapAnonProtNoneOomSpec := by
  let k : Nat := VaGranularity.gib64.numSlots + 1
  have hflex := mmap_anon_protNone_flex_atom_ok onExit pl k hsym_ret hven_ret
  refine AbiCallOk.def_iff.mpr fun rb cap hsp hle => ?_
  have hrun := Reaches.frame oomAllowed (AbiCallOk.def_iff.mp hflex rb cap hsp hle)
  dsimp only [mmapAnonProtNoneOomSpec]
  refine Reaches.mono_pre (by sep_perm)
    (Reaches.pure_left
      (φ := rb.x0 = 0#64 ∧ 0 < rb.x1.toNat ∧ rb.x1.toNat ≤ USER_VA_LIMIT ∧
        rb.x2.truncate 32 = 0#32 ∧ (rb.x3.truncate 32 = 0x22#32 ∨ rb.x3.truncate 32 = 0x20022#32) ∧
        rb.x4.truncate 32 = 0xffffffff#32 ∧ rb.x5 = 0#64)
      (P := (CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded syscall_retAtom pl) ∗
        regsOwn rb ∗ StackBelow rb.sp cap ∗ oomAllowed ∗ vaSlots 1)
      fun hphi => ?_)
  refine Reaches.bupd_in_pre
    (Pre := (CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded syscall_retAtom pl) ∗
      regsOwn rb ∗ StackBelow rb.sp cap)
    (A := oomAllowed ∗ vaSlots 1)
    (B := oomAllowed ∗ vaSlots (1 + (k + 1)))
    (by sep_perm)
    (oomAllowed_mint_vaSlots (k := 1) (by decide) (k + 1)) ?_
  have hadd : 1 + (k + 1) = k + 2 := by omega
  have hphiFlex :
      rb.x0 = 0#64 ∧ 0 < rb.x1.toNat ∧ rb.x1.toNat ≤ USER_VA_LIMIT ∧
      (k + 2 ≤ VaGranularity.gib64.numSlots → Arm64.pageAlignUp rb.x1.toNat ≤ 2 ^ 36) ∧
      rb.x2.truncate 32 = 0#32 ∧ (rb.x3.truncate 32 = 0x22#32 ∨ rb.x3.truncate 32 = 0x20022#32) ∧
      rb.x4.truncate 32 = 0xffffffff#32 ∧ rb.x5 = 0#64 :=
    ⟨hphi.1, hphi.2.1, hphi.2.2.1, fun h => absurd h (by dsimp only [k]; omega),
      hphi.2.2.2.1, hphi.2.2.2.2.1, hphi.2.2.2.2.2.1, hphi.2.2.2.2.2.2⟩
  refine Reaches.mono_pre ?_ (Reaches.mono_post (fun pc' => ?_) hrun)
  · dsimp only [mmapAnonProtNoneFlexSpec]
    rw [hadd]
    refine Entails.trans (by sep_perm :
      ((CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded syscall_retAtom pl) ∗
        regsOwn rb ∗ StackBelow rb.sp cap) ∗ oomAllowed ∗ vaSlots (k + 2) ⊢
      ((CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded syscall_retAtom pl) ∗
        regsOwn rb ∗ StackBelow rb.sp cap ∗ vaSlots (k + 2)) ∗ oomAllowed) ?_
    refine sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    exact pure_sepConj_intro_left hphiFlex (Entails.refl _)
  · dsimp only [mmapAnonProtNoneFlexSpec]
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (sepConj_mono_right _ ?_)
    refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) (sepExists_elim fun rb' => ?_)
    refine Entails.trans ?_ (sepExists_intro _ rb')
    have hk : k = 1 + VaGranularity.gib64.numSlots := by dsimp only [k]; omega
    rw [hk, vaSlots_add 1 VaGranularity.gib64.numSlots]
    sep_cancel

@[fn_spec "mmap"]
theorem mmap_anon_protNone_oom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "mmap" = pl.atomAddr mmapAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none) :
    AbiCallOk onExit (pl.symAddr "mmap")
      (CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      mmapAnonProtNoneOomSpec := by
  rw [hsym]; exact mmap_anon_protNone_oom_atom_ok onExit pl hsym_ret hven_ret

/-- `mmapAtom` satisfies `mmapFixedProtNoneSpec P refund` (`MAP_FIXED | MAP_PRIVATE | MAP_ANON`
    `PROT_NONE`, taking the `bl __vm_wait` branch before `svc #0` + `b __syscall_ret`). -/
theorem mmap_fixed_protNone_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (P : SepProp) (refund : Nat)
    (hsym_vw : pl.symAddr "__vm_wait" = pl.atomAddr vm_waitAtom.id)
    (hndef_vw : pl.undefWeak "__vm_wait" = false)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_vw : pl.veneerAt mmapAtom.id 0xac = none)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none) :
    AbiCallOk onExit (pl.atomAddr mmapAtom.id)
      (CodeAtomLoaded mmapAtom pl ∗
        (CodeAtomLoaded vm_waitAtom pl ∗ CodeAtomLoaded syscall_retAtom pl))
      (mmapFixedProtNoneSpec P refund) := by
  refine V4.mmap_fixed_v4_generic pl (mmapFixedProtNoneSpec P refund)
    (fun rb =>
      let pgLen := Arm64.pageAlignUp rb.x1.toNat
      rb.x0.toNat % PAGE_SIZE = 0 ∧
      MMAP_MIN_ADDR ≤ rb.x0.toNat ∧
      0 < rb.x1.toNat ∧
      rb.x0.toNat + pgLen ≤ USER_VA_LIMIT ∧
      rb.x2.truncate 32 = 0#32 ∧
      rb.x3.truncate 32 = 0x32#32 ∧
      rb.x4.truncate 32 = 0xffffffff#32 ∧
      rb.x5 = 0#64 ∧
      MunmapRegion P rb.x0 pgLen refund)
    (fun _ => P)
    (fun rb =>
      let pgLen := Arm64.pageAlignUp rb.x1.toNat
      protNoneRange rb.x0 pgLen ∗ anonRange rb.x0 pgLen ∗ physMem refund)
    hsym_vw hndef_vw hsym_ret hven_vw hven_ret (Nat.le_refl 64)
    (fun _ => Entails.refl _)
    (fun _ ⟨_, hmin, _, hlim, hp, hfl, hfd, hoff, _⟩ => ⟨hmin, hlim, hp, hfl, hfd, hoff⟩)
    (fun _ ⟨_, _, _, _, _, _, _, _, hreg⟩ => V4.MunmapRegion.sepNoTpidr hreg)
    (fun _ _ => inferInstance)
    (fun _ _ _ => Entails.refl _)
    (fun pc0 rb rbE hpc ⟨hpg, hmin, hpos, hlim, _, _, _, _, hreg⟩ hx8 hx0 hx1 hx2 hx3 _ hx5 => by
      have hstep := Reaches.step_sys_mmap_fixed_protNone (onExit := onExit) (pc := pc0) (rb := rb)
        hpc hx8 hx2 hx3 hx5 (by rw [hx0]; exact hpg) (by rw [hx0]; exact hmin)
        (by rw [hx1]; exact hpos) (by rw [hx0, hx1]; exact hlim) (by rw [hx0, hx1]; exact hreg)
      refine Reaches.mono_pre (by sep_perm) (Reaches.mono_post (fun pc' => ?_) hstep)
      refine sepConj_mono_right _ ?_
      dsimp only
      have hregs : rb = { rb with x0 := rbE.x0 } := by
        cases rb; simp only at hx0; subst hx0; rfl
      refine sepConj_mono (by rw [hregs]; exact Entails.refl _) ?_
      rw [hx0, hx1]; sep_perm)

@[fn_spec "mmap"]
theorem mmap_fixed_protNone_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (P : SepProp) (refund : Nat)
    (hsym : pl.symAddr "mmap" = pl.atomAddr mmapAtom.id)
    (hsym_vw : pl.symAddr "__vm_wait" = pl.atomAddr vm_waitAtom.id)
    (hndef_vw : pl.undefWeak "__vm_wait" = false)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_vw : pl.veneerAt mmapAtom.id 0xac = none)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none) :
    AbiCallOk onExit (pl.symAddr "mmap")
      (CodeAtomLoaded mmapAtom pl ∗
        (CodeAtomLoaded vm_waitAtom pl ∗ CodeAtomLoaded syscall_retAtom pl))
      (mmapFixedProtNoneSpec P refund) := by
  rw [hsym]
  exact mmap_fixed_protNone_atom_ok onExit pl P refund hsym_vw hndef_vw hsym_ret hven_vw hven_ret

end VerifiedLibraries.MuslRust

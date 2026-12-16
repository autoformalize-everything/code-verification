/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Builtins.Common
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms

/-!
# Outline Atomic Word/Doubleword CAS/SWP Proofs (`VerifiedLibraries.RustStd.Proofs.CompilerBuiltins.CasSwp`)

Verifies the three word/doubleword acquire-release AArch64 outline atomic compiler builtins:
- `aarch64_cas4_acq_relAtom` (`__aarch64_cas4_acq_rel`, `48` B): `casal w0, w1, [x2]` / `ldaxr`+`cmp`+`stlxr`
- `aarch64_cas8_acq_relAtom` (`__aarch64_cas8_acq_rel`, `48` B): `casal x0, x1, [x2]` / `ldaxr`+`cmp`+`stlxr`
- `aarch64_swp8_acq_relAtom` (`__aarch64_swp8_acq_rel`, `40` B): `swpal x0, x0, [x1]` / `ldaxr`+`stlxr`

Each reads `[lseAddr]` (`__aarch64_have_lse_atomics`) for any `lseFlag : BitVec 8` and `dqLse : Dfrac`,
executes the LSE instruction when `lseFlag ≠ 0#8` or the LL/SC retry loop by induction on `exclFuel k`
(`Reaches.intro_exclFuel`) when `lseFlag = 0#8`, and preserves `OutlineAtomicPreserved rb rb'`
(`x1..x15` and `x18`, clobbering only `x0`, `x16`, `x17`, and `pstate`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink

private theorem outline_post_lift {rb0 rb1 : MachineRegs} {pc' : BitVec 64} {R : SepProp}
    {val : BitVec 64}
    (hcs01 : CalleeSavedPreserved rb0 rb1)
    (hoa01 : OutlineAtomicPreserved rb0 rb1)
    (hx30 : rb1.x30 = rb0.x30 := by rfl) (hsp : rb1.sp = rb0.sp := by rfl) :
    (⌜pc' = rb1.x30⌝ ∗
      ∃ₛ rb', ⌜CalleeSavedPreserved rb1 rb'⌝ ∗
        regsOwn rb' ∗
        StackBelow rb1.sp 0 ∗
        (⌜rb'.x0 = val ∧ OutlineAtomicPreserved rb1 rb'⌝ ∗ R)) ⊢
    (⌜pc' = rb0.x30⌝ ∗
      ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗
        StackBelow rb0.sp 0 ∗
        (⌜rb'.x0 = val ∧ OutlineAtomicPreserved rb0 rb'⌝ ∗ R)) := by
  rw [hx30, hsp]
  exact sepConj_mono_right _ (sepExists_mono fun rb' =>
    pure_sepConj_elim_left fun hcs' =>
      pure_sepConj_intro_left (CalleeSavedPreserved.trans hcs01 hcs')
        (sepConj_mono_right _ (sepConj_mono_right _
          (pure_sepConj_elim_left fun ⟨hx0, hoa⟩ =>
            pure_sepConj_intro_left ⟨hx0, OutlineAtomicPreserved.trans hoa01 hoa⟩
              (Entails.refl _)))))

/-! ## `__aarch64_cas4_acq_rel` -/

/-- Contract for `__aarch64_cas4_acq_rel(expected : w0, desired : w1, ptr : x2)`:
    atomically compares 32-bit `[x2]` against `w0`, storing `w1` if equal, returning the
    zero-extended previous 32-bit value in `x0`, and preserving `x1..x15` and `x18`. -/
@[expose] def aarch64Cas4AcqRelSpec (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (old0 : BitVec 32) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x2.toNat % 4 = 0⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU32 rb.x2 .full old0
  post := fun rb rb' =>
    ⌜rb'.x0 = old0.zeroExtend 64 ∧ OutlineAtomicPreserved rb rb'⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU32 rb.x2 .full (if old0 == rb.x0.truncate 32 then rb.x1.truncate 32 else old0)

#derive_abi_frames aarch64Cas4AcqRelSpec

private theorem cas4_acq_rel_llsc_loop (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 expected : BitVec 32) :
    ∀ (k : Nat) (rb : MachineRegs),
      rb.x2.toNat % 4 = 0 →
      rb.x16.truncate 32 = expected →
      Reaches onExit (pl.atomAddr aarch64_cas4_acq_relAtom.id + 0x18#64)
        (CodeAtomLoaded aarch64_cas4_acq_relAtom pl ∗
          regsOwn rb ∗
          StackBelow rb.sp 0 ∗
          ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
          ptsTo rb.x2 .full (leBytes32 old0) ∗
          exclFuel k)
        (fun pc' => ⌜pc' = rb.x30⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
            regsOwn rb' ∗
            StackBelow rb.sp 0 ∗
            (⌜rb'.x0 = old0.zeroExtend 64 ∧ OutlineAtomicPreserved rb rb'⌝ ∗
              ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
              ptsTo rb.x2 .full
                (leBytes32 (if old0 == expected then rb.x1.truncate 32 else old0)))) := by
  intro k
  induction k with
  | zero =>
    intro rb halign hx16
    sym_steps 2
    sym_branch hne
    · have hneq : (old0 == expected) = false := by
        simpa [hx16] using hne
      rw [hneq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      sym_ret
      exact OutlineAtomicPreserved.of_fields
    · have heq : (old0 == expected) = true := by
        simpa [hx16] using hne
      rw [heq]
      simp only [↓reduceIte]
      sym_stxr hk
      · sym_steps
        sym_ret
        exact OutlineAtomicPreserved.of_fields
      · omega
  | succ k ih =>
    intro rb halign hx16
    sym_steps 2
    sym_branch hne
    · have hneq : (old0 == expected) = false := by
        simpa [hx16] using hne
      rw [hneq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      sym_ret
      exact OutlineAtomicPreserved.of_fields
    · have heq : (old0 == expected) = true := by
        simpa [hx16] using hne
      sym_stxr _hk
      · rw [heq]
        simp only [↓reduceIte]
        sym_steps
        sym_ret
        exact OutlineAtomicPreserved.of_fields
      · sym_step
        rw [Nat.add_sub_cancel]
        norm_regs
        refine Reaches.mono_post
          (fun _ => outline_post_lift (by constructor <;> rfl) OutlineAtomicPreserved.of_fields)
          (Reaches.mono_pre (P' := CodeAtomLoaded aarch64_cas4_acq_relAtom pl ∗
              regsOwn { rb with x0 := old0.zeroExtend 64,
                                x17 := (1#64 : BitVec 64).truncate 32 |>.zeroExtend 64,
                                pstate := subPState old0 (rb.x16.truncate 32) } ∗
              StackBelow rb.sp 0 ∗
              ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
              ptsTo rb.x2 .full (leBytes32 old0) ∗
              exclFuel k)
            (by sep_perm) (ih _ halign hx16))

/-- `aarch64_cas4_acq_relAtom` satisfies `aarch64Cas4AcqRelSpec`. -/
theorem aarch64_cas4_acq_rel_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 : BitVec 32) :
    AbiCallOk onExit (pl.atomAddr aarch64_cas4_acq_relAtom.id)
      (CodeAtomLoaded aarch64_cas4_acq_relAtom pl)
      (aarch64Cas4AcqRelSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag old0) := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [aarch64Cas4AcqRelSpec, ptsToU8, ptsToU32]
  apply Reaches.mono_pre (P' :=
    ⌜rb.x2.toNat % 4 = 0⌝ ∗
    (CodeAtomLoaded aarch64_cas4_acq_relAtom pl ∗
      regsOwn rb ∗
      StackBelow rb.sp 0 ∗
      ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
      ptsTo rb.x2 .full (leBytes32 old0)))
  · sep_perm
  apply Reaches.pure_left
  intro halign
  sym_steps 2
  sym_branch hlse
  · -- LL/SC branch (`lseFlag = 0#8`)
    sym_steps 1
    norm_regs
    refine Reaches.intro_exclFuel fun k => ?_
    let x16Val : BitVec 64 :=
      BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
            BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x0)))
    have hx16 : x16Val.truncate 32 = rb.x0.truncate 32 := by
      dsimp only [x16Val]
      apply BitVec.eq_of_toNat_eq
      simp
    refine Reaches.mono_post
      (fun _ => outline_post_lift (by constructor <;> rfl) OutlineAtomicPreserved.of_fields)
      (Reaches.mono_pre
        (P' := CodeAtomLoaded aarch64_cas4_acq_relAtom pl ∗
          regsOwn { rb with x16 := x16Val } ∗
          StackBelow rb.sp 0 ∗
          ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
          ptsTo rb.x2 .full (leBytes32 old0) ∗
          exclFuel k)
        (by sep_perm)
        (cas4_acq_rel_llsc_loop onExit pl dqLse lseFlag old0 (rb.x0.truncate 32) k
          { rb with x16 := x16Val } halign hx16))
  · -- LSE branch (`lseFlag ≠ 0#8`)
    sym_steps 1
    have hcas_eq :
        (if old0.zeroExtend 64 == (rb.x0.truncate 32).zeroExtend 64 then
          leBytes32 (rb.x1.truncate 32)
        else leBytes32 old0) =
        leBytes32 (if old0 == rb.x0.truncate 32 then rb.x1.truncate 32 else old0) := by
      have hbeq : (old0.zeroExtend 64 == (rb.x0.truncate 32).zeroExtend 64) =
          (old0 == rb.x0.truncate 32) := by
        cases h : (old0 == rb.x0.truncate 32)
        · simp only [beq_eq_false_iff_ne] at h ⊢
          intro heq
          apply h
          have ht := congrArg (BitVec.truncate 32) heq
          have hl : (old0.zeroExtend 64).truncate 32 = old0 := by
            apply BitVec.eq_of_toNat_eq; simp
          have hr : ((rb.x0.truncate 32).zeroExtend 64).truncate 32 = rb.x0.truncate 32 := by
            apply BitVec.eq_of_toNat_eq; simp
          rwa [hl, hr] at ht
        · simp only [beq_iff_eq] at h ⊢
          rw [h]
      rw [hbeq]
      cases (old0 == rb.x0.truncate 32) <;> rfl
    rw [hcas_eq]
    sym_ret
    exact OutlineAtomicPreserved.of_fields

@[fn_spec "__aarch64_cas4_acq_rel"]
theorem aarch64_cas4_acq_rel_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 : BitVec 32)
    (hsym : pl.symAddr "__aarch64_cas4_acq_rel" = pl.atomAddr aarch64_cas4_acq_relAtom.id) :
    AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq_rel")
      (CodeAtomLoaded aarch64_cas4_acq_relAtom pl)
      (aarch64Cas4AcqRelSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag old0) := by
  rw [hsym]
  exact aarch64_cas4_acq_rel_atom_ok onExit pl dqLse lseFlag old0

/-! ## `__aarch64_cas8_acq_rel` -/

/-- Contract for `__aarch64_cas8_acq_rel(expected : x0, desired : x1, ptr : x2)`:
    atomically compares 64-bit `[x2]` against `x0`, storing `x1` if equal, returning the
    previous 64-bit value in `x0`, and preserving `x1..x15` and `x18`. -/
@[expose] def aarch64Cas8AcqRelSpec (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (old0 : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x2.toNat % 8 = 0⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU64 rb.x2 .full old0
  post := fun rb rb' =>
    ⌜rb'.x0 = old0 ∧ OutlineAtomicPreserved rb rb'⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU64 rb.x2 .full (if old0 == rb.x0 then rb.x1 else old0)

#derive_abi_frames aarch64Cas8AcqRelSpec

private theorem cas8_acq_rel_llsc_loop (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 expected : BitVec 64) :
    ∀ (k : Nat) (rb : MachineRegs),
      rb.x2.toNat % 8 = 0 →
      rb.x16 = expected →
      Reaches onExit (pl.atomAddr aarch64_cas8_acq_relAtom.id + 0x18#64)
        (CodeAtomLoaded aarch64_cas8_acq_relAtom pl ∗
          regsOwn rb ∗
          StackBelow rb.sp 0 ∗
          ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
          ptsTo rb.x2 .full (leBytes64 old0) ∗
          exclFuel k)
        (fun pc' => ⌜pc' = rb.x30⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
            regsOwn rb' ∗
            StackBelow rb.sp 0 ∗
            (⌜rb'.x0 = old0 ∧ OutlineAtomicPreserved rb rb'⌝ ∗
              ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
              ptsTo rb.x2 .full
                (leBytes64 (if old0 == expected then rb.x1 else old0)))) := by
  intro k
  induction k with
  | zero =>
    intro rb halign hx16
    sym_steps 2
    sym_branch hne
    · have hneq : (old0 == expected) = false := by
        simpa [hx16] using hne
      rw [hneq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      sym_ret
      exact OutlineAtomicPreserved.of_fields
    · have heq : (old0 == expected) = true := by
        simpa [hx16] using hne
      rw [heq]
      simp only [↓reduceIte]
      sym_stxr hk
      · sym_steps
        sym_ret
        exact OutlineAtomicPreserved.of_fields
      · omega
  | succ k ih =>
    intro rb halign hx16
    sym_steps 2
    sym_branch hne
    · have hneq : (old0 == expected) = false := by
        simpa [hx16] using hne
      rw [hneq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      sym_ret
      exact OutlineAtomicPreserved.of_fields
    · have heq : (old0 == expected) = true := by
        simpa [hx16] using hne
      sym_stxr _hk
      · rw [heq]
        simp only [↓reduceIte]
        sym_steps
        sym_ret
        exact OutlineAtomicPreserved.of_fields
      · sym_step
        rw [Nat.add_sub_cancel]
        norm_regs
        refine Reaches.mono_post
          (fun _ => outline_post_lift (by constructor <;> rfl) OutlineAtomicPreserved.of_fields)
          (Reaches.mono_pre (P' := CodeAtomLoaded aarch64_cas8_acq_relAtom pl ∗
              regsOwn { rb with x0 := old0,
                                x17 := (1#64 : BitVec 64).truncate 32 |>.zeroExtend 64,
                                pstate := subPState old0 rb.x16 } ∗
              StackBelow rb.sp 0 ∗
              ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
              ptsTo rb.x2 .full (leBytes64 old0) ∗
              exclFuel k)
            (by sep_perm) (ih _ halign hx16))

/-- `aarch64_cas8_acq_relAtom` satisfies `aarch64Cas8AcqRelSpec`. -/
theorem aarch64_cas8_acq_rel_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr aarch64_cas8_acq_relAtom.id)
      (CodeAtomLoaded aarch64_cas8_acq_relAtom pl)
      (aarch64Cas8AcqRelSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag old0) := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [aarch64Cas8AcqRelSpec, ptsToU8, ptsToU64]
  apply Reaches.mono_pre (P' :=
    ⌜rb.x2.toNat % 8 = 0⌝ ∗
    (CodeAtomLoaded aarch64_cas8_acq_relAtom pl ∗
      regsOwn rb ∗
      StackBelow rb.sp 0 ∗
      ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
      ptsTo rb.x2 .full (leBytes64 old0)))
  · sep_perm
  apply Reaches.pure_left
  intro halign
  sym_steps 2
  sym_branch hlse
  · -- LL/SC branch (`lseFlag = 0#8`)
    sym_steps 1
    norm_regs
    refine Reaches.intro_exclFuel fun k => ?_
    refine Reaches.mono_post
      (fun _ => outline_post_lift (by constructor <;> rfl) OutlineAtomicPreserved.of_fields)
      (Reaches.mono_pre
        (P' := CodeAtomLoaded aarch64_cas8_acq_relAtom pl ∗
          regsOwn { rb with x16 := rb.x0 } ∗
          StackBelow rb.sp 0 ∗
          ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
          ptsTo rb.x2 .full (leBytes64 old0) ∗
          exclFuel k)
        (by sep_perm)
        (cas8_acq_rel_llsc_loop onExit pl dqLse lseFlag old0 rb.x0 k
          { rb with x16 := rb.x0 } halign rfl))
  · -- LSE branch (`lseFlag ≠ 0#8`)
    sym_steps 1
    have hcas_eq :
        (if old0 == rb.x0 then leBytes64 rb.x1 else leBytes64 old0) =
        leBytes64 (if old0 == rb.x0 then rb.x1 else old0) := by
      cases (old0 == rb.x0) <;> rfl
    rw [hcas_eq]
    sym_ret
    exact OutlineAtomicPreserved.of_fields

@[fn_spec "__aarch64_cas8_acq_rel"]
theorem aarch64_cas8_acq_rel_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 : BitVec 64)
    (hsym : pl.symAddr "__aarch64_cas8_acq_rel" = pl.atomAddr aarch64_cas8_acq_relAtom.id) :
    AbiCallOk onExit (pl.symAddr "__aarch64_cas8_acq_rel")
      (CodeAtomLoaded aarch64_cas8_acq_relAtom pl)
      (aarch64Cas8AcqRelSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag old0) := by
  rw [hsym]
  exact aarch64_cas8_acq_rel_atom_ok onExit pl dqLse lseFlag old0

/-! ## `__aarch64_swp8_acq_rel` -/

/-- Contract for `__aarch64_swp8_acq_rel(desired : x0, ptr : x1)`:
    atomically swaps 64-bit `[x1]` with `x0`, returning the previous 64-bit value
    in `x0`, and preserving `x1..x15` and `x18`. -/
@[expose] def aarch64Swp8AcqRelSpec (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (old0 : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x1.toNat % 8 = 0⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU64 rb.x1 .full old0
  post := fun rb rb' =>
    ⌜rb'.x0 = old0 ∧ OutlineAtomicPreserved rb rb'⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU64 rb.x1 .full rb.x0

#derive_abi_frames aarch64Swp8AcqRelSpec

private theorem swp8_acq_rel_llsc_loop (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 desired : BitVec 64) :
    ∀ (k : Nat) (rb : MachineRegs),
      rb.x1.toNat % 8 = 0 →
      rb.x16 = desired →
      Reaches onExit (pl.atomAddr aarch64_swp8_acq_relAtom.id + 0x18#64)
        (CodeAtomLoaded aarch64_swp8_acq_relAtom pl ∗
          regsOwn rb ∗
          StackBelow rb.sp 0 ∗
          ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
          ptsTo rb.x1 .full (leBytes64 old0) ∗
          exclFuel k)
        (fun pc' => ⌜pc' = rb.x30⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
            regsOwn rb' ∗
            StackBelow rb.sp 0 ∗
            (⌜rb'.x0 = old0 ∧ OutlineAtomicPreserved rb rb'⌝ ∗
              ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
              ptsTo rb.x1 .full (leBytes64 desired))) := by
  intro k
  induction k with
  | zero =>
    intro rb halign hx16
    sym_steps 1
    sym_stxr hk
    · rw [hx16]
      sym_steps
      sym_ret
      exact OutlineAtomicPreserved.of_fields
    · omega
  | succ k ih =>
    intro rb halign hx16
    sym_steps 1
    sym_stxr _hk
    · rw [hx16]
      sym_steps
      sym_ret
      exact OutlineAtomicPreserved.of_fields
    · sym_step
      rw [Nat.add_sub_cancel]
      norm_regs
      refine Reaches.mono_post
        (fun _ => outline_post_lift (by constructor <;> rfl) OutlineAtomicPreserved.of_fields)
        (Reaches.mono_pre (P' := CodeAtomLoaded aarch64_swp8_acq_relAtom pl ∗
            regsOwn { rb with x0 := old0,
                              x17 := (1#64 : BitVec 64).truncate 32 |>.zeroExtend 64 } ∗
            StackBelow rb.sp 0 ∗
            ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
            ptsTo rb.x1 .full (leBytes64 old0) ∗
            exclFuel k)
          (by sep_perm) (ih _ halign hx16))

/-- `aarch64_swp8_acq_relAtom` satisfies `aarch64Swp8AcqRelSpec`. -/
theorem aarch64_swp8_acq_rel_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr aarch64_swp8_acq_relAtom.id)
      (CodeAtomLoaded aarch64_swp8_acq_relAtom pl)
      (aarch64Swp8AcqRelSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag old0) := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [aarch64Swp8AcqRelSpec, ptsToU8, ptsToU64]
  apply Reaches.mono_pre (P' :=
    ⌜rb.x1.toNat % 8 = 0⌝ ∗
    (CodeAtomLoaded aarch64_swp8_acq_relAtom pl ∗
      regsOwn rb ∗
      StackBelow rb.sp 0 ∗
      ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
      ptsTo rb.x1 .full (leBytes64 old0)))
  · sep_perm
  apply Reaches.pure_left
  intro halign
  sym_steps 2
  sym_branch hlse
  · -- LL/SC branch (`lseFlag = 0#8`)
    sym_steps 1
    norm_regs
    refine Reaches.intro_exclFuel fun k => ?_
    refine Reaches.mono_post
      (fun _ => outline_post_lift (by constructor <;> rfl) OutlineAtomicPreserved.of_fields)
      (Reaches.mono_pre
        (P' := CodeAtomLoaded aarch64_swp8_acq_relAtom pl ∗
          regsOwn { rb with x16 := rb.x0 } ∗
          StackBelow rb.sp 0 ∗
          ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
          ptsTo rb.x1 .full (leBytes64 old0) ∗
          exclFuel k)
        (by sep_perm)
        (swp8_acq_rel_llsc_loop onExit pl dqLse lseFlag old0 rb.x0 k
          { rb with x16 := rb.x0 } halign rfl))
  · -- LSE branch (`lseFlag ≠ 0#8`)
    sym_steps 1
    sym_ret
    exact OutlineAtomicPreserved.of_fields

@[fn_spec "__aarch64_swp8_acq_rel"]
theorem aarch64_swp8_acq_rel_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 : BitVec 64)
    (hsym : pl.symAddr "__aarch64_swp8_acq_rel" = pl.atomAddr aarch64_swp8_acq_relAtom.id) :
    AbiCallOk onExit (pl.symAddr "__aarch64_swp8_acq_rel")
      (CodeAtomLoaded aarch64_swp8_acq_relAtom pl)
      (aarch64Swp8AcqRelSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag old0) := by
  rw [hsym]
  exact aarch64_swp8_acq_rel_atom_ok onExit pl dqLse lseFlag old0

end VerifiedLibraries.RustStd
end

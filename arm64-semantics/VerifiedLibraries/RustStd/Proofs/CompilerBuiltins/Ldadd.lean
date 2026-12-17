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
# `__aarch64_ldadd*` Out-of-Line Atomic Proofs (`VerifiedLibraries.RustStd.Proofs.CompilerBuiltins.Ldadd`)

Verifies the three AArch64 LSE / LL-SC out-of-line atomic fetch-add helpers extracted in
`RustStdAtoms`:
- `aarch64_ldadd8_relAtom` (`__aarch64_ldadd8_rel`, `44` B, `ldaddl` / `ldxr` + `add` + `stlxr`)
- `aarch64_ldadd8_relaxAtom` (`__aarch64_ldadd8_relax`, `44` B, `ldadd` / `ldxr` + `add` + `stxr`)
- `aarch64_ldadd4_relAtom` (`__aarch64_ldadd4_rel`, `44` B, `ldaddl w0` / `ldxr w0` + `add w17` + `stlxr w15`)

On the LL/SC path, `stlxr w15, ...` / `stxr w15, ...` clobbers `x15` in addition to `x0`, `x16`,
`x17`, and `pstate`, so these contracts preserve `OutlineLdaddPreserved` (`x1..x14` and `x18`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink

/-- GCC/LLVM AArch64 out-of-line `ldadd` helper register preservation:
    preserves `x1..x14` and `x18` (`x0`, `x15`, `x16`, `x17`, and `pstate` may be clobbered on
    the LL/SC path; `x19..x29` and `sp` are covered by `CalleeSavedPreserved`). -/
@[expose] def OutlineLdaddPreserved (rb rb' : MachineRegs) : Prop :=
  rb'.x1 = rb.x1 ∧ rb'.x2 = rb.x2 ∧ rb'.x3 = rb.x3 ∧ rb'.x4 = rb.x4 ∧
  rb'.x5 = rb.x5 ∧ rb'.x6 = rb.x6 ∧ rb'.x7 = rb.x7 ∧ rb'.x8 = rb.x8 ∧
  rb'.x9 = rb.x9 ∧ rb'.x10 = rb.x10 ∧ rb'.x11 = rb.x11 ∧ rb'.x12 = rb.x12 ∧
  rb'.x13 = rb.x13 ∧ rb'.x14 = rb.x14 ∧ rb'.x18 = rb.x18

theorem OutlineLdaddPreserved.of_fields {rb rb' : MachineRegs}
    (h1 : rb'.x1 = rb.x1 := by rfl) (h2 : rb'.x2 = rb.x2 := by rfl)
    (h3 : rb'.x3 = rb.x3 := by rfl) (h4 : rb'.x4 = rb.x4 := by rfl)
    (h5 : rb'.x5 = rb.x5 := by rfl) (h6 : rb'.x6 = rb.x6 := by rfl)
    (h7 : rb'.x7 = rb.x7 := by rfl) (h8 : rb'.x8 = rb.x8 := by rfl)
    (h9 : rb'.x9 = rb.x9 := by rfl) (h10 : rb'.x10 = rb.x10 := by rfl)
    (h11 : rb'.x11 = rb.x11 := by rfl) (h12 : rb'.x12 = rb.x12 := by rfl)
    (h13 : rb'.x13 = rb.x13 := by rfl) (h14 : rb'.x14 = rb.x14 := by rfl)
    (h18 : rb'.x18 = rb.x18 := by rfl) :
    OutlineLdaddPreserved rb rb' :=
  ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h18⟩

theorem OutlineLdaddPreserved.refl (rb : MachineRegs) :
    OutlineLdaddPreserved rb rb :=
  OutlineLdaddPreserved.of_fields

theorem OutlineLdaddPreserved.trans {rb0 rb1 rb2 : MachineRegs}
    (h01 : OutlineLdaddPreserved rb0 rb1) (h12 : OutlineLdaddPreserved rb1 rb2) :
    OutlineLdaddPreserved rb0 rb2 := by
  rcases h01 with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a18⟩
  rcases h12 with ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b18⟩
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5,
         b6.trans a6, b7.trans a7, b8.trans a8, b9.trans a9, b10.trans a10,
         b11.trans a11, b12.trans a12, b13.trans a13, b14.trans a14, b18.trans a18⟩

/-- Contract for `__aarch64_ldadd8_{rel,relax}(delta : x0, ptr : x1)`:
    atomically adds `x0` to 64-bit `[x1]`, returning the previous 64-bit value in `x0`,
    and preserving `x1..x14` and `x18`. -/
@[expose] def aarch64Ldadd8Spec (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (old0 : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x1.toNat % 8 = 0⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU64 rb.x1 .full old0
  post := fun rb rb' =>
    ⌜rb'.x0 = old0 ∧ OutlineLdaddPreserved rb rb'⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU64 rb.x1 .full (old0 + rb.x0)

#derive_abi_frames aarch64Ldadd8Spec

/-- Contract for `__aarch64_ldadd4_rel(delta : w0, ptr : x1)`:
    atomically adds `w0` to 32-bit `[x1]`, returning the zero-extended previous 32-bit value
    in `x0`, and preserving `x1..x14` and `x18`. -/
@[expose] def aarch64Ldadd4Spec (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (old0 : BitVec 32) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x1.toNat % 4 = 0⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU32 rb.x1 .full old0
  post := fun rb rb' =>
    ⌜rb'.x0 = old0.zeroExtend 64 ∧ OutlineLdaddPreserved rb rb'⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU32 rb.x1 .full (old0 + rb.x0.truncate 32)

#derive_abi_frames aarch64Ldadd4Spec

private theorem lift_ldadd_post {P : SepProp} {rb0 rb1 : MachineRegs} {ret : BitVec 64}
    (hx30 : rb1.x30 = rb0.x30 := by rfl)
    (hsp : rb1.sp = rb0.sp := by rfl)
    (hcs : CalleeSavedPreserved rb0 rb1 := by constructor <;> rfl)
    (hlp : OutlineLdaddPreserved rb0 rb1 := by exact OutlineLdaddPreserved.of_fields)
    (pc' : BitVec 64) :
    (⌜pc' = rb1.x30⌝ ∗
      ∃ₛ rb', ⌜CalleeSavedPreserved rb1 rb'⌝ ∗
        regsOwn rb' ∗
        StackBelow rb1.sp 0 ∗
        (⌜rb'.x0 = ret ∧ OutlineLdaddPreserved rb1 rb'⌝ ∗ P)) ⊢
    (⌜pc' = rb0.x30⌝ ∗
      ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗
        StackBelow rb0.sp 0 ∗
        (⌜rb'.x0 = ret ∧ OutlineLdaddPreserved rb0 rb'⌝ ∗ P)) := by
  rw [hx30, hsp]
  exact sepConj_mono_right _ (sepExists_mono fun rb' =>
    pure_sepConj_elim_left fun hcs' =>
      pure_sepConj_intro_left (CalleeSavedPreserved.trans hcs hcs')
        (sepConj_mono_right _ (sepConj_mono_right _
          (pure_sepConj_elim_left fun ⟨hx0, hlp'⟩ =>
            pure_sepConj_intro_left ⟨hx0, OutlineLdaddPreserved.trans hlp hlp'⟩
              (Entails.refl _)))))

/-! ## `__aarch64_ldadd8_rel` -/

private theorem ldadd8_rel_llsc_loop (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 delta : BitVec 64) :
    ∀ (k : Nat) (rb : MachineRegs),
      rb.x1.toNat % 8 = 0 →
      rb.x16 = delta →
      Reaches onExit (pl.atomAddr aarch64_ldadd8_relAtom.id + 0x18#64)
        (CodeAtomLoaded aarch64_ldadd8_relAtom pl ∗
          regsOwn rb ∗
          StackBelow rb.sp 0 ∗
          ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
          ptsTo rb.x1 .full (leBytes64 old0) ∗
          exclFuel k)
        (fun pc' => ⌜pc' = rb.x30⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
            regsOwn rb' ∗
            StackBelow rb.sp 0 ∗
            (⌜rb'.x0 = old0 ∧ OutlineLdaddPreserved rb rb'⌝ ∗
              ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
              ptsTo rb.x1 .full (leBytes64 (old0 + delta)))) := by
  intro k
  induction k with
  | zero =>
    intro rb halign hx16
    sym_steps 2
    sym_stxr hk
    · rw [hx16]
      sym_steps
      sym_ret
      exact OutlineLdaddPreserved.of_fields
    · omega
  | succ k ih =>
    intro rb halign hx16
    sym_steps 2
    sym_stxr _hk
    · rw [hx16]
      sym_steps
      sym_ret
      exact OutlineLdaddPreserved.of_fields
    · sym_step
      rw [Nat.add_sub_cancel]
      norm_regs
      exact Reaches.mono_post lift_ldadd_post
        (Reaches.mono_pre
          (P' := CodeAtomLoaded aarch64_ldadd8_relAtom pl ∗
            regsOwn { rb with x0 := old0,
                              x17 := old0 + rb.x16,
                              x15 := (1#64 : BitVec 64).truncate 32 |>.zeroExtend 64 } ∗
            StackBelow rb.sp 0 ∗
            ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
            ptsTo rb.x1 .full (leBytes64 old0) ∗
            exclFuel k)
          (by sep_perm) (ih _ halign hx16))

/-- `aarch64_ldadd8_relAtom` satisfies `aarch64Ldadd8Spec`. -/
theorem aarch64_ldadd8_rel_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr aarch64_ldadd8_relAtom.id)
      (CodeAtomLoaded aarch64_ldadd8_relAtom pl)
      (aarch64Ldadd8Spec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag old0) := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [aarch64Ldadd8Spec, ptsToU8, ptsToU64]
  apply Reaches.mono_pre (P' :=
    ⌜rb.x1.toNat % 8 = 0⌝ ∗
    (CodeAtomLoaded aarch64_ldadd8_relAtom pl ∗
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
    exact Reaches.mono_post lift_ldadd_post
      (Reaches.mono_pre
        (P' := CodeAtomLoaded aarch64_ldadd8_relAtom pl ∗
          regsOwn { rb with x16 := rb.x0 } ∗
          StackBelow rb.sp 0 ∗
          ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
          ptsTo rb.x1 .full (leBytes64 old0) ∗
          exclFuel k)
        (by sep_perm)
        (ldadd8_rel_llsc_loop onExit pl dqLse lseFlag old0 rb.x0 k
          { rb with x16 := rb.x0 } halign rfl))
  · -- LSE branch (`lseFlag ≠ 0#8`)
    sym_steps 1
    sym_ret
    exact OutlineLdaddPreserved.of_fields

@[fn_spec "__aarch64_ldadd8_rel"]
theorem aarch64_ldadd8_rel_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 : BitVec 64)
    (hsym : pl.symAddr "__aarch64_ldadd8_rel" = pl.atomAddr aarch64_ldadd8_relAtom.id) :
    AbiCallOk onExit (pl.symAddr "__aarch64_ldadd8_rel")
      (CodeAtomLoaded aarch64_ldadd8_relAtom pl)
      (aarch64Ldadd8Spec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag old0) := by
  rw [hsym]
  exact aarch64_ldadd8_rel_atom_ok onExit pl dqLse lseFlag old0

/-! ## `__aarch64_ldadd8_relax` -/

private theorem ldadd8_relax_llsc_loop (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 delta : BitVec 64) :
    ∀ (k : Nat) (rb : MachineRegs),
      rb.x1.toNat % 8 = 0 →
      rb.x16 = delta →
      Reaches onExit (pl.atomAddr aarch64_ldadd8_relaxAtom.id + 0x18#64)
        (CodeAtomLoaded aarch64_ldadd8_relaxAtom pl ∗
          regsOwn rb ∗
          StackBelow rb.sp 0 ∗
          ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
          ptsTo rb.x1 .full (leBytes64 old0) ∗
          exclFuel k)
        (fun pc' => ⌜pc' = rb.x30⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
            regsOwn rb' ∗
            StackBelow rb.sp 0 ∗
            (⌜rb'.x0 = old0 ∧ OutlineLdaddPreserved rb rb'⌝ ∗
              ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
              ptsTo rb.x1 .full (leBytes64 (old0 + delta)))) := by
  intro k
  induction k with
  | zero =>
    intro rb halign hx16
    sym_steps 2
    sym_stxr hk
    · rw [hx16]
      sym_steps
      sym_ret
      exact OutlineLdaddPreserved.of_fields
    · omega
  | succ k ih =>
    intro rb halign hx16
    sym_steps 2
    sym_stxr _hk
    · rw [hx16]
      sym_steps
      sym_ret
      exact OutlineLdaddPreserved.of_fields
    · sym_step
      rw [Nat.add_sub_cancel]
      norm_regs
      exact Reaches.mono_post lift_ldadd_post
        (Reaches.mono_pre
          (P' := CodeAtomLoaded aarch64_ldadd8_relaxAtom pl ∗
            regsOwn { rb with x0 := old0,
                              x17 := old0 + rb.x16,
                              x15 := (1#64 : BitVec 64).truncate 32 |>.zeroExtend 64 } ∗
            StackBelow rb.sp 0 ∗
            ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
            ptsTo rb.x1 .full (leBytes64 old0) ∗
            exclFuel k)
          (by sep_perm) (ih _ halign hx16))

/-- `aarch64_ldadd8_relaxAtom` satisfies `aarch64Ldadd8Spec`. -/
theorem aarch64_ldadd8_relax_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr aarch64_ldadd8_relaxAtom.id)
      (CodeAtomLoaded aarch64_ldadd8_relaxAtom pl)
      (aarch64Ldadd8Spec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag old0) := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [aarch64Ldadd8Spec, ptsToU8, ptsToU64]
  apply Reaches.mono_pre (P' :=
    ⌜rb.x1.toNat % 8 = 0⌝ ∗
    (CodeAtomLoaded aarch64_ldadd8_relaxAtom pl ∗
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
    exact Reaches.mono_post lift_ldadd_post
      (Reaches.mono_pre
        (P' := CodeAtomLoaded aarch64_ldadd8_relaxAtom pl ∗
          regsOwn { rb with x16 := rb.x0 } ∗
          StackBelow rb.sp 0 ∗
          ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
          ptsTo rb.x1 .full (leBytes64 old0) ∗
          exclFuel k)
        (by sep_perm)
        (ldadd8_relax_llsc_loop onExit pl dqLse lseFlag old0 rb.x0 k
          { rb with x16 := rb.x0 } halign rfl))
  · -- LSE branch (`lseFlag ≠ 0#8`)
    sym_steps 1
    sym_ret
    exact OutlineLdaddPreserved.of_fields

@[fn_spec "__aarch64_ldadd8_relax"]
theorem aarch64_ldadd8_relax_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 : BitVec 64)
    (hsym : pl.symAddr "__aarch64_ldadd8_relax" = pl.atomAddr aarch64_ldadd8_relaxAtom.id) :
    AbiCallOk onExit (pl.symAddr "__aarch64_ldadd8_relax")
      (CodeAtomLoaded aarch64_ldadd8_relaxAtom pl)
      (aarch64Ldadd8Spec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag old0) := by
  rw [hsym]
  exact aarch64_ldadd8_relax_atom_ok onExit pl dqLse lseFlag old0

/-! ## `__aarch64_ldadd4_rel` -/

private theorem ldadd4_rel_llsc_loop (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 delta : BitVec 32) :
    ∀ (k : Nat) (rb : MachineRegs),
      rb.x1.toNat % 4 = 0 →
      rb.x16.truncate 32 = delta →
      Reaches onExit (pl.atomAddr aarch64_ldadd4_relAtom.id + 0x18#64)
        (CodeAtomLoaded aarch64_ldadd4_relAtom pl ∗
          regsOwn rb ∗
          StackBelow rb.sp 0 ∗
          ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
          ptsTo rb.x1 .full (leBytes32 old0) ∗
          exclFuel k)
        (fun pc' => ⌜pc' = rb.x30⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
            regsOwn rb' ∗
            StackBelow rb.sp 0 ∗
            (⌜rb'.x0 = old0.zeroExtend 64 ∧ OutlineLdaddPreserved rb rb'⌝ ∗
              ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
              ptsTo rb.x1 .full (leBytes32 (old0 + delta)))) := by
  intro k
  induction k with
  | zero =>
    intro rb halign hx16
    sym_steps 2
    sym_stxr hk
    · rw [hx16]
      sym_steps
      sym_ret
      exact OutlineLdaddPreserved.of_fields
    · omega
  | succ k ih =>
    intro rb halign hx16
    sym_steps 2
    sym_stxr _hk
    · rw [hx16]
      sym_steps
      sym_ret
      exact OutlineLdaddPreserved.of_fields
    · sym_step
      rw [Nat.add_sub_cancel]
      norm_regs
      exact Reaches.mono_post lift_ldadd_post
        (Reaches.mono_pre
          (P' := CodeAtomLoaded aarch64_ldadd4_relAtom pl ∗
            regsOwn { rb with x0 := old0.zeroExtend 64,
                              x17 := BitVec.zeroExtend 64 (old0 + BitVec.truncate 32 rb.x16),
                              x15 := (1#64 : BitVec 64).truncate 32 |>.zeroExtend 64 } ∗
            StackBelow rb.sp 0 ∗
            ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
            ptsTo rb.x1 .full (leBytes32 old0) ∗
            exclFuel k)
          (by sep_perm) (ih _ halign hx16))

/-- `aarch64_ldadd4_relAtom` satisfies `aarch64Ldadd4Spec`. -/
theorem aarch64_ldadd4_rel_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 : BitVec 32) :
    AbiCallOk onExit (pl.atomAddr aarch64_ldadd4_relAtom.id)
      (CodeAtomLoaded aarch64_ldadd4_relAtom pl)
      (aarch64Ldadd4Spec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag old0) := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [aarch64Ldadd4Spec, ptsToU8, ptsToU32]
  apply Reaches.mono_pre (P' :=
    ⌜rb.x1.toNat % 4 = 0⌝ ∗
    (CodeAtomLoaded aarch64_ldadd4_relAtom pl ∗
      regsOwn rb ∗
      StackBelow rb.sp 0 ∗
      ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
      ptsTo rb.x1 .full (leBytes32 old0)))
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
      bv_solve
    exact Reaches.mono_post lift_ldadd_post
      (Reaches.mono_pre
        (P' := CodeAtomLoaded aarch64_ldadd4_relAtom pl ∗
          regsOwn { rb with x16 := x16Val } ∗
          StackBelow rb.sp 0 ∗
          ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
          ptsTo rb.x1 .full (leBytes32 old0) ∗
          exclFuel k)
        (by sep_perm)
        (ldadd4_rel_llsc_loop onExit pl dqLse lseFlag old0 (rb.x0.truncate 32) k
          { rb with x16 := x16Val } halign hx16))
  · -- LSE branch (`lseFlag ≠ 0#8`)
    sym_steps 1
    have hsum :
        BitVec.truncate 32 (BitVec.zeroExtend 64 old0 + (rb.x0 &&& 4294967295#64)) =
        old0 + BitVec.truncate 32 rb.x0 := by
      bv_solve
    rw [hsum]
    sym_ret
    exact OutlineLdaddPreserved.of_fields

@[fn_spec "__aarch64_ldadd4_rel"]
theorem aarch64_ldadd4_rel_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 : BitVec 32)
    (hsym : pl.symAddr "__aarch64_ldadd4_rel" = pl.atomAddr aarch64_ldadd4_relAtom.id) :
    AbiCallOk onExit (pl.symAddr "__aarch64_ldadd4_rel")
      (CodeAtomLoaded aarch64_ldadd4_relAtom pl)
      (aarch64Ldadd4Spec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag old0) := by
  rw [hsym]
  exact aarch64_ldadd4_rel_atom_ok onExit pl dqLse lseFlag old0

end VerifiedLibraries.RustStd
end

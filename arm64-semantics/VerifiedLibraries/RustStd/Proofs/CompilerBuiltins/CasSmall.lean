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
# Sub-Word Out-of-Line Atomic CAS Proofs (`VerifiedLibraries.RustStd.Proofs.CompilerBuiltins.CasSmall`)

Verifies the three sub-word AArch64 LSE/LL-SC out-of-line atomic CAS helpers in `RustStdAtoms`:
- `aarch64_cas1_acqAtom` (`__aarch64_cas1_acq`, `48` B): `casab` / `uxtb`+`ldaxrb`+`cmp`+`stxrb`
- `aarch64_cas1_acq_relAtom` (`__aarch64_cas1_acq_rel`, `48` B): `casalb` / `uxtb`+`ldaxrb`+`cmp`+`stlxrb`
- `aarch64_cas2_acq_relAtom` (`__aarch64_cas2_acq_rel`, `48` B): `casalh` / `uxth`+`ldaxrh`+`cmp`+`stlxrh`

All three preserve `OutlineAtomicPreserved rb rb'` (`x1..x15` and `x18`, clobbering only `x0`,
`x16`, `x17`, and `pstate`) and work for arbitrary `lseFlag : BitVec 8` and `dqLse : Dfrac`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink

/-! ## Specifications (`aarch64Cas1Spec`, `aarch64Cas2Spec`) -/

/-- Contract for 1-byte `__aarch64_cas1_{acq,acq_rel}(expected : w0, desired : w1, ptr : x2)`:
    atomically compares byte `[x2]` against `w0.truncate 8`, storing `w1.truncate 8` if equal,
    returning the zero-extended previous byte in `x0`, and preserving `x1..x15` and `x18`. -/
@[expose] def aarch64Cas1Spec (lseAddr : BitVec 64) (dqLse : Dfrac)
    (lseFlag old0 : BitVec 8) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU8 rb.x2 .full old0
  post := fun rb rb' =>
    ⌜rb'.x0 = old0.zeroExtend 64 ∧ OutlineAtomicPreserved rb rb'⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU8 rb.x2 .full (if old0 == rb.x0.truncate 8 then rb.x1.truncate 8 else old0)

#derive_abi_frames aarch64Cas1Spec

/-- Contract for 2-byte `__aarch64_cas2_acq_rel(expected : w0, desired : w1, ptr : x2)`:
    atomically compares 2-byte-aligned `[x2]` against `w0.truncate 16`, storing `w1.truncate 16`
    if equal, returning the zero-extended previous halfword in `x0`, and preserving `x1..x15`
    and `x18`. -/
@[expose] def aarch64Cas2Spec (lseAddr : BitVec 64) (dqLse : Dfrac)
    (lseFlag : BitVec 8) (old0 : BitVec 16) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x2.toNat % 2 = 0⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU16 rb.x2 .full old0
  post := fun rb rb' =>
    ⌜rb'.x0 = old0.zeroExtend 64 ∧ OutlineAtomicPreserved rb rb'⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU16 rb.x2 .full (if old0 == rb.x0.truncate 16 then rb.x1.truncate 16 else old0)

#derive_abi_frames aarch64Cas2Spec

/-! ## Private BitVec Helpers -/

private theorem zeroExtend_beq_eq {w n : Nat} (hle : w ≤ n) (a b : BitVec w) :
    (a.zeroExtend n == b.zeroExtend n) = (a == b) := by
  cases h : (a == b)
  · simp only [beq_eq_false_iff_ne] at h ⊢
    intro heq
    apply h
    apply BitVec.eq_of_toNat_eq
    have hnat := congrArg BitVec.toNat heq
    have hpow : 2 ^ w ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hle
    have ha : a.toNat < 2 ^ n := Nat.lt_of_lt_of_le a.isLt hpow
    have hb : b.toNat < 2 ^ n := Nat.lt_of_lt_of_le b.isLt hpow
    simpa [BitVec.toNat_setWidth, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hnat
  · rw [beq_iff_eq] at h ⊢
    rw [h]

private theorem uxtb_truncate32 (x : BitVec 64) :
    (BitVec.zeroExtend 64
      (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 x) &&&
          BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1)))).truncate 32 =
    (x.truncate 8).zeroExtend 32 := by
  have hmask : BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1) = 0xff#64 := by decide
  rw [hmask]
  apply BitVec.eq_of_toNat_eq
  have hmod : (x.toNat % 2 ^ 32) &&& 255 = x.toNat % 256 := by
    rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  simp [hmod]
  omega

private theorem uxth_truncate32 (x : BitVec 64) :
    (BitVec.zeroExtend 64
      (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 x) &&&
          BitVec.ofNat 64 (Nat.shiftLeft 1 16 - 1)))).truncate 32 =
    (x.truncate 16).zeroExtend 32 := by
  have hmask : BitVec.ofNat 64 (Nat.shiftLeft 1 16 - 1) = 0xffff#64 := by decide
  rw [hmask]
  apply BitVec.eq_of_toNat_eq
  have hmod : (x.toNat % 2 ^ 32) &&& 65535 = x.toNat % 65536 := by
    rw [show (65535 : Nat) = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  simp [hmod]
  omega

/-! ## 1. `__aarch64_cas1_acq` (`48` B) -/

private theorem cas1_acq_llsc_loop (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqLse : Dfrac) (lseFlag old0 expected : BitVec 8) :
    ∀ (k : Nat) (rb : MachineRegs),
      rb.x16.truncate 32 = expected.zeroExtend 32 →
      Reaches onExit (pl.atomAddr aarch64_cas1_acqAtom.id + 0x18#64)
        (CodeAtomLoaded aarch64_cas1_acqAtom pl ∗
          regsOwn rb ∗
          StackBelow rb.sp 0 ∗
          ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
          ptsTo rb.x2 .full [old0] ∗
          exclFuel k)
        (fun pc' => ⌜pc' = rb.x30⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
            regsOwn rb' ∗
            StackBelow rb.sp 0 ∗
            (⌜rb'.x0 = old0.zeroExtend 64 ∧ OutlineAtomicPreserved rb rb'⌝ ∗
              ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
              ptsTo rb.x2 .full [if old0 == expected then rb.x1.truncate 8 else old0])) := by
  intro k
  induction k with
  | zero =>
    intro rb hx16
    sym_steps 2
    sym_branch hne
    · have hneq : (old0 == expected) = false := by
        rw [← zeroExtend_beq_eq (n := 32) (by omega)]
        simpa [hx16] using hne
      rw [hneq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      sym_ret
      exact OutlineAtomicPreserved.of_fields
    · have heq : (old0 == expected) = true := by
        rw [← zeroExtend_beq_eq (n := 32) (by omega)]
        simpa [hx16] using hne
      rw [heq]
      simp only [↓reduceIte]
      sym_stxr hk
      · sym_steps
        sym_ret
        exact OutlineAtomicPreserved.of_fields
      · omega
  | succ k ih =>
    intro rb hx16
    sym_steps 2
    sym_branch hne
    · have hneq : (old0 == expected) = false := by
        rw [← zeroExtend_beq_eq (n := 32) (by omega)]
        simpa [hx16] using hne
      rw [hneq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      sym_ret
      exact OutlineAtomicPreserved.of_fields
    · have heq : (old0 == expected) = true := by
        rw [← zeroExtend_beq_eq (n := 32) (by omega)]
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
        refine Reaches.mono_post (fun _ => ?_)
          (Reaches.mono_pre
            (P' := CodeAtomLoaded aarch64_cas1_acqAtom pl ∗
              regsOwn { rb with x0 := old0.zeroExtend 64,
                                x17 := (1#64 : BitVec 64).truncate 32 |>.zeroExtend 64,
                                pstate := subPState (old0.zeroExtend 32) (rb.x16.truncate 32) } ∗
              StackBelow rb.sp 0 ∗
              ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
              ptsTo rb.x2 .full [old0] ∗
              exclFuel k)
            (by sep_perm) (ih _ hx16))
        exact sepConj_mono_right _ (sepExists_mono fun rb' =>
          pure_sepConj_elim_left fun hcs' =>
            pure_sepConj_intro_left
              (CalleeSavedPreserved.trans (by constructor <;> rfl) hcs')
              (sepConj_mono_right _ (sepConj_mono_right _
                (pure_sepConj_elim_left fun ⟨hx0, hoa⟩ =>
                  pure_sepConj_intro_left
                    ⟨hx0, OutlineAtomicPreserved.trans OutlineAtomicPreserved.of_fields hoa⟩
                    (Entails.refl _)))))

/-- `aarch64_cas1_acqAtom` satisfies `aarch64Cas1Spec`. -/
theorem aarch64_cas1_acq_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqLse : Dfrac) (lseFlag old0 : BitVec 8) :
    AbiCallOk onExit (pl.atomAddr aarch64_cas1_acqAtom.id)
      (CodeAtomLoaded aarch64_cas1_acqAtom pl)
      (aarch64Cas1Spec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag old0) := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [aarch64Cas1Spec, ptsToU8]
  sym_steps 2
  sym_branch hlse
  · -- LL/SC branch (`lseFlag = 0#8`)
    sym_steps 1
    norm_regs
    refine Reaches.intro_exclFuel fun k => ?_
    let x16Val : BitVec 64 :=
      BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x0) &&&
            BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1)))
    have hx16 : x16Val.truncate 32 = (rb.x0.truncate 8).zeroExtend 32 := uxtb_truncate32 rb.x0
    refine Reaches.mono_post (fun _ => ?_)
      (Reaches.mono_pre
        (P' := CodeAtomLoaded aarch64_cas1_acqAtom pl ∗
          regsOwn { rb with x16 := x16Val } ∗
          StackBelow rb.sp 0 ∗
          ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
          ptsTo rb.x2 .full [old0] ∗
          exclFuel k)
        (by sep_perm)
        (cas1_acq_llsc_loop onExit pl dqLse lseFlag old0 (rb.x0.truncate 8) k
          { rb with x16 := x16Val } hx16))
    exact sepConj_mono_right _ (sepExists_mono fun rb' =>
      pure_sepConj_elim_left fun hcs' =>
        pure_sepConj_intro_left
          (CalleeSavedPreserved.trans (by constructor <;> rfl) hcs')
          (sepConj_mono_right _ (sepConj_mono_right _
            (pure_sepConj_elim_left fun ⟨hx0, hoa⟩ =>
              pure_sepConj_intro_left
                ⟨hx0, OutlineAtomicPreserved.trans OutlineAtomicPreserved.of_fields hoa⟩
                (Entails.refl _)))))
  · -- LSE branch (`lseFlag ≠ 0#8`)
    sym_steps 1
    have hcas_eq :
        ptsTo rb.x2 .full
          (if (old0.zeroExtend 64 == (rb.x0.truncate 8).zeroExtend 64) = true
           then [rb.x1.truncate 8] else [old0]) =
        ptsTo rb.x2 .full
          [if (old0 == rb.x0.truncate 8) = true then rb.x1.truncate 8 else old0] := by
      rw [zeroExtend_beq_eq (n := 64) (by omega)]
      cases (old0 == rb.x0.truncate 8) <;> rfl
    sep_rw [hcas_eq]
    sym_ret
    exact OutlineAtomicPreserved.of_fields

@[fn_spec "__aarch64_cas1_acq"]
theorem aarch64_cas1_acq_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqLse : Dfrac) (lseFlag old0 : BitVec 8)
    (hsym : pl.symAddr "__aarch64_cas1_acq" = pl.atomAddr aarch64_cas1_acqAtom.id) :
    AbiCallOk onExit (pl.symAddr "__aarch64_cas1_acq")
      (CodeAtomLoaded aarch64_cas1_acqAtom pl)
      (aarch64Cas1Spec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag old0) := by
  rw [hsym]
  exact aarch64_cas1_acq_atom_ok onExit pl dqLse lseFlag old0

/-! ## 2. `__aarch64_cas1_acq_rel` (`48` B) -/

private theorem cas1_acq_rel_llsc_loop (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqLse : Dfrac) (lseFlag old0 expected : BitVec 8) :
    ∀ (k : Nat) (rb : MachineRegs),
      rb.x16.truncate 32 = expected.zeroExtend 32 →
      Reaches onExit (pl.atomAddr aarch64_cas1_acq_relAtom.id + 0x18#64)
        (CodeAtomLoaded aarch64_cas1_acq_relAtom pl ∗
          regsOwn rb ∗
          StackBelow rb.sp 0 ∗
          ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
          ptsTo rb.x2 .full [old0] ∗
          exclFuel k)
        (fun pc' => ⌜pc' = rb.x30⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
            regsOwn rb' ∗
            StackBelow rb.sp 0 ∗
            (⌜rb'.x0 = old0.zeroExtend 64 ∧ OutlineAtomicPreserved rb rb'⌝ ∗
              ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
              ptsTo rb.x2 .full [if old0 == expected then rb.x1.truncate 8 else old0])) := by
  intro k
  induction k with
  | zero =>
    intro rb hx16
    sym_steps 2
    sym_branch hne
    · have hneq : (old0 == expected) = false := by
        rw [← zeroExtend_beq_eq (n := 32) (by omega)]
        simpa [hx16] using hne
      rw [hneq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      sym_ret
      exact OutlineAtomicPreserved.of_fields
    · have heq : (old0 == expected) = true := by
        rw [← zeroExtend_beq_eq (n := 32) (by omega)]
        simpa [hx16] using hne
      rw [heq]
      simp only [↓reduceIte]
      sym_stxr hk
      · sym_steps
        sym_ret
        exact OutlineAtomicPreserved.of_fields
      · omega
  | succ k ih =>
    intro rb hx16
    sym_steps 2
    sym_branch hne
    · have hneq : (old0 == expected) = false := by
        rw [← zeroExtend_beq_eq (n := 32) (by omega)]
        simpa [hx16] using hne
      rw [hneq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      sym_ret
      exact OutlineAtomicPreserved.of_fields
    · have heq : (old0 == expected) = true := by
        rw [← zeroExtend_beq_eq (n := 32) (by omega)]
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
        refine Reaches.mono_post (fun _ => ?_)
          (Reaches.mono_pre
            (P' := CodeAtomLoaded aarch64_cas1_acq_relAtom pl ∗
              regsOwn { rb with x0 := old0.zeroExtend 64,
                                x17 := (1#64 : BitVec 64).truncate 32 |>.zeroExtend 64,
                                pstate := subPState (old0.zeroExtend 32) (rb.x16.truncate 32) } ∗
              StackBelow rb.sp 0 ∗
              ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
              ptsTo rb.x2 .full [old0] ∗
              exclFuel k)
            (by sep_perm) (ih _ hx16))
        exact sepConj_mono_right _ (sepExists_mono fun rb' =>
          pure_sepConj_elim_left fun hcs' =>
            pure_sepConj_intro_left
              (CalleeSavedPreserved.trans (by constructor <;> rfl) hcs')
              (sepConj_mono_right _ (sepConj_mono_right _
                (pure_sepConj_elim_left fun ⟨hx0, hoa⟩ =>
                  pure_sepConj_intro_left
                    ⟨hx0, OutlineAtomicPreserved.trans OutlineAtomicPreserved.of_fields hoa⟩
                    (Entails.refl _)))))

/-- `aarch64_cas1_acq_relAtom` satisfies `aarch64Cas1Spec`. -/
theorem aarch64_cas1_acq_rel_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqLse : Dfrac) (lseFlag old0 : BitVec 8) :
    AbiCallOk onExit (pl.atomAddr aarch64_cas1_acq_relAtom.id)
      (CodeAtomLoaded aarch64_cas1_acq_relAtom pl)
      (aarch64Cas1Spec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag old0) := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [aarch64Cas1Spec, ptsToU8]
  sym_steps 2
  sym_branch hlse
  · -- LL/SC branch (`lseFlag = 0#8`)
    sym_steps 1
    norm_regs
    refine Reaches.intro_exclFuel fun k => ?_
    let x16Val : BitVec 64 :=
      BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x0) &&&
            BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1)))
    have hx16 : x16Val.truncate 32 = (rb.x0.truncate 8).zeroExtend 32 := uxtb_truncate32 rb.x0
    refine Reaches.mono_post (fun _ => ?_)
      (Reaches.mono_pre
        (P' := CodeAtomLoaded aarch64_cas1_acq_relAtom pl ∗
          regsOwn { rb with x16 := x16Val } ∗
          StackBelow rb.sp 0 ∗
          ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
          ptsTo rb.x2 .full [old0] ∗
          exclFuel k)
        (by sep_perm)
        (cas1_acq_rel_llsc_loop onExit pl dqLse lseFlag old0 (rb.x0.truncate 8) k
          { rb with x16 := x16Val } hx16))
    exact sepConj_mono_right _ (sepExists_mono fun rb' =>
      pure_sepConj_elim_left fun hcs' =>
        pure_sepConj_intro_left
          (CalleeSavedPreserved.trans (by constructor <;> rfl) hcs')
          (sepConj_mono_right _ (sepConj_mono_right _
            (pure_sepConj_elim_left fun ⟨hx0, hoa⟩ =>
              pure_sepConj_intro_left
                ⟨hx0, OutlineAtomicPreserved.trans OutlineAtomicPreserved.of_fields hoa⟩
                (Entails.refl _)))))
  · -- LSE branch (`lseFlag ≠ 0#8`)
    sym_steps 1
    have hcas_eq :
        ptsTo rb.x2 .full
          (if (old0.zeroExtend 64 == (rb.x0.truncate 8).zeroExtend 64) = true
           then [rb.x1.truncate 8] else [old0]) =
        ptsTo rb.x2 .full
          [if (old0 == rb.x0.truncate 8) = true then rb.x1.truncate 8 else old0] := by
      rw [zeroExtend_beq_eq (n := 64) (by omega)]
      cases (old0 == rb.x0.truncate 8) <;> rfl
    sep_rw [hcas_eq]
    sym_ret
    exact OutlineAtomicPreserved.of_fields

@[fn_spec "__aarch64_cas1_acq_rel"]
theorem aarch64_cas1_acq_rel_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqLse : Dfrac) (lseFlag old0 : BitVec 8)
    (hsym : pl.symAddr "__aarch64_cas1_acq_rel" = pl.atomAddr aarch64_cas1_acq_relAtom.id) :
    AbiCallOk onExit (pl.symAddr "__aarch64_cas1_acq_rel")
      (CodeAtomLoaded aarch64_cas1_acq_relAtom pl)
      (aarch64Cas1Spec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag old0) := by
  rw [hsym]
  exact aarch64_cas1_acq_rel_atom_ok onExit pl dqLse lseFlag old0

/-! ## 3. `__aarch64_cas2_acq_rel` (`48` B) -/

private theorem cas2_acq_rel_llsc_loop (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 expected : BitVec 16) :
    ∀ (k : Nat) (rb : MachineRegs),
      rb.x2.toNat % 2 = 0 →
      rb.x16.truncate 32 = expected.zeroExtend 32 →
      Reaches onExit (pl.atomAddr aarch64_cas2_acq_relAtom.id + 0x18#64)
        (CodeAtomLoaded aarch64_cas2_acq_relAtom pl ∗
          regsOwn rb ∗
          StackBelow rb.sp 0 ∗
          ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
          ptsTo rb.x2 .full (leBytes16 old0) ∗
          exclFuel k)
        (fun pc' => ⌜pc' = rb.x30⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
            regsOwn rb' ∗
            StackBelow rb.sp 0 ∗
            (⌜rb'.x0 = old0.zeroExtend 64 ∧ OutlineAtomicPreserved rb rb'⌝ ∗
              ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
              ptsTo rb.x2 .full
                (leBytes16 (if old0 == expected then rb.x1.truncate 16 else old0)))) := by
  intro k
  induction k with
  | zero =>
    intro rb halign hx16
    sym_steps 2
    sym_branch hne
    · have hneq : (old0 == expected) = false := by
        rw [← zeroExtend_beq_eq (n := 32) (by omega)]
        simpa [hx16] using hne
      rw [hneq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      sym_ret
      exact OutlineAtomicPreserved.of_fields
    · have heq : (old0 == expected) = true := by
        rw [← zeroExtend_beq_eq (n := 32) (by omega)]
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
        rw [← zeroExtend_beq_eq (n := 32) (by omega)]
        simpa [hx16] using hne
      rw [hneq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      sym_ret
      exact OutlineAtomicPreserved.of_fields
    · have heq : (old0 == expected) = true := by
        rw [← zeroExtend_beq_eq (n := 32) (by omega)]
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
        refine Reaches.mono_post (fun _ => ?_)
          (Reaches.mono_pre
            (P' := CodeAtomLoaded aarch64_cas2_acq_relAtom pl ∗
              regsOwn { rb with x0 := old0.zeroExtend 64,
                                x17 := (1#64 : BitVec 64).truncate 32 |>.zeroExtend 64,
                                pstate := subPState (old0.zeroExtend 32) (rb.x16.truncate 32) } ∗
              StackBelow rb.sp 0 ∗
              ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
              ptsTo rb.x2 .full (leBytes16 old0) ∗
              exclFuel k)
            (by sep_perm) (ih _ halign hx16))
        exact sepConj_mono_right _ (sepExists_mono fun rb' =>
          pure_sepConj_elim_left fun hcs' =>
            pure_sepConj_intro_left
              (CalleeSavedPreserved.trans (by constructor <;> rfl) hcs')
              (sepConj_mono_right _ (sepConj_mono_right _
                (pure_sepConj_elim_left fun ⟨hx0, hoa⟩ =>
                  pure_sepConj_intro_left
                    ⟨hx0, OutlineAtomicPreserved.trans OutlineAtomicPreserved.of_fields hoa⟩
                    (Entails.refl _)))))

/-- `aarch64_cas2_acq_relAtom` satisfies `aarch64Cas2Spec`. -/
theorem aarch64_cas2_acq_rel_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 : BitVec 16) :
    AbiCallOk onExit (pl.atomAddr aarch64_cas2_acq_relAtom.id)
      (CodeAtomLoaded aarch64_cas2_acq_relAtom pl)
      (aarch64Cas2Spec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag old0) := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [aarch64Cas2Spec, ptsToU8, ptsToU16]
  apply Reaches.mono_pre (P' :=
    ⌜rb.x2.toNat % 2 = 0⌝ ∗
    (CodeAtomLoaded aarch64_cas2_acq_relAtom pl ∗
      regsOwn rb ∗
      StackBelow rb.sp 0 ∗
      ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
      ptsTo rb.x2 .full (leBytes16 old0)))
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
          (BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x0) &&&
            BitVec.ofNat 64 (Nat.shiftLeft 1 16 - 1)))
    have hx16 : x16Val.truncate 32 = (rb.x0.truncate 16).zeroExtend 32 := uxth_truncate32 rb.x0
    refine Reaches.mono_post (fun _ => ?_)
      (Reaches.mono_pre
        (P' := CodeAtomLoaded aarch64_cas2_acq_relAtom pl ∗
          regsOwn { rb with x16 := x16Val } ∗
          StackBelow rb.sp 0 ∗
          ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
          ptsTo rb.x2 .full (leBytes16 old0) ∗
          exclFuel k)
        (by sep_perm)
        (cas2_acq_rel_llsc_loop onExit pl dqLse lseFlag old0 (rb.x0.truncate 16) k
          { rb with x16 := x16Val } halign hx16))
    exact sepConj_mono_right _ (sepExists_mono fun rb' =>
      pure_sepConj_elim_left fun hcs' =>
        pure_sepConj_intro_left
          (CalleeSavedPreserved.trans (by constructor <;> rfl) hcs')
          (sepConj_mono_right _ (sepConj_mono_right _
            (pure_sepConj_elim_left fun ⟨hx0, hoa⟩ =>
              pure_sepConj_intro_left
                ⟨hx0, OutlineAtomicPreserved.trans OutlineAtomicPreserved.of_fields hoa⟩
                (Entails.refl _)))))
  · -- LSE branch (`lseFlag ≠ 0#8`)
    sym_steps 1
    have hcas_eq :
        ptsTo rb.x2 .full
          (if (old0.zeroExtend 64 == (rb.x0.truncate 16).zeroExtend 64) = true
           then leBytes16 (rb.x1.truncate 16) else leBytes16 old0) =
        ptsTo rb.x2 .full
          (leBytes16 (if (old0 == rb.x0.truncate 16) = true then rb.x1.truncate 16 else old0)) := by
      rw [zeroExtend_beq_eq (n := 64) (by omega)]
      cases (old0 == rb.x0.truncate 16) <;> rfl
    sep_rw [hcas_eq]
    sym_ret
    exact OutlineAtomicPreserved.of_fields

@[fn_spec "__aarch64_cas2_acq_rel"]
theorem aarch64_cas2_acq_rel_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 : BitVec 16)
    (hsym : pl.symAddr "__aarch64_cas2_acq_rel" = pl.atomAddr aarch64_cas2_acq_relAtom.id) :
    AbiCallOk onExit (pl.symAddr "__aarch64_cas2_acq_rel")
      (CodeAtomLoaded aarch64_cas2_acq_relAtom pl)
      (aarch64Cas2Spec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag old0) := by
  rw [hsym]
  exact aarch64_cas2_acq_rel_atom_ok onExit pl dqLse lseFlag old0

end VerifiedLibraries.RustStd
end

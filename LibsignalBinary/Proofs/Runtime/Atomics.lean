/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Runtime.Spec

/-!
# Out-of-Line `compiler_builtins` Atomics (`LibsignalBinary.Proofs.Runtime.Atomics`)

Verifies the 3 `compiler_builtins` out-of-line atomic code atoms in `GeneratedLean.RuntimeAtoms`
across both the `have_lse_atomics = 0#8` LL/SC loop (`Reaches.intro_exclFuel`) and the LSE fast path
([LibsignalBinary](../../../README.md)).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Runtime.Atomics

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Entails Dfrac MachineRegs AbiCallOk Reaches
  CalleeSavedPreserved CodeAtomLoaded StackBelow regsOwn ptsTo ptsToU8 ptsToU64 exclFuel subPState
  sepConj_mono_right sepExists_mono pure_sepConj_elim_left pure_sepConj_intro_left)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.RustStd (OutlineAtomicPreserved aarch64Cas8AcqSpec)
open LibsignalBinary.Generated.Runtime (
  aarch64_cas8_acq_relAtom aarch64_ldadd8_relAtom aarch64_ldadd8_relaxAtom)
open LibsignalBinary.Proofs.Runtime.Defs (
  OutlineLdaddPreserved aarch64Cas8AcqRelSpec aarch64Ldadd8Spec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)

private theorem atomic_post_lift {pc' : BitVec 64} {rb rb1 : MachineRegs} {S R : SepProp}
    {P : MachineRegs → MachineRegs → Prop} {old0 : BitVec 64}
    (hcs : CalleeSavedPreserved rb rb1) (hP : ∀ rb', P rb1 rb' → P rb rb') :
    (⌜pc' = rb1.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb1 rb'⌝ ∗ regsOwn rb' ∗ S ∗
      (⌜rb'.x0 = old0 ∧ P rb1 rb'⌝ ∗ R)) ⊢
    (⌜pc' = rb1.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ S ∗
      (⌜rb'.x0 = old0 ∧ P rb rb'⌝ ∗ R)) :=
  sepConj_mono_right _ (sepExists_mono fun rb' => pure_sepConj_elim_left fun hcs' =>
    pure_sepConj_intro_left (CalleeSavedPreserved.trans hcs hcs')
      (sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_elim_left fun ⟨hx0, hoa⟩ =>
        pure_sepConj_intro_left ⟨hx0, hP rb' hoa⟩ (Entails.refl _)))))

/-! ## 1. `__aarch64_cas8_acq_rel` -/

private theorem cas8_acq_rel_llsc_loop (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 expected : BitVec 64) :
    ∀ (k : Nat) (rb : MachineRegs), rb.x2.toNat % 8 = 0 → rb.x16 = expected →
      Reaches onExit (pl.atomAddr aarch64_cas8_acq_relAtom.id + 0x18#64)
        (CodeAtomLoaded aarch64_cas8_acq_relAtom pl ∗ regsOwn rb ∗ StackBelow rb.sp 0 ∗
          ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
          ptsTo rb.x2 .full (leBytes64 old0) ∗ exclFuel k)
        (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
          StackBelow rb.sp 0 ∗ (⌜rb'.x0 = old0 ∧ OutlineAtomicPreserved rb rb'⌝ ∗
            ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
            ptsTo rb.x2 .full (leBytes64 (if old0 == expected then rb.x1 else old0)))) := by
  intro k; induction k with
  | zero | succ k ih =>
    intro rb halign hx16; sym_steps 2; sym_branch hne
    · have hneq : (old0 == expected) = false := by simpa [hx16] using hne
      rw [hneq]; simp only [Bool.false_eq_true, ↓reduceIte]; sym_ret; exact OutlineAtomicPreserved.of_fields
    · have heq : (old0 == expected) = true := by simpa [hx16] using hne
      sym_stxr hk
      · rw [heq]; simp only [↓reduceIte]; sym_steps; sym_ret; exact OutlineAtomicPreserved.of_fields
      · first
        | omega
        | (sym_step; rw [Nat.add_sub_cancel]; norm_regs
           let rb1 : MachineRegs :=
             { rb with x0 := old0, x17 := ((1#64 : BitVec 64).truncate 32).zeroExtend 64,
                       pstate := subPState old0 rb.x16 }
           refine Reaches.mono_post (fun _ => atomic_post_lift (rb := rb) (rb1 := rb1)
             (by constructor <;> rfl)
             fun _ hoa => OutlineAtomicPreserved.trans OutlineAtomicPreserved.of_fields hoa)
             (Reaches.mono_pre (P' := CodeAtomLoaded aarch64_cas8_acq_relAtom pl ∗
               regsOwn rb1 ∗ StackBelow rb.sp 0 ∗
               ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
               ptsTo rb.x2 .full (leBytes64 old0) ∗ exclFuel k) (by sep_perm) (ih rb1 halign hx16)))

/-- `aarch64_cas8_acq_relAtom` satisfies `aarch64Cas8AcqRelSpec`. -/
theorem aarch64_cas8_acq_rel_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr aarch64_cas8_acq_relAtom.id)
      (CodeAtomLoaded aarch64_cas8_acq_relAtom pl)
      (aarch64Cas8AcqRelSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag old0) := by
  apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [aarch64Cas8AcqRelSpec, aarch64Cas8AcqSpec, ptsToU8, ptsToU64]
  apply Reaches.mono_pre (P' := ⌜rb.x2.toNat % 8 = 0⌝ ∗ (CodeAtomLoaded aarch64_cas8_acq_relAtom pl ∗
    regsOwn rb ∗ StackBelow rb.sp 0 ∗ ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
    ptsTo rb.x2 .full (leBytes64 old0))) (by sep_perm)
  refine Reaches.pure_left fun halign => ?_; sym_steps 2; sym_branch _hlse
  · sym_steps 1; norm_regs; refine Reaches.intro_exclFuel fun k => ?_
    let rb1 := { rb with x16 := rb.x0 }
    exact Reaches.mono_post (fun _ => atomic_post_lift (rb := rb) (rb1 := rb1)
      (by constructor <;> rfl)
      fun _ hoa => OutlineAtomicPreserved.trans OutlineAtomicPreserved.of_fields hoa)
      (Reaches.mono_pre (P' := CodeAtomLoaded aarch64_cas8_acq_relAtom pl ∗
        regsOwn rb1 ∗ StackBelow rb.sp 0 ∗
        ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
        ptsTo rb.x2 .full (leBytes64 old0) ∗ exclFuel k) (by sep_perm)
        (cas8_acq_rel_llsc_loop onExit pl dqLse lseFlag old0 rb.x0 k rb1 halign rfl))
  · sym_steps 1
    rw [show (if old0 == rb.x0 then leBytes64 rb.x1 else leBytes64 old0) =
      leBytes64 (if old0 == rb.x0 then rb.x1 else old0) from by cases (old0 == rb.x0) <;> rfl]
    sym_ret; exact OutlineAtomicPreserved.of_fields

theorem aarch64_cas8_acq_rel_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 : BitVec 64)
    (hsym : pl.symAddr "__aarch64_cas8_acq_rel" = pl.atomAddr aarch64_cas8_acq_relAtom.id) :
    AbiCallOk onExit (pl.symAddr "__aarch64_cas8_acq_rel")
      (CodeAtomLoaded aarch64_cas8_acq_relAtom pl)
      (aarch64Cas8AcqRelSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag old0) := by
  rw [hsym]; exact aarch64_cas8_acq_rel_atom_ok onExit pl dqLse lseFlag old0

/-! ## 2. `__aarch64_ldadd8_rel` & `__aarch64_ldadd8_relax` -/

set_option hygiene false in
local macro "ldadd8_thms" loopName:ident atomName:ident symName:ident ctxName:ident
    atom:ident symStr:str symField:ident : command => `(
  private theorem $loopName (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
      (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 addend : BitVec 64) :
      ∀ (k : Nat) (rb : MachineRegs), rb.x1.toNat % 8 = 0 → rb.x16 = addend →
        Reaches onExit (pl.atomAddr ($atom).id + 0x18#64)
          (CodeAtomLoaded $atom pl ∗ regsOwn rb ∗ StackBelow rb.sp 0 ∗
            ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
            ptsTo rb.x1 .full (leBytes64 old0) ∗ exclFuel k)
          (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
            StackBelow rb.sp 0 ∗ (⌜rb'.x0 = old0 ∧ OutlineLdaddPreserved rb rb'⌝ ∗
              ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
              ptsTo rb.x1 .full (leBytes64 (old0 + addend)))) := by
    intro k; induction k with
    | zero | succ k ih =>
      intro rb halign hx16; sym_steps 2; sym_stxr hk
      · rw [hx16]; sym_steps; sym_ret; exact OutlineLdaddPreserved.of_fields
      · first
        | omega
        | (sym_step; rw [Nat.add_sub_cancel]; norm_regs
           let rb1 : MachineRegs :=
             { rb with x0 := old0, x15 := ((1#64 : BitVec 64).truncate 32).zeroExtend 64,
                       x17 := old0 + rb.x16 }
           exact Reaches.mono_post (fun _ => atomic_post_lift (rb := rb) (rb1 := rb1)
             (by constructor <;> rfl)
             fun _ hoa => OutlineLdaddPreserved.trans OutlineLdaddPreserved.of_fields hoa)
             (Reaches.mono_pre (P' := CodeAtomLoaded $atom pl ∗
               regsOwn rb1 ∗ StackBelow rb.sp 0 ∗
               ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
               ptsTo rb.x1 .full (leBytes64 old0) ∗ exclFuel k) (by sep_perm) (ih rb1 halign hx16)))

  theorem $atomName (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
      (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 : BitVec 64) :
      AbiCallOk onExit (pl.atomAddr ($atom).id) (CodeAtomLoaded $atom pl)
        (aarch64Ldadd8Spec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag old0) := by
    apply AbiCallOk.of_exact_stack; intro rb _hsp
    dsimp only [aarch64Ldadd8Spec, ptsToU8, ptsToU64]
    apply Reaches.mono_pre (P' := ⌜rb.x1.toNat % 8 = 0⌝ ∗ (CodeAtomLoaded $atom pl ∗
      regsOwn rb ∗ StackBelow rb.sp 0 ∗ ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
      ptsTo rb.x1 .full (leBytes64 old0))) (by sep_perm)
    refine Reaches.pure_left fun halign => ?_; sym_steps 2; sym_branch _hlse
    · sym_steps 1; norm_regs; refine Reaches.intro_exclFuel fun k => ?_
      let rb1 := { rb with x16 := rb.x0 }
      exact Reaches.mono_post (fun _ => atomic_post_lift (rb := rb) (rb1 := rb1)
        (by constructor <;> rfl)
        fun _ hoa => OutlineLdaddPreserved.trans OutlineLdaddPreserved.of_fields hoa)
        (Reaches.mono_pre (P' := CodeAtomLoaded $atom pl ∗
          regsOwn rb1 ∗ StackBelow rb.sp 0 ∗
          ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
          ptsTo rb.x1 .full (leBytes64 old0) ∗ exclFuel k) (by sep_perm)
          ($loopName onExit pl dqLse lseFlag old0 rb.x0 k rb1 halign rfl))
    · sym_steps 1; sym_ret; exact OutlineLdaddPreserved.of_fields

  theorem $symName {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
      (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 : BitVec 64)
      (hsym : pl.symAddr $symStr = pl.atomAddr ($atom).id) :
      AbiCallOk onExit (pl.symAddr $symStr) (CodeAtomLoaded $atom pl)
        (aarch64Ldadd8Spec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag old0) := by
    rw [hsym]; exact $atomName onExit pl dqLse lseFlag old0

  theorem $ctxName {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
      {ctx : SepProp} [SepPersistent ctx]
      (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl)
      (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 : BitVec 64) :
      AbiCallOk onExit (pl.symAddr $symStr) ctx
        (aarch64Ldadd8Spec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag old0) :=
    AbiCallOk.mono_ctx (Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel))
      ($symName dqLse lseFlag old0 hpl.$symField))

ldadd8_thms ldadd8_rel_llsc_loop aarch64_ldadd8_rel_atom_ok aarch64_ldadd8_rel_sym_ok
  ldadd8_rel_in_runtime_ctx aarch64_ldadd8_relAtom "__aarch64_ldadd8_rel" sym_ldadd8_rel
ldadd8_thms ldadd8_relax_llsc_loop aarch64_ldadd8_relax_atom_ok aarch64_ldadd8_relax_sym_ok
  ldadd8_relax_in_runtime_ctx aarch64_ldadd8_relaxAtom "__aarch64_ldadd8_relax" sym_ldadd8_relax

theorem cas8_acq_rel_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl)
    (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 : BitVec 64) :
    AbiCallOk onExit (pl.symAddr "__aarch64_cas8_acq_rel") ctx
      (aarch64Cas8AcqRelSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag old0) :=
  AbiCallOk.mono_ctx (Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel))
    (aarch64_cas8_acq_rel_sym_ok dqLse lseFlag old0 hpl.sym_cas8_acq_rel)

end LibsignalBinary.Proofs.Runtime.Atomics

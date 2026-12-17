/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Pure.DriftPure
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Sort.SqrtApproxV4

/-!
# `core::slice::sort::stable::drift::sqrt_approx` Proof (`VerifiedLibraries.RustStd.Proofs.Sort.SqrtApprox`)

Verifies `rNvNtNtNtNtCs2kXltWtc1W_4core5slice4sort6stable5drift11sqrt_approxAtom`
(`44` B / `11` instructions, `stackNeed = 0`, zero memory accesses) against `Pure.sqrtApprox`
via ProofLib V4, and registers
`@[fn_spec "_RNvNtNtNtNtCs2kXltWtc1W_4core5slice4sort6stable5drift11sqrt_approx"]`
via `#derive_fn_specs`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics
open ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges

/-- AAPCS64 contract for `core::slice::sort::stable::drift::sqrt_approx(n: usize) -> usize`:
    zero stack need, zero memory accesses, returns `Pure.sqrtApprox rb.x0` in `x0`. -/
@[expose] def sqrtApproxSpec : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun rb rb' => ⌜rb'.x0 = Pure.sqrtApprox rb.x0⌝

#derive_abi_frames sqrtApproxSpec

private def sqrtApproxEnvCtx : Arm64EnvCtx where
  symAddr := fun _ => 0#64
  calls := fun _ _ _ => False
  callsInd := fun _ _ _ => False

private def sqrtApproxV4Spec : V4CallSpec SepProp where
  cc := ccId_gpr 1 1
  pre := fun args => match args with | [.int .w64 _] => emp | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 x0], [.int .w64 rx0] => ⌜rx0 = Pure.sqrtApprox x0⌝
    | _, _ => ⌜False⌝

private instance sqrtApproxV4Spec_pre_noTpidr (args : List Val) :
    SepNoTpidr (sqrtApproxV4Spec.pre args) := by
  simp only [sqrtApproxV4Spec]
  split <;> infer_instance

private instance sqrtApproxV4Spec_post_noTpidr (args rets : List Val) :
    SepNoTpidr (sqrtApproxV4Spec.post args rets) := by
  simp only [sqrtApproxV4Spec]
  split <;> infer_instance

private theorem bvClz64_eq_clz_toNat (v : BitVec 64) :
    bvClz v = v.clz.toNat := by
  have h : ∀ k, bvClz.go v (k + 1) = (BitVec.clzAuxRec v k).toNat := by
    intro k
    induction k with
    | zero =>
      simp only [bvClz.go, BitVec.clzAuxRec]
      split <;> rfl
    | succ k ih =>
      simp only [bvClz.go, BitVec.clzAuxRec]
      split
      · simp only [BitVec.toNat_ofNat]; omega
      · exact ih
  exact h 63

private theorem sqrt_shift_bv_fin64 :
    ∀ cf : Fin 64,
      (BitVec.zeroExtend 64
        (((BitVec.truncate 32 (BitVec.ofNat 64 cf.val) ^^^ 63#32) &&& 1#32) +
          (BitVec.truncate 32 (BitVec.ofNat 64 cf.val) ^^^ 63#32) >>> 1)).toNat % 64 =
        ((63 - cf.val) &&& 1) + ((63 - cf.val) >>> 1) := by
  decide

private theorem false_sep_elim {P Q : SepProp} : (⌜False⌝ ∗ P) ⊢ Q :=
  Entails.trans (sepConj_mono (Entails.refl _) (affine_elim P))
    (by rw [sepConj_emp]; exact pure_elim (fun h => h.elim))

/-- Atom-level verification of `core::slice::sort::stable::drift::sqrt_approx`. -/
theorem sqrtApprox_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit
      (pl.atomAddr rNvNtNtNtNtCs2kXltWtc1W_4core5slice4sort6stable5drift11sqrt_approxAtom.id)
      (CodeAtomLoaded rNvNtNtNtNtCs2kXltWtc1W_4core5slice4sort6stable5drift11sqrt_approxAtom pl)
      sqrtApproxSpec := by
  refine abiCallOk_of_v4_tpidr (cc := cc1_1) (v4Spec := sqrtApproxV4Spec) (Nat.le_refl 0)
    (fun rb => Entails.refl _)
    (fun rb rb' => Entails.refl _)
    (sqrtApprox_lower_l2 pl _ sqrtApproxEnvCtx (Entails.refl _)) ?_
  intro tp args ab
  rcases args with _ | ⟨v, _ | _⟩
  · simp only [sqrtApproxV4Spec]; exact false_sep_elim
  · cases v with
    | int w x =>
      cases w with
      | w64 =>
        simp only [sqrtApproxV4Spec, allocaRes, allocaResAux, sqrtApprox_l2, emp_sepConj]
        wp_erased_steps
        refine Entails.trans ?_ (bupd_intro _)
        rw [bvClz64_eq_clz_toNat]
        have hfin := sqrt_shift_bv_fin64 ⟨(x ||| 1#64).clz.toNat, Pure.bv64_or_one_clz_lt x⟩
        dsimp only [W.bits] at hfin ⊢
        rw [hfin]
        exact pure_intro rfl
      | _ => simp only [sqrtApproxV4Spec]; exact false_sep_elim
    | _ => simp only [sqrtApproxV4Spec]; exact false_sep_elim
  · simp only [sqrtApproxV4Spec]; exact false_sep_elim

#derive_fn_specs sym "_RNvNtNtNtNtCs2kXltWtc1W_4core5slice4sort6stable5drift11sqrt_approx"
  from sqrtApprox_atom_ok as sqrtApprox_sym_ok

end VerifiedLibraries.RustStd

end

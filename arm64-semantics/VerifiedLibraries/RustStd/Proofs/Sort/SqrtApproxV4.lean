/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.Arm64.V4.Upper
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.CcTable
public import VerifiedLibraries.RustStd.Generated.Sort.SqrtApproxV4
import ProofLib.Core.V4.L2

/-!
# ProofLib V4 Lowering Certificate for `core::slice::sort::stable::drift::sqrt_approx`

Self-contained Cert 1 (`checkArm64Atom`, L0 → L1) and Cert 2 (`checkRaise`, L1 → L2) lowering
certificates for `rNvNtNtNtNtCs2kXltWtc1W_4core5slice4sort6stable5drift11sqrt_approxAtom`.
-/

set_option autoImplicit false

open Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.ObjLink ProofLib.V4 ProofLib.V4.L2 ProofLib.Arm64.V4

namespace VerifiedLibraries.RustStd

public section

/-- Placement-generic cyclic V4 lowering theorem (L0 → L1 → L2) for `sqrt_approx`. -/
theorem sqrtApprox_lower_l2
    {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded
      rNvNtNtNtNtCs2kXltWtc1W_4core5slice4sort6stable5drift11sqrt_approxAtom pl) :
    Arm64AbiLowerSoundTermTpidr onExit
      (pl.atomAddr rNvNtNtNtNtCs2kXltWtc1W_4core5slice4sort6stable5drift11sqrt_approxAtom.id)
      ctx envCtx cc1_1 0 .sysv sqrtApprox_l2 := by
  have hVen : ctx ⊢ AtomVeneersLoaded
      rNvNtNtNtNtCs2kXltWtc1W_4core5slice4sort6stable5drift11sqrt_approxAtom pl :=
    Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_noRelocs rfl)
  have hL1 := arm64AtomBridge_abiLowerSoundTermTpidr onExit
    rNvNtNtNtNtCs2kXltWtc1W_4core5slice4sort6stable5drift11sqrt_approxAtom
    pl ctx rustStdCallConvTable cc1_1 sqrtApprox_hints sqrtApprox_l1 envCtx
    rfl (by intro l hl; exact hl) hCode hVen sqrtApprox_cert1
    (by intro _ _ _ _ h; cases h)
  have hRef : FnRefinesTerm arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      sqrtApprox_l2 sqrtApprox_l1 :=
    checkRaise_sound_term arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      sqrtApprox_l1 sqrtApprox_l2 L2Hints.default
      (rodataCtxOk_nil arm64V4Arch emp) (rawTableConsistent_empty arm64V4Arch) sqrtApprox_cert2
  exact Arm64AbiLowerSoundTermTpidr.of_refines (fnLo := sqrtApprox_l1) rfl (affine_elim ctx) hRef hL1

end

end VerifiedLibraries.RustStd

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
public import VerifiedLibraries.RustStd.Generated.CompilerBuiltins.U128DivRemV4
import ProofLib.Core.V4.L2

/-!
# ProofLib V4 Lowering Certificate for `u128_div_rem`
-/

set_option autoImplicit false

open Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.ObjLink ProofLib.V4 ProofLib.V4.L2 ProofLib.Arm64.V4

namespace VerifiedLibraries.RustStd

public section

/-- Placement-generic cyclic V4 lowering theorem (L0 → L1 → L2) for `u128_div_rem`. -/
theorem u128DivRem_lower_l2
    {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded
      rNvNtNtCs2CEOJDvxtsK_17compiler_builtins3int19specialized_div_rem12u128_div_remAtom pl) :
    Arm64AbiLowerSoundTermTpidr onExit
      (pl.atomAddr rNvNtNtCs2CEOJDvxtsK_17compiler_builtins3int19specialized_div_rem12u128_div_remAtom.id)
      ctx envCtx ccSret4 0 .sysv u128DivRem_l2 := by
  have hVen : ctx ⊢ AtomVeneersLoaded
      rNvNtNtCs2CEOJDvxtsK_17compiler_builtins3int19specialized_div_rem12u128_div_remAtom pl :=
    Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_noRelocs rfl)
  have hL1 := arm64AtomBridge_abiLowerSoundTermTpidr onExit
    rNvNtNtCs2CEOJDvxtsK_17compiler_builtins3int19specialized_div_rem12u128_div_remAtom
    pl ctx rustStdCallConvTable ccSret4 u128DivRem_hints u128DivRem_l1 envCtx
    rfl (by intro l hl; exact hl) hCode hVen u128DivRem_cert1
    (by intro _ _ _ _ h; cases h)
  have hRef : FnRefinesTerm arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      u128DivRem_l2 u128DivRem_l1 :=
    checkRaise_sound_term arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      u128DivRem_l1 u128DivRem_l2 L2Hints.default
      (rodataCtxOk_nil arm64V4Arch emp) (rawTableConsistent_empty arm64V4Arch) u128DivRem_cert2
  exact Arm64AbiLowerSoundTermTpidr.of_refines (fnLo := u128DivRem_l1) rfl (affine_elim ctx) hRef hL1

end

end VerifiedLibraries.RustStd

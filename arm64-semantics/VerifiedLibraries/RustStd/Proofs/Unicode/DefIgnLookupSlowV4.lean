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
public import VerifiedLibraries.RustStd.Generated.Unicode.DefIgnLookupSlowV4
import ProofLib.Core.V4.L2

/-!
# ProofLib V4 Lowering Certificate for `core::unicode::unicode_data::default_ignorable_code_point::lookup_slow`

Self-contained Cert 1 (`checkArm64Atom`, L0 → L1) and Cert 2 (`checkRaise`, L1 → L2) lowering
certificates for `rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data28default_ignorable_code_point11lookup_slowAtom`.
-/

set_option autoImplicit false

open Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.ObjLink ProofLib.V4 ProofLib.V4.L2 ProofLib.Arm64.V4

namespace VerifiedLibraries.RustStd

public section

/-- Placement-generic cyclic V4 lowering theorem (L0 → L1 → L2) for `core::unicode::unicode_data::default_ignorable_code_point::lookup_slow`. -/
theorem defIgnLookupSlow_lower_l2
    {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data28default_ignorable_code_point11lookup_slowAtom pl)
    (hRuns : envCtx.symAddr 0 = pl.atomAddr rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data28default_ignorable_code_point17SHORT_OFFSET_RUNSAtomId)
    (hOffs : envCtx.symAddr 1 = pl.atomAddr rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data28default_ignorable_code_point7OFFSETSAtomId) :
    Arm64AbiLowerSoundTermTpidr onExit
      (pl.atomAddr rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data28default_ignorable_code_point11lookup_slowAtom.id)
      ctx envCtx cc1_1 0 .sysv defIgnLookupSlow_l2 := by
  have hVen : ctx ⊢ AtomVeneersLoaded rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data28default_ignorable_code_point11lookup_slowAtom pl :=
    Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_noCallRelocs (by decide))
  have hL1 := arm64AtomBridge_abiLowerSoundTermTpidr onExit
    rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data28default_ignorable_code_point11lookup_slowAtom
    pl ctx rustStdCallConvTable cc1_1 defIgnLookupSlow_hints defIgnLookupSlow_l1 envCtx
    rfl (by intro l hl; exact hl) hCode hVen defIgnLookupSlow_cert1
    (by intro _ _ _ _ h; cases h)
    (by
      intro d hd
      simp only [defIgnLookupSlow_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · simpa [LinkPlacement.resolveTarget, rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data28default_ignorable_code_point17SHORT_OFFSET_RUNSAtomId] using hRuns
      · simpa [LinkPlacement.resolveTarget, rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data28default_ignorable_code_point7OFFSETSAtomId] using hOffs)
  have hRef : FnRefinesTerm arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      defIgnLookupSlow_l2 defIgnLookupSlow_l1 :=
    checkRaise_sound_term arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      defIgnLookupSlow_l1 defIgnLookupSlow_l2 L2Hints.default
      (rodataCtxOk_nil arm64V4Arch emp) (rawTableConsistent_empty arm64V4Arch) defIgnLookupSlow_cert2
  exact Arm64AbiLowerSoundTermTpidr.of_refines (fnLo := defIgnLookupSlow_l1) rfl (affine_elim ctx) hRef hL1

end

end VerifiedLibraries.RustStd

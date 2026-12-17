/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Upper
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.CcTable
public import VerifiedLibraries.RustStd.Generated.Str.CharCountV4

/-!
# ProofLib V4 Certificates for `core::str::count::char_count_general_case`

Synthesized and kernel-verified L0 → L1 (`checkArm64Atom`) and L1 → L2 (`L2.checkRaise`)
certificates for `rNvNtNtCs2kXltWtc1W_4core3str5count23char_count_general_caseAtom` with the
`len ≥ 32` SIMD loop (`+0x3c`) marked unreachable (`deadOffsets := [0x3c]`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.StrV4

open Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 VerifiedLibraries.RustStd

/-- Verified V4 lowering of `core::str::count::char_count_general_case` (`len < 32` path). -/
public theorem charCountGeneral_lower_l2 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded
      VerifiedLibraries.RustStd.rNvNtNtCs2kXltWtc1W_4core3str5count23char_count_general_caseAtom pl) :
    Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr VerifiedLibraries.RustStd.rNvNtNtCs2kXltWtc1W_4core3str5count23char_count_general_caseAtom.id)
      ctx envCtx cc2_1 32 .sysv charCountGeneral_l2 := by
  have hEmp : ctx ⊢ emp :=
    Entails.trans (Entails.of_eq (sepConj_emp ctx).symm) (sepConj_elim_right ctx emp)
  have hL1 : Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr VerifiedLibraries.RustStd.rNvNtNtCs2kXltWtc1W_4core3str5count23char_count_general_caseAtom.id)
      ctx envCtx cc2_1 32 .sysv charCountGeneral_l1 := by
    refine arm64AtomBridge_abiLowerSoundTermNoTpidr_noTls onExit
      VerifiedLibraries.RustStd.rNvNtNtCs2kXltWtc1W_4core3str5count23char_count_general_caseAtom
      pl ctx rustStdCallConvTable cc2_1 charCountGeneral_hints charCountGeneral_l1 envCtx
      rfl (fun _ h => h) (by decide) hCode
      (Entails.trans hEmp (atomVeneersLoaded_of_relocs (fun _ hr => nomatch hr)))
      charCountGeneral_cert1
      (fun _ _ _ _ h => nomatch h)
      (fun _ h => nomatch h)
      (fun _ _ _ _ _ h => nomatch h)
      (fun _ h => nomatch h)
      (fun _ h => nomatch h)
  have hRef := L2.checkRaise_sound_term arm64V4Arch .erased emp
    (pers_emp_persistent arm64V4Arch.logic) charCountGeneral_l1 charCountGeneral_l2
    L2.L2Hints.default
    (by intro _ _ h; simp [L2.L2Hints.default] at h)
    (by intro _ _ h; simp [L2.L2Hints.default, L2.rawTableLookup] at h)
    charCountGeneral_cert2
  exact Arm64AbiLowerSoundTermNoTpidr.of_refines (fnLo := charCountGeneral_l1) rfl hEmp hRef hL1

end VerifiedLibraries.RustStd.StrV4

end

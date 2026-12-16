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
public import VerifiedLibraries.RustStd.Generated.Fmt.WritePrefixV4
import ProofLib.Core.V4.L2.Raise

/-!
# ProofLib V4 Cert 1 + Cert 2 Lowering for `core::fmt::Formatter::pad_integral::write_prefix`
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open Arm64.Process AtomSep AtomSep.ObjLink ProofLib.V4 ProofLib.Arm64.V4

public section

/-- Placement-generic cyclic V4 lowering theorem (L0 → L1 → L2) for `core::fmt::Formatter::pad_integral::write_prefix`. -/
theorem writePrefix_lower_l2
    {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl) :
    Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom.id) ctx envCtx cc5_1 48 .sysv
      writePrefix_l2 := by
  have hVen : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl :=
    Entails.trans (affine_elim ctx) (AtomSep.ABI.V2.atomVeneersLoaded_of_noRelocs (by decide))
  have hL1 : Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom.id) ctx envCtx cc5_1 48 .sysv
      writePrefix_l1 :=
    arm64AtomBridge_abiLowerSoundTermTpidr onExit rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl ctx rustStdCallConvTable cc5_1
      writePrefix_hints writePrefix_l1 envCtx rfl (fun _ h => h) hCode hVen writePrefix_cert1
      (fun _ _ _ _ h => nomatch h)
  have hPers : arm64V4Arch.logic.Persistent (emp : SepProp) :=
    (AtomSep.IPM.instIsPersistentEmp (L := arm64V4Arch.logic)).1
  have hRef : ProofLib.V4.FnRefinesTerm arm64V4Arch .erased emp hPers writePrefix_l2 writePrefix_l1 :=
    ProofLib.V4.L2.checkRaise_sound_term arm64V4Arch .erased emp hPers
      writePrefix_l1 writePrefix_l2 ProofLib.V4.L2.L2Hints.default
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) writePrefix_cert2
  exact Arm64AbiLowerSoundTermTpidr.of_refines (fnLo := writePrefix_l1) rfl (affine_elim ctx) hRef hL1

end

end VerifiedLibraries.RustStd

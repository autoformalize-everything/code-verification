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
public import VerifiedLibraries.RustStd.Generated.Fmt.MemchrAlignedV4
import ProofLib.Core.V4.L2.Raise

/-!
# ProofLib V4 Cert 1 + Cert 2 Lowering for `core::slice::memchr::memchr_aligned`
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open Arm64.Process AtomSep AtomSep.ObjLink ProofLib.V4 ProofLib.Arm64.V4

public section

/-- Placement-generic cyclic V4 lowering theorem (L0 → L1 → L2) for `core::slice::memchr::memchr_aligned`. -/
theorem memchrAligned_lower_l2
    {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core5slice6memchr14memchr_alignedAtom pl) :
    Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr rNvNtNtCs2kXltWtc1W_4core5slice6memchr14memchr_alignedAtom.id) ctx envCtx cc3_2 0 .sysv
      memchrAligned_l2 := by
  have hVen : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded rNvNtNtCs2kXltWtc1W_4core5slice6memchr14memchr_alignedAtom pl :=
    Entails.trans (affine_elim ctx) (AtomSep.ABI.V2.atomVeneersLoaded_of_noRelocs (by decide))
  have hL1 : Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr rNvNtNtCs2kXltWtc1W_4core5slice6memchr14memchr_alignedAtom.id) ctx envCtx cc3_2 0 .sysv
      memchrAligned_l1 :=
    arm64AtomBridge_abiLowerSoundTermTpidr onExit rNvNtNtCs2kXltWtc1W_4core5slice6memchr14memchr_alignedAtom pl ctx rustStdCallConvTable cc3_2
      memchrAligned_hints memchrAligned_l1 envCtx rfl (fun _ h => h) hCode hVen memchrAligned_cert1
      (fun _ _ _ _ h => nomatch h)
  have hPers : arm64V4Arch.logic.Persistent (emp : SepProp) :=
    (AtomSep.IPM.instIsPersistentEmp (L := arm64V4Arch.logic)).1
  have hRef : ProofLib.V4.FnRefinesTerm arm64V4Arch .erased emp hPers memchrAligned_l2 memchrAligned_l1 :=
    ProofLib.V4.L2.checkRaise_sound_term arm64V4Arch .erased emp hPers
      memchrAligned_l1 memchrAligned_l2 ProofLib.V4.L2.L2Hints.default
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) memchrAligned_cert2
  exact Arm64AbiLowerSoundTermTpidr.of_refines (fnLo := memchrAligned_l1) rfl (affine_elim ctx) hRef hL1

end

end VerifiedLibraries.RustStd

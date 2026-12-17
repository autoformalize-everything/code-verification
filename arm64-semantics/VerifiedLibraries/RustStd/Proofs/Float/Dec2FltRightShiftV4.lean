/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Upper
public import VerifiedLibraries.RustStd.Proofs.CcTable
public import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltBase
public import VerifiedLibraries.RustStd.Generated.Float.Dec2FltRightShiftV4
import ProofLib.Core.V4.L2.Raise

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.L2 ProofLib.Arm64.V4

private theorem decSeqRightShift_no_live_calls :
    ∀ r ∈ decSeqRightShiftAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      ¬ isLiveAtomOffset decSeqRightShift_hints r.offset := by
  dsimp only [isLiveAtomOffset]
  decide

theorem decSeqRightShift_lower_l2 (onExit : Arm64.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded decSeqRightShiftAtom pl) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr decSeqRightShiftAtom.id) ctx envCtx
      cc2_0 16 .sysv decSeqRightShift_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded decSeqRightShiftAtom decSeqRightShift_hints pl :=
    Entails.trans (by sep_perm : ctx ⊢ ctx ∗ emp)
      (Entails.trans (sepConj_elim_right _ _)
        (atomLiveVeneersLoaded_of_relocs fun r hr hk hl =>
          (decSeqRightShift_no_live_calls r hr hk hl).elim))
  have hLower1 := arm64AtomBridge_abiLowerSoundTermNoTpidr_liveVeneers onExit
    decSeqRightShiftAtom pl ctx rustStdCallConvTable cc2_0 decSeqRightShift_hints
    decSeqRightShift_l1 envCtx rfl (fun _ h => h) (by decide) hCode hVen
    decSeqRightShift_cert1 (by intro _ _ _ _ h; cases h)
  exact Arm64AbiLowerSoundTermNoTpidr.of_refines (fnLo := decSeqRightShift_l1) rfl (Entails.refl ctx)
    (checkRaise_sound_term arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      decSeqRightShift_l1 decSeqRightShift_l2 L2Hints.default
      (fun _ _ h => nomatch h)
      (rawTableConsistent_empty arm64V4Arch) decSeqRightShift_cert2)
    hLower1

end VerifiedLibraries.RustStd

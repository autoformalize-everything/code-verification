/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Upper
public import VerifiedLibraries.RustStd.Proofs.CcTable
public import VerifiedLibraries.RustStd.Generated.Float.Dec2FltComputeFloatV4
import ProofLib.Core.V4.L2.Raise
import ProofLib.Object.ReifyAtom
import VerifiedLibraries.RustStd.Generated.RustStdAtoms
meta import VerifiedLibraries.RustStd.Generated.RustStdAtoms

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.L2 ProofLib.Arm64.V4

@[expose] def computeFloatV4Atom : CodeAtom :=
  reify_gen_atom% "VerifiedLibraries.RustStd.rINvNtNtNtNtCs2kXltWtc1W_4core3num3imp7dec2flt6lemire13compute_floatdEBaAtom"

private theorem computeFloat_no_live_calls :
    ∀ r ∈ computeFloatV4Atom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      ¬ isLiveAtomOffset computeFloat_hints r.offset := by
  dsimp only [isLiveAtomOffset]
  decide

theorem computeFloat_lower_l2 (onExit : Arm64.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded computeFloatV4Atom pl)
    (hGot : ctx ⊢ GotSlotFrozen pl (.sym "_RNvNtNtNtNtCs2kXltWtc1W_4core3num3imp7dec2flt5table17POWER_OF_FIVE_128" false))
    (hGotSym : envCtx.symAddr 0 = pl.gotSlot (.sym "_RNvNtNtNtNtCs2kXltWtc1W_4core3num3imp7dec2flt5table17POWER_OF_FIVE_128" false)) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr computeFloatV4Atom.id) ctx envCtx
      cc2_2 0 .sysv computeFloat_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded computeFloatV4Atom computeFloat_hints pl :=
    Entails.trans (by sep_perm : ctx ⊢ ctx ∗ emp)
      (Entails.trans (sepConj_elim_right _ _)
        (atomLiveVeneersLoaded_of_relocs fun r hr hk hl =>
          (computeFloat_no_live_calls r hr hk hl).elim))
  have hLower1 := arm64AtomBridge_abiLowerSoundTermNoTpidr_liveVeneers onExit
    computeFloatV4Atom pl ctx rustStdCallConvTable cc2_2 computeFloat_hints
    computeFloat_l1 envCtx rfl (fun _ h => h) (by decide) hCode hVen
    computeFloat_cert1 (by intro _ _ _ _ h; cases h)
    (by intro _ h; cases h) (by intro _ _ _ _ _ h; cases h)
    (by
      intro d hd
      simp only [computeFloat_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      subst hd
      exact ⟨by simp [hGotSym], hGot⟩)
  exact Arm64AbiLowerSoundTermNoTpidr.of_refines (fnLo := computeFloat_l1) rfl (Entails.refl ctx)
    (checkRaise_sound_term arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      computeFloat_l1 computeFloat_l2 L2Hints.default
      (fun _ _ h => nomatch h)
      (rawTableConsistent_empty arm64V4Arch) computeFloat_cert2)
    hLower1

end VerifiedLibraries.RustStd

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
public import VerifiedLibraries.RustStd.Generated.Str.StrSearcherNewV4

/-!
# ProofLib V4 Certificates for `core::str::pattern::StrSearcher::new` (Single-Byte Path)

Synthesized and sharded kernel-verified L0 → L1 (`checkArm64Atom`) and L1 → L2 (`L2.checkRaise`)
certificates for `rNvMsu_NtNtCs2kXltWtc1W_4core3str7patternNtB5_11StrSearcher3newAtom` with the
unreachable multi-byte and panic blocks marked in `deadOffsets`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.StrV4

open Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 VerifiedLibraries.RustStd

/-- Verified V4 lowering of `core::str::pattern::StrSearcher::new` (single-byte needle path). -/
public theorem strSearcherNew_lower_l2 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded
      VerifiedLibraries.RustStd.rNvMsu_NtNtCs2kXltWtc1W_4core3str7patternNtB5_11StrSearcher3newAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded
      VerifiedLibraries.RustStd.rNvMsu_NtNtCs2kXltWtc1W_4core3str7patternNtB5_11StrSearcher3newAtom pl)
    (hBcmp : ∀ (spec : V4CallSpec SepProp),
      envCtx.calls 0 (ccId_gpr 3 1) spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "bcmp")
        (V4CallSpec.toCallSpec (CallSig.c 3 1 0 .sysv) spec)) :
    Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr VerifiedLibraries.RustStd.rNvMsu_NtNtCs2kXltWtc1W_4core3str7patternNtB5_11StrSearcher3newAtom.id)
      ctx envCtx ccSret4 112 .sysv strSearcherNew_l2 := by
  have hEmp : ctx ⊢ emp :=
    Entails.trans (Entails.of_eq (sepConj_emp ctx).symm) (sepConj_elim_right ctx emp)
  have hL1 : Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr VerifiedLibraries.RustStd.rNvMsu_NtNtCs2kXltWtc1W_4core3str7patternNtB5_11StrSearcher3newAtom.id)
      ctx envCtx ccSret4 112 .sysv strSearcherNew_l1 := by
    refine arm64AtomBridge_abiLowerSoundTermNoTpidr_noTls onExit
      VerifiedLibraries.RustStd.rNvMsu_NtNtCs2kXltWtc1W_4core3str7patternNtB5_11StrSearcher3newAtom
      pl ctx rustStdCallConvTable ccSret4 strSearcherNew_hints strSearcherNew_l1 envCtx
      rfl (fun _ h => h) (by decide) hCode hVen strSearcherNew_cert1
      (fun desc calleeCc sig spec hMem hLk hSig hCall => by
        simp only [strSearcherNew_hints, List.mem_singleton] at hMem
        subst hMem
        have hCc : calleeCc = cc3_1 := Option.some.inj hLk.symm
        subst hCc
        have hSigEq : sig = CallSig.c 3 1 0 .sysv := Option.some.inj hSig.symm
        subst hSigEq
        exact ⟨rfl, by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hBcmp spec hCall⟩)
      (fun _ h => nomatch h)
      (fun _ _ _ _ _ h => nomatch h)
      (fun _ h => nomatch h)
      (fun _ h => nomatch h)
  have hRef := L2.checkRaise_sound_term arm64V4Arch .erased emp
    (pers_emp_persistent arm64V4Arch.logic) strSearcherNew_l1 strSearcherNew_l2
    L2.L2Hints.default
    (by intro _ _ h; simp [L2.L2Hints.default] at h)
    (by intro _ _ h; simp [L2.L2Hints.default, L2.rawTableLookup] at h)
    strSearcherNew_cert2
  exact Arm64AbiLowerSoundTermNoTpidr.of_refines (fnLo := strSearcherNew_l1) rfl hEmp hRef hL1

end VerifiedLibraries.RustStd.StrV4

end

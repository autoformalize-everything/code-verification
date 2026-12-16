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
public import VerifiedLibraries.RustStd.Generated.Builtins.InitCpuFeaturesV4
import ProofLib.Core.V4.L2.Raise

/-!
# ProofLib V4 Lowering Certificate for `__init_cpu_features`
-/

set_option autoImplicit false

open Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.ObjLink ProofLib.V4 ProofLib.V4.L2 ProofLib.Arm64.V4

namespace VerifiedLibraries.RustStd

public section

end

public section

/-- Placement-generic cyclic V4 lowering theorem (L0 → L1 → L2) for `__init_cpu_features`. -/
theorem initCpuFeatures_lower_l2
    {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded init_cpu_featuresAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded init_cpu_featuresAtom pl)
    (hSym2 : envCtx.symAddr 2 = pl.atomAddr aarch64_cpu_featuresAtom.id)
    (hGetauxval : ∀ spec, envCtx.calls 0 (ccId_gpr 1 1) spec →
      pl.isUndefWeakTarget (.sym "getauxval" false) = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.symAddr "getauxval")
        (V4CallSpec.toCallSpec (CallSig.c 1 1 32 .sysv) spec)))
    (hCtor : ∀ spec, envCtx.calls 1 (ccId_gpr 2 0) spec →
      pl.isUndefWeakTarget (.atom init_cpu_features_constructor_isra_0Atom.id 0) = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.atomAddr init_cpu_features_constructor_isra_0Atom.id)
        (V4CallSpec.toCallSpec (CallSig.c 2 0 64 .sysv) spec))) :
    Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr init_cpu_featuresAtom.id) ctx envCtx
      cc0_0 112 .sysv initCpuFeatures_l2 := by
  have hL1 := arm64AtomBridge_abiLowerSoundTermTpidr onExit init_cpu_featuresAtom pl ctx
    rustStdCallConvTable cc0_0 initCpuFeatures_hints initCpuFeatures_l1 envCtx
    rfl (by intro l hl; exact hl) hCode hVen initCpuFeatures_cert1
    (by
      intro d calleeCc sig spec hd hcc hsig hcall
      simp only [initCpuFeatures_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · have hcc' : calleeCc = cc1_1 := Option.some.inj (by simpa [rustStdCallConvTable] using hcc.symm)
        subst hcc'
        have hsig' : sig = CallSig.c 1 1 32 .sysv := Option.some.inj (by simpa using hsig.symm)
        subst hsig'
        simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hGetauxval spec hcall
      · have hcc' : calleeCc = cc2_0 := Option.some.inj (by simpa [rustStdCallConvTable] using hcc.symm)
        subst hcc'
        have hsig' : sig = CallSig.c 2 0 64 .sysv := Option.some.inj (by simpa using hsig.symm)
        subst hsig'
        have hid : init_cpu_features_constructor_isra_0Atom.id =
            { unit := "cb_aarch64_cpu_features", idx := 3 } := rfl
        simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hid] using hCtor spec hcall)
    (hDataRefs := by
      intro d hd
      simp only [initCpuFeatures_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      subst hd
      have hid : aarch64_cpu_featuresAtom.id = { unit := "cb_aarch64_cpu_features", idx := 9 } := rfl
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero, hid] using hSym2)
  have hRef : FnRefinesTerm arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      initCpuFeatures_l2 initCpuFeatures_l1 :=
    checkRaise_sound_term arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      initCpuFeatures_l1 initCpuFeatures_l2 L2Hints.default
      (rodataCtxOk_nil arm64V4Arch emp) (rawTableConsistent_empty arm64V4Arch) initCpuFeatures_cert2
  exact Arm64AbiLowerSoundTermTpidr.of_refines (fnLo := initCpuFeatures_l1) rfl (affine_elim ctx) hRef hL1

end

end VerifiedLibraries.RustStd

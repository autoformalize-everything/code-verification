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
public import VerifiedLibraries.RustStd.Generated.Builtins.CpuFeaturesCtorV4
import ProofLib.Core.V4.L2.Raise

/-!
# V4 L1/L2 Certificates for `__init_cpu_features_constructor.isra.0` (`VerifiedLibraries.RustStd.Proofs.Builtins.CpuFeaturesCtorV4`)

Isolated Cert 1 (`checkArm64Atom`) and Cert 2 (`checkRaise`) certificates for
`init_cpu_features_constructor_isra_0Atom`. Keeps `hints`, `l1`, `cert1`, and `cert2` private and
exports only `@[expose] def ctor_l2` and `ctor_lower_l2`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open Arm64.Process
open AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.L2 ProofLib.Arm64.V4

private theorem ctor_noTls : fnUsesTlsBase ctor_l1 = false := by
  decide +kernel

public section

/-- Placement-generic `tpidr`-free V4 L2 lowering theorem for
    `init_cpu_features_constructor_isra_0Atom`. -/
theorem ctor_lower_l2 {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded init_cpu_features_constructor_isra_0Atom pl)
    (hSym0 : envCtx.symAddr 0 = pl.atomAddr aarch64_cpu_featuresAtom.id) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr init_cpu_features_constructor_isra_0Atom.id)
      ctx envCtx cc2_0 64 .sysv ctor_l2 := by
  have hVen : ctx ⊢ AtomVeneersLoaded init_cpu_features_constructor_isra_0Atom pl :=
    Entails.trans (affine_elim _)
      (atomVeneersLoaded_of_relocs (by
        intro r hr hkind
        have hrel : init_cpu_features_constructor_isra_0Atom.relocs =
            [{ offset := 0x8c, kind := .adrpHi21, target := .atom aarch64_cpu_featuresAtom.id 0, addend := 0 },
             { offset := 0x9c, kind := .addLo12, target := .atom aarch64_cpu_featuresAtom.id 0, addend := 0 }] := by
          decide
        rw [hrel] at hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> (cases hkind <;> cases ‹_›)))
  have hL1 : Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr init_cpu_features_constructor_isra_0Atom.id)
      ctx envCtx cc2_0 64 .sysv ctor_l1 :=
    arm64AtomBridge_abiLowerSoundTermNoTpidr_noTls onExit init_cpu_features_constructor_isra_0Atom pl ctx
      rustStdCallConvTable cc2_0 ctor_hints ctor_l1 envCtx
      rfl (by intro l hl; exact hl) ctor_noTls hCode hVen ctor_cert1
      (by intro _ _ _ _ h; cases h)
      (by
        intro desc hmem
        simp only [ctor_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        subst hmem
        have hid : ({ unit := "cb_aarch64_cpu_features", idx := 9 } : AtomId) =
            aarch64_cpu_featuresAtom.id := rfl
        rw [hid]
        simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero] using hSym0)
  have hPers : arm64V4Arch.logic.Persistent emp :=
    (AtomSep.IPM.instIsPersistentEmp (L := arm64V4Arch.logic)).1
  have hRef : FnRefinesTerm arm64V4Arch .erased emp hPers ctor_l2 ctor_l1 :=
    checkRaise_sound_term arm64V4Arch .erased emp hPers
      ctor_l1 ctor_l2 L2Hints.default
      (by intro _ _ h; cases h) (by intro _ _ h; cases h) ctor_cert2
  exact Arm64AbiLowerSoundTermNoTpidr.of_refines (fnLo := ctor_l1) (hPers := hPers)
    rfl (affine_elim _) hRef hL1

end

end VerifiedLibraries.RustStd

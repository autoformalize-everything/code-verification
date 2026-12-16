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
public import VerifiedLibraries.RustStd.Proofs.CompilerBuiltins.U128DivContracts
public import VerifiedLibraries.RustStd.Generated.CompilerBuiltins.DivTi3V4
import ProofLib.Core.V4.L2

/-!
# ProofLib V4 Lowering Certificates for `__udivti3` and `__divti3`
-/

set_option autoImplicit false

open Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.ObjLink ProofLib.V4 ProofLib.V4.L2 ProofLib.Arm64.V4

namespace VerifiedLibraries.RustStd

public section

/-- Placement-generic cyclic V4 lowering theorem (L0 → L1 → L2) for `__udivti3`. -/
theorem udivti3_lower_l2
    {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded udivti3Atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded udivti3Atom pl)
    (hDiv : ∀ spec, envCtx.calls 0 (ccId_sret 4) spec →
      pl.isUndefWeakTarget (.sym u128DivRemSym false) = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.symAddr u128DivRemSym)
        (V4CallSpec.toCallSpec (aapcs64SretCallSig 4 0 .sysv) spec))) :
    Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr udivti3Atom.id) ctx envCtx cc4_2 48 .sysv
      udivti3_l2 := by
  have hL1 := arm64AtomBridge_abiLowerSoundTermTpidr onExit udivti3Atom pl ctx
    rustStdCallConvTable cc4_2 udivti3_hints udivti3_l1 envCtx
    rfl (by intro l hl; exact hl) hCode hVen udivti3_cert1
    (by
      intro d calleeCc sig spec hd hcc hsig hcall
      simp only [udivti3_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      subst hd
      have hcc' : calleeCc = ccSret4 := Option.some.inj (by simpa [rustStdCallConvTable] using hcc.symm)
      subst hcc'
      have hsig' : sig = aapcs64SretCallSig 4 0 .sysv := Option.some.inj (by simpa using hsig.symm)
      subst hsig'
      simpa [LinkPlacement.resolveTarget] using hDiv spec hcall)
  have hRef : FnRefinesTerm arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      udivti3_l2 udivti3_l1 :=
    checkRaise_sound_term arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      udivti3_l1 udivti3_l2 L2Hints.default
      (rodataCtxOk_nil arm64V4Arch emp) (rawTableConsistent_empty arm64V4Arch) udivti3_cert2
  exact Arm64AbiLowerSoundTermTpidr.of_refines (fnLo := udivti3_l1) rfl (affine_elim ctx) hRef hL1

/-- Placement-generic cyclic V4 lowering theorem (L0 → L1 → L2) for `__divti3`. -/
theorem divti3_lower_l2
    {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded divti3Atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded divti3Atom pl)
    (hDiv : ∀ spec, envCtx.calls 0 (ccId_sret 4) spec →
      pl.isUndefWeakTarget (.sym u128DivRemSym false) = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.symAddr u128DivRemSym)
        (V4CallSpec.toCallSpec (aapcs64SretCallSig 4 0 .sysv) spec))) :
    Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr divti3Atom.id) ctx envCtx cc4_2 64 .sysv
      divti3_l2 := by
  have hL1 := arm64AtomBridge_abiLowerSoundTermTpidr onExit divti3Atom pl ctx
    rustStdCallConvTable cc4_2 divti3_hints divti3_l1 envCtx
    rfl (by intro l hl; exact hl) hCode hVen divti3_cert1
    (by
      intro d calleeCc sig spec hd hcc hsig hcall
      simp only [divti3_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      subst hd
      have hcc' : calleeCc = ccSret4 := Option.some.inj (by simpa [rustStdCallConvTable] using hcc.symm)
      subst hcc'
      have hsig' : sig = aapcs64SretCallSig 4 0 .sysv := Option.some.inj (by simpa using hsig.symm)
      subst hsig'
      simpa [LinkPlacement.resolveTarget] using hDiv spec hcall)
  have hRef : FnRefinesTerm arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      divti3_l2 divti3_l1 :=
    checkRaise_sound_term arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      divti3_l1 divti3_l2 L2Hints.default
      (rodataCtxOk_nil arm64V4Arch emp) (rawTableConsistent_empty arm64V4Arch) divti3_cert2
  exact Arm64AbiLowerSoundTermTpidr.of_refines (fnLo := divti3_l1) rfl (affine_elim ctx) hRef hL1

end

end VerifiedLibraries.RustStd

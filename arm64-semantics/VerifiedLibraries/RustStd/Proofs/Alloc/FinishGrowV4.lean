/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Upper
public import VerifiedLibraries.RustStd.Proofs.CcTable
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Generated.Alloc.FinishGrowV4
import VerifiedLibraries.RustStd.Proofs.Alloc.RdlShimsV4

/-!
# ProofLib V4 L1/L2 Certificates for `libstd` `RawVecInner::finish_grow` (`VerifiedLibraries.RustStd.Proofs.Alloc.FinishGrowV4`)

Isolated Cert 1 (`checkArm64Atom`) and Cert 2 (`checkRaise`) lowering certificates for
`rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom`,
supporting both the fresh-allocation (`old_cap = 0`) and realloc-growth (`old_cap > 0`) paths.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.AllocV4

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L2 ProofLib.Arm64.V4
open VerifiedLibraries.RustStd

abbrev fg3stdAtom :=
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom

private theorem fg3std_reloc_cases {r : RelocSite} (hr : r ∈ fg3stdAtom.relocs) :
    r = { offset := 0x58, kind := .call26,
          target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc" false, addend := 0 } ∨
    r = { offset := 0x68, kind := .call26,
          target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 } ∨
    r = { offset := 0x74, kind := .call26,
          target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 } := by
  have : r ∈ [
      { offset := 0x58, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc" false, addend := 0 },
      { offset := 0x68, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
      { offset := 0x74, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 }] := hr
  simpa using this

/-- Lowering soundness for `libstd` `finish_grow` on the fresh-allocation path (`old_cap = 0`),
    requiring veneer hypotheses only on `0x68` (`___rust_no_alloc_shim_is_unstable_v2`) and `0x74`
    (`___rust_alloc`). -/
theorem finishGrow3std_lower_fresh_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (allocStackNeed : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded fg3stdAtom pl)
    (hVenShim : pl.veneerAt fg3stdAtom.id 0x68 = none)
    (hVenAlloc : pl.veneerAt fg3stdAtom.id 0x74 = none)
    (hNoRealloc : ∀ spec, ¬ envCtx.calls 0 (ccId_gpr 4 1) spec)
    (hShim : ∀ spec : V4CallSpec SepProp,
      envCtx.calls 1 (ccId_gpr 0 0) spec →
      ctx ⊢ FnSpecAt onExit
        (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
        (V4CallSpec.toCallSpec (CallSig.c 0 0 0 .sysv) spec))
    (hAlloc : ∀ spec : V4CallSpec SepProp,
      envCtx.calls 2 (ccId_gpr 2 1) spec →
      ctx ⊢ FnSpecAt onExit
        (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
        (V4CallSpec.toCallSpec (CallSig.c 2 1 allocStackNeed .sysv) spec)) :
    Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr fg3stdAtom.id) ctx envCtx
      cc6_1 (48 + allocStackNeed) .sysv finishGrow3std_l2 := by
  let pl' := maskDeadCallPl fg3stdAtom pl [(0x58, "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc")]
  have hCodeEq : CodeAtomLoaded fg3stdAtom pl = CodeAtomLoaded fg3stdAtom pl' := by
    refine codeAtomLoaded_eq_of_singleReloc fg3stdAtom pl pl' rfl
      (relaxableAdrpAddAt_none_of_no_adrp fg3stdAtom (by decide))
      (relaxableGotPairAt_none_of_no_got fg3stdAtom (by decide))
      (relaxableTlsIePairAt_none_of_no_tls fg3stdAtom (by decide)) ?_
    intro pc off w0 wElf r hr
    obtain ⟨hmem, hoff⟩ := relocSiteAt_mem_and_off fg3stdAtom.relocs off r hr
    rcases fg3std_reloc_cases hmem with rfl | rfl | rfl <;>
      (subst hoff; simp [singleRelocRealizesWord, pl', maskDeadCallPl, LinkPlacement.resolveTarget,
        LinkPlacement.targetBase, LinkPlacement.isUndefWeakTarget])
  have hVen' : ctx ⊢ AtomVeneersLoaded fg3stdAtom pl' := by
    refine Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_relocs ?_)
    intro r hr _
    rcases fg3std_reloc_cases hr with rfl | rfl | rfl
    · simp [pl', maskDeadCallPl]
    · simp only [pl', maskDeadCallPl, List.any_cons, List.any_nil, Bool.or_false]; simpa using hVenShim
    · simp only [pl', maskDeadCallPl, List.any_cons, List.any_nil, Bool.or_false]; simpa using hVenAlloc
  let calleeStack : Arm64AtomCalleeDesc → Nat := fun d =>
    if d.sym == 1 then 0 else allocStackNeed
  have hL1 := arm64AtomBridge_abiLowerSoundTermTpidrWith onExit fg3stdAtom pl' ctx
    rustStdCallConvTable cc6_1 finishGrow3std_hints finishGrow3std_l1 envCtx
    allocStackNeed calleeStack rfl (fun _ hl => hl)
    (hCodeEq ▸ hCode) hVen' finishGrow3std_cert1
    (fun d _ => by dsimp [calleeStack]; split <;> omega)
    (fun desc calleeCc sig spec hmem hcc hsig hcall => by
      simp only [finishGrow3std_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact False.elim (hNoRealloc spec hcall)
      · have hccEq : calleeCc = cc0_0 := by simpa [rustStdCallConvTable] using hcc.symm
        subst hccEq
        have hsigEq : sig = CallSig.c 0 0 0 .sysv := by
          simpa [calleeStack, callConvToCallSig?_cc0_0] using hsig.symm
        subst hsigEq
        refine ⟨rfl, ?_⟩
        have hres : pl'.resolveTarget
            (.sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false) 0 =
            pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" := by
          simp [pl', maskDeadCallPl, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
        rw [hres]; exact hShim spec hcall
      · have hccEq : calleeCc = cc2_1 := by simpa [rustStdCallConvTable] using hcc.symm
        subst hccEq
        have hsigEq : sig = CallSig.c 2 1 allocStackNeed .sysv := by
          simpa [calleeStack, callConvToCallSig?_cc2_1] using hsig.symm
        subst hsigEq
        refine ⟨rfl, ?_⟩
        have hres : pl'.resolveTarget
            (.sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false) 0 =
            pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" := by
          simp [pl', maskDeadCallPl, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
        rw [hres]; exact hAlloc spec hcall)
  have hRef : FnRefinesTerm arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      finishGrow3std_l2 finishGrow3std_l1 :=
    checkRaise_sound_term arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      finishGrow3std_l1 finishGrow3std_l2 L2Hints.default (by simp [L2Hints.default, RodataCtxOk])
      (by intro _ _ h; simp [L2Hints.default, rawTableLookup] at h) finishGrow3std_cert2
  have hL2 := Arm64AbiLowerSoundTermTpidr.of_refines (fnHi := finishGrow3std_l2)
    (fnLo := finishGrow3std_l1) rfl (affine_elim ctx) hRef hL1.forget
  simpa [pl', maskDeadCallPl, finishGrow3std_hints] using hL2

/-- Lowering soundness for `libstd` `finish_grow` on the realloc-growth path (`old_cap > 0`),
    requiring a veneer hypothesis only on `0x58` (`___rust_realloc`). -/
theorem finishGrow3std_lower_realloc_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (reallocStackNeed : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded fg3stdAtom pl)
    (hVenRealloc : pl.veneerAt fg3stdAtom.id 0x58 = none)
    (hRealloc : ∀ spec : V4CallSpec SepProp,
      envCtx.calls 0 (ccId_gpr 4 1) spec →
      ctx ⊢ FnSpecAt onExit
        (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc")
        (V4CallSpec.toCallSpec (CallSig.c 4 1 reallocStackNeed .sysv) spec))
    (hNoShim : ∀ spec, ¬ envCtx.calls 1 (ccId_gpr 0 0) spec)
    (hNoAlloc : ∀ spec, ¬ envCtx.calls 2 (ccId_gpr 2 1) spec) :
    Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr fg3stdAtom.id) ctx envCtx
      cc6_1 (48 + reallocStackNeed) .sysv finishGrow3std_l2 := by
  let pl' := maskDeadCallPl fg3stdAtom pl [
    (0x68, "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2"),
    (0x74, "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")]
  have hCodeEq : CodeAtomLoaded fg3stdAtom pl = CodeAtomLoaded fg3stdAtom pl' := by
    refine codeAtomLoaded_eq_of_singleReloc fg3stdAtom pl pl' rfl
      (relaxableAdrpAddAt_none_of_no_adrp fg3stdAtom (by decide))
      (relaxableGotPairAt_none_of_no_got fg3stdAtom (by decide))
      (relaxableTlsIePairAt_none_of_no_tls fg3stdAtom (by decide)) ?_
    intro pc off w0 wElf r hr
    obtain ⟨hmem, hoff⟩ := relocSiteAt_mem_and_off fg3stdAtom.relocs off r hr
    rcases fg3std_reloc_cases hmem with rfl | rfl | rfl <;>
      (subst hoff; simp [singleRelocRealizesWord, pl', maskDeadCallPl, LinkPlacement.resolveTarget,
        LinkPlacement.targetBase, LinkPlacement.isUndefWeakTarget])
  have hVen' : ctx ⊢ AtomVeneersLoaded fg3stdAtom pl' := by
    refine Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_relocs ?_)
    intro r hr _
    rcases fg3std_reloc_cases hr with rfl | rfl | rfl
    · simp only [pl', maskDeadCallPl, List.any_cons, List.any_nil, Bool.or_false]; simpa using hVenRealloc
    · simp [pl', maskDeadCallPl]
    · simp [pl', maskDeadCallPl]
  have hL1 := arm64AtomBridge_abiLowerSoundTermTpidrWith onExit fg3stdAtom pl' ctx
    rustStdCallConvTable cc6_1 finishGrow3std_hints finishGrow3std_l1 envCtx
    reallocStackNeed (fun _ => reallocStackNeed) rfl (fun _ hl => hl)
    (hCodeEq ▸ hCode) hVen' finishGrow3std_cert1
    (fun _ _ => Nat.le_refl _)
    (fun desc calleeCc sig spec hmem hcc hsig hcall => by
      simp only [finishGrow3std_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl
      · have hccEq : calleeCc = cc4_1 := by simpa [rustStdCallConvTable] using hcc.symm
        subst hccEq
        have hsigEq : sig = CallSig.c 4 1 reallocStackNeed .sysv := by
          simpa [callConvToCallSig?_cc4_1] using hsig.symm
        subst hsigEq
        refine ⟨rfl, ?_⟩
        have hres : pl'.resolveTarget
            (.sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc" false) 0 =
            pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc" := by
          simp [pl', maskDeadCallPl, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
        rw [hres]; exact hRealloc spec hcall
      · exact False.elim (hNoShim spec hcall)
      · exact False.elim (hNoAlloc spec hcall))
  have hRef : FnRefinesTerm arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      finishGrow3std_l2 finishGrow3std_l1 :=
    checkRaise_sound_term arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      finishGrow3std_l1 finishGrow3std_l2 L2Hints.default (by simp [L2Hints.default, RodataCtxOk])
      (by intro _ _ h; simp [L2Hints.default, rawTableLookup] at h) finishGrow3std_cert2
  have hL2 := Arm64AbiLowerSoundTermTpidr.of_refines (fnHi := finishGrow3std_l2)
    (fnLo := finishGrow3std_l1) rfl (affine_elim ctx) hRef hL1.forget
  simpa [pl', maskDeadCallPl, finishGrow3std_hints] using hL2

end VerifiedLibraries.RustStd.AllocV4
end

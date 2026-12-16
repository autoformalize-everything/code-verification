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
public import VerifiedLibraries.RustStd.Generated.Alloc.DoReserveV4
import VerifiedLibraries.RustStd.Proofs.Alloc.RdlShimsV4

/-!
# ProofLib V4 L1/L2 Certificate for `libstd` `RawVecInner::do_reserve_and_handle` (`VerifiedLibraries.RustStd.Proofs.Alloc.DoReserveV4`)

Isolated Cert 1 (`checkArm64Atom`) and Cert 2 (`checkRaise`) lowering certificate for
`rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.AllocV4

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L2 ProofLib.Arm64.V4
open VerifiedLibraries.RustStd

abbrev doReserve3stdAtom :=
  rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom

private theorem doReserve3std_reloc_cases {r : RelocSite} (hr : r ∈ doReserve3stdAtom.relocs) :
    r = { offset := 0x54, kind := .call26,
          target := .atom rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtomId 0,
          addend := 0 } ∨
    r = { offset := 0x80, kind := .call26,
          target := .sym "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false, addend := 0 } ∨
    r = { offset := 0x88, kind := .call26,
          target := .sym "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false, addend := 0 } := by
  have : r ∈ [
      { offset := 0x54, kind := .call26,
        target := .atom rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtomId 0,
        addend := 0 },
      { offset := 0x80, kind := .call26,
        target := .sym "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false, addend := 0 },
      { offset := 0x88, kind := .call26,
        target := .sym "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false, addend := 0 }] := hr
  simpa using this

/-- `NoTpidr` + `LiveVeneers` lowering soundness for `libstd` `do_reserve_and_handle`
    (`doReserve3stdAtom`), requiring only `hVenFg` at `0x54`. -/
theorem doReserve3std_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (fgStackNeed : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded doReserve3stdAtom pl)
    (hVenFg : pl.veneerAt doReserve3stdAtom.id 0x54 = none)
    (hFg : ∀ spec : V4CallSpec SepProp,
      envCtx.calls 0 (ccId_gpr 6 1) spec →
      ctx ⊢ FnSpecAt onExit
        (pl.atomAddr rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id)
        (V4CallSpec.toCallSpec (CallSig.c 6 1 fgStackNeed .sysv) spec)) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr doReserve3stdAtom.id) ctx envCtx
      cc5_0 (64 + fgStackNeed) .sysv doReserve3std_l2 := by
  have hVen' : ctx ⊢ AtomLiveVeneersLoaded doReserve3stdAtom doReserve3std_hints pl := by
    refine Entails.trans (affine_elim ctx) (atomLiveVeneersLoaded_of_relocs ?_)
    intro r hr _ hlive
    rcases doReserve3std_reloc_cases hr with rfl | rfl | rfl
    · exact hVenFg
    · exfalso; simp [isLiveAtomOffset, doReserve3std_hints] at hlive
    · exfalso; simp [isLiveAtomOffset, doReserve3std_hints] at hlive
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit doReserve3stdAtom pl ctx
    rustStdCallConvTable cc5_0 doReserve3std_hints doReserve3std_l1 envCtx
    fgStackNeed (fun _ => fgStackNeed) rfl (fun _ hl => hl) (by decide)
    hCode hVen' doReserve3std_cert1 (fun _ _ => Nat.le_refl _)
    (fun desc calleeCc sig spec hmem hcc hsig hcall => by
      simp only [doReserve3std_hints, List.mem_singleton] at hmem
      subst hmem
      have hccEq : calleeCc = cc6_1 := by simpa [rustStdCallConvTable] using hcc.symm
      subst hccEq
      have hsigEq : sig = CallSig.c 6 1 fgStackNeed .sysv := by
        simpa [callConvToCallSig?_cc6_1] using hsig.symm
      subst hsigEq
      refine ⟨rfl, ?_⟩
      have hid : rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id =
          { unit := "std", idx := 43 } := rfl
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, ← hid] using hFg spec hcall)
  have hRef : FnRefinesTerm arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      doReserve3std_l2 doReserve3std_l1 :=
    checkRaise_sound_term arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      doReserve3std_l1 doReserve3std_l2 L2Hints.default (by simp [L2Hints.default, RodataCtxOk])
      (by intro _ _ h; simp [L2Hints.default, rawTableLookup] at h) doReserve3std_cert2
  have hL2 := Arm64AbiLowerSoundTermNoTpidr.of_refines (fnHi := doReserve3std_l2)
    (fnLo := doReserve3std_l1) rfl (affine_elim ctx) hRef hL1.forget
  simpa [doReserve3std_hints] using hL2

abbrev fg3stdPoolAtom :=
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom

private theorem fg3stdPool_reloc_cases {r : RelocSite} (hr : r ∈ fg3stdPoolAtom.relocs) :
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

/-- `NoTpidr` lowering soundness for `libstd` `finish_grow` (`fg3stdPoolAtom`) on fresh allocations,
    requiring veneer hypotheses only on `0x68` (shim) and `0x74` (`___rust_alloc`). -/
theorem fg3stdPool_lower_fresh_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (allocStackNeed : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded fg3stdPoolAtom pl)
    (hVenShim : pl.veneerAt fg3stdPoolAtom.id 0x68 = none)
    (hVenAlloc : pl.veneerAt fg3stdPoolAtom.id 0x74 = none)
    (hNoRealloc : ∀ spec, ¬ envCtx.calls 0 (ccId_gpr 4 1) spec)
    (hShim : ∀ spec : V4CallSpec SepProp,
      envCtx.calls 1 (ccId_gpr 0 0) spec →
      ctx ⊢ FnSpecAt onExit
        (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
        (V4CallSpec.toCallSpec (CallSig.c 0 0 0 .sysv) spec))
    (hAlloc : ∀ spec : V4CallSpec SepProp,
      envCtx.calls 2 (ccId_gpr 2 1) spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
        (V4CallSpec.toCallSpec (CallSig.c 2 1 allocStackNeed .sysv) spec)) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr fg3stdPoolAtom.id) ctx envCtx
      cc6_1 (48 + allocStackNeed) .sysv fg3stdPool_l2 := by
  let pl' := maskDeadCallPl fg3stdPoolAtom pl
    [(0x58, "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc")]
  have hCodeEq : CodeAtomLoaded fg3stdPoolAtom pl = CodeAtomLoaded fg3stdPoolAtom pl' := by
    refine codeAtomLoaded_eq_of_singleReloc fg3stdPoolAtom pl pl' rfl
      (relaxableAdrpAddAt_none_of_no_adrp fg3stdPoolAtom (by decide))
      (relaxableGotPairAt_none_of_no_got fg3stdPoolAtom (by decide))
      (relaxableTlsIePairAt_none_of_no_tls fg3stdPoolAtom (by decide)) ?_
    intro pc off w0 wElf r hr
    obtain ⟨hmem, hoff⟩ := relocSiteAt_mem_and_off fg3stdPoolAtom.relocs off r hr
    rcases fg3stdPool_reloc_cases hmem with rfl | rfl | rfl <;>
      (subst hoff; simp [singleRelocRealizesWord, pl', maskDeadCallPl,
        LinkPlacement.resolveTarget, LinkPlacement.targetBase, LinkPlacement.isUndefWeakTarget])
  have hVen' : ctx ⊢ AtomVeneersLoaded fg3stdPoolAtom pl' := by
    refine Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_relocs ?_)
    intro r hr _
    rcases fg3stdPool_reloc_cases hr with rfl | rfl | rfl
    · simp [pl', maskDeadCallPl]
    · simp only [pl', maskDeadCallPl, List.any_cons, List.any_nil, Bool.or_false]; simpa using hVenShim
    · simp only [pl', maskDeadCallPl, List.any_cons, List.any_nil, Bool.or_false]; simpa using hVenAlloc
  let calleeStack : Arm64AtomCalleeDesc → Nat := fun d =>
    if d.sym == 2 then allocStackNeed else 0
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_noTls onExit fg3stdPoolAtom pl' ctx
    rustStdCallConvTable cc6_1 fg3stdPool_hints fg3stdPool_l1 envCtx
    allocStackNeed calleeStack rfl (fun _ hl => hl) (by decide)
    (hCodeEq ▸ hCode) hVen' fg3stdPool_cert1
    (fun d hd => by
      simp only [fg3stdPool_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> simp [calleeStack])
    (fun desc calleeCc sig spec hmem hcc hsig hcall => by
      simp only [fg3stdPool_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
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
        have hres : pl'.resolveTarget (.sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false) 0 =
            pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" := by
          simp [pl', maskDeadCallPl, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
        rw [hres]; exact hAlloc spec hcall)
  have hRef : FnRefinesTerm arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      fg3stdPool_l2 fg3stdPool_l1 :=
    checkRaise_sound_term arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      fg3stdPool_l1 fg3stdPool_l2 L2Hints.default (by simp [L2Hints.default, RodataCtxOk])
      (by intro _ _ h; simp [L2Hints.default, rawTableLookup] at h) fg3stdPool_cert2
  have hL2 := Arm64AbiLowerSoundTermNoTpidr.of_refines (fnHi := fg3stdPool_l2)
    (fnLo := fg3stdPool_l1) rfl (affine_elim ctx) hRef hL1.forget
  simpa [pl', maskDeadCallPl, fg3stdPool_hints] using hL2

/-- `NoTpidr` lowering soundness for `libstd` `finish_grow` (`fg3stdPoolAtom`) on reallocations,
    requiring a veneer hypothesis only on `0x58` (`___rust_realloc`). -/
theorem fg3stdPool_lower_realloc_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (reallocStackNeed : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded fg3stdPoolAtom pl)
    (hVenRealloc : pl.veneerAt fg3stdPoolAtom.id 0x58 = none)
    (hRealloc : ∀ spec : V4CallSpec SepProp,
      envCtx.calls 0 (ccId_gpr 4 1) spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc")
        (V4CallSpec.toCallSpec (CallSig.c 4 1 reallocStackNeed .sysv) spec))
    (hNoShim : ∀ spec, ¬ envCtx.calls 1 (ccId_gpr 0 0) spec)
    (hNoAlloc : ∀ spec, ¬ envCtx.calls 2 (ccId_gpr 2 1) spec) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr fg3stdPoolAtom.id) ctx envCtx
      cc6_1 (48 + reallocStackNeed) .sysv fg3stdPool_l2 := by
  let pl' := maskDeadCallPl fg3stdPoolAtom pl
    [(0x68, "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2"),
     (0x74, "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")]
  have hCodeEq : CodeAtomLoaded fg3stdPoolAtom pl = CodeAtomLoaded fg3stdPoolAtom pl' := by
    refine codeAtomLoaded_eq_of_singleReloc fg3stdPoolAtom pl pl' rfl
      (relaxableAdrpAddAt_none_of_no_adrp fg3stdPoolAtom (by decide))
      (relaxableGotPairAt_none_of_no_got fg3stdPoolAtom (by decide))
      (relaxableTlsIePairAt_none_of_no_tls fg3stdPoolAtom (by decide)) ?_
    intro pc off w0 wElf r hr
    obtain ⟨hmem, hoff⟩ := relocSiteAt_mem_and_off fg3stdPoolAtom.relocs off r hr
    rcases fg3stdPool_reloc_cases hmem with rfl | rfl | rfl <;>
      (subst hoff; simp [singleRelocRealizesWord, pl', maskDeadCallPl,
        LinkPlacement.resolveTarget, LinkPlacement.targetBase, LinkPlacement.isUndefWeakTarget])
  have hVen' : ctx ⊢ AtomVeneersLoaded fg3stdPoolAtom pl' := by
    refine Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_relocs ?_)
    intro r hr _
    rcases fg3stdPool_reloc_cases hr with rfl | rfl | rfl
    · simp only [pl', maskDeadCallPl, List.any_cons, List.any_nil, Bool.or_false]; simpa using hVenRealloc
    · simp [pl', maskDeadCallPl]
    · simp [pl', maskDeadCallPl]
  let calleeStack : Arm64AtomCalleeDesc → Nat := fun d =>
    if d.sym == 0 then reallocStackNeed else 0
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_noTls onExit fg3stdPoolAtom pl' ctx
    rustStdCallConvTable cc6_1 fg3stdPool_hints fg3stdPool_l1 envCtx
    reallocStackNeed calleeStack rfl (fun _ hl => hl) (by decide)
    (hCodeEq ▸ hCode) hVen' fg3stdPool_cert1
    (fun d hd => by
      simp only [fg3stdPool_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> simp [calleeStack])
    (fun desc calleeCc sig spec hmem hcc hsig hcall => by
      simp only [fg3stdPool_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl
      · have hccEq : calleeCc = cc4_1 := by simpa [rustStdCallConvTable] using hcc.symm
        subst hccEq
        have hsigEq : sig = CallSig.c 4 1 reallocStackNeed .sysv := by
          simpa [calleeStack, callConvToCallSig?_cc4_1] using hsig.symm
        subst hsigEq
        refine ⟨rfl, ?_⟩
        have hres : pl'.resolveTarget (.sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc" false) 0 =
            pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc" := by
          simp [pl', maskDeadCallPl, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
        rw [hres]; exact hRealloc spec hcall
      · exact False.elim (hNoShim spec hcall)
      · exact False.elim (hNoAlloc spec hcall))
  have hRef : FnRefinesTerm arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      fg3stdPool_l2 fg3stdPool_l1 :=
    checkRaise_sound_term arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      fg3stdPool_l1 fg3stdPool_l2 L2Hints.default (by simp [L2Hints.default, RodataCtxOk])
      (by intro _ _ h; simp [L2Hints.default, rawTableLookup] at h) fg3stdPool_cert2
  have hL2 := Arm64AbiLowerSoundTermNoTpidr.of_refines (fnHi := fg3stdPool_l2)
    (fnLo := fg3stdPool_l1) rfl (affine_elim ctx) hRef hL1.forget
  simpa [pl', maskDeadCallPl, fg3stdPool_hints] using hL2

end VerifiedLibraries.RustStd.AllocV4
end

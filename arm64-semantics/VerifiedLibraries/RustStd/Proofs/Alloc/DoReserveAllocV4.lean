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
public import VerifiedLibraries.RustStd.Generated.Alloc.DoReserveAllocV4
import VerifiedLibraries.RustStd.Proofs.Alloc.RdlShimsV4

/-!
# ProofLib V4 L1/L2 Certificates for `liballoc` `RawVecInner::{finish_grow, do_reserve_and_handle}` (`VerifiedLibraries.RustStd.Proofs.Alloc.DoReserveAllocV4`)

Isolated Cert 1 (`checkArm64Atom`) and Cert 2 (`checkRaise`) lowering certificates for:
- `rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom` (`168` B),
- `rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalEBaAtom` (`120` B).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.AllocV4

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L2 ProofLib.Arm64.V4
open VerifiedLibraries.RustStd

abbrev finishGrowB7Atom :=
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom

abbrev doReserveBaAtom :=
  rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalEBaAtom

private theorem finishGrowB7_reloc_cases {r : RelocSite} (hr : r ∈ finishGrowB7Atom.relocs) :
    r = { offset := 0x28, kind := .call26,
          target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc" false, addend := 0 } ∨
    r = { offset := 0x54, kind := .call26,
          target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 } ∨
    r = { offset := 0x60, kind := .call26,
          target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 } := by
  have : r ∈ [
      { offset := 0x28, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc" false, addend := 0 },
      { offset := 0x54, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
      { offset := 0x60, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 }] := hr
  simpa using this

private theorem doReserveBa_reloc_cases {r : RelocSite} (hr : r ∈ doReserveBaAtom.relocs) :
    r = { offset := 0x40, kind := .call26,
          target := .atom rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7AtomId 0,
          addend := 0 } ∨
    r = { offset := 0x6c, kind := .call26,
          target := .sym "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false, addend := 0 } ∨
    r = { offset := 0x74, kind := .call26,
          target := .sym "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false, addend := 0 } := by
  have : r ∈ [
      { offset := 0x40, kind := .call26,
        target := .atom rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7AtomId 0,
        addend := 0 },
      { offset := 0x6c, kind := .call26,
        target := .sym "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false, addend := 0 },
      { offset := 0x74, kind := .call26,
        target := .sym "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false, addend := 0 }] := hr
  simpa using this

/-- `NoTpidr` lowering soundness for `liballoc` `finish_grow` (`finishGrowB7Atom`) on fresh
    allocations, requiring veneer hypotheses only on `0x54` (shim) and `0x60` (`___rust_alloc`). -/
theorem finishGrowB7_lower_fresh_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (allocStackNeed : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded finishGrowB7Atom pl)
    (hVenShim : pl.veneerAt finishGrowB7Atom.id 0x54 = none)
    (hVenAlloc : pl.veneerAt finishGrowB7Atom.id 0x60 = none)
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
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr finishGrowB7Atom.id) ctx envCtx
      cc4_1 (32 + allocStackNeed) .sysv finishGrowB7_l2 := by
  let pl' := maskDeadCallPl finishGrowB7Atom pl
    [(0x28, "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc")]
  have hCodeEq : CodeAtomLoaded finishGrowB7Atom pl = CodeAtomLoaded finishGrowB7Atom pl' := by
    refine codeAtomLoaded_eq_of_singleReloc finishGrowB7Atom pl pl' rfl
      (relaxableAdrpAddAt_none_of_no_adrp finishGrowB7Atom (by decide))
      (relaxableGotPairAt_none_of_no_got finishGrowB7Atom (by decide))
      (relaxableTlsIePairAt_none_of_no_tls finishGrowB7Atom (by decide)) ?_
    intro pc off w0 wElf r hr
    obtain ⟨hmem, hoff⟩ := relocSiteAt_mem_and_off finishGrowB7Atom.relocs off r hr
    rcases finishGrowB7_reloc_cases hmem with rfl | rfl | rfl <;>
      (subst hoff; simp [singleRelocRealizesWord, pl', maskDeadCallPl,
        LinkPlacement.resolveTarget, LinkPlacement.targetBase, LinkPlacement.isUndefWeakTarget])
  have hVen' : ctx ⊢ AtomVeneersLoaded finishGrowB7Atom pl' := by
    refine Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_relocs ?_)
    intro r hr _
    rcases finishGrowB7_reloc_cases hr with rfl | rfl | rfl
    · simp [pl', maskDeadCallPl]
    · simp only [pl', maskDeadCallPl, List.any_cons, List.any_nil, Bool.or_false]; simpa using hVenShim
    · simp only [pl', maskDeadCallPl, List.any_cons, List.any_nil, Bool.or_false]; simpa using hVenAlloc
  let calleeStack : Arm64AtomCalleeDesc → Nat := fun d =>
    if d.sym == 2 then allocStackNeed else 0
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_noTls onExit finishGrowB7Atom pl' ctx
    rustStdCallConvTable cc4_1 finishGrowB7_hints finishGrowB7_l1 envCtx
    allocStackNeed calleeStack rfl (fun _ hl => hl) (by decide)
    (hCodeEq ▸ hCode) hVen' finishGrowB7_cert1
    (fun d hd => by
      simp only [finishGrowB7_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> simp [calleeStack])
    (fun desc calleeCc sig spec hmem hcc hsig hcall => by
      simp only [finishGrowB7_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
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
      finishGrowB7_l2 finishGrowB7_l1 :=
    checkRaise_sound_term arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      finishGrowB7_l1 finishGrowB7_l2 L2Hints.default (by simp [L2Hints.default, RodataCtxOk])
      (by intro _ _ h; simp [L2Hints.default, rawTableLookup] at h) finishGrowB7_cert2
  have hL2 := Arm64AbiLowerSoundTermNoTpidr.of_refines (fnHi := finishGrowB7_l2)
    (fnLo := finishGrowB7_l1) rfl (affine_elim ctx) hRef hL1.forget
  simpa [pl', maskDeadCallPl, finishGrowB7_hints] using hL2

/-- `NoTpidr` lowering soundness for `liballoc` `finish_grow` (`finishGrowB7Atom`) on reallocations,
    requiring a veneer hypothesis only on `0x28` (`___rust_realloc`). -/
theorem finishGrowB7_lower_realloc_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (reallocStackNeed : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded finishGrowB7Atom pl)
    (hVenRealloc : pl.veneerAt finishGrowB7Atom.id 0x28 = none)
    (hRealloc : ∀ spec : V4CallSpec SepProp,
      envCtx.calls 0 (ccId_gpr 4 1) spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc")
        (V4CallSpec.toCallSpec (CallSig.c 4 1 reallocStackNeed .sysv) spec))
    (hNoShim : ∀ spec, ¬ envCtx.calls 1 (ccId_gpr 0 0) spec)
    (hNoAlloc : ∀ spec, ¬ envCtx.calls 2 (ccId_gpr 2 1) spec) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr finishGrowB7Atom.id) ctx envCtx
      cc4_1 (32 + reallocStackNeed) .sysv finishGrowB7_l2 := by
  let pl' := maskDeadCallPl finishGrowB7Atom pl
    [(0x54, "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2"),
     (0x60, "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")]
  have hCodeEq : CodeAtomLoaded finishGrowB7Atom pl = CodeAtomLoaded finishGrowB7Atom pl' := by
    refine codeAtomLoaded_eq_of_singleReloc finishGrowB7Atom pl pl' rfl
      (relaxableAdrpAddAt_none_of_no_adrp finishGrowB7Atom (by decide))
      (relaxableGotPairAt_none_of_no_got finishGrowB7Atom (by decide))
      (relaxableTlsIePairAt_none_of_no_tls finishGrowB7Atom (by decide)) ?_
    intro pc off w0 wElf r hr
    obtain ⟨hmem, hoff⟩ := relocSiteAt_mem_and_off finishGrowB7Atom.relocs off r hr
    rcases finishGrowB7_reloc_cases hmem with rfl | rfl | rfl <;>
      (subst hoff; simp [singleRelocRealizesWord, pl', maskDeadCallPl,
        LinkPlacement.resolveTarget, LinkPlacement.targetBase, LinkPlacement.isUndefWeakTarget])
  have hVen' : ctx ⊢ AtomVeneersLoaded finishGrowB7Atom pl' := by
    refine Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_relocs ?_)
    intro r hr _
    rcases finishGrowB7_reloc_cases hr with rfl | rfl | rfl
    · simp only [pl', maskDeadCallPl, List.any_cons, List.any_nil, Bool.or_false]; simpa using hVenRealloc
    · simp [pl', maskDeadCallPl]
    · simp [pl', maskDeadCallPl]
  let calleeStack : Arm64AtomCalleeDesc → Nat := fun d =>
    if d.sym == 0 then reallocStackNeed else 0
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_noTls onExit finishGrowB7Atom pl' ctx
    rustStdCallConvTable cc4_1 finishGrowB7_hints finishGrowB7_l1 envCtx
    reallocStackNeed calleeStack rfl (fun _ hl => hl) (by decide)
    (hCodeEq ▸ hCode) hVen' finishGrowB7_cert1
    (fun d hd => by
      simp only [finishGrowB7_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> simp [calleeStack])
    (fun desc calleeCc sig spec hmem hcc hsig hcall => by
      simp only [finishGrowB7_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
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
      finishGrowB7_l2 finishGrowB7_l1 :=
    checkRaise_sound_term arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      finishGrowB7_l1 finishGrowB7_l2 L2Hints.default (by simp [L2Hints.default, RodataCtxOk])
      (by intro _ _ h; simp [L2Hints.default, rawTableLookup] at h) finishGrowB7_cert2
  have hL2 := Arm64AbiLowerSoundTermNoTpidr.of_refines (fnHi := finishGrowB7_l2)
    (fnLo := finishGrowB7_l1) rfl (affine_elim ctx) hRef hL1.forget
  simpa [pl', maskDeadCallPl, finishGrowB7_hints] using hL2

/-- `NoTpidr` + `LiveVeneers` lowering soundness for `liballoc` 3-arg `do_reserve_and_handle`
    (`doReserveBaAtom`), requiring only `hVenFg` at `0x40`. -/
theorem doReserveBa_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (fgStackNeed : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded doReserveBaAtom pl)
    (hVenFg : pl.veneerAt doReserveBaAtom.id 0x40 = none)
    (hFg : ∀ spec : V4CallSpec SepProp,
      envCtx.calls 0 (ccId_gpr 4 1) spec →
      ctx ⊢ FnSpecAt onExit (pl.atomAddr finishGrowB7Atom.id)
        (V4CallSpec.toCallSpec (CallSig.c 4 1 fgStackNeed .sysv) spec)) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr doReserveBaAtom.id) ctx envCtx
      cc3_0 (64 + fgStackNeed) .sysv doReserveBa_l2 := by
  have hVen' : ctx ⊢ AtomLiveVeneersLoaded doReserveBaAtom doReserveBa_hints pl := by
    refine Entails.trans (affine_elim ctx) (atomLiveVeneersLoaded_of_relocs ?_)
    intro r hr _ hlive
    rcases doReserveBa_reloc_cases hr with rfl | rfl | rfl
    · exact hVenFg
    · exfalso; simp [isLiveAtomOffset, doReserveBa_hints] at hlive
    · exfalso; simp [isLiveAtomOffset, doReserveBa_hints] at hlive
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit doReserveBaAtom pl ctx
    rustStdCallConvTable cc3_0 doReserveBa_hints doReserveBa_l1 envCtx
    fgStackNeed (fun _ => fgStackNeed) rfl (fun _ hl => hl) (by decide)
    hCode hVen' doReserveBa_cert1 (fun _ _ => Nat.le_refl _)
    (fun desc calleeCc sig spec hmem hcc hsig hcall => by
      simp only [doReserveBa_hints, List.mem_singleton] at hmem
      subst hmem
      have hccEq : calleeCc = cc4_1 := by simpa [rustStdCallConvTable] using hcc.symm
      subst hccEq
      have hsigEq : sig = CallSig.c 4 1 fgStackNeed .sysv := by
        simpa [callConvToCallSig?_cc4_1] using hsig.symm
      subst hsigEq
      refine ⟨rfl, ?_⟩
      have hid : finishGrowB7Atom.id = { unit := "alloc", idx := 2 } := rfl
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, ← hid] using hFg spec hcall)
  have hRef : FnRefinesTerm arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      doReserveBa_l2 doReserveBa_l1 :=
    checkRaise_sound_term arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      doReserveBa_l1 doReserveBa_l2 L2Hints.default (by simp [L2Hints.default, RodataCtxOk])
      (by intro _ _ h; simp [L2Hints.default, rawTableLookup] at h) doReserveBa_cert2
  have hL2 := Arm64AbiLowerSoundTermNoTpidr.of_refines (fnHi := doReserveBa_l2)
    (fnLo := doReserveBa_l1) rfl (affine_elim ctx) hRef hL1.forget
  simpa [doReserveBa_hints] using hL2

end VerifiedLibraries.RustStd.AllocV4
end

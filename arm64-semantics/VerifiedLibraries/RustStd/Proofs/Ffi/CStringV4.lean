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
public import VerifiedLibraries.RustStd.Generated.Ffi.CStringV4

import VerifiedLibraries.RustStd.Proofs.Alloc.RdlShimsV4

/-!
# ProofLib V4 L1/L2 Certificates for `CStr` & `CString` (`VerifiedLibraries.RustStd.Proofs.Ffi.CStringV4`)

Isolated `NoTpidr` lowering certificates (Cert 1 `checkArm64Atom` + Cert 2 `checkRaise .erased`) for:
- `core::ffi::c_str::CStr::to_str` (`8` B, `ccSret2`, tail call to `from_utf8`),
- `alloc::ffi::c_str::CString::__from_vec_unchecked` (`324` B, `cc1_2`, `80` B frame, with exact-capacity,
  growth, and shrink lowering specializations via dead-call veneer masking),
- `alloc::ffi::c_str::CString::new::<&str>::spec_new_impl` (`304` B, `ccSret2`, `96` B frame).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.FfiV4

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L2 ProofLib.Arm64.V4
open VerifiedLibraries.RustStd
open VerifiedLibraries.RustStd.AllocV4

abbrev cstrToStrAtom :=
  rNvMs3_NtNtCs2kXltWtc1W_4core3ffi5c_strNtB5_4CStr6to_strAtom

abbrev cstringFromVecUncheckedAtom :=
  rNvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtB4_7CString19_from_vec_uncheckedAtom

abbrev cstringSpecNewStrAtom :=
  rNvXs0_NvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtBa_7CString3newReNtB5_11SpecNewImpl13spec_new_implAtom

abbrev cstringSpecNewBytesAtom :=
  rNvXs_NvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtB9_7CString3newRShNtB4_11SpecNewImpl13spec_new_implAtom

abbrev allocCstringFinishGrowB7Atom :=
  alloc_cstring_rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom

/-- Local `LinkPlacement` masking veneers at dead `(off, sym)` and `(off, atomId)` call sites
    whose targets are distinct from `atom.id` and never invoked on the proved path. -/
private def maskDeadTargetsPl (atom : CodeAtom) (pl : LinkPlacement)
    (deadSyms : List (Nat × String)) (deadAtoms : List (Nat × AtomId)) : LinkPlacement :=
  { pl with
    veneerAt := fun aid off =>
      if aid = atom.id ∧
          (deadSyms.any (fun p => p.1 == off) || deadAtoms.any (fun p => p.1 == off)) then
        none
      else
        pl.veneerAt aid off
    symAddr := fun s =>
      match deadSyms.find? (fun p => p.2 == s) with
      | some (off, _) => (pl.veneerAt atom.id off).getD (pl.symAddr s)
      | none => pl.symAddr s
    atomAddr := fun aid =>
      match deadAtoms.find? (fun p => p.2 == aid) with
      | some (off, _) => (pl.veneerAt atom.id off).getD (pl.atomAddr aid)
      | none => pl.atomAddr aid }

private theorem cstrToStr_reloc_cases {r : RelocSite} (hr : r ∈ cstrToStrAtom.relocs) :
    r = { offset := 0x4, kind := .jump26,
          target := .sym "_RNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8" false, addend := 0 } := by
  have : r ∈ [
      { offset := 0x4, kind := .jump26,
        target := .sym "_RNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8" false, addend := 0 }] := hr
  simpa using this

private theorem cstringFromVecUnchecked_reloc_cases {r : RelocSite}
    (hr : r ∈ cstringFromVecUncheckedAtom.relocs) :
    r = { offset := 0x4c, kind := .call26,
          target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc" false, addend := 0 } ∨
    r = { offset := 0x78, kind := .call26,
          target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 } ∨
    r = { offset := 0xb0, kind := .call26,
          target := .atom allocCstringFinishGrowB7Atom.id 0, addend := 0 } ∨
    r = { offset := 0x100, kind := .call26,
          target := .sym "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false, addend := 0 } ∨
    r = { offset := 0x10c, kind := .call26,
          target := .sym "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false, addend := 0 } ∨
    r = { offset := 0x138, kind := .call26,
          target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 } ∨
    r = { offset := 0x140, kind := .call26,
          target := .sym "_Unwind_Resume" false, addend := 0 } := by
  have : r ∈ [
      { offset := 0x4c, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc" false, addend := 0 },
      { offset := 0x78, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0xb0, kind := .call26,
        target := .atom allocCstringFinishGrowB7Atom.id 0, addend := 0 },
      { offset := 0x100, kind := .call26,
        target := .sym "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false, addend := 0 },
      { offset := 0x10c, kind := .call26,
        target := .sym "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false, addend := 0 },
      { offset := 0x138, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x140, kind := .call26,
        target := .sym "_Unwind_Resume" false, addend := 0 }] := hr
  simpa using this

private theorem cstringSpecNewStr_reloc_cases {r : RelocSite}
    (hr : r ∈ cstringSpecNewStrAtom.relocs) :
    r = { offset := 0x2c, kind := .call26,
          target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 } ∨
    r = { offset := 0x3c, kind := .call26,
          target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 } ∨
    r = { offset := 0x58, kind := .call26,
          target := .sym "memcpy" false, addend := 0 } ∨
    r = { offset := 0xa4, kind := .call26,
          target := .sym "_RNvNtNtCs2kXltWtc1W_4core5slice6memchr14memchr_aligned" false, addend := 0 } ∨
    r = { offset := 0xdc, kind := .call26,
          target := .sym "_RNvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtB4_7CString19__from_vec_unchecked" false, addend := 0 } ∨
    r = { offset := 0x110, kind := .call26,
          target := .sym "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false, addend := 0 } ∨
    r = { offset := 0x124, kind := .call26,
          target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 } ∨
    r = { offset := 0x12c, kind := .call26,
          target := .sym "_Unwind_Resume" false, addend := 0 } := by
  have : r ∈ [
      { offset := 0x2c, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
      { offset := 0x3c, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x58, kind := .call26,
        target := .sym "memcpy" false, addend := 0 },
      { offset := 0xa4, kind := .call26,
        target := .sym "_RNvNtNtCs2kXltWtc1W_4core5slice6memchr14memchr_aligned" false, addend := 0 },
      { offset := 0xdc, kind := .call26,
        target := .sym "_RNvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtB4_7CString19__from_vec_unchecked" false, addend := 0 },
      { offset := 0x110, kind := .call26,
        target := .sym "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false, addend := 0 },
      { offset := 0x124, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x12c, kind := .call26,
        target := .sym "_Unwind_Resume" false, addend := 0 }] := hr
  simpa using this

/-! ## 1. `core::ffi::c_str::CStr::to_str` (`8` B, `ccSret2`) -/

/-- `NoTpidr` lowering soundness for `CStr::to_str` (`cstrToStrAtom`, `ccSret2`, tail call to
    `core::str::converts::from_utf8`). -/
theorem cstrToStr_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (hCode : ctx ⊢ CodeAtomLoaded cstrToStrAtom pl)
    (hVenFromUtf8 : pl.veneerAt cstrToStrAtom.id 0x4 = none)
    (hFromUtf8 : ∀ spec : V4CallSpec SepProp,
      envCtx.calls 0 (ccId_sret 2) spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_RNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8")
        (V4CallSpec.toCallSpec (aapcs64SretCallSig 2 0 .sysv) spec)) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr cstrToStrAtom.id) ctx envCtx
      ccSret2 0 .sysv cstrToStr_l2 := by
  have hVen : ctx ⊢ AtomVeneersLoaded cstrToStrAtom pl := by
    refine Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_relocs ?_)
    intro r hr _
    rcases cstrToStr_reloc_cases hr with rfl
    exact hVenFromUtf8
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_noTls onExit cstrToStrAtom pl ctx
    rustStdCallConvTable ccSret2 cstrToStr_hints cstrToStr_l1 envCtx
    0 (fun _ => 0) rfl
    (fun _ hl => by simpa [ccSret2, aapcs64Sret, aapcs64CallConv, mkArm64CallConv] using hl)
    (by decide) hCode hVen cstrToStr_cert1 (fun _ _ => Nat.le_refl _)
    (fun desc calleeCc sig spec hmem hcc hsig hcall => by
      simp only [cstrToStr_hints, List.mem_singleton] at hmem
      subst hmem
      have hccEq : calleeCc = ccSret2 := by simpa [rustStdCallConvTable] using hcc.symm
      subst hccEq
      have hsigEq : sig = aapcs64SretCallSig 2 0 .sysv := by
        simpa [callConvToCallSig?_ccSret2] using hsig.symm
      subst hsigEq
      refine ⟨rfl, ?_⟩
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hFromUtf8 spec hcall)
  have hRef : FnRefinesTerm arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      cstrToStr_l2 cstrToStr_l1 :=
    checkRaise_sound_term arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      cstrToStr_l1 cstrToStr_l2 L2Hints.default (by simp [L2Hints.default, RodataCtxOk])
      (by intro _ _ h; simp [L2Hints.default, rawTableLookup] at h) cstrToStr_cert2
  have hL2 := Arm64AbiLowerSoundTermNoTpidr.of_refines (fnHi := cstrToStr_l2)
    (fnLo := cstrToStr_l1) rfl (affine_elim ctx) hRef hL1.forget
  simpa [cstrToStr_hints] using hL2

/-! ## 2. `alloc::ffi::c_str::CString::__from_vec_unchecked` (`324` B, `cc1_2`, `80` B frame) -/

/-- `NoTpidr` lowering soundness for `CString::__from_vec_unchecked` on the exact-capacity path
    (`cap = len + 1`), masking both `___rust_realloc` and `alloc_cstring:0` so callers need zero
    veneer hypotheses and only `80` B of stack. -/
theorem cstringFromVecUnchecked_lower_exact_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (hCode : ctx ⊢ CodeAtomLoaded cstringFromVecUncheckedAtom pl)
    (hNoRealloc : ∀ spec, ¬ envCtx.calls 0 (ccId_gpr 4 1) spec)
    (hNoFg : ∀ spec, ¬ envCtx.calls 1 (ccId_gpr 4 1) spec) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr cstringFromVecUncheckedAtom.id) ctx envCtx
      cc1_2 80 .sysv cstringFromVecUnchecked_l2 := by
  let pl' := maskDeadTargetsPl cstringFromVecUncheckedAtom pl
    [(0x4c, "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc")]
    [(0xb0, allocCstringFinishGrowB7Atom.id)]
  have hIdNe : allocCstringFinishGrowB7Atom.id ≠ cstringFromVecUncheckedAtom.id := by
    decide
  have hBaseEq : pl.atomAddr cstringFromVecUncheckedAtom.id =
      pl'.atomAddr cstringFromVecUncheckedAtom.id := by
    simp [pl', maskDeadTargetsPl, hIdNe]
  have hCodeEq : CodeAtomLoaded cstringFromVecUncheckedAtom pl =
      CodeAtomLoaded cstringFromVecUncheckedAtom pl' := by
    refine codeAtomLoaded_eq_of_singleReloc cstringFromVecUncheckedAtom pl pl' hBaseEq
      (relaxableAdrpAddAt_none_of_no_adrp cstringFromVecUncheckedAtom (by decide))
      (relaxableGotPairAt_none_of_no_got cstringFromVecUncheckedAtom (by decide))
      (relaxableTlsIePairAt_none_of_no_tls cstringFromVecUncheckedAtom (by decide)) ?_
    intro pc off w0 wElf r hr
    obtain ⟨hmem, hoff⟩ := relocSiteAt_mem_and_off cstringFromVecUncheckedAtom.relocs off r hr
    rcases cstringFromVecUnchecked_reloc_cases hmem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (subst hoff; simp [singleRelocRealizesWord, pl', maskDeadTargetsPl,
        LinkPlacement.resolveTarget, LinkPlacement.targetBase, LinkPlacement.isUndefWeakTarget])
  have hVen' : ctx ⊢ AtomLiveVeneersLoaded cstringFromVecUncheckedAtom
      cstringFromVecUnchecked_hints pl' := by
    refine Entails.trans (affine_elim ctx) (atomLiveVeneersLoaded_of_relocs ?_)
    intro r hr _ hlive
    rcases cstringFromVecUnchecked_reloc_cases hr with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [pl', maskDeadTargetsPl]
    · exfalso; simp [isLiveAtomOffset, cstringFromVecUnchecked_hints] at hlive
    · simp [pl', maskDeadTargetsPl]
    · exfalso; simp [isLiveAtomOffset, cstringFromVecUnchecked_hints] at hlive
    · exfalso; simp [isLiveAtomOffset, cstringFromVecUnchecked_hints] at hlive
    · exfalso; simp [isLiveAtomOffset, cstringFromVecUnchecked_hints] at hlive
    · exfalso; simp [isLiveAtomOffset, cstringFromVecUnchecked_hints] at hlive
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit
    cstringFromVecUncheckedAtom pl' ctx rustStdCallConvTable cc1_2
    cstringFromVecUnchecked_hints cstringFromVecUnchecked_l1 envCtx
    0 (fun _ => 0) rfl (fun _ hl => hl) (by decide)
    (hCodeEq ▸ hCode) hVen' cstringFromVecUnchecked_cert1 (fun _ _ => Nat.le_refl _)
    (fun desc calleeCc sig spec hmem hcc hsig hcall => by
      simp only [cstringFromVecUnchecked_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact False.elim (hNoRealloc spec hcall)
      · exact False.elim (hNoFg spec hcall))
  have hRef : FnRefinesTerm arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      cstringFromVecUnchecked_l2 cstringFromVecUnchecked_l1 :=
    checkRaise_sound_term arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      cstringFromVecUnchecked_l1 cstringFromVecUnchecked_l2 L2Hints.default
      (by simp [L2Hints.default, RodataCtxOk])
      (by intro _ _ h; simp [L2Hints.default, rawTableLookup] at h)
      cstringFromVecUnchecked_cert2
  have hL2 := Arm64AbiLowerSoundTermNoTpidr.of_refines (fnHi := cstringFromVecUnchecked_l2)
    (fnLo := cstringFromVecUnchecked_l1) rfl (affine_elim ctx) hRef hL1.forget
  rw [← hBaseEq] at hL2
  simpa [cstringFromVecUnchecked_hints] using hL2

/-- `NoTpidr` lowering soundness for `CString::__from_vec_unchecked` on the growth path
    (`cap = len`), masking `___rust_realloc` so callers need only `hVenFg` at `0xb0` and
    `80 + fgStackNeed` B of stack. -/
theorem cstringFromVecUnchecked_lower_grow_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (fgStackNeed : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded cstringFromVecUncheckedAtom pl)
    (hVenFg : pl.veneerAt cstringFromVecUncheckedAtom.id 0xb0 = none)
    (hNoRealloc : ∀ spec, ¬ envCtx.calls 0 (ccId_gpr 4 1) spec)
    (hFg : ∀ spec : V4CallSpec SepProp,
      envCtx.calls 1 (ccId_gpr 4 1) spec →
      ctx ⊢ FnSpecAt onExit (pl.atomAddr allocCstringFinishGrowB7Atom.id)
        (V4CallSpec.toCallSpec (CallSig.c 4 1 fgStackNeed .sysv) spec)) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr cstringFromVecUncheckedAtom.id) ctx envCtx
      cc1_2 (80 + fgStackNeed) .sysv cstringFromVecUnchecked_l2 := by
  let pl' := maskDeadCallPl cstringFromVecUncheckedAtom pl
    [(0x4c, "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc")]
  have hCodeEq : CodeAtomLoaded cstringFromVecUncheckedAtom pl =
      CodeAtomLoaded cstringFromVecUncheckedAtom pl' := by
    refine codeAtomLoaded_eq_of_singleReloc cstringFromVecUncheckedAtom pl pl' rfl
      (relaxableAdrpAddAt_none_of_no_adrp cstringFromVecUncheckedAtom (by decide))
      (relaxableGotPairAt_none_of_no_got cstringFromVecUncheckedAtom (by decide))
      (relaxableTlsIePairAt_none_of_no_tls cstringFromVecUncheckedAtom (by decide)) ?_
    intro pc off w0 wElf r hr
    obtain ⟨hmem, hoff⟩ := relocSiteAt_mem_and_off cstringFromVecUncheckedAtom.relocs off r hr
    rcases cstringFromVecUnchecked_reloc_cases hmem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (subst hoff; simp [singleRelocRealizesWord, pl', maskDeadCallPl,
        LinkPlacement.resolveTarget, LinkPlacement.targetBase, LinkPlacement.isUndefWeakTarget])
  have hVen' : ctx ⊢ AtomLiveVeneersLoaded cstringFromVecUncheckedAtom
      cstringFromVecUnchecked_hints pl' := by
    refine Entails.trans (affine_elim ctx) (atomLiveVeneersLoaded_of_relocs ?_)
    intro r hr _ hlive
    rcases cstringFromVecUnchecked_reloc_cases hr with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [pl', maskDeadCallPl]
    · exfalso; simp [isLiveAtomOffset, cstringFromVecUnchecked_hints] at hlive
    · simp only [pl', maskDeadCallPl, List.any_cons, List.any_nil, Bool.or_false]; simpa using hVenFg
    · exfalso; simp [isLiveAtomOffset, cstringFromVecUnchecked_hints] at hlive
    · exfalso; simp [isLiveAtomOffset, cstringFromVecUnchecked_hints] at hlive
    · exfalso; simp [isLiveAtomOffset, cstringFromVecUnchecked_hints] at hlive
    · exfalso; simp [isLiveAtomOffset, cstringFromVecUnchecked_hints] at hlive
  let calleeStack : Arm64AtomCalleeDesc → Nat := fun d =>
    if d.sym == 1 then fgStackNeed else 0
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit
    cstringFromVecUncheckedAtom pl' ctx rustStdCallConvTable cc1_2
    cstringFromVecUnchecked_hints cstringFromVecUnchecked_l1 envCtx
    fgStackNeed calleeStack rfl (fun _ hl => hl) (by decide)
    (hCodeEq ▸ hCode) hVen' cstringFromVecUnchecked_cert1
    (fun d hd => by
      simp only [cstringFromVecUnchecked_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> simp [calleeStack])
    (fun desc calleeCc sig spec hmem hcc hsig hcall => by
      simp only [cstringFromVecUnchecked_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact False.elim (hNoRealloc spec hcall)
      · have hccEq : calleeCc = cc4_1 := by simpa [rustStdCallConvTable] using hcc.symm
        subst hccEq
        have hsigEq : sig = CallSig.c 4 1 fgStackNeed .sysv := by
          simpa [calleeStack, callConvToCallSig?_cc4_1] using hsig.symm
        subst hsigEq
        refine ⟨rfl, ?_⟩
        have hid : allocCstringFinishGrowB7Atom.id = { unit := "alloc_cstring", idx := 0 } := rfl
        simpa [pl', maskDeadCallPl, LinkPlacement.resolveTarget, LinkPlacement.targetBase, ← hid]
          using hFg spec hcall)
  have hRef : FnRefinesTerm arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      cstringFromVecUnchecked_l2 cstringFromVecUnchecked_l1 :=
    checkRaise_sound_term arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      cstringFromVecUnchecked_l1 cstringFromVecUnchecked_l2 L2Hints.default
      (by simp [L2Hints.default, RodataCtxOk])
      (by intro _ _ h; simp [L2Hints.default, rawTableLookup] at h)
      cstringFromVecUnchecked_cert2
  have hL2 := Arm64AbiLowerSoundTermNoTpidr.of_refines (fnHi := cstringFromVecUnchecked_l2)
    (fnLo := cstringFromVecUnchecked_l1) rfl (affine_elim ctx) hRef hL1.forget
  simpa [pl', maskDeadCallPl, cstringFromVecUnchecked_hints] using hL2

/-- `NoTpidr` lowering soundness for `CString::__from_vec_unchecked` on the shrink path
    (`cap > len + 1`), masking `alloc_cstring:0` so callers need only `hVenRealloc` at `0x4c` and
    `80 + reallocStackNeed` B of stack. -/
theorem cstringFromVecUnchecked_lower_shrink_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (reallocStackNeed : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded cstringFromVecUncheckedAtom pl)
    (hVenRealloc : pl.veneerAt cstringFromVecUncheckedAtom.id 0x4c = none)
    (hRealloc : ∀ spec : V4CallSpec SepProp,
      envCtx.calls 0 (ccId_gpr 4 1) spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc")
        (V4CallSpec.toCallSpec (CallSig.c 4 1 reallocStackNeed .sysv) spec))
    (hNoFg : ∀ spec, ¬ envCtx.calls 1 (ccId_gpr 4 1) spec) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr cstringFromVecUncheckedAtom.id) ctx envCtx
      cc1_2 (80 + reallocStackNeed) .sysv cstringFromVecUnchecked_l2 := by
  let pl' := maskDeadTargetsPl cstringFromVecUncheckedAtom pl []
    [(0xb0, allocCstringFinishGrowB7Atom.id)]
  have hIdNe : allocCstringFinishGrowB7Atom.id ≠ cstringFromVecUncheckedAtom.id := by
    decide
  have hBaseEq : pl.atomAddr cstringFromVecUncheckedAtom.id =
      pl'.atomAddr cstringFromVecUncheckedAtom.id := by
    simp [pl', maskDeadTargetsPl, hIdNe]
  have hCodeEq : CodeAtomLoaded cstringFromVecUncheckedAtom pl =
      CodeAtomLoaded cstringFromVecUncheckedAtom pl' := by
    refine codeAtomLoaded_eq_of_singleReloc cstringFromVecUncheckedAtom pl pl' hBaseEq
      (relaxableAdrpAddAt_none_of_no_adrp cstringFromVecUncheckedAtom (by decide))
      (relaxableGotPairAt_none_of_no_got cstringFromVecUncheckedAtom (by decide))
      (relaxableTlsIePairAt_none_of_no_tls cstringFromVecUncheckedAtom (by decide)) ?_
    intro pc off w0 wElf r hr
    obtain ⟨hmem, hoff⟩ := relocSiteAt_mem_and_off cstringFromVecUncheckedAtom.relocs off r hr
    rcases cstringFromVecUnchecked_reloc_cases hmem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (subst hoff; simp [singleRelocRealizesWord, pl', maskDeadTargetsPl,
        LinkPlacement.resolveTarget, LinkPlacement.targetBase, LinkPlacement.isUndefWeakTarget])
  have hVen' : ctx ⊢ AtomLiveVeneersLoaded cstringFromVecUncheckedAtom
      cstringFromVecUnchecked_hints pl' := by
    refine Entails.trans (affine_elim ctx) (atomLiveVeneersLoaded_of_relocs ?_)
    intro r hr _ hlive
    rcases cstringFromVecUnchecked_reloc_cases hr with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [pl', maskDeadTargetsPl, List.any_cons, List.any_nil, Bool.or_false, Bool.false_or]
      simpa using hVenRealloc
    · exfalso; simp [isLiveAtomOffset, cstringFromVecUnchecked_hints] at hlive
    · simp [pl', maskDeadTargetsPl]
    · exfalso; simp [isLiveAtomOffset, cstringFromVecUnchecked_hints] at hlive
    · exfalso; simp [isLiveAtomOffset, cstringFromVecUnchecked_hints] at hlive
    · exfalso; simp [isLiveAtomOffset, cstringFromVecUnchecked_hints] at hlive
    · exfalso; simp [isLiveAtomOffset, cstringFromVecUnchecked_hints] at hlive
  let calleeStack : Arm64AtomCalleeDesc → Nat := fun d =>
    if d.sym == 0 then reallocStackNeed else 0
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit
    cstringFromVecUncheckedAtom pl' ctx rustStdCallConvTable cc1_2
    cstringFromVecUnchecked_hints cstringFromVecUnchecked_l1 envCtx
    reallocStackNeed calleeStack rfl (fun _ hl => hl) (by decide)
    (hCodeEq ▸ hCode) hVen' cstringFromVecUnchecked_cert1
    (fun d hd => by
      simp only [cstringFromVecUnchecked_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> simp [calleeStack])
    (fun desc calleeCc sig spec hmem hcc hsig hcall => by
      simp only [cstringFromVecUnchecked_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · have hccEq : calleeCc = cc4_1 := by simpa [rustStdCallConvTable] using hcc.symm
        subst hccEq
        have hsigEq : sig = CallSig.c 4 1 reallocStackNeed .sysv := by
          simpa [calleeStack, callConvToCallSig?_cc4_1] using hsig.symm
        subst hsigEq
        refine ⟨rfl, ?_⟩
        simpa [pl', maskDeadTargetsPl, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
          using hRealloc spec hcall
      · exact False.elim (hNoFg spec hcall))
  have hRef : FnRefinesTerm arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      cstringFromVecUnchecked_l2 cstringFromVecUnchecked_l1 :=
    checkRaise_sound_term arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      cstringFromVecUnchecked_l1 cstringFromVecUnchecked_l2 L2Hints.default
      (by simp [L2Hints.default, RodataCtxOk])
      (by intro _ _ h; simp [L2Hints.default, rawTableLookup] at h)
      cstringFromVecUnchecked_cert2
  have hL2 := Arm64AbiLowerSoundTermNoTpidr.of_refines (fnHi := cstringFromVecUnchecked_l2)
    (fnLo := cstringFromVecUnchecked_l1) rfl (affine_elim ctx) hRef hL1.forget
  rw [← hBaseEq] at hL2
  simpa [cstringFromVecUnchecked_hints] using hL2

/-! ## 3. `alloc::ffi::c_str::CString::new::<&str>::spec_new_impl` (`304` B, `ccSret2`, `96` B frame) -/

/-- `NoTpidr` + `LiveVeneers` lowering soundness for `CString::new::<&str>::spec_new_impl`
    (`cstringSpecNewStrAtom`, `ccSret2`, `96` B frame), requiring veneers only at the 5 live
    call sites (`0x2c`, `0x3c`, `0x58`, `0xa4`, `0xdc`). -/
theorem cstringSpecNewStr_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (allocStackNeed fromVecStackNeed : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded cstringSpecNewStrAtom pl)
    (hVenShim : pl.veneerAt cstringSpecNewStrAtom.id 0x2c = none)
    (hVenAlloc : pl.veneerAt cstringSpecNewStrAtom.id 0x3c = none)
    (hVenMemcpy : pl.veneerAt cstringSpecNewStrAtom.id 0x58 = none)
    (hVenMemchr : pl.veneerAt cstringSpecNewStrAtom.id 0xa4 = none)
    (hVenFromVec : pl.veneerAt cstringSpecNewStrAtom.id 0xdc = none)
    (hShim : ∀ spec : V4CallSpec SepProp,
      envCtx.calls 0 (ccId_gpr 0 0) spec →
      ctx ⊢ FnSpecAt onExit
        (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
        (V4CallSpec.toCallSpec (CallSig.c 0 0 0 .sysv) spec))
    (hAlloc : ∀ spec : V4CallSpec SepProp,
      envCtx.calls 1 (ccId_gpr 2 1) spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
        (V4CallSpec.toCallSpec (CallSig.c 2 1 allocStackNeed .sysv) spec))
    (hMemcpy : ∀ spec : V4CallSpec SepProp,
      envCtx.calls 2 (ccId_gpr 3 1) spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "memcpy")
        (V4CallSpec.toCallSpec (CallSig.c 3 1 0 .sysv) spec))
    (hMemchr : ∀ spec : V4CallSpec SepProp,
      envCtx.calls 3 (ccId_gpr 3 2) spec →
      ctx ⊢ FnSpecAt onExit
        (pl.symAddr "_RNvNtNtCs2kXltWtc1W_4core5slice6memchr14memchr_aligned")
        (V4CallSpec.toCallSpec (CallSig.c 3 2 0 .sysv) spec))
    (hFromVec : ∀ spec : V4CallSpec SepProp,
      envCtx.calls 4 (ccId_gpr 1 2) spec →
      ctx ⊢ FnSpecAt onExit
        (pl.symAddr "_RNvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtB4_7CString19__from_vec_unchecked")
        (V4CallSpec.toCallSpec (CallSig.c 1 2 fromVecStackNeed .sysv) spec)) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr cstringSpecNewStrAtom.id) ctx envCtx
      ccSret2 (96 + Nat.max allocStackNeed fromVecStackNeed) .sysv cstringSpecNewStr_l2 := by
  have hVen' : ctx ⊢ AtomLiveVeneersLoaded cstringSpecNewStrAtom cstringSpecNewStr_hints pl := by
    refine Entails.trans (affine_elim ctx) (atomLiveVeneersLoaded_of_relocs ?_)
    intro r hr _ hlive
    rcases cstringSpecNewStr_reloc_cases hr with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hVenShim
    · exact hVenAlloc
    · exact hVenMemcpy
    · exact hVenMemchr
    · exact hVenFromVec
    · exfalso; simp [isLiveAtomOffset, cstringSpecNewStr_hints] at hlive
    · exfalso; simp [isLiveAtomOffset, cstringSpecNewStr_hints] at hlive
    · exfalso; simp [isLiveAtomOffset, cstringSpecNewStr_hints] at hlive
  let calleeStack : Arm64AtomCalleeDesc → Nat := fun d =>
    if d.sym == 1 then allocStackNeed
    else if d.sym == 4 then fromVecStackNeed
    else 0
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit
    cstringSpecNewStrAtom pl ctx rustStdCallConvTable ccSret2
    cstringSpecNewStr_hints cstringSpecNewStr_l1 envCtx
    (Nat.max allocStackNeed fromVecStackNeed) calleeStack rfl
    (fun _ hl => by simpa [ccSret2, aapcs64Sret, aapcs64CallConv, mkArm64CallConv] using hl)
    (by decide) hCode hVen' cstringSpecNewStr_cert1
    (fun d hd => by
      simp only [cstringSpecNewStr_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl <;>
        simp [calleeStack, Nat.le_max_left, Nat.le_max_right])
    (fun desc calleeCc sig spec hmem hcc hsig hcall => by
      simp only [cstringSpecNewStr_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl
      · have hccEq : calleeCc = cc0_0 := by simpa [rustStdCallConvTable] using hcc.symm
        subst hccEq
        have hsigEq : sig = CallSig.c 0 0 0 .sysv := by
          simpa [calleeStack, callConvToCallSig?_cc0_0] using hsig.symm
        subst hsigEq
        refine ⟨rfl, ?_⟩
        simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hShim spec hcall
      · have hccEq : calleeCc = cc2_1 := by simpa [rustStdCallConvTable] using hcc.symm
        subst hccEq
        have hsigEq : sig = CallSig.c 2 1 allocStackNeed .sysv := by
          simpa [calleeStack, callConvToCallSig?_cc2_1] using hsig.symm
        subst hsigEq
        refine ⟨rfl, ?_⟩
        simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hAlloc spec hcall
      · have hccEq : calleeCc = cc3_1 := by simpa [rustStdCallConvTable] using hcc.symm
        subst hccEq
        have hsigEq : sig = CallSig.c 3 1 0 .sysv := by
          simpa [calleeStack, callConvToCallSig?_cc3_1] using hsig.symm
        subst hsigEq
        refine ⟨rfl, ?_⟩
        simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hMemcpy spec hcall
      · have hccEq : calleeCc = cc3_2 := by simpa [rustStdCallConvTable] using hcc.symm
        subst hccEq
        have hsigEq : sig = CallSig.c 3 2 0 .sysv := by
          simpa [calleeStack, callConvToCallSig?_cc3_2] using hsig.symm
        subst hsigEq
        refine ⟨rfl, ?_⟩
        simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hMemchr spec hcall
      · have hccEq : calleeCc = cc1_2 := by simpa [rustStdCallConvTable] using hcc.symm
        subst hccEq
        have hsigEq : sig = CallSig.c 1 2 fromVecStackNeed .sysv := by
          simpa [calleeStack, callConvToCallSig?_cc1_2] using hsig.symm
        subst hsigEq
        refine ⟨rfl, ?_⟩
        simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hFromVec spec hcall)
  have hRef : FnRefinesTerm arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      cstringSpecNewStr_l2 cstringSpecNewStr_l1 :=
    checkRaise_sound_term arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      cstringSpecNewStr_l1 cstringSpecNewStr_l2 L2Hints.default
      (by simp [L2Hints.default, RodataCtxOk])
      (by intro _ _ h; simp [L2Hints.default, rawTableLookup] at h)
      cstringSpecNewStr_cert2
  have hL2 := Arm64AbiLowerSoundTermNoTpidr.of_refines (fnHi := cstringSpecNewStr_l2)
    (fnLo := cstringSpecNewStr_l1) rfl (affine_elim ctx) hRef hL1.forget
  simpa [cstringSpecNewStr_hints] using hL2

end VerifiedLibraries.RustStd.FfiV4

end

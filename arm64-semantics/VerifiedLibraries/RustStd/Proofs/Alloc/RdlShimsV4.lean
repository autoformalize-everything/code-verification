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
public import VerifiedLibraries.RustStd.Generated.Alloc.RdlShimsV4

/-!
# ProofLib V4 L1/L2 Certificates for `RdlShims` (`VerifiedLibraries.RustStd.Proofs.Alloc.RdlShimsV4`)

Isolated Cert 1 (`checkArm64Atom`) and Cert 2 (`checkRaise`) lowering certificates for:
- `_RNvCs1njKG4L9aB3_7___rustc11___rdl_alloc` (fast path `align ≤ 16 ∧ align ≤ size`)
- `_RNvCs1njKG4L9aB3_7___rustc13___rdl_dealloc`
- `_RNvCs1njKG4L9aB3_7___rustc13___rdl_realloc` (fast path `align ≤ 16 ∧ align ≤ new_size`)
- `OUTLINED_FUNCTION_72` (`adrp + add` panic-location helper)

Also exports `maskDeadCallPl` / `codeAtomLoaded_eq_of_singleReloc` for masking dead `.call26`/`.jump26`
relocations whose symbols are distinct and never referenced by live code.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.AllocV4

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L2 ProofLib.Arm64.V4
open VerifiedLibraries.RustStd

/-! ## 1. Dead-Call Veneer Masking Helper (Distinct Unused Dead Symbols) -/

/-- Local `LinkPlacement` masking veneers at dead `(off, sym)` call sites by folding each
    site's `(pl.veneerAt atom.id off).getD (pl.symAddr sym)` into `symAddr sym`. -/
@[expose] def maskDeadCallPl (atom : CodeAtom) (pl : LinkPlacement)
    (dead : List (Nat × String)) : LinkPlacement :=
  { pl with
    veneerAt := fun aid off =>
      if aid = atom.id ∧ dead.any (fun p => p.1 == off) then none else pl.veneerAt aid off
    symAddr := fun s =>
      match dead.find? (fun p => p.2 == s) with
      | some (off, _) => (pl.veneerAt atom.id off).getD (pl.symAddr s)
      | none => pl.symAddr s }

theorem relocSiteAt_mem_and_off (rs : List RelocSite) (off : Nat) (r : RelocSite)
    (hr : relocSiteAt rs off = some r) : r ∈ rs ∧ r.offset = off := by
  induction rs with
  | nil => simp [relocSiteAt] at hr
  | cons x xs ih =>
      unfold relocSiteAt at hr
      simp only [List.find?] at hr
      cases h : (x.offset == off) with
      | true =>
          simp only [h] at hr
          have hx : x = r := Option.some.inj hr
          subst hx
          exact ⟨List.mem_cons_self, beq_iff_eq.mp h⟩
      | false =>
          simp only [h] at hr
          obtain ⟨hm, ho⟩ := ih hr
          exact ⟨List.mem_cons_of_mem x hm, ho⟩

private theorem codeAtomRealizesWords_eq_of_relocs (atom : CodeAtom) (pl₁ pl₂ : LinkPlacement)
    (base : BitVec 64)
    (hNoAdrp : ∀ off, relaxableAdrpAddAt atom off = none)
    (hNoGot : ∀ off, relaxableGotPairAt atom off = none)
    (hNoTls : ∀ off, relaxableTlsIePairAt atom off = none)
    (hRel : ∀ (pc : BitVec 64) (off : Nat) (w0 wElf : BitVec 32) (r : RelocSite),
      relocSiteAt atom.relocs off = some r →
      singleRelocRealizesWord atom.id pl₁ pc off w0 wElf r =
        singleRelocRealizesWord atom.id pl₂ pc off w0 wElf r) :
    ∀ (n off : Nat) (aRest sRest : List (BitVec 8)),
      codeAtomRealizesWords atom pl₁ base n off aRest sRest =
        codeAtomRealizesWords atom pl₂ base n off aRest sRest
  | 0, _, _, _ => rfl
  | 1, off, aRest, sRest => by
      simp only [codeAtomRealizesWords]
      cases hr : relocSiteAt atom.relocs off with
      | none => rfl
      | some r => exact hRel _ off _ _ r hr
  | k + 2, off, aRest, sRest => by
      simp only [codeAtomRealizesWords, hNoAdrp off, hNoGot off, hNoTls off]
      have hHead :
          (match relocSiteAt atom.relocs off with
            | none => Arm64.word32OfBytesLE sRest 0 == Arm64.word32OfBytesLE aRest 0
            | some r => singleRelocRealizesWord atom.id pl₁ (base + BitVec.ofNat 64 off) off
                (Arm64.word32OfBytesLE aRest 0) (Arm64.word32OfBytesLE sRest 0) r) =
          (match relocSiteAt atom.relocs off with
            | none => Arm64.word32OfBytesLE sRest 0 == Arm64.word32OfBytesLE aRest 0
            | some r => singleRelocRealizesWord atom.id pl₂ (base + BitVec.ofNat 64 off) off
                (Arm64.word32OfBytesLE aRest 0) (Arm64.word32OfBytesLE sRest 0) r) := by
        cases hr : relocSiteAt atom.relocs off with
        | none => rfl
        | some r => exact hRel _ off _ _ r hr
      have hTail := codeAtomRealizesWords_eq_of_relocs atom pl₁ pl₂ base hNoAdrp hNoGot hNoTls hRel
        (k + 1) (off + 4) (aRest.drop 4) (sRest.drop 4)
      exact congr (congrArg (· && ·) hHead) hTail

theorem codeAtomLoaded_eq_of_singleReloc (atom : CodeAtom) (pl₁ pl₂ : LinkPlacement)
    (hAddr : pl₁.atomAddr atom.id = pl₂.atomAddr atom.id)
    (hNoAdrp : ∀ off, relaxableAdrpAddAt atom off = none)
    (hNoGot : ∀ off, relaxableGotPairAt atom off = none)
    (hNoTls : ∀ off, relaxableTlsIePairAt atom off = none)
    (hRel : ∀ (pc : BitVec 64) (off : Nat) (w0 wElf : BitVec 32) (r : RelocSite),
      relocSiteAt atom.relocs off = some r →
      singleRelocRealizesWord atom.id pl₁ pc off w0 wElf r =
        singleRelocRealizesWord atom.id pl₂ pc off w0 wElf r) :
    CodeAtomLoaded atom pl₁ = CodeAtomLoaded atom pl₂ := by
  have hReal : ∀ slice, codeAtomRealizesSlice atom pl₁ slice = codeAtomRealizesSlice atom pl₂ slice := by
    intro slice
    simp only [codeAtomRealizesSlice, hAddr]
    rw [codeAtomRealizesWords_eq_of_relocs atom pl₁ pl₂ (pl₂.atomAddr atom.id) hNoAdrp hNoGot hNoTls hRel]
  simp only [CodeAtomLoaded, hAddr]
  congr 1; funext slice; rw [hReal slice]

theorem relaxableAdrpAddAt_none_of_no_adrp (atom : CodeAtom)
    (h : atom.relocs.all (fun r => r.kind != .adrpHi21) = true) (off : Nat) :
    relaxableAdrpAddAt atom off = none := by
  unfold relaxableAdrpAddAt
  cases hr : relocSiteAt atom.relocs off with
  | none => rfl
  | some r =>
      have hmem : r ∈ atom.relocs := (relocSiteAt_mem_and_off atom.relocs off r hr).1
      have hne : (r.kind != .adrpHi21) = true := (List.all_eq_true.mp h) r hmem
      simp [hne]

theorem relaxableGotPairAt_none_of_no_got (atom : CodeAtom)
    (h : atom.relocs.all (fun r => r.kind != .adrGotPage) = true) (off : Nat) :
    relaxableGotPairAt atom off = none := by
  unfold relaxableGotPairAt
  cases hr : relocSiteAt atom.relocs off with
  | none => rfl
  | some r =>
      have hmem : r ∈ atom.relocs := (relocSiteAt_mem_and_off atom.relocs off r hr).1
      have hne : (r.kind != .adrGotPage) = true := (List.all_eq_true.mp h) r hmem
      simp [hne]

theorem relaxableTlsIePairAt_none_of_no_tls (atom : CodeAtom)
    (h : atom.relocs.all (fun r => r.kind != .tlsieAdrGottprelPage21) = true) (off : Nat) :
    relaxableTlsIePairAt atom off = none := by
  unfold relaxableTlsIePairAt
  cases hr : relocSiteAt atom.relocs off with
  | none => rfl
  | some r =>
      have hmem : r ∈ atom.relocs := (relocSiteAt_mem_and_off atom.relocs off r hr).1
      have hne : (r.kind != .tlsieAdrGottprelPage21) = true := (List.all_eq_true.mp h) r hmem
      simp [hne]

/-! ## 2. Custom Calling Convention for `OUTLINED_FUNCTION_72` -/

/-! ## 3. Synthesized Cert 1 + Cert 2 Definitions -/

/-! ## 4. Private Kernel-Checked Certificates & Public Lowering Theorems -/

/-- Lowering soundness for `__rdl_alloc` (`align ≤ 16 ∧ align ≤ size` fast path) delegating to
    `malloc` with symbolic stack need `mallocStack`. -/
theorem rdlAlloc_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (mallocStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl)
    (hVen : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id 0x18 = none)
    (hMalloc : ∀ spec : V4CallSpec SepProp,
      envCtx.calls 0 (ccId_gpr 1 1) spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "malloc")
        (V4CallSpec.toCallSpec (CallSig.c 1 1 mallocStack .sysv) spec)) :
    Arm64AbiLowerSoundTermTpidr onExit
      (pl.atomAddr rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id) ctx envCtx
      cc2_1 mallocStack .sysv rdlAlloc_l2 := by
  let atom := rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom
  let pl' := maskDeadCallPl atom pl [(0x3c, "posix_memalign")]
  have hCodeEq : CodeAtomLoaded atom pl = CodeAtomLoaded atom pl' := by
    refine codeAtomLoaded_eq_of_singleReloc atom pl pl' rfl
      (relaxableAdrpAddAt_none_of_no_adrp atom (by decide))
      (relaxableGotPairAt_none_of_no_got atom (by decide))
      (relaxableTlsIePairAt_none_of_no_tls atom (by decide)) ?_
    intro pc off w0 wElf r hr
    obtain ⟨hmem, hoff⟩ := relocSiteAt_mem_and_off atom.relocs off r hr
    have hcases : r = { offset := 0x18, kind := .jump26, target := .sym "malloc" false, addend := 0 } ∨
        r = { offset := 0x3c, kind := .call26, target := .sym "posix_memalign" false, addend := 0 } := by
      have : r ∈ [{ offset := 0x18, kind := .jump26, target := .sym "malloc" false, addend := 0 },
                  { offset := 0x3c, kind := .call26, target := .sym "posix_memalign" false, addend := 0 }] := hmem
      simpa using this
    rcases hcases with rfl | rfl
    · subst hoff; simp [singleRelocRealizesWord, pl', maskDeadCallPl, LinkPlacement.resolveTarget,
        LinkPlacement.targetBase, LinkPlacement.isUndefWeakTarget]
    · subst hoff; simp [singleRelocRealizesWord, pl', maskDeadCallPl, LinkPlacement.resolveTarget,
        LinkPlacement.targetBase, LinkPlacement.isUndefWeakTarget]
  have hVen' : ctx ⊢ AtomVeneersLoaded atom pl' := by
    refine Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_relocs ?_)
    intro r hr _
    have hcases : r = { offset := 0x18, kind := .jump26, target := .sym "malloc" false, addend := 0 } ∨
        r = { offset := 0x3c, kind := .call26, target := .sym "posix_memalign" false, addend := 0 } := by
      have : r ∈ [{ offset := 0x18, kind := .jump26, target := .sym "malloc" false, addend := 0 },
                  { offset := 0x3c, kind := .call26, target := .sym "posix_memalign" false, addend := 0 }] := hr
      simpa using this
    rcases hcases with rfl | rfl
    · simp only [pl', maskDeadCallPl, List.any_cons, List.any_nil, Bool.or_false]
      simpa using hVen
    · simp [pl', maskDeadCallPl]
  have hL1 := arm64AtomBridge_abiLowerSoundTermTpidrWith onExit atom pl' ctx
    rustStdCallConvTable cc2_1 rdlAlloc_hints rdlAlloc_l1 envCtx
    mallocStack (fun _ => mallocStack) rfl (fun _ hl => hl)
    (hCodeEq ▸ hCode) hVen' rdlAlloc_cert1
    (fun _ _ => Nat.le_refl _)
    (fun desc calleeCc sig spec hmem hcc hsig hcall => by
      simp only [rdlAlloc_hints, List.mem_singleton] at hmem
      subst hmem
      have hccEq : calleeCc = cc1_1 := by
        simpa [rustStdCallConvTable] using hcc.symm
      subst hccEq
      have hsigEq : sig = CallSig.c 1 1 mallocStack .sysv := by
        simpa [callConvToCallSig?_cc1_1] using hsig.symm
      subst hsigEq
      refine ⟨rfl, ?_⟩
      have hres : pl'.resolveTarget (.sym "malloc" false) 0 = pl.symAddr "malloc" := by
        simp [pl', maskDeadCallPl, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
      rw [hres]
      exact hMalloc spec hcall)
  have hRef : FnRefinesTerm arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      rdlAlloc_l2 rdlAlloc_l1 :=
    checkRaise_sound_term arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      rdlAlloc_l1 rdlAlloc_l2 L2Hints.default (by simp [L2Hints.default, RodataCtxOk])
      (by intro _ _ h; simp [L2Hints.default, rawTableLookup] at h) rdlAlloc_cert2
  have hL2 := Arm64AbiLowerSoundTermTpidr.of_refines (fnHi := rdlAlloc_l2) (fnLo := rdlAlloc_l1)
    rfl (affine_elim ctx) hRef hL1.forget
  simpa [pl', maskDeadCallPl, rdlAlloc_hints] using hL2

/-- Lowering soundness for `__rdl_dealloc` delegating to `free` with symbolic `freeStack`. -/
theorem rdlDealloc_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (freeStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom pl)
    (hVen : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom.id 0x0 = none)
    (hFree : ∀ spec : V4CallSpec SepProp,
      envCtx.calls 0 (ccId_gpr 1 0) spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "free")
        (V4CallSpec.toCallSpec (CallSig.c 1 0 freeStack .sysv) spec)) :
    Arm64AbiLowerSoundTermTpidr onExit
      (pl.atomAddr rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom.id) ctx envCtx
      cc1_0 freeStack .sysv rdlDealloc_l2 := by
  let atom := rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom
  have hVen' : ctx ⊢ AtomVeneersLoaded atom pl := by
    refine Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_relocs ?_)
    intro r hr _
    have : r = { offset := 0x0, kind := .jump26, target := .sym "free" false, addend := 0 } := by
      have : r ∈ [{ offset := 0x0, kind := .jump26, target := .sym "free" false, addend := 0 }] := hr
      simpa using this
    subst this; exact hVen
  have hL1 := arm64AtomBridge_abiLowerSoundTermTpidrWith onExit atom pl ctx
    rustStdCallConvTable cc1_0 rdlDealloc_hints rdlDealloc_l1 envCtx
    freeStack (fun _ => freeStack) rfl (fun _ hl => hl) hCode hVen' rdlDealloc_cert1
    (fun _ _ => Nat.le_refl _)
    (fun desc calleeCc sig spec hmem hcc hsig hcall => by
      simp only [rdlDealloc_hints, List.mem_singleton] at hmem
      subst hmem
      have hccEq : calleeCc = cc1_0 := by simpa [rustStdCallConvTable] using hcc.symm
      subst hccEq
      have hsigEq : sig = CallSig.c 1 0 freeStack .sysv := by
        simpa [callConvToCallSig?_cc1_0] using hsig.symm
      subst hsigEq
      refine ⟨rfl, ?_⟩
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hFree spec hcall)
  have hRef : FnRefinesTerm arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      rdlDealloc_l2 rdlDealloc_l1 :=
    checkRaise_sound_term arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      rdlDealloc_l1 rdlDealloc_l2 L2Hints.default (by simp [L2Hints.default, RodataCtxOk])
      (by intro _ _ h; simp [L2Hints.default, rawTableLookup] at h) rdlDealloc_cert2
  simpa [rdlDealloc_hints] using Arm64AbiLowerSoundTermTpidr.of_refines
    (fnHi := rdlDealloc_l2) (fnLo := rdlDealloc_l1) rfl (affine_elim ctx) hRef hL1.forget

/-- Lowering soundness for `__rdl_realloc` (`align ≤ 16 ∧ align ≤ new_size` fast path)
    delegating via tail call to `realloc` with stack need `Nat.max 64 reallocStack`. -/
theorem rdlRealloc_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (reallocStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom pl)
    (hVen : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id 0x40 = none)
    (hRealloc : ∀ spec : V4CallSpec SepProp,
      envCtx.calls 0 (ccId_gpr 2 1) spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "realloc")
        (V4CallSpec.toCallSpec (CallSig.c 2 1 reallocStack .sysv) spec)) :
    Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id) ctx envCtx
      cc4_1 (Nat.max 64 reallocStack) .sysv rdlRealloc_l2 := by
  let atom := rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom
  have hVen' : ctx ⊢ AtomLiveVeneersLoaded atom rdlRealloc_hints pl := by
    refine Entails.trans (affine_elim ctx) (atomLiveVeneersLoaded_of_relocs ?_)
    intro r hr _ hlive
    rcases (by simpa [atom, rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom] using hr :
        r = { offset := 0x40, kind := .jump26, target := .sym "realloc" false, addend := 0 } ∨
        r = { offset := 0x60, kind := .call26, target := .sym "posix_memalign" false, addend := 0 } ∨
        r = { offset := 0x88, kind := .call26, target := .sym "memcpy" false, addend := 0 } ∨
        r = { offset := 0x90, kind := .call26, target := .sym "free" false, addend := 0 }) with
      rfl | rfl | rfl | rfl
    · exact hVen
    · exfalso; simp [isLiveAtomOffset, rdlRealloc_hints] at hlive
    · exfalso; simp [isLiveAtomOffset, rdlRealloc_hints] at hlive
    · exfalso; simp [isLiveAtomOffset, rdlRealloc_hints] at hlive
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWithTailBounds onExit atom pl ctx
    rustStdCallConvTable cc4_1 rdlRealloc_hints rdlRealloc_l1 envCtx
    (reallocStack - 64) (fun _ => reallocStack) rfl (fun _ hl => hl) (by decide)
    hCode hVen' rdlRealloc_cert1
    (fun d hd hle => by simp [rdlRealloc_hints] at hd; subst hd; simp [rdlRealloc_hints] at hle)
    (fun _ _ _ => by dsimp [rdlRealloc_hints]; omega)
    (fun desc calleeCc sig spec hmem hcc hsig hcall => by
      simp only [rdlRealloc_hints, List.mem_singleton] at hmem
      subst hmem
      have hccEq : calleeCc = cc2_1 := by simpa [rustStdCallConvTable] using hcc.symm
      subst hccEq
      have hsigEq : sig = CallSig.c 2 1 reallocStack .sysv := by
        simpa [callConvToCallSig?_cc2_1] using hsig.symm
      subst hsigEq
      refine ⟨rfl, ?_⟩
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hRealloc spec hcall)
  have hRef : FnRefinesTerm arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      rdlRealloc_l2 rdlRealloc_l1 :=
    checkRaise_sound_term arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      rdlRealloc_l1 rdlRealloc_l2 L2Hints.default (by simp [L2Hints.default, RodataCtxOk])
      (by intro _ _ h; simp [L2Hints.default, rawTableLookup] at h) rdlRealloc_cert2
  have hL2 := Arm64AbiLowerSoundTermNoTpidr.of_refines (fnHi := rdlRealloc_l2) (fnLo := rdlRealloc_l1)
    rfl (affine_elim ctx) hRef hL1.forget
  have hMax : rdlRealloc_hints.frameSize + (reallocStack - 64) = Nat.max 64 reallocStack := by
    dsimp [rdlRealloc_hints, Nat.max]; omega
  rwa [hMax] at hL2

/-- Lowering soundness for `OUTLINED_FUNCTION_72`. -/
theorem outlined72_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (hCode : ctx ⊢ CodeAtomLoaded oUTLINED_FUNCTION_72Atom pl)
    (hData : envCtx.symAddr 0 = pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_5AtomId) :
    Arm64AbiLowerSoundTermTpidr onExit
      (pl.atomAddr oUTLINED_FUNCTION_72Atom.id) ctx envCtx
      ccOutlined72 0 .sysv outlined72_l2 := by
  have hVen : ctx ⊢ AtomVeneersLoaded oUTLINED_FUNCTION_72Atom pl := by
    refine Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_relocs ?_)
    intro r hr hkind
    have : r ∈ [{ offset := 0x0, kind := .adrpHi21,
                  target := .atom lanon_1699e6c0cf99637dfdb5a66151c647f0_5AtomId 0, addend := 0 },
                { offset := 0x4, kind := .addLo12,
                  target := .atom lanon_1699e6c0cf99637dfdb5a66151c647f0_5AtomId 0, addend := 0 }] := hr
    rcases (by simpa using this : r = _ ∨ r = _) with rfl | rfl <;> simp at hkind
  have hL1 := arm64AtomBridge_abiLowerSoundTermTpidr onExit oUTLINED_FUNCTION_72Atom pl ctx
    rustStdCallConvTable ccOutlined72 outlined72_hints outlined72_l1 envCtx rfl (fun _ hl => hl)
    hCode hVen outlined72_cert1
    (fun _ _ _ _ h => by simp [outlined72_hints] at h)
    (fun desc hmem => by
      simp only [outlined72_hints, List.mem_singleton] at hmem
      subst hmem
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase,
        lanon_1699e6c0cf99637dfdb5a66151c647f0_5AtomId] using hData)
  have hRef : FnRefinesTerm arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      outlined72_l2 outlined72_l1 :=
    checkRaise_sound_term arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      outlined72_l1 outlined72_l2 L2Hints.default (by simp [L2Hints.default, RodataCtxOk])
      (by intro _ _ h; simp [L2Hints.default, rawTableLookup] at h) outlined72_cert2
  simpa [outlined72_hints] using Arm64AbiLowerSoundTermTpidr.of_refines
    (fnHi := outlined72_l2) (fnLo := outlined72_l1) rfl (affine_elim ctx) hRef hL1

end VerifiedLibraries.RustStd.AllocV4
end

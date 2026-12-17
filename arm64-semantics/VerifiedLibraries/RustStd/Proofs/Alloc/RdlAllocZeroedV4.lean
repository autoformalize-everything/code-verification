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
public import VerifiedLibraries.RustStd.Generated.Alloc.RdlAllocZeroedV4

/-!
# ProofLib V4 L1/L2 Certificates for `__rdl_alloc_zeroed` (`VerifiedLibraries.RustStd.Proofs.Alloc.RdlAllocZeroedV4`)

Isolated Cert 1 (`checkArm64Atom`) and Cert 2 (`checkRaise`) lowering certificates for
`rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtom`:
- Fast `calloc` tail-call path (`align ≤ size`, `deadOffsets := [0x3c]`),
- Slow `posix_memalign` + `memset` path (`size < align`, `deadOffsets := [0x24]`, 8-byte stack slot).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.AllocV4

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L2 ProofLib.Arm64.V4
open VerifiedLibraries.RustStd

abbrev rdlAllocZeroedAtom :=
  rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtom

private theorem rdlAllocZeroed_reloc_cases {r : RelocSite} (hr : r ∈ rdlAllocZeroedAtom.relocs) :
    r = { offset := 0x38, kind := .jump26, target := .sym "calloc" false, addend := 0 } ∨
    r = { offset := 0x54, kind := .call26, target := .sym "posix_memalign" false, addend := 0 } ∨
    r = { offset := 0x78, kind := .call26, target := .sym "memset" false, addend := 0 } := by
  have : r ∈ [
      { offset := 0x38, kind := .jump26, target := .sym "calloc" false, addend := 0 },
      { offset := 0x54, kind := .call26, target := .sym "posix_memalign" false, addend := 0 },
      { offset := 0x78, kind := .call26, target := .sym "memset" false, addend := 0 }] := hr
  simpa using this

@[expose] def rdlAllocZeroedSlow_chunks : List FrameChunk :=
  [.pad 8, .localAlloca 0 8, .saved, .saved, .saved, .saved]

/-- Lowering soundness for `__rdl_alloc_zeroed` on the `align ≤ 16 ∧ align ≤ size` fast path
    tail-calling `calloc` with stack need `Nat.max 48 callocStack`. -/
theorem rdlAllocZeroedFast_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (callocStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded rdlAllocZeroedAtom pl)
    (hVen : pl.veneerAt rdlAllocZeroedAtom.id 0x38 = none)
    (hCalloc : ∀ spec : V4CallSpec SepProp,
      envCtx.calls 0 (ccId_gpr 2 1) spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "calloc")
        (V4CallSpec.toCallSpec (CallSig.c 2 1 callocStack .sysv) spec)) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr rdlAllocZeroedAtom.id) ctx envCtx
      cc2_1 (Nat.max 48 callocStack) .sysv rdlAllocZeroedFast_l2 := by
  have hVen' : ctx ⊢ AtomLiveVeneersLoaded rdlAllocZeroedAtom rdlAllocZeroedFast_hints pl := by
    refine Entails.trans (affine_elim ctx) (atomLiveVeneersLoaded_of_relocs ?_)
    intro r hr _ hlive
    rcases rdlAllocZeroed_reloc_cases hr with rfl | rfl | rfl
    · exact hVen
    · exfalso; simp [isLiveAtomOffset, rdlAllocZeroedFast_hints] at hlive
    · exfalso; simp [isLiveAtomOffset, rdlAllocZeroedFast_hints] at hlive
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWithTailBounds onExit rdlAllocZeroedAtom pl ctx
    rustStdCallConvTable cc2_1 rdlAllocZeroedFast_hints rdlAllocZeroedFast_l1 envCtx
    (callocStack - 48) (fun _ => callocStack) rfl (fun _ hl => hl) (by decide)
    hCode hVen' rdlAllocZeroedFast_cert1
    (fun d hd hle => by
      simp [rdlAllocZeroedFast_hints] at hd; subst hd; simp [rdlAllocZeroedFast_hints] at hle)
    (fun _ _ _ => by dsimp [rdlAllocZeroedFast_hints]; omega)
    (fun desc calleeCc sig spec hmem hcc hsig hcall => by
      simp only [rdlAllocZeroedFast_hints, List.mem_singleton] at hmem
      subst hmem
      have hccEq : calleeCc = cc2_1 := by simpa [rustStdCallConvTable] using hcc.symm
      subst hccEq
      have hsigEq : sig = CallSig.c 2 1 callocStack .sysv := by
        simpa [callConvToCallSig?_cc2_1] using hsig.symm
      subst hsigEq
      refine ⟨rfl, ?_⟩
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hCalloc spec hcall)
  have hRef : FnRefinesTerm arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      rdlAllocZeroedFast_l2 rdlAllocZeroedFast_l1 :=
    checkRaise_sound_term arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      rdlAllocZeroedFast_l1 rdlAllocZeroedFast_l2 L2Hints.default (by simp [L2Hints.default, RodataCtxOk])
      (by intro _ _ h; simp [L2Hints.default, rawTableLookup] at h) rdlAllocZeroedFast_cert2
  have hL2 := Arm64AbiLowerSoundTermNoTpidr.of_refines (fnHi := rdlAllocZeroedFast_l2)
    (fnLo := rdlAllocZeroedFast_l1) rfl (affine_elim ctx) hRef hL1.forget
  have hMax : rdlAllocZeroedFast_hints.frameSize + (callocStack - 48) = Nat.max 48 callocStack := by
    dsimp [rdlAllocZeroedFast_hints, Nat.max]; omega
  rwa [hMax] at hL2

/-- Lowering soundness for `__rdl_alloc_zeroed` on the `posix_memalign` + `memset` path,
    exposing `FrameChunksAbLayout` (giving 8-byte alignment of the stack out-pointer slot `ab 0`). -/
theorem rdlAllocZeroedSlow_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (pmStackNeed memsetStackNeed : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded rdlAllocZeroedAtom pl)
    (hVenPm : pl.veneerAt rdlAllocZeroedAtom.id 0x54 = none)
    (hVenMs : pl.veneerAt rdlAllocZeroedAtom.id 0x78 = none)
    (hPm : ∀ spec : V4CallSpec SepProp,
      envCtx.calls 0 (ccId_gpr 3 1) spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "posix_memalign")
        (V4CallSpec.toCallSpec (CallSig.c 3 1 pmStackNeed .sysv) spec))
    (hMs : ∀ spec : V4CallSpec SepProp,
      envCtx.calls 1 (ccId_gpr 3 1) spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "memset")
        (V4CallSpec.toCallSpec (CallSig.c 3 1 memsetStackNeed .sysv) spec)) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr rdlAllocZeroedAtom.id) ctx envCtx
      cc2_1 (48 + Nat.max pmStackNeed memsetStackNeed) .sysv
      (FrameChunksAbLayout 48 rdlAllocZeroedSlow_chunks) rdlAllocZeroedSlow_l2 := by
  have hVen' : ctx ⊢ AtomLiveVeneersLoaded rdlAllocZeroedAtom rdlAllocZeroedSlow_hints pl := by
    refine Entails.trans (affine_elim ctx) (atomLiveVeneersLoaded_of_relocs ?_)
    intro r hr _ hlive
    rcases rdlAllocZeroed_reloc_cases hr with rfl | rfl | rfl
    · exfalso; simp [isLiveAtomOffset, rdlAllocZeroedSlow_hints] at hlive
    · exact hVenPm
    · exact hVenMs
  let calleeStack : Arm64AtomCalleeDesc → Nat := fun d =>
    if d.sym == 0 then pmStackNeed else memsetStackNeed
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit rdlAllocZeroedAtom pl ctx
    rustStdCallConvTable cc2_1 rdlAllocZeroedSlow_hints rdlAllocZeroedSlow_l1 envCtx
    (Nat.max pmStackNeed memsetStackNeed) calleeStack rfl (fun _ hl => hl) (by decide)
    hCode hVen' rdlAllocZeroedSlow_cert1
    (fun d hd => by
      simp only [rdlAllocZeroedSlow_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact Nat.le_max_left _ _
      · exact Nat.le_max_right _ _)
    (fun desc calleeCc sig spec hmem hcc hsig hcall => by
      simp only [rdlAllocZeroedSlow_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · have hccEq : calleeCc = cc3_1 := by simpa [rustStdCallConvTable] using hcc.symm
        subst hccEq
        have hsigEq : sig = CallSig.c 3 1 pmStackNeed .sysv := by
          simpa [calleeStack, callConvToCallSig?_cc3_1] using hsig.symm
        subst hsigEq
        refine ⟨rfl, ?_⟩
        simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hPm spec hcall
      · have hccEq : calleeCc = cc3_1 := by simpa [rustStdCallConvTable] using hcc.symm
        subst hccEq
        have hsigEq : sig = CallSig.c 3 1 memsetStackNeed .sysv := by
          simpa [calleeStack, callConvToCallSig?_cc3_1] using hsig.symm
        subst hsigEq
        refine ⟨rfl, ?_⟩
        simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hMs spec hcall)
    (hTailTop := Or.inr (Or.inr (fun d hd hle => by
      simp only [rdlAllocZeroedSlow_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> exact absurd hle (by decide))))
  have hRef : FnRefinesTerm arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      rdlAllocZeroedSlow_l2 rdlAllocZeroedSlow_l1 :=
    checkRaise_sound_term arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      rdlAllocZeroedSlow_l1 rdlAllocZeroedSlow_l2 L2Hints.default (by simp [L2Hints.default, RodataCtxOk])
      (by intro _ _ h; simp [L2Hints.default, rawTableLookup] at h) rdlAllocZeroedSlow_cert2
  have hL2 := Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnHi := rdlAllocZeroedSlow_l2)
    (fnLo := rdlAllocZeroedSlow_l1) rfl (affine_elim ctx) hRef hL1
  simpa [rdlAllocZeroedSlow_hints, rdlAllocZeroedSlow_chunks] using hL2

end VerifiedLibraries.RustStd.AllocV4
end

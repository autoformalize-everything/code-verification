/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Upper
public import VerifiedLibraries.RustStd.Proofs.CcTable
public import VerifiedLibraries.RustStd.Proofs.Rt.LangStartInit
public import VerifiedLibraries.RustStd.Proofs.Rt.LangStartCleanup
public import VerifiedLibraries.RustStd.Generated.Rt.LangStartV4
import ProofLib.Core.V4.L2.Raise
import VerifiedLibraries.RustStd.Generated.RustStdAtoms
/-! # Placement-Generic ProofLib V4 Lowering for `std::rt::lang_start_internal`

Assembles generated sharded Cert 1 and Cert 2 (`checkRaise`) from `Generated/Rt/LangStartV4` into
`langStart_lower_l2` with live-only veneer assumptions (`AtomLiveVeneersLoaded`),
static-ELF TLSDESC relaxation (`std::thread::current::id::ID`), indirect `blr x8` (`main`),
and symbolic `mainStack` / `cleanupBodyStack` stack bounds.
-/

set_option autoImplicit false

public section
namespace VerifiedLibraries.RustStd.RtV4
open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2 ProofLib.V4 ProofLib.V4.L2 ProofLib.Arm64.V4
open VerifiedLibraries.RustStd

@[expose] def langStartChunks : List FrameChunk :=
  [.localAlloca 0 160,
   .saved, .saved, .saved, .saved, .saved, .saved,
   .saved, .saved, .saved, .saved, .saved, .saved]


private theorem langStart_live_call_offset_mem (off : Nat)
    (hrel : off ∈ (langStartInternalAtom.relocs.filter
      (fun r => r.kind == .call26 || r.kind == .jump26)).map RelocSite.offset)
    (hlive : isLiveAtomOffset langStart_hints off) :
    off = 0x7c ∨ off = 0xb4 ∨ off = 0x248 ∨ off = 0x258 ∨ off = 0x290 ∨ off = 0x2d8 ∨
    off = 0x308 ∨ off = 0x318 ∨ off = 0x374 ∨ off = 0x560 ∨ off = 0x3a8 ∨ off = 0x3c0 := by
  have hmem : ∀ x ∈ (langStartInternalAtom.relocs.filter
      (fun r => r.kind == .call26 || r.kind == .jump26)).map RelocSite.offset,
      (langStart_hints.blocks.any fun b => !b.dead && decide (b.off ≤ x) && decide (x < b.off + b.insnsLen * 4)) = true →
      x ∈ [0x7c, 0xb4, 0x248, 0x258, 0x290, 0x2d8, 0x308, 0x318, 0x374, 0x560, 0x3a8, 0x3c0] := by
    decide +kernel
  have hany : (langStart_hints.blocks.any fun b =>
      !b.dead && decide (b.off ≤ off) && decide (off < b.off + b.insnsLen * 4)) = true := by
    rcases hlive with ⟨b, hb, hd, hle, hlt⟩
    refine List.any_eq_true.mpr ⟨b, hb, ?_⟩
    simp [hd, hle, hlt]
  have hin := hmem off hrel hany
  simpa using hin

private theorem langStart_liveVeneers (pl : LinkPlacement)
    (hven_7c : pl.veneerAt langStartInternalAtom.id 0x7c = none)
    (hven_b4 : pl.veneerAt langStartInternalAtom.id 0xb4 = none)
    (hven_248 : pl.veneerAt langStartInternalAtom.id 0x248 = none)
    (hven_258 : pl.veneerAt langStartInternalAtom.id 0x258 = none)
    (hven_290 : pl.veneerAt langStartInternalAtom.id 0x290 = none)
    (hven_2d8 : pl.veneerAt langStartInternalAtom.id 0x2d8 = none)
    (hven_308 : pl.veneerAt langStartInternalAtom.id 0x308 = none)
    (hven_318 : pl.veneerAt langStartInternalAtom.id 0x318 = none)
    (hven_374 : pl.veneerAt langStartInternalAtom.id 0x374 = none)
    (hven_560 : pl.veneerAt langStartInternalAtom.id 0x560 = none)
    (hven_3a8 : pl.veneerAt langStartInternalAtom.id 0x3a8 = none)
    (hven_3c0 : pl.veneerAt langStartInternalAtom.id 0x3c0 = none) :
    emp ⊢ AtomLiveVeneersLoaded langStartInternalAtom langStart_hints pl := by
  refine atomLiveVeneersLoaded_of_relocs fun r hr hkind hlive => ?_
  have hfilt : r.offset ∈ (langStartInternalAtom.relocs.filter
      (fun r => r.kind == .call26 || r.kind == .jump26)).map RelocSite.offset := by
    refine List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, ?_⟩, rfl⟩
    rcases hkind with h | h <;> simp [h]
  rcases langStart_live_call_offset_mem r.offset hfilt hlive with
    h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> assumption

private def langStartCalleeStack (cleanupBodyStack : Nat) (d : Arm64AtomCalleeDesc) : Nat :=
  match d.sym with
  | 6 => 96 + cleanupBodyStack
  | _ => d.stackNeed

/-- Placement-generic ProofLib V4 lowering of `langStartInternalAtom` to `langStart_l2` with
    symbolic `mainStack` (`blr x8`) and `cleanupBodyStack` (`Once::call`). -/
theorem langStart_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (mainStack cleanupBodyStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded langStartInternalAtom pl)
    (hven_7c : pl.veneerAt langStartInternalAtom.id 0x7c = none)
    (hven_b4 : pl.veneerAt langStartInternalAtom.id 0xb4 = none)
    (hven_248 : pl.veneerAt langStartInternalAtom.id 0x248 = none)
    (hven_258 : pl.veneerAt langStartInternalAtom.id 0x258 = none)
    (hven_290 : pl.veneerAt langStartInternalAtom.id 0x290 = none)
    (hven_2d8 : pl.veneerAt langStartInternalAtom.id 0x2d8 = none)
    (hven_308 : pl.veneerAt langStartInternalAtom.id 0x308 = none)
    (hven_318 : pl.veneerAt langStartInternalAtom.id 0x318 = none)
    (hven_374 : pl.veneerAt langStartInternalAtom.id 0x374 = none)
    (hven_560 : pl.veneerAt langStartInternalAtom.id 0x560 = none)
    (hven_3a8 : pl.veneerAt langStartInternalAtom.id 0x3a8 = none)
    (hven_3c0 : pl.veneerAt langStartInternalAtom.id 0x3c0 = none)
    (hSym10 : envCtx.symAddr 10 = currentThreadIdTlsOff pl)
    (hSym11 : envCtx.symAddr 11 = unixGlobalsAddr pl)
    (hSym12 : envCtx.symAddr 12 = pl.atomAddr signalHandlerAtomId)
    (hSym13 : envCtx.symAddr 13 = cleanupGlobalAddr pl)
    (hSym14 : envCtx.symAddr 14 = cleanupVtableAddr pl)
    (hSym15 : envCtx.symAddr 15 = pl.atomAddr cleanupPanicLocAtomId)
    (hCall0 : ∀ spec : V4CallSpec SepProp, envCtx.calls 0 (ccId_gpr 3 1) spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "__aarch64_cas8_relax")
        (V4CallSpec.toCallSpec (CallSig.c 3 1 0 .sysv) spec))
    (hCall1 : ∀ spec : V4CallSpec SepProp, envCtx.calls 1 (ccId_gpr 3 1) spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "poll")
        (V4CallSpec.toCallSpec (CallSig.c 3 1 64 .sysv) spec))
    (hCall2 : ∀ spec : V4CallSpec SepProp, envCtx.calls 2 (ccId_gpr 2 1) spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "signal")
        (V4CallSpec.toCallSpec (CallSig.c 2 1 544 .sysv) spec))
    (hCall3 : ∀ spec : V4CallSpec SepProp, envCtx.calls 3 (ccId_gpr 1 1) spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "sysconf")
        (V4CallSpec.toCallSpec (CallSig.c 1 1 400 .sysv) spec))
    (hCall4 : ∀ spec : V4CallSpec SepProp, envCtx.calls 4 (ccId_gpr 3 1) spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "sigaction")
        (V4CallSpec.toCallSpec (CallSig.c 3 1 224 .sysv) spec))
    (hCall5 : ∀ spec : V4CallSpec SepProp, envCtx.calls 5 (ccId_gpr 1 1) spec →
      ctx ⊢ FnSpecAt onExit (pl.atomAddr makeHandlerAtom.id)
        (V4CallSpec.toCallSpec (CallSig.c 1 1 208 .sysv) spec))
    (hCall6 : ∀ spec : V4CallSpec SepProp, envCtx.calls 6 (ccId_gpr 5 0) spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr onceCallSym)
        (V4CallSpec.toCallSpec (CallSig.c 5 0 (96 + cleanupBodyStack) .sysv) spec))
    (hCall7 : ∀ spec : V4CallSpec SepProp, envCtx.calls 7 (ccId_gpr 0 1) spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "__errno_location")
        (V4CallSpec.toCallSpec (CallSig.c 0 1 0 .sysv) spec))
    (hCall8 : ∀ spec : V4CallSpec SepProp, envCtx.calls 8 (ccId_gpr 3 1) spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "__aarch64_cas8_acq")
        (V4CallSpec.toCallSpec (CallSig.c 3 1 0 .sysv) spec))
    (hCallInd : ∀ (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      envCtx.callsInd fnPtr (ccId_gpr 1 1) spec →
      ctx ⊢ FnSpecAt onExit fnPtr
        (V4CallSpec.toCallSpec (CallSig.c 1 1 mainStack .sysv) spec)) :
    Arm64AbiLowerSoundTermTpidrWithMin onExit (pl.atomAddr langStartInternalAtom.id) ctx envCtx
      cc5_1 (256 + Nat.max 544 (Nat.max mainStack (96 + cleanupBodyStack))) .sysv
      (FrameChunksAbLayoutMin (256 + Nat.max 544 (Nat.max mainStack (96 + cleanupBodyStack))) 256 langStartChunks)
      langStart_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded langStartInternalAtom langStart_hints pl :=
    Entails.trans (affine_elim ctx)
      (langStart_liveVeneers pl hven_7c hven_b4 hven_248 hven_258 hven_290 hven_2d8
        hven_308 hven_318 hven_374 hven_560 hven_3a8 hven_3c0)
  have hLowerL1 := arm64AtomBridge_abiLowerSoundTermTpidrWith_minSp_liveVeneers
    onExit langStartInternalAtom pl ctx rustStdCallConvTable cc5_1
    langStart_hints langStart_l1 envCtx
    (Nat.max 544 (Nat.max mainStack (96 + cleanupBodyStack)))
    (langStartCalleeStack cleanupBodyStack)
    rfl (by intro l hl; exact hl) hCode hVen langStart_cert1
    (by
      intro d hd
      simp only [langStart_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [langStartCalleeStack] <;>
        change _ ≤ max 544 (max mainStack (96 + cleanupBodyStack)) <;> omega)
    (by
      intro d calleeCc sig spec hd hcc hsig hcall
      simp only [langStart_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have hcc' : some cc3_1 = some calleeCc := hcc
        injection hcc' with hcc'; subst hcc'
        simp only [langStartCalleeStack, callConvToCallSig?_cc3_1] at hsig
        injection hsig with hsig; subst hsig
        exact ⟨rfl, by simpa [LinkPlacement.resolveTarget] using hCall0 spec hcall⟩
      · have hcc' : some cc3_1 = some calleeCc := hcc
        injection hcc' with hcc'; subst hcc'
        simp only [langStartCalleeStack, callConvToCallSig?_cc3_1] at hsig
        injection hsig with hsig; subst hsig
        exact ⟨rfl, by simpa [LinkPlacement.resolveTarget] using hCall1 spec hcall⟩
      · have hcc' : some cc2_1 = some calleeCc := hcc
        injection hcc' with hcc'; subst hcc'
        simp only [langStartCalleeStack, callConvToCallSig?_cc2_1] at hsig
        injection hsig with hsig; subst hsig
        exact ⟨rfl, by simpa [LinkPlacement.resolveTarget] using hCall2 spec hcall⟩
      · have hcc' : some cc1_1 = some calleeCc := hcc
        injection hcc' with hcc'; subst hcc'
        simp only [langStartCalleeStack, callConvToCallSig?_cc1_1] at hsig
        injection hsig with hsig; subst hsig
        exact ⟨rfl, by simpa [LinkPlacement.resolveTarget] using hCall3 spec hcall⟩
      · have hcc' : some cc3_1 = some calleeCc := hcc
        injection hcc' with hcc'; subst hcc'
        simp only [langStartCalleeStack, callConvToCallSig?_cc3_1] at hsig
        injection hsig with hsig; subst hsig
        exact ⟨rfl, by simpa [LinkPlacement.resolveTarget] using hCall4 spec hcall⟩
      · have hcc' : some cc1_1 = some calleeCc := hcc
        injection hcc' with hcc'; subst hcc'
        simp only [langStartCalleeStack, callConvToCallSig?_cc1_1] at hsig
        injection hsig with hsig; subst hsig
        exact ⟨rfl, by
          simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero]
          have h0 : pl.atomAddr { unit := "std", idx := 62 } + BitVec.ofInt 64 0 =
              pl.atomAddr makeHandlerAtom.id := BitVec.add_zero _
          rw [h0]; exact hCall5 spec hcall⟩
      · have hcc' : some cc5_0 = some calleeCc := hcc
        injection hcc' with hcc'; subst hcc'
        simp only [langStartCalleeStack, callConvToCallSig?_cc5_0] at hsig
        injection hsig with hsig; subst hsig
        exact ⟨rfl, by simpa [LinkPlacement.resolveTarget, onceCallSym] using hCall6 spec hcall⟩
      · have hcc' : some cc0_1 = some calleeCc := hcc
        injection hcc' with hcc'; subst hcc'
        simp only [langStartCalleeStack, callConvToCallSig?_cc0_1] at hsig
        injection hsig with hsig; subst hsig
        exact ⟨rfl, by simpa [LinkPlacement.resolveTarget] using hCall7 spec hcall⟩
      · have hcc' : some cc3_1 = some calleeCc := hcc
        injection hcc' with hcc'; subst hcc'
        simp only [langStartCalleeStack, callConvToCallSig?_cc3_1] at hsig
        injection hsig with hsig; subst hsig
        exact ⟨rfl, by simpa [LinkPlacement.resolveTarget] using hCall8 spec hcall⟩)
    (by
      intro d hd
      simp only [langStart_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero, hSym11]; rfl
      · simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero, hSym11]; rfl
      · simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero, hSym11]; rfl
      · simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero, hSym11]; rfl
      · simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero, hSym11]; rfl
      · simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero, hSym11]; rfl
      · simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero, hSym11]; rfl
      · simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero, hSym12]; rfl
      · simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero, hSym13]; rfl
      · simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero, hSym14]; rfl
      · simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero, hSym15]; rfl)
    (indCalleeStack := fun _ => mainStack)
    (hIndStackLe := by
      intro d hd
      simp only [langStart_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl
      change mainStack ≤ max 544 (max mainStack (96 + cleanupBodyStack)); omega)
    (hCallsInd := by
      intro d calleeCc sig fnPtr spec hd hcc hsig hcall
      simp only [langStart_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl
      have hcc' : some cc1_1 = some calleeCc := hcc
      injection hcc' with hcc'; subst hcc'
      simp only [callConvToCallSig?_cc1_1] at hsig; injection hsig with hsig; subst hsig
      exact hCallInd fnPtr spec hcall)
    (hGotPairs := by intro _ h; cases h)
    (hTlsDescRefs := by
      intro d hd
      simp only [langStart_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl
      simpa [LinkPlacement.resolveTarget, currentThreadIdTlsOff, currentThreadIdSym] using hSym10)
  have hPersCtx : arm64V4Arch.logic.Persistent ctx := ‹SepPersistent ctx›
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx hPersCtx langStart_l2 langStart_l1 :=
    checkRaise_sound_term arm64V4Arch .erased ctx hPersCtx
      langStart_l1 langStart_l2 L2Hints.default
      (by intro _ _ h; cases h) (by intro _ _ h; cases h) langStart_cert2
  exact Arm64AbiLowerSoundTermTpidrWithMin.of_refines
    (fnHi := langStart_l2) (fnLo := langStart_l1) (hPers := hPersCtx)
    rfl Entails.rfl hRef hLowerL1

end VerifiedLibraries.RustStd.RtV4
end

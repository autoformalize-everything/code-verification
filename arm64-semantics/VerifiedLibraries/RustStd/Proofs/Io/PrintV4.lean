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
public import VerifiedLibraries.RustStd.Generated.Io.PrintV4

/-!
# V4 L1/L2 Lowering Certificates for `std::io::stdio::_print` (`Io.PrintV4`)

Exports kernel-verified L2 IR (`stdio_print_ready_l2`, `stdio_print_first_l2`) and
placement-generic lowering soundness (`stdio_print_ready_lower_l2`, `stdio_print_first_lower_l2`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Io.PrintV4

open Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L2 ProofLib.Arm64.V4
open VerifiedLibraries.RustStd

private theorem ctx_entails_emp (P : SepProp) : P ⊢ emp := by
  have h := sepConj_elim_right P emp
  rwa [sepConj_emp] at h

/-! ## 1. `stdio::_print` (`ready` path: `0x78` initialize marked dead) -/

@[expose] def stdioPrintChunks : List FrameChunk :=
  [FrameChunk.localAlloca 0 64] ++ List.replicate 4 FrameChunk.saved

private theorem stdio_print_ready_live_reloc_offs :
    ∀ r ∈ rNvNtNtCsiKaSbYLw9fL_3std2io5stdio6_printAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) →
      isLiveAtomOffset stdio_print_ready_hints r.offset →
      r.offset = 0x28 ∨ r.offset = 0x60 := by
  dsimp only [isLiveAtomOffset]; decide

theorem stdio_print_ready_lower_l2
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx) (maxCalleeStack capStack wfStack : Nat)
    (hCapLe : capStack ≤ maxCalleeStack) (hWfLe : wfStack ≤ maxCalleeStack)
    (hCode : ctx ⊢ CodeAtomLoaded rNvNtNtCsiKaSbYLw9fL_3std2io5stdio6_printAtom pl)
    (hven_cap : pl.veneerAt rNvNtNtCsiKaSbYLw9fL_3std2io5stdio6_printAtom.id 0x28 = none)
    (hven_wf : pl.veneerAt rNvNtNtCsiKaSbYLw9fL_3std2io5stdio6_printAtom.id 0x60 = none)
    (hCallCap : ∀ spec, envCtx.calls 0 (ccId_gpr 2 1) spec →
      pl.isUndefWeakTarget (.atom rNvNtNtCsiKaSbYLw9fL_3std2io5stdio31print_to_buffer_if_capture_usedAtomId 0) = false ∧
      (ctx ⊢ FnSpecAt onExit
        (pl.atomAddr rNvNtNtCsiKaSbYLw9fL_3std2io5stdio31print_to_buffer_if_capture_usedAtomId)
        (V4CallSpec.toCallSpec (CallSig.c 2 1 capStack .sysv) spec)))
    (hCallWf : ∀ spec, envCtx.calls 1 (ccId_gpr 3 1) spec →
      pl.isUndefWeakTarget (.sym "_RNvXsf_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StdoutNtB7_5Write9write_fmt" false) = false ∧
      (ctx ⊢ FnSpecAt onExit
        (pl.symAddr "_RNvXsf_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StdoutNtB7_5Write9write_fmt")
        (V4CallSpec.toCallSpec (CallSig.c 3 1 wfStack .sysv) spec)))
    (hSym3 : envCtx.symAddr 3 = pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_377AtomId)
    (hSym4 : envCtx.symAddr 4 = pl.atomAddr rNvNtNtCsiKaSbYLw9fL_3std2io5stdio6STDOUTAtomId) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit
      (pl.atomAddr rNvNtNtCsiKaSbYLw9fL_3std2io5stdio6_printAtom.id)
      ctx envCtx cc2_0 (96 + maxCalleeStack) .sysv
      (FrameChunksAbLayout 96 stdioPrintChunks) stdio_print_ready_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded rNvNtNtCsiKaSbYLw9fL_3std2io5stdio6_printAtom
      stdio_print_ready_hints pl :=
    Entails.trans (ctx_entails_emp ctx) (atomLiveVeneersLoaded_of_relocs (by
      intro r hr hkind hlive
      rcases stdio_print_ready_live_reloc_offs r hr hkind hlive with h | h <;> rw [h]
      · exact hven_cap
      · exact hven_wf))
  let calleeStack : Arm64AtomCalleeDesc → Nat := fun d => if d.sym == 0 then capStack else wfStack
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit
    rNvNtNtCsiKaSbYLw9fL_3std2io5stdio6_printAtom pl ctx
    rustStdCallConvTable cc2_0 stdio_print_ready_hints stdio_print_ready_l1 envCtx
    maxCalleeStack calleeStack rfl (by intro l hl; exact hl) (by decide) hCode hVen stdio_print_ready_cert1
    (by
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact hCapLe
      · rcases List.mem_cons.mp hd with rfl | hd
        · exact hWfLe
        · cases hd)
    (by
      intro d calleeCc sig spec hd hcc hsig hcall
      rcases List.mem_cons.mp hd with rfl | hd
      · have hcc' : calleeCc = cc2_1 := Option.some.inj hcc.symm
        subst hcc'
        have hsig' : sig = CallSig.c 2 1 capStack .sysv := Option.some.inj hsig.symm
        subst hsig'
        dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]; rw [show BitVec.ofInt 64 0 = 0#64 from rfl]; simp only [BitVec.add_zero]; exact hCallCap spec hcall
      · rcases List.mem_cons.mp hd with rfl | hd
        · have hcc' : calleeCc = cc3_1 := Option.some.inj hcc.symm
          subst hcc'
          have hsig' : sig = CallSig.c 3 1 wfStack .sysv := Option.some.inj hsig.symm
          subst hsig'
          dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]; rw [show BitVec.ofInt 64 0 = 0#64 from rfl]; simp only [BitVec.add_zero]; exact hCallWf spec hcall
        · cases hd)
    (by
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · dsimp only [LinkPlacement.resolveTarget]
        change envCtx.symAddr 3 + 0#64 = pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_377AtomId + 0#64 + 0#64
        rw [hSym3]; simp only [BitVec.add_zero]
      · rcases List.mem_cons.mp hd with rfl | hd
        · dsimp only [LinkPlacement.resolveTarget]
          change envCtx.symAddr 4 + 56#64 = pl.atomAddr rNvNtNtCsiKaSbYLw9fL_3std2io5stdio6STDOUTAtomId + 0#64 + 56#64
          rw [hSym4, BitVec.add_zero]
        · rcases List.mem_cons.mp hd with rfl | hd
          · dsimp only [LinkPlacement.resolveTarget]
            change envCtx.symAddr 4 + 0#64 = pl.atomAddr rNvNtNtCsiKaSbYLw9fL_3std2io5stdio6STDOUTAtomId + 0#64 + 0#64
            rw [hSym4]; simp only [BitVec.add_zero]
          · cases hd)
  have hL1' : Arm64AbiLowerSoundTermNoTpidrWith onExit
      (pl.atomAddr rNvNtNtCsiKaSbYLw9fL_3std2io5stdio6_printAtom.id)
      ctx envCtx cc2_0 (96 + maxCalleeStack) .sysv
      (FrameChunksAbLayout 96 stdioPrintChunks) stdio_print_ready_l1 := hL1
  have hRef : FnRefinesTerm arm64V4Arch .erased emp
      (AtomSep.IPM.instIsPersistentEmp (L := arm64V4Arch.logic)).persistent
      stdio_print_ready_l2 stdio_print_ready_l1 :=
    checkRaise_sound_term arm64V4Arch .erased emp
      (AtomSep.IPM.instIsPersistentEmp (L := arm64V4Arch.logic)).persistent
      stdio_print_ready_l1 stdio_print_ready_l2 L2Hints.default
      (by intro _ _ h; cases h) (by intro _ _ h; cases h) stdio_print_ready_cert2
  exact Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnLo := stdio_print_ready_l1) rfl
    (ctx_entails_emp ctx) hRef hL1'

/-! ## 2. `stdio::_print` (`first` path: `0x78` initialize live) -/

private theorem stdio_print_first_live_reloc_offs :
    ∀ r ∈ rNvNtNtCsiKaSbYLw9fL_3std2io5stdio6_printAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) →
      isLiveAtomOffset stdio_print_first_hints r.offset →
      r.offset = 0x28 ∨ r.offset = 0x60 ∨ r.offset = 0x78 := by
  dsimp only [isLiveAtomOffset]; decide

theorem stdio_print_first_lower_l2
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx) (maxCalleeStack capStack wfStack initStack : Nat)
    (hCapLe : capStack ≤ maxCalleeStack) (hWfLe : wfStack ≤ maxCalleeStack)
    (hInitLe : initStack ≤ maxCalleeStack)
    (hCode : ctx ⊢ CodeAtomLoaded rNvNtNtCsiKaSbYLw9fL_3std2io5stdio6_printAtom pl)
    (hven_cap : pl.veneerAt rNvNtNtCsiKaSbYLw9fL_3std2io5stdio6_printAtom.id 0x28 = none)
    (hven_wf : pl.veneerAt rNvNtNtCsiKaSbYLw9fL_3std2io5stdio6_printAtom.id 0x60 = none)
    (hven_init : pl.veneerAt rNvNtNtCsiKaSbYLw9fL_3std2io5stdio6_printAtom.id 0x78 = none)
    (hCallCap : ∀ spec, envCtx.calls 0 (ccId_gpr 2 1) spec →
      pl.isUndefWeakTarget (.atom rNvNtNtCsiKaSbYLw9fL_3std2io5stdio31print_to_buffer_if_capture_usedAtomId 0) = false ∧
      (ctx ⊢ FnSpecAt onExit
        (pl.atomAddr rNvNtNtCsiKaSbYLw9fL_3std2io5stdio31print_to_buffer_if_capture_usedAtomId)
        (V4CallSpec.toCallSpec (CallSig.c 2 1 capStack .sysv) spec)))
    (hCallWf : ∀ spec, envCtx.calls 1 (ccId_gpr 3 1) spec →
      pl.isUndefWeakTarget (.sym "_RNvXsf_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StdoutNtB7_5Write9write_fmt" false) = false ∧
      (ctx ⊢ FnSpecAt onExit
        (pl.symAddr "_RNvXsf_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StdoutNtB7_5Write9write_fmt")
        (V4CallSpec.toCallSpec (CallSig.c 3 1 wfStack .sysv) spec)))
    (hCallInit : ∀ spec, envCtx.calls 2 (ccId_gpr 0 0) spec →
      pl.isUndefWeakTarget (.atom rINvMNtNtCsiKaSbYLw9fL_3std4sync9once_lockINtB3_8OnceLockINtNtB5_14reentrant_lock13ReentrantLockINtNtCs2kXltWtc1W_4core4cell7RefCellINtNtNtNtB7_2io8buffered10linewriter10LineWriterNtNtB2d_5stdio9StdoutRawEEEE10initializeNCINvB2_11get_or_initNCNvB2U_6stdout0E0zEB7AtomId 0) = false ∧
      (ctx ⊢ FnSpecAt onExit
        (pl.atomAddr rINvMNtNtCsiKaSbYLw9fL_3std4sync9once_lockINtB3_8OnceLockINtNtB5_14reentrant_lock13ReentrantLockINtNtCs2kXltWtc1W_4core4cell7RefCellINtNtNtNtB7_2io8buffered10linewriter10LineWriterNtNtB2d_5stdio9StdoutRawEEEE10initializeNCINvB2_11get_or_initNCNvB2U_6stdout0E0zEB7AtomId)
        (V4CallSpec.toCallSpec (CallSig.c 0 0 initStack .sysv) spec)))
    (hSym3 : envCtx.symAddr 3 = pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_377AtomId)
    (hSym4 : envCtx.symAddr 4 = pl.atomAddr rNvNtNtCsiKaSbYLw9fL_3std2io5stdio6STDOUTAtomId) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit
      (pl.atomAddr rNvNtNtCsiKaSbYLw9fL_3std2io5stdio6_printAtom.id)
      ctx envCtx cc2_0 (96 + maxCalleeStack) .sysv
      (FrameChunksAbLayout 96 stdioPrintChunks) stdio_print_first_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded rNvNtNtCsiKaSbYLw9fL_3std2io5stdio6_printAtom
      stdio_print_first_hints pl :=
    Entails.trans (ctx_entails_emp ctx) (atomLiveVeneersLoaded_of_relocs (by
      intro r hr hkind hlive
      rcases stdio_print_first_live_reloc_offs r hr hkind hlive with h | h | h <;> rw [h]
      · exact hven_cap
      · exact hven_wf
      · exact hven_init))
  let calleeStack : Arm64AtomCalleeDesc → Nat := fun d =>
    if d.sym == 0 then capStack else if d.sym == 1 then wfStack else initStack
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit
    rNvNtNtCsiKaSbYLw9fL_3std2io5stdio6_printAtom pl ctx
    rustStdCallConvTable cc2_0 stdio_print_first_hints stdio_print_first_l1 envCtx
    maxCalleeStack calleeStack rfl (by intro l hl; exact hl) (by decide) hCode hVen stdio_print_first_cert1
    (by
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact hCapLe
      · rcases List.mem_cons.mp hd with rfl | hd
        · exact hWfLe
        · rcases List.mem_cons.mp hd with rfl | hd
          · exact hInitLe
          · cases hd)
    (by
      intro d calleeCc sig spec hd hcc hsig hcall
      rcases List.mem_cons.mp hd with rfl | hd
      · have hcc' : calleeCc = cc2_1 := Option.some.inj hcc.symm
        subst hcc'
        have hsig' : sig = CallSig.c 2 1 capStack .sysv := Option.some.inj hsig.symm
        subst hsig'
        dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]; rw [show BitVec.ofInt 64 0 = 0#64 from rfl]; simp only [BitVec.add_zero]; exact hCallCap spec hcall
      · rcases List.mem_cons.mp hd with rfl | hd
        · have hcc' : calleeCc = cc3_1 := Option.some.inj hcc.symm
          subst hcc'
          have hsig' : sig = CallSig.c 3 1 wfStack .sysv := Option.some.inj hsig.symm
          subst hsig'
          dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]; rw [show BitVec.ofInt 64 0 = 0#64 from rfl]; simp only [BitVec.add_zero]; exact hCallWf spec hcall
        · rcases List.mem_cons.mp hd with rfl | hd
          · have hcc' : calleeCc = cc0_0 := Option.some.inj hcc.symm
            subst hcc'
            have hsig' : sig = CallSig.c 0 0 initStack .sysv := Option.some.inj hsig.symm
            subst hsig'
            dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]; rw [show BitVec.ofInt 64 0 = 0#64 from rfl]; simp only [BitVec.add_zero]; exact hCallInit spec hcall
          · cases hd)
    (by
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · dsimp only [LinkPlacement.resolveTarget]
        change envCtx.symAddr 3 + 0#64 = pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_377AtomId + 0#64 + 0#64
        rw [hSym3]; simp only [BitVec.add_zero]
      · rcases List.mem_cons.mp hd with rfl | hd
        · dsimp only [LinkPlacement.resolveTarget]
          change envCtx.symAddr 4 + 56#64 = pl.atomAddr rNvNtNtCsiKaSbYLw9fL_3std2io5stdio6STDOUTAtomId + 0#64 + 56#64
          rw [hSym4, BitVec.add_zero]
        · rcases List.mem_cons.mp hd with rfl | hd
          · dsimp only [LinkPlacement.resolveTarget]
            change envCtx.symAddr 4 + 0#64 = pl.atomAddr rNvNtNtCsiKaSbYLw9fL_3std2io5stdio6STDOUTAtomId + 0#64 + 0#64
            rw [hSym4]; simp only [BitVec.add_zero]
          · cases hd)
  have hL1' : Arm64AbiLowerSoundTermNoTpidrWith onExit
      (pl.atomAddr rNvNtNtCsiKaSbYLw9fL_3std2io5stdio6_printAtom.id)
      ctx envCtx cc2_0 (96 + maxCalleeStack) .sysv
      (FrameChunksAbLayout 96 stdioPrintChunks) stdio_print_first_l1 := hL1
  have hRef : FnRefinesTerm arm64V4Arch .erased emp
      (AtomSep.IPM.instIsPersistentEmp (L := arm64V4Arch.logic)).persistent
      stdio_print_first_l2 stdio_print_first_l1 :=
    checkRaise_sound_term arm64V4Arch .erased emp
      (AtomSep.IPM.instIsPersistentEmp (L := arm64V4Arch.logic)).persistent
      stdio_print_first_l1 stdio_print_first_l2 L2Hints.default
      (by intro _ _ h; cases h) (by intro _ _ h; cases h) stdio_print_first_cert2
  exact Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnLo := stdio_print_first_l1) rfl
    (ctx_entails_emp ctx) hRef hL1'

end VerifiedLibraries.RustStd.Io.PrintV4

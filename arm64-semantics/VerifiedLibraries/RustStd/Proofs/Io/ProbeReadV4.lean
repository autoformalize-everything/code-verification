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
public import VerifiedLibraries.RustStd.Generated.Io.ProbeReadV4

/-!
# V4 L1/L2 Lowering Certificates for `small_probe_read::<Stdin>` (`Io.ProbeReadV4`)

Exports kernel-verified L2 IR (`small_probe_read_eof_l2`, `small_probe_read_l2`) and
placement-generic lowering soundness (`small_probe_read_eof_lower_l2`, `small_probe_read_lower_l2`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Io.ProbeReadV4

open Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L2 ProofLib.Arm64.V4
open VerifiedLibraries.RustStd

private theorem ctx_entails_emp (P : SepProp) : P ⊢ emp := by
  have h := sepConj_elim_right P emp
  rwa [sepConj_emp] at h

@[expose] def smallProbeReadChunks : List FrameChunk :=
  [FrameChunk.localAlloca 0 32, FrameChunk.pad 16] ++ List.replicate 12 FrameChunk.saved

/-! ## 1. EOF path (`0x68`, `0x140` marked dead; sole live callee `read` at `0x38`) -/

private theorem small_probe_read_eof_live_reloc_offs :
    ∀ r ∈ rINvNvNtCsiKaSbYLw9fL_3std2io19default_read_to_end16small_probe_readNtNtNtNtB6_3sys5stdio4unix5StdinEB6Atom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) →
      isLiveAtomOffset small_probe_read_eof_hints r.offset →
      r.offset = 0x38 := by
  dsimp only [isLiveAtomOffset]; decide

theorem small_probe_read_eof_lower_l2
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx) (readStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded
      rINvNvNtCsiKaSbYLw9fL_3std2io19default_read_to_end16small_probe_readNtNtNtNtB6_3sys5stdio4unix5StdinEB6Atom pl)
    (hven_read : pl.veneerAt
      rINvNvNtCsiKaSbYLw9fL_3std2io19default_read_to_end16small_probe_readNtNtNtNtB6_3sys5stdio4unix5StdinEB6Atom.id
      0x38 = none)
    (hCallRead : ∀ spec, envCtx.calls 0 (ccId_gpr 3 1) spec →
      pl.isUndefWeakTarget (.sym "read" false) = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.symAddr "read")
        (V4CallSpec.toCallSpec (CallSig.c 3 1 readStack .sysv) spec))) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit
      (pl.atomAddr rINvNvNtCsiKaSbYLw9fL_3std2io19default_read_to_end16small_probe_readNtNtNtNtB6_3sys5stdio4unix5StdinEB6Atom.id)
      ctx envCtx cc1_2 (144 + readStack) .sysv
      (FrameChunksAbLayout 144 smallProbeReadChunks) small_probe_read_eof_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded
      rINvNvNtCsiKaSbYLw9fL_3std2io19default_read_to_end16small_probe_readNtNtNtNtB6_3sys5stdio4unix5StdinEB6Atom
      small_probe_read_eof_hints pl :=
    Entails.trans (ctx_entails_emp ctx) (atomLiveVeneersLoaded_of_relocs (by
      intro r hr hkind hlive
      rw [small_probe_read_eof_live_reloc_offs r hr hkind hlive]
      exact hven_read))
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit
    rINvNvNtCsiKaSbYLw9fL_3std2io19default_read_to_end16small_probe_readNtNtNtNtB6_3sys5stdio4unix5StdinEB6Atom
    pl ctx rustStdCallConvTable cc1_2 small_probe_read_eof_hints small_probe_read_eof_l1 envCtx
    readStack (fun _ => readStack) rfl (by intro l hl; exact hl) (by decide) hCode hVen small_probe_read_eof_cert1
    (by intro _ _; exact Nat.le_refl _)
    (by
      intro d calleeCc sig spec hd hcc hsig hcall
      rcases List.mem_cons.mp hd with rfl | hd
      · have hcc' : calleeCc = cc3_1 := Option.some.inj hcc.symm
        subst hcc'
        have hsig' : sig = CallSig.c 3 1 readStack .sysv := Option.some.inj hsig.symm
        subst hsig'
        dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]; rw [show BitVec.ofInt 64 0 = 0#64 from rfl]; simp only [BitVec.add_zero]; exact hCallRead spec hcall
      · cases hd)
  have hL1' : Arm64AbiLowerSoundTermNoTpidrWith onExit
      (pl.atomAddr rINvNvNtCsiKaSbYLw9fL_3std2io19default_read_to_end16small_probe_readNtNtNtNtB6_3sys5stdio4unix5StdinEB6Atom.id)
      ctx envCtx cc1_2 (144 + readStack) .sysv
      (FrameChunksAbLayout 144 smallProbeReadChunks) small_probe_read_eof_l1 := hL1
  have hRef : FnRefinesTerm arm64V4Arch .erased emp
      (AtomSep.IPM.instIsPersistentEmp (L := arm64V4Arch.logic)).persistent
      small_probe_read_eof_l2 small_probe_read_eof_l1 :=
    checkRaise_sound_term arm64V4Arch .erased emp
      (AtomSep.IPM.instIsPersistentEmp (L := arm64V4Arch.logic)).persistent
      small_probe_read_eof_l1 small_probe_read_eof_l2 L2Hints.default
      (by intro _ _ h; cases h) (rawTableConsistent_empty _) small_probe_read_eof_cert2
  exact Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnLo := small_probe_read_eof_l1) rfl
    (ctx_entails_emp ctx) hRef hL1'

/-! ## 2. Full path (`read` + `memcpy` + `do_reserve_and_handle`) -/

private theorem small_probe_read_live_reloc_offs :
    ∀ r ∈ rINvNvNtCsiKaSbYLw9fL_3std2io19default_read_to_end16small_probe_readNtNtNtNtB6_3sys5stdio4unix5StdinEB6Atom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) →
      isLiveAtomOffset small_probe_read_hints r.offset →
      r.offset = 0x38 ∨ r.offset = 0x78 ∨ r.offset = 0x154 := by
  dsimp only [isLiveAtomOffset]; decide

theorem small_probe_read_lower_l2
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx) (maxCalleeStack readStack memcpyStack resStack : Nat)
    (hReadLe : readStack ≤ maxCalleeStack) (hMemcpyLe : memcpyStack ≤ maxCalleeStack)
    (hResLe : resStack ≤ maxCalleeStack)
    (hCode : ctx ⊢ CodeAtomLoaded
      rINvNvNtCsiKaSbYLw9fL_3std2io19default_read_to_end16small_probe_readNtNtNtNtB6_3sys5stdio4unix5StdinEB6Atom pl)
    (hven_read : pl.veneerAt
      rINvNvNtCsiKaSbYLw9fL_3std2io19default_read_to_end16small_probe_readNtNtNtNtB6_3sys5stdio4unix5StdinEB6Atom.id
      0x38 = none)
    (hven_memcpy : pl.veneerAt
      rINvNvNtCsiKaSbYLw9fL_3std2io19default_read_to_end16small_probe_readNtNtNtNtB6_3sys5stdio4unix5StdinEB6Atom.id
      0x78 = none)
    (hven_res : pl.veneerAt
      rINvNvNtCsiKaSbYLw9fL_3std2io19default_read_to_end16small_probe_readNtNtNtNtB6_3sys5stdio4unix5StdinEB6Atom.id
      0x154 = none)
    (hCallRead : ∀ spec, envCtx.calls 0 (ccId_gpr 3 1) spec →
      pl.isUndefWeakTarget (.sym "read" false) = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.symAddr "read")
        (V4CallSpec.toCallSpec (CallSig.c 3 1 readStack .sysv) spec)))
    (hCallMemcpy : ∀ spec, envCtx.calls 1 (ccId_gpr 3 1) spec →
      pl.isUndefWeakTarget (.sym "memcpy" false) = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.symAddr "memcpy")
        (V4CallSpec.toCallSpec (CallSig.c 3 1 memcpyStack .sysv) spec)))
    (hCallRes : ∀ spec, envCtx.calls 2 (ccId_gpr 5 0) spec →
      pl.isUndefWeakTarget (.atom rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom.id 0) = false ∧
      (ctx ⊢ FnSpecAt onExit
        (pl.atomAddr rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom.id)
        (V4CallSpec.toCallSpec (CallSig.c 5 0 resStack .sysv) spec))) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit
      (pl.atomAddr rINvNvNtCsiKaSbYLw9fL_3std2io19default_read_to_end16small_probe_readNtNtNtNtB6_3sys5stdio4unix5StdinEB6Atom.id)
      ctx envCtx cc1_2 (144 + maxCalleeStack) .sysv
      (FrameChunksAbLayout 144 smallProbeReadChunks) small_probe_read_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded
      rINvNvNtCsiKaSbYLw9fL_3std2io19default_read_to_end16small_probe_readNtNtNtNtB6_3sys5stdio4unix5StdinEB6Atom
      small_probe_read_hints pl :=
    Entails.trans (ctx_entails_emp ctx) (atomLiveVeneersLoaded_of_relocs (by
      intro r hr hkind hlive
      rcases small_probe_read_live_reloc_offs r hr hkind hlive with h | h | h <;> rw [h]
      · exact hven_read
      · exact hven_memcpy
      · exact hven_res))
  let calleeStack : Arm64AtomCalleeDesc → Nat := fun d =>
    if d.sym == 0 then readStack else if d.sym == 1 then memcpyStack else resStack
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit
    rINvNvNtCsiKaSbYLw9fL_3std2io19default_read_to_end16small_probe_readNtNtNtNtB6_3sys5stdio4unix5StdinEB6Atom
    pl ctx rustStdCallConvTable cc1_2 small_probe_read_hints small_probe_read_l1 envCtx
    maxCalleeStack calleeStack rfl (by intro l hl; exact hl) (by decide) hCode hVen small_probe_read_cert1
    (by
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact hReadLe
      · rcases List.mem_cons.mp hd with rfl | hd
        · exact hMemcpyLe
        · rcases List.mem_cons.mp hd with rfl | hd
          · exact hResLe
          · cases hd)
    (by
      intro d calleeCc sig spec hd hcc hsig hcall
      rcases List.mem_cons.mp hd with rfl | hd
      · have hcc' : calleeCc = cc3_1 := Option.some.inj hcc.symm
        subst hcc'
        have hsig' : sig = CallSig.c 3 1 readStack .sysv := Option.some.inj hsig.symm
        subst hsig'
        dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]; rw [show BitVec.ofInt 64 0 = 0#64 from rfl]; simp only [BitVec.add_zero]; exact hCallRead spec hcall
      · rcases List.mem_cons.mp hd with rfl | hd
        · have hcc' : calleeCc = cc3_1 := Option.some.inj hcc.symm
          subst hcc'
          have hsig' : sig = CallSig.c 3 1 memcpyStack .sysv := Option.some.inj hsig.symm
          subst hsig'
          dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]; rw [show BitVec.ofInt 64 0 = 0#64 from rfl]; simp only [BitVec.add_zero]; exact hCallMemcpy spec hcall
        · rcases List.mem_cons.mp hd with rfl | hd
          · have hcc' : calleeCc = cc5_0 := Option.some.inj hcc.symm
            subst hcc'
            have hsig' : sig = CallSig.c 5 0 resStack .sysv := Option.some.inj hsig.symm
            subst hsig'
            dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]; rw [show BitVec.ofInt 64 0 = 0#64 from rfl]; simp only [BitVec.add_zero]; exact hCallRes spec hcall
          · cases hd)
  have hL1' : Arm64AbiLowerSoundTermNoTpidrWith onExit
      (pl.atomAddr rINvNvNtCsiKaSbYLw9fL_3std2io19default_read_to_end16small_probe_readNtNtNtNtB6_3sys5stdio4unix5StdinEB6Atom.id)
      ctx envCtx cc1_2 (144 + maxCalleeStack) .sysv
      (FrameChunksAbLayout 144 smallProbeReadChunks) small_probe_read_l1 := hL1
  have hRef : FnRefinesTerm arm64V4Arch .erased emp
      (AtomSep.IPM.instIsPersistentEmp (L := arm64V4Arch.logic)).persistent
      small_probe_read_l2 small_probe_read_l1 :=
    checkRaise_sound_term arm64V4Arch .erased emp
      (AtomSep.IPM.instIsPersistentEmp (L := arm64V4Arch.logic)).persistent
      small_probe_read_l1 small_probe_read_l2 L2Hints.default
      (by intro _ _ h; cases h) (rawTableConsistent_empty _) small_probe_read_cert2
  exact Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnLo := small_probe_read_l1) rfl
    (ctx_entails_emp ctx) hRef hL1'

end VerifiedLibraries.RustStd.Io.ProbeReadV4

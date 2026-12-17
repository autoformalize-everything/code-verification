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
public import VerifiedLibraries.RustStd.Generated.Io.DefaultReadToEndV4

/-!
# V4 L1/L2 Lowering Certificates for `default_read_to_end::<Stdin>` (`Io.DefaultReadToEndV4`)

Exports kernel-verified L2 IR (`default_read_to_end_l2`) and placement-generic lowering
soundness (`default_read_to_end_lower_l2`) with 2-shard Cert 1 verification across 23 blocks.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Io.DefaultReadToEndV4

open Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L2 ProofLib.Arm64.V4
open VerifiedLibraries.RustStd

private theorem ctx_entails_emp (P : SepProp) : P ⊢ emp := by
  have h := sepConj_elim_right P emp
  rwa [sepConj_emp] at h

@[expose] def defaultReadToEndChunks : List FrameChunk :=
  [FrameChunk.localAlloca 0 48] ++ List.replicate 12 FrameChunk.saved

private abbrev drAtom : CodeAtom :=
  rINvNtCsiKaSbYLw9fL_3std2io19default_read_to_endNtNtNtNtB4_3sys5stdio4unix5StdinEB4Atom

private abbrev drMcfg0 : MachCFG Arm64.Instr :=
  mcfgOfBase 0#64 default_read_to_end_l1.entry default_read_to_end_hints.blocks

private abbrev drInitSlots : List Int :=
  frameChunksInitSlots (-(default_read_to_end_hints.frameSize : Int)) default_read_to_end_hints.chunks

private theorem default_read_to_end_live_reloc_offs :
    ∀ r ∈ drAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) →
      isLiveAtomOffset default_read_to_end_hints r.offset →
      r.offset = 0x90 ∨ r.offset = 0x150 ∨ r.offset = 0x220 := by
  dsimp only [isLiveAtomOffset]
  decide

theorem default_read_to_end_lower_l2
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx) (maxCalleeStack probeStack readStack fgStack : Nat)
    (hProbeLe : probeStack ≤ maxCalleeStack) (hReadLe : readStack ≤ maxCalleeStack)
    (hFgLe : fgStack ≤ maxCalleeStack)
    (hCode : ctx ⊢ CodeAtomLoaded
      rINvNtCsiKaSbYLw9fL_3std2io19default_read_to_endNtNtNtNtB4_3sys5stdio4unix5StdinEB4Atom pl)
    (hven_probe : pl.veneerAt
      rINvNtCsiKaSbYLw9fL_3std2io19default_read_to_endNtNtNtNtB4_3sys5stdio4unix5StdinEB4Atom.id
      0x90 = none)
    (hven_read : pl.veneerAt
      rINvNtCsiKaSbYLw9fL_3std2io19default_read_to_endNtNtNtNtB4_3sys5stdio4unix5StdinEB4Atom.id
      0x150 = none)
    (hven_fg : pl.veneerAt
      rINvNtCsiKaSbYLw9fL_3std2io19default_read_to_endNtNtNtNtB4_3sys5stdio4unix5StdinEB4Atom.id
      0x220 = none)
    (hCallProbe : ∀ spec, envCtx.calls 0 (ccId_gpr 1 2) spec →
      pl.isUndefWeakTarget (.atom rINvNvNtCsiKaSbYLw9fL_3std2io19default_read_to_end16small_probe_readNtNtNtNtB6_3sys5stdio4unix5StdinEB6Atom.id 0) = false ∧
      (ctx ⊢ FnSpecAt onExit
        (pl.atomAddr rINvNvNtCsiKaSbYLw9fL_3std2io19default_read_to_end16small_probe_readNtNtNtNtB6_3sys5stdio4unix5StdinEB6Atom.id)
        (V4CallSpec.toCallSpec (CallSig.c 1 2 probeStack .sysv) spec)))
    (hCallRead : ∀ spec, envCtx.calls 1 (ccId_gpr 3 1) spec →
      pl.isUndefWeakTarget (.sym "read" false) = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.symAddr "read")
        (V4CallSpec.toCallSpec (CallSig.c 3 1 readStack .sysv) spec)))
    (hCallFg : ∀ spec, envCtx.calls 2 (ccId_gpr 6 0) spec →
      pl.isUndefWeakTarget (.atom rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id 0) = false ∧
      (ctx ⊢ FnSpecAt onExit
        (pl.atomAddr rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id)
        (V4CallSpec.toCallSpec (CallSig.c 6 0 fgStack .sysv) spec)))
    (hSym3 : envCtx.symAddr 3 = pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_71AtomId) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit
      (pl.atomAddr rINvNtCsiKaSbYLw9fL_3std2io19default_read_to_endNtNtNtNtB4_3sys5stdio4unix5StdinEB4Atom.id)
      ctx envCtx cc2_2 (144 + maxCalleeStack) .sysv
      (FrameChunksAbLayout 144 defaultReadToEndChunks) default_read_to_end_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded drAtom default_read_to_end_hints pl :=
    Entails.trans (ctx_entails_emp ctx) (atomLiveVeneersLoaded_of_relocs (by
      intro r hr hkind hlive
      rcases default_read_to_end_live_reloc_offs r hr hkind hlive with h | h | h <;> rw [h]
      · exact hven_probe
      · exact hven_read
      · exact hven_fg))
  let calleeStack : Arm64AtomCalleeDesc → Nat := fun d =>
    if d.sym == 0 then probeStack else if d.sym == 1 then readStack else fgStack
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit
    drAtom pl ctx rustStdCallConvTable cc2_2 default_read_to_end_hints default_read_to_end_l1 envCtx
    maxCalleeStack calleeStack rfl (by intro l hl; exact hl) (by decide) hCode hVen default_read_to_end_cert1
    (by
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact hProbeLe
      · rcases List.mem_cons.mp hd with rfl | hd
        · exact hReadLe
        · rcases List.mem_cons.mp hd with rfl | hd
          · exact hFgLe
          · cases hd)
    (by
      intro d calleeCc sig spec hd hcc hsig hcall
      rcases List.mem_cons.mp hd with rfl | hd
      · have hcc' : calleeCc = cc1_2 := Option.some.inj hcc.symm
        subst hcc'
        have hsig' : sig = CallSig.c 1 2 probeStack .sysv := Option.some.inj hsig.symm
        subst hsig'
        dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]; rw [show BitVec.ofInt 64 0 = 0#64 from rfl]; simp only [BitVec.add_zero]; exact hCallProbe spec hcall
      · rcases List.mem_cons.mp hd with rfl | hd
        · have hcc' : calleeCc = cc3_1 := Option.some.inj hcc.symm
          subst hcc'
          have hsig' : sig = CallSig.c 3 1 readStack .sysv := Option.some.inj hsig.symm
          subst hsig'
          dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]; rw [show BitVec.ofInt 64 0 = 0#64 from rfl]; simp only [BitVec.add_zero]; exact hCallRead spec hcall
        · rcases List.mem_cons.mp hd with rfl | hd
          · have hcc' : calleeCc = cc6_0 := Option.some.inj hcc.symm
            subst hcc'
            have hsig' : sig = CallSig.c 6 0 fgStack .sysv := Option.some.inj hsig.symm
            subst hsig'
            dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]; rw [show BitVec.ofInt 64 0 = 0#64 from rfl]; simp only [BitVec.add_zero]; exact hCallFg spec hcall
          · cases hd)
    (by
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · dsimp only [LinkPlacement.resolveTarget]
        change envCtx.symAddr 3 + 0#64 = pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_71AtomId + 0#64 + 0#64
        rw [hSym3]; simp only [BitVec.add_zero]
      · cases hd)
  have hL1' : Arm64AbiLowerSoundTermNoTpidrWith onExit
      (pl.atomAddr rINvNtCsiKaSbYLw9fL_3std2io19default_read_to_endNtNtNtNtB4_3sys5stdio4unix5StdinEB4Atom.id)
      ctx envCtx cc2_2 (144 + maxCalleeStack) .sysv
      (FrameChunksAbLayout 144 defaultReadToEndChunks) default_read_to_end_l1 := hL1
  have hRef : FnRefinesTerm arm64V4Arch .erased emp
      (AtomSep.IPM.instIsPersistentEmp (L := arm64V4Arch.logic)).persistent
      default_read_to_end_l2 default_read_to_end_l1 :=
    checkRaise_sound_term arm64V4Arch .erased emp
      (AtomSep.IPM.instIsPersistentEmp (L := arm64V4Arch.logic)).persistent
      default_read_to_end_l1 default_read_to_end_l2 L2Hints.default
      (by intro _ _ h; cases h) (rawTableConsistent_empty _) default_read_to_end_cert2
  exact Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnLo := default_read_to_end_l1) rfl
    (ctx_entails_emp ctx) hRef hL1'

end VerifiedLibraries.RustStd.Io.DefaultReadToEndV4

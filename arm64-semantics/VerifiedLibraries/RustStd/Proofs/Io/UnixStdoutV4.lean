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
public import VerifiedLibraries.RustStd.Generated.Io.UnixStdoutV4

/-!
# V4 L1/L2 Lowering Certificates for `BufWriter<StdoutRaw>::flush_buf` (`Io.UnixStdoutV4`)

Exports kernel-verified L2 IR (`buf_writer_flush_buf_l2`) and placement-generic lowering
soundness (`buf_writer_flush_buf_lower_l2`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Io.UnixStdoutV4

open Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L2 ProofLib.Arm64.V4
open VerifiedLibraries.RustStd

private theorem ctx_entails_emp (P : SepProp) : P ⊢ emp := by
  have h := sepConj_elim_right P emp
  rwa [sepConj_emp] at h

@[expose] def flushBufChunks : List FrameChunk :=
  [FrameChunk.pad 16] ++ List.replicate 12 FrameChunk.saved

private theorem buf_writer_flush_buf_live_reloc_offs :
    ∀ r ∈ rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) →
      isLiveAtomOffset buf_writer_flush_buf_hints r.offset →
      r.offset = 0x64 ∨ r.offset = 0xfc := by
  dsimp only [isLiveAtomOffset]; decide

theorem buf_writer_flush_buf_lower_l2
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx) (maxCalleeStack writeStack memmoveStack : Nat)
    (hWriteLe : writeStack ≤ maxCalleeStack) (hMemmoveLe : memmoveStack ≤ maxCalleeStack)
    (hCode : ctx ⊢ CodeAtomLoaded
      rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom pl)
    (hven_write : pl.veneerAt
      rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom.id
      0x64 = none)
    (hven_memmove : pl.veneerAt
      rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom.id
      0xfc = none)
    (hCallWrite : ∀ spec, envCtx.calls 0 (ccId_gpr 3 1) spec →
      pl.isUndefWeakTarget (.sym "write" false) = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.symAddr "write")
        (V4CallSpec.toCallSpec (CallSig.c 3 1 writeStack .sysv) spec)))
    (hCallMemmove : ∀ spec, envCtx.calls 1 (ccId_gpr 3 1) spec →
      pl.isUndefWeakTarget (.sym "memmove" false) = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.symAddr "memmove")
        (V4CallSpec.toCallSpec (CallSig.c 3 1 memmoveStack .sysv) spec)))
    (hSym2 : envCtx.symAddr 2 = pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_71AtomId) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit
      (pl.atomAddr rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom.id)
      ctx envCtx cc1_1 (112 + maxCalleeStack) .sysv
      (FrameChunksAbLayout 112 flushBufChunks) buf_writer_flush_buf_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded
      rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom
      buf_writer_flush_buf_hints pl :=
    Entails.trans (ctx_entails_emp ctx) (atomLiveVeneersLoaded_of_relocs (by
      intro r hr hkind hlive
      rcases buf_writer_flush_buf_live_reloc_offs r hr hkind hlive with h | h <;> rw [h]
      · exact hven_write
      · exact hven_memmove))
  let calleeStack : Arm64AtomCalleeDesc → Nat := fun d => if d.sym == 0 then writeStack else memmoveStack
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit
    rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom
    pl ctx rustStdCallConvTable cc1_1 buf_writer_flush_buf_hints buf_writer_flush_buf_l1 envCtx
    maxCalleeStack calleeStack rfl (by intro l hl; exact hl) (by decide) hCode hVen buf_writer_flush_buf_cert1
    (by
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact hWriteLe
      · rcases List.mem_cons.mp hd with rfl | hd
        · exact hMemmoveLe
        · cases hd)
    (by
      intro d calleeCc sig spec hd hcc hsig hcall
      rcases List.mem_cons.mp hd with rfl | hd
      · have hcc' : calleeCc = cc3_1 := Option.some.inj hcc.symm
        subst hcc'
        have hsig' : sig = CallSig.c 3 1 writeStack .sysv := Option.some.inj hsig.symm
        subst hsig'
        dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]; rw [show BitVec.ofInt 64 0 = 0#64 from rfl]; simp only [BitVec.add_zero]; exact hCallWrite spec hcall
      · rcases List.mem_cons.mp hd with rfl | hd
        · have hcc' : calleeCc = cc3_1 := Option.some.inj hcc.symm
          subst hcc'
          have hsig' : sig = CallSig.c 3 1 memmoveStack .sysv := Option.some.inj hsig.symm
          subst hsig'
          dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]; rw [show BitVec.ofInt 64 0 = 0#64 from rfl]; simp only [BitVec.add_zero]; exact hCallMemmove spec hcall
        · cases hd)
    (by
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · dsimp only [LinkPlacement.resolveTarget]
        change envCtx.symAddr 2 + 0#64 = pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_71AtomId + 0#64 + 0#64
        rw [hSym2]; simp only [BitVec.add_zero]
      · cases hd)
  have hL1' : Arm64AbiLowerSoundTermNoTpidrWith onExit
      (pl.atomAddr rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom.id)
      ctx envCtx cc1_1 (112 + maxCalleeStack) .sysv
      (FrameChunksAbLayout 112 flushBufChunks) buf_writer_flush_buf_l1 := hL1
  have hRef : FnRefinesTerm arm64V4Arch .erased emp
      (AtomSep.IPM.instIsPersistentEmp (L := arm64V4Arch.logic)).persistent
      buf_writer_flush_buf_l2 buf_writer_flush_buf_l1 :=
    checkRaise_sound_term arm64V4Arch .erased emp
      (AtomSep.IPM.instIsPersistentEmp (L := arm64V4Arch.logic)).persistent
      buf_writer_flush_buf_l1 buf_writer_flush_buf_l2 L2Hints.default
      (by intro _ _ h; cases h) (by intro _ _ h; cases h) buf_writer_flush_buf_cert2
  exact Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnLo := buf_writer_flush_buf_l1) rfl
    (ctx_entails_emp ctx) hRef hL1'

end VerifiedLibraries.RustStd.Io.UnixStdoutV4

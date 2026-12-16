/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Upper
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.CcTable
public import VerifiedLibraries.RustStd.Generated.Io.StdoutWriteFmtV4
import VerifiedLibraries.RustStd.Proofs.Io.StdoutV4Helpers

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L2 ProofLib.Arm64.V4

/-! ## 1. `std::io::stdio::print_to_buffer_if_capture_used` (`OUTPUT_CAPTURE_USED = 0`) -/

private theorem printToBufferIfCaptureUsed_l2_allocas :
    printToBufferIfCaptureUsed_l2.allocas = printToBufferIfCaptureUsed_l1.allocas := rfl

public theorem printToBufferIfCaptureUsed_lower_l2 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (hCode : ctx ⊢ CodeAtomLoaded rNvNtNtCsiKaSbYLw9fL_3std2io5stdio31print_to_buffer_if_capture_usedAtom pl)
    (hData : envCtx.symAddr 0 = pl.atomAddr rNvNtNtCsiKaSbYLw9fL_3std2io5stdio19OUTPUT_CAPTURE_USED_0AtomId) :
    Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr rNvNtNtCsiKaSbYLw9fL_3std2io5stdio31print_to_buffer_if_capture_usedAtom.id)
      ctx envCtx cc0_1 96 .sysv printToBufferIfCaptureUsed_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded
      rNvNtNtCsiKaSbYLw9fL_3std2io5stdio31print_to_buffer_if_capture_usedAtom printToBufferIfCaptureUsed_hints pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp)
      (StdoutV4.atomLiveVeneersLoaded_of_allowed
        rNvNtNtCsiKaSbYLw9fL_3std2io5stdio31print_to_buffer_if_capture_usedAtom printToBufferIfCaptureUsed_hints pl
        [] (by decide) (by intro _ h; cases h))
  have hL1 : Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr rNvNtNtCsiKaSbYLw9fL_3std2io5stdio31print_to_buffer_if_capture_usedAtom.id)
      ctx envCtx cc0_1 (printToBufferIfCaptureUsed_hints.frameSize + 0) .sysv
      printToBufferIfCaptureUsed_l1 :=
    (arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit
      rNvNtNtCsiKaSbYLw9fL_3std2io5stdio31print_to_buffer_if_capture_usedAtom pl ctx
      rustStdCallConvTable cc0_1 printToBufferIfCaptureUsed_hints printToBufferIfCaptureUsed_l1 envCtx
      0 (fun d => d.stackNeed) rfl (fun _ h => h) (by decide) hCode hVen
      printToBufferIfCaptureUsed_cert1
      (by intro d hd; simp [printToBufferIfCaptureUsed_hints] at hd)
      (by intro d _ _ _ hd; simp [printToBufferIfCaptureUsed_hints] at hd)
      (by
        intro d hd
        simp only [printToBufferIfCaptureUsed_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        subst hd; dsimp only
        simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.add_zero, BitVec.add_zero]
        exact hData)).forget
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      printToBufferIfCaptureUsed_l2 printToBufferIfCaptureUsed_l1 :=
    checkRaise_sound_term arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      printToBufferIfCaptureUsed_l1 printToBufferIfCaptureUsed_l2 {}
      (by intro _ _ h; cases h) (by intro _ _ h; cases h)
      printToBufferIfCaptureUsed_cert2
  exact Arm64AbiLowerSoundTermNoTpidr.of_refines printToBufferIfCaptureUsed_l2_allocas Entails.rfl hRef hL1

/-! ## 2. `<&Stdout as Write>::write_fmt` -/

@[expose] public def stdoutWriteFmtChunks : List FrameChunk :=
  [.localAlloca 0 48, .saved, .saved, .saved, .saved, .saved, .saved, .saved, .saved, .saved, .saved]

private theorem stdoutWriteFmt_l2_allocas :
    stdoutWriteFmt_l2.allocas = stdoutWriteFmt_l1.allocas := rfl

public theorem stdoutWriteFmt_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx} {dqTp : Dfrac} (fmtNeed : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded rNvXsf_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StdoutNtB7_5Write9write_fmtAtom pl)
    (hVen_cas : pl.veneerAt rNvXsf_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StdoutNtB7_5Write9write_fmtAtom.id 0xc8 = none)
    (hVen_fw : pl.veneerAt rNvXsf_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StdoutNtB7_5Write9write_fmtAtom.id 0xfc = none)
    (hVen_swp : pl.veneerAt rNvXsf_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StdoutNtB7_5Write9write_fmtAtom.id 0x180 = none)
    (hTls : envCtx.symAddr 0 = pl.symAddr "_RNvNtNtNtCsiKaSbYLw9fL_3std6thread7current2id2ID" &&& 0xffffffff#64)
    (hVtab : envCtx.symAddr 1 = pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_54AtomId)
    (hCallCas : ∀ spec, envCtx.calls 2 ccId_outlineAtomic3 spec →
      pl.isUndefWeakTarget (.sym "__aarch64_cas4_acq" false) = false ∧
      ctx ⊢ FnSpecAt onExit (pl.symAddr "__aarch64_cas4_acq")
        (V4CallSpec.toCallSpec (CallSig.c 3 1 0 .sysv) spec))
    (hCallFw : ∀ spec, envCtx.calls 3 (ccId_gpr 4 1) spec →
      pl.isUndefWeakTarget (.sym "_RNvNtCs2kXltWtc1W_4core3fmt5write" false) = false ∧
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write")
        (V4CallSpec.toCallSpec (CallSig.c 4 1 fmtNeed .sysv) spec))
    (hCallSwp : ∀ spec, envCtx.calls 4 ccId_outlineAtomic2 spec →
      pl.isUndefWeakTarget (.sym "__aarch64_swp4_rel" false) = false ∧
      ctx ⊢ FnSpecAt onExit (pl.symAddr "__aarch64_swp4_rel")
        (V4CallSpec.toCallSpec (CallSig.c 2 1 0 .sysv) spec)) :
    Arm64AbiLowerSoundTermTpidrDfracWith onExit
      (pl.atomAddr rNvXsf_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StdoutNtB7_5Write9write_fmtAtom.id)
      ctx envCtx cc3_1 (128 + fmtNeed) .sysv dqTp (FrameChunksAbLayout 128 stdoutWriteFmtChunks)
      stdoutWriteFmt_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded
      rNvXsf_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StdoutNtB7_5Write9write_fmtAtom stdoutWriteFmt_hints pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp)
      (StdoutV4.atomLiveVeneersLoaded_of_allowed
        rNvXsf_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StdoutNtB7_5Write9write_fmtAtom stdoutWriteFmt_hints pl
        [0xc8, 0xfc, 0x180] (by decide)
        (by
          intro off hoff
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
          rcases hoff with rfl | rfl | rfl
          · exact hVen_cas
          · exact hVen_fw
          · exact hVen_swp))
  let cs : Arm64AtomCalleeDesc → Nat := fun d => if d.sym == 3 then fmtNeed else 0
  have hL1 : Arm64AbiLowerSoundTermTpidrDfracWith onExit
      (pl.atomAddr rNvXsf_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StdoutNtB7_5Write9write_fmtAtom.id)
      ctx envCtx cc3_1 (stdoutWriteFmt_hints.frameSize + fmtNeed) .sysv dqTp
      (FrameChunksAbLayout stdoutWriteFmt_hints.frameSize stdoutWriteFmt_hints.chunks)
      stdoutWriteFmt_l1 :=
    arm64AtomBridge_abiLowerSoundTermTpidrDfracWith_liveVeneers onExit
      rNvXsf_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StdoutNtB7_5Write9write_fmtAtom pl ctx
      rustStdCallConvTable cc3_1 stdoutWriteFmt_hints stdoutWriteFmt_l1 envCtx dqTp
      fmtNeed cs rfl (fun _ h => h) hCode hVen stdoutWriteFmt_cert1
      (by
        intro d hd
        simp only [stdoutWriteFmt_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl <;> simp only [cs] <;> split <;> omega)
      (by
        intro desc calleeCc sig spec hmem hcc hsig hcall
        simp only [stdoutWriteFmt_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl
        · dsimp only [cs] at hcc hsig hcall ⊢
          have hccEq : calleeCc = ccOutlineAtomic3 := Option.some.inj (hcc.symm.trans rfl)
          subst hccEq
          have hsigEq : sig = CallSig.c 3 1 0 .sysv := Option.some.inj (hsig.symm.trans (callConvToCallSig?_ccOutlineAtomic3 _ _))
          subst hsigEq
          have hEq : pl.resolveTarget (.sym "__aarch64_cas4_acq" false) 0 = pl.symAddr "__aarch64_cas4_acq" := by
            simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]; rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
          rw [hEq]; exact hCallCas spec hcall
        · dsimp only [cs] at hcc hsig hcall ⊢
          have hccEq : calleeCc = cc4_1 := Option.some.inj (hcc.symm.trans rfl)
          subst hccEq
          have hsigEq : sig = CallSig.c 4 1 fmtNeed .sysv := Option.some.inj (hsig.symm.trans (callConvToCallSig?_cc4_1 _ _))
          subst hsigEq
          have hEq : pl.resolveTarget (.sym "_RNvNtCs2kXltWtc1W_4core3fmt5write" false) 0 =
              pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write" := by
            simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]; rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
          rw [hEq]; exact hCallFw spec hcall
        · dsimp only [cs] at hcc hsig hcall ⊢
          have hccEq : calleeCc = ccOutlineAtomic2 := Option.some.inj (hcc.symm.trans rfl)
          subst hccEq
          have hsigEq : sig = CallSig.c 2 1 0 .sysv := Option.some.inj (hsig.symm.trans (callConvToCallSig?_ccOutlineAtomic2 _ _))
          subst hsigEq
          have hEq : pl.resolveTarget (.sym "__aarch64_swp4_rel" false) 0 = pl.symAddr "__aarch64_swp4_rel" := by
            simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]; rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
          rw [hEq]; exact hCallSwp spec hcall)
      (by
        intro d hd
        simp only [stdoutWriteFmt_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        subst hd; dsimp only
        simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.add_zero, BitVec.add_zero]
        exact hVtab)
      (fun d => d.stackNeed)
      (by intro d hd; simp [stdoutWriteFmt_hints] at hd)
      (by intro d _ _ _ _ hd; simp [stdoutWriteFmt_hints] at hd)
      (by intro d hd; simp [stdoutWriteFmt_hints] at hd)
      (by
        intro d hd
        simp only [stdoutWriteFmt_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        subst hd; dsimp only
        simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.add_zero]
        exact hTls)
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      stdoutWriteFmt_l2 stdoutWriteFmt_l1 :=
    checkRaise_sound_term arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      stdoutWriteFmt_l1 stdoutWriteFmt_l2 {} (by intro _ _ h; cases h) (by intro _ _ h; cases h)
      stdoutWriteFmt_cert2
  exact Arm64AbiLowerSoundTermTpidrDfracWith.of_refines stdoutWriteFmt_l2_allocas Entails.rfl hRef hL1

end VerifiedLibraries.RustStd

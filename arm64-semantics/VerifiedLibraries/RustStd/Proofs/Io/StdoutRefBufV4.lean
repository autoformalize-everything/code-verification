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
public import VerifiedLibraries.RustStd.Generated.Io.StdoutRefBufV4
import VerifiedLibraries.RustStd.Proofs.Io.StdoutV4Helpers

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L2 ProofLib.Arm64.V4

/-! ## 1. `<&Stdout as Write>::write_all` -/

@[expose] public def stdoutRefWriteAllChunks : List FrameChunk :=
  [.localAlloca 0 16, .saved, .saved, .saved, .saved, .saved, .saved, .saved, .saved, .saved, .saved]

private theorem stdoutRefWriteAll_l2_allocas :
    stdoutRefWriteAll_l2.allocas = stdoutRefWriteAll_l1.allocas := rfl

public theorem stdoutRefWriteAll_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx} {dqTp : Dfrac}
    (hCode : ctx ⊢ CodeAtomLoaded rNvXsf_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StdoutNtB7_5Write9write_allAtom pl)
    (hVen_cas : pl.veneerAt rNvXsf_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StdoutNtB7_5Write9write_allAtom.id 0xc8 = none)
    (hVen_wa : pl.veneerAt rNvXsf_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StdoutNtB7_5Write9write_allAtom.id 0xec = none)
    (hVen_swp : pl.veneerAt rNvXsf_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StdoutNtB7_5Write9write_allAtom.id 0x110 = none)
    (hTls : envCtx.symAddr 0 = pl.symAddr "_RNvNtNtNtCsiKaSbYLw9fL_3std6thread7current2id2ID" &&& 0xffffffff#64)
    (hCallCas : ∀ spec, envCtx.calls 1 ccId_outlineAtomic3 spec →
      pl.isUndefWeakTarget (.sym "__aarch64_cas4_acq" false) = false ∧
      ctx ⊢ FnSpecAt onExit (pl.symAddr "__aarch64_cas4_acq")
        (V4CallSpec.toCallSpec (CallSig.c 3 1 0 .sysv) spec))
    (hCallWa : ∀ spec, envCtx.calls 2 (ccId_gpr 3 1) spec →
      pl.isUndefWeakTarget (.sym "_RNvXsi_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_10StdoutLockNtB7_5Write9write_all" false) = false ∧
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_RNvXsi_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_10StdoutLockNtB7_5Write9write_all")
        (V4CallSpec.toCallSpec (CallSig.c 3 1 256 .sysv) spec))
    (hCallSwp : ∀ spec, envCtx.calls 3 ccId_outlineAtomic2 spec →
      pl.isUndefWeakTarget (.sym "__aarch64_swp4_rel" false) = false ∧
      ctx ⊢ FnSpecAt onExit (pl.symAddr "__aarch64_swp4_rel")
        (V4CallSpec.toCallSpec (CallSig.c 2 1 0 .sysv) spec)) :
    Arm64AbiLowerSoundTermTpidrDfracWith onExit
      (pl.atomAddr rNvXsf_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StdoutNtB7_5Write9write_allAtom.id)
      ctx envCtx cc3_1 352 .sysv dqTp (FrameChunksAbLayout 96 stdoutRefWriteAllChunks)
      stdoutRefWriteAll_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded
      rNvXsf_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StdoutNtB7_5Write9write_allAtom stdoutRefWriteAll_hints pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp)
      (StdoutV4.atomLiveVeneersLoaded_of_allowed
        rNvXsf_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StdoutNtB7_5Write9write_allAtom stdoutRefWriteAll_hints pl
        [0xc8, 0xec, 0x110] (by decide)
        (by
          intro off hoff
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
          rcases hoff with rfl | rfl | rfl
          · exact hVen_cas
          · exact hVen_wa
          · exact hVen_swp))
  have hL1 : Arm64AbiLowerSoundTermTpidrDfracWith onExit
      (pl.atomAddr rNvXsf_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StdoutNtB7_5Write9write_allAtom.id)
      ctx envCtx cc3_1 (stdoutRefWriteAll_hints.frameSize + 256) .sysv dqTp
      (FrameChunksAbLayout stdoutRefWriteAll_hints.frameSize stdoutRefWriteAll_hints.chunks)
      stdoutRefWriteAll_l1 :=
    arm64AtomBridge_abiLowerSoundTermTpidrDfracWith_liveVeneers onExit
      rNvXsf_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StdoutNtB7_5Write9write_allAtom pl ctx
      rustStdCallConvTable cc3_1 stdoutRefWriteAll_hints stdoutRefWriteAll_l1 envCtx dqTp
      256 (fun d => d.stackNeed) rfl (fun _ h => h) hCode hVen stdoutRefWriteAll_cert1
      (by intro d hd; simp only [stdoutRefWriteAll_hints, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl <;> decide)
      (by
        intro desc calleeCc sig spec hmem hcc hsig hcall
        simp only [stdoutRefWriteAll_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl
        · dsimp only at hcc hsig hcall ⊢
          have hccEq : calleeCc = ccOutlineAtomic3 := Option.some.inj (hcc.symm.trans rfl)
          subst hccEq
          have hsigEq : sig = CallSig.c 3 1 0 .sysv := Option.some.inj (hsig.symm.trans (callConvToCallSig?_ccOutlineAtomic3 _ _))
          subst hsigEq
          have hEq : pl.resolveTarget (.sym "__aarch64_cas4_acq" false) 0 = pl.symAddr "__aarch64_cas4_acq" := by
            simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]; rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
          rw [hEq]; exact hCallCas spec hcall
        · dsimp only at hcc hsig hcall ⊢
          have hccEq : calleeCc = cc3_1 := Option.some.inj (hcc.symm.trans rfl)
          subst hccEq
          have hsigEq : sig = CallSig.c 3 1 256 .sysv := Option.some.inj (hsig.symm.trans (callConvToCallSig?_cc3_1 _ _))
          subst hsigEq
          have hEq : pl.resolveTarget (.sym "_RNvXsi_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_10StdoutLockNtB7_5Write9write_all" false) 0 =
              pl.symAddr "_RNvXsi_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_10StdoutLockNtB7_5Write9write_all" := by
            simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]; rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
          rw [hEq]; exact hCallWa spec hcall
        · dsimp only at hcc hsig hcall ⊢
          have hccEq : calleeCc = ccOutlineAtomic2 := Option.some.inj (hcc.symm.trans rfl)
          subst hccEq
          have hsigEq : sig = CallSig.c 2 1 0 .sysv := Option.some.inj (hsig.symm.trans (callConvToCallSig?_ccOutlineAtomic2 _ _))
          subst hsigEq
          have hEq : pl.resolveTarget (.sym "__aarch64_swp4_rel" false) 0 = pl.symAddr "__aarch64_swp4_rel" := by
            simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]; rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
          rw [hEq]; exact hCallSwp spec hcall)
      (by intro d hd; simp [stdoutRefWriteAll_hints] at hd)
      (fun d => d.stackNeed)
      (by intro d hd; simp [stdoutRefWriteAll_hints] at hd)
      (by intro d _ _ _ _ hd; simp [stdoutRefWriteAll_hints] at hd)
      (by intro d hd; simp [stdoutRefWriteAll_hints] at hd)
      (by
        intro d hd
        simp only [stdoutRefWriteAll_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        subst hd; dsimp only
        simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.add_zero]
        exact hTls)
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      stdoutRefWriteAll_l2 stdoutRefWriteAll_l1 :=
    checkRaise_sound_term arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      stdoutRefWriteAll_l1 stdoutRefWriteAll_l2 {} (by intro _ _ h; cases h) (by intro _ _ h; cases h)
      stdoutRefWriteAll_cert2
  exact Arm64AbiLowerSoundTermTpidrDfracWith.of_refines stdoutRefWriteAll_l2_allocas Entails.rfl hRef hL1

/-! ## 2. `<&Stdout as Write>::flush` -/

private theorem stdoutRefFlush_l2_allocas :
    stdoutRefFlush_l2.allocas = stdoutRefFlush_l1.allocas := rfl

public theorem stdoutRefFlush_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx} {dqTp : Dfrac}
    (hCode : ctx ⊢ CodeAtomLoaded rNvXsf_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StdoutNtB7_5Write5flushAtom pl)
    (hVen_cas : pl.veneerAt rNvXsf_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StdoutNtB7_5Write5flushAtom.id 0xb8 = none)
    (hVen_fl : pl.veneerAt rNvXsf_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StdoutNtB7_5Write5flushAtom.id 0xe0 = none)
    (hVen_swp : pl.veneerAt rNvXsf_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StdoutNtB7_5Write5flushAtom.id 0x124 = none)
    (hTls : envCtx.symAddr 0 = pl.symAddr "_RNvNtNtNtCsiKaSbYLw9fL_3std6thread7current2id2ID" &&& 0xffffffff#64)
    (hCallCas : ∀ spec, envCtx.calls 1 ccId_outlineAtomic3 spec →
      pl.isUndefWeakTarget (.sym "__aarch64_cas4_acq" false) = false ∧
      ctx ⊢ FnSpecAt onExit (pl.symAddr "__aarch64_cas4_acq")
        (V4CallSpec.toCallSpec (CallSig.c 3 1 0 .sysv) spec))
    (hCallFl : ∀ spec, envCtx.calls 2 (ccId_gpr 1 1) spec →
      ctx ⊢ FnSpecAt onExit (pl.atomAddr { unit := "std", idx := 45 })
        (V4CallSpec.toCallSpec (CallSig.c 1 1 144 .sysv) spec))
    (hCallSwp : ∀ spec, envCtx.calls 3 ccId_outlineAtomic2 spec →
      pl.isUndefWeakTarget (.sym "__aarch64_swp4_rel" false) = false ∧
      ctx ⊢ FnSpecAt onExit (pl.symAddr "__aarch64_swp4_rel")
        (V4CallSpec.toCallSpec (CallSig.c 2 1 0 .sysv) spec)) :
    Arm64AbiLowerSoundTermTpidrDfrac onExit
      (pl.atomAddr rNvXsf_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StdoutNtB7_5Write5flushAtom.id)
      ctx envCtx cc1_1 208 .sysv dqTp stdoutRefFlush_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded
      rNvXsf_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StdoutNtB7_5Write5flushAtom stdoutRefFlush_hints pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp)
      (StdoutV4.atomLiveVeneersLoaded_of_allowed
        rNvXsf_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StdoutNtB7_5Write5flushAtom stdoutRefFlush_hints pl
        [0xb8, 0xe0, 0x124] (by decide)
        (by
          intro off hoff
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
          rcases hoff with rfl | rfl | rfl
          · exact hVen_cas
          · exact hVen_fl
          · exact hVen_swp))
  have hL1 : Arm64AbiLowerSoundTermTpidrDfrac onExit
      (pl.atomAddr rNvXsf_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StdoutNtB7_5Write5flushAtom.id)
      ctx envCtx cc1_1 (stdoutRefFlush_hints.frameSize + 144) .sysv dqTp stdoutRefFlush_l1 :=
    (arm64AtomBridge_abiLowerSoundTermTpidrDfracWith_liveVeneers onExit
      rNvXsf_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StdoutNtB7_5Write5flushAtom pl ctx
      rustStdCallConvTable cc1_1 stdoutRefFlush_hints stdoutRefFlush_l1 envCtx dqTp
      144 (fun d => d.stackNeed) rfl (fun _ h => h) hCode hVen stdoutRefFlush_cert1
      (by intro d hd; simp only [stdoutRefFlush_hints, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl <;> decide)
      (by
        intro desc calleeCc sig spec hmem hcc hsig hcall
        simp only [stdoutRefFlush_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl
        · dsimp only at hcc hsig hcall ⊢
          have hccEq : calleeCc = ccOutlineAtomic3 := Option.some.inj (hcc.symm.trans rfl)
          subst hccEq
          have hsigEq : sig = CallSig.c 3 1 0 .sysv := Option.some.inj (hsig.symm.trans (callConvToCallSig?_ccOutlineAtomic3 _ _))
          subst hsigEq
          have hEq : pl.resolveTarget (.sym "__aarch64_cas4_acq" false) 0 = pl.symAddr "__aarch64_cas4_acq" := by
            simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]; rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
          rw [hEq]; exact hCallCas spec hcall
        · dsimp only at hcc hsig hcall ⊢
          have hccEq : calleeCc = cc1_1 := Option.some.inj (hcc.symm.trans rfl)
          subst hccEq
          have hsigEq : sig = CallSig.c 1 1 144 .sysv := Option.some.inj (hsig.symm.trans (callConvToCallSig?_cc1_1 _ _))
          subst hsigEq
          have hEq : pl.resolveTarget (.atom { unit := "std", idx := 45 } 0) 0 = pl.atomAddr { unit := "std", idx := 45 } := by
            simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]; rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.add_zero]
          rw [hEq]; exact ⟨by simp [LinkPlacement.isUndefWeakTarget], hCallFl spec hcall⟩
        · dsimp only at hcc hsig hcall ⊢
          have hccEq : calleeCc = ccOutlineAtomic2 := Option.some.inj (hcc.symm.trans rfl)
          subst hccEq
          have hsigEq : sig = CallSig.c 2 1 0 .sysv := Option.some.inj (hsig.symm.trans (callConvToCallSig?_ccOutlineAtomic2 _ _))
          subst hsigEq
          have hEq : pl.resolveTarget (.sym "__aarch64_swp4_rel" false) 0 = pl.symAddr "__aarch64_swp4_rel" := by
            simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]; rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
          rw [hEq]; exact hCallSwp spec hcall)
      (by intro d hd; simp [stdoutRefFlush_hints] at hd)
      (fun d => d.stackNeed)
      (by intro d hd; simp [stdoutRefFlush_hints] at hd)
      (by intro d _ _ _ _ hd; simp [stdoutRefFlush_hints] at hd)
      (by intro d hd; simp [stdoutRefFlush_hints] at hd)
      (by
        intro d hd
        simp only [stdoutRefFlush_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        subst hd; dsimp only
        simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.add_zero]
        exact hTls)).forget
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      stdoutRefFlush_l2 stdoutRefFlush_l1 :=
    checkRaise_sound_term arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      stdoutRefFlush_l1 stdoutRefFlush_l2 {} (by intro _ _ h; cases h) (by intro _ _ h; cases h)
      stdoutRefFlush_cert2
  exact Arm64AbiLowerSoundTermTpidrDfrac.of_refines stdoutRefFlush_l2_allocas Entails.rfl hRef hL1

end VerifiedLibraries.RustStd

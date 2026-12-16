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
public import VerifiedLibraries.RustStd.Generated.Io.StdoutBufV4
import VerifiedLibraries.RustStd.Proofs.Io.StdoutV4Helpers

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L2 ProofLib.Arm64.V4

/-! ## 1. `std::io::stdio::stdout()` (Fast Path `COMPLETE`) -/

private theorem stdoutFast_l2_allocas : stdoutFast_l2.allocas = stdoutFast_l1.allocas := rfl

public theorem stdoutFast_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (hCode : ctx ⊢ CodeAtomLoaded rNvNtNtCsiKaSbYLw9fL_3std2io5stdio6stdoutAtom pl)
    (hSymGlob : envCtx.symAddr 0 = pl.atomAddr rNvNtNtCsiKaSbYLw9fL_3std2io5stdio6STDOUTAtom.id) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr rNvNtNtCsiKaSbYLw9fL_3std2io5stdio6stdoutAtom.id) ctx envCtx
      cc0_1 0 .sysv stdoutFast_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded rNvNtNtCsiKaSbYLw9fL_3std2io5stdio6stdoutAtom stdoutFast_hints pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp)
      (StdoutV4.atomLiveVeneersLoaded_of_allowed rNvNtNtCsiKaSbYLw9fL_3std2io5stdio6stdoutAtom stdoutFast_hints pl [] (by decide) (by intro _ h; cases h))
  have hL1 : Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr rNvNtNtCsiKaSbYLw9fL_3std2io5stdio6stdoutAtom.id) ctx envCtx
      cc0_1 (stdoutFast_hints.frameSize + 0) .sysv stdoutFast_l1 :=
    (arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit rNvNtNtCsiKaSbYLw9fL_3std2io5stdio6stdoutAtom pl ctx
      rustStdCallConvTable cc0_1 stdoutFast_hints stdoutFast_l1 envCtx 0 (fun _ => 0)
      rfl (fun _ h => h) (by decide) hCode hVen stdoutFast_cert1
      (by intro d hd; simp [stdoutFast_hints] at hd)
      (by intro d _ _ _ hd; simp [stdoutFast_hints] at hd)
      (by
        intro d hd
        simp only [stdoutFast_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl <;> dsimp only
        · rw [hSymGlob]; simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
          rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; rfl
        · rw [hSymGlob]; simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
          rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; rfl)).forget
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      stdoutFast_l2 stdoutFast_l1 :=
    checkRaise_sound_term arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      stdoutFast_l1 stdoutFast_l2 {} (by intro _ _ h; cases h) (by intro _ _ h; cases h)
      stdoutFast_cert2
  exact Arm64AbiLowerSoundTermNoTpidr.of_refines stdoutFast_l2_allocas Entails.rfl hRef hL1

/-! ## 2. `std::io::stdio::stdout()` (Full Path Including First Initialization) -/

private theorem stdoutFull_l2_allocas : stdoutFull_l2.allocas = stdoutFull_l1.allocas := rfl

public theorem stdoutFull_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx} (initStackNeed : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded rNvNtNtCsiKaSbYLw9fL_3std2io5stdio6stdoutAtom pl)
    (hVen_init : pl.veneerAt rNvNtNtCsiKaSbYLw9fL_3std2io5stdio6stdoutAtom.id 0x24 = none)
    (hSymGlob : envCtx.symAddr 0 = pl.atomAddr rNvNtNtCsiKaSbYLw9fL_3std2io5stdio6STDOUTAtom.id)
    (hCallInit : ∀ spec, envCtx.calls 1 (ccId_gpr 0 0) spec →
      ctx ⊢ FnSpecAt onExit (pl.atomAddr rINvMNtNtCsiKaSbYLw9fL_3std4sync9once_lockINtB3_8OnceLockINtNtB5_14reentrant_lock13ReentrantLockINtNtCs2kXltWtc1W_4core4cell7RefCellINtNtNtNtB7_2io8buffered10linewriter10LineWriterNtNtB2d_5stdio9StdoutRawEEEE10initializeNCINvB2_11get_or_initNCNvB2U_6stdout0E0zEB7Atom.id) (V4CallSpec.toCallSpec (CallSig.c 0 0 initStackNeed .sysv) spec)) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr rNvNtNtCsiKaSbYLw9fL_3std2io5stdio6stdoutAtom.id) ctx envCtx
      cc0_1 (16 + initStackNeed) .sysv stdoutFull_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded rNvNtNtCsiKaSbYLw9fL_3std2io5stdio6stdoutAtom stdoutFull_hints pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp)
      (StdoutV4.atomLiveVeneersLoaded_of_allowed rNvNtNtCsiKaSbYLw9fL_3std2io5stdio6stdoutAtom stdoutFull_hints pl [0x24] (by decide)
        (by intro off hoff; simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff; subst hoff; exact hVen_init))
  have hL1 : Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr rNvNtNtCsiKaSbYLw9fL_3std2io5stdio6stdoutAtom.id) ctx envCtx
      cc0_1 (stdoutFull_hints.frameSize + initStackNeed) .sysv stdoutFull_l1 :=
    (arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit rNvNtNtCsiKaSbYLw9fL_3std2io5stdio6stdoutAtom pl ctx
      rustStdCallConvTable cc0_1 stdoutFull_hints stdoutFull_l1 envCtx initStackNeed (fun _ => initStackNeed)
      rfl (fun _ h => h) (by decide) hCode hVen stdoutFull_cert1
      (by intro d _; exact Nat.le_refl initStackNeed)
      (by
        intro desc calleeCc sig spec hmem hcc hsig hcall
        simp only [stdoutFull_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        subst hmem; dsimp only at hcc hsig hcall ⊢
        have hccEq : calleeCc = cc0_0 := Option.some.inj (hcc.symm.trans rfl)
        subst hccEq
        have hsigEq : sig = CallSig.c 0 0 initStackNeed .sysv := Option.some.inj (hsig.symm.trans (callConvToCallSig?_cc0_0 _ _))
        subst hsigEq
        refine ⟨rfl, ?_⟩
        have hEq : pl.resolveTarget (.atom { unit := "std", idx := 0 } 0) 0 = pl.atomAddr rINvMNtNtCsiKaSbYLw9fL_3std4sync9once_lockINtB3_8OnceLockINtNtB5_14reentrant_lock13ReentrantLockINtNtCs2kXltWtc1W_4core4cell7RefCellINtNtNtNtB7_2io8buffered10linewriter10LineWriterNtNtB2d_5stdio9StdoutRawEEEE10initializeNCINvB2_11get_or_initNCNvB2U_6stdout0E0zEB7Atom.id := by simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]; rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; rfl
        rw [hEq]; exact hCallInit spec hcall)
      (by
        intro d hd
        simp only [stdoutFull_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl <;> dsimp only
        · rw [hSymGlob]; simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
          rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; rfl
        · rw [hSymGlob]; simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
          rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; rfl)).forget
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      stdoutFull_l2 stdoutFull_l1 :=
    checkRaise_sound_term arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      stdoutFull_l1 stdoutFull_l2 {} (by intro _ _ h; cases h) (by intro _ _ h; cases h)
      stdoutFull_cert2
  exact Arm64AbiLowerSoundTermNoTpidr.of_refines stdoutFull_l2_allocas Entails.rfl hRef hL1

/-! ## 3. `BufWriter<StdoutRaw>::write_all_cold` (Empty Buffer Fast Path) -/

private theorem stdoutWriteAllCold_l2_allocas : stdoutWriteAllCold_l2.allocas = stdoutWriteAllCold_l1.allocas := rfl

public theorem stdoutWriteAllCold_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (hCode : ctx ⊢ CodeAtomLoaded rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE14write_all_coldBaAtom pl)
    (hVen_fl : pl.veneerAt rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE14write_all_coldBaAtom.id 0x34 = none)
    (hVen_uw : pl.veneerAt rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE14write_all_coldBaAtom.id 0x98 = none)
    (hCallFlush : ∀ spec, envCtx.calls 0 (ccId_gpr 1 1) spec →
      ctx ⊢ FnSpecAt onExit (pl.atomAddr rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom.id) (V4CallSpec.toCallSpec (CallSig.c 1 1 144 .sysv) spec))
    (hCallUw : ∀ spec, envCtx.calls 2 (ccId_gpr 2 1) spec →
      ctx ⊢ FnSpecAt onExit (pl.atomAddr rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBaAtom.id) (V4CallSpec.toCallSpec (CallSig.c 2 1 144 .sysv) spec)) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE14write_all_coldBaAtom.id) ctx envCtx
      cc3_1 192 .sysv stdoutWriteAllCold_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE14write_all_coldBaAtom stdoutWriteAllCold_hints pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp)
      (StdoutV4.atomLiveVeneersLoaded_of_allowed rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE14write_all_coldBaAtom stdoutWriteAllCold_hints pl [0x34, 0x98] (by decide)
        (by intro off hoff; simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff; rcases hoff with rfl | rfl; exact hVen_fl; exact hVen_uw))
  let cs : Arm64AtomCalleeDesc → Nat := fun d => match d.sym with | 2 => 144 | _ => d.stackNeed
  have hL1 : Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE14write_all_coldBaAtom.id) ctx envCtx
      cc3_1 (stdoutWriteAllCold_hints.frameSize + 144) .sysv stdoutWriteAllCold_l1 :=
    (arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE14write_all_coldBaAtom pl ctx
      rustStdCallConvTable cc3_1 stdoutWriteAllCold_hints stdoutWriteAllCold_l1 envCtx 144 cs
      rfl (fun _ h => h) (by decide) hCode hVen stdoutWriteAllCold_cert1
      (by intro d hd; simp only [stdoutWriteAllCold_hints, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl <;> decide)
      (by
        intro desc calleeCc sig spec hmem hcc hsig hcall
        simp only [stdoutWriteAllCold_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl <;> dsimp only [cs] at hcc hsig hcall ⊢
        · have hccEq : calleeCc = cc1_1 := Option.some.inj (hcc.symm.trans rfl)
          subst hccEq
          have hsigEq : sig = CallSig.c 1 1 144 .sysv := Option.some.inj (hsig.symm.trans (callConvToCallSig?_cc1_1 _ _))
          subst hsigEq
          refine ⟨rfl, ?_⟩
          have hEq : pl.resolveTarget (.atom { unit := "std", idx := 45 } 0) 0 = pl.atomAddr rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom.id := by simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]; rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; rfl
          rw [hEq]; exact hCallFlush spec hcall
        · have hccEq : calleeCc = cc2_1 := Option.some.inj (hcc.symm.trans rfl)
          subst hccEq
          have hsigEq : sig = CallSig.c 2 1 144 .sysv := Option.some.inj (hsig.symm.trans (callConvToCallSig?_cc2_1 _ _))
          subst hsigEq
          refine ⟨rfl, ?_⟩
          have hEq : pl.resolveTarget (.atom { unit := "std", idx := 92 } 0) 0 = pl.atomAddr rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBaAtom.id := by simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]; rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; rfl
          rw [hEq]; exact hCallUw spec hcall)
      (by intro d hd; simp [stdoutWriteAllCold_hints] at hd)).forget
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      stdoutWriteAllCold_l2 stdoutWriteAllCold_l1 :=
    checkRaise_sound_term arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      stdoutWriteAllCold_l1 stdoutWriteAllCold_l2 {} (by intro _ _ h; cases h) (by intro _ _ h; cases h)
      stdoutWriteAllCold_cert2
  exact Arm64AbiLowerSoundTermNoTpidr.of_refines stdoutWriteAllCold_l2_allocas Entails.rfl hRef hL1

/-! ## 4. `<Stdout as Write>::write_all` -/

@[expose] public def stdoutWrapperChunks : List FrameChunk :=
  [.localAlloca 0 16, .saved, .saved]

private theorem stdoutWriteAll_l2_allocas : stdoutWriteAll_l2.allocas = stdoutWriteAll_l1.allocas := rfl

public theorem stdoutWriteAll_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (hCode : ctx ⊢ CodeAtomLoaded rNvXse_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_6StdoutNtB7_5Write9write_allAtom pl)
    (hVen_call : pl.veneerAt rNvXse_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_6StdoutNtB7_5Write9write_allAtom.id 0x14 = none)
    (hCallRef : ∀ spec, envCtx.calls 0 (ccId_gpr 3 1) spec →
      pl.isUndefWeakTarget (.sym "_RNvXsf_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StdoutNtB7_5Write9write_all" false) = false ∧
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_RNvXsf_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StdoutNtB7_5Write9write_all") (V4CallSpec.toCallSpec (CallSig.c 3 1 352 .sysv) spec)) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr rNvXse_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_6StdoutNtB7_5Write9write_allAtom.id) ctx envCtx
      cc3_1 384 .sysv (FrameChunksAbLayout 32 stdoutWrapperChunks) stdoutWriteAll_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded rNvXse_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_6StdoutNtB7_5Write9write_allAtom stdoutWriteAll_hints pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp)
      (StdoutV4.atomLiveVeneersLoaded_of_allowed rNvXse_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_6StdoutNtB7_5Write9write_allAtom stdoutWriteAll_hints pl [0x14] (by decide)
        (by intro off hoff; simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff; subst hoff; exact hVen_call))
  have hL1 : Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr rNvXse_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_6StdoutNtB7_5Write9write_allAtom.id) ctx envCtx
      cc3_1 (stdoutWriteAll_hints.frameSize + 352) .sysv
      (FrameChunksAbLayout stdoutWriteAll_hints.frameSize stdoutWriteAll_hints.chunks) stdoutWriteAll_l1 :=
    arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit rNvXse_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_6StdoutNtB7_5Write9write_allAtom pl ctx
      rustStdCallConvTable cc3_1 stdoutWriteAll_hints stdoutWriteAll_l1 envCtx 352 (fun d => d.stackNeed)
      rfl (fun _ h => h) (by decide) hCode hVen stdoutWriteAll_cert1
      (by intro d hd; simp only [stdoutWriteAll_hints, List.mem_cons, List.not_mem_nil, or_false] at hd; subst hd; decide)
      (by
        intro desc calleeCc sig spec hmem hcc hsig hcall
        simp only [stdoutWriteAll_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        subst hmem; dsimp only at hcc hsig hcall ⊢
        have hccEq : calleeCc = cc3_1 := Option.some.inj (hcc.symm.trans rfl)
        subst hccEq
        have hsigEq : sig = CallSig.c 3 1 352 .sysv := Option.some.inj (hsig.symm.trans (callConvToCallSig?_cc3_1 _ _))
        subst hsigEq
        have hEq : pl.resolveTarget (.sym "_RNvXsf_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StdoutNtB7_5Write9write_all" false) 0 = pl.symAddr "_RNvXsf_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StdoutNtB7_5Write9write_all" := by simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]; rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        rw [hEq]; exact hCallRef spec hcall)
      (by intro d hd; simp [stdoutWriteAll_hints] at hd)
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      stdoutWriteAll_l2 stdoutWriteAll_l1 :=
    checkRaise_sound_term arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      stdoutWriteAll_l1 stdoutWriteAll_l2 {} (by intro _ _ h; cases h) (by intro _ _ h; cases h)
      stdoutWriteAll_cert2
  exact Arm64AbiLowerSoundTermNoTpidrWith.of_refines stdoutWriteAll_l2_allocas Entails.rfl hRef hL1

/-! ## 5. `<Stdout as Write>::flush` -/

private theorem stdoutFlush_l2_allocas : stdoutFlush_l2.allocas = stdoutFlush_l1.allocas := rfl

public theorem stdoutFlush_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (hCode : ctx ⊢ CodeAtomLoaded rNvXse_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_6StdoutNtB7_5Write5flushAtom pl)
    (hVen_call : pl.veneerAt rNvXse_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_6StdoutNtB7_5Write5flushAtom.id 0x14 = none)
    (hCallRef : ∀ spec, envCtx.calls 0 (ccId_gpr 1 1) spec →
      pl.isUndefWeakTarget (.sym "_RNvXsf_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StdoutNtB7_5Write5flush" false) = false ∧
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_RNvXsf_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StdoutNtB7_5Write5flush") (V4CallSpec.toCallSpec (CallSig.c 1 1 208 .sysv) spec)) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr rNvXse_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_6StdoutNtB7_5Write5flushAtom.id) ctx envCtx
      cc1_1 240 .sysv (FrameChunksAbLayout 32 stdoutWrapperChunks) stdoutFlush_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded rNvXse_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_6StdoutNtB7_5Write5flushAtom stdoutFlush_hints pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp)
      (StdoutV4.atomLiveVeneersLoaded_of_allowed rNvXse_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_6StdoutNtB7_5Write5flushAtom stdoutFlush_hints pl [0x14] (by decide)
        (by intro off hoff; simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff; subst hoff; exact hVen_call))
  have hL1 : Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr rNvXse_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_6StdoutNtB7_5Write5flushAtom.id) ctx envCtx
      cc1_1 (stdoutFlush_hints.frameSize + 208) .sysv
      (FrameChunksAbLayout stdoutFlush_hints.frameSize stdoutFlush_hints.chunks) stdoutFlush_l1 :=
    arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit rNvXse_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_6StdoutNtB7_5Write5flushAtom pl ctx
      rustStdCallConvTable cc1_1 stdoutFlush_hints stdoutFlush_l1 envCtx 208 (fun _ => 208)
      rfl (fun _ h => h) (by decide) hCode hVen stdoutFlush_cert1
      (by intro d _; exact Nat.le_refl 208)
      (by
        intro desc calleeCc sig spec hmem hcc hsig hcall
        simp only [stdoutFlush_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        subst hmem; dsimp only at hcc hsig hcall ⊢
        have hccEq : calleeCc = cc1_1 := Option.some.inj (hcc.symm.trans rfl)
        subst hccEq
        have hsigEq : sig = CallSig.c 1 1 208 .sysv := Option.some.inj (hsig.symm.trans (callConvToCallSig?_cc1_1 _ _))
        subst hsigEq
        have hEq : pl.resolveTarget (.sym "_RNvXsf_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StdoutNtB7_5Write5flush" false) 0 = pl.symAddr "_RNvXsf_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StdoutNtB7_5Write5flush" := by simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]; rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        rw [hEq]; exact hCallRef spec hcall)
      (by intro d hd; simp [stdoutFlush_hints] at hd)
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      stdoutFlush_l2 stdoutFlush_l1 :=
    checkRaise_sound_term arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      stdoutFlush_l1 stdoutFlush_l2 {} (by intro _ _ h; cases h) (by intro _ _ h; cases h)
      stdoutFlush_cert2
  exact Arm64AbiLowerSoundTermNoTpidrWith.of_refines stdoutFlush_l2_allocas Entails.rfl hRef hL1

end VerifiedLibraries.RustStd

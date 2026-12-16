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
public import VerifiedLibraries.RustStd.Generated.Io.StdoutCleanupV4
import VerifiedLibraries.RustStd.Proofs.Io.StdoutV4Helpers

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L2 ProofLib.Arm64.V4

/-! ## 1. `cleanup` `Once::call_once_force` Closure -/

private theorem stdoutCleanupClosure_l2_allocas : stdoutCleanupClosure_l2.allocas = stdoutCleanupClosure_l1.allocas := rfl

public theorem stdoutCleanupClosure_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (hCode : ctx ⊢ CodeAtomLoaded rNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockINtNtBa_14reentrant_lock13ReentrantLockINtNtCs2kXltWtc1W_4core4cell7RefCellINtNtNtNtBc_2io8buffered10linewriter10LineWriterNtNtB30_5stdio9StdoutRawEEEE10initializeNCINvB1a_11get_or_initNCNvB3H_7cleanup0E0zE0E0BcAtom pl) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr rNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockINtNtBa_14reentrant_lock13ReentrantLockINtNtCs2kXltWtc1W_4core4cell7RefCellINtNtNtNtBc_2io8buffered10linewriter10LineWriterNtNtB30_5stdio9StdoutRawEEEE10initializeNCINvB1a_11get_or_initNCNvB3H_7cleanup0E0zE0E0BcAtom.id) ctx envCtx
      cc1_0 0 .sysv stdoutCleanupClosure_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded rNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockINtNtBa_14reentrant_lock13ReentrantLockINtNtCs2kXltWtc1W_4core4cell7RefCellINtNtNtNtBc_2io8buffered10linewriter10LineWriterNtNtB30_5stdio9StdoutRawEEEE10initializeNCINvB1a_11get_or_initNCNvB3H_7cleanup0E0zE0E0BcAtom stdoutCleanupClosure_hints pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp)
      (StdoutV4.atomLiveVeneersLoaded_of_allowed rNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockINtNtBa_14reentrant_lock13ReentrantLockINtNtCs2kXltWtc1W_4core4cell7RefCellINtNtNtNtBc_2io8buffered10linewriter10LineWriterNtNtB30_5stdio9StdoutRawEEEE10initializeNCINvB1a_11get_or_initNCNvB3H_7cleanup0E0zE0E0BcAtom stdoutCleanupClosure_hints pl [] (by decide) (by intro _ h; cases h))
  have hL1 : Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr rNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockINtNtBa_14reentrant_lock13ReentrantLockINtNtCs2kXltWtc1W_4core4cell7RefCellINtNtNtNtBc_2io8buffered10linewriter10LineWriterNtNtB30_5stdio9StdoutRawEEEE10initializeNCINvB1a_11get_or_initNCNvB3H_7cleanup0E0zE0E0BcAtom.id) ctx envCtx
      cc1_0 (stdoutCleanupClosure_hints.frameSize + 0) .sysv stdoutCleanupClosure_l1 :=
    (arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit rNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockINtNtBa_14reentrant_lock13ReentrantLockINtNtCs2kXltWtc1W_4core4cell7RefCellINtNtNtNtBc_2io8buffered10linewriter10LineWriterNtNtB30_5stdio9StdoutRawEEEE10initializeNCINvB1a_11get_or_initNCNvB3H_7cleanup0E0zE0E0BcAtom pl ctx
      rustStdCallConvTable cc1_0 stdoutCleanupClosure_hints stdoutCleanupClosure_l1 envCtx 0 (fun _ => 0)
      rfl (fun _ h => h) (by decide) hCode hVen stdoutCleanupClosure_cert1
      (by intro d hd; simp [stdoutCleanupClosure_hints] at hd)
      (by intro d _ _ _ hd; simp [stdoutCleanupClosure_hints] at hd)
      (by intro d hd; simp [stdoutCleanupClosure_hints] at hd)).forget
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      stdoutCleanupClosure_l2 stdoutCleanupClosure_l1 :=
    checkRaise_sound_term arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      stdoutCleanupClosure_l1 stdoutCleanupClosure_l2 {} (by intro _ _ h; cases h) (by intro _ _ h; cases h)
      stdoutCleanupClosure_cert2
  exact Arm64AbiLowerSoundTermNoTpidr.of_refines stdoutCleanupClosure_l2_allocas Entails.rfl hRef hL1

/-! ## 2. `cleanup` `FnOnce::call_once` Vtable Shim -/

private theorem stdoutCleanupVtableShim_l2_allocas : stdoutCleanupVtableShim_l2.allocas = stdoutCleanupVtableShim_l1.allocas := rfl

public theorem stdoutCleanupVtableShim_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (hCode : ctx ⊢ CodeAtomLoaded rNSNvYNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtBd_4Once15call_once_forceNCINvMNtBf_9once_lockINtB1g_8OnceLockINtNtBf_14reentrant_lock13ReentrantLockINtNtCs2kXltWtc1W_4core4cell7RefCellINtNtNtNtBh_2io8buffered10linewriter10LineWriterNtNtB35_5stdio9StdoutRawEEEE10initializeNCINvB1f_11get_or_initNCNvB3M_7cleanup0E0zE0E0INtNtNtB2t_3ops8function6FnOnceTRNtBd_9OnceStateEE9call_once6vtableBhAtom pl) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr rNSNvYNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtBd_4Once15call_once_forceNCINvMNtBf_9once_lockINtB1g_8OnceLockINtNtBf_14reentrant_lock13ReentrantLockINtNtCs2kXltWtc1W_4core4cell7RefCellINtNtNtNtBh_2io8buffered10linewriter10LineWriterNtNtB35_5stdio9StdoutRawEEEE10initializeNCINvB1f_11get_or_initNCNvB3M_7cleanup0E0zE0E0INtNtNtB2t_3ops8function6FnOnceTRNtBd_9OnceStateEE9call_once6vtableBhAtom.id) ctx envCtx
      cc1_0 0 .sysv stdoutCleanupVtableShim_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded rNSNvYNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtBd_4Once15call_once_forceNCINvMNtBf_9once_lockINtB1g_8OnceLockINtNtBf_14reentrant_lock13ReentrantLockINtNtCs2kXltWtc1W_4core4cell7RefCellINtNtNtNtBh_2io8buffered10linewriter10LineWriterNtNtB35_5stdio9StdoutRawEEEE10initializeNCINvB1f_11get_or_initNCNvB3M_7cleanup0E0zE0E0INtNtNtB2t_3ops8function6FnOnceTRNtBd_9OnceStateEE9call_once6vtableBhAtom stdoutCleanupVtableShim_hints pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp)
      (StdoutV4.atomLiveVeneersLoaded_of_allowed rNSNvYNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtBd_4Once15call_once_forceNCINvMNtBf_9once_lockINtB1g_8OnceLockINtNtBf_14reentrant_lock13ReentrantLockINtNtCs2kXltWtc1W_4core4cell7RefCellINtNtNtNtBh_2io8buffered10linewriter10LineWriterNtNtB35_5stdio9StdoutRawEEEE10initializeNCINvB1f_11get_or_initNCNvB3M_7cleanup0E0zE0E0INtNtNtB2t_3ops8function6FnOnceTRNtBd_9OnceStateEE9call_once6vtableBhAtom stdoutCleanupVtableShim_hints pl [] (by decide) (by intro _ h; cases h))
  have hL1 : Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr rNSNvYNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtBd_4Once15call_once_forceNCINvMNtBf_9once_lockINtB1g_8OnceLockINtNtBf_14reentrant_lock13ReentrantLockINtNtCs2kXltWtc1W_4core4cell7RefCellINtNtNtNtBh_2io8buffered10linewriter10LineWriterNtNtB35_5stdio9StdoutRawEEEE10initializeNCINvB1f_11get_or_initNCNvB3M_7cleanup0E0zE0E0INtNtNtB2t_3ops8function6FnOnceTRNtBd_9OnceStateEE9call_once6vtableBhAtom.id) ctx envCtx
      cc1_0 (stdoutCleanupVtableShim_hints.frameSize + 0) .sysv stdoutCleanupVtableShim_l1 :=
    (arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit rNSNvYNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtBd_4Once15call_once_forceNCINvMNtBf_9once_lockINtB1g_8OnceLockINtNtBf_14reentrant_lock13ReentrantLockINtNtCs2kXltWtc1W_4core4cell7RefCellINtNtNtNtBh_2io8buffered10linewriter10LineWriterNtNtB35_5stdio9StdoutRawEEEE10initializeNCINvB1f_11get_or_initNCNvB3M_7cleanup0E0zE0E0INtNtNtB2t_3ops8function6FnOnceTRNtBd_9OnceStateEE9call_once6vtableBhAtom pl ctx
      rustStdCallConvTable cc1_0 stdoutCleanupVtableShim_hints stdoutCleanupVtableShim_l1 envCtx 0 (fun _ => 0)
      rfl (fun _ h => h) (by decide) hCode hVen stdoutCleanupVtableShim_cert1
      (by intro d hd; simp [stdoutCleanupVtableShim_hints] at hd)
      (by intro d _ _ _ hd; simp [stdoutCleanupVtableShim_hints] at hd)
      (by intro d hd; simp [stdoutCleanupVtableShim_hints] at hd)).forget
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      stdoutCleanupVtableShim_l2 stdoutCleanupVtableShim_l1 :=
    checkRaise_sound_term arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      stdoutCleanupVtableShim_l1 stdoutCleanupVtableShim_l2 {} (by intro _ _ h; cases h) (by intro _ _ h; cases h)
      stdoutCleanupVtableShim_cert2
  exact Arm64AbiLowerSoundTermNoTpidr.of_refines stdoutCleanupVtableShim_l2_allocas Entails.rfl hRef hL1

/-! ## 3. `OnceLock<Stdout>::initialize` (`cleanup`, Fast Path `COMPLETE`) -/

private theorem stdoutCleanupInitFast_l2_allocas : stdoutCleanupInitFast_l2.allocas = stdoutCleanupInitFast_l1.allocas := rfl

public theorem stdoutCleanupInitFast_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (hCode : ctx ⊢ CodeAtomLoaded rINvMNtNtCsiKaSbYLw9fL_3std4sync9once_lockINtB3_8OnceLockINtNtB5_14reentrant_lock13ReentrantLockINtNtCs2kXltWtc1W_4core4cell7RefCellINtNtNtNtB7_2io8buffered10linewriter10LineWriterNtNtB2d_5stdio9StdoutRawEEEE10initializeNCINvB2_11get_or_initNCNvB2U_7cleanup0E0zEB7Atom pl)
    (hSymGlob : envCtx.symAddr 0 = pl.atomAddr rNvNtNtCsiKaSbYLw9fL_3std2io5stdio6STDOUTAtom.id) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr rINvMNtNtCsiKaSbYLw9fL_3std4sync9once_lockINtB3_8OnceLockINtNtB5_14reentrant_lock13ReentrantLockINtNtCs2kXltWtc1W_4core4cell7RefCellINtNtNtNtB7_2io8buffered10linewriter10LineWriterNtNtB2d_5stdio9StdoutRawEEEE10initializeNCINvB2_11get_or_initNCNvB2U_7cleanup0E0zEB7Atom.id) ctx envCtx
      cc1_0 0 .sysv stdoutCleanupInitFast_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded rINvMNtNtCsiKaSbYLw9fL_3std4sync9once_lockINtB3_8OnceLockINtNtB5_14reentrant_lock13ReentrantLockINtNtCs2kXltWtc1W_4core4cell7RefCellINtNtNtNtB7_2io8buffered10linewriter10LineWriterNtNtB2d_5stdio9StdoutRawEEEE10initializeNCINvB2_11get_or_initNCNvB2U_7cleanup0E0zEB7Atom stdoutCleanupInitFast_hints pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp)
      (StdoutV4.atomLiveVeneersLoaded_of_allowed rINvMNtNtCsiKaSbYLw9fL_3std4sync9once_lockINtB3_8OnceLockINtNtB5_14reentrant_lock13ReentrantLockINtNtCs2kXltWtc1W_4core4cell7RefCellINtNtNtNtB7_2io8buffered10linewriter10LineWriterNtNtB2d_5stdio9StdoutRawEEEE10initializeNCINvB2_11get_or_initNCNvB2U_7cleanup0E0zEB7Atom stdoutCleanupInitFast_hints pl [] (by decide) (by intro _ h; cases h))
  have hL1 : Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr rINvMNtNtCsiKaSbYLw9fL_3std4sync9once_lockINtB3_8OnceLockINtNtB5_14reentrant_lock13ReentrantLockINtNtCs2kXltWtc1W_4core4cell7RefCellINtNtNtNtB7_2io8buffered10linewriter10LineWriterNtNtB2d_5stdio9StdoutRawEEEE10initializeNCINvB2_11get_or_initNCNvB2U_7cleanup0E0zEB7Atom.id) ctx envCtx
      cc1_0 (stdoutCleanupInitFast_hints.frameSize + 0) .sysv stdoutCleanupInitFast_l1 :=
    (arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit rINvMNtNtCsiKaSbYLw9fL_3std4sync9once_lockINtB3_8OnceLockINtNtB5_14reentrant_lock13ReentrantLockINtNtCs2kXltWtc1W_4core4cell7RefCellINtNtNtNtB7_2io8buffered10linewriter10LineWriterNtNtB2d_5stdio9StdoutRawEEEE10initializeNCINvB2_11get_or_initNCNvB2U_7cleanup0E0zEB7Atom pl ctx
      rustStdCallConvTable cc1_0 stdoutCleanupInitFast_hints stdoutCleanupInitFast_l1 envCtx 0 (fun _ => 0)
      rfl (fun _ h => h) (by decide) hCode hVen stdoutCleanupInitFast_cert1
      (by intro d hd; simp [stdoutCleanupInitFast_hints] at hd)
      (by intro d _ _ _ hd; simp [stdoutCleanupInitFast_hints] at hd)
      (by
        intro d hd
        simp only [stdoutCleanupInitFast_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        subst hd; dsimp only
        rw [hSymGlob]
        simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; rfl)).forget
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      stdoutCleanupInitFast_l2 stdoutCleanupInitFast_l1 :=
    checkRaise_sound_term arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      stdoutCleanupInitFast_l1 stdoutCleanupInitFast_l2 {} (by intro _ _ h; cases h) (by intro _ _ h; cases h)
      stdoutCleanupInitFast_cert2
  exact Arm64AbiLowerSoundTermNoTpidr.of_refines stdoutCleanupInitFast_l2_allocas Entails.rfl hRef hL1

/-! ## 4. `core::ptr::drop_glue<LineWriter<StdoutRaw>>` -/

@[expose] public def dropGlueLineWriterChunks : List FrameChunk :=
  [.localAlloca 0 16, .saved, .saved, .saved, .saved]

private theorem dropGlueLineWriter_l2_allocas : dropGlueLineWriter_l2.allocas = dropGlueLineWriter_l1.allocas := rfl

public theorem dropGlueLineWriter_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx} (freeStackNeed : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtNtNtCsiKaSbYLw9fL_3std2io8buffered10linewriter10LineWriterNtNtBH_5stdio9StdoutRawEEBJAtom pl)
    (hVen_flush : pl.veneerAt rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtNtNtCsiKaSbYLw9fL_3std2io8buffered10linewriter10LineWriterNtNtBH_5stdio9StdoutRawEEBJAtom.id 0x20 = none)
    (hVen_dealloc : pl.veneerAt rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtNtNtCsiKaSbYLw9fL_3std2io8buffered10linewriter10LineWriterNtNtBH_5stdio9StdoutRawEEBJAtom.id 0x68 = none)
    (hCallFlush : ∀ spec, envCtx.calls 0 (ccId_gpr 1 1) spec →
      ctx ⊢ FnSpecAt onExit (pl.atomAddr rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom.id) (V4CallSpec.toCallSpec (CallSig.c 1 1 144 .sysv) spec))
    (hCallDealloc : ∀ spec, envCtx.calls 1 (ccId_gpr 3 0) spec →
      pl.isUndefWeakTarget (.sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) = false ∧
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc") (V4CallSpec.toCallSpec (CallSig.c 3 0 freeStackNeed .sysv) spec)) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtNtNtCsiKaSbYLw9fL_3std2io8buffered10linewriter10LineWriterNtNtBH_5stdio9StdoutRawEEBJAtom.id) ctx envCtx
      cc1_0 (48 + Nat.max 144 freeStackNeed) .sysv (FrameChunksAbLayout 48 dropGlueLineWriterChunks) dropGlueLineWriter_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtNtNtCsiKaSbYLw9fL_3std2io8buffered10linewriter10LineWriterNtNtBH_5stdio9StdoutRawEEBJAtom dropGlueLineWriter_hints pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp)
      (StdoutV4.atomLiveVeneersLoaded_of_allowed rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtNtNtCsiKaSbYLw9fL_3std2io8buffered10linewriter10LineWriterNtNtBH_5stdio9StdoutRawEEBJAtom dropGlueLineWriter_hints pl [0x20, 0x68] (by decide)
        (by intro off hoff; simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff; rcases hoff with rfl | rfl; exact hVen_flush; exact hVen_dealloc))
  let cs : Arm64AtomCalleeDesc → Nat := fun d => match d.sym with | 1 => freeStackNeed | _ => 144
  have hL1 : Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtNtNtCsiKaSbYLw9fL_3std2io8buffered10linewriter10LineWriterNtNtBH_5stdio9StdoutRawEEBJAtom.id) ctx envCtx
      cc1_0 (dropGlueLineWriter_hints.frameSize + Nat.max 144 freeStackNeed) .sysv
      (FrameChunksAbLayout dropGlueLineWriter_hints.frameSize dropGlueLineWriter_hints.chunks) dropGlueLineWriter_l1 :=
    arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtNtNtCsiKaSbYLw9fL_3std2io8buffered10linewriter10LineWriterNtNtBH_5stdio9StdoutRawEEBJAtom pl ctx
      rustStdCallConvTable cc1_0 dropGlueLineWriter_hints dropGlueLineWriter_l1 envCtx (Nat.max 144 freeStackNeed) cs
      rfl (fun _ h => h) (by decide) hCode hVen dropGlueLineWriter_cert1
      (by
        intro d hd
        simp only [dropGlueLineWriter_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl
        · exact Nat.le_max_left _ _
        · exact Nat.le_max_right _ _)
      (by
        intro desc calleeCc sig spec hmem hcc hsig hcall
        simp only [dropGlueLineWriter_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl <;> dsimp only [cs] at hcc hsig hcall ⊢
        · have hccEq : calleeCc = cc1_1 := Option.some.inj (hcc.symm.trans rfl)
          subst hccEq
          have hsigEq : sig = CallSig.c 1 1 144 .sysv := Option.some.inj (hsig.symm.trans (callConvToCallSig?_cc1_1 _ _))
          subst hsigEq
          refine ⟨rfl, ?_⟩
          have hEq : pl.resolveTarget (.atom { unit := "std", idx := 45 } 0) 0 = pl.atomAddr rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom.id := by simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]; rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; rfl
          rw [hEq]; exact hCallFlush spec hcall
        · have hccEq : calleeCc = cc3_0 := Option.some.inj (hcc.symm.trans rfl)
          subst hccEq
          have hsigEq : sig = CallSig.c 3 0 freeStackNeed .sysv := Option.some.inj (hsig.symm.trans (callConvToCallSig?_cc3_0 _ _))
          subst hsigEq
          have hEq : pl.resolveTarget (.sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 0 = pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" := by simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]; rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
          rw [hEq]; exact hCallDealloc spec hcall)
      (by intro d hd; simp [dropGlueLineWriter_hints] at hd)
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      dropGlueLineWriter_l2 dropGlueLineWriter_l1 :=
    checkRaise_sound_term arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      dropGlueLineWriter_l1 dropGlueLineWriter_l2 {} (by intro _ _ h; cases h) (by intro _ _ h; cases h)
      dropGlueLineWriter_cert2
  exact Arm64AbiLowerSoundTermNoTpidrWith.of_refines dropGlueLineWriter_l2_allocas Entails.rfl hRef hL1

end VerifiedLibraries.RustStd

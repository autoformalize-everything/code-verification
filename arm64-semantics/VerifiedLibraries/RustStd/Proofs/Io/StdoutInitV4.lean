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
public import VerifiedLibraries.RustStd.Generated.Io.StdoutInitV4
import VerifiedLibraries.RustStd.Proofs.Io.StdoutV4Helpers

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L2 ProofLib.Arm64.V4

/-! ## 1. `Once::call_once_force` Closure (`stdout`) -/

private theorem stdoutInitClosure_l2_allocas : stdoutInitClosure_l2.allocas = stdoutInitClosure_l1.allocas := rfl

public theorem stdoutInitClosure_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx} (allocStackNeed : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded rNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockINtNtBa_14reentrant_lock13ReentrantLockINtNtCs2kXltWtc1W_4core4cell7RefCellINtNtNtNtBc_2io8buffered10linewriter10LineWriterNtNtB30_5stdio9StdoutRawEEEE10initializeNCINvB1a_11get_or_initNCNvB3H_6stdout0E0zE0E0BcAtom pl)
    (hVen_shim : pl.veneerAt rNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockINtNtBa_14reentrant_lock13ReentrantLockINtNtCs2kXltWtc1W_4core4cell7RefCellINtNtNtNtBc_2io8buffered10linewriter10LineWriterNtNtB30_5stdio9StdoutRawEEEE10initializeNCINvB1a_11get_or_initNCNvB3H_6stdout0E0zE0E0BcAtom.id 0x1c = none)
    (hVen_alloc : pl.veneerAt rNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockINtNtBa_14reentrant_lock13ReentrantLockINtNtCs2kXltWtc1W_4core4cell7RefCellINtNtNtNtBc_2io8buffered10linewriter10LineWriterNtNtB30_5stdio9StdoutRawEEEE10initializeNCINvB1a_11get_or_initNCNvB3H_6stdout0E0zE0E0BcAtom.id 0x28 = none)
    (hCallShim : ∀ spec, envCtx.calls 0 (ccId_gpr 0 0) spec →
      pl.isUndefWeakTarget (.sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false) = false ∧
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2") (V4CallSpec.toCallSpec (CallSig.c 0 0 0 .sysv) spec))
    (hCallAlloc : ∀ spec, envCtx.calls 1 (ccId_gpr 2 1) spec →
      pl.isUndefWeakTarget (.sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false) = false ∧
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc") (V4CallSpec.toCallSpec (CallSig.c 2 1 allocStackNeed .sysv) spec)) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr rNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockINtNtBa_14reentrant_lock13ReentrantLockINtNtCs2kXltWtc1W_4core4cell7RefCellINtNtNtNtBc_2io8buffered10linewriter10LineWriterNtNtB30_5stdio9StdoutRawEEEE10initializeNCINvB1a_11get_or_initNCNvB3H_6stdout0E0zE0E0BcAtom.id) ctx envCtx
      cc1_0 (32 + allocStackNeed) .sysv stdoutInitClosure_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded rNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockINtNtBa_14reentrant_lock13ReentrantLockINtNtCs2kXltWtc1W_4core4cell7RefCellINtNtNtNtBc_2io8buffered10linewriter10LineWriterNtNtB30_5stdio9StdoutRawEEEE10initializeNCINvB1a_11get_or_initNCNvB3H_6stdout0E0zE0E0BcAtom stdoutInitClosure_hints pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp)
      (StdoutV4.atomLiveVeneersLoaded_of_allowed rNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockINtNtBa_14reentrant_lock13ReentrantLockINtNtCs2kXltWtc1W_4core4cell7RefCellINtNtNtNtBc_2io8buffered10linewriter10LineWriterNtNtB30_5stdio9StdoutRawEEEE10initializeNCINvB1a_11get_or_initNCNvB3H_6stdout0E0zE0E0BcAtom stdoutInitClosure_hints pl [0x1c, 0x28] (by decide)
        (by intro off hoff; simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff; rcases hoff with rfl | rfl; exact hVen_shim; exact hVen_alloc))
  let cs : Arm64AtomCalleeDesc → Nat := fun d => match d.sym with | 1 => allocStackNeed | _ => 0
  have hL1 : Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr rNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockINtNtBa_14reentrant_lock13ReentrantLockINtNtCs2kXltWtc1W_4core4cell7RefCellINtNtNtNtBc_2io8buffered10linewriter10LineWriterNtNtB30_5stdio9StdoutRawEEEE10initializeNCINvB1a_11get_or_initNCNvB3H_6stdout0E0zE0E0BcAtom.id) ctx envCtx
      cc1_0 (stdoutInitClosure_hints.frameSize + allocStackNeed) .sysv stdoutInitClosure_l1 :=
    (arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit rNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockINtNtBa_14reentrant_lock13ReentrantLockINtNtCs2kXltWtc1W_4core4cell7RefCellINtNtNtNtBc_2io8buffered10linewriter10LineWriterNtNtB30_5stdio9StdoutRawEEEE10initializeNCINvB1a_11get_or_initNCNvB3H_6stdout0E0zE0E0BcAtom pl ctx
      rustStdCallConvTable cc1_0 stdoutInitClosure_hints stdoutInitClosure_l1 envCtx allocStackNeed cs
      rfl (fun _ h => h) (by decide) hCode hVen stdoutInitClosure_cert1
      (by
        intro d hd
        simp only [stdoutInitClosure_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl
        · exact Nat.zero_le _
        · exact Nat.le_refl _)
      (by
        intro desc calleeCc sig spec hmem hcc hsig hcall
        simp only [stdoutInitClosure_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl <;> dsimp only [cs] at hcc hsig hcall ⊢
        · have hccEq : calleeCc = cc0_0 := Option.some.inj (hcc.symm.trans rfl)
          subst hccEq
          have hsigEq : sig = CallSig.c 0 0 0 .sysv := Option.some.inj (hsig.symm.trans (callConvToCallSig?_cc0_0 _ _))
          subst hsigEq
          have hEq : pl.resolveTarget (.sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false) 0 = pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" := by simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]; rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
          rw [hEq]; exact hCallShim spec hcall
        · have hccEq : calleeCc = cc2_1 := Option.some.inj (hcc.symm.trans rfl)
          subst hccEq
          have hsigEq : sig = CallSig.c 2 1 allocStackNeed .sysv := Option.some.inj (hsig.symm.trans (callConvToCallSig?_cc2_1 _ _))
          subst hsigEq
          have hEq : pl.resolveTarget (.sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false) 0 = pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" := by simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]; rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
          rw [hEq]; exact hCallAlloc spec hcall)
      (by intro d hd; simp [stdoutInitClosure_hints] at hd)).forget
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      stdoutInitClosure_l2 stdoutInitClosure_l1 :=
    checkRaise_sound_term arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      stdoutInitClosure_l1 stdoutInitClosure_l2 {} (by intro _ _ h; cases h) (by intro _ _ h; cases h)
      stdoutInitClosure_cert2
  exact Arm64AbiLowerSoundTermNoTpidr.of_refines stdoutInitClosure_l2_allocas Entails.rfl hRef hL1

/-! ## 2. `FnOnce::call_once` Vtable Shim (`stdout`) -/

private theorem stdoutInitVtableShim_l2_allocas : stdoutInitVtableShim_l2.allocas = stdoutInitVtableShim_l1.allocas := rfl

public theorem stdoutInitVtableShim_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx} (allocStackNeed : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded rNSNvYNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtBd_4Once15call_once_forceNCINvMNtBf_9once_lockINtB1g_8OnceLockINtNtBf_14reentrant_lock13ReentrantLockINtNtCs2kXltWtc1W_4core4cell7RefCellINtNtNtNtBh_2io8buffered10linewriter10LineWriterNtNtB35_5stdio9StdoutRawEEEE10initializeNCINvB1f_11get_or_initNCNvB3M_6stdout0E0zE0E0INtNtNtB2t_3ops8function6FnOnceTRNtBd_9OnceStateEE9call_once6vtableBhAtom pl)
    (hVen_shim : pl.veneerAt rNSNvYNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtBd_4Once15call_once_forceNCINvMNtBf_9once_lockINtB1g_8OnceLockINtNtBf_14reentrant_lock13ReentrantLockINtNtCs2kXltWtc1W_4core4cell7RefCellINtNtNtNtBh_2io8buffered10linewriter10LineWriterNtNtB35_5stdio9StdoutRawEEEE10initializeNCINvB1f_11get_or_initNCNvB3M_6stdout0E0zE0E0INtNtNtB2t_3ops8function6FnOnceTRNtBd_9OnceStateEE9call_once6vtableBhAtom.id 0x1c = none)
    (hVen_alloc : pl.veneerAt rNSNvYNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtBd_4Once15call_once_forceNCINvMNtBf_9once_lockINtB1g_8OnceLockINtNtBf_14reentrant_lock13ReentrantLockINtNtCs2kXltWtc1W_4core4cell7RefCellINtNtNtNtBh_2io8buffered10linewriter10LineWriterNtNtB35_5stdio9StdoutRawEEEE10initializeNCINvB1f_11get_or_initNCNvB3M_6stdout0E0zE0E0INtNtNtB2t_3ops8function6FnOnceTRNtBd_9OnceStateEE9call_once6vtableBhAtom.id 0x28 = none)
    (hCallShim : ∀ spec, envCtx.calls 0 (ccId_gpr 0 0) spec →
      pl.isUndefWeakTarget (.sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false) = false ∧
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2") (V4CallSpec.toCallSpec (CallSig.c 0 0 0 .sysv) spec))
    (hCallAlloc : ∀ spec, envCtx.calls 1 (ccId_gpr 2 1) spec →
      pl.isUndefWeakTarget (.sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false) = false ∧
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc") (V4CallSpec.toCallSpec (CallSig.c 2 1 allocStackNeed .sysv) spec)) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr rNSNvYNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtBd_4Once15call_once_forceNCINvMNtBf_9once_lockINtB1g_8OnceLockINtNtBf_14reentrant_lock13ReentrantLockINtNtCs2kXltWtc1W_4core4cell7RefCellINtNtNtNtBh_2io8buffered10linewriter10LineWriterNtNtB35_5stdio9StdoutRawEEEE10initializeNCINvB1f_11get_or_initNCNvB3M_6stdout0E0zE0E0INtNtNtB2t_3ops8function6FnOnceTRNtBd_9OnceStateEE9call_once6vtableBhAtom.id) ctx envCtx
      cc1_0 (32 + allocStackNeed) .sysv stdoutInitVtableShim_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded rNSNvYNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtBd_4Once15call_once_forceNCINvMNtBf_9once_lockINtB1g_8OnceLockINtNtBf_14reentrant_lock13ReentrantLockINtNtCs2kXltWtc1W_4core4cell7RefCellINtNtNtNtBh_2io8buffered10linewriter10LineWriterNtNtB35_5stdio9StdoutRawEEEE10initializeNCINvB1f_11get_or_initNCNvB3M_6stdout0E0zE0E0INtNtNtB2t_3ops8function6FnOnceTRNtBd_9OnceStateEE9call_once6vtableBhAtom stdoutInitVtableShim_hints pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp)
      (StdoutV4.atomLiveVeneersLoaded_of_allowed rNSNvYNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtBd_4Once15call_once_forceNCINvMNtBf_9once_lockINtB1g_8OnceLockINtNtBf_14reentrant_lock13ReentrantLockINtNtCs2kXltWtc1W_4core4cell7RefCellINtNtNtNtBh_2io8buffered10linewriter10LineWriterNtNtB35_5stdio9StdoutRawEEEE10initializeNCINvB1f_11get_or_initNCNvB3M_6stdout0E0zE0E0INtNtNtB2t_3ops8function6FnOnceTRNtBd_9OnceStateEE9call_once6vtableBhAtom stdoutInitVtableShim_hints pl [0x1c, 0x28] (by decide)
        (by intro off hoff; simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff; rcases hoff with rfl | rfl; exact hVen_shim; exact hVen_alloc))
  let cs : Arm64AtomCalleeDesc → Nat := fun d => match d.sym with | 1 => allocStackNeed | _ => 0
  have hL1 : Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr rNSNvYNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtBd_4Once15call_once_forceNCINvMNtBf_9once_lockINtB1g_8OnceLockINtNtBf_14reentrant_lock13ReentrantLockINtNtCs2kXltWtc1W_4core4cell7RefCellINtNtNtNtBh_2io8buffered10linewriter10LineWriterNtNtB35_5stdio9StdoutRawEEEE10initializeNCINvB1f_11get_or_initNCNvB3M_6stdout0E0zE0E0INtNtNtB2t_3ops8function6FnOnceTRNtBd_9OnceStateEE9call_once6vtableBhAtom.id) ctx envCtx
      cc1_0 (stdoutInitVtableShim_hints.frameSize + allocStackNeed) .sysv stdoutInitVtableShim_l1 :=
    (arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit rNSNvYNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtBd_4Once15call_once_forceNCINvMNtBf_9once_lockINtB1g_8OnceLockINtNtBf_14reentrant_lock13ReentrantLockINtNtCs2kXltWtc1W_4core4cell7RefCellINtNtNtNtBh_2io8buffered10linewriter10LineWriterNtNtB35_5stdio9StdoutRawEEEE10initializeNCINvB1f_11get_or_initNCNvB3M_6stdout0E0zE0E0INtNtNtB2t_3ops8function6FnOnceTRNtBd_9OnceStateEE9call_once6vtableBhAtom pl ctx
      rustStdCallConvTable cc1_0 stdoutInitVtableShim_hints stdoutInitVtableShim_l1 envCtx allocStackNeed cs
      rfl (fun _ h => h) (by decide) hCode hVen stdoutInitVtableShim_cert1
      (by
        intro d hd
        simp only [stdoutInitVtableShim_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl
        · exact Nat.zero_le _
        · exact Nat.le_refl _)
      (by
        intro desc calleeCc sig spec hmem hcc hsig hcall
        simp only [stdoutInitVtableShim_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl <;> dsimp only [cs] at hcc hsig hcall ⊢
        · have hccEq : calleeCc = cc0_0 := Option.some.inj (hcc.symm.trans rfl)
          subst hccEq
          have hsigEq : sig = CallSig.c 0 0 0 .sysv := Option.some.inj (hsig.symm.trans (callConvToCallSig?_cc0_0 _ _))
          subst hsigEq
          have hEq : pl.resolveTarget (.sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false) 0 = pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" := by simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]; rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
          rw [hEq]; exact hCallShim spec hcall
        · have hccEq : calleeCc = cc2_1 := Option.some.inj (hcc.symm.trans rfl)
          subst hccEq
          have hsigEq : sig = CallSig.c 2 1 allocStackNeed .sysv := Option.some.inj (hsig.symm.trans (callConvToCallSig?_cc2_1 _ _))
          subst hsigEq
          have hEq : pl.resolveTarget (.sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false) 0 = pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" := by simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]; rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
          rw [hEq]; exact hCallAlloc spec hcall)
      (by intro d hd; simp [stdoutInitVtableShim_hints] at hd)).forget
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      stdoutInitVtableShim_l2 stdoutInitVtableShim_l1 :=
    checkRaise_sound_term arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      stdoutInitVtableShim_l1 stdoutInitVtableShim_l2 {} (by intro _ _ h; cases h) (by intro _ _ h; cases h)
      stdoutInitVtableShim_cert2
  exact Arm64AbiLowerSoundTermNoTpidr.of_refines stdoutInitVtableShim_l2_allocas Entails.rfl hRef hL1

/-! ## 3. `OnceLock<Stdout>::initialize` (Fast Path `COMPLETE`) -/

private theorem stdoutInitializeFast_l2_allocas : stdoutInitializeFast_l2.allocas = stdoutInitializeFast_l1.allocas := rfl

public theorem stdoutInitializeFast_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (hCode : ctx ⊢ CodeAtomLoaded rINvMNtNtCsiKaSbYLw9fL_3std4sync9once_lockINtB3_8OnceLockINtNtB5_14reentrant_lock13ReentrantLockINtNtCs2kXltWtc1W_4core4cell7RefCellINtNtNtNtB7_2io8buffered10linewriter10LineWriterNtNtB2d_5stdio9StdoutRawEEEE10initializeNCINvB2_11get_or_initNCNvB2U_6stdout0E0zEB7Atom pl)
    (hSymGlob : envCtx.symAddr 0 = pl.atomAddr rNvNtNtCsiKaSbYLw9fL_3std2io5stdio6STDOUTAtom.id) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr rINvMNtNtCsiKaSbYLw9fL_3std4sync9once_lockINtB3_8OnceLockINtNtB5_14reentrant_lock13ReentrantLockINtNtCs2kXltWtc1W_4core4cell7RefCellINtNtNtNtB7_2io8buffered10linewriter10LineWriterNtNtB2d_5stdio9StdoutRawEEEE10initializeNCINvB2_11get_or_initNCNvB2U_6stdout0E0zEB7Atom.id) ctx envCtx
      cc0_0 0 .sysv stdoutInitializeFast_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded rINvMNtNtCsiKaSbYLw9fL_3std4sync9once_lockINtB3_8OnceLockINtNtB5_14reentrant_lock13ReentrantLockINtNtCs2kXltWtc1W_4core4cell7RefCellINtNtNtNtB7_2io8buffered10linewriter10LineWriterNtNtB2d_5stdio9StdoutRawEEEE10initializeNCINvB2_11get_or_initNCNvB2U_6stdout0E0zEB7Atom stdoutInitializeFast_hints pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp)
      (StdoutV4.atomLiveVeneersLoaded_of_allowed rINvMNtNtCsiKaSbYLw9fL_3std4sync9once_lockINtB3_8OnceLockINtNtB5_14reentrant_lock13ReentrantLockINtNtCs2kXltWtc1W_4core4cell7RefCellINtNtNtNtB7_2io8buffered10linewriter10LineWriterNtNtB2d_5stdio9StdoutRawEEEE10initializeNCINvB2_11get_or_initNCNvB2U_6stdout0E0zEB7Atom stdoutInitializeFast_hints pl [] (by decide) (by intro _ h; cases h))
  have hL1 : Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr rINvMNtNtCsiKaSbYLw9fL_3std4sync9once_lockINtB3_8OnceLockINtNtB5_14reentrant_lock13ReentrantLockINtNtCs2kXltWtc1W_4core4cell7RefCellINtNtNtNtB7_2io8buffered10linewriter10LineWriterNtNtB2d_5stdio9StdoutRawEEEE10initializeNCINvB2_11get_or_initNCNvB2U_6stdout0E0zEB7Atom.id) ctx envCtx
      cc0_0 (stdoutInitializeFast_hints.frameSize + 0) .sysv stdoutInitializeFast_l1 :=
    (arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit rINvMNtNtCsiKaSbYLw9fL_3std4sync9once_lockINtB3_8OnceLockINtNtB5_14reentrant_lock13ReentrantLockINtNtCs2kXltWtc1W_4core4cell7RefCellINtNtNtNtB7_2io8buffered10linewriter10LineWriterNtNtB2d_5stdio9StdoutRawEEEE10initializeNCINvB2_11get_or_initNCNvB2U_6stdout0E0zEB7Atom pl ctx
      rustStdCallConvTable cc0_0 stdoutInitializeFast_hints stdoutInitializeFast_l1 envCtx 0 (fun _ => 0)
      rfl (fun _ h => h) (by decide) hCode hVen stdoutInitializeFast_cert1
      (by intro d hd; simp [stdoutInitializeFast_hints] at hd)
      (by intro d _ _ _ hd; simp [stdoutInitializeFast_hints] at hd)
      (by
        intro d hd
        simp only [stdoutInitializeFast_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        subst hd; dsimp only
        rw [hSymGlob]
        simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; rfl)).forget
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      stdoutInitializeFast_l2 stdoutInitializeFast_l1 :=
    checkRaise_sound_term arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      stdoutInitializeFast_l1 stdoutInitializeFast_l2 {} (by intro _ _ h; cases h) (by intro _ _ h; cases h)
      stdoutInitializeFast_cert2
  exact Arm64AbiLowerSoundTermNoTpidr.of_refines stdoutInitializeFast_l2_allocas Entails.rfl hRef hL1

end VerifiedLibraries.RustStd

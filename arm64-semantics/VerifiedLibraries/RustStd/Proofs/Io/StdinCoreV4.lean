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
public import VerifiedLibraries.RustStd.Generated.Io.StdinCoreV4

/-!
# ProofLib V4 Certificates for Core `Stdin` Atoms (`VerifiedLibraries.RustStd.Proofs.Io.StdinCoreV4`)

Self-checked L0→L1→L2 lowering certificates (`checkArm64Atom` + `checkRaise` via `decide +kernel`)
for the core `Stdin` atoms:
- `stdinConsumeAtom`
- `stdinInitClosureAtom`
- `stdinInitVtableShimAtom`
- `stdinFillBufAtom`
- `stdinAtom` (both fast path and full path)
- `stdinInitializeAtom` (fast path)
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L1 ProofLib.Arm64.V4

abbrev stdinConsumeAtomV4 : CodeAtom :=
  rNvXs8_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_9StdinLockNtB7_7BufRead7consumeAtom

abbrev stdinInitClosureAtomV4 : CodeAtom :=
  rNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockINtNtNtBa_6poison5mutex5MutexINtNtNtNtBc_2io8buffered9bufreader9BufReaderNtNtB2g_5stdio8StdinRawEEE10initializeNCINvB1a_11get_or_initNCNvB2T_5stdin0E0zE0E0BcAtom

abbrev stdinInitVtableShimAtomV4 : CodeAtom :=
  rNSNvYNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtBd_4Once15call_once_forceNCINvMNtBf_9once_lockINtB1g_8OnceLockINtNtNtBf_6poison5mutex5MutexINtNtNtNtBh_2io8buffered9bufreader9BufReaderNtNtB2l_5stdio8StdinRawEEE10initializeNCINvB1f_11get_or_initNCNvB2Y_5stdin0E0zE0E0INtNtNtCs2kXltWtc1W_4core3ops8function6FnOnceTRNtBd_9OnceStateEE9call_once6vtableBhAtom

abbrev stdinFillBufAtomV4 : CodeAtom :=
  rNvXs8_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_9StdinLockNtB7_7BufRead8fill_bufAtom

abbrev stdinAtomV4 : CodeAtom :=
  rNvNtNtCsiKaSbYLw9fL_3std2io5stdio5stdinAtom

abbrev stdinInitializeAtomV4 : CodeAtom :=
  rINvMNtNtCsiKaSbYLw9fL_3std4sync9once_lockINtB3_8OnceLockINtNtNtB5_6poison5mutex5MutexINtNtNtNtB7_2io8buffered9bufreader9BufReaderNtNtB1t_5stdio8StdinRawEEE10initializeNCINvB2_11get_or_initNCNvB26_5stdin0E0zEB7Atom

abbrev stdinInstanceAtomIdV4 : AtomId :=
  rNvNvNtNtCsiKaSbYLw9fL_3std2io5stdio5stdin8INSTANCEAtomId

@[local simp] private theorem bv64_ofInt_zero : BitVec.ofInt 64 0 = 0#64 := rfl

private theorem atomLiveVeneersLoaded_of_live_none {atom : CodeAtom} {hints : Arm64AtomHints}
    {pl : LinkPlacement} {ctx : SepProp}
    (h : ∀ r ∈ atom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      isLiveAtomOffset hints r.offset → pl.veneerAt atom.id r.offset = none) :
    ctx ⊢ AtomLiveVeneersLoaded atom hints pl :=
  Entails.trans (by sep_cancel : ctx ⊢ emp) (atomLiveVeneersLoaded_of_relocs h)

private theorem emp_ipm_persistent : arm64V4Arch.logic.Persistent (emp : SepProp) :=
  (inferInstance : SepPersistent emp)

private theorem fnRefines_of_cert2 {fn1 fn2 : V4Fn}
    (hc : ProofLib.V4.L2.checkRaise .erased fn1 ProofLib.V4.L2.L2Hints.default fn2 = true) :
    FnRefinesTerm arm64V4Arch .erased emp emp_ipm_persistent fn2 fn1 :=
  ProofLib.V4.L2.checkRaise_sound_term arm64V4Arch .erased emp
    emp_ipm_persistent fn1 fn2 ProofLib.V4.L2.L2Hints.default
    (fun _ _ h => by cases h)
    (fun _ _ h => by cases h)
    hc

theorem stdinConsume_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (hCode : ctx ⊢ CodeAtomLoaded stdinConsumeAtomV4 pl) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr stdinConsumeAtomV4.id) ctx envCtx
      cc2_0 0 .sysv stdinConsume_l2 := by
  have h1 := arm64AtomBridge_abiLowerSoundTermNoTpidr_liveVeneers onExit stdinConsumeAtomV4 pl ctx
    rustStdCallConvTable cc2_0 stdinConsume_hints stdinConsume_l1 envCtx
    rfl (fun _ h => h) rfl hCode
    (atomLiveVeneersLoaded_of_live_none fun r hr _ _ => by
      have hnil : stdinConsumeAtomV4.relocs = [] := rfl
      rw [hnil] at hr; cases hr)
    stdinConsume_cert1
    (fun _ _ _ _ h => by cases h)
  have hfs : stdinConsume_hints.frameSize + stdinConsume_hints.maxCalleeStack = 0 := rfl
  rw [hfs] at h1
  exact Arm64AbiLowerSoundTermNoTpidr.of_refines (fnLo := stdinConsume_l1) rfl (by sep_cancel : ctx ⊢ emp)
    (fnRefines_of_cert2 stdinConsume_cert2) h1

private theorem stdinInitClosure_relocs_eq :
    stdinInitClosureAtomV4.relocs = [
      { offset := 28, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
      { offset := 40, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 84, kind := .adrpHi21, target := .atom { unit := "std", idx := 130 } 0, addend := 0 },
      { offset := 88, kind := .addLo12, target := .atom { unit := "std", idx := 130 } 0, addend := 0 },
      { offset := 92, kind := .call26, target := .sym "_RNvNtCs2kXltWtc1W_4core6option13unwrap_failed" false, addend := 0 },
      { offset := 104, kind := .call26, target := .sym "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false, addend := 0 }
    ] := rfl

theorem stdinInitClosure_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (allocStackNeed : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded stdinInitClosureAtomV4 pl)
    (hVenShim : pl.veneerAt stdinInitClosureAtomV4.id 0x1c = none)
    (hVenAlloc : pl.veneerAt stdinInitClosureAtomV4.id 0x28 = none)
    (hShim : ∀ spec : V4CallSpec SepProp, envCtx.calls 0 (ccId_gpr 0 0) spec →
      pl.isUndefWeakTarget (.sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false) = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
        (V4CallSpec.toCallSpec (CallSig.c 0 0 0 .sysv) spec)))
    (hAlloc : ∀ spec : V4CallSpec SepProp, envCtx.calls 1 (ccId_gpr 2 1) spec →
      pl.isUndefWeakTarget (.sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false) = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
        (V4CallSpec.toCallSpec (CallSig.c 2 1 allocStackNeed .sysv) spec))) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr stdinInitClosureAtomV4.id) ctx envCtx
      cc1_0 (32 + allocStackNeed) .sysv stdinInitClosure_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded stdinInitClosureAtomV4 stdinInitClosure_hints pl :=
    atomLiveVeneersLoaded_of_live_none fun r hr hk hlive => by
      rw [stdinInitClosure_relocs_eq] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hVenShim
      · exact hVenAlloc
      · rcases hk with h | h <;> cases h
      · rcases hk with h | h <;> cases h
      · simp [isLiveAtomOffset, stdinInitClosure_hints] at hlive
      · simp [isLiveAtomOffset, stdinInitClosure_hints] at hlive
  let cStack : Arm64AtomCalleeDesc → Nat := fun d => if d.sym == 0 then 0 else allocStackNeed
  have h1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit stdinInitClosureAtomV4 pl ctx
    rustStdCallConvTable cc1_0 stdinInitClosure_hints stdinInitClosure_l1 envCtx
    allocStackNeed cStack
    rfl (fun _ h => h) rfl hCode hVen stdinInitClosure_cert1
    (fun d hd => by
      simp only [stdinInitClosure_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> simp [cStack])
    (fun desc calleeCc sig spec hmem hcc hsig hcall => by
      simp only [stdinInitClosure_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · have hccEq : calleeCc = cc0_0 := Option.some.inj hcc.symm
        subst hccEq
        have hsigEq : CallSig.c 0 0 0 .sysv = sig := by simpa [cStack] using hsig
        subst hsigEq
        simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hShim spec hcall
      · have hccEq : calleeCc = cc2_1 := Option.some.inj hcc.symm
        subst hccEq
        have hsigEq : CallSig.c 2 1 allocStackNeed .sysv = sig := by simpa [cStack] using hsig
        subst hsigEq
        simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hAlloc spec hcall)
  have h1' := Arm64AbiLowerSoundTermNoTpidrWith.forget h1
  have hfs : stdinInitClosure_hints.frameSize = 32 := rfl
  rw [hfs] at h1'
  exact Arm64AbiLowerSoundTermNoTpidr.of_refines (fnLo := stdinInitClosure_l1) rfl (by sep_cancel : ctx ⊢ emp)
    (fnRefines_of_cert2 stdinInitClosure_cert2) h1'

private theorem stdinInitVtableShim_relocs_eq :
    stdinInitVtableShimAtomV4.relocs = [
      { offset := 28, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
      { offset := 40, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 84, kind := .adrpHi21, target := .atom { unit := "std", idx := 130 } 0, addend := 0 },
      { offset := 88, kind := .addLo12, target := .atom { unit := "std", idx := 130 } 0, addend := 0 },
      { offset := 92, kind := .call26, target := .sym "_RNvNtCs2kXltWtc1W_4core6option13unwrap_failed" false, addend := 0 },
      { offset := 104, kind := .call26, target := .sym "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false, addend := 0 }
    ] := rfl

theorem stdinInitVtableShim_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (allocStackNeed : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded stdinInitVtableShimAtomV4 pl)
    (hVenShim : pl.veneerAt stdinInitVtableShimAtomV4.id 0x1c = none)
    (hVenAlloc : pl.veneerAt stdinInitVtableShimAtomV4.id 0x28 = none)
    (hShim : ∀ spec : V4CallSpec SepProp, envCtx.calls 0 (ccId_gpr 0 0) spec →
      pl.isUndefWeakTarget (.sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false) = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
        (V4CallSpec.toCallSpec (CallSig.c 0 0 0 .sysv) spec)))
    (hAlloc : ∀ spec : V4CallSpec SepProp, envCtx.calls 1 (ccId_gpr 2 1) spec →
      pl.isUndefWeakTarget (.sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false) = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
        (V4CallSpec.toCallSpec (CallSig.c 2 1 allocStackNeed .sysv) spec))) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr stdinInitVtableShimAtomV4.id) ctx envCtx
      cc1_0 (32 + allocStackNeed) .sysv stdinInitVtableShim_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded stdinInitVtableShimAtomV4 stdinInitVtableShim_hints pl :=
    atomLiveVeneersLoaded_of_live_none fun r hr hk hlive => by
      rw [stdinInitVtableShim_relocs_eq] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hVenShim
      · exact hVenAlloc
      · rcases hk with h | h <;> cases h
      · rcases hk with h | h <;> cases h
      · simp [isLiveAtomOffset, stdinInitVtableShim_hints] at hlive
      · simp [isLiveAtomOffset, stdinInitVtableShim_hints] at hlive
  let cStack : Arm64AtomCalleeDesc → Nat := fun d => if d.sym == 0 then 0 else allocStackNeed
  have h1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit stdinInitVtableShimAtomV4 pl ctx
    rustStdCallConvTable cc1_0 stdinInitVtableShim_hints stdinInitVtableShim_l1 envCtx
    allocStackNeed cStack
    rfl (fun _ h => h) rfl hCode hVen stdinInitVtableShim_cert1
    (fun d hd => by
      simp only [stdinInitVtableShim_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> simp [cStack])
    (fun desc calleeCc sig spec hmem hcc hsig hcall => by
      simp only [stdinInitVtableShim_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · have hccEq : calleeCc = cc0_0 := Option.some.inj hcc.symm
        subst hccEq
        have hsigEq : CallSig.c 0 0 0 .sysv = sig := by simpa [cStack] using hsig
        subst hsigEq
        simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hShim spec hcall
      · have hccEq : calleeCc = cc2_1 := Option.some.inj hcc.symm
        subst hccEq
        have hsigEq : CallSig.c 2 1 allocStackNeed .sysv = sig := by simpa [cStack] using hsig
        subst hsigEq
        simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hAlloc spec hcall)
  have h1' := Arm64AbiLowerSoundTermNoTpidrWith.forget h1
  have hfs : stdinInitVtableShim_hints.frameSize = 32 := rfl
  rw [hfs] at h1'
  exact Arm64AbiLowerSoundTermNoTpidr.of_refines (fnLo := stdinInitVtableShim_l1) rfl (by sep_cancel : ctx ⊢ emp)
    (fnRefines_of_cert2 stdinInitVtableShim_cert2) h1'

private theorem stdinFillBuf_relocs_eq :
    stdinFillBufAtomV4.relocs = [
      { offset := 80, kind := .call26, target := .sym "read" false, addend := 0 },
      { offset := 92, kind := .call26, target := .sym "__errno_location" false, addend := 0 },
      { offset := 96, kind := .adrGotPage, target := .sym "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS" false, addend := 0 },
      { offset := 100, kind := .adrpHi21, target := .atom lanon_1699e6c0cf99637dfdb5a66151c647f0_71AtomId 0, addend := 0 },
      { offset := 104, kind := .addLo12, target := .atom lanon_1699e6c0cf99637dfdb5a66151c647f0_71AtomId 0, addend := 0 },
      { offset := 108, kind := .ld64GotLo12Nc, target := .sym "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS" false, addend := 0 },
      { offset := 184, kind := .adrpHi21, target := .atom lanon_1699e6c0cf99637dfdb5a66151c647f0_71AtomId 0, addend := 0 },
      { offset := 188, kind := .addLo12, target := .atom lanon_1699e6c0cf99637dfdb5a66151c647f0_71AtomId 0, addend := 0 },
      { offset := 196, kind := .call26, target := .sym "_RNvNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions13set_functions19set_functions_inner" false, addend := 0 }
    ] := rfl

theorem stdinFillBuf_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (hCode : ctx ⊢ CodeAtomLoaded stdinFillBufAtomV4 pl)
    (hVenRead : pl.veneerAt stdinFillBufAtomV4.id 0x50 = none)
    (hRead : ∀ spec : V4CallSpec SepProp, envCtx.calls 0 (ccId_gpr 3 1) spec →
      pl.isUndefWeakTarget (.sym "read" false) = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.symAddr "read")
        (V4CallSpec.toCallSpec (CallSig.c 3 1 32 .sysv) spec))) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr stdinFillBufAtomV4.id) ctx envCtx
      ccSret1 96 .sysv stdinFillBuf_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded stdinFillBufAtomV4 stdinFillBuf_hints pl :=
    atomLiveVeneersLoaded_of_live_none fun r hr hk hlive => by
      rw [stdinFillBuf_relocs_eq] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hVenRead
      · simp [isLiveAtomOffset, stdinFillBuf_hints] at hlive
      · rcases hk with h | h <;> cases h
      · rcases hk with h | h <;> cases h
      · rcases hk with h | h <;> cases h
      · rcases hk with h | h <;> cases h
      · rcases hk with h | h <;> cases h
      · rcases hk with h | h <;> cases h
      · simp [isLiveAtomOffset, stdinFillBuf_hints] at hlive
  have h1 := arm64AtomBridge_abiLowerSoundTermNoTpidr_liveVeneers onExit stdinFillBufAtomV4 pl ctx
    rustStdCallConvTable ccSret1 stdinFillBuf_hints stdinFillBuf_l1 envCtx
    rfl (fun _ h => h) rfl hCode hVen stdinFillBuf_cert1
    (fun desc calleeCc sig spec hmem hcc hsig hcall => by
      simp only [stdinFillBuf_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl
      have hccEq : calleeCc = cc3_1 := Option.some.inj hcc.symm
      subst hccEq
      have hsigEq : CallSig.c 3 1 32 .sysv = sig := by simpa using hsig
      subst hsigEq
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hRead spec hcall)
  have hfs : stdinFillBuf_hints.frameSize + stdinFillBuf_hints.maxCalleeStack = 96 := rfl
  rw [hfs] at h1
  exact Arm64AbiLowerSoundTermNoTpidr.of_refines (fnLo := stdinFillBuf_l1) rfl (by sep_cancel : ctx ⊢ emp)
    (fnRefines_of_cert2 stdinFillBuf_cert2) h1

private theorem stdinAtom_relocs_eq :
    stdinAtomV4.relocs = [
      { offset := 0, kind := .adrpHi21, target := .atom stdinInstanceAtomIdV4 0, addend := 48 },
      { offset := 4, kind := .addLo12, target := .atom stdinInstanceAtomIdV4 0, addend := 48 },
      { offset := 16, kind := .adrpHi21, target := .atom stdinInstanceAtomIdV4 0, addend := 0 },
      { offset := 20, kind := .addLo12, target := .atom stdinInstanceAtomIdV4 0, addend := 0 },
      { offset := 36, kind := .call26, target := .atom stdinInitializeAtomV4.id 0, addend := 0 },
      { offset := 44, kind := .adrpHi21, target := .atom stdinInstanceAtomIdV4 0, addend := 0 },
      { offset := 48, kind := .addLo12, target := .atom stdinInstanceAtomIdV4 0, addend := 0 }
    ] := rfl

theorem stdinFast_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (hCode : ctx ⊢ CodeAtomLoaded stdinAtomV4 pl)
    (hSym : envCtx.symAddr 1 = pl.atomAddr stdinInstanceAtomIdV4) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr stdinAtomV4.id) ctx envCtx
      cc0_1 0 .sysv stdinFast_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded stdinAtomV4 stdinFast_hints pl :=
    atomLiveVeneersLoaded_of_live_none fun r hr hk hlive => by
      rw [stdinAtom_relocs_eq] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rcases hk with h | h <;> cases h
      · rcases hk with h | h <;> cases h
      · rcases hk with h | h <;> cases h
      · rcases hk with h | h <;> cases h
      · simp [isLiveAtomOffset, stdinFast_hints] at hlive
      · rcases hk with h | h <;> cases h
      · rcases hk with h | h <;> cases h
  have h1 := arm64AtomBridge_abiLowerSoundTermNoTpidr_liveVeneers onExit stdinAtomV4 pl ctx
    rustStdCallConvTable cc0_1 stdinFast_hints stdinFast_l1 envCtx
    rfl (fun _ h => h) rfl hCode hVen stdinFast_cert1
    (fun _ _ _ _ h => by cases h)
    (fun desc hd => by
      simp only [stdinFast_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      have hid : ({ unit := "std", idx := 200 } : AtomId) = stdinInstanceAtomIdV4 := rfl
      rcases hd with rfl | rfl <;>
        simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hid, hSym, BitVec.add_zero])
  have hfs : stdinFast_hints.frameSize + stdinFast_hints.maxCalleeStack = 0 := rfl
  rw [hfs] at h1
  exact Arm64AbiLowerSoundTermNoTpidr.of_refines (fnLo := stdinFast_l1) rfl (by sep_cancel : ctx ⊢ emp)
    (fnRefines_of_cert2 stdinFast_cert2) h1

theorem stdin_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (initStackNeed : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded stdinAtomV4 pl)
    (hVenInit : pl.veneerAt stdinAtomV4.id 0x24 = none)
    (hSym : envCtx.symAddr 1 = pl.atomAddr stdinInstanceAtomIdV4)
    (hInit : ∀ spec : V4CallSpec SepProp, envCtx.calls 0 (ccId_gpr 0 0) spec →
      pl.isUndefWeakTarget (.atom stdinInitializeAtomV4.id 0) = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.atomAddr stdinInitializeAtomV4.id)
        (V4CallSpec.toCallSpec (CallSig.c 0 0 initStackNeed .sysv) spec))) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr stdinAtomV4.id) ctx envCtx
      cc0_1 (16 + initStackNeed) .sysv stdin_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded stdinAtomV4 stdin_hints pl :=
    atomLiveVeneersLoaded_of_live_none fun r hr hk _ => by
      rw [stdinAtom_relocs_eq] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rcases hk with h | h <;> cases h
      · rcases hk with h | h <;> cases h
      · rcases hk with h | h <;> cases h
      · rcases hk with h | h <;> cases h
      · exact hVenInit
      · rcases hk with h | h <;> cases h
      · rcases hk with h | h <;> cases h
  have h1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit stdinAtomV4 pl ctx
    rustStdCallConvTable cc0_1 stdin_hints stdin_l1 envCtx
    initStackNeed (fun _ => initStackNeed)
    rfl (fun _ h => h) rfl hCode hVen stdin_cert1
    (fun _ _ => Nat.le_refl _)
    (fun desc calleeCc sig spec hmem hcc hsig hcall => by
      simp only [stdin_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl
      have hccEq : calleeCc = cc0_0 := Option.some.inj hcc.symm
      subst hccEq
      have hsigEq : CallSig.c 0 0 initStackNeed .sysv = sig := by simpa using hsig
      subst hsigEq
      have hid : ({ unit := "std", idx := 2 } : AtomId) = stdinInitializeAtomV4.id := rfl
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hid] using hInit spec hcall)
    (fun desc hd => by
      simp only [stdin_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      have hid : ({ unit := "std", idx := 200 } : AtomId) = stdinInstanceAtomIdV4 := rfl
      rcases hd with rfl | rfl <;>
        simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hid, hSym, BitVec.add_zero])
  have h1' := Arm64AbiLowerSoundTermNoTpidrWith.forget h1
  have hfs : stdin_hints.frameSize = 16 := rfl
  rw [hfs] at h1'
  exact Arm64AbiLowerSoundTermNoTpidr.of_refines (fnLo := stdin_l1) rfl (by sep_cancel : ctx ⊢ emp)
    (fnRefines_of_cert2 stdin_cert2) h1'

private theorem stdinInitialize_relocs_eq :
    stdinInitializeAtomV4.relocs = [
      { offset := 0, kind := .adrpHi21, target := .atom stdinInstanceAtomIdV4 0, addend := 48 },
      { offset := 4, kind := .addLo12, target := .atom stdinInstanceAtomIdV4 0, addend := 48 },
      { offset := 32, kind := .adrpHi21, target := .atom stdinInstanceAtomIdV4 0, addend := 0 },
      { offset := 36, kind := .addLo12, target := .atom stdinInstanceAtomIdV4 0, addend := 0 },
      { offset := 48, kind := .adrpHi21, target := .atom lanon_1699e6c0cf99637dfdb5a66151c647f0_7AtomId 0, addend := 0 },
      { offset := 52, kind := .addLo12, target := .atom lanon_1699e6c0cf99637dfdb5a66151c647f0_7AtomId 0, addend := 0 },
      { offset := 56, kind := .call26, target := .atom oUTLINED_FUNCTION_72AtomId 0, addend := 0 },
      { offset := 64, kind := .call26, target := .atom oUTLINED_FUNCTION_31AtomId 0, addend := 0 }
    ] := rfl

theorem stdinInitializeFast_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (hCode : ctx ⊢ CodeAtomLoaded stdinInitializeAtomV4 pl)
    (hSym : envCtx.symAddr 1 = pl.atomAddr stdinInstanceAtomIdV4) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr stdinInitializeAtomV4.id) ctx envCtx
      cc0_0 0 .sysv stdinInitializeFast_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded stdinInitializeAtomV4 stdinInitializeFast_hints pl :=
    atomLiveVeneersLoaded_of_live_none fun r hr hk hlive => by
      rw [stdinInitialize_relocs_eq] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rcases hk with h | h <;> cases h
      · rcases hk with h | h <;> cases h
      · rcases hk with h | h <;> cases h
      · rcases hk with h | h <;> cases h
      · rcases hk with h | h <;> cases h
      · rcases hk with h | h <;> cases h
      · simp [isLiveAtomOffset, stdinInitializeFast_hints] at hlive
      · simp [isLiveAtomOffset, stdinInitializeFast_hints] at hlive
  have h1 := arm64AtomBridge_abiLowerSoundTermNoTpidr_liveVeneers onExit stdinInitializeAtomV4 pl ctx
    rustStdCallConvTable cc0_0 stdinInitializeFast_hints stdinInitializeFast_l1 envCtx
    rfl (fun _ h => h) rfl hCode hVen stdinInitializeFast_cert1
    (fun _ _ _ _ h => by cases h)
    (fun desc hd => by
      simp only [stdinInitializeFast_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl
      have hid : ({ unit := "std", idx := 200 } : AtomId) = stdinInstanceAtomIdV4 := rfl
      simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hid, hSym, BitVec.add_zero])
  have hfs : stdinInitializeFast_hints.frameSize + stdinInitializeFast_hints.maxCalleeStack = 0 := rfl
  rw [hfs] at h1
  exact Arm64AbiLowerSoundTermNoTpidr.of_refines (fnLo := stdinInitializeFast_l1) rfl (by sep_cancel : ctx ⊢ emp)
    (fnRefines_of_cert2 stdinInitializeFast_cert2) h1

end VerifiedLibraries.RustStd

end

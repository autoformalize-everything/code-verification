/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Rt.LangStart
public import VerifiedLibraries.RustStd.Proofs.Io.StdoutCleanup

/-! # Granularity-Parameterized & `argc`/`argv`-Exposing `std::rt::lang_start_internal` (`LangStartAt`)

Generalizes `VerifiedLibraries.RustStd.Proofs.Rt.LangStart` to arbitrary `vg : VaGranularity`
(`vaSlotsAt vg 2`, `mmapAnonRwSpecAt vg`, `altStackAuxBound vg`), arbitrary stdin resource
`stdinRes : SepProp`, and both returning and non-returning (`lang_start_internal_enter_main_gen_at_reaches`)
continuations, exposing `ARGC`/`ARGV` (`unixGlobalsAddr pl + 24#64` and `+ 32#64`) inside `main`'s
precondition (`langStartMainArgsEnvPre` / `langStartMainArgsEnvGenPre`) for `std::env::args_os()`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

attribute [local irreducible] langStartSigActionsPost

attribute [local simp]
  outlinedFunction72Spec_frameX16 outlinedFunction72Spec_frameX30
  onceClosureSpec_frameX16 onceClosureSpec_frameX30
  onceCallIncompleteSpec_frameX16 onceCallIncompleteSpec_frameX30
  errnoLocationSpec_frameX16 errnoLocationSpec_frameX30
  aarch64Cas8AcqSpec_frameX16 aarch64Cas8AcqSpec_frameX30

/-! ## 1. `(vg : VaGranularity)` Dependencies & `argc`/`argv`-Aware Contracts -/

/-- Every `VaGranularity`'s alternate-stack `AT_MINSIGSTKSZ` bound fits within `2 ^ 35`. -/
theorem altStackAuxBound_le_pow35 (vg : VaGranularity) : altStackAuxBound vg ≤ 2 ^ 35 := by
  cases vg <;> decide

/-- External `MuslRust` leaf `AbiCallOk` dependencies invoked by `lang_start_internal`,
    `make_handler(true)`, and `drop_handler` at virtual-address granularity `vg`. -/
structure LangStartMuslDepsAt (vg : VaGranularity) (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (calleeCtx : SepProp) (tp auxvPtr : BitVec 64)
    (dqThr dqLibc dqAuxv dq1 dq2 : Dfrac) (thrByte : BitVec 8)
    (auxPairs : List (BitVec 64 × BitVec 64)) (stdinBytes : List (BitVec 8)) (e1 e2 : FdEntry) : Prop where
  poll_ok : AbiCallOk onExit (pl.symAddr "poll") calleeCtx (pollStdioSpec stdioUfdsBs stdinBytes dq1 dq2 e1 e2)
  signal_ok : ∀ acts : BitVec 32 → SigAction,
    AbiCallOk onExit (pl.symAddr "signal") calleeCtx (signalSpec pl dqThr thrByte acts)
  sysconf_ok : AbiCallOk onExit (pl.symAddr "sysconf") calleeCtx (sysconfPagesizeSpec (pl.symAddr "__libc") dqLibc)
  sigaction_query_ok : ∀ acts : BitVec 32 → SigAction,
    AbiCallOk onExit (pl.symAddr "sigaction") calleeCtx (sigactionQueryOldOwnUninitSpec acts)
  sigaction_set_ok : ∀ (acts : BitVec 32 → SigAction) (actBs : List (BitVec 8)),
    AbiCallOk onExit (pl.symAddr "sigaction") calleeCtx (sigactionSetNullSpec pl dqThr .full thrByte acts actBs)
  sigaltstack_query_ok : AbiCallOk onExit (pl.symAddr "sigaltstack") calleeCtx (sigaltstackQueryUossSpec {})
  sigaltstack_set_ok : ∀ (addr sz : BitVec 64), AbiCallOk onExit (pl.symAddr "sigaltstack") calleeCtx
    (sigaltstackSetNullSpec {} .full (leBytes64 addr ++ leBytes32 0#32 ++ [0#8, 0#8, 0#8, 0#8] ++ leBytes64 sz))
  sigaltstack_disable_ok : ∀ base : BitVec 64, AbiCallOk onExit (pl.symAddr "sigaltstack") calleeCtx
    (sigaltstackDisablePadSpec { sp := base + 4096#64, size := altStackDataSize auxPairs, ssFlags := 0#32 }
      (altStackDataSize auxPairs))
  getauxval_ok : AbiCallOk onExit (pl.symAddr "getauxval") calleeCtx
    (getauxvalSpec (pl.symAddr "__libc") auxvPtr dqLibc dqAuxv auxPairs)
  mmap_ok : AbiCallOk onExit (pl.symAddr "mmap") calleeCtx (mmapAnonRwSpecAt vg)
  mprotect_ok : AbiCallOk onExit (pl.symAddr "mprotect") calleeCtx
    (mprotectUninitToProtNoneSpec (pl.symAddr "__libc") dqLibc)
  munmap_ok : ∀ base : BitVec 64, AbiCallOk onExit (pl.symAddr "munmap") calleeCtx
    (munmapSpec (protNoneRange base 4096 ∗ ptsToUninit (base + 4096#64) (altStackTotalPgLen auxPairs - 4096))
      (altStackTotalPgLen auxPairs - 4096))
  errno_ok : AbiCallOk onExit (pl.symAddr "__errno_location") calleeCtx (errnoLocationSpec tp)

/-- Lift `LangStartMuslDepsAt vg` along a persistent context entailment `ctx' ⊢ ctx`. -/
theorem LangStartMuslDepsAt.mono_ctx {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx ctx' : SepProp} [SepPersistent ctx']
    {tp auxvPtr : BitVec 64} {dqThr dqLibc dqAuxv dq1 dq2 : Dfrac} {thrByte : BitVec 8}
    {auxPairs : List (BitVec 64 × BitVec 64)} {stdinBytes : List (BitVec 8)} {e1 e2 : FdEntry}
    (hctx : ctx' ⊢ ctx)
    (d : LangStartMuslDepsAt vg onExit pl ctx tp auxvPtr dqThr dqLibc dqAuxv dq1 dq2 thrByte auxPairs stdinBytes e1 e2) :
    LangStartMuslDepsAt vg onExit pl ctx' tp auxvPtr dqThr dqLibc dqAuxv dq1 dq2 thrByte auxPairs stdinBytes e1 e2 where
  poll_ok := AbiCallOk.mono_ctx hctx d.poll_ok
  signal_ok acts := AbiCallOk.mono_ctx hctx (d.signal_ok acts)
  sysconf_ok := AbiCallOk.mono_ctx hctx d.sysconf_ok
  sigaction_query_ok acts := AbiCallOk.mono_ctx hctx (d.sigaction_query_ok acts)
  sigaction_set_ok acts bs := AbiCallOk.mono_ctx hctx (d.sigaction_set_ok acts bs)
  sigaltstack_query_ok := AbiCallOk.mono_ctx hctx d.sigaltstack_query_ok
  sigaltstack_set_ok addr sz := AbiCallOk.mono_ctx hctx (d.sigaltstack_set_ok addr sz)
  sigaltstack_disable_ok base := AbiCallOk.mono_ctx hctx (d.sigaltstack_disable_ok base)
  getauxval_ok := AbiCallOk.mono_ctx hctx d.getauxval_ok
  mmap_ok := AbiCallOk.mono_ctx hctx d.mmap_ok
  mprotect_ok := AbiCallOk.mono_ctx hctx d.mprotect_ok
  munmap_ok base := AbiCallOk.mono_ctx hctx (d.munmap_ok base)
  errno_ok := AbiCallOk.mono_ctx hctx d.errno_ok

/-- Runtime environment handed to `main` at `+0x390` (`blr x8`), exposing `ARGC` (`+24`) and `ARGV` (`+32`). -/
@[expose] def langStartMainArgsEnvPre (pl : LinkPlacement) (tp argcVal argvVal : BitVec 64)
    (dqLse dqPanic dqLibc dq1 dq2 : Dfrac) (lseFlag : BitVec 8)
    (stdinBytes : List (BitVec 8)) (e1 e2 : FdEntry) (P_main : SepProp) : SepProp :=
  ptsToU64 (unixGlobalsAddr pl + 24#64) .full argcVal ∗ ptsToU64 (unixGlobalsAddr pl + 32#64) .full argvVal ∗
  langStartMainEnvPre pl tp dqLse dqPanic dqLibc dq1 dq2 lseFlag stdinBytes e1 e2 P_main

/-- Runtime environment returned by `main` when `main` initialized `STDOUT` (`Once = 0#32`). -/
@[expose] def langStartMainArgsInitPost (pl : LinkPlacement) (tp argcVal argvVal : BitVec 64)
    (dqTidOut dqLse dqOnce dqPanic dqLibc : Dfrac) (lseFlag : BitVec 8)
    (lineWriterPre postMainRest : SepProp) : SepProp :=
  ptsToU64 (unixGlobalsAddr pl + 24#64) .full argcVal ∗ ptsToU64 (unixGlobalsAddr pl + 32#64) .full argvVal ∗
  langStartMainInitPost pl tp dqTidOut dqLse dqOnce dqPanic dqLibc lseFlag lineWriterPre postMainRest

/-- Runtime environment returned by `main` when `STDOUT` was never initialized (`Once = 3#32`). -/
@[expose] def langStartMainArgsUninitPost (pl : LinkPlacement) (tp argcVal argvVal : BitVec 64)
    (dqTidOut dqLse dqPanic dqLibc : Dfrac) (lseFlag : BitVec 8)
    (stdoutInitPre postMainRest : SepProp) : SepProp :=
  ptsToU64 (unixGlobalsAddr pl + 24#64) .full argcVal ∗ ptsToU64 (unixGlobalsAddr pl + 32#64) .full argvVal ∗
  langStartMainUninitPost pl tp dqTidOut dqLse dqPanic dqLibc lseFlag stdoutInitPre postMainRest

/-- Shared `(vg : VaGranularity)` entry precondition for `std::rt::lang_start_internal`. -/
abbrev langStartEntryPreAt (vg : VaGranularity) (pl : LinkPlacement) (rb : MachineRegs)
    (tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal : BitVec 64)
    (dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (stdinBytes : List (BitVec 8)) (e1 e2 : FdEntry) (P_main : SepProp) : SepProp :=
  ⌜rb.x0 = mainDataPtr ∧ rb.x1 = vtablePtr ∧ rb.x2 = argcVal ∧ rb.x3 = argvVal ∧ rb.x4.truncate 32 = 0#32 ∧
    (vtablePtr + 40#64).toNat % 8 = 0 ∧ (tp + currentThreadIdTlsOff pl).toNat % 8 = 0 ∧
    (e1.kind = .stdio ∨ e1.kind = .localFile) ∧ (e2.kind = .stdio ∨ e2.kind = .localFile) ∧
    (lookupAuxvFirst auxPairs 51#64).toNat ≤ altStackAuxBound vg ∧
    (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧ auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64⌝ ∗
  tpidrOwn .discarded tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) .full 0#64 ∗
  ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
  MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
  ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗ ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
  ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗ ptsToU64 (vtablePtr + 40#64) dqVt mainFnAddr ∗
  langStartUnixInitGlobals pl dqPanic dqRoot dqPoison ∗ ptsToU32 (cleanupGlobalAddr pl) .full 3#32 ∗
  ptsToU64 (cleanupVtableAddr pl + 0x20#64) dqCleanupVtab (pl.atomAddr rtCleanupClosureAtom.id) ∗
  stdinStream stdinBytes ∗ fdOwn 1#64 dq1 e1 ∗ fdOwn 2#64 dq2 e2 ∗
  ErrnoOwn ∗ sigActionsOwn (fun _ => {}) ∗ sigMaskOwn 0#64 ∗ sigAltStackOwn {} ∗ physMem (altStackTotalPgLen auxPairs) ∗
  vaSlotsAt vg 2 ∗ P_main

/-- Shared exit postcondition body (under `∃ₛ base`) for `std::rt::lang_start_internal`. -/
abbrev langStartExitPostAtCommon (pl : LinkPlacement) (rb' : MachineRegs)
    (tp auxvPtr vtablePtr mainFnAddr argcVal argvVal base : BitVec 64) (retCode : BitVec 32)
    (dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64)) (stdoutPost : SepProp) : SepProp :=
  ⌜rb'.x0 = retCode.signExtend 64 ∧ MMAP_MIN_ADDR ≤ base.toNat ∧
    base.toNat % PAGE_SIZE = 0 ∧ base.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT⌝ ∗
  tpidrOwn .discarded tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTidOut 1#64 ∗
  ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
  MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
  ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗ ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
  ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗ ptsToU64 (vtablePtr + 40#64) dqVt mainFnAddr ∗
  langStartUnixPostGlobals pl tp base argcVal argvVal dqPanic dqRoot dqPoison ∗
  ptsToU32 (cleanupGlobalAddr pl) .full 0#32 ∗
  ptsToU64 (cleanupVtableAddr pl + 0x20#64) dqCleanupVtab (pl.atomAddr rtCleanupClosureAtom.id) ∗
  ErrnoOwn ∗ langStartSigActionsPost ∗ sigMaskOwn 0#64 ∗ sigAltStackOwn { sp := 0#64, size := 0#64, ssFlags := SS_DISABLE } ∗
  physMem (altStackTotalPgLen auxPairs - 4096) ∗ stdoutPost

/-- End-to-end `(vg : VaGranularity)` AAPCS64 contract for `std::rt::lang_start_internal` when
    `STDOUT` is initialized (or dummy-initialized during `rt::cleanup`). -/
@[expose] def langStartInternalAtSpec (vg : VaGranularity) (pl : LinkPlacement)
    (tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal : BitVec 64) (retCode : BitVec 32)
    (dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqOnce dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (stdinBytes : List (BitVec 8)) (e1 e2 : FdEntry) (mainStack dropGlueStack : Nat)
    (P_main lineWriterPost postMainRest : SepProp) : AbiSpec where
  stackNeed := 256 + Nat.max 544 (Nat.max mainStack (192 + Nat.max dropGlueStack 304))
  pre := fun rb => langStartEntryPreAt vg pl rb tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal
    dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2 lseFlag thrByte auxPairs stdinBytes e1 e2 P_main
  post := fun _ rb' => ∃ₛ base : BitVec 64,
    langStartExitPostAtCommon pl rb' tp auxvPtr vtablePtr mainFnAddr argcVal argvVal base retCode
      dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison lseFlag thrByte auxPairs
      (stdoutReentrantLockUnlocked pl ∗ stdoutLineWriterCleaned pl ∗ lineWriterPost ∗
        ptsToU32 (stdoutGlobalAddr pl + 56#64) dqOnce 0#32 ∗ postMainRest)

#derive_abi_frames langStartInternalAtSpec

/-- `(vg : VaGranularity)` contract for `std::rt::lang_start_internal` when `STDOUT` stays uninitialized (`3#32`). -/
@[expose] def langStartInternalUninitAtSpec (vg : VaGranularity) (pl : LinkPlacement)
    (tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal : BitVec 64) (retCode : BitVec 32)
    (dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64)) (stdinBytes : List (BitVec 8))
    (e1 e2 : FdEntry) (mainStack initStack : Nat) (P_main stdoutInitPost postMainRest : SepProp) : AbiSpec where
  stackNeed := 256 + Nat.max 544 (Nat.max mainStack (192 + Nat.max initStack 304))
  pre := fun rb => langStartEntryPreAt vg pl rb tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal
    dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2 lseFlag thrByte auxPairs stdinBytes e1 e2 P_main
  post := fun _ rb' => ∃ₛ base : BitVec 64,
    langStartExitPostAtCommon pl rb' tp auxvPtr vtablePtr mainFnAddr argcVal argvVal base retCode
      dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison lseFlag thrByte auxPairs
      (ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 0#32 ∗ stdoutInitPost ∗ postMainRest)

#derive_abi_frames langStartInternalUninitAtSpec

/-! ## 1b. Arbitrary-`stdinRes` Generalized Contracts -/

/-- Contract for `poll(fds, nfds, 0)` (`0 < nfds ≤ FsState.maxOpenFds`, `timeout = 0`,
    `ValidPpollStdioBuf nfds ufdsBs`, `stackNeed := 64`) parameterized over an arbitrary
    stdin resource `stdinRes : SepProp` preserved across the poll call. -/
@[expose] def pollStdioGenSpec (ufdsBs : List (BitVec 8)) (stdinRes : SepProp)
    (dq1 dq2 : Dfrac) (e1 e2 : FdEntry) : AbiSpec where
  stackNeed := 64
  pre := fun rb =>
    ⌜0 < (rb.x1.truncate 32).toNat ∧
      (rb.x1.truncate 32).toNat ≤ FsState.maxOpenFds ∧
      rb.x0.toNat + (rb.x1.truncate 32).toNat * 8 ≤ 2 ^ 64 ∧
      ValidPpollStdioBuf (rb.x1.truncate 32).toNat ufdsBs ∧
      rb.x2.truncate 32 = 0#32 ∧
      (e1.kind = .stdio ∨ e1.kind = .localFile) ∧
      (e2.kind = .stdio ∨ e2.kind = .localFile)⌝ ∗
    ptsTo rb.x0 .full ufdsBs ∗
    stdinRes ∗
    fdOwn 1#64 dq1 e1 ∗
    fdOwn 2#64 dq2 e2
  post := fun rb rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    ptsTo rb.x0 .full (ppollClearRevents ufdsBs) ∗
    stdinRes ∗
    fdOwn 1#64 dq1 e1 ∗
    fdOwn 2#64 dq2 e2

#derive_abi_frames pollStdioGenSpec

/-- External `MuslRust` leaf `AbiCallOk` dependencies invoked by `lang_start_internal`,
    `make_handler(true)`, and `drop_handler` at virtual-address granularity `vg`,
    parameterized over an arbitrary stdin resource `stdinRes : SepProp`. -/
structure LangStartMuslDepsGenAt (vg : VaGranularity) (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (calleeCtx : SepProp) (tp auxvPtr : BitVec 64)
    (dqThr dqLibc dqAuxv dq1 dq2 : Dfrac) (thrByte : BitVec 8)
    (auxPairs : List (BitVec 64 × BitVec 64)) (stdinRes : SepProp) (e1 e2 : FdEntry) : Prop where
  poll_ok : AbiCallOk onExit (pl.symAddr "poll") calleeCtx (pollStdioGenSpec stdioUfdsBs stdinRes dq1 dq2 e1 e2)
  signal_ok : ∀ acts : BitVec 32 → SigAction,
    AbiCallOk onExit (pl.symAddr "signal") calleeCtx (signalSpec pl dqThr thrByte acts)
  sysconf_ok : AbiCallOk onExit (pl.symAddr "sysconf") calleeCtx (sysconfPagesizeSpec (pl.symAddr "__libc") dqLibc)
  sigaction_query_ok : ∀ acts : BitVec 32 → SigAction,
    AbiCallOk onExit (pl.symAddr "sigaction") calleeCtx (sigactionQueryOldOwnUninitSpec acts)
  sigaction_set_ok : ∀ (acts : BitVec 32 → SigAction) (actBs : List (BitVec 8)),
    AbiCallOk onExit (pl.symAddr "sigaction") calleeCtx (sigactionSetNullSpec pl dqThr .full thrByte acts actBs)
  sigaltstack_query_ok : AbiCallOk onExit (pl.symAddr "sigaltstack") calleeCtx (sigaltstackQueryUossSpec {})
  sigaltstack_set_ok : ∀ (addr sz : BitVec 64), AbiCallOk onExit (pl.symAddr "sigaltstack") calleeCtx
    (sigaltstackSetNullSpec {} .full (leBytes64 addr ++ leBytes32 0#32 ++ [0#8, 0#8, 0#8, 0#8] ++ leBytes64 sz))
  sigaltstack_disable_ok : ∀ base : BitVec 64, AbiCallOk onExit (pl.symAddr "sigaltstack") calleeCtx
    (sigaltstackDisablePadSpec { sp := base + 4096#64, size := altStackDataSize auxPairs, ssFlags := 0#32 }
      (altStackDataSize auxPairs))
  getauxval_ok : AbiCallOk onExit (pl.symAddr "getauxval") calleeCtx
    (getauxvalSpec (pl.symAddr "__libc") auxvPtr dqLibc dqAuxv auxPairs)
  mmap_ok : AbiCallOk onExit (pl.symAddr "mmap") calleeCtx (mmapAnonRwSpecAt vg)
  mprotect_ok : AbiCallOk onExit (pl.symAddr "mprotect") calleeCtx
    (mprotectUninitToProtNoneSpec (pl.symAddr "__libc") dqLibc)
  munmap_ok : ∀ base : BitVec 64, AbiCallOk onExit (pl.symAddr "munmap") calleeCtx
    (munmapSpec (protNoneRange base 4096 ∗ ptsToUninit (base + 4096#64) (altStackTotalPgLen auxPairs - 4096))
      (altStackTotalPgLen auxPairs - 4096))
  errno_ok : AbiCallOk onExit (pl.symAddr "__errno_location") calleeCtx (errnoLocationSpec tp)

/-- Lift `LangStartMuslDepsGenAt vg` along a persistent context entailment `ctx' ⊢ ctx`. -/
theorem LangStartMuslDepsGenAt.mono_ctx {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx ctx' : SepProp} [SepPersistent ctx']
    {tp auxvPtr : BitVec 64} {dqThr dqLibc dqAuxv dq1 dq2 : Dfrac} {thrByte : BitVec 8}
    {auxPairs : List (BitVec 64 × BitVec 64)} {stdinRes : SepProp} {e1 e2 : FdEntry}
    (hctx : ctx' ⊢ ctx)
    (d : LangStartMuslDepsGenAt vg onExit pl ctx tp auxvPtr dqThr dqLibc dqAuxv dq1 dq2 thrByte auxPairs stdinRes e1 e2) :
    LangStartMuslDepsGenAt vg onExit pl ctx' tp auxvPtr dqThr dqLibc dqAuxv dq1 dq2 thrByte auxPairs stdinRes e1 e2 where
  poll_ok := AbiCallOk.mono_ctx hctx d.poll_ok
  signal_ok acts := AbiCallOk.mono_ctx hctx (d.signal_ok acts)
  sysconf_ok := AbiCallOk.mono_ctx hctx d.sysconf_ok
  sigaction_query_ok acts := AbiCallOk.mono_ctx hctx (d.sigaction_query_ok acts)
  sigaction_set_ok acts bs := AbiCallOk.mono_ctx hctx (d.sigaction_set_ok acts bs)
  sigaltstack_query_ok := AbiCallOk.mono_ctx hctx d.sigaltstack_query_ok
  sigaltstack_set_ok addr sz := AbiCallOk.mono_ctx hctx (d.sigaltstack_set_ok addr sz)
  sigaltstack_disable_ok base := AbiCallOk.mono_ctx hctx (d.sigaltstack_disable_ok base)
  getauxval_ok := AbiCallOk.mono_ctx hctx d.getauxval_ok
  mmap_ok := AbiCallOk.mono_ctx hctx d.mmap_ok
  mprotect_ok := AbiCallOk.mono_ctx hctx d.mprotect_ok
  munmap_ok base := AbiCallOk.mono_ctx hctx (d.munmap_ok base)
  errno_ok := AbiCallOk.mono_ctx hctx d.errno_ok

/-- Convert batch `LangStartMuslDepsAt` (`stdinStream stdinBytes`) into `LangStartMuslDepsGenAt`. -/
theorem LangStartMuslDepsAt.toGen {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp}
    {tp auxvPtr : BitVec 64} {dqThr dqLibc dqAuxv dq1 dq2 : Dfrac} {thrByte : BitVec 8}
    {auxPairs : List (BitVec 64 × BitVec 64)} {stdinBytes : List (BitVec 8)} {e1 e2 : FdEntry}
    (d : LangStartMuslDepsAt vg onExit pl ctx tp auxvPtr dqThr dqLibc dqAuxv dq1 dq2 thrByte auxPairs stdinBytes e1 e2) :
    LangStartMuslDepsGenAt vg onExit pl ctx tp auxvPtr dqThr dqLibc dqAuxv dq1 dq2 thrByte auxPairs
      (stdinStream stdinBytes) e1 e2 where
  poll_ok := d.poll_ok
  signal_ok := d.signal_ok
  sysconf_ok := d.sysconf_ok
  sigaction_query_ok := d.sigaction_query_ok
  sigaction_set_ok := d.sigaction_set_ok
  sigaltstack_query_ok := d.sigaltstack_query_ok
  sigaltstack_set_ok := d.sigaltstack_set_ok
  sigaltstack_disable_ok := d.sigaltstack_disable_ok
  getauxval_ok := d.getauxval_ok
  mmap_ok := d.mmap_ok
  mprotect_ok := d.mprotect_ok
  munmap_ok := d.munmap_ok
  errno_ok := d.errno_ok

/-- Runtime environment handed to `main` at `+0x390` (`blr x8`), parameterized over `stdinRes`. -/
@[expose] def langStartMainEnvGenPre (pl : LinkPlacement) (tp : BitVec 64)
    (dqLse dqPanic dqLibc dq1 dq2 : Dfrac) (lseFlag : BitVec 8)
    (stdinRes : SepProp) (e1 e2 : FdEntry) (P_main : SepProp) : SepProp :=
  tpidrOwn .discarded tp ∗
  ptsToU64 (tp + currentThreadIdTlsOff pl) .full 1#64 ∗
  ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
  ptsToU64 (pl.symAddr globalPanicCountSym) dqPanic 0#64 ∗
  ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
  ErrnoOwn ∗ stdinRes ∗ fdOwn 1#64 dq1 e1 ∗ fdOwn 2#64 dq2 e2 ∗ P_main

/-- Runtime environment handed to `main` at `+0x390` (`blr x8`), exposing `ARGC`/`ARGV` and `stdinRes`. -/
@[expose] def langStartMainArgsEnvGenPre (pl : LinkPlacement) (tp argcVal argvVal : BitVec 64)
    (dqLse dqPanic dqLibc dq1 dq2 : Dfrac) (lseFlag : BitVec 8)
    (stdinRes : SepProp) (e1 e2 : FdEntry) (P_main : SepProp) : SepProp :=
  ptsToU64 (unixGlobalsAddr pl + 24#64) .full argcVal ∗ ptsToU64 (unixGlobalsAddr pl + 32#64) .full argvVal ∗
  langStartMainEnvGenPre pl tp dqLse dqPanic dqLibc dq1 dq2 lseFlag stdinRes e1 e2 P_main

/-- Shared `(vg : VaGranularity)` entry precondition for `std::rt::lang_start_internal`
    parameterized over an arbitrary stdin resource `stdinRes : SepProp`. -/
abbrev langStartEntryPreGenAt (vg : VaGranularity) (pl : LinkPlacement) (rb : MachineRegs)
    (tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal : BitVec 64)
    (dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (stdinRes : SepProp) (e1 e2 : FdEntry) (P_main : SepProp) : SepProp :=
  ⌜rb.x0 = mainDataPtr ∧ rb.x1 = vtablePtr ∧ rb.x2 = argcVal ∧ rb.x3 = argvVal ∧ rb.x4.truncate 32 = 0#32 ∧
    (vtablePtr + 40#64).toNat % 8 = 0 ∧ (tp + currentThreadIdTlsOff pl).toNat % 8 = 0 ∧
    (e1.kind = .stdio ∨ e1.kind = .localFile) ∧ (e2.kind = .stdio ∨ e2.kind = .localFile) ∧
    (lookupAuxvFirst auxPairs 51#64).toNat ≤ altStackAuxBound vg ∧
    (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧ auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64⌝ ∗
  tpidrOwn .discarded tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) .full 0#64 ∗
  ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
  MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
  ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗ ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
  ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗ ptsToU64 (vtablePtr + 40#64) dqVt mainFnAddr ∗
  langStartUnixInitGlobals pl dqPanic dqRoot dqPoison ∗ ptsToU32 (cleanupGlobalAddr pl) .full 3#32 ∗
  ptsToU64 (cleanupVtableAddr pl + 0x20#64) dqCleanupVtab (pl.atomAddr rtCleanupClosureAtom.id) ∗
  stdinRes ∗ fdOwn 1#64 dq1 e1 ∗ fdOwn 2#64 dq2 e2 ∗
  ErrnoOwn ∗ sigActionsOwn (fun _ => {}) ∗ sigMaskOwn 0#64 ∗ sigAltStackOwn {} ∗ physMem (altStackTotalPgLen auxPairs) ∗
  vaSlotsAt vg 2 ∗ P_main

/-- End-to-end `(vg : VaGranularity)` AAPCS64 contract for `std::rt::lang_start_internal`
    parameterized over `stdinRes : SepProp` when `STDOUT` is initialized (or dummy-initialized
    during `rt::cleanup`). -/
@[expose] def langStartInternalGenAtSpec (vg : VaGranularity) (pl : LinkPlacement)
    (tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal : BitVec 64) (retCode : BitVec 32)
    (dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqOnce dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (stdinRes : SepProp) (e1 e2 : FdEntry) (mainStack dropGlueStack : Nat)
    (P_main lineWriterPost postMainRest : SepProp) : AbiSpec where
  stackNeed := 256 + Nat.max 544 (Nat.max mainStack (192 + Nat.max dropGlueStack 304))
  pre := fun rb => langStartEntryPreGenAt vg pl rb tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal
    dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2 lseFlag thrByte auxPairs stdinRes e1 e2 P_main
  post := fun _ rb' => ∃ₛ base : BitVec 64,
    langStartExitPostAtCommon pl rb' tp auxvPtr vtablePtr mainFnAddr argcVal argvVal base retCode
      dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison lseFlag thrByte auxPairs
      (stdoutReentrantLockUnlocked pl ∗ stdoutLineWriterCleaned pl ∗ lineWriterPost ∗
        ptsToU32 (stdoutGlobalAddr pl + 56#64) dqOnce 0#32 ∗ postMainRest)

#derive_abi_frames langStartInternalGenAtSpec

/-- `(vg : VaGranularity)` contract for `std::rt::lang_start_internal` parameterized over
    `stdinRes : SepProp` when `STDOUT` stays uninitialized (`3#32`). -/
@[expose] def langStartInternalUninitGenAtSpec (vg : VaGranularity) (pl : LinkPlacement)
    (tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal : BitVec 64) (retCode : BitVec 32)
    (dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64)) (stdinRes : SepProp)
    (e1 e2 : FdEntry) (mainStack initStack : Nat) (P_main stdoutInitPost postMainRest : SepProp) : AbiSpec where
  stackNeed := 256 + Nat.max 544 (Nat.max mainStack (192 + Nat.max initStack 304))
  pre := fun rb => langStartEntryPreGenAt vg pl rb tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal
    dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2 lseFlag thrByte auxPairs stdinRes e1 e2 P_main
  post := fun _ rb' => ∃ₛ base : BitVec 64,
    langStartExitPostAtCommon pl rb' tp auxvPtr vtablePtr mainFnAddr argcVal argvVal base retCode
      dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison lseFlag thrByte auxPairs
      (ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 0#32 ∗ stdoutInitPost ∗ postMainRest)

#derive_abi_frames langStartInternalUninitGenAtSpec

private theorem reaches_pull_pure_at {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C : SepProp} {P : Prop} {R : SepProp} {post : BitVec 64 → SepProp}
    (h : P → Reaches onExit pc (A ∗ B ∗ C ∗ R) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ (⌜P⌝ ∗ R)) post :=
  Reaches.mono_pre (P' := ⌜P⌝ ∗ (A ∗ B ∗ C ∗ R)) (by sep_perm) (Reaches.pure_left h)

private theorem reaches_pull_pure_4th_at {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C : SepProp} {P : Prop} {S R : SepProp} {post : BitVec 64 → SepProp}
    (h : P → Reaches onExit pc (A ∗ B ∗ C ∗ S ∗ R) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ (⌜P⌝ ∗ S) ∗ R) post :=
  Reaches.mono_pre (P' := ⌜P⌝ ∗ (A ∗ B ∗ C ∗ S ∗ R)) (by sep_perm) (Reaches.pure_left h)

/-! ## 2. Unified `lang_start_internal` Init-to-`main` & Post-`main` Stepping Proofs -/

private def langStartSavedRegs (sp1 : BitVec 64) (rb : MachineRegs) : SepProp :=
  ptsTo (sp1 + 0xa0#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsTo (sp1 + 0xb0#64) .full (leBytes64 rb.x28 ++ leBytes64 rb.x27) ∗
  ptsTo (sp1 + 0xc0#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
  ptsTo (sp1 + 0xd0#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
  ptsTo (sp1 + 0xe0#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
  ptsTo (sp1 + 0xf0#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)

private def langStartPostInitFrame (pl : LinkPlacement) (sp1 : BitVec 64) (rb : MachineRegs)
    (auxvPtr vtablePtr mainFnAddr base : BitVec 64)
    (dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqRoot dqPoison : Dfrac)
    (thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64)) : SepProp :=
  langStartSavedRegs sp1 rb ∗
  ptsTo sp1 .full (handlerActBytes (pl.atomAddr signalHandlerAtomId) 0#64) ∗
  ptsToUninit (sp1 + 152#64) 8 ∗
  MuslSigactionGlobals pl ∗
  ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
  ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
  ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
  ptsToU64 (vtablePtr + 40#64) dqVt mainFnAddr ∗
  ptsToU8 (unixGlobalsAddr pl + 4#64) .full 1#8 ∗
  ptsToU64 (unixGlobalsAddr pl + 16#64) .full 1#64 ∗
  ptsToU64 (unixGlobalsAddr pl + 80#64) .full (base + 4096#64) ∗
  ptsToU64 (unixGlobalsAddr pl + 88#64) .full 4096#64 ∗
  ptsToU64 (unixGlobalsAddr pl + 96#64) .full 1#64 ∗
  ptsToU64 (unixGlobalsAddr pl + 104#64) .full 0#64 ∗
  ptsToU64 (unixGlobalsAddr pl + 40#64) dqRoot 0#64 ∗
  ptsToU32 (unixGlobalsAddr pl + 64#64) .full 0#32 ∗
  ptsToU8 (unixGlobalsAddr pl + 68#64) dqPoison 0#8 ∗
  ptsToU64 (unixGlobalsAddr pl + 72#64) .full 0#64 ∗
  ptsToU32 (cleanupGlobalAddr pl) .full 3#32 ∗
  ptsToU64 (cleanupVtableAddr pl + 0x20#64) dqCleanupVtab (pl.atomAddr rtCleanupClosureAtom.id) ∗
  langStartSigActionsPost ∗
  sigMaskOwn 0#64 ∗
  altStackInstalled base auxPairs

private theorem stackBelow_extract_cap_at (sp : BitVec 64) (cap : Nat) :
    StackBelow sp cap ⊢ ⌜cap ≤ sp.toNat⌝ ∗ StackBelow sp cap := by
  unfold StackBelow
  refine pure_sepConj_elim_left fun h =>
    Entails.trans (by sep_perm : _ ⊢ emp ∗ emp ∗ _)
      (sepConj_mono (pure_intro h) (sepConj_mono (pure_intro h) (Entails.refl _)))

private theorem stdioUfdsBs_split :
    stdioUfdsBs = leBytes64 0#64 ++ leBytes64 1#64 ++ leBytes64 2#64 := by decide

private theorem ppollClearRevents_stdioUfdsBs :
    ppollClearRevents stdioUfdsBs = stdioUfdsBs := by decide

private theorem validPpollStdioBuf_stdioUfdsBs :
    ValidPpollStdioBuf 3 stdioUfdsBs := by
  unfold ValidPpollStdioBuf stdioUfdsBs
  decide

private theorem rtSimd_advance {a b b' c : MachineRegs}
    (h1 : RtSimdCalleeSaved a b) (hcs : CalleeSavedPreserved b' c)
    (heq : RtSimdCalleeSaved b b' := by exact {}) : RtSimdCalleeSaved a c :=
  (h1.trans heq).trans (RtSimdCalleeSaved.of_cs hcs)

private theorem pull_outline_cas_ret {rb0 rb1 : MachineRegs} {v : BitVec 64} :
    ⌜rb1.x0 = v ∧ OutlineAtomicPreserved rb0 rb1⌝ ⊢ ⌜rb1.x0 = v⌝ :=
  Entails.trans (by sep_perm : _ ⊢ ⌜rb1.x0 = v ∧ OutlineAtomicPreserved rb0 rb1⌝ ∗ emp)
    (pure_sepConj_elim_left fun h => pure_intro h.1)

private theorem ptsTo_uninit_of_len (addr : BitVec 64) (bs : List (BitVec 8)) (n : Nat)
    (hlen : bs.length = n := by decide) :
    ptsTo addr .full bs ⊢ |==> ptsToUninit addr n := by
  rw [← hlen]; exact ptsTo_uninit_of_full _ _

private theorem or_6_of_aligned16 {a : BitVec 64} (h : a.toNat % 16 = 0) :
    (a ||| 6#64) = a + 6#64 := by
  have hlow : a &&& 15#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    rw [Nat.and_two_pow_sub_one_eq_mod a.toNat 4]
    exact h
  bv_solve

private theorem signExtend32_mask_eq (x : BitVec 64) :
    (x &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
      (if x.getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
        ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) =
    BitVec.signExtend 64 (BitVec.truncate 32 x) := by
  bv_solve

private theorem ptsTo_append_of_len {addr : BitVec 64} {bs1 bs2 : List (BitVec 8)} {n : Nat}
    (hlen : bs1.length = n) (h : n + bs2.length ≤ 2 ^ 64) :
    ptsTo addr .full (bs1 ++ bs2) = (ptsTo addr .full bs1 ∗ ptsTo (addr + BitVec.ofNat 64 n) .full bs2) := by
  subst hlen; exact ptsTo_append h

private theorem handlerActBytes_from_chunks (sp h : BitVec 64) :
    (ptsTo sp .full (leBytes64 h ++ leBytes64 ({} : SigAction).mask) ∗
      ptsTo (sp + 16#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
      ptsTo (sp + 48#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
      ptsTo (sp + 80#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
      ptsTo (sp + 112#64) .full (List.replicate 24 0#8 ++ leBytes32 0x08000004#32 ++ List.replicate 4 0#8) ∗
      ptsTo (sp + 144#64) .full (leBytes64 0#64)) ⊢
    ptsTo sp .full (handlerActBytes h 0#64) := by
  let hd := leBytes64 h ++ leBytes64 ({} : SigAction).mask
  let z32 := leBytes128 0#128 ++ leBytes128 0#128
  let mid := List.replicate 24 0#8 ++ leBytes32 0x08000004#32 ++ List.replicate 4 0#8
  have hz32 : z32 = List.replicate 32 0#8 := by decide
  have hz12 : List.replicate 4 0#8 ++ leBytes64 0#64 = zeroBytes12 := by decide
  have hz120 : z32 ++ (z32 ++ (z32 ++ List.replicate 24 0#8)) = zeroBytes120 := by
    rw [hz32]; unfold zeroBytes120; decide
  have hfull : handlerActBytes h 0#64 = hd ++ (z32 ++ (z32 ++ (z32 ++ (mid ++ leBytes64 0#64)))) := by
    unfold handlerActBytes; dsimp only [hd, mid]
    rw [← hz120, ← hz12]
    change leBytes64 h ++ leBytes64 0#64 ++ _ = leBytes64 h ++ leBytes64 0#64 ++ _
    simp only [List.append_assoc]
  have hlen_z32 : z32.length = 32 := by rw [hz32]; simp
  have hlen_mid : mid.length = 32 := by simp [mid, leBytes32]
  have hlen_l8 : (leBytes64 0#64).length = 8 := by simp [leBytes64]
  rw [hfull,
      ptsTo_append_of_len (bs1 := hd) (n := 16) (by simp [hd, leBytes64])
        (by simp [List.length_append, hlen_z32, hlen_mid, hlen_l8]),
      ptsTo_append_of_len (bs1 := z32) (n := 32) hlen_z32
        (by simp [List.length_append, hlen_z32, hlen_mid, hlen_l8]),
      ptsTo_append_of_len (bs1 := z32) (n := 32) hlen_z32
        (by simp [List.length_append, hlen_z32, hlen_mid, hlen_l8]),
      ptsTo_append_of_len (bs1 := z32) (n := 32) hlen_z32
        (by simp [List.length_append, hlen_mid, hlen_l8]),
      ptsTo_append_of_len (bs1 := mid) (n := 32) hlen_mid (by simp [hlen_l8])]
  simp only [BitVec.add_assoc]; sep_perm

private theorem handlerActBytes_split_eq (sp h : BitVec 64) :
    ptsTo sp .full (handlerActBytes h 0#64) =
      (ptsTo sp .full (leBytes64 h ++ leBytes64 0#64) ∗
       ptsTo (sp + 16#64) .full zeroBytes120 ∗
       ptsTo (sp + 136#64) .full (leBytes32 0x08000004#32) ∗
       ptsTo (sp + 140#64) .full zeroBytes12) := by
  let hd := leBytes64 h ++ leBytes64 0#64
  have hlen120 : zeroBytes120.length = 120 := by simp [zeroBytes120]
  have hlen4 : (leBytes32 0x08000004#32).length = 4 := by simp [leBytes32]
  have hlen12 : zeroBytes12.length = 12 := by simp [zeroBytes12]
  have h1 : handlerActBytes h 0#64 = hd ++ (zeroBytes120 ++ (leBytes32 0x08000004#32 ++ zeroBytes12)) := by
    unfold handlerActBytes; simp only [hd, List.append_assoc]
  rw [h1,
      ptsTo_append_of_len (bs1 := hd) (n := 16) (by simp [hd, leBytes64])
        (by simp [List.length_append, hlen120, hlen4, hlen12]),
      ptsTo_append_of_len (bs1 := zeroBytes120) (n := 120) hlen120
        (by simp [List.length_append, hlen4, hlen12]),
      ptsTo_append_of_len (bs1 := leBytes32 0x08000004#32) (n := 4) hlen4 (by simp [hlen12])]
  simp only [BitVec.add_assoc]; rfl

private theorem lang_start_internal_enter_main_core (vg : VaGranularity)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx R : SepProp} [SepPersistent ctx]
    {rb : MachineRegs} {cap : Nat} {post : BitVec 64 → SepProp}
    (tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal : BitVec 64)
    (dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (stdinRes : SepProp) (e1 e2 : FdEntry) (P_main : SepProp)
    (hlk : LangStartLinked pl)
    (hcode : ctx ⊢ langStartCodeCtx pl)
    (hdeps : LangStartMuslDepsGenAt vg onExit pl ctx tp auxvPtr dqThr dqLibc dqAuxv dq1 dq2
      thrByte auxPairs stdinRes e1 e2)
    (hsp_al : rb.sp.toNat % 16 = 0)
    (hcap : 256 + 544 ≤ cap)
    (hcont : ∀ (base : BitVec 64) (rb_main : MachineRegs),
      MMAP_MIN_ADDR ≤ base.toNat →
      base.toNat % PAGE_SIZE = 0 →
      base.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT →
      cap ≤ rb.sp.toNat →
      (tp + currentThreadIdTlsOff pl).toNat % 8 = 0 →
      (lookupAuxvFirst auxPairs 51#64).toNat ≤ altStackAuxBound vg →
      (∀ p ∈ auxPairs, p.1 ≠ 0#64) →
      auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64 →
      rb_main.x0 = mainDataPtr →
      rb_main.sp = rb.sp - 256#64 →
      rb_main.sp.toNat % 16 = 0 →
      rb_main.x29 = rb.sp - 96#64 →
      rb_main.x30 = pl.atomAddr langStartInternalAtom.id + 0x394#64 →
      RtSimdCalleeSaved rb rb_main →
      Reaches onExit mainFnAddr
        (ctx ∗ regsOwn rb_main ∗ StackBelow (rb.sp - 256#64) (cap - 256) ∗
          langStartMainArgsEnvGenPre pl tp argcVal argvVal dqLse dqPanic dqLibc dq1 dq2
            lseFlag stdinRes e1 e2 P_main ∗
          langStartPostInitFrame pl (rb.sp - 256#64) rb auxvPtr vtablePtr mainFnAddr base
            dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqRoot dqPoison thrByte auxPairs ∗ R)
        post) :
    Reaches onExit (pl.atomAddr langStartInternalAtom.id)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        langStartEntryPreGenAt vg pl rb tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal
          dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2
          lseFlag thrByte auxPairs stdinRes e1 e2 P_main ∗ R)
      post := by
  dsimp only [langStartEntryPreGenAt]
  refine reaches_pull_pure_4th_at fun ⟨hx0, hx1, hx2, hx3, hw4, _hvtab_al, htls_al, he1, he2, haux_51, haux_nz, haux_bnd⟩ => ?_
  refine Reaches.mono_pre (by sep_perm : _ ⊢ StackBelow rb.sp cap ∗ _) ?_
  refine Reaches.mono_pre
    (Entails.trans (sepConj_mono (stackBelow_extract_cap_at rb.sp cap) (Entails.refl _)) (by sep_perm)) ?_
  refine Reaches.pure_left fun hcap_le_sp => ?_
  have hcodeLs : ctx ⊢ CodeAtomLoaded langStartInternalAtom pl :=
    Entails.trans hcode (by dsimp only [langStartCodeCtx, langStartCleanupCodeCtx]; sep_cancel)
  have hcas8_relax := AbiCallOk.mono_ctx (ctx' := ctx)
    (Entails.trans hcode (by dsimp only [langStartCodeCtx]; sep_cancel))
    (aarch64_cas8_relax_sym_ok (onExit := onExit) dqLse lseFlag 0#64 hlk.sym_cas8_relax)
  have hmake_raw := make_handler_main_at_ok_of_deps vg onExit pl ctx (pl.symAddr "__libc") auxvPtr
    .full .full dqLibc dqAuxv auxPairs
    hdeps.sigaltstack_query_ok hdeps.getauxval_ok hdeps.mmap_ok hdeps.mprotect_ok hdeps.sigaltstack_set_ok
    hlk.ven_mk_c8 hlk.ven_mk_dc hlk.ven_mk_110 hlk.ven_mk_128 hlk.ven_mk_148
  have hmake := AbiCallOk.mono_ctx (ctx' := ctx)
    (Entails.trans (by sep_cancel : ctx ⊢ ctx ∗ ctx)
      (Entails.trans (sepConj_mono_left ctx hcode) (by dsimp only [langStartCodeCtx]; sep_cancel)))
    hmake_raw
  have hven7c := hlk.ven_ls_7c
  have hvenb4 := hlk.ven_ls_b4
  have hven248 := hlk.ven_ls_248
  have hven258 := hlk.ven_ls_258
  have hven290 := hlk.ven_ls_290
  have hven2d8 := hlk.ven_ls_2d8
  have hven308 := hlk.ven_ls_308
  have hven318 := hlk.ven_ls_318
  have hven374 := hlk.ven_ls_374
  have hunix_al := hlk.unix_align
  have hunix_bnd := hlk.unix_bound
  let sp1 : BitVec 64 := rb.sp - 256#64
  have hsp1_def : rb.sp - 256#64 = sp1 := rfl
  have hsp1_al : sp1.toNat % 16 = 0 := by dsimp only [sp1]; bv_omega
  have hsp1_ne0 : sp1 ≠ 0#64 := by dsimp only [sp1]; bv_omega
  have hsp1_ub152 : sp1.toNat + 152 ≤ 2 ^ 64 := by dsimp only [sp1]; bv_omega
  have hsp1_ub24 : sp1.toNat + 24 ≤ 2 ^ 64 := by dsimp only [sp1]; bv_omega
  have hcap_rem : 544 ≤ cap - 256 := by omega
  have hsbSplit : StackBelow rb.sp cap = StackBelow sp1 (cap - 256) ∗ ptsToUninit sp1 256 := by
    have h := stackBelow_free_uninit (sp := rb.sp) (rem := cap - 256) (frame := 256) (by omega)
    rw [show cap - 256 + 256 = cap by omega] at h
    exact h.symm
  rw [hsbSplit]
  dsimp only [langStartUnixInitGlobals]
  have hctx_code : ctx ⊢ ctx ∗ CodeAtomLoaded langStartInternalAtom pl :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx hcodeLs)
  refine Reaches.mono_pre
    (Entails.trans (by sep_perm : _ ⊢ ctx ∗ _)
      (Entails.trans (sepConj_mono hctx_code (Entails.refl _))
        (by sep_perm : _ ⊢ ctx ∗ CodeAtomLoaded langStartInternalAtom pl ∗ regsOwn rb ∗
          StackBelow sp1 (cap - 256) ∗ ptsToUninit sp1 256 ∗ _))) ?_
  stack_frame split sp1 [160, 16, 16, 16, 16, 16, 16]
  sym_steps to 0x04c
  have hbr4c : ((0#64 : BitVec 64) != 0#64) = false := by decide
  sym_branch hbr4c
  sym_steps to 0x068
  have hbr68 : (0#64 + 1#64 == 0#64) = false := by decide
  sym_branch hbr68
  sym_steps to 0x07c
  have hres_unix96 :
      pl.resolveTarget (.atom rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0AtomId 0) 96 =
      unixGlobalsAddr pl + 96#64 := by
    simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, unixGlobalsAddr]
  rw [hres_unix96]
  sym_call hcas8_relax
  have hcs0 := rtSimd_advance (RtSimdCalleeSaved.refl rb) hcs; clear hcs
  sep_apply pull_outline_cas_ret
  refine Reaches.mono_pre (by sep_perm : _ ⊢ ⌜rb_ret.x0 = 0#64⌝ ∗ _) ?_
  refine Reaches.pure_left fun hcas0 => ?_
  rw [hcas0]
  sym_steps to 0x088
  sym_branch hbr88
  stack_frame split sp1 [16, 8, 136]
  sym_steps to 0x0b4
  sep_rw [← ptsTo_append (addr := sp1) (bs1 := leBytes64 0#64 ++ leBytes64 1#64) (bs2 := leBytes64 2#64) (by decide)]
  rw [← stdioUfdsBs_split]
  have hvalid_ufds : ValidPpollStdioBuf (BitVec.truncate 32 3#64).toNat stdioUfdsBs :=
    validPpollStdioBuf_stdioUfdsBs
  sym_call hdeps.poll_ok
  have hcs1 := rtSimd_advance hcs0 hcs; clear hcs hcs0
  refine Reaches.mono_pre (by sep_perm : _ ⊢ ⌜rb_ret.x0 = 0#64⌝ ∗ _) ?_
  refine Reaches.pure_left fun hpoll0 => ?_
  rw [hpoll0, ppollClearRevents_stdioUfdsBs, stdioUfdsBs_split]
  sym_steps to 0x0bc
  sym_branch hbrbc
  -- 3-iteration POLLNVAL check loop (`+0x400` → `+0x42c` × 3 → `+0x1f8`)
  have hor6 : (rb.sp - 256#64 ||| 6#64) = sp1 + 6#64 := or_6_of_aligned16 hsp1_al
  sym_steps to 0x424
  rw [hor6]
  sym_branch hloop1
  sym_steps to 0x42c
  sym_branch htbz1
  sym_steps to 0x424
  sym_branch hloop2
  sym_steps to 0x42c
  sym_branch htbz2
  sym_steps to 0x424
  sym_branch hloop3
  sym_steps to 0x42c
  sym_branch htbz3
  sym_steps to 0x424
  sym_branch hloop4
  -- `SIGPIPE` reset (`w23 = 0`)
  sym_steps to 0x204
  rw [hw4]
  sym_branch hsp_gt
  sym_steps to 0x208
  sym_branch hsp_z
  sym_steps to 0x248
  have hvalid_sigpipe : ValidMuslSignum (BitVec.truncate 32 13#64) := by unfold ValidMuslSignum; decide
  sym_call (hdeps.signal_ok (fun _ => {}))
  have hcs2 := rtSimd_advance hcs1 hcs; clear hcs hcs1
  refine Reaches.mono_pre (by sep_perm : _ ⊢ ⌜rb_ret.x0 = 0#64⌝ ∗
      (∃ₛ newSa : SigAction, sigActionsOwn (updateSigActions (fun _ => {}) 13#32 newSa)) ∗ _) ?_
  refine Reaches.pure_left fun hsig0 => ?_
  rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun saPipe => ?_
  let acts1 := updateSigActions (fun _ => {}) 13#32 saPipe
  rw [hsig0]
  sym_steps to 0x250
  sym_branch hsig_ne
  -- `sysconf(_SC_PAGESIZE = 30)` → `4096`
  sym_steps to 0x258
  sym_call hdeps.sysconf_ok
  have hcs3 := rtSimd_advance hcs2 hcs; clear hcs hcs2
  refine Reaches.mono_pre (by sep_perm : _ ⊢ ⌜rb_ret.x0 = 4096#64⌝ ∗ _) ?_
  refine Reaches.pure_left fun hsys0 => ?_
  rw [hsys0]
  -- Reclaim `[sp1..sp1+24]` back into `ptsToUninit sp1 160`, then zero `[sp1..sp1+152]`
  sym_bupd (ptsTo_uninit_of_len sp1 (leBytes64 0#64 ++ leBytes64 1#64 ++ leBytes64 2#64) 24)
  have hjoin160 : (ptsToUninit sp1 24 ∗ ptsToUninit (sp1 + 24#64) 136) = ptsToUninit sp1 160 :=
    (ptsToUninit_add (addr := sp1) (m := 24) (n := 136) (by decide)).symm
  sep_rw [hjoin160]
  stack_frame split sp1 [16, 32, 32, 32, 32, 8, 8]
  sym_steps to 0x290
  -- Reclaim `[sp1..sp1+16]` and `[sp1+0x88..sp1+0x8c]` to `ptsToUninit` for `sigaction(11, NULL, sp1)`
  sym_bupd (ptsTo_uninit_of_len sp1 (List.replicate 16 0#8) 16)
  ptsTo_focus (sp1 + 112#64) 24 4
  sym_bupd (ptsTo_uninit_of_len (sp1 + 0x88#64) (List.replicate 4 0#8) 4)
  have hvalid_sigsegv : ValidMuslSignum (BitVec.truncate 32 11#64) := by unfold ValidMuslSignum; decide
  sym_call (hdeps.sigaction_query_ok acts1)
  have hcs4 := rtSimd_advance hcs3 hcs; clear hcs hcs3
  refine Reaches.mono_pre (by sep_perm : _ ⊢ ⌜rb_ret.x0 = 0#64⌝ ∗ _) ?_
  refine Reaches.pure_left fun hsaq1 => ?_
  have hacts1_11 : acts1 (BitVec.truncate 32 11#64) = {} := by
    simp [acts1]
  rw [hsaq1, hacts1_11]
  sym_steps to 0x298
  sym_branch hbr298
  sym_steps to 0x2c0
  sym_branch hbr2c0
  sym_steps to 0x2d8
  sym_call hmake
  have hcs5 := rtSimd_advance hcs4 hcs; clear hcs hcs4
  refine Reaches.mono_pre (by sep_perm : _ ⊢
      (∃ₛ base : BitVec 64,
        ⌜rb_ret.x0 = base + 4096#64 ∧ rb_ret.x0 ≠ 0#64 ∧ MMAP_MIN_ADDR ≤ base.toNat ∧
          base.toNat % PAGE_SIZE = 0 ∧ base.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT⌝ ∗
        ptsToU8 (unixGlobalsAddr pl + 4#64) .full 1#8 ∗
        ptsToU64 (unixGlobalsAddr pl + 88#64) .full 4096#64 ∗
        ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
        ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
        ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
        ErrnoOwn ∗
        sigAltStackOwn { sp := base + 4096#64, size := altStackDataSize auxPairs, ssFlags := 0#32 } ∗
        protNoneRange base 4096 ∗
        ptsToUninit (base + 4096#64) (altStackTotalPgLen auxPairs - 4096) ∗
        anonRange base (altStackTotalPgLen auxPairs)) ∗ _) ?_
  rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun base => ?_
  refine Reaches.mono_pre (by sep_perm : _ ⊢
      ⌜rb_ret.x0 = base + 4096#64 ∧ rb_ret.x0 ≠ 0#64 ∧ MMAP_MIN_ADDR ≤ base.toNat ∧
        base.toNat % PAGE_SIZE = 0 ∧ base.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT⌝ ∗ _) ?_
  refine Reaches.pure_left fun ⟨hbase_ret, _hbase_ne0, hmin, hpg, hlim⟩ => ?_
  sym_steps to 0x308
  rw [hsp1_def]
  have hflag_eq :
      BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 4#64) &&& 18446744069414649855#64 ||| 134217728#64) =
      0x08000004#32 := by decide
  rw [hflag_eq]
  have hunfocus :
      (ptsTo (sp1 + 136#64) .full (leBytes32 0x08000004#32) ∗
        PtsToFocusedRest (sp1 + 112#64) .full (leBytes128 0#128 ++ leBytes128 0#128) 24 4) ⊢
      ptsTo (sp1 + 112#64) .full (List.replicate 24 0#8 ++ leBytes32 0x08000004#32 ++ List.replicate 4 0#8) :=
    ptsTo_unfocus_write (by bv_omega) (by decide) (by decide)
  sep_apply hunfocus
  sep_apply (handlerActBytes_from_chunks sp1 (pl.atomAddr signalHandlerAtomId))
  have hvalid11 : ValidMuslSigactionSet LINUX_SIGSEGV (handlerActBytes (pl.atomAddr signalHandlerAtomId) 0#64) :=
    validMuslSigactionSet_handler _ _ (Or.inl rfl)
  sym_call (hdeps.sigaction_set_ok acts1 (handlerActBytes (pl.atomAddr signalHandlerAtomId) 0#64))
  have hcs6 := rtSimd_advance hcs5 hcs; clear hcs hcs5
  refine Reaches.mono_pre (by sep_perm : _ ⊢ ⌜rb_ret.x0 = 0#64⌝ ∗
      (∃ₛ newSa : SigAction, sigActionsOwn (updateSigActions acts1 LINUX_SIGSEGV newSa)) ∗ _) ?_
  refine Reaches.pure_left fun _ => ?_
  rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun saSegv => ?_
  let acts2 := updateSigActions acts1 LINUX_SIGSEGV saSegv
  -- Split `[sp1..sp1+152]` to reclaim `[sp1..sp1+16]` & `[sp1+136..sp1+140]` for `sigaction(7, NULL, sp1)`
  sep_rw [handlerActBytes_split_eq sp1 (pl.atomAddr signalHandlerAtomId)]
  sym_bupd (ptsTo_uninit_of_len sp1 (leBytes64 (pl.atomAddr signalHandlerAtomId) ++ leBytes64 0#64) 16
    (by simp [leBytes64]))
  sym_bupd (ptsTo_uninit_of_len (sp1 + 136#64) (leBytes32 0x08000004#32) 4)
  sym_steps to 0x318
  have hvalid_sigbus : ValidMuslSignum (BitVec.truncate 32 7#64) := by unfold ValidMuslSignum; decide
  sym_call (hdeps.sigaction_query_ok acts2)
  have hcs7 := rtSimd_advance hcs6 hcs; clear hcs hcs6
  refine Reaches.mono_pre (by sep_perm : _ ⊢ ⌜rb_ret.x0 = 0#64⌝ ∗ _) ?_
  refine Reaches.pure_left fun hsaq2 => ?_
  have hacts2_7 : acts2 (BitVec.truncate 32 7#64) = {} := by
    simp [acts2, acts1, LINUX_SIGSEGV]
  rw [hsaq2, hacts2_7]
  sym_steps to 0x320
  sym_branch hbr320
  sym_steps to 0x32c
  sym_branch hbr32c
  sym_steps to 0x374
  rw [hflag_eq]
  have hmask0 : ({} : SigAction).mask = 0#64 := rfl
  rw [hmask0]
  sep_rw [← handlerActBytes_split_eq sp1 (pl.atomAddr signalHandlerAtomId)]
  have hvalid7 : ValidMuslSigactionSet LINUX_SIGBUS (handlerActBytes (pl.atomAddr signalHandlerAtomId) 0#64) :=
    validMuslSigactionSet_handler _ _ (Or.inr rfl)
  sym_call (hdeps.sigaction_set_ok acts2 (handlerActBytes (pl.atomAddr signalHandlerAtomId) 0#64))
  have hcs8 := rtSimd_advance hcs7 hcs; clear hcs hcs7
  refine Reaches.mono_pre (by sep_perm : _ ⊢ ⌜rb_ret.x0 = 0#64⌝ ∗
      (∃ₛ newSa : SigAction, sigActionsOwn (updateSigActions acts2 LINUX_SIGBUS newSa)) ∗ _) ?_
  refine Reaches.pure_left fun _ => ?_
  rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun saBus => ?_
  let acts3 := updateSigActions acts2 LINUX_SIGBUS saBus
  have hacts3_post : sigActionsOwn acts3 ⊢ langStartSigActionsPost := by
    rw [langStartSigActionsPost_def]
    refine Entails.trans (pure_sepConj_intro_left (by
      simp [acts3, acts2, acts1, LINUX_SIGABRT, LINUX_SIGBUS, LINUX_SIGSEGV] :
        acts3 LINUX_SIGABRT = {}) (Entails.refl _)) ?_
    exact sepExists_intro (fun acts => ⌜acts LINUX_SIGABRT = {}⌝ ∗ sigActionsOwn acts) acts3
  sep_apply hacts3_post
  -- Store `ARGC`/`ARGV`, load `mainFnAddr` from vtable, and step `blr x8` at `+0x390`
  sym_steps to 0x390
  sym_step
  sym_bind_regs rb_main
  refine Reaches.mono_pre ?_
    (hcont base rb_main hmin hpg hlim hcap_le_sp htls_al haux_51 haux_nz haux_bnd hx0 rfl hsp1_al
      (by dsimp only [rb_main, sp1]; bv_omega) rfl (hcs8.trans {}))
  dsimp only [langStartMainArgsEnvGenPre, langStartMainEnvGenPre, langStartPostInitFrame,
    langStartSavedRegs, altStackInstalled, langStartThreadInfoGlobals]
  rw [hbase_ret, hx2, hx3]
  sep_cancel

/-- Non-returning / diverging continuation theorem for `std::rt::lang_start_internal` at
    virtual-address granularity `vg` and arbitrary stdin resource `stdinRes : SepProp`:
    executes runtime initialization (`__aarch64_cas8_relax`, `poll`, `signal`, `sysconf`,
    `sigaction` × 4, `make_handler`, and `ARGC`/`ARGV` stores) and steps `blr x8` directly
    into `mainFnAddr` targeting an arbitrary postcondition `divPost : BitVec 64 → SepProp`
    without requiring `main` to return to `rt::cleanup`. -/
theorem lang_start_internal_enter_main_gen_at_reaches (vg : VaGranularity)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {appCtx R : SepProp} [SepPersistent appCtx]
    {rb : MachineRegs} {cap : Nat} {divPost : BitVec 64 → SepProp}
    (tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal : BitVec 64)
    (dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (stdinRes : SepProp) (e1 e2 : FdEntry) (P_main : SepProp)
    (hlk : LangStartLinked pl)
    (hcode : appCtx ⊢ langStartCodeCtx pl)
    (hdeps : LangStartMuslDepsGenAt vg onExit pl appCtx tp auxvPtr dqThr dqLibc dqAuxv dq1 dq2
      thrByte auxPairs stdinRes e1 e2)
    (hsp_al : rb.sp.toNat % 16 = 0)
    (hcap : 256 + 544 ≤ cap)
    (hmain : ∀ (rb_main : MachineRegs) (R_main : SepProp),
      rb_main.x0 = mainDataPtr →
      rb_main.sp = rb.sp - 256#64 →
      rb_main.sp.toNat % 16 = 0 →
      rb_main.x30 = pl.atomAddr langStartInternalAtom.id + 0x394#64 →
      Reaches onExit mainFnAddr
        (appCtx ∗ regsOwn rb_main ∗ StackBelow rb_main.sp (cap - 256) ∗
          langStartMainArgsEnvGenPre pl tp argcVal argvVal dqLse dqPanic dqLibc dq1 dq2
            lseFlag stdinRes e1 e2 P_main ∗ R_main)
        divPost) :
    Reaches onExit (pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std2rt19lang_start_internal")
      (appCtx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        langStartEntryPreGenAt vg pl rb tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal
          dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2
          lseFlag thrByte auxPairs stdinRes e1 e2 P_main ∗ R)
      divPost := by
  rw [hlk.sym_lang_start]
  refine lang_start_internal_enter_main_core vg tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal
    dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2 lseFlag thrByte
    auxPairs stdinRes e1 e2 P_main hlk hcode hdeps hsp_al hcap ?_
  intro base rb_main _ _ _ _ _ _ _ _ hx0 hsp hsp_al' _ hx30 _
  refine Reaches.mono_pre ?_
    (hmain rb_main
      (langStartPostInitFrame pl (rb.sp - 256#64) rb auxvPtr vtablePtr mainFnAddr base
        dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqRoot dqPoison thrByte auxPairs ∗ R)
      hx0 hsp hsp_al' hx30)
  rw [hsp]; sep_perm

/-- Batch `stdinStream` specialization of `lang_start_internal_enter_main_gen_at_reaches`. -/
theorem lang_start_internal_enter_main_at_reaches (vg : VaGranularity)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {appCtx R : SepProp} [SepPersistent appCtx]
    {rb : MachineRegs} {cap : Nat} {divPost : BitVec 64 → SepProp}
    (tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal : BitVec 64)
    (dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (stdinBytes : List (BitVec 8)) (e1 e2 : FdEntry) (P_main : SepProp)
    (hlk : LangStartLinked pl)
    (hcode : appCtx ⊢ langStartCodeCtx pl)
    (hdeps : LangStartMuslDepsAt vg onExit pl appCtx tp auxvPtr dqThr dqLibc dqAuxv dq1 dq2
      thrByte auxPairs stdinBytes e1 e2)
    (hsp_al : rb.sp.toNat % 16 = 0)
    (hcap : 256 + 544 ≤ cap)
    (hmain : ∀ (rb_main : MachineRegs) (R_main : SepProp),
      rb_main.x0 = mainDataPtr →
      rb_main.sp = rb.sp - 256#64 →
      rb_main.sp.toNat % 16 = 0 →
      rb_main.x30 = pl.atomAddr langStartInternalAtom.id + 0x394#64 →
      Reaches onExit mainFnAddr
        (appCtx ∗ regsOwn rb_main ∗ StackBelow rb_main.sp (cap - 256) ∗
          langStartMainArgsEnvPre pl tp argcVal argvVal dqLse dqPanic dqLibc dq1 dq2
            lseFlag stdinBytes e1 e2 P_main ∗ R_main)
        divPost) :
    Reaches onExit (pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std2rt19lang_start_internal")
      (appCtx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        langStartEntryPreAt vg pl rb tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal
          dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2
          lseFlag thrByte auxPairs stdinBytes e1 e2 P_main ∗ R)
      divPost :=
  lang_start_internal_enter_main_gen_at_reaches vg tp auxvPtr mainDataPtr vtablePtr mainFnAddr
    argcVal argvVal dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2
    lseFlag thrByte auxPairs (stdinStream stdinBytes) e1 e2 P_main hlk hcode hdeps.toGen
    hsp_al hcap hmain

private theorem lang_start_internal_after_main_394
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {rb rb_ret : MachineRegs} {cap cleanupBodyStack : Nat}
    (tp auxvPtr vtablePtr mainFnAddr argcVal argvVal base : BitVec 64) (retCode : BitVec 32)
    (dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (cleanupPre cleanupPost R_after stdoutPost : SepProp)
    (hlk : LangStartLinked pl)
    (hcode : ctx ⊢ langStartCodeCtx pl)
    (hsp_al : rb.sp.toNat % 16 = 0)
    (hcap_le_sp : cap ≤ rb.sp.toNat)
    (hcap_cl : 256 + (96 + cleanupBodyStack) ≤ cap)
    (hmin : MMAP_MIN_ADDR ≤ base.toNat) (hpg : base.toNat % PAGE_SIZE = 0)
    (hlim : base.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT)
    (hret0 : rb_ret.x0.truncate 32 = retCode)
    (hsp_ret : rb_ret.sp = rb.sp - 256#64)
    (hx29_ret : rb_ret.x29 = rb.sp - 96#64)
    (hsimd : RtSimdCalleeSaved rb rb_ret)
    (hOnce : AbiCallOk onExit (pl.symAddr onceCallSym) ctx
      (onceCallIncompleteSpec (pl.symAddr "__aarch64_have_lse_atomics")
        (cleanupGlobalAddr pl) (rb.sp - 256#64) (cleanupVtableAddr pl) (pl.atomAddr rtCleanupClosureAtom.id)
        (dfracHalf dqLse) dqCleanupVtab lseFlag cleanupBodyStack
        (ptsToU64 (rb.sp - 256#64) .full ((rb.sp - 256#64) + 156#64) ∗
         ptsToU8 ((rb.sp - 256#64) + 156#64) .full 1#8 ∗
         ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") (dfracHalf dqLse) lseFlag ∗ cleanupPre)
        (ptsToU64 (rb.sp - 256#64) .full ((rb.sp - 256#64) + 156#64) ∗
         ptsToU8 ((rb.sp - 256#64) + 156#64) .full 0#8 ∗
         ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") (dfracHalf dqLse) lseFlag ∗ cleanupPost)))
    (hErrno : AbiCallOk onExit (pl.symAddr "__errno_location") ctx (errnoLocationSpec tp))
    (hOut : (tpidrOwn .discarded tp ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsToU32 (cleanupGlobalAddr pl) .full 0#32 ∗
      ptsToU64 (cleanupVtableAddr pl + 0x20#64) dqCleanupVtab (pl.atomAddr rtCleanupClosureAtom.id) ∗
      ptsToU64 (unixGlobalsAddr pl + 104#64) .full (tp - 0xa4#64) ∗
      cleanupPost ∗ R_after) ⊢
      (tpidrOwn .discarded tp ∗
       ptsToU64 (tp + currentThreadIdTlsOff pl) dqTidOut 1#64 ∗
       ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
       MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
       ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
       ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
       ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗ ptsToU64 (vtablePtr + 40#64) dqVt mainFnAddr ∗
       langStartUnixPostGlobals pl tp base argcVal argvVal dqPanic dqRoot dqPoison ∗
       ptsToU32 (cleanupGlobalAddr pl) .full 0#32 ∗
       ptsToU64 (cleanupVtableAddr pl + 0x20#64) dqCleanupVtab (pl.atomAddr rtCleanupClosureAtom.id) ∗
       ErrnoOwn ∗ langStartSigActionsPost ∗ sigMaskOwn 0#64 ∗
       sigAltStackOwn { sp := 0#64, size := 0#64, ssFlags := SS_DISABLE } ∗
       physMem (altStackTotalPgLen auxPairs - 4096) ∗ stdoutPost)) :
    Reaches onExit (pl.atomAddr langStartInternalAtom.id + 0x394#64)
      (ctx ∗ regsOwn rb_ret ∗ StackBelow (rb.sp - 256#64) (cap - 256) ∗
        langStartSavedRegs (rb.sp - 256#64) rb ∗
        ptsTo (rb.sp - 256#64) .full (handlerActBytes (pl.atomAddr signalHandlerAtomId) 0#64) ∗
        ptsToUninit ((rb.sp - 256#64) + 152#64) 8 ∗
        tpidrOwn .discarded tp ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        ptsToU64 (unixGlobalsAddr pl + 104#64) .full 0#64 ∗
        ptsToU32 (cleanupGlobalAddr pl) .full 3#32 ∗
        ptsToU64 (cleanupVtableAddr pl + 0x20#64) dqCleanupVtab (pl.atomAddr rtCleanupClosureAtom.id) ∗
        cleanupPre ∗ R_after)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb.sp cap ∗ ∃ₛ base' : BitVec 64,
          langStartExitPostAtCommon pl rb' tp auxvPtr vtablePtr mainFnAddr argcVal argvVal base' retCode
            dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison lseFlag thrByte auxPairs
            stdoutPost) := by
  have hcodeLs : ctx ⊢ CodeAtomLoaded langStartInternalAtom pl :=
    Entails.trans hcode (by dsimp only [langStartCodeCtx, langStartCleanupCodeCtx]; sep_cancel)
  have hcas8_acq := AbiCallOk.mono_ctx (ctx' := ctx)
    (Entails.trans hcode (by dsimp only [langStartCodeCtx, langStartCleanupCodeCtx]; sep_cancel))
    (aarch64_cas8_acq_sym_ok (onExit := onExit) dqLse lseFlag 0#64 hlk.sym_cas8_acq)
  have hven560 := hlk.ven_ls_560
  have hven3a8 := hlk.ven_ls_3a8
  have hven3c0 := hlk.ven_ls_3c0
  have hcl_al := hlk.cleanup_align
  let sp1 : BitVec 64 := rb.sp - 256#64
  have hsp1_def : rb.sp - 256#64 = sp1 := rfl
  have hsp1_al : sp1.toNat % 16 = 0 := by dsimp only [sp1]; bv_omega
  have hcap_rem : 96 + cleanupBodyStack ≤ cap - 256 := by omega
  have hsp1_x29 : rb_ret.x29 - 4#64 = sp1 + 156#64 := by
    rw [hx29_ret]; dsimp only [sp1]; bv_omega
  rw [hsp1_def] at hsp_ret hOnce ⊢
  have hctx_code : ctx ⊢ ctx ∗ CodeAtomLoaded langStartInternalAtom pl :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx hcodeLs)
  refine Reaches.mono_pre (Entails.trans (sepConj_mono hctx_code (Entails.refl _)) (by sep_perm)) ?_
  sym_steps to 0x3a4
  have hbr3a4 : ((3#32 : BitVec 32) != 0#32) = true := by decide
  sym_branch hbr3a4
  -- Reclaim `[sp1..sp1+152]` to `ptsToUninit sp1 152` and split off `[sp1..+8]` and `[sp1+156..+1]`
  have hrecl_act : ptsTo sp1 .full (handlerActBytes (pl.atomAddr signalHandlerAtomId) 0#64) ⊢
      |==> ptsToUninit sp1 152 := by
    rw [← length_handlerActBytes (pl.atomAddr signalHandlerAtomId) 0#64]
    exact ptsTo_uninit_of_full _ _
  sym_bupd hrecl_act
  stack_frame join sp1
  stack_frame split sp1 [8, 148, 1, 3]
  -- Halve LSE flag for `Once::call`
  have hlse_halve :
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag =
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") (dfracHalf dqLse) lseFlag ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") (dfracHalf dqLse) lseFlag :=
    ptsToU8_dfracHalf_eq _ dqLse _
  rw [hlse_halve, hsp_ret]
  sym_steps to 0x560
  rw [hsp1_x29]
  sym_call hOnce
  have hcs1 := rtSimd_advance hsimd hcs; clear hcs
  -- Rejoin LSE flag
  sep_rw [← hlse_halve]
  sym_steps to 0x3a8
  -- Duplicate `tpidrOwn .discarded tp` for `__errno_location`
  have htp_dup : tpidrOwn .discarded tp ⊢ tpidrOwn .discarded tp ∗ tpidrOwn .discarded tp :=
    Entails.of_eq (pers_dup _)
  sep_apply htp_dup
  sym_call hErrno
  have hcs2 := rtSimd_advance hcs1 hcs; clear hcs hcs1
  refine Reaches.mono_pre (by sep_perm : _ ⊢ ⌜rb_ret.x0 = tp - 164#64⌝ ∗ _) ?_
  refine Reaches.pure_left fun herrno0 => ?_
  rw [herrno0]
  sym_steps to 0x3c0
  have hres_unix104 :
      pl.resolveTarget (.atom rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0AtomId 0) 104 =
      unixGlobalsAddr pl + 104#64 := by
    simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, unixGlobalsAddr]
  rw [hres_unix104]
  sym_call hcas8_acq
  have hcs3 := rtSimd_advance hcs2 hcs; clear hcs hcs2
  sep_apply pull_outline_cas_ret
  refine Reaches.mono_pre (by sep_perm : _ ⊢ ⌜rb_ret.x0 = 0#64⌝ ∗ _) ?_
  refine Reaches.pure_left fun hcas_acq0 => ?_
  rw [hcas_acq0]
  sym_steps to 0x3c8
  sym_branch hbr3c8
  -- Reclaim local stack `[sp1..sp1+160]` and saved regs `[sp1+160..sp1+256]`
  sym_bupd (ptsTo_uninit_of_len sp1 (leBytes64 (sp1 + 156#64)) 8 (by simp [leBytes64]))
  sym_bupd (ptsTo_uninit_of_len (sp1 + 156#64) [0#8] 1)
  dsimp only [langStartSavedRegs]
  sym_steps to 0x3ec
  sym_bupd (ptsTo_uninit_of_len (sp1 + 0xa0#64) (leBytes64 rb.x29 ++ leBytes64 rb.x30) 16 (by simp [leBytes64]))
  sym_bupd (ptsTo_uninit_of_len (sp1 + 0xb0#64) (leBytes64 rb.x28 ++ leBytes64 rb.x27) 16 (by simp [leBytes64]))
  sym_bupd (ptsTo_uninit_of_len (sp1 + 0xc0#64) (leBytes64 rb.x26 ++ leBytes64 rb.x25) 16 (by simp [leBytes64]))
  sym_bupd (ptsTo_uninit_of_len (sp1 + 0xd0#64) (leBytes64 rb.x24 ++ leBytes64 rb.x23) 16 (by simp [leBytes64]))
  sym_bupd (ptsTo_uninit_of_len (sp1 + 0xe0#64) (leBytes64 rb.x22 ++ leBytes64 rb.x21) 16 (by simp [leBytes64]))
  sym_bupd (ptsTo_uninit_of_len (sp1 + 0xf0#64) (leBytes64 rb.x20 ++ leBytes64 rb.x19) 16 (by simp [leBytes64]))
  stack_frame join sp1
  have hsbJoin : StackBelow sp1 (cap - 256) ∗ ptsToUninit sp1 256 = StackBelow rb.sp cap := by
    have h := stackBelow_free_uninit (sp := rb.sp) (rem := cap - 256) (frame := 256) (by omega)
    rw [show cap - 256 + 256 = cap by omega] at h
    exact h
  sep_rw [hsbJoin]
  sep_apply hOut
  have hsp_back : sp1 + 256#64 = rb.sp := by dsimp only [sp1]; bv_omega
  have hd8 := hcs3.d8_eq; have hd9 := hcs3.d9_eq; have hd10 := hcs3.d10_eq; have hd11 := hcs3.d11_eq
  have hd12 := hcs3.d12_eq; have hd13 := hcs3.d13_eq; have hd14 := hcs3.d14_eq; have hd15 := hcs3.d15_eq
  sym_ret
  refine Entails.trans ?_ (bupd_intro _)
  refine Entails.trans ?_ (sepExists_intro _ base)
  refine pure_sepConj_intro_left ⟨?_, hmin, hpg, hlim⟩ (by sep_cancel)
  rw [← hret0]
  exact signExtend32_mask_eq _

private theorem lang_start_internal_returning_core (vg : VaGranularity)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal : BitVec 64) (retCode : BitVec 32)
    (dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (stdinRes : SepProp) (e1 e2 : FdEntry)
    (mainStack cleanupBodyStack stackNeed : Nat)
    (P_main mainPost stdoutPost : SepProp)
    (cleanupPre cleanupPost R_after : BitVec 64 → SepProp)
    (hlk : LangStartLinked pl)
    (hcode : ctx ⊢ langStartCodeCtx pl)
    (hdeps : LangStartMuslDepsGenAt vg onExit pl ctx tp auxvPtr dqThr dqLibc dqAuxv dq1 dq2
      thrByte auxPairs stdinRes e1 e2)
    (hmain : AbiCallOk onExit mainFnAddr ctx
      (langStartMainCallbackSpec mainDataPtr retCode mainStack
        (langStartMainArgsEnvGenPre pl tp argcVal argvVal dqLse dqPanic dqLibc dq1 dq2 lseFlag stdinRes e1 e2 P_main)
        mainPost))
    (hstackInit : 256 + 544 ≤ stackNeed)
    (hstackMain : 256 + mainStack ≤ stackNeed)
    (hstackCl : 256 + (96 + cleanupBodyStack) ≤ stackNeed)
    (hOnce : ∀ (ab0 base : BitVec 64),
      ab0.toNat % 8 = 0 →
      (tp + currentThreadIdTlsOff pl).toNat % 8 = 0 →
      MMAP_MIN_ADDR ≤ base.toNat → base.toNat % PAGE_SIZE = 0 →
      base.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT →
      (lookupAuxvFirst auxPairs 51#64).toNat ≤ altStackAuxBound vg →
      (∀ p ∈ auxPairs, p.1 ≠ 0#64) →
      auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64 →
      AbiCallOk onExit (pl.symAddr onceCallSym) ctx
        (onceCallIncompleteSpec (pl.symAddr "__aarch64_have_lse_atomics")
          (cleanupGlobalAddr pl) ab0 (cleanupVtableAddr pl) (pl.atomAddr rtCleanupClosureAtom.id)
          (dfracHalf dqLse) dqCleanupVtab lseFlag cleanupBodyStack
          (ptsToU64 ab0 .full (ab0 + 156#64) ∗ ptsToU8 (ab0 + 156#64) .full 1#8 ∗
           ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") (dfracHalf dqLse) lseFlag ∗ cleanupPre base)
          (ptsToU64 ab0 .full (ab0 + 156#64) ∗ ptsToU8 (ab0 + 156#64) .full 0#8 ∗
           ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") (dfracHalf dqLse) lseFlag ∗ cleanupPost base)))
    (hMainToCl : ∀ (base : BitVec 64),
      (mainPost ∗
        MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
        ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
        ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗ ptsToU64 (vtablePtr + 40#64) dqVt mainFnAddr ∗
        ptsToU8 (unixGlobalsAddr pl + 4#64) .full 1#8 ∗
        ptsToU64 (unixGlobalsAddr pl + 16#64) .full 1#64 ∗
        ptsToU64 (unixGlobalsAddr pl + 80#64) .full (base + 4096#64) ∗
        ptsToU64 (unixGlobalsAddr pl + 88#64) .full 4096#64 ∗
        ptsToU64 (unixGlobalsAddr pl + 96#64) .full 1#64 ∗
        ptsToU64 (unixGlobalsAddr pl + 40#64) dqRoot 0#64 ∗
        ptsToU32 (unixGlobalsAddr pl + 64#64) .full 0#32 ∗
        ptsToU8 (unixGlobalsAddr pl + 68#64) dqPoison 0#8 ∗
        ptsToU64 (unixGlobalsAddr pl + 72#64) .full 0#64 ∗
        langStartSigActionsPost ∗ sigMaskOwn 0#64 ∗ altStackInstalled base auxPairs) ⊢
      tpidrOwn .discarded tp ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      cleanupPre base ∗ R_after base)
    (hClToOut : ∀ (base : BitVec 64),
      (tpidrOwn .discarded tp ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        ptsToU32 (cleanupGlobalAddr pl) .full 0#32 ∗
        ptsToU64 (cleanupVtableAddr pl + 0x20#64) dqCleanupVtab (pl.atomAddr rtCleanupClosureAtom.id) ∗
        ptsToU64 (unixGlobalsAddr pl + 104#64) .full (tp - 0xa4#64) ∗
        cleanupPost base ∗ R_after base) ⊢
      tpidrOwn .discarded tp ∗
      ptsToU64 (tp + currentThreadIdTlsOff pl) dqTidOut 1#64 ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
      ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
      ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
      ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗ ptsToU64 (vtablePtr + 40#64) dqVt mainFnAddr ∗
      langStartUnixPostGlobals pl tp base argcVal argvVal dqPanic dqRoot dqPoison ∗
      ptsToU32 (cleanupGlobalAddr pl) .full 0#32 ∗
      ptsToU64 (cleanupVtableAddr pl + 0x20#64) dqCleanupVtab (pl.atomAddr rtCleanupClosureAtom.id) ∗
      ErrnoOwn ∗ langStartSigActionsPost ∗ sigMaskOwn 0#64 ∗
      sigAltStackOwn { sp := 0#64, size := 0#64, ssFlags := SS_DISABLE } ∗
      physMem (altStackTotalPgLen auxPairs - 4096) ∗ stdoutPost) :
    AbiCallOk onExit (pl.atomAddr langStartInternalAtom.id) ctx
      { stackNeed := stackNeed
        pre := fun rb => langStartEntryPreGenAt vg pl rb tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal
          dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2
          lseFlag thrByte auxPairs stdinRes e1 e2 P_main
        post := fun _ rb' => ∃ₛ base : BitVec 64,
          langStartExitPostAtCommon pl rb' tp auxvPtr vtablePtr mainFnAddr argcVal argvVal base retCode
            dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison lseFlag thrByte auxPairs
            stdoutPost } := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp_al hcap
  dsimp only at hcap ⊢
  refine Reaches.mono_pre (by sep_perm : _ ⊢ ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      langStartEntryPreGenAt vg pl rb tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal
        dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2
        lseFlag thrByte auxPairs stdinRes e1 e2 P_main ∗ emp) ?_
  refine lang_start_internal_enter_main_core vg tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal
    dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2 lseFlag thrByte
    auxPairs stdinRes e1 e2 P_main hlk hcode hdeps hsp_al (by omega) ?_
  intro base rb_main hmin hpg hlim hcap_le_sp htls_al haux_51 haux_nz haux_bnd hx0_m hsp_m hsp_m_al hx29_m hx30_m hsimd_m
  have hmainCall := (AbiCallOk.def_iff.mp hmain) rb_main (cap - 256) hsp_m_al
    (by dsimp only [langStartMainCallbackSpec]; omega)
  dsimp only [langStartMainCallbackSpec] at hmainCall
  rw [hx30_m] at hmainCall
  have hmainFramed := ReachesAt.frame
    (ctx ∗ langStartPostInitFrame pl (rb.sp - 256#64) rb auxvPtr vtablePtr mainFnAddr base
      dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqRoot dqPoison thrByte auxPairs) hmainCall
  refine Reaches.mono_pre ?_ (ReachesAt.to_reaches hmainFramed ?_)
  · rw [← hsp_m]
    have hdup : ctx ⊢ ctx ∗ ctx := Entails.of_eq (pers_dup ctx)
    refine Entails.trans (sepConj_mono_left _ hdup) ?_
    refine Entails.trans (pure_sepConj_intro_left hx0_m (Entails.refl _)) (by sep_perm)
  · rw [sepExists_sepConj_left]
    refine Reaches.exists_left fun rb_ret => ?_
    refine Reaches.mono_pre (by sep_perm : _ ⊢ ⌜CalleeSavedPreserved rb_main rb_ret⌝ ∗
        ⌜rb_ret.x0.truncate 32 = retCode⌝ ∗ _) ?_
    refine Reaches.pure_left fun hcs_m => Reaches.pure_left fun hret0 => ?_
    have hsp1_al8 : (rb.sp - 256#64).toNat % 8 = 0 := by bv_omega
    refine Reaches.mono_pre ?_
      (lang_start_internal_after_main_394 tp auxvPtr vtablePtr mainFnAddr argcVal argvVal base retCode
        dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison lseFlag thrByte auxPairs
        (cleanupPre base) (cleanupPost base) (R_after base) stdoutPost hlk hcode hsp_al hcap_le_sp (by omega)
        hmin hpg hlim hret0 (by rw [hcs_m.sp_eq, hsp_m]) (by rw [hcs_m.x29_eq, hx29_m])
        (RtSimdCalleeSaved.trans hsimd_m (RtSimdCalleeSaved.of_cs hcs_m))
        (hOnce (rb.sp - 256#64) base hsp1_al8 htls_al hmin hpg hlim haux_51 haux_nz haux_bnd)
        hdeps.errno_ok (hClToOut base))
    dsimp only [langStartPostInitFrame]
    rw [hsp_m]
    refine Entails.trans (by sep_perm : _ ⊢
      (mainPost ∗ MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
        ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
        ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗ ptsToU64 (vtablePtr + 40#64) dqVt mainFnAddr ∗
        ptsToU8 (unixGlobalsAddr pl + 4#64) .full 1#8 ∗
        ptsToU64 (unixGlobalsAddr pl + 16#64) .full 1#64 ∗
        ptsToU64 (unixGlobalsAddr pl + 80#64) .full (base + 4096#64) ∗
        ptsToU64 (unixGlobalsAddr pl + 88#64) .full 4096#64 ∗
        ptsToU64 (unixGlobalsAddr pl + 96#64) .full 1#64 ∗
        ptsToU64 (unixGlobalsAddr pl + 40#64) dqRoot 0#64 ∗
        ptsToU32 (unixGlobalsAddr pl + 64#64) .full 0#32 ∗
        ptsToU8 (unixGlobalsAddr pl + 68#64) dqPoison 0#8 ∗
        ptsToU64 (unixGlobalsAddr pl + 72#64) .full 0#64 ∗
        langStartSigActionsPost ∗ sigMaskOwn 0#64 ∗ altStackInstalled base auxPairs) ∗ _) ?_
    refine Entails.trans (sepConj_mono (hMainToCl base) (Entails.refl _)) (by sep_perm)

/-- Atom-level proof of `std::rt::lang_start_internal` at granularity `vg` and arbitrary
    `stdinRes : SepProp` when `main` initializes `STDOUT`. -/
theorem lang_start_internal_stdin_at_ok_of_deps (vg : VaGranularity)
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal : BitVec 64) (retCode : BitVec 32)
    (dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqOnce dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (stdinRes : SepProp) (e1 e2 : FdEntry) (mainStack dropGlueStack : Nat)
    (P_main lineWriterPre lineWriterPost postMainRest : SepProp)
    (hlk : LangStartLinked pl)
    (hdeps : LangStartMuslDepsGenAt vg onExit pl calleeCtx tp auxvPtr dqThr dqLibc dqAuxv dq1 dq2
      thrByte auxPairs stdinRes e1 e2)
    (hmain : AbiCallOk onExit mainFnAddr calleeCtx
      (langStartMainCallbackSpec mainDataPtr retCode mainStack
        (langStartMainArgsEnvGenPre pl tp argcVal argvVal dqLse dqPanic dqLibc dq1 dq2 lseFlag stdinRes e1 e2 P_main)
        (langStartMainArgsInitPost pl tp argcVal argvVal dqTidOut dqLse dqOnce dqPanic dqLibc lseFlag lineWriterPre postMainRest)))
    (hdrop_glue : AbiCallOk onExit (pl.atomAddr dropGlueLineWriterStdoutAtomId) calleeCtx
      (dropGlueLineWriterStdoutSpec pl dropGlueStack (ErrnoOwn ∗ lineWriterPre) (ErrnoOwn ∗ lineWriterPost))) :
    AbiCallOk onExit (pl.atomAddr langStartInternalAtom.id) (langStartCodeCtx pl ∗ calleeCtx)
      (langStartInternalGenAtSpec vg pl tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal retCode
        dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqOnce dqPanic dqRoot dqPoison dq1 dq2
        lseFlag thrByte auxPairs stdinRes e1 e2 mainStack dropGlueStack P_main lineWriterPost postMainRest) := by
  let ctx := langStartCodeCtx pl ∗ calleeCtx
  have hcode : ctx ⊢ langStartCodeCtx pl := by dsimp only [ctx]; sep_cancel
  have hsub : ctx ⊢ calleeCtx := by dsimp only [ctx]; sep_cancel
  have hclCode : ctx ⊢ langStartCleanupCodeCtx pl :=
    Entails.trans hcode (by dsimp only [langStartCodeCtx]; sep_cancel)
  refine lang_start_internal_returning_core vg tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal retCode
    dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2 lseFlag thrByte auxPairs
    stdinRes e1 e2 mainStack (96 + Nat.max dropGlueStack 304)
    (256 + Nat.max 544 (Nat.max mainStack (192 + Nat.max dropGlueStack 304))) P_main
    (langStartMainArgsInitPost pl tp argcVal argvVal dqTidOut dqLse dqOnce dqPanic dqLibc lseFlag lineWriterPre postMainRest)
    (stdoutReentrantLockUnlocked pl ∗ stdoutLineWriterCleaned pl ∗ lineWriterPost ∗
      ptsToU32 (stdoutGlobalAddr pl + 56#64) dqOnce 0#32 ∗ postMainRest)
    (fun base => tpidrOwn .discarded tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTidOut 1#64 ∗
      ptsToU64 (unixGlobalsAddr pl + 80#64) .full (base + 4096#64) ∗
      stdoutReentrantLockUnlocked pl ∗ lineWriterPre ∗ ptsToU32 (stdoutGlobalAddr pl + 56#64) dqOnce 0#32 ∗
      ptsToU64 (unixGlobalsAddr pl + 88#64) .full 4096#64 ∗
      ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗ ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
      ErrnoOwn ∗ altStackInstalled base auxPairs ∗ langStartThreadInfoGlobals pl dqPanic dqRoot dqPoison)
    (fun base => tpidrOwn .discarded tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTidOut 1#64 ∗
      ptsToU64 (unixGlobalsAddr pl + 80#64) .full (base + 4096#64) ∗
      stdoutReentrantLockUnlocked pl ∗ stdoutLineWriterCleaned pl ∗ lineWriterPost ∗
      ptsToU32 (stdoutGlobalAddr pl + 56#64) dqOnce 0#32 ∗
      ptsToU64 (unixGlobalsAddr pl + 88#64) .full 4096#64 ∗
      ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗ ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
      ErrnoOwn ∗ sigAltStackOwn { sp := 0#64, size := 0#64, ssFlags := SS_DISABLE } ∗
      physMem (altStackTotalPgLen auxPairs - 4096) ∗ langStartThreadInfoGlobals pl dqPanic dqRoot dqPoison)
    (fun _ => MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
      ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗ ptsToU64 (vtablePtr + 40#64) dqVt mainFnAddr ∗
      ptsToU8 (unixGlobalsAddr pl + 4#64) .full 1#8 ∗ ptsToU64 (unixGlobalsAddr pl + 16#64) .full 1#64 ∗
      ptsToU64 (unixGlobalsAddr pl + 24#64) .full argcVal ∗ ptsToU64 (unixGlobalsAddr pl + 32#64) .full argvVal ∗
      ptsToU64 (unixGlobalsAddr pl + 96#64) .full 1#64 ∗ langStartSigActionsPost ∗ sigMaskOwn 0#64 ∗ postMainRest)
    hlk hcode (hdeps.mono_ctx hsub) (AbiCallOk.mono_ctx hsub hmain)
    (by change 256 + 544 ≤ 256 + max 544 (max mainStack (192 + max dropGlueStack 304)); omega)
    (by change 256 + mainStack ≤ 256 + max 544 (max mainStack (192 + max dropGlueStack 304)); omega)
    (by change 256 + (96 + (96 + max dropGlueStack 304)) ≤ 256 + max 544 (max mainStack (192 + max dropGlueStack 304)); omega)
    (fun ab0 base hab0 htls_al hmin hpg hlim haux_51 haux_nz haux_bnd =>
      lang_start_once_init_ok onExit pl ctx ab0 tp auxvPtr base
        dqTidOut dqLse dqCleanupVtab dqOnce dqPanic dqRoot dqPoison dqLibc dqAuxv
        lseFlag auxPairs dropGlueStack lineWriterPre lineWriterPost
        hlk.toLangStartCleanupLinked hclCode hab0 htls_al hmin hpg hlim
        (Nat.le_trans haux_51 (altStackAuxBound_le_pow35 vg)) haux_nz haux_bnd
        (AbiCallOk.mono_ctx hsub hdrop_glue) (AbiCallOk.mono_ctx hsub hdeps.getauxval_ok)
        (AbiCallOk.mono_ctx hsub (hdeps.sigaltstack_disable_ok base))
        (AbiCallOk.mono_ctx hsub (hdeps.munmap_ok base)) (AbiCallOk.mono_ctx hsub hdeps.errno_ok))
    (fun base => by
      dsimp only [langStartMainArgsInitPost, langStartMainInitPost, langStartThreadInfoGlobals]
      have hdup : tpidrOwn .discarded tp ⊢ tpidrOwn .discarded tp ∗ tpidrOwn .discarded tp :=
        Entails.of_eq (pers_dup _)
      refine Entails.trans (by sep_perm : _ ⊢ tpidrOwn .discarded tp ∗ _) ?_
      refine Entails.trans (sepConj_mono hdup (Entails.refl _)) (by sep_perm))
    (fun base => by dsimp only [langStartUnixPostGlobals]; sep_cancel)

/-- Context-entailment (`appCtx ⊢ langStartCodeCtx pl`) contract for `lang_start_internal`
    parameterized over `stdinRes : SepProp` (`STDOUT` initialized). -/
theorem lang_start_internal_stdin_gen_at_sym_ok (vg : VaGranularity)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {appCtx : SepProp} [SepPersistent appCtx]
    (tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal : BitVec 64) (retCode : BitVec 32)
    (dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqOnce dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64)) (stdinRes : SepProp)
    (e1 e2 : FdEntry) (mainStack dropGlueStack : Nat) (P_main lineWriterPre lineWriterPost postMainRest : SepProp)
    (hlk : LangStartLinked pl) (hcode : appCtx ⊢ langStartCodeCtx pl)
    (hdeps : LangStartMuslDepsGenAt vg onExit pl appCtx tp auxvPtr dqThr dqLibc dqAuxv dq1 dq2 thrByte auxPairs stdinRes e1 e2)
    (hmain : AbiCallOk onExit mainFnAddr appCtx (langStartMainCallbackSpec mainDataPtr retCode mainStack
      (langStartMainArgsEnvGenPre pl tp argcVal argvVal dqLse dqPanic dqLibc dq1 dq2 lseFlag stdinRes e1 e2 P_main)
      (langStartMainArgsInitPost pl tp argcVal argvVal dqTidOut dqLse dqOnce dqPanic dqLibc lseFlag lineWriterPre postMainRest)))
    (hdrop_glue : AbiCallOk onExit (pl.atomAddr dropGlueLineWriterStdoutAtomId) appCtx
      (dropGlueLineWriterStdoutSpec pl dropGlueStack (ErrnoOwn ∗ lineWriterPre) (ErrnoOwn ∗ lineWriterPost))) :
    AbiCallOk onExit (pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std2rt19lang_start_internal") appCtx
      (langStartInternalGenAtSpec vg pl tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal retCode
        dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqOnce dqPanic dqRoot dqPoison dq1 dq2
        lseFlag thrByte auxPairs stdinRes e1 e2 mainStack dropGlueStack P_main lineWriterPost postMainRest) := by
  rw [hlk.sym_lang_start]
  exact AbiCallOk.mono_ctx (Entails.trans (by sep_cancel : appCtx ⊢ appCtx ∗ appCtx) (sepConj_mono_left _ hcode))
    (lang_start_internal_stdin_at_ok_of_deps vg onExit pl appCtx tp auxvPtr mainDataPtr vtablePtr mainFnAddr
      argcVal argvVal retCode dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqOnce dqPanic dqRoot
      dqPoison dq1 dq2 lseFlag thrByte auxPairs stdinRes e1 e2 mainStack dropGlueStack P_main lineWriterPre
      lineWriterPost postMainRest hlk hdeps hmain hdrop_glue)

/-- Atom-level proof of `std::rt::lang_start_internal` at granularity `vg` when `main` initializes `STDOUT`. -/
theorem lang_start_internal_at_ok_of_deps (vg : VaGranularity)
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal : BitVec 64) (retCode : BitVec 32)
    (dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqOnce dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (stdinBytes : List (BitVec 8)) (e1 e2 : FdEntry) (mainStack dropGlueStack : Nat)
    (P_main lineWriterPre lineWriterPost postMainRest : SepProp)
    (hlk : LangStartLinked pl)
    (hdeps : LangStartMuslDepsAt vg onExit pl calleeCtx tp auxvPtr dqThr dqLibc dqAuxv dq1 dq2 thrByte auxPairs stdinBytes e1 e2)
    (hmain : AbiCallOk onExit mainFnAddr calleeCtx
      (langStartMainCallbackSpec mainDataPtr retCode mainStack
        (langStartMainArgsEnvPre pl tp argcVal argvVal dqLse dqPanic dqLibc dq1 dq2 lseFlag stdinBytes e1 e2 P_main)
        (langStartMainArgsInitPost pl tp argcVal argvVal dqTidOut dqLse dqOnce dqPanic dqLibc lseFlag lineWriterPre postMainRest)))
    (hdrop_glue : AbiCallOk onExit (pl.atomAddr dropGlueLineWriterStdoutAtomId) calleeCtx
      (dropGlueLineWriterStdoutSpec pl dropGlueStack (ErrnoOwn ∗ lineWriterPre) (ErrnoOwn ∗ lineWriterPost))) :
    AbiCallOk onExit (pl.atomAddr langStartInternalAtom.id) (langStartCodeCtx pl ∗ calleeCtx)
      (langStartInternalAtSpec vg pl tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal retCode
        dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqOnce dqPanic dqRoot dqPoison dq1 dq2
        lseFlag thrByte auxPairs stdinBytes e1 e2 mainStack dropGlueStack P_main lineWriterPost postMainRest) :=
  lang_start_internal_stdin_at_ok_of_deps vg onExit pl calleeCtx tp auxvPtr mainDataPtr vtablePtr
    mainFnAddr argcVal argvVal retCode dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqOnce
    dqPanic dqRoot dqPoison dq1 dq2 lseFlag thrByte auxPairs (stdinStream stdinBytes) e1 e2 mainStack
    dropGlueStack P_main lineWriterPre lineWriterPost postMainRest hlk hdeps.toGen hmain hdrop_glue

/-- Symbol-level `@[fn_spec]` contract for `_RNvNtCsiKaSbYLw9fL_3std2rt19lang_start_internal` (`STDOUT` initialized). -/
@[fn_spec "_RNvNtCsiKaSbYLw9fL_3std2rt19lang_start_internal"]
theorem lang_start_internal_at_sym_ok (vg : VaGranularity) {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal : BitVec 64) (retCode : BitVec 32)
    (dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqOnce dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64)) (stdinBytes : List (BitVec 8))
    (e1 e2 : FdEntry) (mainStack dropGlueStack : Nat) (P_main lineWriterPre lineWriterPost postMainRest : SepProp)
    (hlk : LangStartLinked pl)
    (hdeps : LangStartMuslDepsAt vg onExit pl calleeCtx tp auxvPtr dqThr dqLibc dqAuxv dq1 dq2 thrByte auxPairs stdinBytes e1 e2)
    (hmain : AbiCallOk onExit mainFnAddr calleeCtx (langStartMainCallbackSpec mainDataPtr retCode mainStack
      (langStartMainArgsEnvPre pl tp argcVal argvVal dqLse dqPanic dqLibc dq1 dq2 lseFlag stdinBytes e1 e2 P_main)
      (langStartMainArgsInitPost pl tp argcVal argvVal dqTidOut dqLse dqOnce dqPanic dqLibc lseFlag lineWriterPre postMainRest)))
    (hdrop_glue : AbiCallOk onExit (pl.atomAddr dropGlueLineWriterStdoutAtomId) calleeCtx
      (dropGlueLineWriterStdoutSpec pl dropGlueStack (ErrnoOwn ∗ lineWriterPre) (ErrnoOwn ∗ lineWriterPost))) :
    AbiCallOk onExit (pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std2rt19lang_start_internal") (langStartCodeCtx pl ∗ calleeCtx)
      (langStartInternalAtSpec vg pl tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal retCode
        dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqOnce dqPanic dqRoot dqPoison dq1 dq2
        lseFlag thrByte auxPairs stdinBytes e1 e2 mainStack dropGlueStack P_main lineWriterPost postMainRest) := by
  rw [hlk.sym_lang_start]; exact lang_start_internal_at_ok_of_deps vg onExit pl calleeCtx tp auxvPtr mainDataPtr vtablePtr
    mainFnAddr argcVal argvVal retCode dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqOnce dqPanic dqRoot
    dqPoison dq1 dq2 lseFlag thrByte auxPairs stdinBytes e1 e2 mainStack dropGlueStack P_main lineWriterPre lineWriterPost
    postMainRest hlk hdeps hmain hdrop_glue

/-- Context-entailment (`appCtx ⊢ langStartCodeCtx pl`) contract for `lang_start_internal` (`STDOUT` initialized). -/
theorem lang_start_internal_gen_at_sym_ok (vg : VaGranularity)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {appCtx : SepProp} [SepPersistent appCtx]
    (tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal : BitVec 64) (retCode : BitVec 32)
    (dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqOnce dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64)) (stdinBytes : List (BitVec 8))
    (e1 e2 : FdEntry) (mainStack dropGlueStack : Nat) (P_main lineWriterPre lineWriterPost postMainRest : SepProp)
    (hlk : LangStartLinked pl) (hcode : appCtx ⊢ langStartCodeCtx pl)
    (hdeps : LangStartMuslDepsAt vg onExit pl appCtx tp auxvPtr dqThr dqLibc dqAuxv dq1 dq2 thrByte auxPairs stdinBytes e1 e2)
    (hmain : AbiCallOk onExit mainFnAddr appCtx (langStartMainCallbackSpec mainDataPtr retCode mainStack
      (langStartMainArgsEnvPre pl tp argcVal argvVal dqLse dqPanic dqLibc dq1 dq2 lseFlag stdinBytes e1 e2 P_main)
      (langStartMainArgsInitPost pl tp argcVal argvVal dqTidOut dqLse dqOnce dqPanic dqLibc lseFlag lineWriterPre postMainRest)))
    (hdrop_glue : AbiCallOk onExit (pl.atomAddr dropGlueLineWriterStdoutAtomId) appCtx
      (dropGlueLineWriterStdoutSpec pl dropGlueStack (ErrnoOwn ∗ lineWriterPre) (ErrnoOwn ∗ lineWriterPost))) :
    AbiCallOk onExit (pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std2rt19lang_start_internal") appCtx
      (langStartInternalAtSpec vg pl tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal retCode
        dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqOnce dqPanic dqRoot dqPoison dq1 dq2
        lseFlag thrByte auxPairs stdinBytes e1 e2 mainStack dropGlueStack P_main lineWriterPost postMainRest) :=
  AbiCallOk.mono_ctx (Entails.trans (by sep_cancel : appCtx ⊢ appCtx ∗ appCtx) (sepConj_mono_left _ hcode))
    (lang_start_internal_at_sym_ok vg appCtx tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal retCode
      dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqOnce dqPanic dqRoot dqPoison dq1 dq2
      lseFlag thrByte auxPairs stdinBytes e1 e2 mainStack dropGlueStack P_main lineWriterPre lineWriterPost
      postMainRest hlk hdeps hmain hdrop_glue)

/-- Atom-level proof of `std::rt::lang_start_internal` at granularity `vg` and arbitrary
    `stdinRes : SepProp` when `main` never initializes `STDOUT`. -/
theorem lang_start_internal_uninit_stdin_at_ok_of_deps (vg : VaGranularity)
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal : BitVec 64) (retCode : BitVec 32)
    (dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (stdinRes : SepProp) (e1 e2 : FdEntry) (mainStack initStack : Nat)
    (P_main stdoutInitPre stdoutInitPost postMainRest : SepProp)
    (hlk : LangStartLinked pl)
    (hdeps : LangStartMuslDepsGenAt vg onExit pl calleeCtx tp auxvPtr dqThr dqLibc dqAuxv dq1 dq2
      thrByte auxPairs stdinRes e1 e2)
    (hmain : AbiCallOk onExit mainFnAddr calleeCtx
      (langStartMainCallbackSpec mainDataPtr retCode mainStack
        (langStartMainArgsEnvGenPre pl tp argcVal argvVal dqLse dqPanic dqLibc dq1 dq2 lseFlag stdinRes e1 e2 P_main)
        (langStartMainArgsUninitPost pl tp argcVal argvVal dqTidOut dqLse dqPanic dqLibc lseFlag stdoutInitPre postMainRest)))
    (hstdout_init : AbiCallOk onExit (pl.atomAddr onceLockStdoutCleanupInitAtomId) calleeCtx
      (onceLockStdoutCleanupInitSpec pl initStack stdoutInitPre stdoutInitPost)) :
    AbiCallOk onExit (pl.atomAddr langStartInternalAtom.id) (langStartCodeCtx pl ∗ calleeCtx)
      (langStartInternalUninitGenAtSpec vg pl tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal retCode
        dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2
        lseFlag thrByte auxPairs stdinRes e1 e2 mainStack initStack P_main stdoutInitPost postMainRest) := by
  let ctx := langStartCodeCtx pl ∗ calleeCtx
  have hcode : ctx ⊢ langStartCodeCtx pl := by dsimp only [ctx]; sep_cancel
  have hsub : ctx ⊢ calleeCtx := by dsimp only [ctx]; sep_cancel
  have hclCode : ctx ⊢ langStartCleanupCodeCtx pl :=
    Entails.trans hcode (by dsimp only [langStartCodeCtx]; sep_cancel)
  refine lang_start_internal_returning_core vg tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal retCode
    dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2 lseFlag thrByte auxPairs
    stdinRes e1 e2 mainStack (96 + Nat.max initStack 304)
    (256 + Nat.max 544 (Nat.max mainStack (192 + Nat.max initStack 304))) P_main
    (langStartMainArgsUninitPost pl tp argcVal argvVal dqTidOut dqLse dqPanic dqLibc lseFlag stdoutInitPre postMainRest)
    (ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 0#32 ∗ stdoutInitPost ∗ postMainRest)
    (fun base => ptsToU64 (unixGlobalsAddr pl + 80#64) .full (base + 4096#64) ∗
      ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 3#32 ∗ stdoutInitPre ∗ tpidrOwn .discarded tp ∗
      ptsToU64 (unixGlobalsAddr pl + 88#64) .full 4096#64 ∗
      ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗ ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
      ErrnoOwn ∗ altStackInstalled base auxPairs ∗ langStartThreadInfoGlobals pl dqPanic dqRoot dqPoison)
    (fun base => ptsToU64 (unixGlobalsAddr pl + 80#64) .full (base + 4096#64) ∗
      ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 0#32 ∗ stdoutInitPost ∗ tpidrOwn .discarded tp ∗
      ptsToU64 (unixGlobalsAddr pl + 88#64) .full 4096#64 ∗
      ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗ ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
      ErrnoOwn ∗ sigAltStackOwn { sp := 0#64, size := 0#64, ssFlags := SS_DISABLE } ∗
      physMem (altStackTotalPgLen auxPairs - 4096) ∗ langStartThreadInfoGlobals pl dqPanic dqRoot dqPoison)
    (fun _ => ptsToU64 (tp + currentThreadIdTlsOff pl) dqTidOut 1#64 ∗
      MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
      ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗ ptsToU64 (vtablePtr + 40#64) dqVt mainFnAddr ∗
      ptsToU8 (unixGlobalsAddr pl + 4#64) .full 1#8 ∗ ptsToU64 (unixGlobalsAddr pl + 16#64) .full 1#64 ∗
      ptsToU64 (unixGlobalsAddr pl + 24#64) .full argcVal ∗ ptsToU64 (unixGlobalsAddr pl + 32#64) .full argvVal ∗
      ptsToU64 (unixGlobalsAddr pl + 96#64) .full 1#64 ∗ langStartSigActionsPost ∗ sigMaskOwn 0#64 ∗ postMainRest)
    hlk hcode (hdeps.mono_ctx hsub) (AbiCallOk.mono_ctx hsub hmain)
    (by change 256 + 544 ≤ 256 + max 544 (max mainStack (192 + max initStack 304)); omega)
    (by change 256 + mainStack ≤ 256 + max 544 (max mainStack (192 + max initStack 304)); omega)
    (by change 256 + (96 + (96 + max initStack 304)) ≤ 256 + max 544 (max mainStack (192 + max initStack 304)); omega)
    (fun ab0 base hab0 _ hmin hpg hlim haux_51 haux_nz haux_bnd =>
      lang_start_once_uninit_ok onExit pl ctx ab0 tp auxvPtr base
        dqLse dqCleanupVtab dqPanic dqRoot dqPoison dqLibc dqAuxv
        lseFlag auxPairs initStack stdoutInitPre stdoutInitPost
        hlk.toLangStartCleanupLinked hclCode hab0 hmin hpg hlim
        (Nat.le_trans haux_51 (altStackAuxBound_le_pow35 vg)) haux_nz haux_bnd
        (AbiCallOk.mono_ctx hsub hstdout_init) (AbiCallOk.mono_ctx hsub hdeps.getauxval_ok)
        (AbiCallOk.mono_ctx hsub (hdeps.sigaltstack_disable_ok base))
        (AbiCallOk.mono_ctx hsub (hdeps.munmap_ok base)) (AbiCallOk.mono_ctx hsub hdeps.errno_ok))
    (fun base => by
      dsimp only [langStartMainArgsUninitPost, langStartMainUninitPost, langStartThreadInfoGlobals]
      have hdup : tpidrOwn .discarded tp ⊢ tpidrOwn .discarded tp ∗ tpidrOwn .discarded tp :=
        Entails.of_eq (pers_dup _)
      refine Entails.trans (by sep_perm : _ ⊢ tpidrOwn .discarded tp ∗ _) ?_
      refine Entails.trans (sepConj_mono hdup (Entails.refl _)) (by sep_perm))
    (fun base => by dsimp only [langStartUnixPostGlobals]; sep_cancel)

/-- Context-entailment (`appCtx ⊢ langStartCodeCtx pl`) contract for `lang_start_internal`
    parameterized over `stdinRes : SepProp` (`STDOUT` uninitialized). -/
theorem lang_start_internal_uninit_stdin_gen_at_sym_ok (vg : VaGranularity)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {appCtx : SepProp} [SepPersistent appCtx]
    (tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal : BitVec 64) (retCode : BitVec 32)
    (dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64)) (stdinRes : SepProp)
    (e1 e2 : FdEntry) (mainStack initStack : Nat) (P_main stdoutInitPre stdoutInitPost postMainRest : SepProp)
    (hlk : LangStartLinked pl) (hcode : appCtx ⊢ langStartCodeCtx pl)
    (hdeps : LangStartMuslDepsGenAt vg onExit pl appCtx tp auxvPtr dqThr dqLibc dqAuxv dq1 dq2 thrByte auxPairs stdinRes e1 e2)
    (hmain : AbiCallOk onExit mainFnAddr appCtx (langStartMainCallbackSpec mainDataPtr retCode mainStack
      (langStartMainArgsEnvGenPre pl tp argcVal argvVal dqLse dqPanic dqLibc dq1 dq2 lseFlag stdinRes e1 e2 P_main)
      (langStartMainArgsUninitPost pl tp argcVal argvVal dqTidOut dqLse dqPanic dqLibc lseFlag stdoutInitPre postMainRest)))
    (hstdout_init : AbiCallOk onExit (pl.atomAddr onceLockStdoutCleanupInitAtomId) appCtx
      (onceLockStdoutCleanupInitSpec pl initStack stdoutInitPre stdoutInitPost)) :
    AbiCallOk onExit (pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std2rt19lang_start_internal") appCtx
      (langStartInternalUninitGenAtSpec vg pl tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal retCode
        dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2
        lseFlag thrByte auxPairs stdinRes e1 e2 mainStack initStack P_main stdoutInitPost postMainRest) := by
  rw [hlk.sym_lang_start]
  exact AbiCallOk.mono_ctx (Entails.trans (by sep_cancel : appCtx ⊢ appCtx ∗ appCtx) (sepConj_mono_left _ hcode))
    (lang_start_internal_uninit_stdin_at_ok_of_deps vg onExit pl appCtx tp auxvPtr mainDataPtr vtablePtr
      mainFnAddr argcVal argvVal retCode dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic
      dqRoot dqPoison dq1 dq2 lseFlag thrByte auxPairs stdinRes e1 e2 mainStack initStack P_main
      stdoutInitPre stdoutInitPost postMainRest hlk hdeps hmain hstdout_init)

/-- Atom-level proof of `std::rt::lang_start_internal` at granularity `vg` when `main` never initializes `STDOUT`. -/
theorem lang_start_internal_uninit_at_ok_of_deps (vg : VaGranularity)
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal : BitVec 64) (retCode : BitVec 32)
    (dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (stdinBytes : List (BitVec 8)) (e1 e2 : FdEntry) (mainStack initStack : Nat)
    (P_main stdoutInitPre stdoutInitPost postMainRest : SepProp)
    (hlk : LangStartLinked pl)
    (hdeps : LangStartMuslDepsAt vg onExit pl calleeCtx tp auxvPtr dqThr dqLibc dqAuxv dq1 dq2 thrByte auxPairs stdinBytes e1 e2)
    (hmain : AbiCallOk onExit mainFnAddr calleeCtx
      (langStartMainCallbackSpec mainDataPtr retCode mainStack
        (langStartMainArgsEnvPre pl tp argcVal argvVal dqLse dqPanic dqLibc dq1 dq2 lseFlag stdinBytes e1 e2 P_main)
        (langStartMainArgsUninitPost pl tp argcVal argvVal dqTidOut dqLse dqPanic dqLibc lseFlag stdoutInitPre postMainRest)))
    (hstdout_init : AbiCallOk onExit (pl.atomAddr onceLockStdoutCleanupInitAtomId) calleeCtx
      (onceLockStdoutCleanupInitSpec pl initStack stdoutInitPre stdoutInitPost)) :
    AbiCallOk onExit (pl.atomAddr langStartInternalAtom.id) (langStartCodeCtx pl ∗ calleeCtx)
      (langStartInternalUninitAtSpec vg pl tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal retCode
        dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2
        lseFlag thrByte auxPairs stdinBytes e1 e2 mainStack initStack P_main stdoutInitPost postMainRest) :=
  lang_start_internal_uninit_stdin_at_ok_of_deps vg onExit pl calleeCtx tp auxvPtr mainDataPtr vtablePtr
    mainFnAddr argcVal argvVal retCode dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic
    dqRoot dqPoison dq1 dq2 lseFlag thrByte auxPairs (stdinStream stdinBytes) e1 e2 mainStack initStack
    P_main stdoutInitPre stdoutInitPost postMainRest hlk hdeps.toGen hmain hstdout_init

/-- Symbol-level `@[fn_spec]` contract for `_RNvNtCsiKaSbYLw9fL_3std2rt19lang_start_internal` (`STDOUT` uninitialized). -/
@[fn_spec "_RNvNtCsiKaSbYLw9fL_3std2rt19lang_start_internal"]
theorem lang_start_internal_uninit_at_sym_ok (vg : VaGranularity) {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal : BitVec 64) (retCode : BitVec 32)
    (dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64)) (stdinBytes : List (BitVec 8))
    (e1 e2 : FdEntry) (mainStack initStack : Nat) (P_main stdoutInitPre stdoutInitPost postMainRest : SepProp)
    (hlk : LangStartLinked pl)
    (hdeps : LangStartMuslDepsAt vg onExit pl calleeCtx tp auxvPtr dqThr dqLibc dqAuxv dq1 dq2 thrByte auxPairs stdinBytes e1 e2)
    (hmain : AbiCallOk onExit mainFnAddr calleeCtx (langStartMainCallbackSpec mainDataPtr retCode mainStack
      (langStartMainArgsEnvPre pl tp argcVal argvVal dqLse dqPanic dqLibc dq1 dq2 lseFlag stdinBytes e1 e2 P_main)
      (langStartMainArgsUninitPost pl tp argcVal argvVal dqTidOut dqLse dqPanic dqLibc lseFlag stdoutInitPre postMainRest)))
    (hstdout_init : AbiCallOk onExit (pl.atomAddr onceLockStdoutCleanupInitAtomId) calleeCtx
      (onceLockStdoutCleanupInitSpec pl initStack stdoutInitPre stdoutInitPost)) :
    AbiCallOk onExit (pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std2rt19lang_start_internal") (langStartCodeCtx pl ∗ calleeCtx)
      (langStartInternalUninitAtSpec vg pl tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal retCode
        dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2
        lseFlag thrByte auxPairs stdinBytes e1 e2 mainStack initStack P_main stdoutInitPost postMainRest) := by
  rw [hlk.sym_lang_start]; exact lang_start_internal_uninit_at_ok_of_deps vg onExit pl calleeCtx tp auxvPtr mainDataPtr
    vtablePtr mainFnAddr argcVal argvVal retCode dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot
    dqPoison dq1 dq2 lseFlag thrByte auxPairs stdinBytes e1 e2 mainStack initStack P_main stdoutInitPre stdoutInitPost
    postMainRest hlk hdeps hmain hstdout_init

/-- Context-entailment (`appCtx ⊢ langStartCodeCtx pl`) contract for `lang_start_internal` (`STDOUT` uninitialized). -/
theorem lang_start_internal_uninit_gen_at_sym_ok (vg : VaGranularity)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {appCtx : SepProp} [SepPersistent appCtx]
    (tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal : BitVec 64) (retCode : BitVec 32)
    (dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64)) (stdinBytes : List (BitVec 8))
    (e1 e2 : FdEntry) (mainStack initStack : Nat) (P_main stdoutInitPre stdoutInitPost postMainRest : SepProp)
    (hlk : LangStartLinked pl) (hcode : appCtx ⊢ langStartCodeCtx pl)
    (hdeps : LangStartMuslDepsAt vg onExit pl appCtx tp auxvPtr dqThr dqLibc dqAuxv dq1 dq2 thrByte auxPairs stdinBytes e1 e2)
    (hmain : AbiCallOk onExit mainFnAddr appCtx (langStartMainCallbackSpec mainDataPtr retCode mainStack
      (langStartMainArgsEnvPre pl tp argcVal argvVal dqLse dqPanic dqLibc dq1 dq2 lseFlag stdinBytes e1 e2 P_main)
      (langStartMainArgsUninitPost pl tp argcVal argvVal dqTidOut dqLse dqPanic dqLibc lseFlag stdoutInitPre postMainRest)))
    (hstdout_init : AbiCallOk onExit (pl.atomAddr onceLockStdoutCleanupInitAtomId) appCtx
      (onceLockStdoutCleanupInitSpec pl initStack stdoutInitPre stdoutInitPost)) :
    AbiCallOk onExit (pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std2rt19lang_start_internal") appCtx
      (langStartInternalUninitAtSpec vg pl tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal retCode
        dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2
        lseFlag thrByte auxPairs stdinBytes e1 e2 mainStack initStack P_main stdoutInitPost postMainRest) :=
  AbiCallOk.mono_ctx (Entails.trans (by sep_cancel : appCtx ⊢ appCtx ∗ appCtx) (sepConj_mono_left _ hcode))
    (lang_start_internal_uninit_at_sym_ok vg appCtx tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal retCode
      dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2
      lseFlag thrByte auxPairs stdinBytes e1 e2 mainStack initStack P_main stdoutInitPre stdoutInitPost
      postMainRest hlk hdeps hmain hstdout_init)

/-! ## 3. Turnkey Uninitialized-`STDOUT` Cleanup Unifying Directly Into `langStartInternalAtSpec` -/

/-- Persistent code + `.rodata` atoms for `OnceLock<Stdout>::initialize` on uninitialized `STDOUT`. -/
@[expose] def stdoutCleanupUninitCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded stdoutCleanupInitializeAtom pl ∗ CodeAtomLoaded stdoutCleanupClosureAtom pl ∗
  CodeAtomLoaded oUTLINED_FUNCTION_72Atom pl ∗ RODataAtomLoaded stdoutCleanupVtableDataAtom pl

instance instSepPersistentStdoutCleanupUninitCodeCtx (pl : LinkPlacement) :
    SepPersistent (stdoutCleanupUninitCodeCtx pl) := by unfold stdoutCleanupUninitCodeCtx; infer_instance

/-- Minimal static placement side-conditions for `OnceLock<Stdout>::initialize` beyond `LangStartLinked pl`. -/
structure StdoutCleanupUninitLinked (pl : LinkPlacement) : Prop extends LangStartLinked pl where
  stdout_bound48 : (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 48
  ven_stdout_cl_out72 : pl.veneerAt stdoutCleanupInitializeAtom.id 0x40 = none
  ven_stdout_cl_once : pl.veneerAt stdoutCleanupInitializeAtom.id 0x54 = none

/-- Non-null `rb.x0 ≠ 0#64` contract for `OnceLock<Stdout>::initialize` (`cleanup`). -/
@[expose] def onceLockStdoutCleanupInitNonnullSpec (pl : LinkPlacement) (dqLse : Dfrac) (lseFlag : BitVec 8) : AbiSpec where
  stackNeed := 160
  pre := fun rb => ⌜rb.x0 ≠ 0#64⌝ ∗ ptsToU8 rb.x0 .full 0#8 ∗ ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 3#32 ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗ StdoutPayloadZero pl
  post := fun rb _ => ptsToU8 rb.x0 .full 1#8 ∗ ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 0#32 ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗ StdoutPayloadDummy pl

#derive_abi_frames onceLockStdoutCleanupInitNonnullSpec

private theorem sp_sub64_bounds_at {sp : BitVec 64} (hsp : sp.toNat % 16 = 0) (hbnd : 64 ≤ sp.toNat) :
    (sp - 64#64 + 8#64).toNat % 8 = 0 ∧ (sp - 64#64 + 8#64).toNat + 16 ≤ 2 ^ 64 ∧
      (sp - 64#64 + 32#64).toNat % 8 = 0 ∧ (sp - 64#64 + 32#64).toNat + 8 ≤ 2 ^ 64 := by
  have hsp_lt : sp.toNat < 2 ^ 64 := sp.isLt
  have hsub : (sp - 64#64).toNat = sp.toNat - 64 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 64 ≤ sp.toNat; omega))]; rfl
  have hadd8 : (sp - 64#64 + 8#64).toNat = sp.toNat - 56 := by
    rw [BitVec.toNat_add, hsub, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hadd32 : (sp - 64#64 + 32#64).toNat = sp.toNat - 32 := by
    rw [BitVec.toNat_add, hsub, show (32#64 : BitVec 64).toNat = 32 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem split_u64_pair_at (addr off1 off2 v1 v2 : BitVec 64) (heq : off1 + 8#64 = off2) :
    ptsTo (addr + off1) .full (leBytes64 v1 ++ leBytes64 v2) =
      (ptsToU64 (addr + off1) .full v1 ∗ ptsToU64 (addr + off2) .full v2) := by
  have hbnd : (leBytes64 v1).length + (leBytes64 v2).length ≤ 2 ^ 64 := by simp only [length_leBytes64]; decide
  rw [ptsTo_append hbnd, show BitVec.ofNat 64 (leBytes64 v1).length = 8#64 from rfl, BitVec.add_assoc, heq]; rfl

private theorem cleanup_reaches_pure_4th_at {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C R : SepProp} {φ : Prop} {post : BitVec 64 → SepProp}
    (h : φ → Reaches onExit pc (A ∗ B ∗ C ∗ R) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ (⌜φ⌝ ∗ R)) post := by
  have heq : (A ∗ B ∗ C ∗ (⌜φ⌝ ∗ R)) = (⌜φ⌝ ∗ (A ∗ B ∗ C ∗ R)) := by ac_rfl
  rw [heq]; exact Reaches.pure_left h

private def StdoutCleanupVtabSlotAt (pl : LinkPlacement) : SepProp :=
  ptsToU64 (pl.atomAddr stdoutCleanupVtableDataAtom.id + 0x20#64) .discarded (pl.atomAddr stdoutCleanupClosureAtom.id)

/-- Proof of `onceLockStdoutCleanupInitNonnullSpec` without `RustStdPlacement pl`. -/
theorem stdout_cleanup_initialize_nonnull_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (dqLse : Dfrac) (lseFlag : BitVec 8) (hlk : StdoutCleanupUninitLinked pl)
    (hcl_code : ctx ⊢ langStartCleanupCodeCtx pl) (hst_code : ctx ⊢ stdoutCleanupUninitCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr onceLockStdoutCleanupInitAtomId) ctx
      (onceLockStdoutCleanupInitNonnullSpec pl dqLse lseFlag) := by
  have hcode : ctx ⊢ CodeAtomLoaded stdoutCleanupInitializeAtom pl :=
    Entails.trans hst_code (by dsimp only [stdoutCleanupUninitCodeCtx]; sep_cancel)
  have hcode_clos : ctx ⊢ CodeAtomLoaded stdoutCleanupClosureAtom pl :=
    Entails.trans hst_code (by dsimp only [stdoutCleanupUninitCodeCtx]; sep_cancel)
  have hcode_out72 : ctx ⊢ CodeAtomLoaded oUTLINED_FUNCTION_72Atom pl :=
    Entails.trans hst_code (by dsimp only [stdoutCleanupUninitCodeCtx]; sep_cancel)
  have hvtab : ctx ⊢ RODataAtomLoaded stdoutCleanupVtableDataAtom pl :=
    Entails.trans hst_code (by dsimp only [stdoutCleanupUninitCodeCtx]; sep_cancel)
  have hcode_once : ctx ⊢ CodeAtomLoaded rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom pl :=
    Entails.trans hcl_code (by dsimp only [langStartCleanupCodeCtx]; sep_cancel)
  have hcode_cas : ctx ⊢ CodeAtomLoaded aarch64_cas4_acqAtom pl :=
    Entails.trans hcl_code (by dsimp only [langStartCleanupCodeCtx]; sep_cancel)
  have hcode_swp : ctx ⊢ CodeAtomLoaded aarch64_swp4_relAtom pl :=
    Entails.trans hcl_code (by dsimp only [langStartCleanupCodeCtx]; sep_cancel)
  have hven_out72 := hlk.ven_stdout_cl_out72; have hven_once := hlk.ven_stdout_cl_once
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [onceLockStdoutCleanupInitNonnullSpec]
  apply Reaches.assert_pure (φ := rb.x0 ≠ 0#64) (by sep_frame); intro hflag_ne
  have hctx_dup : ctx ⊢ ctx ∗ StdoutCleanupVtabSlotAt pl := Entails.trans (by sep_cancel : ctx ⊢ ctx ∗ ctx)
    (sepConj_mono_right _ (Entails.trans hvtab (stdoutCleanupVtable_fnMut_slot pl)))
  refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb ∗ StackBelow rb.sp 160 ∗ ptsToU8 rb.x0 .full 0#8 ∗
      ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 3#32 ∗ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      StdoutCleanupVtabSlotAt pl ∗ StdoutPayloadZero pl)
    (Entails.trans (sepConj_mono_left _ hctx_dup) (by sep_cancel)) ?_
  have honce_al := stdoutGlobal_once_align hlk.stdout_align hlk.stdout_bound48
  sym_steps 1; rw [resolve_stdoutGlobal56 pl]; sym_steps 2; sym_stack_alloc 64
  have ⟨henv_al, henv_16, hcl_al, hcl_8⟩ := sp_sub64_bounds_at hsp hsp_bound; sym_steps
  have hout72 := AbiCallOk.mono_ctx hcode_out72 (outlined_function_72_atom_ok onExit pl); sym_call hout72
  have hcs72 := ‹CalleeSavedPreserved _ rb_ret›
  have hrb72 : rb_ret = { rb_ret with sp := rb.sp - 64#64, x29 := rb.sp - 64#64 + 48#64 } := by
    cases rb_ret; cases hcs72; subst_vars; rfl
  conv => arg 3; rw [hrb72]
  refine cleanup_reaches_pure_4th_at fun ⟨_, _, _, hx3_eq, _, _, _, _, hx8_eq, hx9_eq, _, _⟩ => ?_
  dsimp only at hx3_eq hx8_eq hx9_eq; try rw [resolve_stdoutGlobal0 pl] at hx8_eq
  sym_steps; rw [hx3_eq, hx8_eq, hx9_eq, split_u64_pair_at (rb.sp - 64#64) 8#64 16#64 _ _ rfl]
  have hsub16 : rb.sp - 64#64 + 48#64 - 16#64 = rb.sp - 64#64 + 32#64 := by rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have h24_8 : rb.sp - 64#64 + 24#64 + 8#64 = rb.sp - 64#64 + 32#64 := by rw [BitVec.add_assoc]; rfl
  have h32_8 : rb.sp - 64#64 + 32#64 + 8#64 = rb.sp - 64#64 + 40#64 := by rw [BitVec.add_assoc]; rfl
  simp only [hsub16, h24_8, h32_8]
  have hclos_ok := stdout_cleanup_closure_atom_ok (onExit := onExit) (rb.sp - 64#64 + 32#64) (rb.sp - 64#64 + 8#64) rb.x0 hcode_clos
  have honce_ok := once_call_incomplete_builtins_sym_ok (stdoutGlobalAddr pl + 56#64) (rb.sp - 64#64 + 32#64)
    (pl.atomAddr stdoutCleanupVtableDataAtom.id) (pl.atomAddr stdoutCleanupClosureAtom.id) dqLse .discarded lseFlag 0
    (stdoutCleanupClosurePre pl (rb.sp - 64#64 + 32#64) (rb.sp - 64#64 + 8#64) rb.x0)
    (stdoutCleanupClosurePost pl (rb.sp - 64#64 + 32#64) (rb.sp - 64#64 + 8#64) rb.x0)
    hlk.sym_once_call hlk.sym_cas4_acq hlk.sym_swp4_rel hcode_once hcode_cas hcode_swp
    hlk.ven_once_60 hlk.ven_once_1f4 hlk.ven_once_124 hclos_ok
  dsimp only [StdoutCleanupVtabSlotAt]
  have h8_8 : (rb.sp - 64#64 + 8#64) + 8#64 = rb.sp - 64#64 + 16#64 := by rw [BitVec.add_assoc]; rfl
  refine Reaches.mono_pre (P' := stdoutCleanupClosurePre pl (rb.sp - 64#64 + 32#64) (rb.sp - 64#64 + 8#64) rb.x0 ∗ ?_)
    (by dsimp only [stdoutCleanupClosurePre, ptsToU64, stdoutGlobalAddr]; rw [h8_8]
        refine Entails.trans ?_ (sepConj_mono (pure_sepConj_intro_left
          ⟨hcl_al, hcl_8, henv_al, henv_16, hflag_ne, hlk.stdout_align, hlk.stdout_bound48⟩ Entails.rfl) Entails.rfl)
        sep_frame; exact Entails.rfl) ?_
  have hcode_ext : ctx ∗ ptsToU64 (pl.atomAddr stdoutCleanupVtableDataAtom.id + 32#64) .discarded
      (pl.atomAddr stdoutCleanupClosureAtom.id) ⊢ CodeAtomLoaded stdoutCleanupInitializeAtom pl :=
    Entails.trans (by sep_cancel) hcode
  sym_call honce_ok; dsimp only [stdoutCleanupClosurePost]; sym_steps; sym_stack_free; sym_ret

/-- Repackage `StdoutPayloadDummy pl` into `stdoutReentrantLockUnlocked pl ∗ stdoutLineWriterCleaned pl`. -/
theorem stdoutPayloadDummy_to_cleaned (pl : LinkPlacement) :
    StdoutPayloadDummy pl ⊢ stdoutReentrantLockUnlocked pl ∗ stdoutLineWriterCleaned pl := by
  dsimp only [StdoutPayloadDummy, stdoutReentrantLockUnlocked, stdoutLineWriterCleaned]
  let base := stdoutGlobalAddr pl
  change (ptsTo base .full (List.replicate 32 0#8) ∗ ptsToU64 (base + 32#64) .full 1#64 ∗
      ptsToU64 (base + 40#64) .full 0#64 ∗ ptsToU8 (base + 48#64) .full 0#8 ∗
      ptsTo (base + 49#64) .full (List.replicate 7 0#8)) ⊢ _
  have hrep32 : List.replicate 32 (0#8 : BitVec 8) =
      (leBytes64 0#64 ++ leBytes32 0#32 ++ leBytes32 0#32 ++ leBytes64 0#64) ++ leBytes64 0#64 := by decide
  have hsplit24 := ptsTo_append (addr := base) (dq := .full)
    (bs1 := leBytes64 0#64 ++ leBytes32 0#32 ++ leBytes32 0#32 ++ leBytes64 0#64) (bs2 := leBytes64 0#64) (by decide)
  rw [show BitVec.ofNat 64 (leBytes64 0#64 ++ leBytes32 0#32 ++ leBytes32 0#32 ++ leBytes64 0#64).length = 24#64 from rfl] at hsplit24
  have hsplit16 := ptsTo_append (addr := base) (dq := .full)
    (bs1 := leBytes64 0#64 ++ leBytes32 0#32 ++ leBytes32 0#32) (bs2 := leBytes64 0#64) (by decide)
  rw [show BitVec.ofNat 64 (leBytes64 0#64 ++ leBytes32 0#32 ++ leBytes32 0#32).length = 16#64 from rfl] at hsplit16
  have hsplit12 := ptsTo_append (addr := base) (dq := .full)
    (bs1 := leBytes64 0#64 ++ leBytes32 0#32) (bs2 := leBytes32 0#32) (by decide)
  rw [show BitVec.ofNat 64 (leBytes64 0#64 ++ leBytes32 0#32).length = 12#64 from rfl] at hsplit12
  have hsplit8 := ptsTo_append (addr := base) (dq := .full) (bs1 := leBytes64 0#64) (bs2 := leBytes32 0#32) (by decide)
  rw [show BitVec.ofNat 64 (leBytes64 0#64).length = 8#64 from rfl] at hsplit8
  rw [hrep32, hsplit24, hsplit16, hsplit12, hsplit8]
  have hm48 := ptsTo_append (addr := base + 48#64) (dq := .full) (bs1 := [0#8]) (bs2 := List.replicate 7 0#8) (by decide)
  rw [show base + 48#64 + BitVec.ofNat 64 ([0#8] : List (BitVec 8)).length = base + 49#64 by
    simp only [List.length_singleton, BitVec.add_assoc]; rfl] at hm48
  have hm40 := ptsTo_append (addr := base + 40#64) (dq := .full)
    (bs1 := leBytes64 0#64) (bs2 := [0#8] ++ List.replicate 7 0#8) (by decide)
  rw [show base + 40#64 + BitVec.ofNat 64 (leBytes64 0#64).length = base + 48#64 by
    simp only [length_leBytes64, BitVec.add_assoc]; rfl] at hm40
  have hm32 := ptsTo_append (addr := base + 32#64) (dq := .full)
    (bs1 := leBytes64 1#64) (bs2 := leBytes64 0#64 ++ ([0#8] ++ List.replicate 7 0#8)) (by decide)
  rw [show base + 32#64 + BitVec.ofNat 64 (leBytes64 1#64).length = base + 40#64 by
    simp only [length_leBytes64, BitVec.add_assoc]; rfl] at hm32
  have hm24 := ptsTo_append (addr := base + 24#64) (dq := .full)
    (bs1 := leBytes64 0#64) (bs2 := leBytes64 1#64 ++ (leBytes64 0#64 ++ ([0#8] ++ List.replicate 7 0#8))) (by decide)
  rw [show base + 24#64 + BitVec.ofNat 64 (leBytes64 0#64).length = base + 32#64 by
    simp only [length_leBytes64, BitVec.add_assoc]; rfl] at hm24
  dsimp only [ptsToU64, ptsToU32, ptsToU8]
  refine Entails.trans ?_ (sepConj_mono_right _ (Entails.trans
    (pure_sepConj_intro_left (φ := (List.replicate 7 (0#8 : BitVec 8)).length = 7) rfl Entails.rfl)
    (sepExists_intro (fun padBs => ⌜padBs.length = 7⌝ ∗
      ptsTo (base + 24#64) .full (leBytes64 0#64 ++ leBytes64 1#64 ++ leBytes64 0#64 ++ [0#8] ++ padBs))
      (List.replicate 7 0#8))))
  simp only [← List.append_assoc] at hm24 hm32 hm40; rw [hm24, hm32, hm40, hm48]; sep_cancel

private theorem sp_sub96_aligned_and_flag_ne_at {sp : BitVec 64} (hsp : sp.toNat % 16 = 0) (hcap : 96 ≤ sp.toNat) :
    (sp - 96#64).toNat % 16 = 0 ∧ (sp - 96#64) + 60#64 ≠ 0#64 := by
  have hlt : sp.toNat < 2 ^ 64 := sp.isLt
  have hsub : (sp - 96#64).toNat = sp.toNat - 96 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 96 ≤ sp.toNat; omega))]; rfl
  refine ⟨by omega, fun heq => ?_⟩
  have h0 : ((sp - 96#64) + 60#64).toNat = 0 := by rw [heq]; rfl
  rw [BitVec.toNat_add, hsub, show (60#64 : BitVec 64).toNat = 60 from rfl, Nat.mod_eq_of_lt (by omega)] at h0; omega

private theorem resolve_stdoutGlobal_off_at (pl : LinkPlacement) (off : Int) :
    pl.resolveTarget (.atom rNvNtNtCsiKaSbYLw9fL_3std2io5stdio6STDOUTAtomId 0) off =
      stdoutGlobalAddr pl + BitVec.ofInt 64 off := by simp [LinkPlacement.resolveTarget, stdoutGlobalAddr]

private theorem readSlice16_word0_at (a b : BitVec 64) :
    word64OfBytesLE (AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 0 = a := by
  rw [show AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b from
    List.take_of_length_le (by simp [leBytes64]), word64OfBytesLE_append_leBytes64_zero]

private theorem readSlice16_word8_at (a b : BitVec 64) :
    word64OfBytesLE (AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 8 = b := by
  rw [show AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b from
    List.take_of_length_le (by simp [leBytes64]), word64OfBytesLE_append_leBytes64_eight]
  exact (List.append_nil (leBytes64 b)) ▸ word64OfBytesLE_append_leBytes64_zero b []

private def rtCleanupUninitSeqPreAt (pl : LinkPlacement)
    (closurePtr optPtr handlerVal : BitVec 64) (dqCl dqHandler dqLse : Dfrac) (lseFlag : BitVec 8) (dropPre : SepProp) : SepProp :=
  ⌜closurePtr.toNat % 8 = 0 ∧ (stdoutGlobalAddr pl).toNat % 8 = 0 ∧
    (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 64 ∧ (unixGlobalsAddr pl).toNat % 8 = 0 ∧ (unixGlobalsAddr pl).toNat + 88 ≤ 2 ^ 64⌝ ∗
  ptsToU64 closurePtr dqCl optPtr ∗ ptsToU8 optPtr .full 1#8 ∗
  ptsToU64 (unixGlobalsAddr pl + 80#64) dqHandler handlerVal ∗ ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 3#32 ∗
  ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗ StdoutPayloadZero pl ∗ dropPre

private def rtCleanupUninitSeqPostAt (pl : LinkPlacement)
    (closurePtr optPtr handlerVal : BitVec 64) (dqCl dqHandler dqLse : Dfrac) (lseFlag : BitVec 8) (dropPost : SepProp) : SepProp :=
  ptsToU64 closurePtr dqCl optPtr ∗ ptsToU8 optPtr .full 0#8 ∗
  ptsToU64 (unixGlobalsAddr pl + 80#64) dqHandler handlerVal ∗ ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 0#32 ∗
  ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗ StdoutPayloadDummy pl ∗ dropPost

private theorem rt_cleanup_closure_uninit_seq_at_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (closurePtr optPtr handlerVal : BitVec 64) (dqCl dqHandler dqLse : Dfrac) (lseFlag : BitVec 8) (dropPre dropPost : SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded rtCleanupClosureAtom pl)
    (hinit : AbiCallOk onExit (pl.atomAddr onceLockStdoutCleanupInitAtomId) ctx (onceLockStdoutCleanupInitNonnullSpec pl dqLse lseFlag))
    (hdrop : AbiCallOk onExit (pl.atomAddr dropHandlerAtom.id) ctx
      (dropHandlerCallSpec handlerVal 304
        (ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗ dropPre)
        (ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗ dropPost)))
    (hven_1bc : pl.veneerAt rtCleanupClosureAtom.id 0x1bc = none) (hven_18c : pl.veneerAt rtCleanupClosureAtom.id 0x18c = none) :
    AbiCallOk onExit (pl.atomAddr rtCleanupClosureAtom.id) ctx
      (onceClosureSpec closurePtr (96 + Nat.max 160 304)
        (rtCleanupUninitSeqPreAt pl closurePtr optPtr handlerVal dqCl dqHandler dqLse lseFlag dropPre)
        (rtCleanupUninitSeqPostAt pl closurePtr optPtr handlerVal dqCl dqHandler dqLse lseFlag dropPost)) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [onceClosureSpec, rtCleanupUninitSeqPreAt, rtCleanupUninitSeqPostAt]
  apply Reaches.assert_pure (φ := rb.x0 = closurePtr) (by sep_frame); intro hx0
  apply Reaches.assert_pure (φ := closurePtr.toNat % 8 = 0 ∧ (stdoutGlobalAddr pl).toNat % 8 = 0 ∧
    (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 64 ∧ (unixGlobalsAddr pl).toNat % 8 = 0 ∧ (unixGlobalsAddr pl).toNat + 88 ≤ 2 ^ 64)
    (by sep_frame); rintro ⟨hcl_al, hstd_al, hstd_bnd, hunix_al, hunix_bnd⟩
  apply Reaches.assert_pure (φ := 96 + Nat.max 160 304 ≤ rb.sp.toNat) (by dsimp only [StackBelow]; sep_frame); intro hsp_cap
  obtain ⟨hsp96, hflag_ne⟩ := sp_sub96_aligned_and_flag_ne_at hsp (by omega)
  have hstd56_al : (stdoutGlobalAddr pl + 56#64).toNat % 4 = 0 := by
    have hlt56 : (stdoutGlobalAddr pl).toNat + 56 < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, show (56#64 : BitVec 64).toNat = 56 from rfl, Nat.mod_eq_of_lt hlt56]; omega
  have hhand_al : (unixGlobalsAddr pl + 80#64).toNat % 8 = 0 := by
    have hlt80 : (unixGlobalsAddr pl).toNat + 80 < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, show (80#64 : BitVec 64).toNat = 80 from rfl, Nat.mod_eq_of_lt hlt80]; omega
  rw [hx0]; sym_stack_alloc 96; sym_steps 10; sym_branch hbne_opt
  sym_steps 2; simp only [resolve_stdoutGlobal_off_at, show (BitVec.ofInt 64 56) = 56#64 from rfl]
  sym_steps 1; sym_branch hcbnz_once; sym_steps 1; norm_regs; sym_call hinit; sym_steps 1; sym_branch htbz_init
  sym_steps 3; norm_regs; sym_call hdrop; sym_steps 6; sym_stack_free
  simp only [readSlice16_word0_at, readSlice16_word8_at]; sym_ret

private theorem base_add_4096_ne_zero_at {base : BitVec 64} {pgLen : Nat}
    (hmin : MMAP_MIN_ADDR ≤ base.toNat) (hlim : base.toNat + pgLen ≤ USER_VA_LIMIT) : base + 4096#64 ≠ 0#64 := by
  intro heq; have h0 : (base + 4096#64).toNat = 0 := by rw [heq]; rfl
  have hmin' : 0x10000 ≤ base.toNat := hmin; have hlim' : base.toNat + pgLen ≤ 2 ^ 48 := hlim
  have hM : 2 ^ 48 + 4096 < 2 ^ 64 := by decide
  rw [BitVec.toNat_add, show (4096#64 : BitVec 64).toNat = 4096 from rfl, Nat.mod_eq_of_lt (by omega)] at h0; omega

/-- Unified convenience contract for `std::rt::lang_start_internal` at granularity `vg` and
    arbitrary `stdinRes : SepProp` when `main` exits without ever initializing `STDOUT`
    (`Once = 3#32`, `StdoutPayloadZero pl`), producing `langStartInternalGenAtSpec vg`. -/
theorem lang_start_internal_uninit_ready_stdin_gen_at_sym_ok (vg : VaGranularity)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {appCtx : SepProp} [SepPersistent appCtx]
    (tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal : BitVec 64) (retCode : BitVec 32)
    (dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (stdinRes : SepProp) (e1 e2 : FdEntry) (mainStack dropGlueStack : Nat)
    (P_main lineWriterPost postMainRest : SepProp)
    (hlk : StdoutCleanupUninitLinked pl) (hcode : appCtx ⊢ langStartCodeCtx pl)
    (hst_code : appCtx ⊢ stdoutCleanupUninitCodeCtx pl)
    (hdeps : LangStartMuslDepsGenAt vg onExit pl appCtx tp auxvPtr dqThr dqLibc dqAuxv dq1 dq2
      thrByte auxPairs stdinRes e1 e2)
    (hmain : AbiCallOk onExit mainFnAddr appCtx
      (langStartMainCallbackSpec mainDataPtr retCode mainStack
        (langStartMainArgsEnvGenPre pl tp argcVal argvVal dqLse dqPanic dqLibc dq1 dq2 lseFlag stdinRes e1 e2 P_main)
        (langStartMainArgsUninitPost pl tp argcVal argvVal dqTidOut dqLse dqPanic dqLibc lseFlag
          (StdoutPayloadZero pl) (lineWriterPost ∗ postMainRest)))) :
    AbiCallOk onExit (pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std2rt19lang_start_internal") appCtx
      (langStartInternalGenAtSpec vg pl tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal retCode
        dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab .full dqPanic dqRoot dqPoison
        dq1 dq2 lseFlag thrByte auxPairs stdinRes e1 e2 mainStack dropGlueStack P_main lineWriterPost postMainRest) := by
  have hcl_code : appCtx ⊢ langStartCleanupCodeCtx pl :=
    Entails.trans hcode (by dsimp only [langStartCodeCtx]; sep_cancel)
  rw [hlk.sym_lang_start]
  refine lang_start_internal_returning_core vg tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal retCode
    dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2 lseFlag thrByte auxPairs
    stdinRes e1 e2 mainStack (96 + Nat.max 160 304)
    (256 + Nat.max 544 (Nat.max mainStack (192 + Nat.max dropGlueStack 304))) P_main
    (langStartMainArgsUninitPost pl tp argcVal argvVal dqTidOut dqLse dqPanic dqLibc lseFlag
      (StdoutPayloadZero pl) (lineWriterPost ∗ postMainRest))
    (stdoutReentrantLockUnlocked pl ∗ stdoutLineWriterCleaned pl ∗ lineWriterPost ∗
      ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 0#32 ∗ postMainRest)
    (fun base => ptsToU64 (unixGlobalsAddr pl + 80#64) .full (base + 4096#64) ∗
      ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 3#32 ∗ StdoutPayloadZero pl ∗
      tpidrOwn .discarded tp ∗ ErrnoOwn ∗
      ptsToU64 (unixGlobalsAddr pl + 88#64) .full 4096#64 ∗
      ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗ ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
      altStackInstalled base auxPairs ∗ langStartThreadInfoGlobals pl dqPanic dqRoot dqPoison)
    (fun base => ptsToU64 (unixGlobalsAddr pl + 80#64) .full (base + 4096#64) ∗
      ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 0#32 ∗
      stdoutReentrantLockUnlocked pl ∗ stdoutLineWriterCleaned pl ∗
      tpidrOwn .discarded tp ∗ ErrnoOwn ∗
      ptsToU64 (unixGlobalsAddr pl + 88#64) .full 4096#64 ∗
      ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗ ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
      sigAltStackOwn { sp := 0#64, size := 0#64, ssFlags := SS_DISABLE } ∗
      physMem (altStackTotalPgLen auxPairs - 4096) ∗ langStartThreadInfoGlobals pl dqPanic dqRoot dqPoison)
    (fun _ => ptsToU64 (tp + currentThreadIdTlsOff pl) dqTidOut 1#64 ∗
      MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
      ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗ ptsToU64 (vtablePtr + 40#64) dqVt mainFnAddr ∗
      ptsToU8 (unixGlobalsAddr pl + 4#64) .full 1#8 ∗ ptsToU64 (unixGlobalsAddr pl + 16#64) .full 1#64 ∗
      ptsToU64 (unixGlobalsAddr pl + 24#64) .full argcVal ∗ ptsToU64 (unixGlobalsAddr pl + 32#64) .full argvVal ∗
      ptsToU64 (unixGlobalsAddr pl + 96#64) .full 1#64 ∗ langStartSigActionsPost ∗ sigMaskOwn 0#64 ∗
      lineWriterPost ∗ postMainRest)
    hlk.toLangStartLinked hcode hdeps hmain
    (by change 256 + 544 ≤ 256 + max 544 (max mainStack (192 + max dropGlueStack 304)); omega)
    (by change 256 + mainStack ≤ 256 + max 544 (max mainStack (192 + max dropGlueStack 304)); omega)
    (by change 256 + (96 + (96 + max 160 304)) ≤ 256 + max 544 (max mainStack (192 + max dropGlueStack 304)); omega)
    (fun ab0 base hab0 _ hmin hpg hlim haux_51 haux_nz haux_bnd => by
      have haux_35 := Nat.le_trans haux_51 (altStackAuxBound_le_pow35 vg)
      have hbase_ne0 := base_add_4096_ne_zero_at hmin hlim
      have hinit := stdout_cleanup_initialize_nonnull_atom_ok (onExit := onExit) (dfracHalf dqLse) lseFlag hlk hcl_code hst_code
      have hdrop_raw := drop_handler_active_ok_of_deps onExit pl appCtx tp (pl.symAddr "__libc") auxvPtr base
        (dfracHalf dqLse) dqPanic dqRoot dqPoison .full dqLibc dqAuxv lseFlag auxPairs
        hdeps.getauxval_ok (hdeps.sigaltstack_disable_ok base) (hdeps.munmap_ok base) hdeps.errno_ok
        (AbiCallOk.mono_ctx (Entails.trans hcl_code (by dsimp only [langStartCleanupCodeCtx]; sep_cancel))
          (aarch64_cas4_acq_sym_ok (onExit := onExit) (dfracHalf dqLse) lseFlag 0#32 hlk.sym_cas4_acq))
        (AbiCallOk.mono_ctx (Entails.trans hcl_code (by dsimp only [langStartCleanupCodeCtx]; sep_cancel))
          (aarch64_cas8_acq_sym_ok (onExit := onExit) (dfracHalf dqLse) lseFlag 0#64 hlk.sym_cas8_acq))
        (AbiCallOk.mono_ctx (Entails.trans hcl_code (by dsimp only [langStartCleanupCodeCtx]; sep_cancel))
          (aarch64_swp4_rel_sym_ok (onExit := onExit) (dfracHalf dqLse) lseFlag 1#32 hlk.sym_swp4_rel))
        hlk.ven_drop_28 hlk.ven_drop_58 hlk.ven_drop_64 hlk.ven_drop_68 hlk.ven_drop_84 hlk.ven_drop_c8 hlk.ven_drop_2d4
      have hdropCtx : appCtx ⊢ CodeAtomLoaded dropHandlerAtom pl ∗
          GotSlotFrozen pl (.sym globalPanicCountSym false) ∗ appCtx :=
        Entails.trans (by sep_cancel : appCtx ⊢ appCtx ∗ appCtx)
          (Entails.trans (sepConj_mono_left appCtx hcl_code) (by dsimp only [langStartCleanupCodeCtx]; sep_cancel))
      have hdrop_call := drop_handler_active_call_ok (ctx := appCtx) tp (pl.symAddr "__libc") auxvPtr base
        (dfracHalf dqLse) dqPanic dqRoot dqPoison .full dqLibc dqAuxv lseFlag auxPairs
        (AbiCallOk.mono_ctx hdropCtx hdrop_raw)
      let dropCorePre := let pgLen := altStackTotalPgLen auxPairs
        ⌜base + 4096#64 ≠ 0#64 ∧ MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
          base.toNat + pgLen ≤ USER_VA_LIMIT ∧ (unixGlobalsAddr pl).toNat % 8 = 0 ∧
          (unixGlobalsAddr pl).toNat + 96 ≤ 2 ^ 64 ∧ (lookupAuxvFirst auxPairs 51#64).toNat ≤ 2 ^ 35 ∧
          (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧ auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64⌝ ∗
        tpidrOwn .discarded tp ∗ ErrnoOwn ∗ ptsToU64 (unixGlobalsAddr pl + 88#64) .full 4096#64 ∗
        ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗ ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
        sigAltStackOwn { sp := base + 4096#64, size := altStackDataSize auxPairs, ssFlags := 0#32 } ∗
        protNoneRange base 4096 ∗ ptsToUninit (base + 4096#64) (pgLen - 4096) ∗
        langStartThreadInfoGlobals pl dqPanic dqRoot dqPoison
      let dropCorePost := tpidrOwn .discarded tp ∗ ErrnoOwn ∗ ptsToU64 (unixGlobalsAddr pl + 88#64) .full 4096#64 ∗
        ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗ ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
        sigAltStackOwn { sp := 0#64, size := 0#64, ssFlags := SS_DISABLE } ∗
        physMem (altStackTotalPgLen auxPairs - 4096) ∗ langStartThreadInfoGlobals pl dqPanic dqRoot dqPoison
      have hdrop : AbiCallOk onExit (pl.atomAddr dropHandlerAtom.id) appCtx (dropHandlerCallSpec (base + 4096#64) 304
          (ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") (dfracHalf dqLse) lseFlag ∗ dropCorePre)
          (ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") (dfracHalf dqLse) lseFlag ∗ dropCorePost)) := by
        refine AbiCallOk.conseq (Nat.le_refl 304) ?_ ?_ hdrop_call
        · intro r; dsimp only [dropHandlerCallSpec, dropHandlerActiveCallPre, dropHandlerMutexSep,
            dropCorePre, langStartThreadInfoGlobals]; generalize altStackTotalPgLen auxPairs = pgLen; sep_frame
        · intro r r'; dsimp only [dropHandlerCallSpec, dropHandlerActiveCallPost, dropHandlerMutexSep,
            dropCorePost, langStartThreadInfoGlobals]; generalize altStackTotalPgLen auxPairs = pgLen; sep_frame
      have hclos_raw := rt_cleanup_closure_uninit_seq_at_ok ab0 (ab0 + 156#64) (base + 4096#64)
        .full .full (dfracHalf dqLse) lseFlag dropCorePre dropCorePost
        (Entails.trans hcl_code (by dsimp only [langStartCleanupCodeCtx]; sep_cancel))
        hinit hdrop hlk.ven_cl_1bc hlk.ven_cl_18c
      have hunix_bnd := hlk.unix_bound
      have hp_cl : ab0.toNat % 8 = 0 ∧ (stdoutGlobalAddr pl).toNat % 8 = 0 ∧
          (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 64 ∧ (unixGlobalsAddr pl).toNat % 8 = 0 ∧
          (unixGlobalsAddr pl).toNat + 88 ≤ 2 ^ 64 :=
        ⟨hab0, hlk.stdout_align, hlk.stdout_bound, hlk.unix_align, by omega⟩
      have hp_drop : base + 4096#64 ≠ 0#64 ∧ MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
          base.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT ∧ (unixGlobalsAddr pl).toNat % 8 = 0 ∧
          (unixGlobalsAddr pl).toNat + 96 ≤ 2 ^ 64 ∧ (lookupAuxvFirst auxPairs 51#64).toNat ≤ 2 ^ 35 ∧
          (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧ auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64 :=
        ⟨hbase_ne0, hmin, hpg, hlim, hlk.unix_align, by omega, haux_35, haux_nz, haux_bnd⟩
      have hfn : AbiCallOk onExit (pl.atomAddr rtCleanupClosureAtom.id) appCtx
          (onceClosureSpec ab0 (96 + Nat.max 160 304)
            (ptsToU64 ab0 .full (ab0 + 156#64) ∗ ptsToU8 (ab0 + 156#64) .full 1#8 ∗
             ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") (dfracHalf dqLse) lseFlag ∗
             (ptsToU64 (unixGlobalsAddr pl + 80#64) .full (base + 4096#64) ∗
              ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 3#32 ∗ StdoutPayloadZero pl ∗
              tpidrOwn .discarded tp ∗ ErrnoOwn ∗
              ptsToU64 (unixGlobalsAddr pl + 88#64) .full 4096#64 ∗
              ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗ ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
              altStackInstalled base auxPairs ∗ langStartThreadInfoGlobals pl dqPanic dqRoot dqPoison))
            (ptsToU64 ab0 .full (ab0 + 156#64) ∗ ptsToU8 (ab0 + 156#64) .full 0#8 ∗
             ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") (dfracHalf dqLse) lseFlag ∗
             (ptsToU64 (unixGlobalsAddr pl + 80#64) .full (base + 4096#64) ∗
              ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 0#32 ∗
              stdoutReentrantLockUnlocked pl ∗ stdoutLineWriterCleaned pl ∗
              tpidrOwn .discarded tp ∗ ErrnoOwn ∗
              ptsToU64 (unixGlobalsAddr pl + 88#64) .full 4096#64 ∗
              ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗ ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
              sigAltStackOwn { sp := 0#64, size := 0#64, ssFlags := SS_DISABLE } ∗
              physMem (altStackTotalPgLen auxPairs - 4096) ∗ langStartThreadInfoGlobals pl dqPanic dqRoot dqPoison))) := by
        refine abiCallOk_bupd_pre (Nat.le_refl (96 + Nat.max 160 304)) ?_ ?_ hclos_raw
        · intro r; dsimp only [onceClosureSpec, rtCleanupUninitSeqPreAt, dropCorePre, altStackInstalled]
          generalize altStackTotalPgLen auxPairs = pgLen at hp_drop ⊢
          refine Entails.trans (Q := anonRange base pgLen ∗ _) (by sep_perm) ?_
          refine Entails.trans (sepConj_mono_left _ (anonRange_drop base pgLen)) ?_
          refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
          sep_frame
        · intro r r'; dsimp only [onceClosureSpec, rtCleanupUninitSeqPostAt, dropCorePost]
          refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (stdoutPayloadDummy_to_cleaned pl))))))) ?_
          sep_frame
      exact once_call_incomplete_builtins_sym_ok (onExit := onExit) (pl := pl) (ctx := appCtx)
        (cleanupGlobalAddr pl) ab0 (cleanupVtableAddr pl) (pl.atomAddr rtCleanupClosureAtom.id)
        (dfracHalf dqLse) dqCleanupVtab lseFlag (96 + Nat.max 160 304) _ _
        hlk.sym_once_call hlk.sym_cas4_acq hlk.sym_swp4_rel
        (Entails.trans hcl_code (by dsimp only [langStartCleanupCodeCtx]; sep_cancel))
        (Entails.trans hcl_code (by dsimp only [langStartCleanupCodeCtx]; sep_cancel))
        (Entails.trans hcl_code (by dsimp only [langStartCleanupCodeCtx]; sep_cancel))
        hlk.ven_once_60 hlk.ven_once_1f4 hlk.ven_once_124 hfn)
    (fun base => by
      dsimp only [langStartMainArgsUninitPost, langStartMainUninitPost, langStartThreadInfoGlobals]
      have hdup : tpidrOwn .discarded tp ⊢ tpidrOwn .discarded tp ∗ tpidrOwn .discarded tp :=
        Entails.of_eq (pers_dup _)
      refine Entails.trans (by sep_perm : _ ⊢ tpidrOwn .discarded tp ∗ _) ?_
      refine Entails.trans (sepConj_mono hdup (Entails.refl _)) (by sep_perm))
    (fun base => by dsimp only [langStartUnixPostGlobals]; sep_cancel)

/-- Unified convenience contract for `std::rt::lang_start_internal` at granularity `vg` when `main`
    exits without ever initializing `STDOUT` (`Once = 3#32`, `StdoutPayloadZero pl`), producing the
    exact same `langStartInternalAtSpec vg` postcondition as the initialized-`STDOUT` path. -/
theorem lang_start_internal_uninit_ready_at_sym_ok (vg : VaGranularity)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {appCtx : SepProp} [SepPersistent appCtx]
    (tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal : BitVec 64) (retCode : BitVec 32)
    (dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (stdinBytes : List (BitVec 8)) (e1 e2 : FdEntry) (mainStack dropGlueStack : Nat)
    (P_main lineWriterPost postMainRest : SepProp)
    (hlk : StdoutCleanupUninitLinked pl) (hcode : appCtx ⊢ langStartCodeCtx pl)
    (hst_code : appCtx ⊢ stdoutCleanupUninitCodeCtx pl)
    (hdeps : LangStartMuslDepsAt vg onExit pl appCtx tp auxvPtr dqThr dqLibc dqAuxv dq1 dq2 thrByte auxPairs stdinBytes e1 e2)
    (hmain : AbiCallOk onExit mainFnAddr appCtx
      (langStartMainCallbackSpec mainDataPtr retCode mainStack
        (langStartMainArgsEnvPre pl tp argcVal argvVal dqLse dqPanic dqLibc dq1 dq2 lseFlag stdinBytes e1 e2 P_main)
        (langStartMainArgsUninitPost pl tp argcVal argvVal dqTidOut dqLse dqPanic dqLibc lseFlag
          (StdoutPayloadZero pl) (lineWriterPost ∗ postMainRest)))) :
    AbiCallOk onExit (pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std2rt19lang_start_internal") appCtx
      (langStartInternalAtSpec vg pl tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal retCode
        dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab .full dqPanic dqRoot dqPoison
        dq1 dq2 lseFlag thrByte auxPairs stdinBytes e1 e2 mainStack dropGlueStack P_main lineWriterPost postMainRest) :=
  lang_start_internal_uninit_ready_stdin_gen_at_sym_ok vg tp auxvPtr mainDataPtr vtablePtr mainFnAddr
    argcVal argvVal retCode dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot
    dqPoison dq1 dq2 lseFlag thrByte auxPairs (stdinStream stdinBytes) e1 e2 mainStack dropGlueStack
    P_main lineWriterPost postMainRest hlk hcode hst_code hdeps.toGen hmain

end VerifiedLibraries.RustStd

end

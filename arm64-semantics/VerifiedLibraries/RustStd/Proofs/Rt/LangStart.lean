/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Rt.LangStartCleanup

import VerifiedLibraries.RustStd.Proofs.Rt.LangStartV4Wp

/-! # Rust `std::rt::lang_start_internal` End-to-End Proofs (`LangStart`)

Verifies full AAPCS64 `AbiCallOk` contracts for `_RNvNtCsiKaSbYLw9fL_3std2rt19lang_start_internal`
via ProofLib V4 (`LangStartV4Wp`), covering both initialized-`STDOUT` and uninitialized-`STDOUT`
cleanup paths at `.gib64`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open VerifiedLibraries.MuslRust
open VerifiedLibraries.RustStd.RtV4

attribute [local irreducible] altStackInstalled langStartSigActionsPost

/-- Persistent code + GOT context for the full `std::rt::lang_start_internal` execution. -/
@[expose] def langStartCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded makeHandlerAtom pl ∗
  CodeAtomLoaded aarch64_cas8_relaxAtom pl ∗
  langStartCleanupCodeCtx pl

instance instSepPersistentLangStartCodeCtx (pl : LinkPlacement) :
    SepPersistent (langStartCodeCtx pl) := by
  unfold langStartCodeCtx; infer_instance

/-- Static symbol, alignment, bounds, and non-veneer placement invariants for
    `std::rt::lang_start_internal` (`init` + `main` callback + `cleanup`). -/
structure LangStartLinked (pl : LinkPlacement) : Prop extends LangStartCleanupLinked pl where
  sym_lang_start :
    pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std2rt19lang_start_internal" =
      pl.atomAddr langStartInternalAtom.id
  sym_cas8_relax : pl.symAddr "__aarch64_cas8_relax" = pl.atomAddr aarch64_cas8_relaxAtom.id
  unix_bound_124 : (unixGlobalsAddr pl).toNat + 124 ≤ 2 ^ 64
  ven_ls_7c : pl.veneerAt langStartInternalAtom.id 0x7c = none
  ven_ls_b4 : pl.veneerAt langStartInternalAtom.id 0xb4 = none
  ven_ls_248 : pl.veneerAt langStartInternalAtom.id 0x248 = none
  ven_ls_258 : pl.veneerAt langStartInternalAtom.id 0x258 = none
  ven_ls_290 : pl.veneerAt langStartInternalAtom.id 0x290 = none
  ven_ls_2d8 : pl.veneerAt langStartInternalAtom.id 0x2d8 = none
  ven_ls_308 : pl.veneerAt langStartInternalAtom.id 0x308 = none
  ven_ls_318 : pl.veneerAt langStartInternalAtom.id 0x318 = none
  ven_ls_374 : pl.veneerAt langStartInternalAtom.id 0x374 = none
  ven_mk_c8 : pl.veneerAt makeHandlerAtom.id 0xc8 = none
  ven_mk_dc : pl.veneerAt makeHandlerAtom.id 0xdc = none
  ven_mk_110 : pl.veneerAt makeHandlerAtom.id 0x110 = none
  ven_mk_128 : pl.veneerAt makeHandlerAtom.id 0x128 = none
  ven_mk_148 : pl.veneerAt makeHandlerAtom.id 0x148 = none

/-- External `MuslRust` leaf `AbiCallOk` dependencies invoked by `lang_start_internal`,
    `make_handler(true)`, and `drop_handler`. -/
structure LangStartMuslDeps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (calleeCtx : SepProp) (tp auxvPtr : BitVec 64)
    (dqThr dqLibc dqAuxv dq1 dq2 : Dfrac) (thrByte : BitVec 8)
    (auxPairs : List (BitVec 64 × BitVec 64))
    (stdinBytes : List (BitVec 8)) (e1 e2 : FdEntry) : Prop where
  poll_ok : AbiCallOk onExit (pl.symAddr "poll") calleeCtx
    (pollStdioSpec stdioUfdsBs stdinBytes dq1 dq2 e1 e2)
  signal_ok : ∀ acts : BitVec 32 → SigAction,
    AbiCallOk onExit (pl.symAddr "signal") calleeCtx
      (signalSpec pl dqThr thrByte acts)
  sysconf_ok : AbiCallOk onExit (pl.symAddr "sysconf") calleeCtx
    (sysconfPagesizeSpec (pl.symAddr "__libc") dqLibc)
  sigaction_query_ok : ∀ acts : BitVec 32 → SigAction,
    AbiCallOk onExit (pl.symAddr "sigaction") calleeCtx
      (sigactionQueryOldOwnUninitSpec acts)
  sigaction_set_ok : ∀ (acts : BitVec 32 → SigAction) (actBs : List (BitVec 8)),
    AbiCallOk onExit (pl.symAddr "sigaction") calleeCtx
      (sigactionSetNullSpec pl dqThr .full thrByte acts actBs)
  sigaltstack_query_ok : AbiCallOk onExit (pl.symAddr "sigaltstack") calleeCtx
    (sigaltstackQueryUossSpec {})
  sigaltstack_set_ok : ∀ (addr sz : BitVec 64),
    AbiCallOk onExit (pl.symAddr "sigaltstack") calleeCtx
      (sigaltstackSetNullSpec {} .full
        (leBytes64 addr ++ leBytes32 0#32 ++ [0#8, 0#8, 0#8, 0#8] ++ leBytes64 sz))
  sigaltstack_disable_ok : ∀ base : BitVec 64,
    AbiCallOk onExit (pl.symAddr "sigaltstack") calleeCtx
      (sigaltstackDisablePadSpec
        { sp := base + 4096#64, size := altStackDataSize auxPairs, ssFlags := 0#32 }
        (altStackDataSize auxPairs))
  getauxval_ok : AbiCallOk onExit (pl.symAddr "getauxval") calleeCtx
    (getauxvalSpec (pl.symAddr "__libc") auxvPtr dqLibc dqAuxv auxPairs)
  mmap_ok : AbiCallOk onExit (pl.symAddr "mmap") calleeCtx mmapAnonRwSpec
  mprotect_ok : AbiCallOk onExit (pl.symAddr "mprotect") calleeCtx
    (mprotectUninitToProtNoneSpec (pl.symAddr "__libc") dqLibc)
  munmap_ok : ∀ base : BitVec 64,
    AbiCallOk onExit (pl.symAddr "munmap") calleeCtx
      (munmapSpec (protNoneRange base 4096 ∗
        ptsToUninit (base + 4096#64) (altStackTotalPgLen auxPairs - 4096))
        (altStackTotalPgLen auxPairs - 4096))
  errno_ok : AbiCallOk onExit (pl.symAddr "__errno_location") calleeCtx (errnoLocationSpec tp)

/-- AAPCS64 contract for the indirect `&dyn Fn() -> i32` vtable callback invoked via `blr x8` at
    `+0x390` of `lang_start_internal` (`x0 = mainDataPtr`, returning 32-bit `w0 = retCode`). -/
@[expose] def langStartMainCallbackSpec (mainDataPtr : BitVec 64) (retCode : BitVec 32)
    (mainStack : Nat) (mainPre mainPost : SepProp) : AbiSpec where
  stackNeed := mainStack
  pre := fun rb => ⌜rb.x0 = mainDataPtr⌝ ∗ mainPre
  post := fun _ rb' => ⌜rb'.x0.truncate 32 = retCode⌝ ∗ mainPost

#derive_abi_frames langStartMainCallbackSpec

/-- Initial zero-initialized Unix runtime globals consumed at `lang_start_internal` entry. -/
@[expose] def langStartUnixInitGlobals (pl : LinkPlacement) (dqPanic dqRoot dqPoison : Dfrac) : SepProp :=
  ptsToU8 (unixGlobalsAddr pl + 4#64) .full 0#8 ∗ ptsToU64 (unixGlobalsAddr pl + 16#64) .full 0#64 ∗
  ptsToU64 (unixGlobalsAddr pl + 24#64) .full 0#64 ∗ ptsToU64 (unixGlobalsAddr pl + 32#64) .full 0#64 ∗
  ptsToU64 (unixGlobalsAddr pl + 80#64) .full 0#64 ∗ ptsToU64 (unixGlobalsAddr pl + 88#64) .full 0#64 ∗
  ptsToU64 (unixGlobalsAddr pl + 96#64) .full 0#64 ∗ ptsToU64 (unixGlobalsAddr pl + 104#64) .full 0#64 ∗
  langStartThreadInfoGlobals pl dqPanic dqRoot dqPoison

/-- Final Unix runtime globals after `lang_start_internal` cleanup and epilogue. -/
@[expose] def langStartUnixPostGlobals (pl : LinkPlacement) (tp base argcVal argvVal : BitVec 64)
    (dqPanic dqRoot dqPoison : Dfrac) : SepProp :=
  ptsToU8 (unixGlobalsAddr pl + 4#64) .full 1#8 ∗ ptsToU64 (unixGlobalsAddr pl + 16#64) .full 1#64 ∗
  ptsToU64 (unixGlobalsAddr pl + 24#64) .full argcVal ∗ ptsToU64 (unixGlobalsAddr pl + 32#64) .full argvVal ∗
  ptsToU64 (unixGlobalsAddr pl + 80#64) .full (base + 4096#64) ∗
  ptsToU64 (unixGlobalsAddr pl + 88#64) .full 4096#64 ∗
  ptsToU64 (unixGlobalsAddr pl + 96#64) .full 1#64 ∗
  ptsToU64 (unixGlobalsAddr pl + 104#64) .full (tp - 0xa4#64) ∗
  langStartThreadInfoGlobals pl dqPanic dqRoot dqPoison

/-- Linear + fractional runtime environment handed to `main` at `+0x390` (`blr x8`), including
    TLS `current::id::ID = 1#64`, LSE flag, `GLOBAL_PANIC_COUNT = 0#64`, `__libc.page_size`,
    `ErrnoOwn`, standard streams `0/1/2`, and caller payload `P_main`. -/
@[expose] def langStartMainEnvPre (pl : LinkPlacement) (tp : BitVec 64)
    (dqLse dqPanic dqLibc dq1 dq2 : Dfrac) (lseFlag : BitVec 8)
    (stdinBytes : List (BitVec 8)) (e1 e2 : FdEntry) (P_main : SepProp) : SepProp :=
  tpidrOwn .discarded tp ∗
  ptsToU64 (tp + currentThreadIdTlsOff pl) .full 1#64 ∗
  ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
  ptsToU64 (pl.symAddr globalPanicCountSym) dqPanic 0#64 ∗
  ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
  ErrnoOwn ∗ stdinStream stdinBytes ∗ fdOwn 1#64 dq1 e1 ∗ fdOwn 2#64 dq2 e2 ∗ P_main

/-- Runtime environment returned by `main` when `main` initialized `STDOUT` (`state = 0#32`). -/
@[expose] def langStartMainInitPost (pl : LinkPlacement) (tp : BitVec 64)
    (dqTidOut dqLse dqOnce dqPanic dqLibc : Dfrac) (lseFlag : BitVec 8)
    (lineWriterPre postMainRest : SepProp) : SepProp :=
  tpidrOwn .discarded tp ∗
  ptsToU64 (tp + currentThreadIdTlsOff pl) dqTidOut 1#64 ∗
  ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
  ptsToU64 (pl.symAddr globalPanicCountSym) dqPanic 0#64 ∗
  ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
  ErrnoOwn ∗ stdoutReentrantLockUnlocked pl ∗ lineWriterPre ∗
  ptsToU32 (stdoutGlobalAddr pl + 56#64) dqOnce 0#32 ∗ postMainRest

/-- Runtime environment returned by `main` when `STDOUT` was never initialized (`state = 3#32`). -/
@[expose] def langStartMainUninitPost (pl : LinkPlacement) (tp : BitVec 64)
    (dqTidOut dqLse dqPanic dqLibc : Dfrac) (lseFlag : BitVec 8)
    (stdoutInitPre postMainRest : SepProp) : SepProp :=
  tpidrOwn .discarded tp ∗
  ptsToU64 (tp + currentThreadIdTlsOff pl) dqTidOut 1#64 ∗
  ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
  ptsToU64 (pl.symAddr globalPanicCountSym) dqPanic 0#64 ∗
  ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
  ErrnoOwn ∗ ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 3#32 ∗ stdoutInitPre ∗ postMainRest

/-- Shared entry precondition for `std::rt::lang_start_internal` (`init` and `uninit` variants). -/
abbrev langStartEntryPre (pl : LinkPlacement) (rb : MachineRegs)
    (tp auxvPtr mainDataPtr vtablePtr mainFnAddr : BitVec 64)
    (dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (stdinBytes : List (BitVec 8)) (e1 e2 : FdEntry) (P_main : SepProp) : SepProp :=
  ⌜rb.x0 = mainDataPtr ∧ rb.x1 = vtablePtr ∧ rb.x4.truncate 32 = 0#32 ∧
    (vtablePtr + 40#64).toNat % 8 = 0 ∧ (tp + currentThreadIdTlsOff pl).toNat % 8 = 0 ∧
    (e1.kind = .stdio ∨ e1.kind = .localFile) ∧ (e2.kind = .stdio ∨ e2.kind = .localFile) ∧
    (lookupAuxvFirst auxPairs 51#64).toNat ≤ 2 ^ 35 ∧
    (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧ auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64⌝ ∗
  tpidrOwn .discarded tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) .full 0#64 ∗
  ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
  MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
  ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
  ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
  ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗ ptsToU64 (vtablePtr + 40#64) dqVt mainFnAddr ∗
  langStartUnixInitGlobals pl dqPanic dqRoot dqPoison ∗
  ptsToU32 (cleanupGlobalAddr pl) .full 3#32 ∗
  ptsToU64 (cleanupVtableAddr pl + 0x20#64) dqCleanupVtab (pl.atomAddr rtCleanupClosureAtom.id) ∗
  stdinStream stdinBytes ∗ fdOwn 1#64 dq1 e1 ∗ fdOwn 2#64 dq2 e2 ∗
  ErrnoOwn ∗ sigActionsOwn (fun _ => {}) ∗ sigMaskOwn 0#64 ∗ sigAltStackOwn {} ∗ physMem (altStackTotalPgLen auxPairs) ∗ vaSlots 2 ∗ P_main

/-- Shared exit postcondition body (under `∃ₛ base`) for `std::rt::lang_start_internal`. -/
abbrev langStartExitPostCommon (pl : LinkPlacement) (rb rb' : MachineRegs)
    (tp auxvPtr vtablePtr mainFnAddr base : BitVec 64) (retCode : BitVec 32)
    (dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (stdoutPost : SepProp) : SepProp :=
  ⌜rb'.x0 = retCode.signExtend 64 ∧ MMAP_MIN_ADDR ≤ base.toNat ∧
    base.toNat % PAGE_SIZE = 0 ∧ base.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT⌝ ∗
  tpidrOwn .discarded tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTidOut 1#64 ∗
  ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
  MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
  ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
  ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
  ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗ ptsToU64 (vtablePtr + 40#64) dqVt mainFnAddr ∗
  langStartUnixPostGlobals pl tp base rb.x2 rb.x3 dqPanic dqRoot dqPoison ∗
  ptsToU32 (cleanupGlobalAddr pl) .full 0#32 ∗
  ptsToU64 (cleanupVtableAddr pl + 0x20#64) dqCleanupVtab (pl.atomAddr rtCleanupClosureAtom.id) ∗
  ErrnoOwn ∗ langStartSigActionsPost ∗ sigMaskOwn 0#64 ∗ sigAltStackOwn { sp := 0#64, size := 0#64, ssFlags := SS_DISABLE } ∗
  physMem (altStackTotalPgLen auxPairs - 4096) ∗ stdoutPost

/-- End-to-end AAPCS64 contract for `std::rt::lang_start_internal` when `main` initializes `STDOUT`
    (e.g. `LineCountCli`'s `print_u64`), flushing/dropping `LineWriter<StdoutRaw>` and tearing down
    the alternate signal stack during `rt::cleanup`. -/
@[expose] def langStartInternalSpec (pl : LinkPlacement)
    (tp auxvPtr mainDataPtr vtablePtr mainFnAddr : BitVec 64) (retCode : BitVec 32)
    (dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqOnce dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (stdinBytes : List (BitVec 8)) (e1 e2 : FdEntry) (mainStack dropGlueStack : Nat)
    (P_main lineWriterPost postMainRest : SepProp) : AbiSpec where
  stackNeed := 256 + Nat.max 544 (Nat.max mainStack (192 + Nat.max dropGlueStack 304))
  pre := fun rb => langStartEntryPre pl rb tp auxvPtr mainDataPtr vtablePtr mainFnAddr
    dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2
    lseFlag thrByte auxPairs stdinBytes e1 e2 P_main
  post := fun rb rb' => ∃ₛ base : BitVec 64,
    langStartExitPostCommon pl rb rb' tp auxvPtr vtablePtr mainFnAddr base retCode
      dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison lseFlag thrByte auxPairs
      (stdoutReentrantLockUnlocked pl ∗ stdoutLineWriterCleaned pl ∗ lineWriterPost ∗
        ptsToU32 (stdoutGlobalAddr pl + 56#64) dqOnce 0#32 ∗ postMainRest)

#derive_abi_frames langStartInternalSpec

/-- End-to-end AAPCS64 contract for `std::rt::lang_start_internal` when `main` never initializes
    `STDOUT` (`ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 3#32`). -/
@[expose] def langStartInternalUninitSpec (pl : LinkPlacement)
    (tp auxvPtr mainDataPtr vtablePtr mainFnAddr : BitVec 64) (retCode : BitVec 32)
    (dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (stdinBytes : List (BitVec 8)) (e1 e2 : FdEntry) (mainStack initStack : Nat)
    (P_main stdoutInitPost postMainRest : SepProp) : AbiSpec where
  stackNeed := 256 + Nat.max 544 (Nat.max mainStack (192 + Nat.max initStack 304))
  pre := fun rb => langStartEntryPre pl rb tp auxvPtr mainDataPtr vtablePtr mainFnAddr
    dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2
    lseFlag thrByte auxPairs stdinBytes e1 e2 P_main
  post := fun rb rb' => ∃ₛ base : BitVec 64,
    langStartExitPostCommon pl rb rb' tp auxvPtr vtablePtr mainFnAddr base retCode
      dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison lseFlag thrByte auxPairs
      (ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 0#32 ∗ stdoutInitPost ∗ postMainRest)

#derive_abi_frames langStartInternalUninitSpec

theorem lang_start_stack_split {m s cap : Nat}
    (h : 256 + Nat.max 544 (Nat.max m (192 + s)) ≤ cap) :
    cap = 256 + (cap - 256) ∧ 544 ≤ cap - 256 ∧ m ≤ cap - 256 ∧ 192 + s ≤ cap - 256 := by
  change 256 + max 544 (max m (192 + s)) ≤ cap at h; omega

private theorem reaches_pull_pure_ls {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C : SepProp} {P : Prop} {R : SepProp} {post : BitVec 64 → SepProp}
    (h : P → Reaches onExit pc (A ∗ B ∗ C ∗ R) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ (⌜P⌝ ∗ R)) post :=
  Reaches.mono_pre (P' := ⌜P⌝ ∗ (A ∗ B ∗ C ∗ R)) (by sep_perm) (Reaches.pure_left h)

private theorem mmapAnonRwSpecAt_gib64_eq : mmapAnonRwSpecAt .gib64 = mmapAnonRwSpec := by
  unfold mmapAnonRwSpecAt mmapAnonRwSpec
  simp only [VaGranularity.slotBytes, vaSlotsAt_gib64]

/-- Atom-level proof of `std::rt::lang_start_internal` when `main` initializes `STDOUT`. -/
theorem lang_start_internal_ok_of_deps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (tp auxvPtr mainDataPtr vtablePtr mainFnAddr : BitVec 64) (retCode : BitVec 32)
    (dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqOnce dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (stdinBytes : List (BitVec 8)) (e1 e2 : FdEntry) (mainStack dropGlueStack : Nat)
    (P_main lineWriterPre lineWriterPost postMainRest : SepProp)
    (hlk : LangStartLinked pl)
    (hdeps : LangStartMuslDeps onExit pl calleeCtx tp auxvPtr dqThr dqLibc dqAuxv dq1 dq2
      thrByte auxPairs stdinBytes e1 e2)
    (hmain : AbiCallOk onExit mainFnAddr calleeCtx
      (langStartMainCallbackSpec mainDataPtr retCode mainStack
        (langStartMainEnvPre pl tp dqLse dqPanic dqLibc dq1 dq2 lseFlag stdinBytes e1 e2 P_main)
        (langStartMainInitPost pl tp dqTidOut dqLse dqOnce dqPanic dqLibc lseFlag lineWriterPre postMainRest)))
    (hdrop_glue : AbiCallOk onExit (pl.atomAddr dropGlueLineWriterStdoutAtomId) calleeCtx
      (dropGlueLineWriterStdoutSpec pl dropGlueStack
        (ErrnoOwn ∗ lineWriterPre) (ErrnoOwn ∗ lineWriterPost))) :
    AbiCallOk onExit (pl.atomAddr langStartInternalAtom.id) (langStartCodeCtx pl ∗ calleeCtx)
      (langStartInternalSpec pl tp auxvPtr mainDataPtr vtablePtr mainFnAddr retCode
        dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqOnce dqPanic dqRoot dqPoison dq1 dq2
        lseFlag thrByte auxPairs stdinBytes e1 e2 mainStack dropGlueStack
        P_main lineWriterPost postMainRest) := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp_al hcap
  dsimp only [langStartInternalSpec, langStartEntryPre, langStartExitPostCommon] at hcap ⊢
  refine reaches_pull_pure_ls fun ⟨hx0, hx1, hw4, _hvtab_al, htls_al, he1, he2, haux_51, haux_nz, haux_bnd⟩ => ?_
  let ctx := langStartCodeCtx pl ∗ calleeCtx
  have hsub : ctx ⊢ calleeCtx := by dsimp only [ctx]; sep_cancel
  have hclCode : ctx ⊢ langStartCleanupCodeCtx pl := by
    dsimp only [ctx, langStartCodeCtx]; sep_cancel
  have hcas8_relax := AbiCallOk.mono_ctx (ctx' := ctx)
    (by dsimp only [ctx, langStartCodeCtx]; sep_cancel)
    (aarch64_cas8_relax_sym_ok (onExit := onExit) dqLse lseFlag 0#64 hlk.sym_cas8_relax)
  have hcas8_acq := AbiCallOk.mono_ctx (ctx' := ctx)
    (by dsimp only [ctx, langStartCodeCtx, langStartCleanupCodeCtx]; sep_cancel)
    (aarch64_cas8_acq_sym_ok (onExit := onExit) dqLse lseFlag 0#64 hlk.sym_cas8_acq)
  have hmake_raw := make_handler_main_at_ok_of_deps .gib64 onExit pl calleeCtx (pl.symAddr "__libc") auxvPtr
    .full .full dqLibc dqAuxv auxPairs
    hdeps.sigaltstack_query_ok hdeps.getauxval_ok (mmapAnonRwSpecAt_gib64_eq.symm ▸ hdeps.mmap_ok)
    hdeps.mprotect_ok hdeps.sigaltstack_set_ok
    hlk.ven_mk_c8 hlk.ven_mk_dc hlk.ven_mk_110 hlk.ven_mk_128 hlk.ven_mk_148
  have hmake := AbiCallOk.mono_ctx (ctx' := ctx)
    (by dsimp only [ctx, langStartCodeCtx]; sep_cancel) hmake_raw
  let cleanupPre : BitVec 64 → SepProp := fun base =>
    tpidrOwn .discarded tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTidOut 1#64 ∗
    ptsToU64 (unixGlobalsAddr pl + 80#64) .full (base + 4096#64) ∗
    stdoutReentrantLockUnlocked pl ∗ lineWriterPre ∗
    ptsToU32 (stdoutGlobalAddr pl + 56#64) dqOnce 0#32 ∗
    ptsToU64 (unixGlobalsAddr pl + 88#64) .full 4096#64 ∗
    ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
    ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
    ErrnoOwn ∗ altStackInstalled base auxPairs ∗
    langStartThreadInfoGlobals pl dqPanic dqRoot dqPoison
  let cleanupPost : BitVec 64 → SepProp := fun base =>
    tpidrOwn .discarded tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTidOut 1#64 ∗
    ptsToU64 (unixGlobalsAddr pl + 80#64) .full (base + 4096#64) ∗
    stdoutReentrantLockUnlocked pl ∗ stdoutLineWriterCleaned pl ∗ lineWriterPost ∗
    ptsToU32 (stdoutGlobalAddr pl + 56#64) dqOnce 0#32 ∗
    ptsToU64 (unixGlobalsAddr pl + 88#64) .full 4096#64 ∗
    ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
    ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
    ErrnoOwn ∗ sigAltStackOwn { sp := 0#64, size := 0#64, ssFlags := SS_DISABLE } ∗
    physMem (altStackTotalPgLen auxPairs - 4096) ∗
    langStartThreadInfoGlobals pl dqPanic dqRoot dqPoison
  let mainFrame : SepProp :=
    ptsToU64 (unixGlobalsAddr pl + 24#64) .full rb.x2 ∗
    ptsToU64 (unixGlobalsAddr pl + 32#64) .full rb.x3 ∗
    ptsToU64 (unixGlobalsAddr pl + 40#64) dqRoot 0#64 ∗
    ptsToU32 (unixGlobalsAddr pl + 64#64) .full 0#32 ∗
    ptsToU8 (unixGlobalsAddr pl + 68#64) dqPoison 0#8 ∗
    ptsToU64 (unixGlobalsAddr pl + 72#64) .full 0#64
  let postMainFrame : SepProp :=
    ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗ postMainRest
  let outPost : BitVec 64 → SepProp := fun base =>
    ptsToU64 (tp + currentThreadIdTlsOff pl) dqTidOut 1#64 ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
    ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
    ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
    ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗ ptsToU64 (vtablePtr + 40#64) dqVt mainFnAddr ∗
    langStartUnixPostGlobals pl tp base rb.x2 rb.x3 dqPanic dqRoot dqPoison ∗
    ptsToU32 (cleanupGlobalAddr pl) .full 0#32 ∗
    ptsToU64 (cleanupVtableAddr pl + 0x20#64) dqCleanupVtab (pl.atomAddr rtCleanupClosureAtom.id) ∗
    ErrnoOwn ∗ langStartSigActionsPost ∗ sigMaskOwn 0#64 ∗
    sigAltStackOwn { sp := 0#64, size := 0#64, ssFlags := SS_DISABLE } ∗
    physMem (altStackTotalPgLen auxPairs - 4096) ∗
    (stdoutReentrantLockUnlocked pl ∗ stdoutLineWriterCleaned pl ∗ lineWriterPost ∗
      ptsToU32 (stdoutGlobalAddr pl + 56#64) dqOnce 0#32 ∗ postMainRest)
  have hLower := langStart_lower_envCtx (vg := .gib64) (onExit := onExit) (pl := pl) (ctx := ctx)
    (tp := tp) (auxvPtr := auxvPtr) (mainDataPtr := mainDataPtr) (mainFnAddr := mainFnAddr)
    (retCode := retCode) (dqLse := dqLse) (dqThr := dqThr) (dqLibc := dqLibc) (dqAuxv := dqAuxv)
    (dqCleanupVtab := dqCleanupVtab) (dq1 := dq1) (dq2 := dq2) (lseFlag := lseFlag) (thrByte := thrByte)
    (auxPairs := auxPairs) (stdinBytes := stdinBytes) (e1 := e1) (e2 := e2)
    mainStack (96 + Nat.max dropGlueStack 304)
    (mainPre := langStartMainEnvPre pl tp dqLse dqPanic dqLibc dq1 dq2 lseFlag stdinBytes e1 e2 P_main)
    (mainPost := langStartMainInitPost pl tp dqTidOut dqLse dqOnce dqPanic dqLibc lseFlag lineWriterPre postMainRest)
    (cleanupPre := cleanupPre) (cleanupPost := cleanupPost)
    (by dsimp only [ctx, langStartCodeCtx, langStartCleanupCodeCtx]; sep_cancel)
    hlk.ven_ls_7c hlk.ven_ls_b4 hlk.ven_ls_248 hlk.ven_ls_258 hlk.ven_ls_290 hlk.ven_ls_2d8
    hlk.ven_ls_308 hlk.ven_ls_318 hlk.ven_ls_374 hlk.ven_ls_560 hlk.ven_ls_3a8 hlk.ven_ls_3c0
    hcas8_relax (AbiCallOk.mono_ctx hsub hdeps.poll_ok)
    (AbiCallOk.mono_ctx hsub (hdeps.signal_ok (fun _ => {})))
    (AbiCallOk.mono_ctx hsub hdeps.sysconf_ok)
    (fun acts => AbiCallOk.mono_ctx hsub (hdeps.sigaction_query_ok acts))
    (fun acts bs => AbiCallOk.mono_ctx hsub (hdeps.sigaction_set_ok acts bs))
    hmake
    (fun ab0 base hab0 hmin hpg hlim =>
      lang_start_once_init_ok onExit pl ctx ab0 tp auxvPtr base
        dqTidOut dqLse dqCleanupVtab dqOnce dqPanic dqRoot dqPoison dqLibc dqAuxv
        lseFlag auxPairs dropGlueStack lineWriterPre lineWriterPost
        hlk.toLangStartCleanupLinked hclCode hab0 htls_al hmin hpg hlim haux_51 haux_nz haux_bnd
        (AbiCallOk.mono_ctx hsub hdrop_glue) (AbiCallOk.mono_ctx hsub hdeps.getauxval_ok)
        (AbiCallOk.mono_ctx hsub (hdeps.sigaltstack_disable_ok base))
        (AbiCallOk.mono_ctx hsub (hdeps.munmap_ok base)) (AbiCallOk.mono_ctx hsub hdeps.errno_ok))
    (AbiCallOk.mono_ctx hsub hdeps.errno_ok)
    hcas8_acq
    (AbiCallOk.mono_ctx hsub hmain)
  have hV4 := langStart_abiCallOk_of_v4_lower (vg := .gib64) (onExit := onExit) (pl := pl) (ctx := ctx)
    (tp := tp) (auxvPtr := auxvPtr) (mainDataPtr := mainDataPtr) (vtablePtr := vtablePtr)
    (mainFnAddr := mainFnAddr) (argcVal := rb.x2) (argvVal := rb.x3) (retCode := retCode)
    (dqLse := dqLse) (dqThr := dqThr) (dqLibc := dqLibc) (dqAuxv := dqAuxv) (dqVt := dqVt)
    (dqCleanupVtab := dqCleanupVtab) (dq1 := dq1) (dq2 := dq2) (lseFlag := lseFlag) (thrByte := thrByte)
    (auxPairs := auxPairs) (stdinBytes := stdinBytes) (e1 := e1) (e2 := e2)
    (mainStack := mainStack) (cleanupBodyStack := 96 + Nat.max dropGlueStack 304)
    (mainPre := langStartMainEnvPre pl tp dqLse dqPanic dqLibc dq1 dq2 lseFlag stdinBytes e1 e2 P_main)
    (mainPost := langStartMainInitPost pl tp dqTidOut dqLse dqOnce dqPanic dqLibc lseFlag lineWriterPre postMainRest)
    (mainFrame := mainFrame) (postMainFrame := postMainFrame)
    (P_main := P_main ∗ langStartThreadInfoGlobals pl dqPanic dqRoot dqPoison) (finalRest := emp)
    (cleanupPre := cleanupPre) (cleanupPost := cleanupPost) (outPost := outPost)
    hlk.unix_align hlk.unix_bound hlk.cleanup_align hLower
    (by dsimp only [langStartMainEnvPre, langStartThreadInfoGlobals, mainFrame]; sep_perm)
    (fun base => by dsimp only [langStartMainInitPost, langStartThreadInfoGlobals, mainFrame,
      cleanupPre, postMainFrame]; sep_perm)
    (fun base _ _ _ => by dsimp only [cleanupPost, postMainFrame, outPost, langStartUnixPostGlobals]; sep_cancel)
  have hcap' : 256 + Nat.max 544 (Nat.max mainStack (96 + (96 + Nat.max dropGlueStack 304))) ≤ cap := by
    change 256 + max 544 (max mainStack (192 + max dropGlueStack 304)) ≤ cap at hcap
    change 256 + max 544 (max mainStack (96 + (96 + max dropGlueStack 304))) ≤ cap
    omega
  have hReach := (AbiCallOk.def_iff.mp hV4) rb cap hsp_al hcap'
  dsimp only at hReach
  refine Reaches.conseq ?_ (fun pc' => ?_) hReach
  · have hp : rb.x0 = mainDataPtr ∧ rb.x1 = vtablePtr ∧ rb.x2 = rb.x2 ∧ rb.x3 = rb.x3 ∧
        rb.x4.truncate 32 = 0#32 ∧
        (e1.kind = .stdio ∨ e1.kind = .localFile) ∧ (e2.kind = .stdio ∨ e2.kind = .localFile) ∧
        (lookupAuxvFirst auxPairs 51#64).toNat ≤ altStackAuxBound .gib64 ∧
        (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧ auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64 :=
      ⟨hx0, hx1, rfl, rfl, hw4, he1, he2, haux_51, haux_nz, haux_bnd⟩
    dsimp only [ctx, langStartUnixInitGlobals]
    rw [← vaSlotsAt_gib64]
    refine Entails.trans (pure_sepConj_intro_left hp Entails.rfl) (by sep_perm)
  · refine sepConj_mono Entails.rfl (sepExists_mono fun rb' => ?_)
    refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
    refine pure_sepConj_elim_left fun hr0 => ?_
    refine sepExists_mono fun base => ?_
    refine pure_sepConj_elim_left fun ⟨hmin, hpg, hlim⟩ => ?_
    dsimp only [outPost]
    exact pure_sepConj_intro_left ⟨hr0, hmin, hpg, hlim⟩ (by sep_perm)

/-- Symbol-level `@[fn_spec]` contract for `_RNvNtCsiKaSbYLw9fL_3std2rt19lang_start_internal`
    when `main` initializes `STDOUT` (e.g. `LineCountCli`). -/
@[fn_spec "_RNvNtCsiKaSbYLw9fL_3std2rt19lang_start_internal"]
theorem lang_start_internal_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (tp auxvPtr mainDataPtr vtablePtr mainFnAddr : BitVec 64) (retCode : BitVec 32)
    (dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqOnce dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (stdinBytes : List (BitVec 8)) (e1 e2 : FdEntry)
    (mainStack dropGlueStack : Nat)
    (P_main lineWriterPre lineWriterPost postMainRest : SepProp)
    (hlk : LangStartLinked pl)
    (hdeps : LangStartMuslDeps onExit pl calleeCtx tp auxvPtr dqThr dqLibc dqAuxv dq1 dq2
      thrByte auxPairs stdinBytes e1 e2)
    (hmain : AbiCallOk onExit mainFnAddr calleeCtx
      (langStartMainCallbackSpec mainDataPtr retCode mainStack
        (langStartMainEnvPre pl tp dqLse dqPanic dqLibc dq1 dq2 lseFlag stdinBytes e1 e2 P_main)
        (langStartMainInitPost pl tp dqTidOut dqLse dqOnce dqPanic dqLibc lseFlag
          lineWriterPre postMainRest)))
    (hdrop_glue : AbiCallOk onExit (pl.atomAddr dropGlueLineWriterStdoutAtomId) calleeCtx
      (dropGlueLineWriterStdoutSpec pl dropGlueStack
        (ErrnoOwn ∗ lineWriterPre) (ErrnoOwn ∗ lineWriterPost))) :
    AbiCallOk onExit (pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std2rt19lang_start_internal")
      (langStartCodeCtx pl ∗ calleeCtx)
      (langStartInternalSpec pl tp auxvPtr mainDataPtr vtablePtr mainFnAddr retCode
        dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqOnce dqPanic dqRoot dqPoison dq1 dq2
        lseFlag thrByte auxPairs stdinBytes e1 e2 mainStack dropGlueStack
        P_main lineWriterPost postMainRest) := by
  rw [hlk.sym_lang_start]
  exact lang_start_internal_ok_of_deps onExit pl calleeCtx tp auxvPtr mainDataPtr vtablePtr
    mainFnAddr retCode dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqOnce dqPanic dqRoot
    dqPoison dq1 dq2 lseFlag thrByte auxPairs stdinBytes e1 e2 mainStack dropGlueStack
    P_main lineWriterPre lineWriterPost postMainRest hlk hdeps hmain hdrop_glue

/-- Atom-level proof of `std::rt::lang_start_internal` when `main` never initializes `STDOUT`. -/
theorem lang_start_internal_uninit_ok_of_deps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (tp auxvPtr mainDataPtr vtablePtr mainFnAddr : BitVec 64) (retCode : BitVec 32)
    (dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (stdinBytes : List (BitVec 8)) (e1 e2 : FdEntry) (mainStack initStack : Nat)
    (P_main stdoutInitPre stdoutInitPost postMainRest : SepProp)
    (hlk : LangStartLinked pl)
    (hdeps : LangStartMuslDeps onExit pl calleeCtx tp auxvPtr dqThr dqLibc dqAuxv dq1 dq2
      thrByte auxPairs stdinBytes e1 e2)
    (hmain : AbiCallOk onExit mainFnAddr calleeCtx
      (langStartMainCallbackSpec mainDataPtr retCode mainStack
        (langStartMainEnvPre pl tp dqLse dqPanic dqLibc dq1 dq2 lseFlag stdinBytes e1 e2 P_main)
        (langStartMainUninitPost pl tp dqTidOut dqLse dqPanic dqLibc lseFlag stdoutInitPre postMainRest)))
    (hstdout_init : AbiCallOk onExit (pl.atomAddr onceLockStdoutCleanupInitAtomId) calleeCtx
      (onceLockStdoutCleanupInitSpec pl initStack stdoutInitPre stdoutInitPost)) :
    AbiCallOk onExit (pl.atomAddr langStartInternalAtom.id) (langStartCodeCtx pl ∗ calleeCtx)
      (langStartInternalUninitSpec pl tp auxvPtr mainDataPtr vtablePtr mainFnAddr retCode
        dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2
        lseFlag thrByte auxPairs stdinBytes e1 e2 mainStack initStack
        P_main stdoutInitPost postMainRest) := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp_al hcap
  dsimp only [langStartInternalUninitSpec, langStartEntryPre, langStartExitPostCommon] at hcap ⊢
  refine reaches_pull_pure_ls fun ⟨hx0, hx1, hw4, _hvtab_al, _htls_al, he1, he2, haux_51, haux_nz, haux_bnd⟩ => ?_
  let ctx := langStartCodeCtx pl ∗ calleeCtx
  have hsub : ctx ⊢ calleeCtx := by dsimp only [ctx]; sep_cancel
  have hclCode : ctx ⊢ langStartCleanupCodeCtx pl := by
    dsimp only [ctx, langStartCodeCtx]; sep_cancel
  have hcas8_relax := AbiCallOk.mono_ctx (ctx' := ctx)
    (by dsimp only [ctx, langStartCodeCtx]; sep_cancel)
    (aarch64_cas8_relax_sym_ok (onExit := onExit) dqLse lseFlag 0#64 hlk.sym_cas8_relax)
  have hcas8_acq := AbiCallOk.mono_ctx (ctx' := ctx)
    (by dsimp only [ctx, langStartCodeCtx, langStartCleanupCodeCtx]; sep_cancel)
    (aarch64_cas8_acq_sym_ok (onExit := onExit) dqLse lseFlag 0#64 hlk.sym_cas8_acq)
  have hmake_raw := make_handler_main_at_ok_of_deps .gib64 onExit pl calleeCtx (pl.symAddr "__libc") auxvPtr
    .full .full dqLibc dqAuxv auxPairs
    hdeps.sigaltstack_query_ok hdeps.getauxval_ok (mmapAnonRwSpecAt_gib64_eq.symm ▸ hdeps.mmap_ok)
    hdeps.mprotect_ok hdeps.sigaltstack_set_ok
    hlk.ven_mk_c8 hlk.ven_mk_dc hlk.ven_mk_110 hlk.ven_mk_128 hlk.ven_mk_148
  have hmake := AbiCallOk.mono_ctx (ctx' := ctx)
    (by dsimp only [ctx, langStartCodeCtx]; sep_cancel) hmake_raw
  let cleanupPre : BitVec 64 → SepProp := fun base =>
    ptsToU64 (unixGlobalsAddr pl + 80#64) .full (base + 4096#64) ∗
    ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 3#32 ∗ stdoutInitPre ∗
    tpidrOwn .discarded tp ∗
    ptsToU64 (unixGlobalsAddr pl + 88#64) .full 4096#64 ∗
    ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
    ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
    ErrnoOwn ∗ altStackInstalled base auxPairs ∗
    langStartThreadInfoGlobals pl dqPanic dqRoot dqPoison
  let cleanupPost : BitVec 64 → SepProp := fun base =>
    ptsToU64 (unixGlobalsAddr pl + 80#64) .full (base + 4096#64) ∗
    ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 0#32 ∗ stdoutInitPost ∗
    tpidrOwn .discarded tp ∗
    ptsToU64 (unixGlobalsAddr pl + 88#64) .full 4096#64 ∗
    ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
    ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
    ErrnoOwn ∗ sigAltStackOwn { sp := 0#64, size := 0#64, ssFlags := SS_DISABLE } ∗
    physMem (altStackTotalPgLen auxPairs - 4096) ∗
    langStartThreadInfoGlobals pl dqPanic dqRoot dqPoison
  let mainFrame : SepProp :=
    ptsToU64 (unixGlobalsAddr pl + 24#64) .full rb.x2 ∗
    ptsToU64 (unixGlobalsAddr pl + 32#64) .full rb.x3 ∗
    ptsToU64 (unixGlobalsAddr pl + 40#64) dqRoot 0#64 ∗
    ptsToU32 (unixGlobalsAddr pl + 64#64) .full 0#32 ∗
    ptsToU8 (unixGlobalsAddr pl + 68#64) dqPoison 0#8 ∗
    ptsToU64 (unixGlobalsAddr pl + 72#64) .full 0#64
  let postMainFrame : SepProp :=
    ptsToU64 (tp + currentThreadIdTlsOff pl) dqTidOut 1#64 ∗
    ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗ postMainRest
  let outPost : BitVec 64 → SepProp := fun base =>
    ptsToU64 (tp + currentThreadIdTlsOff pl) dqTidOut 1#64 ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
    ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
    ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
    ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗ ptsToU64 (vtablePtr + 40#64) dqVt mainFnAddr ∗
    langStartUnixPostGlobals pl tp base rb.x2 rb.x3 dqPanic dqRoot dqPoison ∗
    ptsToU32 (cleanupGlobalAddr pl) .full 0#32 ∗
    ptsToU64 (cleanupVtableAddr pl + 0x20#64) dqCleanupVtab (pl.atomAddr rtCleanupClosureAtom.id) ∗
    ErrnoOwn ∗ langStartSigActionsPost ∗ sigMaskOwn 0#64 ∗
    sigAltStackOwn { sp := 0#64, size := 0#64, ssFlags := SS_DISABLE } ∗
    physMem (altStackTotalPgLen auxPairs - 4096) ∗
    (ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 0#32 ∗ stdoutInitPost ∗ postMainRest)
  have hLower := langStart_lower_envCtx (vg := .gib64) (onExit := onExit) (pl := pl) (ctx := ctx)
    (tp := tp) (auxvPtr := auxvPtr) (mainDataPtr := mainDataPtr) (mainFnAddr := mainFnAddr)
    (retCode := retCode) (dqLse := dqLse) (dqThr := dqThr) (dqLibc := dqLibc) (dqAuxv := dqAuxv)
    (dqCleanupVtab := dqCleanupVtab) (dq1 := dq1) (dq2 := dq2) (lseFlag := lseFlag) (thrByte := thrByte)
    (auxPairs := auxPairs) (stdinBytes := stdinBytes) (e1 := e1) (e2 := e2)
    mainStack (96 + Nat.max initStack 304)
    (mainPre := langStartMainEnvPre pl tp dqLse dqPanic dqLibc dq1 dq2 lseFlag stdinBytes e1 e2 P_main)
    (mainPost := langStartMainUninitPost pl tp dqTidOut dqLse dqPanic dqLibc lseFlag stdoutInitPre postMainRest)
    (cleanupPre := cleanupPre) (cleanupPost := cleanupPost)
    (by dsimp only [ctx, langStartCodeCtx, langStartCleanupCodeCtx]; sep_cancel)
    hlk.ven_ls_7c hlk.ven_ls_b4 hlk.ven_ls_248 hlk.ven_ls_258 hlk.ven_ls_290 hlk.ven_ls_2d8
    hlk.ven_ls_308 hlk.ven_ls_318 hlk.ven_ls_374 hlk.ven_ls_560 hlk.ven_ls_3a8 hlk.ven_ls_3c0
    hcas8_relax (AbiCallOk.mono_ctx hsub hdeps.poll_ok)
    (AbiCallOk.mono_ctx hsub (hdeps.signal_ok (fun _ => {})))
    (AbiCallOk.mono_ctx hsub hdeps.sysconf_ok)
    (fun acts => AbiCallOk.mono_ctx hsub (hdeps.sigaction_query_ok acts))
    (fun acts bs => AbiCallOk.mono_ctx hsub (hdeps.sigaction_set_ok acts bs))
    hmake
    (fun ab0 base hab0 hmin hpg hlim =>
      lang_start_once_uninit_ok onExit pl ctx ab0 tp auxvPtr base
        dqLse dqCleanupVtab dqPanic dqRoot dqPoison dqLibc dqAuxv
        lseFlag auxPairs initStack stdoutInitPre stdoutInitPost
        hlk.toLangStartCleanupLinked hclCode hab0 hmin hpg hlim haux_51 haux_nz haux_bnd
        (AbiCallOk.mono_ctx hsub hstdout_init) (AbiCallOk.mono_ctx hsub hdeps.getauxval_ok)
        (AbiCallOk.mono_ctx hsub (hdeps.sigaltstack_disable_ok base))
        (AbiCallOk.mono_ctx hsub (hdeps.munmap_ok base)) (AbiCallOk.mono_ctx hsub hdeps.errno_ok))
    (AbiCallOk.mono_ctx hsub hdeps.errno_ok)
    hcas8_acq
    (AbiCallOk.mono_ctx hsub hmain)
  have hV4 := langStart_abiCallOk_of_v4_lower (vg := .gib64) (onExit := onExit) (pl := pl) (ctx := ctx)
    (tp := tp) (auxvPtr := auxvPtr) (mainDataPtr := mainDataPtr) (vtablePtr := vtablePtr)
    (mainFnAddr := mainFnAddr) (argcVal := rb.x2) (argvVal := rb.x3) (retCode := retCode)
    (dqLse := dqLse) (dqThr := dqThr) (dqLibc := dqLibc) (dqAuxv := dqAuxv) (dqVt := dqVt)
    (dqCleanupVtab := dqCleanupVtab) (dq1 := dq1) (dq2 := dq2) (lseFlag := lseFlag) (thrByte := thrByte)
    (auxPairs := auxPairs) (stdinBytes := stdinBytes) (e1 := e1) (e2 := e2)
    (mainStack := mainStack) (cleanupBodyStack := 96 + Nat.max initStack 304)
    (mainPre := langStartMainEnvPre pl tp dqLse dqPanic dqLibc dq1 dq2 lseFlag stdinBytes e1 e2 P_main)
    (mainPost := langStartMainUninitPost pl tp dqTidOut dqLse dqPanic dqLibc lseFlag stdoutInitPre postMainRest)
    (mainFrame := mainFrame) (postMainFrame := postMainFrame)
    (P_main := P_main ∗ langStartThreadInfoGlobals pl dqPanic dqRoot dqPoison) (finalRest := emp)
    (cleanupPre := cleanupPre) (cleanupPost := cleanupPost) (outPost := outPost)
    hlk.unix_align hlk.unix_bound hlk.cleanup_align hLower
    (by dsimp only [langStartMainEnvPre, langStartThreadInfoGlobals, mainFrame]; sep_perm)
    (fun base => by dsimp only [langStartMainUninitPost, langStartThreadInfoGlobals, mainFrame,
      cleanupPre, postMainFrame]; sep_perm)
    (fun base _ _ _ => by dsimp only [cleanupPost, postMainFrame, outPost, langStartUnixPostGlobals]; sep_cancel)
  have hcap' : 256 + Nat.max 544 (Nat.max mainStack (96 + (96 + Nat.max initStack 304))) ≤ cap := by
    change 256 + max 544 (max mainStack (192 + max initStack 304)) ≤ cap at hcap
    change 256 + max 544 (max mainStack (96 + (96 + max initStack 304))) ≤ cap
    omega
  have hReach := (AbiCallOk.def_iff.mp hV4) rb cap hsp_al hcap'
  dsimp only at hReach
  refine Reaches.conseq ?_ (fun pc' => ?_) hReach
  · have hp : rb.x0 = mainDataPtr ∧ rb.x1 = vtablePtr ∧ rb.x2 = rb.x2 ∧ rb.x3 = rb.x3 ∧
        rb.x4.truncate 32 = 0#32 ∧
        (e1.kind = .stdio ∨ e1.kind = .localFile) ∧ (e2.kind = .stdio ∨ e2.kind = .localFile) ∧
        (lookupAuxvFirst auxPairs 51#64).toNat ≤ altStackAuxBound .gib64 ∧
        (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧ auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64 :=
      ⟨hx0, hx1, rfl, rfl, hw4, he1, he2, haux_51, haux_nz, haux_bnd⟩
    dsimp only [ctx, langStartUnixInitGlobals]
    rw [← vaSlotsAt_gib64]
    refine Entails.trans (pure_sepConj_intro_left hp Entails.rfl) (by sep_perm)
  · refine sepConj_mono Entails.rfl (sepExists_mono fun rb' => ?_)
    refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
    refine pure_sepConj_elim_left fun hr0 => ?_
    refine sepExists_mono fun base => ?_
    refine pure_sepConj_elim_left fun ⟨hmin, hpg, hlim⟩ => ?_
    dsimp only [outPost]
    exact pure_sepConj_intro_left ⟨hr0, hmin, hpg, hlim⟩ (by sep_perm)

/-- Symbol-level `@[fn_spec]` contract for `_RNvNtCsiKaSbYLw9fL_3std2rt19lang_start_internal`
    when `main` never initializes `STDOUT`. -/
@[fn_spec "_RNvNtCsiKaSbYLw9fL_3std2rt19lang_start_internal"]
theorem lang_start_internal_uninit_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (tp auxvPtr mainDataPtr vtablePtr mainFnAddr : BitVec 64) (retCode : BitVec 32)
    (dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (stdinBytes : List (BitVec 8)) (e1 e2 : FdEntry)
    (mainStack initStack : Nat)
    (P_main stdoutInitPre stdoutInitPost postMainRest : SepProp)
    (hlk : LangStartLinked pl)
    (hdeps : LangStartMuslDeps onExit pl calleeCtx tp auxvPtr dqThr dqLibc dqAuxv dq1 dq2
      thrByte auxPairs stdinBytes e1 e2)
    (hmain : AbiCallOk onExit mainFnAddr calleeCtx
      (langStartMainCallbackSpec mainDataPtr retCode mainStack
        (langStartMainEnvPre pl tp dqLse dqPanic dqLibc dq1 dq2 lseFlag stdinBytes e1 e2 P_main)
        (langStartMainUninitPost pl tp dqTidOut dqLse dqPanic dqLibc lseFlag
          stdoutInitPre postMainRest)))
    (hstdout_init : AbiCallOk onExit (pl.atomAddr onceLockStdoutCleanupInitAtomId) calleeCtx
      (onceLockStdoutCleanupInitSpec pl initStack stdoutInitPre stdoutInitPost)) :
    AbiCallOk onExit (pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std2rt19lang_start_internal")
      (langStartCodeCtx pl ∗ calleeCtx)
      (langStartInternalUninitSpec pl tp auxvPtr mainDataPtr vtablePtr mainFnAddr retCode
        dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2
        lseFlag thrByte auxPairs stdinBytes e1 e2 mainStack initStack
        P_main stdoutInitPost postMainRest) := by
  rw [hlk.sym_lang_start]
  exact lang_start_internal_uninit_ok_of_deps onExit pl calleeCtx tp auxvPtr mainDataPtr vtablePtr
    mainFnAddr retCode dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot
    dqPoison dq1 dq2 lseFlag thrByte auxPairs stdinBytes e1 e2 mainStack initStack
    P_main stdoutInitPre stdoutInitPost postMainRest hlk hdeps hmain hstdout_init

end VerifiedLibraries.RustStd

end

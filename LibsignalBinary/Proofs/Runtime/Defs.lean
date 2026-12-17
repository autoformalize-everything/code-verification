/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.RustStd.Proofs.Alloc.RdlAllocZeroed
public import VerifiedLibraries.RustStd.Proofs.Builtins.Common
public import VerifiedLibraries.RustStd.Proofs.Builtins.Cas8Acq
public import VerifiedLibraries.RustStd.Proofs.Rt.PanicAbort

/-!
# Shared Models, Symbol Constants, and `AbiSpec` Contracts (`LibsignalBinary.Proofs.Runtime.Defs`)

Defines position-independent pure models, symbol names, memory-layout ownership predicates, and
`AbiSpec` contracts (`FrameX16` / `FrameX30`) for the `libsignal-cli` runtime supplement
([LibsignalBinary](../../../README.md)):
1. Allocator shims, `RawVec::grow_one` (`u8`, `Vec<u8>`, `String`), and `String::clone`,
2. Musl `bcmp`, `memcmp`, and `strlen`,
3. Musl `open` (`SYS_openat` `AT_FDCWD` + `O_CLOEXEC`) and `close` (`SYS_close`),
4. `compiler_builtins` `__aarch64_cas8_acq_rel`, `__aarch64_ldadd8_rel`, `__aarch64_ldadd8_relax`,
5. `core::str::converts::from_utf8`, `Timespec::sub_timespec`, `SystemTime::duration_since`, and
   `SystemTime::add`,
6. Musl `raise`/`abort` (`SIGABRT`) and Rust `core::panicking` / `std::panicking` abort wrappers.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Runtime.Defs

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac MachineRegs AbiSpec AbiCallOk CalleeSavedPreserved
  OPEN_AUX_MASK OPEN_WRONLY_CREAT_TRUNC_BASE ValidRelFilePath cStringOfBytes updateFsEntries
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit fdOwn fdCredit fsEntries stdinStream emp
  sepConj_mono_right sepExists_intro)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (ErrnoOwn)
open VerifiedLibraries.Mallocng (MallocngIface)

/-! ## 1. Mangled Symbol Names -/

/-- Mangled symbol name for `RawVec<u8>::grow_one` in `alloc_cli`. -/
abbrev growOneU8Sym : String :=
  "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVechE8grow_oneB7_"

/-- Mangled symbol name for `RawVec<Vec<u8>>::grow_one` in `std_cli`. -/
abbrev growOneVecU8Sym : String :=
  "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecINtNtB7_3vec3VechEE8grow_oneCsiKaSbYLw9fL_3std"

/-- Mangled symbol name for `RawVec<String>::grow_one` in `std_cli` (ICF-folded with `Vec<u8>`). -/
abbrev growOneStringSym : String :=
  "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtB7_6string6StringE8grow_oneCsiKaSbYLw9fL_3std"

/-- Mangled symbol name for `<String as Clone>::clone` in `alloc_cli`. -/
abbrev stringCloneSym : String :=
  "_RNvXs4_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core5clone5Clone5clone"

/-- Mangled symbol name for `core::str::converts::from_utf8`. -/
abbrev fromUtf8Sym : String :=
  "_RNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8"

/-- Mangled symbol name for `SystemTime::duration_since`. -/
abbrev durationSinceSym : String :=
  "_RNvMs5_NtCsiKaSbYLw9fL_3std4timeNtB5_10SystemTime14duration_since"

/-- Mangled symbol name for `<SystemTime as Add<Duration>>::add`. -/
abbrev systemTimeAddSym : String :=
  "_RNvXs6_NtCsiKaSbYLw9fL_3std4timeNtB5_10SystemTimeINtNtNtCs2kXltWtc1W_4core3ops5arith3AddNtNtBS_4time8DurationE3add"

/-- Mangled symbol name for `std::process::abort`. -/
abbrev stdProcessAbortSym : String :=
  "_RNvNtCsiKaSbYLw9fL_3std7process5abort"

/-- Mangled symbol name for `__rust_abort`. -/
abbrev rustAbortSym : String :=
  "_RNvCs1njKG4L9aB3_7___rustc12___rust_abort"

/-- Mangled symbol name for `__rust_start_panic`. -/
abbrev rustStartPanicSym : String :=
  "_RNvCs1njKG4L9aB3_7___rustc18___rust_start_panic"

/-- Mangled symbol name for `__rustc::rust_panic`. -/
abbrev rustPanicSym : String :=
  "_RNvCs1njKG4L9aB3_7___rustc10rust_panic"

/-- Mangled symbol name for `std::panicking::panic_with_hook` (external hook target). -/
abbrev panicWithHookSym : String :=
  "_RNvNtCsiKaSbYLw9fL_3std9panicking15panic_with_hook"

/-- Mangled symbol name for `__rust_end_short_backtrace<panic_handler::{closure#0}, !>`. -/
abbrev endShortBacktraceSym : String :=
  "_RINvNtNtCsiKaSbYLw9fL_3std3sys9backtrace26___rust_end_short_backtraceNCNvNtB6_9panicking13panic_handler0zEB6_"

/-- Mangled symbol name for `rust_begin_unwind`. -/
abbrev rustBeginUnwindSym : String :=
  "_RNvCs1njKG4L9aB3_7___rustc17rust_begin_unwind"

/-- Mangled symbol name for `core::panicking::panic_fmt`. -/
abbrev panicFmtSym : String :=
  "_RNvNtCs2kXltWtc1W_4core9panicking9panic_fmt"

/-- Mangled symbol name for `core::panicking::panic`. -/
abbrev panicSym : String :=
  "_RNvNtCs2kXltWtc1W_4core9panicking5panic"

/-- Mangled symbol name for `core::panicking::panic_bounds_check`. -/
abbrev panicBoundsCheckSym : String :=
  "_RNvNtCs2kXltWtc1W_4core9panicking18panic_bounds_check"

/-- Mangled symbol name for `core::slice::index::slice_index_fail`. -/
abbrev sliceIndexFailSym : String :=
  "_RNvNtNtCs2kXltWtc1W_4core5slice5index16slice_index_fail"

/-- Mangled symbol name for `core::option::unwrap_failed`. -/
abbrev optionUnwrapFailedSym : String :=
  "_RNvNtCs2kXltWtc1W_4core6option13unwrap_failed"

/-- Mangled symbol name for `core::result::unwrap_failed`. -/
abbrev resultUnwrapFailedSym : String :=
  "_RNvNtCs2kXltWtc1W_4core6result13unwrap_failed"

/-- Mangled symbol name for `core::option::expect_failed`. -/
abbrev optionExpectFailedSym : String :=
  "_RNvNtCs2kXltWtc1W_4core6option13expect_failed"

/-- Mangled symbol name for `core::panicking::assert_failed<u32, u32>`. -/
abbrev assertFailedU32Sym : String :=
  "_RINvNtCs2kXltWtc1W_4core9panicking13assert_failedjjEB4_"

/-- Mangled symbol name for `core::panicking::assert_failed<usize, usize>`. -/
abbrev assertFailedUsizeSym : String :=
  "_RINvNtCs2kXltWtc1W_4core9panicking13assert_failedyyEB4_"

/-- Mangled symbol name for `core::panicking::assert_failed_inner`. -/
abbrev assertFailedInnerSym : String :=
  "_RNvNtCs2kXltWtc1W_4core9panicking19assert_failed_inner"

/-- Mangled symbol name for `alloc::vec::Vec<T>::remove::assert_failed`. -/
abbrev vecRemoveAssertFailedSym : String :=
  "_RNvNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB6_3VecppE6remove13assert_failed"

/-- Mangled symbol name for `alloc::raw_vec::capacity_overflow`. -/
abbrev capacityOverflowSym : String :=
  "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec17capacity_overflow"

/-- Mangled symbol name for `panic_const_add_overflow`. -/
abbrev panicConstAddSym : String :=
  "_RNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_add_overflow"

/-- Mangled symbol name for `panic_const_mul_overflow`. -/
abbrev panicConstMulSym : String :=
  "_RNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_mul_overflow"

/-- Mangled symbol name for `panic_const_neg_overflow`. -/
abbrev panicConstNegSym : String :=
  "_RNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_neg_overflow"

/-- Mangled symbol name for `panic_const_shl_overflow`. -/
abbrev panicConstShlSym : String :=
  "_RNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_shl_overflow"

/-- Mangled symbol name for `panic_const_sub_overflow`. -/
abbrev panicConstSubSym : String :=
  "_RNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_sub_overflow"

/-- Mangled symbol name for `panic_const_async_fn_resumed`. -/
abbrev panicConstAsyncSym : String :=
  "_RNvNtNtCs2kXltWtc1W_4core9panicking11panic_const28panic_const_async_fn_resumed"

/-- GOT target symbol `<usize as Display>::fmt` referenced by `panic_bounds_check` / `slice_index_fail`. -/
abbrev fmtDisplayUsizeSym : String :=
  "_RNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmt"

/-- GOT target symbol `<Arguments as Display>::fmt` referenced by `assert_failed_inner`. -/
abbrev fmtDisplayArgumentsSym : String :=
  "_RNvXs8_NtCs2kXltWtc1W_4core3fmtNtB5_9ArgumentsNtB5_7Display3fmt"

/-- GOT target symbol `<u32 as Display>::fmt` referenced by `Vec::remove::assert_failed`. -/
abbrev fmtDisplayU32Sym : String :=
  "_RNvXsi_NtNtNtCs2kXltWtc1W_4core3fmt3num3impjNtB9_7Display3fmt"

/-! ## 2. `RawVec::grow_one` & `String::clone` Contracts -/

/-- Post-`grow_one` capacity for `RawVec<u8>` (`elemSize = 1`, `MIN_NON_ZERO_CAP = 8`). -/
@[expose] def rawVecGrowOneU8Cap (oldCap : Nat) : Nat :=
  Nat.max (2 * oldCap) 8

/-- Post-`grow_one` capacity for 24-byte elements (`Vec<u8>`, `String`, `MIN_NON_ZERO_CAP = 4`). -/
@[expose] def rawVecGrowOne24Cap (oldCap : Nat) : Nat :=
  Nat.max (2 * oldCap) 4

/-- Non-OOM fresh-allocation contract for `alloc_cli`'s specialized `RawVecInner<u8>::finish_grow`
(`elemSize = 1, align = 1`, `rb.x0 = outPtr`, `rb.x1 = 0#64`, `rb.x3 = newCap`). -/
@[expose] def finishGrowU8FreshSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (outPtr : BitVec 64)
    (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 32 + allocStackNeed
  pre := fun rb =>
    let newReq := rb.x3.toNat
    ⌜rb.x0 = outPtr ∧
      outPtr ≠ 0#64 ∧
      outPtr.toNat % 8 = 0 ∧
      outPtr.toNat + 24 ≤ 2 ^ 64 ∧
      rb.x1 = 0#64 ∧
      1 ≤ newReq ∧
      newReq ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ ∧
      VerifiedLibraries.Mallocng.Pure.mallocPhysCost newReq ≤ physAvail ∧
      VerifiedLibraries.Mallocng.Pure.mallocSlotsCost newReq ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 24 ∗
    heap physAvail slotsAvail
  post := fun rb _ =>
    let newReq := rb.x3.toNat
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧
        newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧
        newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 outPtr .full 0#64 ∗
      ptsToU64 (outPtr + 8#64) .full newPtr ∗
      ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 newReq) ∗
      ptsToUninit newPtr newReq ∗
      block newPtr newReq ∗
      heap (physAvail - VerifiedLibraries.Mallocng.Pure.mallocPhysCost newReq)
        (slotsAvail - VerifiedLibraries.Mallocng.Pure.mallocSlotsCost newReq)

/-- Non-OOM growth contract for `alloc_cli`'s specialized `RawVecInner<u8>::finish_grow`
(`elemSize = 1, align = 1`, `rb.x0 = outPtr`, `rb.x1 ≠ 0#64`, `rb.x2 = oldPtr`, `rb.x3 = newCap`). -/
@[expose] def finishGrowU8ReallocSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 32 + reallocStackNeed
  pre := fun rb =>
    let oldReq := rb.x1.toNat
    let newReq := rb.x3.toNat
    ⌜rb.x0 = outPtr ∧
      outPtr ≠ 0#64 ∧
      outPtr.toNat % 8 = 0 ∧
      outPtr.toNat + 24 ≤ 2 ^ 64 ∧
      rb.x1 ≠ 0#64 ∧
      rb.x2 = oldPtr ∧
      oldPtr ≠ 0#64 ∧
      bs.length ≤ oldReq ∧
      oldReq ≤ newReq ∧
      1 ≤ newReq ∧
      newReq ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ ∧
      VerifiedLibraries.Mallocng.Pure.reallocPhysCost newReq ≤ physAvail ∧
      VerifiedLibraries.Mallocng.Pure.reallocSlotsCost newReq ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 24 ∗
    ptsTo oldPtr .full bs ∗
    ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    block oldPtr oldReq ∗
    heap physAvail slotsAvail
  post := fun rb _ =>
    let oldReq := rb.x1.toNat
    let newReq := rb.x3.toNat
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧
        newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧
        newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 outPtr .full 0#64 ∗
      ptsToU64 (outPtr + 8#64) .full newPtr ∗
      ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 newReq) ∗
      ptsTo newPtr .full bs ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
      block newPtr newReq ∗
      heap (physAvail - VerifiedLibraries.Mallocng.Pure.reallocPhysCost newReq +
          VerifiedLibraries.Mallocng.Pure.freePhysRefund oldReq)
        (slotsAvail - VerifiedLibraries.Mallocng.Pure.reallocSlotsCost newReq)

/-- Fresh (`oldCap = 0 → newCap = 8`) contract for `RawVec<u8>::grow_one(selfPtr)`. -/
@[expose] def rawVecGrowOneU8FreshSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr oldPtr : BitVec 64)
    (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 96 + allocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧
      selfPtr ≠ 0#64 ∧
      selfPtr.toNat % 8 = 0 ∧
      selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
      VerifiedLibraries.Mallocng.Pure.mallocPhysCost 8 ≤ physAvail ∧
      VerifiedLibraries.Mallocng.Pure.mallocSlotsCost 8 ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr .full 0#64 ∗
    ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧
        newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + 8 ≤ USER_VA_LIMIT ∧
        newPtr.toNat + 8 ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full 8#64 ∗
      ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsToUninit newPtr 8 ∗
      block newPtr 8 ∗
      heap (physAvail - VerifiedLibraries.Mallocng.Pure.mallocPhysCost 8)
        (slotsAvail - VerifiedLibraries.Mallocng.Pure.mallocSlotsCost 8)

/-- Reallocating (`0 < oldCap → newCap = max (2 * oldCap) 8`) contract for `RawVec<u8>::grow_one`. -/
@[expose] def rawVecGrowOneU8ReallocSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr oldPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 96 + reallocStackNeed
  pre := fun rb =>
    let newCap := rawVecGrowOneU8Cap oldCap
    ⌜rb.x0 = selfPtr ∧
      selfPtr ≠ 0#64 ∧
      selfPtr.toNat % 8 = 0 ∧
      selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
      0 < oldCap ∧
      oldPtr ≠ 0#64 ∧
      bs.length ≤ oldCap ∧
      newCap ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ ∧
      VerifiedLibraries.Mallocng.Pure.reallocPhysCost newCap ≤ physAvail ∧
      VerifiedLibraries.Mallocng.Pure.reallocSlotsCost newCap ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗
    ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    ptsTo oldPtr .full bs ∗
    ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldCap - bs.length) ∗
    block oldPtr oldCap ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    let newCap := rawVecGrowOneU8Cap oldCap
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧
        newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧
        newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsTo newPtr .full bs ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newCap - bs.length) ∗
      block newPtr newCap ∗
      heap (physAvail - VerifiedLibraries.Mallocng.Pure.reallocPhysCost newCap +
          VerifiedLibraries.Mallocng.Pure.freePhysRefund oldCap)
        (slotsAvail - VerifiedLibraries.Mallocng.Pure.reallocSlotsCost newCap)

/-- Fresh (`oldCap = 0 → newCap = 4`, `96` bytes) contract for `RawVec<Vec<u8>>::grow_one` and
`RawVec<String>::grow_one` (`elemSize = 24, align = 8`). -/
@[expose] def rawVecGrowOne24FreshSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr oldPtr : BitVec 64)
    (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 112 + allocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧
      selfPtr ≠ 0#64 ∧
      selfPtr.toNat % 8 = 0 ∧
      selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
      VerifiedLibraries.Mallocng.Pure.mallocPhysCost 96 ≤ physAvail ∧
      VerifiedLibraries.Mallocng.Pure.mallocSlotsCost 96 ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr .full 0#64 ∗
    ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧
        newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + 96 ≤ USER_VA_LIMIT ∧
        newPtr.toNat + 96 ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full 4#64 ∗
      ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsToUninit newPtr 96 ∗
      block newPtr 96 ∗
      heap (physAvail - VerifiedLibraries.Mallocng.Pure.mallocPhysCost 96)
        (slotsAvail - VerifiedLibraries.Mallocng.Pure.mallocSlotsCost 96)

/-- Reallocating (`0 < oldCap → newCap = max (2 * oldCap) 4`, `24 * newCap` bytes) contract for
`RawVec<Vec<u8>>::grow_one` and `RawVec<String>::grow_one`. -/
@[expose] def rawVecGrowOne24ReallocSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr oldPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 112 + reallocStackNeed
  pre := fun rb =>
    let oldReq := 24 * oldCap
    let newCap := rawVecGrowOne24Cap oldCap
    let newReq := 24 * newCap
    ⌜rb.x0 = selfPtr ∧
      selfPtr ≠ 0#64 ∧
      selfPtr.toNat % 8 = 0 ∧
      selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
      0 < oldCap ∧
      oldPtr ≠ 0#64 ∧
      bs.length ≤ oldReq ∧
      newReq ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ ∧
      VerifiedLibraries.Mallocng.Pure.reallocPhysCost newReq ≤ physAvail ∧
      VerifiedLibraries.Mallocng.Pure.reallocSlotsCost newReq ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗
    ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    ptsTo oldPtr .full bs ∗
    ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    block oldPtr oldReq ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    let oldReq := 24 * oldCap
    let newCap := rawVecGrowOne24Cap oldCap
    let newReq := 24 * newCap
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧
        newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧
        newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsTo newPtr .full bs ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
      block newPtr newReq ∗
      heap (physAvail - VerifiedLibraries.Mallocng.Pure.reallocPhysCost newReq +
          VerifiedLibraries.Mallocng.Pure.freePhysRefund oldReq)
        (slotsAvail - VerifiedLibraries.Mallocng.Pure.reallocSlotsCost newReq)

/-- Empty-string (`len = 0`) contract for `<String as Clone>::clone(srcPtr)` (`sret` in `rb.x8`):
writes `[0#64, 1#64, 0#64]` into `[sretPtr .. sretPtr + 24)` with zero heap allocation. -/
@[expose] def stringCloneEmptySpec (srcPtr sretPtr : BitVec 64) (dqHdr : Dfrac) : AbiSpec where
  stackNeed := 48
  pre := fun rb =>
    ⌜rb.x0 = srcPtr ∧
      rb.x8 = sretPtr ∧
      srcPtr ≠ 0#64 ∧
      srcPtr.toNat % 8 = 0 ∧
      srcPtr.toNat + 24 ≤ 2 ^ 64 ∧
      sretPtr ≠ 0#64 ∧
      sretPtr.toNat % 8 = 0 ∧
      sretPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
    ptsToU64 (srcPtr + 16#64) dqHdr 0#64 ∗
    ptsToUninit sretPtr 24
  post := fun _ _ =>
    ptsToU64 (srcPtr + 16#64) dqHdr 0#64 ∗
    ptsToU64 sretPtr .full 0#64 ∗
    ptsToU64 (sretPtr + 8#64) .full 1#64 ∗
    ptsToU64 (sretPtr + 16#64) .full 0#64

/-- Non-empty (`1 ≤ bs.length`) contract for `<String as Clone>::clone(srcPtr)` (`sret` in `rb.x8`):
allocates an exact-capacity buffer `newPtr` of `bs.length` bytes, copies `bs` via `memcpy`, and
writes `[bs.length, newPtr, bs.length]` into `[sretPtr .. sretPtr + 24)`. -/
@[expose] def stringCloneNonemptySpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (srcPtr srcBufPtr sretPtr : BitVec 64)
    (dqHdr dqBuf : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 48 + allocStackNeed
  pre := fun rb =>
    let n := bs.length
    ⌜rb.x0 = srcPtr ∧
      rb.x8 = sretPtr ∧
      srcPtr ≠ 0#64 ∧
      srcPtr.toNat % 8 = 0 ∧
      srcPtr.toNat + 24 ≤ 2 ^ 64 ∧
      sretPtr ≠ 0#64 ∧
      sretPtr.toNat % 8 = 0 ∧
      sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      srcBufPtr ≠ 0#64 ∧
      srcBufPtr.toNat + n ≤ 2 ^ 64 ∧
      1 ≤ n ∧
      n ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ ∧
      VerifiedLibraries.Mallocng.Pure.mallocPhysCost n ≤ physAvail ∧
      VerifiedLibraries.Mallocng.Pure.mallocSlotsCost n ≤ slotsAvail⌝ ∗
    ptsToU64 (srcPtr + 8#64) dqHdr srcBufPtr ∗
    ptsToU64 (srcPtr + 16#64) dqHdr (BitVec.ofNat 64 n) ∗
    ptsTo srcBufPtr dqBuf bs ∗
    ptsToUninit sretPtr 24 ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    let n := bs.length
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧
        newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + n ≤ USER_VA_LIMIT ∧
        newPtr.toNat + n ≤ 2 ^ 64⌝ ∗
      ptsToU64 (srcPtr + 8#64) dqHdr srcBufPtr ∗
      ptsToU64 (srcPtr + 16#64) dqHdr (BitVec.ofNat 64 n) ∗
      ptsTo srcBufPtr dqBuf bs ∗
      ptsToU64 sretPtr .full (BitVec.ofNat 64 n) ∗
      ptsToU64 (sretPtr + 8#64) .full newPtr ∗
      ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 n) ∗
      ptsTo newPtr .full bs ∗
      block newPtr n ∗
      heap (physAvail - VerifiedLibraries.Mallocng.Pure.mallocPhysCost n)
        (slotsAvail - VerifiedLibraries.Mallocng.Pure.mallocSlotsCost n)

/-! ## 3. `bcmp`, `memcmp`, and `strlen` Contracts -/

/-- `bcmp(p1, p2, len) -> i32` (`memcmp`) equality-test contract (`w0 = 0 ↔ bs1 = bs2`). -/
@[expose] def bcmpSpec (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac)
    (bs1 bs2 : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = p1 ∧
      rb.x1 = p2 ∧
      rb.x2.toNat = bs1.length ∧
      bs1.length = bs2.length ∧
      p1.toNat + bs1.length ≤ 2 ^ 64 ∧
      p2.toNat + bs2.length ≤ 2 ^ 64⌝ ∗
    ptsTo p1 dq1 bs1 ∗
    ptsTo p2 dq2 bs2
  post := fun _ rb' =>
    ⌜rb'.x0.truncate 32 = 0#32 ↔ bs1 = bs2⌝ ∗
    ptsTo p1 dq1 bs1 ∗
    ptsTo p2 dq2 bs2

#derive_abi_frames bcmpSpec

/-- NUL-terminated C string `s` (`0#8 ∉ s`) at `ptr` followed by `pad` (`7 ≤ pad.length`),
accommodating musl's 8-byte aligned word-at-a-time `ldr x2, [x1]` inside `strlen`. -/
@[expose] def cstrPaddedPtsTo (ptr : BitVec 64) (dq : Dfrac) (s pad : List (BitVec 8)) : SepProp :=
  ⌜ptr ≠ 0#64 ∧ 0#8 ∉ s ∧ 7 ≤ pad.length ∧ ptr.toNat + s.length + 1 + pad.length ≤ 2 ^ 64⌝ ∗
  ptsTo ptr dq (s ++ [0#8] ++ pad)

instance instSepPersistentCstrPaddedPtsTo_discarded (ptr : BitVec 64) (s pad : List (BitVec 8)) :
    SepPersistent (cstrPaddedPtsTo ptr .discarded s pad) := by
  unfold cstrPaddedPtsTo; infer_instance

/-- `strlen(ptr) -> usize` contract over `cstrPaddedPtsTo`. -/
@[expose] def strlenPaddedSpec (ptr : BitVec 64) (dq : Dfrac) (s pad : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = ptr⌝ ∗
    cstrPaddedPtsTo ptr dq s pad
  post := fun _ rb' =>
    ⌜rb'.x0 = BitVec.ofNat 64 s.length⌝ ∗
    cstrPaddedPtsTo ptr dq s pad

#derive_abi_frames strlenPaddedSpec

/-! ## 4. Musl `close` & `open` Contracts -/

/-- Contract for `__aio_close(fd)`: 1-instruction `ret` preserving `w0`. -/
@[expose] def aioCloseNoopSpec : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun rb rb' => ⌜rb'.x0 = rb.x0⌝

/-- Contract for musl `close(fd)` on an open local file or directory descriptor `3 ≤ fd < maxOpenFds`:
consumes `fdOwn fd .full entry`, restores `fdCredit 1`, and returns `0#64` (`stackNeed := 48`). -/
@[expose] def muslCloseSpec (fd : BitVec 64) (entry : FdEntry) : AbiSpec where
  stackNeed := 48
  pre := fun rb =>
    ⌜(rb.x0.truncate 32).slt 0#32 = false ∧
      (rb.x0.truncate 32).zeroExtend 64 = fd ∧
      3 ≤ fd.toNat ∧
      fd.toNat < FsState.maxOpenFds ∧
      (entry.kind = .localFile ∨ entry.kind = .localDir)⌝ ∗
    fdOwn fd .full entry
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    fdCredit 1

/-- Open-stdio token (`∃ₛ rem, stdinStream rem`), witnessing `stdioClosed = 0#3` across
`openat`/`close` pairs as required by `arm64-semantics` `#2298`'s `execOpenat` guard. -/
@[expose] def stdioOpenTok : SepProp :=
  ∃ₛ rem : List (BitVec 8), stdinStream rem

/-- Combined `openat` capability: one free dynamic file-descriptor slot (`fdCredit 1`) together
with an open batch `stdin` stream (`stdioOpenTok`). -/
@[expose] def openatCap : SepProp :=
  fdCredit 1 ∗ stdioOpenTok

theorem stdioOpenTok_intro (rem : List (BitVec 8)) :
    stdinStream rem ⊢ stdioOpenTok :=
  sepExists_intro stdinStream rem

theorem openatCap_intro (rem : List (BitVec 8)) :
    fdCredit 1 ∗ stdinStream rem ⊢ openatCap :=
  sepConj_mono_right (fdCredit 1) (stdioOpenTok_intro rem)

/-- Contract for musl `open(pathPtr, flags, mode)` opening an existing relative file read-only
(`flags &&& ~~~OPEN_AUX_MASK = 0#32`, handling both `O_CLOEXEC` set and clear; `stackNeed := 112`). -/
@[expose] def muslOpenRdonlySpec (pathPtr : BitVec 64) (dqFs dqPath : Dfrac)
    (entries : FsPath → Option FsEntry) (pathBytes content : List (BitVec 8)) : AbiSpec where
  stackNeed := 112
  pre := fun rb =>
    ⌜rb.x0 = pathPtr ∧
      rb.x1.truncate 32 &&& ~~~OPEN_AUX_MASK = 0#32 ∧
      0#8 ∉ pathBytes ∧
      pathBytes.length < PATH_MAX ∧
      ValidRelFilePath (cStringOfBytes pathBytes) ∧
      entries (normalizePath (cStringOfBytes pathBytes)) = some (.file content) ∧
      ancestorWalkErrno? { entries := entries } (cStringOfBytes pathBytes) = none⌝ ∗
    openatCap ∗
    fsEntries dqFs entries ∗
    ptsTo pathPtr dqPath (pathBytes ++ [0#8])
  post := fun rb rb' =>
    ∃ₛ fd : Nat,
      ⌜3 ≤ fd ∧
        fd < FsState.maxOpenFds ∧
        rb'.x0 = BitVec.ofNat 64 fd⌝ ∗
      fdOwn (BitVec.ofNat 64 fd) .full
        { path := cStringOfBytes pathBytes, accMode := .rdonly, append := false,
          cloexec := (rb.x1.truncate 32 &&& O_CLOEXEC_W32) != 0#32, offset := 0 } ∗
      stdioOpenTok ∗
      fsEntries dqFs entries ∗
      ptsTo pathPtr dqPath (pathBytes ++ [0#8])

/-- Contract for musl `open(pathPtr, flags, mode)` on a missing path without `O_CREAT`
(`flags &&& ~~~OPEN_AUX_MASK = 0#32`): updates `ErrnoOwn` and returns `-1#64` (`stackNeed := 112`). -/
@[expose] def muslOpenEnoentSpec (pathPtr : BitVec 64) (dqFs dqPath : Dfrac)
    (entries : FsPath → Option FsEntry) (pathBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 112
  pre := fun rb =>
    ⌜rb.x0 = pathPtr ∧
      rb.x1.truncate 32 &&& ~~~OPEN_AUX_MASK = 0#32 ∧
      0#8 ∉ pathBytes ∧
      pathBytes.length < PATH_MAX ∧
      ValidRelFilePath (cStringOfBytes pathBytes) ∧
      entries (normalizePath (cStringOfBytes pathBytes)) = none ∧
      ancestorWalkErrno? { entries := entries } (cStringOfBytes pathBytes) = none⌝ ∗
    openatCap ∗
    fsEntries dqFs entries ∗
    ptsTo pathPtr dqPath (pathBytes ++ [0#8]) ∗
    ErrnoOwn
  post := fun _ rb' =>
    ⌜rb'.x0 = -1#64⌝ ∗
    openatCap ∗
    fsEntries dqFs entries ∗
    ptsTo pathPtr dqPath (pathBytes ++ [0#8]) ∗
    ErrnoOwn

/-- Contract for musl `open(pathPtr, O_WRONLY | O_CREAT | O_TRUNC [| O_CLOEXEC], mode)` creating or
truncating a relative file (`mode &&& 0600 == 0600`; `stackNeed := 112`). -/
@[expose] def muslOpenWronlyCreatTruncSpec (pathPtr : BitVec 64) (dqPath : Dfrac)
    (entries : FsPath → Option FsEntry) (pathBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 112
  pre := fun rb =>
    ⌜rb.x0 = pathPtr ∧
      rb.x1.truncate 32 &&& ~~~OPEN_AUX_MASK = OPEN_WRONLY_CREAT_TRUNC_BASE ∧
      rb.x2.truncate 32 &&& O_CREAT_OWNER_RW_MASK = O_CREAT_OWNER_RW_MASK ∧
      0#8 ∉ pathBytes ∧
      pathBytes.length < PATH_MAX ∧
      ValidRelFilePath (cStringOfBytes pathBytes) ∧
      entries (normalizePath (cStringOfBytes pathBytes)) ≠ some .dir ∧
      ancestorWalkErrno? { entries := entries } (cStringOfBytes pathBytes) = none⌝ ∗
    openatCap ∗
    fsEntries .full entries ∗
    ptsTo pathPtr dqPath (pathBytes ++ [0#8])
  post := fun rb rb' =>
    ∃ₛ fd : Nat,
      ⌜3 ≤ fd ∧
        fd < FsState.maxOpenFds ∧
        rb'.x0 = BitVec.ofNat 64 fd⌝ ∗
      fdOwn (BitVec.ofNat 64 fd) .full
        { path := cStringOfBytes pathBytes, accMode := .wronly, append := false,
          cloexec := (rb.x1.truncate 32 &&& O_CLOEXEC_W32) != 0#32, offset := 0 } ∗
      stdioOpenTok ∗
      fsEntries .full
        (updateFsEntries entries (normalizePath (cStringOfBytes pathBytes)) (some (.file []))) ∗
      ptsTo pathPtr dqPath (pathBytes ++ [0#8])

/-! ## 5. Out-of-Line Atomics (`cas8_acq_rel`, `ldadd8_rel`, `ldadd8_relax`) -/

/-- Out-of-line `__aarch64_ldadd8_*` register preservation: preserves `x1..x14` and `x18`
(`x0`, `x15`, `x16`, `x17`, and `pstate` are modified; `x19..x29` and `sp` are covered by
`CalleeSavedPreserved`). -/
@[expose] def OutlineLdaddPreserved (rb rb' : MachineRegs) : Prop :=
  rb'.x1 = rb.x1 ∧ rb'.x2 = rb.x2 ∧ rb'.x3 = rb.x3 ∧ rb'.x4 = rb.x4 ∧
  rb'.x5 = rb.x5 ∧ rb'.x6 = rb.x6 ∧ rb'.x7 = rb.x7 ∧ rb'.x8 = rb.x8 ∧
  rb'.x9 = rb.x9 ∧ rb'.x10 = rb.x10 ∧ rb'.x11 = rb.x11 ∧ rb'.x12 = rb.x12 ∧
  rb'.x13 = rb.x13 ∧ rb'.x14 = rb.x14 ∧ rb'.x18 = rb.x18

theorem OutlineLdaddPreserved.of_fields {rb rb' : MachineRegs}
    (h1 : rb'.x1 = rb.x1 := by rfl) (h2 : rb'.x2 = rb.x2 := by rfl)
    (h3 : rb'.x3 = rb.x3 := by rfl) (h4 : rb'.x4 = rb.x4 := by rfl)
    (h5 : rb'.x5 = rb.x5 := by rfl) (h6 : rb'.x6 = rb.x6 := by rfl)
    (h7 : rb'.x7 = rb.x7 := by rfl) (h8 : rb'.x8 = rb.x8 := by rfl)
    (h9 : rb'.x9 = rb.x9 := by rfl) (h10 : rb'.x10 = rb.x10 := by rfl)
    (h11 : rb'.x11 = rb.x11 := by rfl) (h12 : rb'.x12 = rb.x12 := by rfl)
    (h13 : rb'.x13 = rb.x13 := by rfl) (h14 : rb'.x14 = rb.x14 := by rfl)
    (h18 : rb'.x18 = rb.x18 := by rfl) :
    OutlineLdaddPreserved rb rb' :=
  ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h18⟩

theorem OutlineLdaddPreserved.trans {rb0 rb1 rb2 : MachineRegs}
    (h01 : OutlineLdaddPreserved rb0 rb1) (h12 : OutlineLdaddPreserved rb1 rb2) :
    OutlineLdaddPreserved rb0 rb2 := by
  unfold OutlineLdaddPreserved at h01 h12 ⊢
  exact ⟨h12.1.trans h01.1,
         h12.2.1.trans h01.2.1,
         h12.2.2.1.trans h01.2.2.1,
         h12.2.2.2.1.trans h01.2.2.2.1,
         h12.2.2.2.2.1.trans h01.2.2.2.2.1,
         h12.2.2.2.2.2.1.trans h01.2.2.2.2.2.1,
         h12.2.2.2.2.2.2.1.trans h01.2.2.2.2.2.2.1,
         h12.2.2.2.2.2.2.2.1.trans h01.2.2.2.2.2.2.2.1,
         h12.2.2.2.2.2.2.2.2.1.trans h01.2.2.2.2.2.2.2.2.1,
         h12.2.2.2.2.2.2.2.2.2.1.trans h01.2.2.2.2.2.2.2.2.2.1,
         h12.2.2.2.2.2.2.2.2.2.2.1.trans h01.2.2.2.2.2.2.2.2.2.2.1,
         h12.2.2.2.2.2.2.2.2.2.2.2.1.trans h01.2.2.2.2.2.2.2.2.2.2.2.1,
         h12.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h01.2.2.2.2.2.2.2.2.2.2.2.2.1,
         h12.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h01.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         h12.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans h01.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Contract for `__aarch64_cas8_acq_rel(expected : x0, desired : x1, ptr : x2)`. -/
abbrev aarch64Cas8AcqRelSpec (lseAddr : BitVec 64) (dqLse : Dfrac)
    (lseFlag : BitVec 8) (old0 : BitVec 64) : AbiSpec :=
  VerifiedLibraries.RustStd.aarch64Cas8AcqSpec lseAddr dqLse lseFlag old0

/-- Contract for `__aarch64_ldadd8_{rel,relax}(val : x0, ptr : x1)`:
atomically adds `rb.x0` to `[rb.x1]`, returns `old0` in `x0`, and preserves `x1..x14, x18`. -/
@[expose] def aarch64Ldadd8Spec (lseAddr : BitVec 64) (dqLse : Dfrac)
    (lseFlag : BitVec 8) (old0 : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x1.toNat % 8 = 0⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU64 rb.x1 .full old0
  post := fun rb rb' =>
    ⌜rb'.x0 = old0 ∧ OutlineLdaddPreserved rb rb'⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU64 rb.x1 .full (old0 + rb.x0)

#derive_abi_frames aarch64Ldadd8Spec

/-! ## 6. UTF-8 Validation & `SystemTime` Pure Models and Contracts -/

/-- Pure `core::str::Utf8Error` payload (`valid_up_to : usize`, `error_len : Option<NonZero<u8>>`). -/
structure Utf8ErrorInfo where
  validUpTo : Nat
  errorLen  : Option Nat
  deriving DecidableEq, Repr

/-- True iff `b` is a valid UTF-8 continuation byte `0x80..0xBF`. -/
@[expose] def isUtf8Cont (b : BitVec 8) : Bool :=
  decide (0x80 ≤ b.toNat ∧ b.toNat ≤ 0xBF)

/-- Single-codepoint step of RFC 3629 / Rust `core::str::converts::run_utf8_validation`:
returns `Sum.inl width` (`1..4`) when `bs` begins with a valid UTF-8 scalar, or
`Sum.inr errorLen` (`none` on unexpected EOF, `some k` with `k ∈ {1, 2, 3}` on invalid byte). -/
@[expose] def utf8StepChar (bs : List (BitVec 8)) : Nat ⊕ Option Nat :=
  match bs with
  | [] => .inl 0
  | b0 :: rest =>
    let x0 := b0.toNat
    if x0 < 0x80 then
      .inl 1
    else if 0xC2 ≤ x0 ∧ x0 ≤ 0xDF then
      match rest with
      | [] => .inr none
      | b1 :: _ => if isUtf8Cont b1 then .inl 2 else .inr (some 1)
    else if x0 = 0xE0 then
      match rest with
      | [] => .inr none
      | b1 :: rest2 =>
        if 0xA0 ≤ b1.toNat ∧ b1.toNat ≤ 0xBF then
          match rest2 with
          | [] => .inr none
          | b2 :: _ => if isUtf8Cont b2 then .inl 3 else .inr (some 2)
        else
          .inr (some 1)
    else if (0xE1 ≤ x0 ∧ x0 ≤ 0xEC) ∨ (0xEE ≤ x0 ∧ x0 ≤ 0xEF) then
      match rest with
      | [] => .inr none
      | b1 :: rest2 =>
        if isUtf8Cont b1 then
          match rest2 with
          | [] => .inr none
          | b2 :: _ => if isUtf8Cont b2 then .inl 3 else .inr (some 2)
        else
          .inr (some 1)
    else if x0 = 0xED then
      match rest with
      | [] => .inr none
      | b1 :: rest2 =>
        if 0x80 ≤ b1.toNat ∧ b1.toNat ≤ 0x9F then
          match rest2 with
          | [] => .inr none
          | b2 :: _ => if isUtf8Cont b2 then .inl 3 else .inr (some 2)
        else
          .inr (some 1)
    else if x0 = 0xF0 then
      match rest with
      | [] => .inr none
      | b1 :: rest2 =>
        if 0x90 ≤ b1.toNat ∧ b1.toNat ≤ 0xBF then
          match rest2 with
          | [] => .inr none
          | b2 :: rest3 =>
            if isUtf8Cont b2 then
              match rest3 with
              | [] => .inr none
              | b3 :: _ => if isUtf8Cont b3 then .inl 4 else .inr (some 3)
            else
              .inr (some 2)
        else
          .inr (some 1)
    else if 0xF1 ≤ x0 ∧ x0 ≤ 0xF3 then
      match rest with
      | [] => .inr none
      | b1 :: rest2 =>
        if isUtf8Cont b1 then
          match rest2 with
          | [] => .inr none
          | b2 :: rest3 =>
            if isUtf8Cont b2 then
              match rest3 with
              | [] => .inr none
              | b3 :: _ => if isUtf8Cont b3 then .inl 4 else .inr (some 3)
            else
              .inr (some 2)
        else
          .inr (some 1)
    else if x0 = 0xF4 then
      match rest with
      | [] => .inr none
      | b1 :: rest2 =>
        if 0x80 ≤ b1.toNat ∧ b1.toNat ≤ 0x8F then
          match rest2 with
          | [] => .inr none
          | b2 :: rest3 =>
            if isUtf8Cont b2 then
              match rest3 with
              | [] => .inr none
              | b3 :: _ => if isUtf8Cont b3 then .inl 4 else .inr (some 3)
            else
              .inr (some 2)
        else
          .inr (some 1)
    else
      .inr (some 1)

/-- Pure specification of `core::str::converts::from_utf8(bs)`: returns `none` iff `bs` is valid
UTF-8, or `some { validUpTo, errorLen }` at the first invalid byte sequence. -/
@[expose] def utf8ValidateAux : Nat → List (BitVec 8) → Option Utf8ErrorInfo
  | _, [] => none
  | idx, b :: rest =>
    match utf8StepChar (b :: rest) with
    | .inl 1 => utf8ValidateAux (idx + 1) rest
    | .inl 2 => utf8ValidateAux (idx + 2) (rest.drop 1)
    | .inl 3 => utf8ValidateAux (idx + 3) (rest.drop 2)
    | .inl 4 => utf8ValidateAux (idx + 4) (rest.drop 3)
    | .inl _ => none
    | .inr errLen => some { validUpTo := idx, errorLen := errLen }
termination_by _ bs => bs.length

/-- Top-level pure `from_utf8` validator (`none` = `Ok(&str)`, `some err` = `Err(err)`). -/
@[expose] def utf8Validate (bs : List (BitVec 8)) : Option Utf8ErrorInfo :=
  utf8ValidateAux 0 bs

/-- Exact 24-byte `sret` representation of `Result<&str, Utf8Error>` written by `from_utf8` at
`sretPtr`. -/
@[expose] def FromUtf8ResultOwn (sretPtr slicePtr : BitVec 64) (sliceLen : Nat) :
    Option Utf8ErrorInfo → SepProp
  | none =>
    ptsToU64 sretPtr .full 0#64 ∗
    ptsToU64 (sretPtr + 8#64) .full slicePtr ∗
    ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 sliceLen)
  | some { validUpTo := idx, errorLen := none } =>
    ∃ₛ junk17 : BitVec 8,
      ptsToU64 sretPtr .full 1#64 ∗
      ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 idx) ∗
      ptsToU8 (sretPtr + 16#64) .full 0#8 ∗
      ptsToU8 (sretPtr + 17#64) .full junk17 ∗
      ptsToUninit (sretPtr + 18#64) 6
  | some { validUpTo := idx, errorLen := some k } =>
    ptsToU64 sretPtr .full 1#64 ∗
    ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 idx) ∗
    ptsToU8 (sretPtr + 16#64) .full 1#8 ∗
    ptsToU8 (sretPtr + 17#64) .full (BitVec.ofNat 8 k) ∗
    ptsToUninit (sretPtr + 18#64) 6

/-- Contract for `core::str::converts::from_utf8(slicePtr, sliceLen)` (`sret` in `rb.x8`,
`stackNeed := 0`). -/
@[expose] def fromUtf8Spec (slicePtr sretPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = slicePtr ∧
      rb.x1 = BitVec.ofNat 64 bs.length ∧
      rb.x8 = sretPtr ∧
      slicePtr ≠ 0#64 ∧
      slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧
      sretPtr ≠ 0#64 ∧
      sretPtr.toNat % 8 = 0 ∧
      sretPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
    ptsTo slicePtr dq bs ∗
    ptsToUninit sretPtr 24
  post := fun _ _ =>
    ptsTo slicePtr dq bs ∗
    FromUtf8ResultOwn sretPtr slicePtr bs.length (utf8Validate bs)

#derive_abi_frames fromUtf8Spec

/-- Rust `Timespec` / `SystemTime` value `(tv_sec : i64, tv_nsec : u32)` (`tv_nsec < 1_000_000_000`). -/
structure TimespecVal where
  sec  : BitVec 64
  nsec : BitVec 32
  deriving DecidableEq, Repr

/-- Well-formedness of a Rust `Timespec`: `nsec < 1_000_000_000`. -/
@[expose] def TimespecVal.WellFormed (t : TimespecVal) : Prop :=
  t.nsec.toNat < 1000000000

/-- Signed nanosecond-precise ordering `t2 ≤ t1` on `TimespecVal`. -/
@[expose] def TimespecVal.Ge (t1 t2 : TimespecVal) : Prop :=
  t2.sec.toInt < t1.sec.toInt ∨ (t1.sec = t2.sec ∧ t2.nsec.toNat ≤ t1.nsec.toNat)

/-- Exact non-negative difference `t1 - t2` as `(secs : u64, nanos : u32)` when `t1.Ge t2`. -/
@[expose] def subTimespecDiff (t1 t2 : TimespecVal) : BitVec 64 × BitVec 32 :=
  if t2.nsec.toNat ≤ t1.nsec.toNat then
    (BitVec.ofNat 64 (t1.sec.toInt - t2.sec.toInt).toNat,
     BitVec.ofNat 32 (t1.nsec.toNat - t2.nsec.toNat))
  else
    (BitVec.ofNat 64 (t1.sec.toInt - t2.sec.toInt - 1).toNat,
     BitVec.ofNat 32 (t1.nsec.toNat + 1000000000 - t2.nsec.toNat))

/-- Pure `Timespec::sub_timespec(t1, t2)` returning `Sum.inl (secs, nanos)` (`Ok`) when `t1 ≥ t2`,
or `Sum.inr (secs, nanos)` (`Err`) when `t1 < t2`. -/
@[expose] def subTimespecPure (t1 t2 : TimespecVal) :
    (BitVec 64 × BitVec 32) ⊕ (BitVec 64 × BitVec 32) :=
  if t2.sec.toInt < t1.sec.toInt ∨ (t1.sec = t2.sec ∧ t2.nsec.toNat ≤ t1.nsec.toNat) then
    .inl (subTimespecDiff t1 t2)
  else
    .inr (subTimespecDiff t2 t1)

/-- 12-byte active fields `[tv_sec : i64 (+0), tv_nsec : u32 (+8)]` of an in-memory `SystemTime`. -/
@[expose] def TimespecMemOwn (ptr : BitVec 64) (dq : Dfrac) (t : TimespecVal) : SepProp :=
  ptsToU64 ptr dq t.sec ∗
  ptsToU32 (ptr + 8#64) dq t.nsec

/-- 24-byte `sret` representation of `Result<Duration, Duration>` / `Result<Duration, SystemTimeError>`:
`+0: tag (0 = Ok, 1 = Err)`, `+8: secs`, `+16: subsec_nanos`, `+20..+24: uninit 4`. -/
@[expose] def DurationResultOwn (sretPtr : BitVec 64) :
    ((BitVec 64 × BitVec 32) ⊕ (BitVec 64 × BitVec 32)) → SepProp
  | .inl (secs, nanos) =>
    ptsToU64 sretPtr .full 0#64 ∗
    ptsToU64 (sretPtr + 8#64) .full secs ∗
    ptsToU32 (sretPtr + 16#64) .full nanos ∗
    ptsToUninit (sretPtr + 20#64) 4
  | .inr (secs, nanos) =>
    ptsToU64 sretPtr .full 1#64 ∗
    ptsToU64 (sretPtr + 8#64) .full secs ∗
    ptsToU32 (sretPtr + 16#64) .full nanos ∗
    ptsToUninit (sretPtr + 20#64) 4

/-- Non-negative (`self ≥ other`) contract for `Timespec::sub_timespec(sretPtr, selfPtr, otherPtr)`
(`stackNeed := 64`, requires no `.rodata.cst16` constant). -/
@[expose] def subTimespecOkSpec (sretPtr selfPtr otherPtr : BitVec 64)
    (dqSelf dqOther : Dfrac) (tSelf tOther : TimespecVal) : AbiSpec where
  stackNeed := 64
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧
      rb.x1 = selfPtr ∧
      rb.x2 = otherPtr ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 12 ≤ 2 ^ 64 ∧
      otherPtr ≠ 0#64 ∧ otherPtr.toNat % 8 = 0 ∧ otherPtr.toNat + 12 ≤ 2 ^ 64 ∧
      tSelf.WellFormed ∧
      tOther.WellFormed ∧
      tSelf.Ge tOther ∧
      tSelf.sec.toInt - tOther.sec.toInt < (2 ^ 64 - 1 : Int)⌝ ∗
    TimespecMemOwn selfPtr dqSelf tSelf ∗
    TimespecMemOwn otherPtr dqOther tOther ∗
    ptsToUninit sretPtr 24
  post := fun _ _ =>
    TimespecMemOwn selfPtr dqSelf tSelf ∗
    TimespecMemOwn otherPtr dqOther tOther ∗
    DurationResultOwn sretPtr (.inl (subTimespecDiff tSelf tOther))

/-- Full (`Ok` + `Err`) contract for `Timespec::sub_timespec(sretPtr, selfPtr, otherPtr)`
(`stackNeed := 128`, covering the 1-deep swapped self-call on `self < other`). -/
@[expose] def subTimespecSpec (sretPtr selfPtr otherPtr : BitVec 64)
    (dqSelf dqOther : Dfrac) (tSelf tOther : TimespecVal) : AbiSpec where
  stackNeed := 128
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧
      rb.x1 = selfPtr ∧
      rb.x2 = otherPtr ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 12 ≤ 2 ^ 64 ∧
      otherPtr ≠ 0#64 ∧ otherPtr.toNat % 8 = 0 ∧ otherPtr.toNat + 12 ≤ 2 ^ 64 ∧
      tSelf.WellFormed ∧
      tOther.WellFormed ∧
      Int.natAbs (tSelf.sec.toInt - tOther.sec.toInt) < 2 ^ 64 - 1⌝ ∗
    TimespecMemOwn selfPtr dqSelf tSelf ∗
    TimespecMemOwn otherPtr dqOther tOther ∗
    ptsToUninit sretPtr 24
  post := fun _ _ =>
    TimespecMemOwn selfPtr dqSelf tSelf ∗
    TimespecMemOwn otherPtr dqOther tOther ∗
    DurationResultOwn sretPtr (subTimespecPure tSelf tOther)

/-- Non-negative (`self ≥ earlier`) contract for `SystemTime::duration_since(&self, earlier)`
(`rb.x0 = selfPtr`, `rb.x1 = earlier.sec`, `rb.x2.truncate 32 = earlier.nsec`, `rb.x8 = sretPtr`,
`stackNeed := 144`). -/
@[expose] def durationSinceOkSpec (selfPtr sretPtr : BitVec 64) (dqSelf : Dfrac)
    (tSelf tEarlier : TimespecVal) : AbiSpec where
  stackNeed := 144
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧
      rb.x1 = tEarlier.sec ∧
      rb.x2.truncate 32 = tEarlier.nsec ∧
      rb.x8 = sretPtr ∧
      selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 12 ≤ 2 ^ 64 ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      tSelf.WellFormed ∧
      tEarlier.WellFormed ∧
      tSelf.Ge tEarlier ∧
      tSelf.sec.toInt - tEarlier.sec.toInt < (2 ^ 64 - 1 : Int)⌝ ∗
    TimespecMemOwn selfPtr dqSelf tSelf ∗
    ptsToUninit sretPtr 24
  post := fun _ _ =>
    TimespecMemOwn selfPtr dqSelf tSelf ∗
    DurationResultOwn sretPtr (.inl (subTimespecDiff tSelf tEarlier))

#derive_abi_frames durationSinceOkSpec

/-- Full (`Ok` + `Err`) contract for `SystemTime::duration_since(&self, earlier)`
(`stackNeed := 208`). -/
@[expose] def durationSinceSpec (selfPtr sretPtr : BitVec 64) (dqSelf : Dfrac)
    (tSelf tEarlier : TimespecVal) : AbiSpec where
  stackNeed := 208
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧
      rb.x1 = tEarlier.sec ∧
      rb.x2.truncate 32 = tEarlier.nsec ∧
      rb.x8 = sretPtr ∧
      selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 12 ≤ 2 ^ 64 ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      tSelf.WellFormed ∧
      tEarlier.WellFormed ∧
      Int.natAbs (tSelf.sec.toInt - tEarlier.sec.toInt) < 2 ^ 64 - 1⌝ ∗
    TimespecMemOwn selfPtr dqSelf tSelf ∗
    ptsToUninit sretPtr 24
  post := fun _ _ =>
    TimespecMemOwn selfPtr dqSelf tSelf ∗
    DurationResultOwn sretPtr (subTimespecPure tSelf tEarlier)

/-- Pure `<SystemTime as Add<Duration>>::add(t, durSecs, durNanos)` when the resulting `tv_sec`
fits in signed `i64`. -/
@[expose] def systemTimeAddPure (t : TimespecVal) (durSecs : BitVec 64)
    (durNanos : BitVec 32) : TimespecVal :=
  let sumNanos := t.nsec.toNat + durNanos.toNat
  if sumNanos < 1000000000 then
    { sec := t.sec + durSecs, nsec := BitVec.ofNat 32 sumNanos }
  else
    { sec := t.sec + durSecs + 1#64, nsec := BitVec.ofNat 32 (sumNanos - 1000000000) }

/-- Non-overflow contract for `<SystemTime as Add<Duration>>::add(self, dur)` passed by value in
`(x0 = self.sec, w1 = self.nsec, x2 = dur.secs, w3 = dur.subsec_nanos)` (`stackNeed := 0`). -/
@[expose] def systemTimeAddSpec (t : TimespecVal) (durSecs : BitVec 64)
    (durNanos : BitVec 32) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    let carry : Int := if t.nsec.toNat + durNanos.toNat < 1000000000 then 0 else 1
    ⌜rb.x0 = t.sec ∧
      rb.x1.truncate 32 = t.nsec ∧
      rb.x2 = durSecs ∧
      rb.x3.truncate 32 = durNanos ∧
      t.WellFormed ∧
      durNanos.toNat < 1000000000 ∧
      durSecs.toNat < 2 ^ 63 ∧
      t.sec.toInt + (durSecs.toNat : Int) + carry < 2 ^ 63⌝
  post := fun _ rb' =>
    let out := systemTimeAddPure t durSecs durNanos
    ⌜rb'.x0 = out.sec ∧ rb'.x1.truncate 32 = out.nsec⌝

#derive_abi_frames systemTimeAddSpec

/-! ## 7. `SIGABRT` Abort & Rust Panic Entry Contracts -/

/-- `onExit` permits `SIGABRT` (`signal = some 6`, `exitCode = 134#64`) given current streams and VFS. -/
@[expose] def AbortAllowsSigabrt (onExit : ProcessOutcome → Prop)
    (outBytes errBytes : List (BitVec 8)) (entries : FsPath → Option FsEntry) : Prop :=
  ∀ fs : FsState, fs.entries = entries →
    onExit { exitCode := 134#64, signal := some 6, stdout := outBytes, stderr := errBytes, fs := fs }

/-- Divergent `AbiSpec` (`post := False`) for `assert_failed_inner(kind : x0, ...)` (and its
`assert_failed<T, U>` callers) when the 3-variant `AssertKind` discriminant satisfies
`(rb.x0.truncate 8).toNat < 3`. -/
@[expose] def assertFailedInnerSpec (stackNeed : Nat) (P : SepProp) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb => ⌜(rb.x0.truncate 8).toNat < 3⌝ ∗ P
  post := fun _ _ => ⌜False⌝

/-- Divergent `AbiSpec` (`post := False`) for `rust_begin_unwind(infoPtr : x0)` reading the
`PanicInfo` header (`+0..+18`) at `infoPtr` and its 16-byte `fmt::Arguments` payload at `argsPtr`
(`word64OfBytesLE infoBytes 0 = argsPtr`). -/
@[expose] def rustBeginUnwindSpec (hookStack : Nat) (infoPtr argsPtr : BitVec 64)
    (dqInfo dqArgs : Dfrac) (infoBytes argsBytes : List (BitVec 8)) (P : SepProp) : AbiSpec where
  stackNeed := 128 + hookStack
  pre := fun rb =>
    ⌜rb.x0 = infoPtr ∧
      infoPtr ≠ 0#64 ∧
      infoPtr.toNat % 8 = 0 ∧
      infoPtr.toNat + infoBytes.length ≤ 2 ^ 64 ∧
      18 ≤ infoBytes.length ∧
      word64OfBytesLE infoBytes 0 = argsPtr ∧
      argsPtr ≠ 0#64 ∧
      argsPtr.toNat % 8 = 0 ∧
      argsPtr.toNat + 16 ≤ 2 ^ 64 ∧
      argsBytes.length = 16⌝ ∗
    ptsTo infoPtr dqInfo infoBytes ∗
    ptsTo argsPtr dqArgs argsBytes ∗
    P
  post := fun _ _ => ⌜False⌝

end LibsignalBinary.Proofs.Runtime.Defs

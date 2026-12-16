/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Leaves.Memmove
public import VerifiedLibraries.RustStd.Proofs.Builtins.Swp4Rel
public import VerifiedLibraries.RustStd.Proofs.Builtins.Cas4Acq
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms

/-!
# Sync Primitives & Drop Glues (`VerifiedLibraries.RustStd.Proofs.Sync.DropsAndContended`)

Placement-generic `AtomSep` specifications for 8 `std::sync`, `std::thread::ThreadId`, and
`core::ptr::drop_in_place` atoms:
1. `drop_glue<ReentrantLockGuard<RefCell<LineWriter<StdoutRaw>>>>`
2. `drop_glue<MutexGuard<Vec<u8>>>`
3. `drop_glue<BufWriter::flush_buf::BufGuard>`
4. `drop_glue<std::io::Error>` (parametric non-custom and custom paths)
5. `drop_glue<Result<SocketAddr, std::io::Error>>`
6. `ThreadId::new::exhausted` (cold diverging panic path)
7. `Mutex::lock_contended` (uncontended retry path)
8. `RwLock::wake_writer_or_readers` (no-waiter fast return)
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.MuslRust

/-! ## Atom Aliases & Private Helpers -/

public abbrev reentrantDropAtom : CodeAtom :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtNtCsiKaSbYLw9fL_3std4sync14reentrant_lock18ReentrantLockGuardINtNtB4_4cell7RefCellINtNtNtNtBH_2io8buffered10linewriter10LineWriterNtNtB26_5stdio9StdoutRawEEEEBHAtom

public abbrev mutexGuardDropAtom : CodeAtom :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtNtNtCsiKaSbYLw9fL_3std4sync6poison5mutex10MutexGuardINtNtCshlmZ2E5RoO1_5alloc3vec3VechEEEBJAtom

public abbrev bufGuardDropAtom : CodeAtom :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtBH_9BufWriterpE9flush_buf8BufGuardEBNAtom

public abbrev ioErrorDropAtom : CodeAtom :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtB4_2io5error5ErrorECsiKaSbYLw9fL_3stdAtom

public abbrev resSockAddrDropAtom : CodeAtom :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtB4_6result6ResultNtNtNtNtNtCsiKaSbYLw9fL_3std2os4unix3net4addr10SocketAddrNtNtNtB4_2io5error5ErrorEEB16Atom

public abbrev threadIdExhaustedAtom : CodeAtom :=
  rNvNvMNtNtCsiKaSbYLw9fL_3std6thread2idNtB4_8ThreadId3new9exhaustedAtom

public abbrev mutexLockContendedAtom : CodeAtom :=
  rNvMNtNtNtNtCsiKaSbYLw9fL_3std3sys4sync5mutex5futexNtB2_5Mutex14lock_contendedAtom

public abbrev rwLockWakeAtom : CodeAtom :=
  rNvMNtNtNtNtCsiKaSbYLw9fL_3std3sys4sync6rwlock5futexNtB2_6RwLock22wake_writer_or_readersAtom

private theorem ctx_dup_sym_got_sync {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (sym : String) (hgot : ctx ⊢ GotSlotFrozen pl (.sym sym false)) :
    ctx ⊢ ctx ∗ ptsToU64 (pl.gotSlot (.sym sym false)) .discarded (pl.symAddr sym) := by
  refine Entails.trans (by sep_perm : ctx ⊢ ctx ∗ ctx) (sepConj_mono Entails.rfl (Entails.trans hgot ?_))
  unfold GotSlotFrozen
  have heq : Arm64.Obj.bytesLE 8 (pl.targetBase (.sym sym false)) = leBytes64 (pl.symAddr sym) := by
    simp only [LinkPlacement.targetBase]
    generalize pl.symAddr sym = v
    simp only [Arm64.Obj.bytesLE, leBytes64]
    congr 1 <;> bv_omega
  rw [heq]; exact Entails.rfl

public abbrev syncGlobalPanicCountSym : String :=
  "_RNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNT"

public abbrev syncCustomOwnerDropSym : String :=
  "_RNvXsd_NtNtCs2kXltWtc1W_4core2io5errorNtB5_11CustomOwnerNtNtNtB9_3ops4drop4Drop4drop"

/-! ## 1. `drop_glue<ReentrantLockGuard<...>>` -/

public section

@[expose] def reentrantDropCode (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded reentrantDropAtom pl

instance instSepPersistentReentrantDropCode (pl : LinkPlacement) :
    SepPersistent (reentrantDropCode pl) := by
  unfold reentrantDropCode; infer_instance

@[expose] def reentrantDropPlacementOk (pl : LinkPlacement) : Prop :=
  pl.symAddr "_RINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtNtCsiKaSbYLw9fL_3std4sync14reentrant_lock18ReentrantLockGuardINtNtB4_4cell7RefCellINtNtNtNtBH_2io8buffered10linewriter10LineWriterNtNtB26_5stdio9StdoutRawEEEEBH_" =
    pl.atomAddr reentrantDropAtom.id ∧
  pl.veneerAt reentrantDropAtom.id 0x2c = none

/-- Uncontended `drop_glue<ReentrantLockGuard<...>>(lockPtr)`:
    - if `count > 1`, decrements `[lockPtr + 12]` and preserves `[lockPtr]` and `[lockPtr + 8]`;
    - if `count = 1` (and lock state `state ≠ 2`), zeroes `[lockPtr]`, stores `0` to `[lockPtr + 12]`,
      and releases `[lockPtr + 8]` via `__aarch64_swp4_rel(0, lockPtr + 8)`. -/
@[expose] def reentrantLockGuardDropSpec (lseAddr lockPtr : BitVec 64) (dqLse : Dfrac)
    (lseFlag : BitVec 8) (owner : BitVec 64) (state count : BitVec 32) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜rb.x0 = lockPtr ∧ (lockPtr + 8#64).toNat % 4 = 0 ∧ count ≠ 0#32 ∧ state ≠ 2#32⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU64 lockPtr .full owner ∗
    ptsToU32 (lockPtr + 8#64) .full state ∗
    ptsToU32 (lockPtr + 12#64) .full count
  post := fun _ _ =>
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU64 lockPtr .full (if count == 1#32 then 0#64 else owner) ∗
    ptsToU32 (lockPtr + 8#64) .full (if count == 1#32 then 0#32 else state) ∗
    ptsToU32 (lockPtr + 12#64) .full (count - 1#32)

#derive_abi_frames reentrantLockGuardDropSpec

@[fn_spec "_RINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtNtCsiKaSbYLw9fL_3std4sync14reentrant_lock18ReentrantLockGuardINtNtB4_4cell7RefCellINtNtNtNtBH_2io8buffered10linewriter10LineWriterNtNtB26_5stdio9StdoutRawEEEEBH_"]
theorem reentrant_lock_guard_drop_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (lockPtr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (owner : BitVec 64) (state count : BitVec 32)
    (hpl : reentrantDropPlacementOk pl)
    (hcode : ctx ⊢ reentrantDropCode pl)
    (hswp : AbiCallOk onExit (pl.symAddr "__aarch64_swp4_rel") ctx
      (aarch64Swp4RelSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag state)) :
    AbiCallOk onExit
      (pl.symAddr "_RINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtNtCsiKaSbYLw9fL_3std4sync14reentrant_lock18ReentrantLockGuardINtNtB4_4cell7RefCellINtNtNtNtBH_2io8buffered10linewriter10LineWriterNtNtB26_5stdio9StdoutRawEEEEBH_")
      ctx (reentrantLockGuardDropSpec (pl.symAddr "__aarch64_have_lse_atomics") lockPtr dqLse lseFlag owner state count) := by
  obtain ⟨hsym, hven2c⟩ := hpl
  unfold reentrantDropCode at hcode
  rw [hsym]
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [reentrantLockGuardDropSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = lockPtr ∧ (lockPtr + 8#64).toNat % 4 = 0 ∧ count ≠ 0#32 ∧ state ≠ 2#32⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 32 ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        ptsToU64 lockPtr .full owner ∗
        ptsToU32 (lockPtr + 8#64) .full state ∗
        ptsToU32 (lockPtr + 12#64) .full count))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hal8, hcnz, hstne2⟩ => ?_)
  rw [← hx0]
  sym_stack_alloc 32
  sym_steps
  sym_branch hbr
  · -- `count - 1 ≠ 0` (`count ≠ 1`): immediate epilogue
    have hcne1 : (count == 1#32) = false := by
      have hne : count ≠ 1#32 := by simpa [bne_iff_ne] using hbr
      exact beq_false_of_ne hne
    rw [hcne1]; simp only [Bool.false_eq_true, ↓reduceIte]
    sym_steps
    sym_stack_free
    sym_ret!
  · -- `count - 1 = 0` (`count = 1`): clear owner, call `__aarch64_swp4_rel(0, lockPtr + 8)`
    have hceq1 : count = 1#32 := by simpa [bne_iff_ne] using hbr
    have hcbeq : (count == 1#32) = true := by rw [hceq1]; rfl
    rw [hcbeq]; simp only [↓reduceIte]
    sym_steps
    have hal8' : (rb0.x0 + 8#64).toNat % 4 = 0 := by rw [hx0]; exact hal8
    sym_call (hswp)
    simp only [← pure_sepConj_pure]
    apply Reaches.assert_pure (φ := rb_ret.x0 = state.zeroExtend 64) (by sep_frame)
    intro hret0
    rw [hret0]
    sym_steps
    sym_branch hst2
    · -- `state = 2` contradicts `hstne2`
      exfalso; apply hstne2
      exact beq_iff_eq.mp hst2
    · -- `state ≠ 2`: epilogue
      sym_steps
      sym_stack_free
      sym_ret!

/-! ## 2. `drop_glue<MutexGuard<Vec<u8>>>` -/

@[expose] def mutexGuardDropCode (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded mutexGuardDropAtom pl ∗
  GotSlotFrozen pl (.sym syncGlobalPanicCountSym false)

instance instSepPersistentMutexGuardDropCode (pl : LinkPlacement) :
    SepPersistent (mutexGuardDropCode pl) := by
  unfold mutexGuardDropCode; infer_instance

@[expose] def mutexGuardDropPlacementOk (pl : LinkPlacement) : Prop :=
  pl.symAddr "_RINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtNtNtCsiKaSbYLw9fL_3std4sync6poison5mutex10MutexGuardINtNtCshlmZ2E5RoO1_5alloc3vec3VechEEEBJ_" =
    pl.atomAddr mutexGuardDropAtom.id ∧
  pl.veneerAt mutexGuardDropAtom.id 0x30 = none

/-- Uncontended non-panicking `drop_glue<MutexGuard<Vec<u8>>>(mutexPtr, panickingFlag)`:
    when `GLOBAL_PANIC_COUNT & 0x7fff_ffff_ffff_ffff = 0` (or `panickingFlag & 1 = 1`) and
    `state ≠ 2`, releases `[mutexPtr]` to `0` via `__aarch64_swp4_rel(0, mutexPtr)`. -/
@[expose] def mutexGuardDropSpec (lseAddr panicCountAddr mutexPtr : BitVec 64)
    (dqLse dqPanic : Dfrac) (lseFlag : BitVec 8) (panicCount : BitVec 64)
    (state : BitVec 32) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜rb.x0 = mutexPtr ∧ mutexPtr.toNat % 4 = 0 ∧ state ≠ 2#32 ∧
      (rb.x1.getLsbD 0 = true ∨ (panicCount &&& 0x7fffffffffffffff#64) = 0#64)⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU64 panicCountAddr dqPanic panicCount ∗
    ptsToU32 mutexPtr .full state
  post := fun _ _ =>
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU64 panicCountAddr dqPanic panicCount ∗
    ptsToU32 mutexPtr .full 0#32

#derive_abi_frames mutexGuardDropSpec

@[fn_spec "_RINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtNtNtCsiKaSbYLw9fL_3std4sync6poison5mutex10MutexGuardINtNtCshlmZ2E5RoO1_5alloc3vec3VechEEEBJ_"]
theorem mutex_guard_drop_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (mutexPtr : BitVec 64) (dqLse dqPanic : Dfrac) (lseFlag : BitVec 8)
    (panicCount : BitVec 64) (state : BitVec 32)
    (hpl : mutexGuardDropPlacementOk pl)
    (hcode : ctx ⊢ mutexGuardDropCode pl)
    (hswp : AbiCallOk onExit (pl.symAddr "__aarch64_swp4_rel") ctx
      (aarch64Swp4RelSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag state)) :
    AbiCallOk onExit
      (pl.symAddr "_RINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtNtNtCsiKaSbYLw9fL_3std4sync6poison5mutex10MutexGuardINtNtCshlmZ2E5RoO1_5alloc3vec3VechEEEBJ_")
      ctx (mutexGuardDropSpec (pl.symAddr "__aarch64_have_lse_atomics")
            (pl.symAddr syncGlobalPanicCountSym) mutexPtr dqLse dqPanic lseFlag panicCount state) := by
  obtain ⟨hsym, hven30⟩ := hpl
  unfold mutexGuardDropCode at hcode
  have hatom : ctx ⊢ CodeAtomLoaded mutexGuardDropAtom pl :=
    Entails.trans hcode (sepConj_elim_left _ _)
  have hgot : ctx ⊢ GotSlotFrozen pl (.sym syncGlobalPanicCountSym false) :=
    Entails.trans hcode (sepConj_elim_right _ _)
  have hgot_pts := ctx_dup_sym_got_sync syncGlobalPanicCountSym hgot
  rw [hsym]
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [mutexGuardDropSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = mutexPtr ∧ mutexPtr.toNat % 4 = 0 ∧ state ≠ 2#32 ∧
        (rb0.x1.getLsbD 0 = true ∨ (panicCount &&& 0x7fffffffffffffff#64) = 0#64)⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 32 ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        ptsToU64 (pl.symAddr syncGlobalPanicCountSym) dqPanic panicCount ∗
        ptsToU32 mutexPtr .full state))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hal, hstne2, hpan⟩ => ?_)
  have hal' : rb0.x0.toNat % 4 = 0 := by rw [hx0]; exact hal
  rw [← hx0]
  refine Reaches.mono_pre (Entails.trans (sepConj_mono hgot_pts Entails.rfl) (by sep_perm)) ?_
  have hcode' : ctx ∗ ptsToU64 (pl.gotSlot (.sym syncGlobalPanicCountSym false)) .discarded
      (pl.symAddr syncGlobalPanicCountSym) ⊢ CodeAtomLoaded mutexGuardDropAtom pl :=
    Entails.trans (sepConj_elim_left _ _) hatom
  sym_stack_alloc 32
  sym_steps
  sym_branch htb
  · -- `w1 & 1 = 1`: skip panic check, directly unlock
    sym_steps
    sym_call (hswp)
    simp only [← pure_sepConj_pure]
    apply Reaches.assert_pure (φ := rb_ret.x0 = state.zeroExtend 64) (by sep_frame)
    intro hret0
    rw [hret0]
    sym_steps
    sym_branch hst2
    · exfalso; apply hstne2; exact beq_iff_eq.mp hst2
    · sym_steps
      sym_stack_free
      sym_ret!
  · -- `w1 & 1 = 0`: load `GLOBAL_PANIC_COUNT`, check low 63 bits = 0
    have hpc0 : (panicCount &&& 0x7fffffffffffffff#64) = 0#64 := by
      rcases hpan with h1 | h0
      · exfalso
        have : rb0.x1.getLsbD 0 = false := by
          simpa [BitVec.truncate, BitVec.getLsbD_setWidth] using htb
        rw [h1] at this; exact Bool.noConfusion this
      · exact h0
    sym_steps
    sym_branch hne0
    · exfalso
      rw [hpc0] at hne0
      exact Bool.noConfusion hne0
    · sym_steps
      sym_call (hswp)
      simp only [← pure_sepConj_pure]
      apply Reaches.assert_pure (φ := rb_ret.x0 = state.zeroExtend 64) (by sep_frame)
      intro hret0
      rw [hret0]
      sym_steps
      sym_branch hst2
      · exfalso; apply hstne2; exact beq_iff_eq.mp hst2
      · sym_steps
        sym_stack_free
        sym_ret!

/-! ## 3. `drop_glue<BufWriter::flush_buf::BufGuard>` -/

@[expose] def bufGuardDropCode (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded bufGuardDropAtom pl

instance instSepPersistentBufGuardDropCode (pl : LinkPlacement) :
    SepPersistent (bufGuardDropCode pl) := by
  unfold bufGuardDropCode; infer_instance

@[expose] def bufGuardDropPlacementOk (pl : LinkPlacement) : Prop :=
  pl.symAddr "_RINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtBH_9BufWriterpE9flush_buf8BufGuardEBN_" =
    pl.atomAddr bufGuardDropAtom.id ∧
  pl.veneerAt bufGuardDropAtom.id 0x2c = none

/-- `drop_glue<BufGuard>(vecPtr, written)`:
    - if `written = 0`, no-op;
    - if `0 < written ≤ bufBs.length` (with `bufBs.length < 2 ^ 63`), shifts
      `bufBs[written .. bufBs.length)` to offset `0` via `memmove` and updates `[vecPtr + 16]`
      to `bufBs.length - written`. -/
@[expose] def bufGuardDropSpec (vecPtr bufPtr : BitVec 64) (bufBs : List (BitVec 8))
    (written : Nat) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜rb.x0 = vecPtr ∧ rb.x1 = BitVec.ofNat 64 written ∧
      written ≤ bufBs.length ∧ bufBs.length < 2 ^ 63 ∧
      bufPtr.toNat + bufBs.length ≤ 2 ^ 64⌝ ∗
    ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
    ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bufBs.length) ∗
    ptsTo bufPtr .full bufBs
  post := fun _ _ =>
    ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
    ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 (bufBs.length - written)) ∗
    ptsTo bufPtr .full
      (if written = 0 then bufBs
       else AtomSep.Pure.writeSlice bufBs 0
              (AtomSep.Pure.readSlice bufBs written (bufBs.length - written)))

#derive_abi_frames bufGuardDropSpec

@[fn_spec "_RINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtBH_9BufWriterpE9flush_buf8BufGuardEBN_"]
theorem buf_guard_drop_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (vecPtr bufPtr : BitVec 64) (bufBs : List (BitVec 8)) (written : Nat)
    (hpl : bufGuardDropPlacementOk pl)
    (hcode : ctx ⊢ bufGuardDropCode pl)
    (hmemmove : 0 < written →
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec bufPtr bufBs 0 written)) :
    AbiCallOk onExit
      (pl.symAddr "_RINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtBH_9BufWriterpE9flush_buf8BufGuardEBN_")
      ctx (bufGuardDropSpec vecPtr bufPtr bufBs written) := by
  obtain ⟨hsym, hven2c⟩ := hpl
  unfold bufGuardDropCode at hcode
  rw [hsym]
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [bufGuardDropSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = vecPtr ∧ rb0.x1 = BitVec.ofNat 64 written ∧
        written ≤ bufBs.length ∧ bufBs.length < 2 ^ 63 ∧
        bufPtr.toNat + bufBs.length ≤ 2 ^ 64⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 32 ∗
        ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
        ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bufBs.length) ∗
        ptsTo bufPtr .full bufBs))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hle, hlt63, hbound⟩ => ?_)
  rw [← hx0]
  sym_stack_alloc 32
  sym_steps
  sym_branch hw0
  · -- `written = 0`
    have hwz : written = 0 := by
      have h0 : (BitVec.ofNat 64 written).toNat = 0 := by
        rw [← hx1]; simpa using congrArg BitVec.toNat (beq_iff_eq.mp hw0)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h0; exact h0
    subst hwz
    simp only [Nat.sub_zero, ↓reduceIte]
    sym_steps
    sym_stack_free
    sym_ret!
  · -- `written > 0`
    have hwpos : 0 < written := by
      by_cases hz : written = 0
      · exfalso; subst hz; simp [hx1] at hw0
      · omega
    have hwnz : written ≠ 0 := by omega
    simp only [hwnz, ↓reduceIte]
    sym_steps
    sym_branch hlo
    · -- `bufBs.length < written` impossible
      exfalso
      rw [hx1] at hlo
      have hlen_lt : (BitVec.ofNat 64 bufBs.length).toNat = bufBs.length := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      have hw_lt : (BitVec.ofNat 64 written).toNat = written := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      have hlt' : (BitVec.ofNat 64 bufBs.length).toNat < (BitVec.ofNat 64 written).toNat := by
        have := of_decide_eq_true hlo
        exact BitVec.lt_def.mp this
      omega
    · sym_steps
      have hrem_eq : BitVec.ofNat 64 bufBs.length - rb0.x1 = BitVec.ofNat 64 (bufBs.length - written) := by
        rw [hx1]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega
      have hdst0 : bufPtr = bufPtr + BitVec.ofNat 64 0 := by bv_omega
      have hsrc : bufPtr + rb0.x1 = bufPtr + BitVec.ofNat 64 written := by rw [hx1]
      have hmm := hmemmove hwpos
      dsimp only [memmoveInBufSpec] at hmm
      rw [hrem_eq]
      sym_call (hmm)
      sym_steps
      sym_branch hhi
      · -- `bufBs.length - written > bufBs.length` impossible
        exfalso
        have hlen_lt : (BitVec.ofNat 64 bufBs.length).toNat = bufBs.length := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        have hrem_lt : (BitVec.ofNat 64 (bufBs.length - written)).toNat = bufBs.length - written := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        have hgt' : (BitVec.ofNat 64 bufBs.length).toNat < (BitVec.ofNat 64 (bufBs.length - written)).toNat := by
          have := of_decide_eq_true hhi
          exact BitVec.lt_def.mp this
        omega
      · sym_steps
        have hlen_nat : (BitVec.ofNat 64 (bufBs.length - written)).toNat = bufBs.length - written := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        rw [hlen_nat]
        sym_stack_free
        sym_ret!

/-! ## 4. `drop_glue<std::io::Error>` & `drop_glue<Result<SocketAddr, Error>>` -/

@[expose] def ioErrorDropCode (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded ioErrorDropAtom pl

instance instSepPersistentIoErrorDropCode (pl : LinkPlacement) :
    SepPersistent (ioErrorDropCode pl) := by
  unfold ioErrorDropCode; infer_instance

@[expose] def ioErrorDropPlacementOk (pl : LinkPlacement) : Prop :=
  pl.symAddr "_RINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtB4_2io5error5ErrorECsiKaSbYLw9fL_3std" =
    pl.atomAddr ioErrorDropAtom.id ∧
  pl.veneerAt ioErrorDropAtom.id 0x40 = none

/-- Non-Custom fast path of `drop_glue<std::io::Error>(errPtr)`:
    when `([errPtr] &&& 3) ≠ 1` (`Os`, `Simple`, or `SimpleMessage`), returns immediately with
    zero stack usage and preserves `[errPtr]`. -/
@[expose] def ioErrorDropNonCustomSpec (errPtr : BitVec 64) (dq : Dfrac)
    (reprWord : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = errPtr ∧ (reprWord &&& 3#64) ≠ 1#64⌝ ∗
    ptsToU64 errPtr dq reprWord
  post := fun _ _ =>
    ptsToU64 errPtr dq reprWord

#derive_abi_frames ioErrorDropNonCustomSpec

/-- Custom path of `drop_glue<std::io::Error>(errPtr)`:
    when `([errPtr] &&& 3) = 1`, delegates to `CustomOwner::drop` on `reprWord - 1`. -/
@[expose] def ioErrorDropCustomSpec (dropStack : Nat) (errPtr : BitVec 64) (dq : Dfrac)
    (reprWord : BitVec 64) (preOwner postOwner : SepProp) : AbiSpec where
  stackNeed := 32 + dropStack
  pre := fun rb =>
    ⌜rb.x0 = errPtr ∧ (reprWord &&& 3#64) = 1#64⌝ ∗
    ptsToU64 errPtr dq reprWord ∗
    preOwner
  post := fun _ _ =>
    ptsToU64 errPtr dq reprWord ∗
    postOwner

#derive_abi_frames ioErrorDropCustomSpec

theorem io_error_drop_non_custom_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (errPtr : BitVec 64) (dq : Dfrac) (reprWord : BitVec 64)
    (hpl : ioErrorDropPlacementOk pl)
    (hcode : ctx ⊢ ioErrorDropCode pl) :
    AbiCallOk onExit
      (pl.symAddr "_RINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtB4_2io5error5ErrorECsiKaSbYLw9fL_3std")
      ctx (ioErrorDropNonCustomSpec errPtr dq reprWord) := by
  unfold ioErrorDropCode at hcode
  rw [hpl.1]
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [ioErrorDropNonCustomSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = errPtr ∧ (reprWord &&& 3#64) ≠ 1#64⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 0 ∗ ptsToU64 errPtr dq reprWord))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hne1⟩ => ?_)
  rw [← hx0]
  have hlt4 : (reprWord &&& 3#64).toNat < 4 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat]
    change (reprWord.toNat &&& 3) < 4
    rw [Nat.and_two_pow_sub_one_eq_mod _ 2]; omega
  have htag : (reprWord &&& 3#64) = 0#64 ∨ (reprWord &&& 3#64) = 2#64 ∨ (reprWord &&& 3#64) = 3#64 := by
    have hne1' : (reprWord &&& 3#64).toNat ≠ 1 := fun h =>
      hne1 (BitVec.eq_of_toNat_eq (by simpa using h))
    have : (reprWord &&& 3#64).toNat = 0 ∨ (reprWord &&& 3#64).toNat = 2 ∨ (reprWord &&& 3#64).toNat = 3 := by
      omega
    rcases this with h | h | h
    · exact Or.inl (BitVec.eq_of_toNat_eq (by simpa using h))
    · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq (by simpa using h)))
    · exact Or.inr (Or.inr (BitVec.eq_of_toNat_eq (by simpa using h)))
  sym_steps
  rcases htag with ht | ht | ht <;> (rw [ht]; sym_steps!; sym_ret!)

theorem io_error_drop_custom_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (dropStack : Nat) (errPtr : BitVec 64) (dq : Dfrac) (reprWord : BitVec 64)
    (preOwner postOwner : SepProp)
    (hpl : ioErrorDropPlacementOk pl)
    (hcode : ctx ⊢ ioErrorDropCode pl)
    (hdrop : ∀ slotPtr : BitVec 64,
      AbiCallOk onExit (pl.symAddr syncCustomOwnerDropSym) ctx
        { stackNeed := dropStack
          pre := fun rb => ⌜rb.x0 = slotPtr⌝ ∗ ptsToU64 slotPtr .full (reprWord - 1#64) ∗ preOwner
          post := fun _ _ => ptsToU64 slotPtr .full (reprWord - 1#64) ∗ postOwner }) :
    AbiCallOk onExit
      (pl.symAddr "_RINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtB4_2io5error5ErrorECsiKaSbYLw9fL_3std")
      ctx (ioErrorDropCustomSpec dropStack errPtr dq reprWord preOwner postOwner) := by
  obtain ⟨hsym, hven40⟩ := hpl
  unfold ioErrorDropCode at hcode
  rw [hsym]
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [ioErrorDropCustomSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = errPtr ∧ (reprWord &&& 3#64) = 1#64⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (32 + dropStack) ∗ ptsToU64 errPtr dq reprWord ∗ preOwner))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, heq1⟩ => ?_)
  rw [← hx0]
  sym_steps
  rw [heq1]
  sym_steps!
  sym_stack_alloc 32
  sym_steps
  have hd := hdrop (rb0.sp - 32#64 + 8#64)
  sym_call (hd)
  sym_steps
  sym_stack_free
  sym_ret!

@[expose] def resSockAddrDropCode (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded resSockAddrDropAtom pl

instance instSepPersistentResSockAddrDropCode (pl : LinkPlacement) :
    SepPersistent (resSockAddrDropCode pl) := by
  unfold resSockAddrDropCode; infer_instance

@[expose] def resSockAddrDropPlacementOk (pl : LinkPlacement) : Prop :=
  pl.symAddr "_RINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtB4_6result6ResultNtNtNtNtNtCsiKaSbYLw9fL_3std2os4unix3net4addr10SocketAddrNtNtNtB4_2io5error5ErrorEEB16_" =
    pl.atomAddr resSockAddrDropAtom.id ∧
  pl.veneerAt resSockAddrDropAtom.id 0x3c = none

/-- Non-Custom / `Ok` fast path of `drop_glue<Result<SocketAddr, io::Error>>(discrim, reprWord)`. -/
@[expose] def resSockAddrDropNoCustomSpec : AbiSpec where
  stackNeed := 0
  pre := fun rb => ⌜rb.x0.truncate 32 = 0#32 ∨ (rb.x1 &&& 3#64) ≠ 1#64⌝
  post := fun _ _ => emp

#derive_abi_frames resSockAddrDropNoCustomSpec

@[fn_spec "_RINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtB4_6result6ResultNtNtNtNtNtCsiKaSbYLw9fL_3std2os4unix3net4addr10SocketAddrNtNtNtB4_2io5error5ErrorEEB16_"]
theorem res_sock_addr_drop_no_custom_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : resSockAddrDropPlacementOk pl)
    (hcode : ctx ⊢ resSockAddrDropCode pl) :
    AbiCallOk onExit
      (pl.symAddr "_RINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtB4_6result6ResultNtNtNtNtNtCsiKaSbYLw9fL_3std2os4unix3net4addr10SocketAddrNtNtNtB4_2io5error5ErrorEEB16_")
      ctx resSockAddrDropNoCustomSpec := by
  unfold resSockAddrDropCode at hcode
  rw [hpl.1]
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [resSockAddrDropNoCustomSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0.truncate 32 = 0#32 ∨ (rb0.x1 &&& 3#64) ≠ 1#64⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 0))
    (by sep_perm) (Reaches.pure_left fun hok => ?_)
  sym_branch hz0
  · sym_ret!
  · have hne1 : (rb0.x1 &&& 3#64) ≠ 1#64 := by
      rcases hok with h0 | h1
      · exfalso; rw [h0] at hz0; exact Bool.noConfusion hz0
      · exact h1
    sym_steps
    have hlt4 : (rb0.x1 &&& 3#64).toNat < 4 := by
      rw [BitVec.toNat_and, BitVec.toNat_ofNat]
      change (rb0.x1.toNat &&& 3) < 4
      rw [Nat.and_two_pow_sub_one_eq_mod _ 2]; omega
    have htag : (rb0.x1 &&& 3#64) = 0#64 ∨ (rb0.x1 &&& 3#64) = 2#64 ∨ (rb0.x1 &&& 3#64) = 3#64 := by
      have hne1' : (rb0.x1 &&& 3#64).toNat ≠ 1 := fun h =>
        hne1 (BitVec.eq_of_toNat_eq (by simpa using h))
      have : (rb0.x1 &&& 3#64).toNat = 0 ∨ (rb0.x1 &&& 3#64).toNat = 2 ∨ (rb0.x1 &&& 3#64).toNat = 3 := by
        omega
      rcases this with h | h | h
      · exact Or.inl (BitVec.eq_of_toNat_eq (by simpa using h))
      · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq (by simpa using h)))
      · exact Or.inr (Or.inr (BitVec.eq_of_toNat_eq (by simpa using h)))
    rcases htag with ht | ht | ht <;> (rw [ht]; sym_steps; sym_ret!)

/-! ## 5. `ThreadId::new::exhausted` -/

@[expose] def threadIdExhaustedCode (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded threadIdExhaustedAtom pl

instance instSepPersistentThreadIdExhaustedCode (pl : LinkPlacement) :
    SepPersistent (threadIdExhaustedCode pl) := by
  unfold threadIdExhaustedCode; infer_instance

@[expose] def threadIdExhaustedPlacementOk (pl : LinkPlacement) : Prop :=
  pl.symAddr "_RNvNvMNtNtCsiKaSbYLw9fL_3std6thread2idNtB4_8ThreadId3new9exhausted" =
    pl.atomAddr threadIdExhaustedAtom.id ∧
  pl.veneerAt threadIdExhaustedAtom.id 0x1c = none

/-- Diverging contract for `ThreadId::new::exhausted()`, parametric over `core::panicking::panic_fmt`. -/
@[expose] def threadIdExhaustedSpec (panicStack : Nat) (pre : SepProp) : AbiSpec where
  stackNeed := 16 + panicStack
  pre := fun _ => pre
  post := fun _ _ => ⌜False⌝

#derive_abi_frames threadIdExhaustedSpec

@[fn_spec "_RNvNvMNtNtCsiKaSbYLw9fL_3std6thread2idNtB4_8ThreadId3new9exhausted"]
theorem thread_id_exhausted_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (panicStack : Nat) (pre : SepProp)
    (hpl : threadIdExhaustedPlacementOk pl)
    (hcode : ctx ⊢ threadIdExhaustedCode pl)
    (hpanic : AbiCallOk onExit (pl.symAddr "_RNvNtCs2kXltWtc1W_4core9panicking9panic_fmt") ctx
      { stackNeed := panicStack
        pre := fun rb =>
          ⌜rb.x1.truncate 32 = 0x6f#32⌝ ∗ pre
        post := fun _ _ => ⌜False⌝ }) :
    AbiCallOk onExit
      (pl.symAddr "_RNvNvMNtNtCsiKaSbYLw9fL_3std6thread2idNtB4_8ThreadId3new9exhausted")
      ctx (threadIdExhaustedSpec panicStack pre) := by
  obtain ⟨hsym, hven1c⟩ := hpl
  unfold threadIdExhaustedCode at hcode
  rw [hsym]
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [threadIdExhaustedSpec]
  sym_stack_alloc 16
  sym_steps
  sym_call (hpanic)
  refine Reaches.mono_pre (P' := ⌜False⌝ ∗ _) (by sep_perm) (Reaches.pure_left False.elim)

/-! ## 6. `Mutex::lock_contended` (uncontended retry) & `RwLock::wake_writer_or_readers` (no-waiter return) -/

@[expose] def mutexLockContendedCode (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded mutexLockContendedAtom pl

instance instSepPersistentMutexLockContendedCode (pl : LinkPlacement) :
    SepPersistent (mutexLockContendedCode pl) := by
  unfold mutexLockContendedCode; infer_instance

@[expose] def mutexLockContendedPlacementOk (pl : LinkPlacement) : Prop :=
  pl.symAddr "_RNvMNtNtNtNtCsiKaSbYLw9fL_3std3sys4sync5mutex5futexNtB2_5Mutex14lock_contended" =
    pl.atomAddr mutexLockContendedAtom.id ∧
  pl.veneerAt mutexLockContendedAtom.id 0x4c = none

/-- Uncontended retry path of `Mutex::lock_contended(mutexPtr)`:
    when `[mutexPtr] = 0`, acquires the mutex via `__aarch64_cas4_acq(0, 1, mutexPtr)` and returns. -/
@[expose] def mutexLockContendedRetrySpec (lseAddr mutexPtr : BitVec 64) (dqLse : Dfrac)
    (lseFlag : BitVec 8) : AbiSpec where
  stackNeed := 64
  pre := fun rb =>
    ⌜rb.x0 = mutexPtr ∧ mutexPtr.toNat % 4 = 0⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU32 mutexPtr .full 0#32
  post := fun _ _ =>
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU32 mutexPtr .full 1#32

#derive_abi_frames mutexLockContendedRetrySpec

@[fn_spec "_RNvMNtNtNtNtCsiKaSbYLw9fL_3std3sys4sync5mutex5futexNtB2_5Mutex14lock_contended"]
theorem mutex_lock_contended_retry_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (mutexPtr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hpl : mutexLockContendedPlacementOk pl)
    (hcode : ctx ⊢ mutexLockContendedCode pl)
    (hcas : AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq") ctx
      (aarch64Cas4AcqSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 0#32)) :
    AbiCallOk onExit
      (pl.symAddr "_RNvMNtNtNtNtCsiKaSbYLw9fL_3std3sys4sync5mutex5futexNtB2_5Mutex14lock_contended")
      ctx (mutexLockContendedRetrySpec (pl.symAddr "__aarch64_have_lse_atomics") mutexPtr dqLse lseFlag) := by
  obtain ⟨hsym, hven4c⟩ := hpl
  unfold mutexLockContendedCode at hcode
  rw [hsym]
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [mutexLockContendedRetrySpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = mutexPtr ∧ mutexPtr.toNat % 4 = 0⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 64 ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        ptsToU32 mutexPtr .full 0#32))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hal⟩ => ?_)
  have hal' : rb0.x0.toNat % 4 = 0 := by rw [hx0]; exact hal
  rw [← hx0]
  sym_stack_alloc 64
  sym_steps
  sym_call (hcas)
  simp only [← pure_sepConj_pure]
  apply Reaches.assert_pure (φ := rb_ret.x0 = (0#32).zeroExtend 64) (by sep_frame)
  intro hret0
  rw [hret0]
  sym_steps
  sym_stack_free
  sym_ret!

@[expose] def rwLockWakeCode (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rwLockWakeAtom pl

instance instSepPersistentRwLockWakeCode (pl : LinkPlacement) :
    SepPersistent (rwLockWakeCode pl) := by
  unfold rwLockWakeCode; infer_instance

@[expose] def rwLockWakePlacementOk (pl : LinkPlacement) : Prop :=
  pl.symAddr "_RNvMNtNtNtNtCsiKaSbYLw9fL_3std3sys4sync6rwlock5futexNtB2_6RwLock22wake_writer_or_readers" =
    pl.atomAddr rwLockWakeAtom.id

/-- No-waiter fast return of `RwLock::wake_writer_or_readers(self, state)`:
    when `state = 0` (no readers and no waiter bits), returns immediately. -/
@[expose] def rwLockWakeNoWaitersSpec : AbiSpec where
  stackNeed := 48
  pre := fun rb => ⌜rb.x1.truncate 32 = 0#32⌝
  post := fun _ _ => emp

#derive_abi_frames rwLockWakeNoWaitersSpec

@[fn_spec "_RNvMNtNtNtNtCsiKaSbYLw9fL_3std3sys4sync6rwlock5futexNtB2_6RwLock22wake_writer_or_readers"]
theorem rwlock_wake_no_waiters_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : rwLockWakePlacementOk pl)
    (hcode : ctx ⊢ rwLockWakeCode pl) :
    AbiCallOk onExit
      (pl.symAddr "_RNvMNtNtNtNtCsiKaSbYLw9fL_3std3sys4sync6rwlock5futexNtB2_6RwLock22wake_writer_or_readers")
      ctx rwLockWakeNoWaitersSpec := by
  unfold rwLockWakeCode at hcode
  rw [hpl]
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [rwLockWakeNoWaitersSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x1.truncate 32 = 0#32⌝ ∗ (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 48))
    (by sep_perm) (Reaches.pure_left fun hw1 => ?_)
  sym_stack_alloc 48
  sym_steps
  sym_branch h1
  · exfalso; rw [hw1] at h1; exact Bool.noConfusion h1
  · sym_steps
    rw [hw1]
    sym_steps
    sym_branch h2
    · exfalso; rw [hw1] at h2; exact Bool.noConfusion h2
    · sym_steps
      sym_branch h3
      · sym_steps
        sym_stack_free
        sym_ret!
      · exfalso; rw [hw1] at h3; exact Bool.noConfusion h3

end

end VerifiedLibraries.RustStd

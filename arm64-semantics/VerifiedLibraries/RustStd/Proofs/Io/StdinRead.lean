/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Builtins.Cas4Acq
public import VerifiedLibraries.RustStd.Proofs.Builtins.Swp4Rel
public import VerifiedLibraries.RustStd.Proofs.Rt.Cleanup
import ProofLib.Pure.Bytes

/-!
# Rust `std::io::Stdin` & `BufReader<StdinRaw>` Read Proofs (`VerifiedLibraries.RustStd.Proofs.Io.StdinRead`)

Placement-generic `AtomSep` specifications for three standard-input read atoms in `std`:
1. `<BufReader<StdinRaw> as Read>::read` (`532 B`) — direct bypass path (`pos = filled, dstLen ≥ cap`)
2. `<Stdin as Read>::read` (`280 B`) — `Mutex` lock + `BufReader<StdinRaw>::read` + unlock
3. `<Stdin as Read>::read_vectored` (`296 B`) — `Mutex` lock + `StdinLock::read_vectored` + unlock
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-! ## Atom Aliases & Private Helpers -/

public abbrev bufReaderStdinReadAtom : CodeAtom :=
  rNvXs3_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufreaderINtB5_9BufReaderNtNtB9_5stdio8StdinRawENtB9_4Read4readBbAtom

public abbrev bufReaderStdinReadAtomId : AtomId :=
  rNvXs3_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufreaderINtB5_9BufReaderNtNtB9_5stdio8StdinRawENtB9_4Read4readBbAtomId

public abbrev stdinReadAtom : CodeAtom :=
  rNvXs3_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_5StdinNtB7_4Read4readAtom

public abbrev stdinReadVectoredAtom : CodeAtom :=
  rNvXs3_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_5StdinNtB7_4Read13read_vectoredAtom

private theorem ctx_dup_sym_got_si {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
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

private theorem word64_readSlice_pair0_si (a b : BitVec 64) :
    word64OfBytesLE (Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 0 = a := by
  have hlen : (leBytes64 a ++ leBytes64 b).length = 16 := by simp [leBytes64]
  have hr : Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
    simp [Pure.readSlice, List.take_of_length_le (Nat.le_of_eq hlen)]
  rw [hr]
  have h1 := Pure.leBytes64_word64OfBytesLE (xs := leBytes64 a ++ leBytes64 b) (off := 0) (by omega)
  have h2 : ((leBytes64 a ++ leBytes64 b).drop 0).take 8 = leBytes64 a := by simp [leBytes64]
  rw [h2] at h1
  have := congrArg (fun bs => word64OfBytesLE bs 0) h1
  simp only [Pure.word64OfBytesLE_leBytes64] at this
  exact this

private theorem word64_readSlice_pair8_si (a b : BitVec 64) :
    word64OfBytesLE (Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 8 = b := by
  have hlen : (leBytes64 a ++ leBytes64 b).length = 16 := by simp [leBytes64]
  have hr : Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
    simp [Pure.readSlice, List.take_of_length_le (Nat.le_of_eq hlen)]
  rw [hr]
  have h1 := Pure.leBytes64_word64OfBytesLE (xs := leBytes64 a ++ leBytes64 b) (off := 8) (by omega)
  have h2 : ((leBytes64 a ++ leBytes64 b).drop 8).take 8 = leBytes64 b := by simp [leBytes64]
  rw [h2] at h1
  have := congrArg (fun bs => word64OfBytesLE bs 0) h1
  simp only [Pure.word64OfBytesLE_leBytes64] at this
  exact this

private theorem u64_add_sub_8 (p : BitVec 64) :
    p + 16#64 + (-8#64) = p + 8#64 := by bv_omega

private theorem u64_add_8_add_16 (p : BitVec 64) :
    p + 16#64 + 8#64 = p + 24#64 := by bv_omega

private theorem uninit_of_ptsTo_si {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {bs : List (BitVec 8)} {n : Nat} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsTo addr .full bs ∗ R) (hlen : bs.length = n)
    (h : Reaches onExit pc (ptsToUninit addr n ∗ R) post) : Reaches onExit pc P post := by
  subst hlen
  exact Reaches.bupd_left (Entails.trans hperm
    (Entails.trans (sepConj_mono (ptsTo_uninit_of_full addr bs) Entails.rfl) (bupd_frame_r _ _))) h

/-! ## 1. `<BufReader<StdinRaw> as Read>::read` (`532 B`) -/

public section

abbrev bufReaderStdinReadSym : String :=
  "_RNvXs3_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufreaderINtB5_9BufReaderNtNtB9_5stdio8StdinRawENtB9_4Read4readBb_"

abbrev stdinReadSym : String :=
  "_RNvXs3_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_5StdinNtB7_4Read4read"

abbrev stdinReadVectoredSym : String :=
  "_RNvXs3_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_5StdinNtB7_4Read13read_vectored"

abbrev stdinLockReadVectoredSym : String :=
  "_RNvXs6_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_9StdinLockNtB7_4Read13read_vectored"

@[expose] def bufReaderStdinReadCode (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded bufReaderStdinReadAtom pl

instance instSepPersistentBufReaderStdinReadCode (pl : LinkPlacement) :
    SepPersistent (bufReaderStdinReadCode pl) := by
  unfold bufReaderStdinReadCode; infer_instance

@[expose] def bufReaderStdinReadPlacementOk (pl : LinkPlacement) : Prop :=
  pl.symAddr bufReaderStdinReadSym = pl.atomAddr bufReaderStdinReadAtom.id ∧
  pl.veneerAt bufReaderStdinReadAtom.id 0x44 = none ∧
  pl.veneerAt bufReaderStdinReadAtom.id 0xa4 = none ∧
  pl.veneerAt bufReaderStdinReadAtom.id 0xd4 = none

/-- `BufReader<StdinRaw>` header fields at `brPtr`:
    `[brPtr + 0] = bufPtr`, `[brPtr + 8] = cap`, `[brPtr + 16] = pos`, `[brPtr + 24] = filled`. -/
@[expose] def BufReaderStdinHdr (brPtr bufPtr cap pos filled : BitVec 64) : SepProp :=
  ptsToU64 brPtr .full bufPtr ∗
  ptsToU64 (brPtr + 8#64) .full cap ∗
  ptsToU64 (brPtr + 16#64) .full pos ∗
  ptsToU64 (brPtr + 24#64) .full filled

/-- Direct bypass path of `<BufReader<StdinRaw> as Read>::read`: when `pos = filled` and
    `dstLen ≥ cap`, resets `pos := 0, filled := 0` and reads directly from fd 0 into `dstPtr`,
    returning `Ok(nread)` (`x0 = 0#64, x1 = nread`). -/
@[expose] def bufReaderStdinReadBypassSpec (innerStack : Nat)
    (brPtr bufPtr cap pos dstPtr dstLen nread : BitVec 64)
    (preIo postIo : SepProp) : AbiSpec where
  stackNeed := 80 + innerStack
  pre := fun rb =>
    ⌜rb.x0 = brPtr ∧ rb.x1 = dstPtr ∧ rb.x2 = dstLen ∧
      cap ≤ dstLen ∧ nread + 1#64 ≠ 0#64⌝ ∗
    BufReaderStdinHdr brPtr bufPtr cap pos pos ∗ preIo
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64 ∧ rb'.x1 = nread⌝ ∗
    BufReaderStdinHdr brPtr bufPtr cap 0#64 0#64 ∗ postIo

#derive_abi_frames bufReaderStdinReadBypassSpec

@[fn_spec "_RNvXs3_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufreaderINtB5_9BufReaderNtNtB9_5stdio8StdinRawENtB9_4Read4readBb_"]
theorem bufreader_stdin_read_bypass_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (innerStack : Nat) (brPtr bufPtr cap pos dstPtr dstLen nread : BitVec 64)
    (preIo postIo : SepProp)
    (hpl : bufReaderStdinReadPlacementOk pl)
    (hcode : ctx ⊢ bufReaderStdinReadCode pl)
    (hread : AbiCallOk onExit (pl.symAddr "read") ctx
      { stackNeed := innerStack
        pre := fun rb =>
          ⌜rb.x0.truncate 32 = 0#32 ∧ rb.x1 = dstPtr ∧ rb.x2 = dstLen⌝ ∗ preIo
        post := fun _ rb' =>
          ⌜rb'.x0 = nread⌝ ∗ postIo }) :
    AbiCallOk onExit (pl.symAddr bufReaderStdinReadSym) ctx
      (bufReaderStdinReadBypassSpec innerStack brPtr bufPtr cap pos dstPtr dstLen nread preIo postIo) := by
  obtain ⟨hsym, hven44, _, _⟩ := hpl
  unfold bufReaderStdinReadCode at hcode
  rw [hsym]
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [bufReaderStdinReadBypassSpec, BufReaderStdinHdr]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = brPtr ∧ rb0.x1 = dstPtr ∧ rb0.x2 = dstLen ∧
        cap ≤ dstLen ∧ nread + 1#64 ≠ 0#64⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (80 + innerStack) ∗
        ptsToU64 brPtr .full bufPtr ∗
        ptsToU64 (brPtr + 8#64) .full cap ∗
        ptsToU64 (brPtr + 16#64) .full pos ∗
        ptsToU64 (brPtr + 24#64) .full pos ∗ preIo))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx2, hcap, hne⟩ => ?_)
  have h16_8 : brPtr + 16#64 + 8#64 = brPtr + 24#64 := u64_add_8_add_16 brPtr
  have h16_m8 : brPtr + 16#64 + (-8#64) = brPtr + 8#64 := u64_add_sub_8 brPtr
  have hpos_pair : ptsToU64 (brPtr + 16#64) .full pos ∗ ptsToU64 (brPtr + 24#64) .full pos =
      ptsTo (brPtr + 16#64) .full (leBytes64 pos ++ leBytes64 pos) := by
    rw [← h16_8]
    have h := ptsTo_append (addr := brPtr + 16#64) (dq := .full)
      (bs1 := leBytes64 pos) (bs2 := leBytes64 pos) (by simp [leBytes64])
    simpa [ptsToU64, leBytes64] using h.symm
  have hzero_pair : ptsTo (brPtr + 16#64) .full (leBytes64 0#64 ++ leBytes64 0#64) =
      ptsToU64 (brPtr + 16#64) .full 0#64 ∗ ptsToU64 (brPtr + 24#64) .full 0#64 := by
    rw [← h16_8]
    have h := ptsTo_append (addr := brPtr + 16#64) (dq := .full)
      (bs1 := leBytes64 0#64) (bs2 := leBytes64 0#64) (by simp [leBytes64])
    simpa [ptsToU64, leBytes64] using h
  rw [← hx0]
  sym_stack_alloc 80
  rw [hx0]
  refine Reaches.mono_pre
    (P' := StackBelow (rb0.sp - 80#64) (80 + innerStack - 80) ∗
      ptsToUninit (rb0.sp - 80#64) 80 ∗ ctx ∗ regsOwn rb0 ∗
      ptsTo (brPtr + 16#64) .full (leBytes64 pos ++ leBytes64 pos) ∗
      ptsToU64 brPtr .full bufPtr ∗
      ptsToU64 (brPtr + 8#64) .full cap ∗ preIo)
    (by rw [← hpos_pair]; sep_perm) ?_
  sym_steps
  simp only [word64_readSlice_pair0_si, word64_readSlice_pair8_si]
  rw [← h16_m8, hx1, hx2]
  sym_steps
  sym_branch hlo
  · exfalso
    have hlt : dstLen < cap := by simpa using hlo
    exact (BitVec.not_le.mpr hlt) hcap
  · sym_steps
    sym_call (hread)
    apply Reaches.assert_pure (φ := rb_ret.x0 = nread) (by sep_frame); intro hret
    rw [hret]
    sym_steps
    sym_branch hcmn
    · exfalso; exact hne (beq_iff_eq.mp hcmn)
    · sym_steps
      sym_stack_free
      rw [h16_m8, hzero_pair]
      simp only [word64_readSlice_pair0_si, word64_readSlice_pair8_si]
      sym_ret!

/-! ## 2. `<std::io::Stdin as Read>::read` (`280 B`) -/

@[expose] def stdinReadCode (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded stdinReadAtom pl

instance instSepPersistentStdinReadCode (pl : LinkPlacement) :
    SepPersistent (stdinReadCode pl) := by
  unfold stdinReadCode; infer_instance

@[expose] def stdinReadPlacementOk (pl : LinkPlacement) : Prop :=
  pl.symAddr stdinReadSym = pl.atomAddr stdinReadAtom.id ∧
  pl.symAddr bufReaderStdinReadSym = pl.atomAddr bufReaderStdinReadAtomId ∧
  pl.veneerAt stdinReadAtom.id 0x2c = none ∧
  pl.veneerAt stdinReadAtom.id 0x60 = none ∧
  pl.veneerAt stdinReadAtom.id 0x84 = none

/-- Uncontended `<std::io::Stdin as Read>::read(stdinRefPtr, dstPtr, dstLen)`:
    acquires the `Mutex` at `[stdinRefPtr]` (`0 → 1`), calls `BufReader<StdinRaw>::read` at
    `mutexPtr + 8`, releases the `Mutex` (`1 → 0`), and returns `(ret0, ret1)`. -/
@[expose] def stdinReadSpec (pl : LinkPlacement) (innerStack : Nat)
    (stdinRefPtr mutexPtr dstPtr dstLen ret0 ret1 : BitVec 64)
    (dqRef dqLse dqPanic dqPoison : Dfrac) (lseFlag poisonByte : BitVec 8)
    (preInner postInner : SepProp) : AbiSpec where
  stackNeed := 64 + innerStack
  pre := fun rb =>
    ⌜rb.x0 = stdinRefPtr ∧ rb.x1 = dstPtr ∧ rb.x2 = dstLen ∧ mutexPtr.toNat % 4 = 0⌝ ∗
    ptsToU64 stdinRefPtr dqRef mutexPtr ∗
    ptsToU32 mutexPtr .full 0#32 ∗
    ptsToU8 (mutexPtr + 4#64) dqPoison poisonByte ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    ptsToU64 (pl.symAddr globalPanicCountSym) dqPanic 0#64 ∗
    preInner
  post := fun _ rb' =>
    ⌜rb'.x0 = ret0 ∧ rb'.x1 = ret1⌝ ∗
    ptsToU64 stdinRefPtr dqRef mutexPtr ∗
    ptsToU32 mutexPtr .full 0#32 ∗
    ptsToU8 (mutexPtr + 4#64) dqPoison poisonByte ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    ptsToU64 (pl.symAddr globalPanicCountSym) dqPanic 0#64 ∗
    postInner

#derive_abi_frames stdinReadSpec

@[fn_spec "_RNvXs3_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_5StdinNtB7_4Read4read"]
theorem stdin_read_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (innerStack : Nat) (stdinRefPtr mutexPtr dstPtr dstLen ret0 ret1 : BitVec 64)
    (dqRef dqLse dqPanic dqPoison : Dfrac) (lseFlag poisonByte : BitVec 8)
    (preInner postInner : SepProp)
    (hpl : stdinReadPlacementOk pl)
    (hcode : ctx ⊢ stdinReadCode pl)
    (hgot_panic : ctx ⊢ GotSlotFrozen pl (.sym globalPanicCountSym false))
    (hcas4 : AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq") ctx
      (aarch64Cas4AcqSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 0#32))
    (hswp4 : AbiCallOk onExit (pl.symAddr "__aarch64_swp4_rel") ctx
      (aarch64Swp4RelSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 1#32))
    (hinner : AbiCallOk onExit (pl.symAddr bufReaderStdinReadSym) ctx
      { stackNeed := innerStack
        pre := fun rb =>
          ⌜rb.x0 = mutexPtr + 8#64 ∧ rb.x1 = dstPtr ∧ rb.x2 = dstLen⌝ ∗ preInner
        post := fun _ rb' =>
          ⌜rb'.x0 = ret0 ∧ rb'.x1 = ret1⌝ ∗ postInner }) :
    AbiCallOk onExit (pl.symAddr stdinReadSym) ctx
      (stdinReadSpec pl innerStack stdinRefPtr mutexPtr dstPtr dstLen ret0 ret1
        dqRef dqLse dqPanic dqPoison lseFlag poisonByte preInner postInner) := by
  obtain ⟨hsym, hsym_br, hven2c, hven60, hven84⟩ := hpl
  unfold stdinReadCode at hcode
  rw [hsym]
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [stdinReadSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = stdinRefPtr ∧ rb0.x1 = dstPtr ∧ rb0.x2 = dstLen ∧ mutexPtr.toNat % 4 = 0⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (64 + innerStack) ∗
        ptsToU64 stdinRefPtr dqRef mutexPtr ∗
        ptsToU32 mutexPtr .full 0#32 ∗
        ptsToU8 (mutexPtr + 4#64) dqPoison poisonByte ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        ptsToU64 (pl.symAddr globalPanicCountSym) dqPanic 0#64 ∗
        preInner))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx2, hal⟩ => ?_)
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (64 + innerStack) ∗
      ptsToU64 (pl.gotSlot (.sym globalPanicCountSym false)) .discarded (pl.symAddr globalPanicCountSym) ∗
      ptsToU64 stdinRefPtr dqRef mutexPtr ∗
      ptsToU32 mutexPtr .full 0#32 ∗
      ptsToU8 (mutexPtr + 4#64) dqPoison poisonByte ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsToU64 (pl.symAddr globalPanicCountSym) dqPanic 0#64 ∗
      preInner)
    (by
      have hd := ctx_dup_sym_got_si globalPanicCountSym hgot_panic
      exact Entails.trans (sepConj_mono hd Entails.rfl) (by sep_perm)) ?_
  have hcode' : ctx ∗ ptsToU64 (pl.gotSlot (.sym globalPanicCountSym false)) .discarded
      (pl.symAddr globalPanicCountSym) ⊢ CodeAtomLoaded stdinReadAtom pl :=
    Entails.trans (by sep_frame) hcode
  rw [← hx0]
  sym_stack_alloc 64
  sym_steps
  dsimp only [aarch64Cas4AcqSpec] at hcas4
  sym_call (hcas4)
  simp only [← pure_sepConj_pure]
  apply Reaches.assert_pure (φ := rb_ret.x0 = BitVec.zeroExtend 64 0#32) (by sep_frame); intro hcas0
  rw [hcas0]
  sym_steps
  rw [hx1, hx2]
  rw [hsym_br] at hinner
  sym_call (hinner)
  simp only [← pure_sepConj_pure]
  apply Reaches.assert_pure (φ := rb_ret.x0 = ret0) (by sep_frame); intro hr0
  apply Reaches.assert_pure (φ := rb_ret.x1 = ret1) (by sep_frame); intro hr1
  rw [hr0, hr1]
  sym_steps
  dsimp only [aarch64Swp4RelSpec] at hswp4
  sym_call (hswp4)
  simp only [← pure_sepConj_pure]
  apply Reaches.assert_pure (φ := rb_ret.x0 = BitVec.zeroExtend 64 1#32) (by sep_frame); intro hswp0
  rw [hswp0]
  sym_steps
  sym_stack_free
  simp only [word64_readSlice_pair0_si, word64_readSlice_pair8_si]
  sym_ret!

/-! ## 3. `<std::io::Stdin as Read>::read_vectored` (`296 B`) -/

@[expose] def stdinReadVectoredCode (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded stdinReadVectoredAtom pl

instance instSepPersistentStdinReadVectoredCode (pl : LinkPlacement) :
    SepPersistent (stdinReadVectoredCode pl) := by
  unfold stdinReadVectoredCode; infer_instance

@[expose] def stdinReadVectoredPlacementOk (pl : LinkPlacement) : Prop :=
  pl.symAddr stdinReadVectoredSym = pl.atomAddr stdinReadVectoredAtom.id ∧
  pl.veneerAt stdinReadVectoredAtom.id 0x30 = none ∧
  pl.veneerAt stdinReadVectoredAtom.id 0x6c = none ∧
  pl.veneerAt stdinReadVectoredAtom.id 0x90 = none

/-- Uncontended `<std::io::Stdin as Read>::read_vectored(stdinRefPtr, iovPtr, iovLen)`:
    acquires the `Mutex`, constructs a stack-local `StdinLock`, invokes
    `StdinLock::read_vectored`, releases the `Mutex`, and returns `(ret0, ret1)`. -/
@[expose] def stdinReadVectoredSpec (pl : LinkPlacement) (innerStack : Nat)
    (stdinRefPtr mutexPtr iovPtr iovLen ret0 ret1 : BitVec 64)
    (dqRef dqLse dqPanic dqPoison : Dfrac) (lseFlag poisonByte : BitVec 8)
    (preInner postInner : SepProp) : AbiSpec where
  stackNeed := 80 + innerStack
  pre := fun rb =>
    ⌜rb.x0 = stdinRefPtr ∧ rb.x1 = iovPtr ∧ rb.x2 = iovLen ∧ mutexPtr.toNat % 4 = 0⌝ ∗
    ptsToU64 stdinRefPtr dqRef mutexPtr ∗
    ptsToU32 mutexPtr .full 0#32 ∗
    ptsToU8 (mutexPtr + 4#64) dqPoison poisonByte ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    ptsToU64 (pl.symAddr globalPanicCountSym) dqPanic 0#64 ∗
    preInner
  post := fun _ rb' =>
    ⌜rb'.x0 = ret0 ∧ rb'.x1 = ret1⌝ ∗
    ptsToU64 stdinRefPtr dqRef mutexPtr ∗
    ptsToU32 mutexPtr .full 0#32 ∗
    ptsToU8 (mutexPtr + 4#64) dqPoison poisonByte ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    ptsToU64 (pl.symAddr globalPanicCountSym) dqPanic 0#64 ∗
    postInner

#derive_abi_frames stdinReadVectoredSpec

@[fn_spec "_RNvXs3_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_5StdinNtB7_4Read13read_vectored"]
theorem stdin_read_vectored_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (innerStack : Nat) (stdinRefPtr mutexPtr iovPtr iovLen ret0 ret1 : BitVec 64)
    (dqRef dqLse dqPanic dqPoison : Dfrac) (lseFlag poisonByte : BitVec 8)
    (preInner postInner : SepProp)
    (hpl : stdinReadVectoredPlacementOk pl)
    (hcode : ctx ⊢ stdinReadVectoredCode pl)
    (hgot_panic : ctx ⊢ GotSlotFrozen pl (.sym globalPanicCountSym false))
    (hcas4 : AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq") ctx
      (aarch64Cas4AcqSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 0#32))
    (hswp4 : AbiCallOk onExit (pl.symAddr "__aarch64_swp4_rel") ctx
      (aarch64Swp4RelSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 1#32))
    (hinner : ∀ (lockPtr : BitVec 64),
      AbiCallOk onExit (pl.symAddr stdinLockReadVectoredSym) ctx
        { stackNeed := innerStack
          pre := fun rb =>
            ⌜rb.x0 = lockPtr ∧ rb.x1 = iovPtr ∧ rb.x2 = iovLen⌝ ∗
            ptsToU64 lockPtr .full mutexPtr ∗ preInner
          post := fun _ rb' =>
            ⌜rb'.x0 = ret0 ∧ rb'.x1 = ret1⌝ ∗
            ptsToU64 lockPtr .full mutexPtr ∗ postInner }) :
    AbiCallOk onExit (pl.symAddr stdinReadVectoredSym) ctx
      (stdinReadVectoredSpec pl innerStack stdinRefPtr mutexPtr iovPtr iovLen ret0 ret1
        dqRef dqLse dqPanic dqPoison lseFlag poisonByte preInner postInner) := by
  obtain ⟨hsym, hven30, hven6c, hven90⟩ := hpl
  unfold stdinReadVectoredCode at hcode
  rw [hsym]
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [stdinReadVectoredSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = stdinRefPtr ∧ rb0.x1 = iovPtr ∧ rb0.x2 = iovLen ∧ mutexPtr.toNat % 4 = 0⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (80 + innerStack) ∗
        ptsToU64 stdinRefPtr dqRef mutexPtr ∗
        ptsToU32 mutexPtr .full 0#32 ∗
        ptsToU8 (mutexPtr + 4#64) dqPoison poisonByte ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        ptsToU64 (pl.symAddr globalPanicCountSym) dqPanic 0#64 ∗
        preInner))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx2, hal⟩ => ?_)
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (80 + innerStack) ∗
      ptsToU64 (pl.gotSlot (.sym globalPanicCountSym false)) .discarded (pl.symAddr globalPanicCountSym) ∗
      ptsToU64 stdinRefPtr dqRef mutexPtr ∗
      ptsToU32 mutexPtr .full 0#32 ∗
      ptsToU8 (mutexPtr + 4#64) dqPoison poisonByte ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsToU64 (pl.symAddr globalPanicCountSym) dqPanic 0#64 ∗
      preInner)
    (by
      have hd := ctx_dup_sym_got_si globalPanicCountSym hgot_panic
      exact Entails.trans (sepConj_mono hd Entails.rfl) (by sep_perm)) ?_
  have hcode' : ctx ∗ ptsToU64 (pl.gotSlot (.sym globalPanicCountSym false)) .discarded
      (pl.symAddr globalPanicCountSym) ⊢ CodeAtomLoaded stdinReadVectoredAtom pl :=
    Entails.trans (by sep_frame) hcode
  rw [← hx0]
  sym_stack_alloc 80
  sym_steps
  dsimp only [aarch64Cas4AcqSpec] at hcas4
  sym_call (hcas4)
  simp only [← pure_sepConj_pure]
  apply Reaches.assert_pure (φ := rb_ret.x0 = BitVec.zeroExtend 64 0#32) (by sep_frame); intro hcas0
  rw [hcas0]
  sym_steps
  rw [hx1, hx2]
  have hinner' := hinner (rb0.sp - 80#64)
  sym_call (hinner')
  simp only [← pure_sepConj_pure]
  apply Reaches.assert_pure (φ := rb_ret.x0 = ret0) (by sep_frame); intro hr0
  apply Reaches.assert_pure (φ := rb_ret.x1 = ret1) (by sep_frame); intro hr1
  rw [hr0, hr1]
  sym_steps
  dsimp only [aarch64Swp4RelSpec] at hswp4
  sym_call (hswp4)
  simp only [← pure_sepConj_pure]
  apply Reaches.assert_pure (φ := rb_ret.x0 = BitVec.zeroExtend 64 1#32) (by sep_frame); intro hswp0
  rw [hswp0]
  sym_steps
  -- Re-coalesce the 16-byte stack slot `[sp, sp + 16)` (8B mutexPtr + 1B poison + 7B pad) before freeing.
  refine uninit_of_ptsTo_si (addr := rb0.sp - 80#64) (bs := leBytes64 mutexPtr) (n := 8)
    (by simp only [ptsToU64]; sep_perm) (by simp [leBytes64]) ?_
  refine uninit_of_ptsTo_si (addr := rb0.sp - 80#64 + 8#64) (bs := [0#8]) (n := 1)
    (by simp only [ptsToU8]; sep_perm) (by simp) ?_
  have hmerge1 : ptsToUninit (rb0.sp - 80#64) 8 ∗ ptsToUninit (rb0.sp - 80#64 + 8#64) 1 =
      ptsToUninit (rb0.sp - 80#64) 9 := (ptsToUninit_split (rb0.sp - 80#64) 8 1 (by omega)).symm
  have hmerge2 : ptsToUninit (rb0.sp - 80#64) 9 ∗ ptsToUninit (rb0.sp - 80#64 + 8#64 + 1#64) 7 =
      ptsToUninit (rb0.sp - 80#64) 16 := by
    have h9 : rb0.sp - 80#64 + 8#64 + 1#64 = rb0.sp - 80#64 + BitVec.ofNat 64 9 := by bv_omega
    rw [h9]; exact (ptsToUninit_split (rb0.sp - 80#64) 9 7 (by omega)).symm
  refine Reaches.mono_pre (P' := ptsToUninit (rb0.sp - 80#64) 16 ∗ _)
    (by
      rw [← hmerge2, ← hmerge1]
      sep_perm) ?_
  sym_stack_free
  simp only [word64_readSlice_pair0_si, word64_readSlice_pair8_si]
  sym_ret!

end

end VerifiedLibraries.RustStd

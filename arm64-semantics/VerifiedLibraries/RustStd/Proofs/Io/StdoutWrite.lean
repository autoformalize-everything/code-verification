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
public import VerifiedLibraries.RustStd.Proofs.Fmt.Memrchr
public import VerifiedLibraries.RustStd.Proofs.Rt.Cleanup
public import VerifiedLibraries.RustStd.Proofs.Io.StdoutBufWrite
import ProofLib.Pure.Bytes

/-!
# Rust `std::io::Stdout` / `StdoutLock` Write Proofs (`VerifiedLibraries.RustStd.Proofs.Io.StdoutWrite`)

Placement-generic `AtomSep` specifications for the `Write::write` entry points on `Stdout` and
`StdoutLock` in `std`:
1. `<std::io::StdoutLock as Write>::write` (`640 B`)
2. `<&std::io::Stdout as Write>::write` (`420 B`, TLSDESC + `ReentrantLock`)
3. `<std::io::Stdout as Write>::write` (`36 B`, 9-insn wrapper)
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-! ## Atom Aliases & Private Helpers -/

public abbrev stdoutLockWriteAtom : CodeAtom :=
  rNvXsi_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_10StdoutLockNtB7_5Write5writeAtom

public abbrev stdoutRefWriteAtom : CodeAtom :=
  rNvXsf_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StdoutNtB7_5Write5writeAtom

public abbrev stdoutWriteAtom : CodeAtom :=
  rNvXse_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_6StdoutNtB7_5Write5writeAtom

public abbrev bufWriterFlushBufParamAtomId : AtomId :=
  std_fs_env_io_rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtomId

private theorem word64_readSlice_pair0_so (a b : BitVec 64) :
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

private theorem word64_readSlice_pair8_so (a b : BitVec 64) :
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

/-! ## 1. `StdoutLock::write` (`640 B`) -/

public section

abbrev stdoutLockWriteSym : String :=
  "_RNvXsi_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_10StdoutLockNtB7_5Write5write"

abbrev stdoutRefWriteSym : String :=
  "_RNvXsf_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StdoutNtB7_5Write5write"

abbrev stdoutWriteSym : String :=
  "_RNvXse_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_6StdoutNtB7_5Write5write"

abbrev stdoutWriteMemrchrSym : String :=
  "_RNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchr"

/-- Number of bytes written in a single `StdoutLock::write` call on an unbuffered (`cap = 0`)
    `LineWriter<StdoutRaw>`: up through the last `\n` if present, otherwise all `data.length`. -/
@[expose] def stdoutUnbufWrittenLen (data : List (BitVec 8)) : Nat :=
  (VerifiedLibraries.RustStd.Pure.findLastByte data 0x0a#8).elim data.length (· + 1)

@[expose] def stdoutLockWriteCode (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded stdoutLockWriteAtom pl

instance instSepPersistentStdoutLockWriteCode (pl : LinkPlacement) :
    SepPersistent (stdoutLockWriteCode pl) := by
  unfold stdoutLockWriteCode; infer_instance

@[expose] def stdoutLockWritePlacementOk (pl : LinkPlacement) : Prop :=
  pl.symAddr stdoutLockWriteSym = pl.atomAddr stdoutLockWriteAtom.id ∧
  pl.symAddr bufWriterFlushBufSym = pl.atomAddr bufWriterFlushBufParamAtomId ∧
  pl.veneerAt stdoutLockWriteAtom.id 0x34 = none ∧
  pl.veneerAt stdoutLockWriteAtom.id 0x48 = none ∧
  pl.veneerAt stdoutLockWriteAtom.id 0x6c = none ∧
  pl.veneerAt stdoutLockWriteAtom.id 0x224 = none

/-- Unbuffered (`cap = 0, len = 0`) `StdoutLock::write(lockRefPtr, dataPtr, data.length)`:
    writes `data.take (stdoutUnbufWrittenLen data)` to fd 1 and returns
    `Ok(stdoutUnbufWrittenLen data)` (`x0 = 0#64, x1 = stdoutUnbufWrittenLen data`). -/
@[expose] def stdoutLockWriteUnbufSpec (innerStack : Nat)
    (lockRefPtr reentrantPtr bufPtr dataPtr : BitVec 64)
    (dqLock dq : Dfrac) (data : List (BitVec 8)) (preIo postIo : SepProp) : AbiSpec where
  stackNeed := 64 + innerStack
  pre := fun rb =>
    ⌜rb.x0 = lockRefPtr ∧ rb.x1 = dataPtr ∧ rb.x2 = BitVec.ofNat 64 data.length ∧
      0 < data.length ∧ data.length < 2 ^ 63 ∧ dataPtr.toNat + data.length ≤ 2 ^ 64⌝ ∗
    ptsToU64 lockRefPtr dqLock reentrantPtr ∗
    ptsToU64 (reentrantPtr + 16#64) .full 0#64 ∗
    BufWriterFields (reentrantPtr + 24#64) 0#64 bufPtr 0 ∗
    ptsTo dataPtr dq data ∗ preIo
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64 ∧ rb'.x1 = BitVec.ofNat 64 (stdoutUnbufWrittenLen data)⌝ ∗
    ptsToU64 lockRefPtr dqLock reentrantPtr ∗
    ptsToU64 (reentrantPtr + 16#64) .full 0#64 ∗
    BufWriterFields (reentrantPtr + 24#64) 0#64 bufPtr 0 ∗
    ptsTo dataPtr dq data ∗ postIo

#derive_abi_frames stdoutLockWriteUnbufSpec

@[fn_spec "_RNvXsi_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_10StdoutLockNtB7_5Write5write"]
theorem stdout_lock_write_unbuf_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (innerStack : Nat) (lockRefPtr reentrantPtr bufPtr dataPtr : BitVec 64)
    (dqLock dq : Dfrac) (data : List (BitVec 8)) (preIo postIo : SepProp)
    (hpl : stdoutLockWritePlacementOk pl)
    (hcode : ctx ⊢ stdoutLockWriteCode pl)
    (hinner16 : 16 ≤ innerStack)
    (hmemrchr : AbiCallOk onExit (pl.symAddr stdoutWriteMemrchrSym) ctx (memrchrSpec dataPtr dq data))
    (hflush : AbiCallOk onExit (pl.symAddr bufWriterFlushBufSym) ctx
      { stackNeed := innerStack
        pre := fun rb =>
          ⌜rb.x0 = reentrantPtr + 24#64⌝ ∗ BufWriterFields (reentrantPtr + 24#64) 0#64 bufPtr 0
        post := fun _ rb' =>
          ⌜rb'.x0 = 0#64⌝ ∗ BufWriterFields (reentrantPtr + 24#64) 0#64 bufPtr 0 })
    (hwritePrefix : ∀ idx,
      VerifiedLibraries.RustStd.Pure.findLastByte data 0x0a#8 = some idx →
      AbiCallOk onExit (pl.symAddr "write") ctx
        { stackNeed := innerStack
          pre := fun rb =>
            ⌜rb.x0.truncate 32 = 1#32 ∧ rb.x1 = dataPtr ∧ rb.x2 = BitVec.ofNat 64 (idx + 1)⌝ ∗
            ptsTo dataPtr dq data ∗ preIo
          post := fun _ rb' =>
            ⌜rb'.x0 = BitVec.ofNat 64 (idx + 1)⌝ ∗
            ptsTo dataPtr dq data ∗ postIo })
    (hcold : VerifiedLibraries.RustStd.Pure.findLastByte data 0x0a#8 = none →
      AbiCallOk onExit (pl.symAddr bufWriterWriteColdSym) ctx
        { stackNeed := innerStack
          pre := fun rb =>
            ⌜rb.x0 = reentrantPtr + 24#64 ∧ rb.x1 = dataPtr ∧ rb.x2 = BitVec.ofNat 64 data.length⌝ ∗
            BufWriterFields (reentrantPtr + 24#64) 0#64 bufPtr 0 ∗
            ptsTo dataPtr dq data ∗ preIo
          post := fun _ rb' =>
            ⌜rb'.x0 = 0#64 ∧ rb'.x1 = BitVec.ofNat 64 data.length⌝ ∗
            BufWriterFields (reentrantPtr + 24#64) 0#64 bufPtr 0 ∗
            ptsTo dataPtr dq data ∗ postIo }) :
    AbiCallOk onExit (pl.symAddr stdoutLockWriteSym) ctx
      (stdoutLockWriteUnbufSpec innerStack lockRefPtr reentrantPtr bufPtr dataPtr dqLock dq data preIo postIo) := by
  obtain ⟨hsym, hsym_fl, hven34, hven48, hven6c, hven224⟩ := hpl
  unfold stdoutLockWriteCode at hcode
  rw [hsym]
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [stdoutLockWriteUnbufSpec, BufWriterFields]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = lockRefPtr ∧ rb0.x1 = dataPtr ∧ rb0.x2 = BitVec.ofNat 64 data.length ∧
        0 < data.length ∧ data.length < 2 ^ 63 ∧ dataPtr.toNat + data.length ≤ 2 ^ 64⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (64 + innerStack) ∗
        ptsToU64 lockRefPtr dqLock reentrantPtr ∗
        ptsToU64 (reentrantPtr + 16#64) .full 0#64 ∗
        ptsToU64 (reentrantPtr + 24#64) .full 0#64 ∗
        ptsToU64 (reentrantPtr + 24#64 + 8#64) .full bufPtr ∗
        ptsToU64 (reentrantPtr + 24#64 + 16#64) .full 0#64 ∗
        ptsToU8 (reentrantPtr + 24#64 + 24#64) .full 0#8 ∗
        ptsTo dataPtr dq data ∗ preIo))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx2, hpos, hlt63, hbound⟩ => ?_)
  have hadd32 : reentrantPtr + 24#64 + 8#64 = reentrantPtr + 32#64 := by bv_omega
  have hadd40 : reentrantPtr + 24#64 + 16#64 = reentrantPtr + 40#64 := by bv_omega
  have hadd48 : reentrantPtr + 24#64 + 24#64 = reentrantPtr + 48#64 := by bv_omega
  simp only [hadd32, hadd40, hadd48]
  rw [← hx0]
  sym_stack_alloc 64
  sym_steps
  rw [hx1, hx2]
  dsimp only [memrchrSpec] at hmemrchr
  sym_call (hmemrchr)
  cases hfind : VerifiedLibraries.RustStd.Pure.findLastByte data 0x0a#8 with
  | some idx =>
    have hidx_lt : idx < data.length := (VerifiedLibraries.RustStd.Pure.findLastByte_some_props hfind).1
    have hneed : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 10#64)) = 0x0a#8 := by decide
    simp only [hneed, hfind, stdoutUnbufWrittenLen, Option.elim]
    simp only [← pure_sepConj_pure]
    apply Reaches.assert_pure (φ := rb_ret.x0 = 1#64) (by sep_frame); intro hret0
    apply Reaches.assert_pure (φ := rb_ret.x1 = BitVec.ofNat 64 idx) (by sep_frame); intro hret1
    rw [hret0, hret1]
    sym_steps
    rw [hsym_fl] at hflush
    dsimp only [BufWriterFields] at hflush
    sym_call (hflush)
    apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_frame); intro hfl0
    rw [hfl0]
    sym_steps
    have hpref_eq : BitVec.ofNat 64 idx + 1#64 = BitVec.ofNat 64 (idx + 1) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hpref_eq]
    sym_branch hhi
    · exfalso
      have h1 : (BitVec.ofNat 64 data.length).toNat < (BitVec.ofNat 64 (idx + 1)).toNat :=
        BitVec.lt_def.mp (of_decide_eq_true hhi)
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
      omega
    · sym_steps
      have hwp := hwritePrefix idx hfind
      sym_call (hwp)
      apply Reaches.assert_pure (φ := rb_ret.x0 = BitVec.ofNat 64 (idx + 1)) (by sep_frame); intro hwret
      rw [hwret]
      sym_steps
      have hne_0 : BitVec.ofNat 64 (idx + 1) ≠ 0#64 := by
        intro heq
        have := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
        simp at this
      sym_branch hcmn
      · sym_branch hcbz
        · exfalso; exact hne_0 (beq_iff_eq.mp hcbz)
        · sym_steps
          sym_branch hls
          · sym_steps
            sym_branch hlo
            · sym_steps
              sym_stack_free
              simp only [word64_readSlice_pair0_so, word64_readSlice_pair8_so]
              sym_ret!
            · exfalso; simp at hlo
          · exfalso; simp at hls
      · exfalso
        have heq : BitVec.ofNat 64 (idx + 1) + 1#64 = 0#64 := by
          simpa using hcmn
        have h0 := congrArg BitVec.toNat heq
        have hmod : (idx + 1) % 2 ^ 64 = idx + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h0
        rw [hmod] at h0; omega
  | none =>
    have hneed : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 10#64)) = 0x0a#8 := by decide
    simp only [hneed, hfind, stdoutUnbufWrittenLen, Option.elim]
    apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_frame); intro hret0
    rw [hret0]
    sym_steps
    sym_branch hhs
    · sym_steps
      have hcold' := hcold hfind
      dsimp only [BufWriterFields] at hcold'
      sym_call (hcold')
      simp only [← pure_sepConj_pure]
      apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_frame); intro hc0
      apply Reaches.assert_pure (φ := rb_ret.x1 = BitVec.ofNat 64 data.length) (by sep_frame); intro hc1
      rw [hc0, hc1]
      sym_steps
      sym_stack_free
      simp only [word64_readSlice_pair0_so, word64_readSlice_pair8_so]
      sym_ret!
    · exfalso; simp at hhs

/-! ## 2. `<&std::io::Stdout as Write>::write` (`420 B`) & `<std::io::Stdout as Write>::write` (`36 B`) -/

@[expose] def stdoutRefWriteCode (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded stdoutRefWriteAtom pl

instance instSepPersistentStdoutRefWriteCode (pl : LinkPlacement) :
    SepPersistent (stdoutRefWriteCode pl) := by
  unfold stdoutRefWriteCode; infer_instance

@[expose] def stdoutRefWritePlacementOk (pl : LinkPlacement) : Prop :=
  pl.symAddr stdoutRefWriteSym = pl.atomAddr stdoutRefWriteAtom.id ∧
  pl.veneerAt stdoutRefWriteAtom.id 0xc8 = none ∧
  pl.veneerAt stdoutRefWriteAtom.id 0xec = none ∧
  pl.veneerAt stdoutRefWriteAtom.id 0x114 = none

/-- Uncontended `ReentrantLock` header at `reentrantPtr` (unlocked: owner=0, state=0, count=0). -/
@[expose] def StdoutLockHeaderIdle (reentrantPtr : BitVec 64) : SepProp :=
  ⌜reentrantPtr.toNat % 8 = 0⌝ ∗
  ptsToU64 reentrantPtr .full 0#64 ∗
  ptsToU32 (reentrantPtr + 8#64) .full 0#32 ∗
  ptsToU32 (reentrantPtr + 12#64) .full 0#32

/-- Parametric `<&std::io::Stdout as Write>::write(selfRefPtr, dataPtr, dataLen)` (`420 B`). -/
@[expose] def stdoutRefWriteParamSpec (pl : LinkPlacement) (lockWriteStack : Nat)
    (selfRefPtr stdoutStructPtr reentrantPtr dataPtr tp tid : BitVec 64)
    (dqRef dqStd dqTp dqTid dqLse dq : Dfrac) (lseFlag : BitVec 8)
    (data : List (BitVec 8)) (retWritten : BitVec 64) (preBody postBody : SepProp) : AbiSpec where
  stackNeed := 96 + lockWriteStack
  pre := fun rb =>
    ⌜rb.x0 = selfRefPtr ∧ rb.x1 = dataPtr ∧ rb.x2 = BitVec.ofNat 64 data.length ∧ tid ≠ 0#64⌝ ∗
    ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗
    ptsToU64 stdoutStructPtr dqStd reentrantPtr ∗
    tpidrOwn dqTp tp ∗
    ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    StdoutLockHeaderIdle reentrantPtr ∗
    ptsTo dataPtr dq data ∗ preBody
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64 ∧ rb'.x1 = retWritten⌝ ∗
    ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗
    ptsToU64 stdoutStructPtr dqStd reentrantPtr ∗
    tpidrOwn dqTp tp ∗
    ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    StdoutLockHeaderIdle reentrantPtr ∗
    ptsTo dataPtr dq data ∗ postBody

#derive_abi_frames stdoutRefWriteParamSpec

@[fn_spec "_RNvXsf_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StdoutNtB7_5Write5write"]
theorem stdout_ref_write_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (lockWriteStack : Nat) (selfRefPtr stdoutStructPtr reentrantPtr dataPtr tp tid : BitVec 64)
    (dqRef dqStd dqTp dqTid dqLse dq : Dfrac) (lseFlag : BitVec 8)
    (data : List (BitVec 8)) (retWritten : BitVec 64) (preBody postBody : SepProp)
    (hpl : stdoutRefWritePlacementOk pl)
    (hcode : ctx ⊢ stdoutRefWriteCode pl)
    (hcas4 : AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq") ctx
      (aarch64Cas4AcqSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 0#32))
    (hswp4 : AbiCallOk onExit (pl.symAddr "__aarch64_swp4_rel") ctx
      (aarch64Swp4RelSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 1#32))
    (hlockWrite : ∀ lockRefPtr : BitVec 64,
      AbiCallOk onExit (pl.symAddr stdoutLockWriteSym) ctx
        { stackNeed := lockWriteStack
          pre := fun rb =>
            ⌜rb.x0 = lockRefPtr ∧ rb.x1 = dataPtr ∧ rb.x2 = BitVec.ofNat 64 data.length⌝ ∗
            ptsToU64 lockRefPtr .full reentrantPtr ∗ ptsTo dataPtr dq data ∗ preBody
          post := fun _ rb' =>
            ⌜rb'.x0 = 0#64 ∧ rb'.x1 = retWritten⌝ ∗
            ptsToU64 lockRefPtr .full reentrantPtr ∗ ptsTo dataPtr dq data ∗ postBody }) :
    AbiCallOk onExit (pl.symAddr stdoutRefWriteSym) ctx
      (stdoutRefWriteParamSpec pl lockWriteStack selfRefPtr stdoutStructPtr reentrantPtr dataPtr tp tid
        dqRef dqStd dqTp dqTid dqLse dq lseFlag data retWritten preBody postBody) := by
  obtain ⟨hsym, hven_c8, hven_ec, hven_114⟩ := hpl
  unfold stdoutRefWriteCode at hcode
  rw [hsym]
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [stdoutRefWriteParamSpec, StdoutLockHeaderIdle]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = selfRefPtr ∧ rb0.x1 = dataPtr ∧ rb0.x2 = BitVec.ofNat 64 data.length ∧ tid ≠ 0#64⌝ ∗
      (⌜reentrantPtr.toNat % 8 = 0⌝ ∗
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (96 + lockWriteStack) ∗
          ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗
          ptsToU64 stdoutStructPtr dqStd reentrantPtr ∗
          tpidrOwn dqTp tp ∗
          ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
          ptsToU64 reentrantPtr .full 0#64 ∗
          ptsToU32 (reentrantPtr + 8#64) .full 0#32 ∗
          ptsToU32 (reentrantPtr + 12#64) .full 0#32 ∗
          ptsTo dataPtr dq data ∗ preBody)))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx2, htid_ne0⟩ =>
      Reaches.pure_left fun hlock_al => ?_)
  have hlock8_al : (reentrantPtr + 8#64).toNat % 4 = 0 := by bv_omega
  rw [← hx0]
  sym_stack_alloc 96
  sym_steps
  sym_branch htid0
  · exfalso; exact htid_ne0 (beq_iff_eq.mp htid0)
  · sym_steps
    sym_branch howner_ne
    · sym_steps
      norm_regs
      sym_call (hcas4)
      simp only [← pure_sepConj_pure]
      apply Reaches.assert_pure (φ := rb_ret.x0 = (0#32).zeroExtend 64) (by sep_frame)
      intro hcas0
      rw [hcas0]
      sym_steps
      have hlw := hlockWrite (rb0.sp - 96#64 + 8#64)
      rw [hx1, hx2]
      sym_call (hlw)
      simp only [← pure_sepConj_pure]
      apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_frame); intro hl0
      apply Reaches.assert_pure (φ := rb_ret.x1 = retWritten) (by sep_frame); intro hl1
      rw [hl0, hl1]
      sym_steps
      norm_regs
      sym_call (hswp4)
      simp only [← pure_sepConj_pure]
      apply Reaches.assert_pure (φ := rb_ret.x0 = (1#32).zeroExtend 64) (by sep_frame)
      intro hswp1
      rw [hswp1]
      sym_steps
      sym_stack_free
      simp only [word64_readSlice_pair0_so, word64_readSlice_pair8_so]
      sym_ret!
    · exfalso; exact htid_ne0 (by simpa [bne_iff_ne] using howner_ne)

@[expose] def stdoutWriteCode (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded stdoutWriteAtom pl

instance instSepPersistentStdoutWriteCode (pl : LinkPlacement) :
    SepPersistent (stdoutWriteCode pl) := by
  unfold stdoutWriteCode; infer_instance

@[expose] def stdoutWritePlacementOk (pl : LinkPlacement) : Prop :=
  pl.symAddr stdoutWriteSym = pl.atomAddr stdoutWriteAtom.id ∧
  pl.veneerAt stdoutWriteAtom.id 0x14 = none

/-- Parametric `<std::io::Stdout as Write>::write(stdoutStructPtr, dataPtr, dataLen)` (`36 B`). -/
@[expose] def stdoutWriteParamSpec (pl : LinkPlacement) (lockWriteStack : Nat)
    (stdoutStructPtr reentrantPtr dataPtr tp tid : BitVec 64)
    (dqStd dqTp dqTid dqLse dq : Dfrac) (lseFlag : BitVec 8)
    (data : List (BitVec 8)) (retWritten : BitVec 64) (preBody postBody : SepProp) : AbiSpec where
  stackNeed := 128 + lockWriteStack
  pre := fun rb =>
    ⌜rb.x0 = stdoutStructPtr ∧ rb.x1 = dataPtr ∧ rb.x2 = BitVec.ofNat 64 data.length ∧ tid ≠ 0#64⌝ ∗
    ptsToU64 stdoutStructPtr dqStd reentrantPtr ∗
    tpidrOwn dqTp tp ∗
    ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    StdoutLockHeaderIdle reentrantPtr ∗
    ptsTo dataPtr dq data ∗ preBody
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64 ∧ rb'.x1 = retWritten⌝ ∗
    ptsToU64 stdoutStructPtr dqStd reentrantPtr ∗
    tpidrOwn dqTp tp ∗
    ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    StdoutLockHeaderIdle reentrantPtr ∗
    ptsTo dataPtr dq data ∗ postBody

#derive_abi_frames stdoutWriteParamSpec

@[fn_spec "_RNvXse_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_6StdoutNtB7_5Write5write"]
theorem stdout_write_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (lockWriteStack : Nat) (stdoutStructPtr reentrantPtr dataPtr tp tid : BitVec 64)
    (dqStd dqTp dqTid dqLse dq : Dfrac) (lseFlag : BitVec 8)
    (data : List (BitVec 8)) (retWritten : BitVec 64) (preBody postBody : SepProp)
    (hpl : stdoutWritePlacementOk pl)
    (hcode : ctx ⊢ stdoutWriteCode pl)
    (href : ∀ selfRefPtr : BitVec 64,
      AbiCallOk onExit (pl.symAddr stdoutRefWriteSym) ctx
        (stdoutRefWriteParamSpec pl lockWriteStack selfRefPtr stdoutStructPtr reentrantPtr dataPtr tp tid
          .full dqStd dqTp dqTid dqLse dq lseFlag data retWritten preBody postBody)) :
    AbiCallOk onExit (pl.symAddr stdoutWriteSym) ctx
      (stdoutWriteParamSpec pl lockWriteStack stdoutStructPtr reentrantPtr dataPtr tp tid
        dqStd dqTp dqTid dqLse dq lseFlag data retWritten preBody postBody) := by
  obtain ⟨hsym, hven14⟩ := hpl
  unfold stdoutWriteCode at hcode
  rw [hsym]
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [stdoutWriteParamSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = stdoutStructPtr ∧ rb0.x1 = dataPtr ∧ rb0.x2 = BitVec.ofNat 64 data.length ∧ tid ≠ 0#64⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (128 + lockWriteStack) ∗
        ptsToU64 stdoutStructPtr dqStd reentrantPtr ∗
        tpidrOwn dqTp tp ∗
        ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        StdoutLockHeaderIdle reentrantPtr ∗
        ptsTo dataPtr dq data ∗ preBody))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx2, htid_ne0⟩ => ?_)
  sym_stack_alloc 32
  sym_steps
  have hcall := href (rb0.sp - 32#64 + 8#64)
  dsimp only [stdoutRefWriteParamSpec] at hcall
  rw [hx0, hx1, hx2]
  sym_call (hcall)
  sym_steps
  sym_stack_free
  sym_ret!

end

end VerifiedLibraries.RustStd

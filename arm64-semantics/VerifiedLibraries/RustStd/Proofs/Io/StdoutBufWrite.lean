/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Proofs.Leaves.Memmove
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
import ProofLib.Pure.Bytes

/-!
# Parametric `BufWriter<StdoutRaw>` Proofs (`VerifiedLibraries.RustStd.Proofs.Io.StdoutBufWrite`)

Placement-generic `AtomSep` specifications for `BufWriter<StdoutRaw>` flushing and cold-path
writes in `std`, parameterized over any full-write `write(1, ptr, len)` contract:
1. `BufWriter<StdoutRaw>::flush_buf` (`404 B`)
2. `BufWriter<StdoutRaw>::write_cold` (`304 B`)
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.MuslRust

/-! ## Atom Aliases & Private Helpers -/

public abbrev bufWriterFlushBufParamAtom : CodeAtom :=
  std_fs_env_io_rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom

public abbrev bufWriterWriteColdAtom : CodeAtom :=
  rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE10write_coldBaAtom

private theorem word64_readSlice_pair0_buf (a b : BitVec 64) :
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

private theorem word64_readSlice_pair8_buf (a b : BitVec 64) :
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

/-! ## Shared Specs & State Predicates -/

public section

abbrev bufWriterFlushBufSym : String :=
  "_RNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBa_"

abbrev bufWriterWriteColdSym : String :=
  "_RNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE10write_coldBa_"

/-- Parametric full-write contract for `write(1, bufPtr, data.length)` returning `data.length`. -/
@[expose] def stdoutWriteFd1FullSpec (writeStack : Nat) (bufPtr : BitVec 64) (dq : Dfrac)
    (data : List (BitVec 8)) (preIo postIo : SepProp) : AbiSpec where
  stackNeed := writeStack
  pre := fun rb =>
    ⌜rb.x0.truncate 32 = 1#32 ∧ rb.x1 = bufPtr ∧ rb.x2 = BitVec.ofNat 64 data.length ∧
      0 < data.length ∧ data.length < 2 ^ 63⌝ ∗
    ptsTo bufPtr dq data ∗ preIo
  post := fun _ rb' =>
    ⌜rb'.x0 = BitVec.ofNat 64 data.length⌝ ∗
    ptsTo bufPtr dq data ∗ postIo

#derive_abi_frames stdoutWriteFd1FullSpec

/-- `BufWriter<StdoutRaw>` struct fields at `bwPtr`:
    `[+0x00] = cap`, `[+0x08] = bufPtr`, `[+0x10] = bufLen`, `[+0x18] = panicked (0#8)`. -/
@[expose] def BufWriterFields (bwPtr cap bufPtr : BitVec 64) (bufLen : Nat) : SepProp :=
  ptsToU64 bwPtr .full cap ∗
  ptsToU64 (bwPtr + 8#64) .full bufPtr ∗
  ptsToU64 (bwPtr + 16#64) .full (BitVec.ofNat 64 bufLen) ∗
  ptsToU8 (bwPtr + 24#64) .full 0#8

/-! ## 1. `BufWriter<StdoutRaw>::flush_buf` (`404 B`) -/

@[expose] def bufWriterFlushBufParamCode (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded bufWriterFlushBufParamAtom pl

instance instSepPersistentBufWriterFlushBufParamCode (pl : LinkPlacement) :
    SepPersistent (bufWriterFlushBufParamCode pl) := by
  unfold bufWriterFlushBufParamCode; infer_instance

@[expose] def bufWriterFlushBufParamPlacementOk (pl : LinkPlacement) : Prop :=
  pl.symAddr bufWriterFlushBufSym = pl.atomAddr bufWriterFlushBufParamAtom.id ∧
  pl.veneerAt bufWriterFlushBufParamAtom.id 0x64 = none ∧
  pl.veneerAt bufWriterFlushBufParamAtom.id 0xfc = none

/-- Parametric `BufWriter<StdoutRaw>::flush_buf(bwPtr)`:
    - when `bufBs = []`, returns `0#64` (`Ok(())`) with zero syscalls;
    - when `0 < bufBs.length < 2^63`, writes all `bufBs` via `write(1, bufPtr, bufBs.length)`,
      calls `memmove(bufPtr, bufPtr + bufBs.length, 0)`, clears `[bwPtr + 16] = 0`, and returns `0#64`. -/
@[expose] def bufWriterFlushBufParamSpec (writeStack : Nat) (bwPtr cap bufPtr : BitVec 64)
    (bufBs : List (BitVec 8)) (preIo postIo : SepProp) : AbiSpec where
  stackNeed := 112 + writeStack
  pre := fun rb =>
    ⌜rb.x0 = bwPtr ∧ bufBs.length < 2 ^ 63 ∧ bufPtr.toNat + bufBs.length ≤ 2 ^ 64 ∧
      (bufBs = [] → preIo = postIo)⌝ ∗
    BufWriterFields bwPtr cap bufPtr bufBs.length ∗
    ptsTo bufPtr .full bufBs ∗ preIo
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    BufWriterFields bwPtr cap bufPtr 0 ∗
    ptsTo bufPtr .full bufBs ∗ postIo

#derive_abi_frames bufWriterFlushBufParamSpec

@[fn_spec "_RNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBa_"]
theorem buf_writer_flush_buf_param_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (writeStack : Nat) (bwPtr cap bufPtr : BitVec 64) (bufBs : List (BitVec 8))
    (preIo postIo : SepProp)
    (hpl : bufWriterFlushBufParamPlacementOk pl)
    (hcode : ctx ⊢ bufWriterFlushBufParamCode pl)
    (hwrite : 0 < bufBs.length →
      AbiCallOk onExit (pl.symAddr "write") ctx
        (stdoutWriteFd1FullSpec writeStack bufPtr .full bufBs preIo postIo))
    (hmemmove : 0 < bufBs.length →
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec bufPtr bufBs 0 bufBs.length)) :
    AbiCallOk onExit (pl.symAddr bufWriterFlushBufSym) ctx
      (bufWriterFlushBufParamSpec writeStack bwPtr cap bufPtr bufBs preIo postIo) := by
  obtain ⟨hsym, hven64, hvenfc⟩ := hpl
  unfold bufWriterFlushBufParamCode at hcode
  rw [hsym]
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [bufWriterFlushBufParamSpec, BufWriterFields]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = bwPtr ∧ bufBs.length < 2 ^ 63 ∧ bufPtr.toNat + bufBs.length ≤ 2 ^ 64 ∧
        (bufBs = [] → preIo = postIo)⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (112 + writeStack) ∗
        ptsToU64 bwPtr .full cap ∗
        ptsToU64 (bwPtr + 8#64) .full bufPtr ∗
        ptsToU64 (bwPtr + 16#64) .full (BitVec.ofNat 64 bufBs.length) ∗
        ptsToU8 (bwPtr + 24#64) .full 0#8 ∗
        ptsTo bufPtr .full bufBs ∗ preIo))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hlt63, hbound, hnil⟩ => ?_)
  rw [← hx0]
  sym_stack_alloc 112
  sym_steps
  sym_branch hlen0
  · -- `bufBs.length = 0`
    have hbnil : bufBs = [] := by
      have h0 : (BitVec.ofNat 64 bufBs.length).toNat = 0 := by
        simpa using congrArg BitVec.toNat (beq_iff_eq.mp hlen0)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h0
      exact List.eq_nil_of_length_eq_zero h0
    subst hbnil
    rw [hnil rfl]
    sym_steps
    sym_stack_free
    simp only [word64_readSlice_pair0_buf, word64_readSlice_pair8_buf]
    sym_ret!
  · -- `bufBs.length > 0`
    have hpos : 0 < bufBs.length := by
      by_cases hz : bufBs.length = 0
      · exfalso; simp [hz] at hlen0
      · omega
    have hw := hwrite hpos
    dsimp only [stdoutWriteFd1FullSpec] at hw
    sym_steps
    sym_call (hw)
    apply Reaches.assert_pure (φ := rb_ret.x0 = BitVec.ofNat 64 bufBs.length) (by sep_frame)
    intro hret0
    rw [hret0]
    sym_steps
    have hne_0 : BitVec.ofNat 64 bufBs.length ≠ 0#64 := by
      intro heq
      have := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      have h0 : bufBs.length = 0 := by simpa using this
      omega
    sym_branch hcmn
    · exfalso
      have heq : BitVec.ofNat 64 bufBs.length + 1#64 = 0#64 := beq_iff_eq.mp hcmn
      have h0 := congrArg BitVec.toNat heq
      have hmod : bufBs.length % 2 ^ 64 = bufBs.length := Nat.mod_eq_of_lt (by omega)
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h0
      rw [hmod] at h0; omega
    · sym_steps
      sym_branch hls
      · sym_branch hlo
        · exfalso; simp at hlo
        · sym_steps
          have hmm := hmemmove hpos
          dsimp only [memmoveInBufSpec] at hmm
          sym_call (hmm)
          sym_steps
          sym_stack_free
          simp only [word64_readSlice_pair0_buf, word64_readSlice_pair8_buf]
          sym_ret!
      · exfalso; simp at hls

/-! ## 2. `BufWriter<StdoutRaw>::write_cold` (`304 B`) -/

@[expose] def bufWriterWriteColdCode (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded bufWriterWriteColdAtom pl

instance instSepPersistentBufWriterWriteColdCode (pl : LinkPlacement) :
    SepPersistent (bufWriterWriteColdCode pl) := by
  unfold bufWriterWriteColdCode; infer_instance

@[expose] def bufWriterWriteColdPlacementOk (pl : LinkPlacement) : Prop :=
  pl.symAddr bufWriterWriteColdSym = pl.atomAddr bufWriterWriteColdAtom.id ∧
  pl.symAddr bufWriterFlushBufSym = pl.atomAddr bufWriterFlushBufParamAtom.id ∧
  pl.veneerAt bufWriterWriteColdAtom.id 0x34 = none ∧
  pl.veneerAt bufWriterWriteColdAtom.id 0x70 = none ∧
  pl.veneerAt bufWriterWriteColdAtom.id 0xa4 = none

/-- Direct-bypass path of `BufWriter<StdoutRaw>::write_cold(bwPtr, dataPtr, data.length)`:
    when `cap.toNat ≤ data.length` (e.g. `cap = 0`, or large write `≥ cap`), flushes any buffered
    bytes via `flush_buf` (if `data.length > cap - bufBs.length`), then calls
    `write(1, dataPtr, data.length)` directly and returns `(0#64, data.length)` (`Ok(data.length)`). -/
@[expose] def bufWriterWriteColdBypassSpec (flushStack writeStack : Nat)
    (bwPtr cap bufPtr dataPtr : BitVec 64) (dq : Dfrac)
    (bufBs data : List (BitVec 8)) (preIo midIo postIo : SepProp) : AbiSpec where
  stackNeed := 48 + max flushStack writeStack
  pre := fun rb =>
    ⌜rb.x0 = bwPtr ∧ rb.x1 = dataPtr ∧ rb.x2 = BitVec.ofNat 64 data.length ∧
      0 < data.length ∧ data.length < 2 ^ 63 ∧
      bufBs.length ≤ cap.toNat ∧ cap.toNat ≤ data.length ∧
      (bufBs = [] → preIo = midIo)⌝ ∗
    BufWriterFields bwPtr cap bufPtr bufBs.length ∗
    ptsTo bufPtr .full bufBs ∗
    ptsTo dataPtr dq data ∗ preIo
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64 ∧ rb'.x1 = BitVec.ofNat 64 data.length⌝ ∗
    BufWriterFields bwPtr cap bufPtr 0 ∗
    ptsTo bufPtr .full bufBs ∗
    ptsTo dataPtr dq data ∗ postIo

#derive_abi_frames bufWriterWriteColdBypassSpec

@[fn_spec "_RNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE10write_coldBa_"]
theorem buf_writer_write_cold_bypass_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (flushStack writeStack : Nat) (bwPtr cap bufPtr dataPtr : BitVec 64) (dq : Dfrac)
    (bufBs data : List (BitVec 8)) (preIo midIo postIo : SepProp)
    (hpl : bufWriterWriteColdPlacementOk pl)
    (hcode : ctx ⊢ bufWriterWriteColdCode pl)
    (hflush : AbiCallOk onExit (pl.symAddr bufWriterFlushBufSym) ctx
      { stackNeed := flushStack
        pre := fun rb =>
          ⌜rb.x0 = bwPtr⌝ ∗
          BufWriterFields bwPtr cap bufPtr bufBs.length ∗
          ptsTo bufPtr .full bufBs ∗ preIo
        post := fun _ rb' =>
          ⌜rb'.x0 = 0#64⌝ ∗
          BufWriterFields bwPtr cap bufPtr 0 ∗
          ptsTo bufPtr .full bufBs ∗ midIo })
    (hwrite : AbiCallOk onExit (pl.symAddr "write") ctx
      (stdoutWriteFd1FullSpec writeStack dataPtr dq data midIo postIo)) :
    AbiCallOk onExit (pl.symAddr bufWriterWriteColdSym) ctx
      (bufWriterWriteColdBypassSpec flushStack writeStack bwPtr cap bufPtr dataPtr dq bufBs data preIo midIo postIo) := by
  obtain ⟨hsym, hsym_fl, hven34, hven70, hvena4⟩ := hpl
  unfold bufWriterWriteColdCode at hcode
  rw [hsym]
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [bufWriterWriteColdBypassSpec, BufWriterFields]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = bwPtr ∧ rb0.x1 = dataPtr ∧ rb0.x2 = BitVec.ofNat 64 data.length ∧
        0 < data.length ∧ data.length < 2 ^ 63 ∧
        bufBs.length ≤ cap.toNat ∧ cap.toNat ≤ data.length ∧
        (bufBs = [] → preIo = midIo)⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (48 + max flushStack writeStack) ∗
        ptsToU64 bwPtr .full cap ∗
        ptsToU64 (bwPtr + 8#64) .full bufPtr ∗
        ptsToU64 (bwPtr + 16#64) .full (BitVec.ofNat 64 bufBs.length) ∗
        ptsToU8 (bwPtr + 24#64) .full 0#8 ∗
        ptsTo bufPtr .full bufBs ∗ ptsTo dataPtr dq data ∗ preIo))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx2, hpos, hlt63, hble, hcaple, hnil⟩ => ?_)
  have hdata_toNat : (BitVec.ofNat 64 data.length).toNat = data.length := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hbuf_toNat : (BitVec.ofNat 64 bufBs.length).toNat = bufBs.length := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hcap_sub : (cap - BitVec.ofNat 64 bufBs.length).toNat = cap.toNat - bufBs.length := by
    rw [BitVec.toNat_sub, hbuf_toNat]; omega
  rw [← hx0]
  sym_stack_alloc 48
  sym_steps
  sym_branch hls
  · -- `data.length ≤ cap - bufBs.length` => `bufBs.length = 0` and `cap = data.length`
    have hle_rem : data.length ≤ cap.toNat - bufBs.length := by
      have h1 : BitVec.ofNat 64 data.length ≤ cap - BitVec.ofNat 64 bufBs.length := by
        rw [hx2] at hls; exact of_decide_eq_true hls
      have h2 := BitVec.le_def.mp h1
      rw [hdata_toNat, hcap_sub] at h2; exact h2
    have hbnil : bufBs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hbnil
    rw [hnil rfl]
    sym_steps
    sym_branch hhs
    · -- `data.length ≥ cap`: direct `write(1, dataPtr, data.length)`
      sym_steps
      rw [hx1, hx2]
      have hsp_w : writeStack ≤ max flushStack writeStack := Nat.le_max_right _ _
      sym_call (hwrite)
      apply Reaches.assert_pure (φ := rb_ret.x0 = BitVec.ofNat 64 data.length) (by sep_frame)
      intro hret0
      rw [hret0]
      sym_steps
      sym_branch hcmn
      · exfalso
        have heq : BitVec.ofNat 64 data.length + 1#64 = 0#64 := beq_iff_eq.mp hcmn
        have h0 := congrArg BitVec.toNat heq
        have hmod : data.length % 2 ^ 64 = data.length := Nat.mod_eq_of_lt (by omega)
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h0
        rw [hmod] at h0; omega
      · sym_steps
        sym_stack_free
        sym_ret!
    · exfalso
      have hlt : data.length < cap.toNat := by
        rw [hx2] at hhs
        have h1 : ¬(cap ≤ BitVec.ofNat 64 data.length) := by simpa using hhs
        have h2 : BitVec.ofNat 64 data.length < cap := BitVec.not_le.mp h1
        have h3 := BitVec.lt_def.mp h2
        rw [hdata_toNat] at h3; exact h3
      omega
  · -- `data.length > cap - bufBs.length`: flush first, then direct `write(1, dataPtr, data.length)`
    sym_steps
    rw [hx0]
    rw [hsym_fl] at hflush
    change AbiCallOk onExit (pl.atomAddr std_fs_env_io_rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtomId) _ _ at hflush
    dsimp only [BufWriterFields] at hflush
    sym_call (hflush)
    apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_frame)
    intro hfl0
    rw [hfl0]
    sym_steps
    sym_branch hhs
    · sym_steps
      rw [hx1, hx2]
      sym_call (hwrite)
      apply Reaches.assert_pure (φ := rb_ret.x0 = BitVec.ofNat 64 data.length) (by sep_frame)
      intro hret0
      rw [hret0]
      sym_steps
      sym_branch hcmn
      · exfalso
        have heq : BitVec.ofNat 64 data.length + 1#64 = 0#64 := beq_iff_eq.mp hcmn
        have h0 := congrArg BitVec.toNat heq
        have hmod : data.length % 2 ^ 64 = data.length := Nat.mod_eq_of_lt (by omega)
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h0
        rw [hmod] at h0; omega
      · sym_steps
        sym_stack_free
        sym_ret!
    · exfalso
      have hlt : data.length < cap.toNat := by
        rw [hx2] at hhs
        have h1 : ¬(cap ≤ BitVec.ofNat 64 data.length) := by simpa using hhs
        have h2 : BitVec.ofNat 64 data.length < cap := BitVec.not_le.mp h1
        have h3 := BitVec.lt_def.mp h2
        rw [hdata_toNat] at h3; exact h3
      omega

end

end VerifiedLibraries.RustStd

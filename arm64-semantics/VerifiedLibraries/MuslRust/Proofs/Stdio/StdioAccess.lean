/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Proofs.Strings.StrBasic
public import VerifiedLibraries.MuslRust.Proofs.Stdio.FileInv
public import VerifiedLibraries.MuslRust.Proofs.Stdio.StdioBasic
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms

set_option autoImplicit false

/-!
# Musl Locked `FILE` Accessors, `fputs`, `fwrite`, & `__fmodeflags`

Machine-code correctness proofs for 7 musl 1.2.5 stdio functions in
`VerifiedLibraries/MuslRust/Generated/MuslRustAtoms.lean`:
- `clearerr` (21 insns, 32B stack), `feof` (`iO_feof_unlocked`, 19 insns, 32B stack),
  `ferror` (`iO_ferror_unlocked`, 19 insns, 32B stack), `fileno` (23 insns, 32B stack)
  — each proved uniformly across unlocked (`lock < 0`), unowned (`lock = 0`), and
  re-entrant (`lock = tid`) stream lock states
- `fwrite` (38 insns, 64B stack, parametric over `__fwritex`)
- `fputs` (19 insns, 48B stack, calling `strlen` + `fwrite`)
- `__fmodeflags` (42 insns, 32B stack, calling `strchr`)
-/

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure

namespace VerifiedLibraries.MuslRust

/-! ## 1. Pure Models & Public Specifications -/

public section

/-- Valid single-threaded musl `FILE->lock` state: either disabled (`lock < 0`),
    unowned (`lock = 0`), or already held by the current thread (`lock = tid`). -/
@[expose] def ValidFileLock (tid lock : BitVec 32) : Prop :=
  lock.getLsbD 31 = true ∨ lock = 0#32 ∨ lock = tid

/-- Pure Linux `open(2)` flags computed by musl `__fmodeflags(mode)`. -/
@[expose] def fmodeflagsPure (mode : List (BitVec 8)) : BitVec 32 :=
  let b0 := mode.getD 0 0#8
  let f0 : BitVec 32 :=
    if (bytesFindIdx (mode ++ [0#8]) 0x2b#8).isSome then 2#32
    else if b0 = 0x72#8 then 0#32 else 1#32
  let f1 : BitVec 32 := if (bytesFindIdx (mode ++ [0#8]) 0x78#8).isSome then f0 ||| 0x80#32 else f0
  let f2 : BitVec 32 := if (bytesFindIdx (mode ++ [0#8]) 0x65#8).isSome then f1 ||| 0x80000#32 else f1
  if b0 = 0x72#8 then f2
  else if b0 = 0x77#8 then f2 ||| 0x240#32
  else if b0 = 0x61#8 then f2 ||| 0x440#32
  else f2 ||| 0x40#32

/-- `AbiSpec` for `clearerr(f)` across all `ValidFileLock` states (clears `F_EOF | F_ERR`). -/
@[expose] def clearerrSpec (tp f : BitVec 64) (dqTid : Dfrac)
    (tid lock flags : BitVec 32) : AbiSpec where
  stackNeed := 32
  pre rb :=
    ⌜rb.x0 = f ∧ ValidMuslTid tid ∧ ValidFileLock tid lock ∧
      (f + 0x8c#64).toNat % 4 = 0 ∧ (f + 0x8c#64).toNat + 4 ≤ 2 ^ 64⌝ ∗
    muslTlsTidPtsTo tp dqTid tid ∗
    ptsTo f .full (leBytes32 flags) ∗
    ptsTo (f + 0x8c#64) .full (leBytes32 lock)
  post _ _ :=
    muslTlsTidPtsTo tp dqTid tid ∗
    ptsTo f .full (leBytes32 (flags &&& 0xffffffcf#32)) ∗
    ptsTo (f + 0x8c#64) .full (leBytes32 lock)

/-- `AbiSpec` for `feof(f) -> int` across all `ValidFileLock` states. -/
@[expose] def feofSpec (tp f : BitVec 64) (dqTid dqF : Dfrac)
    (tid lock flags : BitVec 32) : AbiSpec where
  stackNeed := 32
  pre rb :=
    ⌜rb.x0 = f ∧ ValidMuslTid tid ∧ ValidFileLock tid lock ∧
      (f + 0x8c#64).toNat % 4 = 0 ∧ (f + 0x8c#64).toNat + 4 ≤ 2 ^ 64⌝ ∗
    muslTlsTidPtsTo tp dqTid tid ∗
    ptsTo f dqF (leBytes32 flags) ∗
    ptsTo (f + 0x8c#64) .full (leBytes32 lock)
  post _ rb' :=
    ⌜rb'.x0 = if (flags &&& muslF_EOF) ≠ 0#32 then 1#64 else 0#64⌝ ∗
    muslTlsTidPtsTo tp dqTid tid ∗
    ptsTo f dqF (leBytes32 flags) ∗
    ptsTo (f + 0x8c#64) .full (leBytes32 lock)

/-- `AbiSpec` for `ferror(f) -> int` across all `ValidFileLock` states. -/
@[expose] def ferrorSpec (tp f : BitVec 64) (dqTid dqF : Dfrac)
    (tid lock flags : BitVec 32) : AbiSpec where
  stackNeed := 32
  pre rb :=
    ⌜rb.x0 = f ∧ ValidMuslTid tid ∧ ValidFileLock tid lock ∧
      (f + 0x8c#64).toNat % 4 = 0 ∧ (f + 0x8c#64).toNat + 4 ≤ 2 ^ 64⌝ ∗
    muslTlsTidPtsTo tp dqTid tid ∗
    ptsTo f dqF (leBytes32 flags) ∗
    ptsTo (f + 0x8c#64) .full (leBytes32 lock)
  post _ rb' :=
    ⌜rb'.x0 = if (flags &&& muslF_ERR) ≠ 0#32 then 1#64 else 0#64⌝ ∗
    muslTlsTidPtsTo tp dqTid tid ∗
    ptsTo f dqF (leBytes32 flags) ∗
    ptsTo (f + 0x8c#64) .full (leBytes32 lock)

/-- `AbiSpec` for `fileno(f) -> int` across all `ValidFileLock` states (sets `errno = EBADF` on `fd < 0`). -/
@[expose] def filenoSpec (tp f : BitVec 64) (dqF : Dfrac)
    (tid lock fd oldErrno : BitVec 32) : AbiSpec where
  stackNeed := 32
  pre rb :=
    ⌜rb.x0 = f ∧ ValidMuslTid tid ∧ ValidFileLock tid lock ∧
      (f + 0x8c#64).toNat % 4 = 0 ∧ (f + 0x8c#64).toNat + 4 ≤ 2 ^ 64⌝ ∗
    muslTlsTidPtsTo tp .discarded tid ∗
    ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗
    ptsTo (f + 0x78#64) dqF (leBytes32 fd) ∗
    ptsTo (f + 0x8c#64) .full (leBytes32 lock)
  post _ rb' :=
    ⌜rb'.x0 = if fd.getLsbD 31 then 0xffffffff#64 else BitVec.zeroExtend 64 fd⌝ ∗
    muslTlsTidPtsTo tp .discarded tid ∗
    ptsTo (tp - 0xa4#64) .full (leBytes32 (if fd.getLsbD 31 then 9#32 else oldErrno)) ∗
    ptsTo (f + 0x78#64) dqF (leBytes32 fd) ∗
    ptsTo (f + 0x8c#64) .full (leBytes32 lock)

/-- Abstract `AbiSpec` for `__fwritex(src, len, f) -> size_t` parameterized by stream/buffer resources. -/
@[expose] def fwritexCallSpec (src len f written : BitVec 64) (stackN : Nat)
    (P Q : SepProp) : AbiSpec where
  stackNeed := stackN
  pre rb := ⌜rb.x0 = src ∧ rb.x1 = len ∧ rb.x2 = f⌝ ∗ P
  post _ rb' := ⌜rb'.x0 = written⌝ ∗ Q

/-- `AbiSpec` for `fwrite(ptr, size, nmemb, f) -> size_t` across all `ValidFileLock` states,
    delegating the locked write body to `__fwritex`. -/
@[expose] def fwriteSpec (tp ptr size nmemb f written : BitVec 64) (dqTid : Dfrac)
    (tid lock : BitVec 32) (fwxStack : Nat) (P Q : SepProp) : AbiSpec where
  stackNeed := 64 + fwxStack
  pre rb :=
    ⌜rb.x0 = ptr ∧ rb.x1 = size ∧ rb.x2 = nmemb ∧ rb.x3 = f ∧
      ValidMuslTid tid ∧ ValidFileLock tid lock ∧
      (f + 0x8c#64).toNat % 4 = 0 ∧ (f + 0x8c#64).toNat + 4 ≤ 2 ^ 64⌝ ∗
    muslTlsTidPtsTo tp dqTid tid ∗
    ptsTo (f + 0x8c#64) .full (leBytes32 lock) ∗
    P
  post _ rb' :=
    let total := size * nmemb
    let ret := if written = total then (if size = 0#64 then 0#64 else nmemb) else written / size
    ⌜rb'.x0 = ret⌝ ∗
    muslTlsTidPtsTo tp dqTid tid ∗
    ptsTo (f + 0x8c#64) .full (leBytes32 lock) ∗
    Q

/-- `AbiSpec` for `fputs(s, f) -> int` (calls `strlen` + `fwrite`), returning `0` on full write
    and `-1` (`0xffffffff#64`) on short write. -/
@[expose] def fputsSpec (sPtr f written : BitVec 64) (dqS : Dfrac) (s pad : List (BitVec 8))
    (fwStack : Nat) (P Q : SepProp) : AbiSpec where
  stackNeed := 48 + fwStack
  pre rb :=
    ⌜rb.x0 = sPtr ∧ rb.x1 = f⌝ ∗
    cstrPaddedPtsTo sPtr dqS s pad ∗
    P
  post _ rb' :=
    ⌜rb'.x0 = if written = BitVec.ofNat 64 s.length then 0#64 else 0xffffffff#64⌝ ∗
    cstrPaddedPtsTo sPtr dqS s pad ∗
    Q

/-- `AbiSpec` for `__fmodeflags(mode) -> int` (calls `strchr` 3 times). -/
@[expose] def fmodeflagsSpec (ptr : BitVec 64) (dq : Dfrac) (mode pad : List (BitVec 8)) : AbiSpec where
  stackNeed := 96
  pre rb :=
    ⌜rb.x0 = ptr⌝ ∗
    cstrPaddedPtsTo ptr dq mode pad
  post _ rb' :=
    ⌜rb'.x0 = BitVec.zeroExtend 64 (fmodeflagsPure mode)⌝ ∗
    cstrPaddedPtsTo ptr dq mode pad

end

/-! ## 2. Pure BitVec Helpers -/

private theorem leBytes32_len_sa (v : BitVec 32) : (leBytes32 v).length = 4 := by simp [leBytes32]

private theorem trunc32_and_imm (a : BitVec 32) (m : BitVec 64) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 a &&& m) = a &&& BitVec.truncate 32 m := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.truncate, BitVec.zeroExtend, hi]

private theorem trunc32_or_imm_sa (a : BitVec 32) (m : BitVec 64) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 a ||| m) = a ||| BitVec.truncate 32 m := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.truncate, BitVec.zeroExtend, hi]

private theorem ubfx_bit_eq (flags mask : BitVec 32) (k : Nat) (hk : k < 32)
    (hmask : ∀ j : Fin 32, mask.getLsbD j.val = decide (j.val = k)) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        (BitVec.zeroExtend 64 flags >>> k &&& BitVec.ofNat 64 (Nat.shiftLeft 1 1 - 1))) =
      if (flags &&& mask) ≠ 0#32 then 1#64 else 0#64 := by
  by_cases hbit : flags.getLsbD k = true
  · have hne : (flags &&& mask) ≠ 0#32 := by
      intro h0
      have := congrArg (fun v : BitVec 32 => v.getLsbD k) h0
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, hbit, hmask ⟨k, hk⟩, decide_true, Bool.and_true] at this
      exact absurd this (by decide)
    simp [hne]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases hi0 : i = 0
    · subst hi0
      have hk64 : k < 64 := by omega
      simp [hk64, hbit]
    · have h1 : (1#64 : BitVec 64).getLsbD i = false := by
        have : ∀ j : Fin 64, j.val ≠ 0 → (1#64 : BitVec 64).getLsbD j.val = false := by decide
        exact this ⟨i, hi⟩ hi0
      rw [h1]
      simp [hi0]
  · have hbf : flags.getLsbD k = false := by cases hf : flags.getLsbD k <;> simp_all
    have heq : (flags &&& mask) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, hmask ⟨i, hi⟩]
      by_cases hik : i = k
      · subst hik; rw [hbf]; rfl
      · simp [hik]
    simp [heq]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases hi0 : i = 0
    · subst hi0
      have hk64 : k < 64 := by omega
      simp [hk64, hbf]
    · simp [hi0]

private theorem mov_w_zext (v : BitVec 32) :
    BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 v)) =
      BitVec.zeroExtend 64 v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases h32 : i < 32
  · simp [BitVec.truncate, BitVec.zeroExtend, h32, hi]
  · simp [BitVec.truncate, BitVec.zeroExtend, hi]

private theorem mask_eof_bits (j : Fin 32) : muslF_EOF.getLsbD j.val = decide (j.val = 4) := by
  unfold muslF_EOF; revert j; decide

private theorem mask_err_bits (j : Fin 32) : muslF_ERR.getLsbD j.val = decide (j.val = 5) := by
  unfold muslF_ERR; revert j; decide

private theorem bit31_zext (v : BitVec 32) :
    (BitVec.zeroExtend 64 v).getLsbD 31 = v.getLsbD 31 := by
  simp [BitVec.zeroExtend]

private theorem reaches_perm_tail_sa {onExit pc} {A B C : SepProp} {Q : BitVec 64 → SepProp} {rb : MachineRegs}
    (hr : Reaches onExit pc (A ∗ regsOwn rb ∗ C) Q) (h : B ⊢ C) :
    Reaches onExit pc (A ∗ regsOwn rb ∗ B) Q :=
  Reaches.mono_pre (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl h)) hr

private theorem word64OfBytesLE_pair_0_sa (a b : BitVec 64) :
    word64OfBytesLE (readSlice (leBytes64 a ++ leBytes64 b) 0 16) 0 = a := by
  have h16 : (leBytes64 a ++ leBytes64 b).length = 16 := by simp [leBytes64]
  have hrd : readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
    simp [readSlice, List.take_of_length_le (Nat.le_of_eq h16)]
  rw [hrd]
  have hget : ∀ k < 8, (leBytes64 a ++ leBytes64 b).getD k 0#8 = (leBytes64 a).getD k 0#8 := fun k hk => by
    have h8 : (leBytes64 a).length = 8 := by simp [leBytes64]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : k < (leBytes64 a).length)]
  have heq : word64OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = word64OfBytesLE (leBytes64 a) 0 := by
    unfold word64OfBytesLE word32OfBytesLE
    simp only [Nat.zero_add,
      hget 0 (by decide), hget 1 (by decide), hget 2 (by decide), hget 3 (by decide),
      hget 4 (by decide), hget 5 (by decide), hget 6 (by decide), hget 7 (by decide)]
  rw [heq]; exact word64OfBytesLE_leBytes64 a

private theorem word64OfBytesLE_pair_8_sa (a b : BitVec 64) :
    word64OfBytesLE (readSlice (leBytes64 a ++ leBytes64 b) 0 16) 8 = b := by
  have h16 : (leBytes64 a ++ leBytes64 b).length = 16 := by simp [leBytes64]
  have hrd : readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
    simp [readSlice, List.take_of_length_le (Nat.le_of_eq h16)]
  rw [hrd]
  have hget : ∀ k < 8, (leBytes64 a ++ leBytes64 b).getD (8 + k) 0#8 = (leBytes64 b).getD k 0#8 := fun k hk => by
    have h8 : (leBytes64 a).length = 8 := by simp [leBytes64]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : (leBytes64 a).length ≤ 8 + k), h8]
  have heq : word64OfBytesLE (leBytes64 a ++ leBytes64 b) 8 = word64OfBytesLE (leBytes64 b) 0 := by
    unfold word64OfBytesLE word32OfBytesLE
    rw [show 8 + 4 + 3 = 8 + 7 from rfl, show 8 + 4 + 2 = 8 + 6 from rfl,
        show 8 + 4 + 1 = 8 + 5 from rfl,
        hget 7 (by decide), hget 6 (by decide), hget 5 (by decide), hget 4 (by decide),
        hget 3 (by decide), hget 2 (by decide), hget 1 (by decide)]
    have h0 : (leBytes64 a ++ leBytes64 b).getD 8 0#8 = (leBytes64 b).getD 0 0#8 := hget 0 (by decide)
    rw [h0]
  rw [heq]; exact word64OfBytesLE_leBytes64 b

/-! ## 3. Machine-Code Proofs -/

public theorem clearerr_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxLock ctxUnlock : SepProp} [SepPersistent ctxLock] [SepPersistent ctxUnlock]
    (tp f : BitVec 64) (dqTid : Dfrac) (tid lock flags : BitVec 32)
    (hVen1 : pl.veneerAt clearerrAtom.id 48 = none)
    (hVen2 : pl.veneerAt clearerrAtom.id 80 = none)
    (hLock : AbiCallOk onExit (pl.symAddr "__lockfile") ctxLock (lockfileSpec tp f dqTid tid lock))
    (hUnlock : AbiCallOk onExit (pl.symAddr "__unlockfile") ctxUnlock (unlockfileSpec f tid)) :
    AbiCallOk onExit (pl.atomAddr clearerrAtom.id)
      (CodeAtomLoaded clearerrAtom pl ∗ ctxLock ∗ ctxUnlock)
      (clearerrSpec tp f dqTid tid lock flags) := by
  intro rb0 cap hsp hcap
  dsimp only [clearerrSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = f ∧ ValidMuslTid tid ∧ ValidFileLock tid lock ∧
      (f + 0x8c#64).toNat % 4 = 0 ∧ (f + 0x8c#64).toNat + 4 ≤ 2 ^ 64⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, htid, hlock, hal, hbnd⟩ => ?_)
  have hcap32 : 32 ≤ cap := hcap
  have hlenFl : (leBytes32 flags).length = 4 := leBytes32_len_sa flags
  have hlenLk : (leBytes32 lock).length = 4 := leBytes32_len_sa lock
  sym_stack_alloc 32
  rw [← hx0] at hal hbnd hLock hUnlock ⊢
  sym_steps
  rcases hlock with hneg | hlk0 | hlkT
  · -- lock < 0: single-threaded fast path
    have hlk31 : (BitVec.zeroExtend 64 lock).getLsbD 31 = true := by rw [bit31_zext, hneg]
    sym_branch
    sym_steps
    rw [trunc32_and_imm]
    sym_stack_free
    sym_ret
  · -- lock = 0: call __lockfile (returns 1), clear flags, tail-jump __unlockfile
    subst lock
    have hlk31 : (BitVec.zeroExtend 64 (0#32 : BitVec 32)).getLsbD 31 = false := rfl
    sym_branch
    dsimp only [lockfileSpec] at hLock
    sym_call hLock
    refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = 1#64⌝ ∗ _) (by sep_perm)
      (Reaches.pure_left fun hret => ?_)
    sym_steps
    rw [trunc32_and_imm, hret]
    have hmask : BitVec.truncate 32 18446743867551121359#64 = 0xffffffcf#32 := rfl
    rw [hmask]
    sym_branch
    sym_steps
    sym_stack_free
    sym_step
    let rb1 : MachineRegs :=
      { rb_ret with
        x0 := rb0.x0, x1 := BitVec.zeroExtend 64 (flags &&& 0xffffffcf#32),
        x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
        x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26,
        x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29, x30 := rb0.x30, sp := rb0.sp }
    have hcs01 : CalleeSavedPreserved rb0 rb1 :=
      { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
        x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
        x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
        d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq, d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq,
        d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq, d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq }
    have hu_ent : (emp : SepProp) ⊢
        ⌜rb1.x0 = rb0.x0 ∧ tid.getLsbD 30 = false ∧
          (rb0.x0 + 0x8c#64).toNat % 4 = 0 ∧ (rb0.x0 + 0x8c#64).toNat + 4 ≤ 2 ^ 64⌝ :=
      pure_intro ⟨rfl, htid.2.1, hal, hbnd⟩
    dsimp only [unlockfileSpec] at hUnlock
    refine Reaches.conseq ?_ (fun pc' => ?_)
      (Reaches.frame (muslTlsTidPtsTo tp dqTid tid ∗ ptsTo rb0.x0 .full (leBytes32 (flags &&& 0xffffffcf#32)))
        (hUnlock rb1 cap hsp (Nat.zero_le _)))
    · exact Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
        (Entails.trans (sepConj_mono hu_ent Entails.rfl) (by dsimp only [rb1]; sep_cancel))
    · refine Entails.trans (by sep_perm) ?_
      refine sepConj_mono Entails.rfl ?_
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb')
      refine Entails.trans (Q := ⌜CalleeSavedPreserved rb1 rb'⌝ ∗ _) (by sep_perm) ?_
      refine pure_sepConj_elim_left fun hcs1 => ?_
      have hcs_ent : (emp : SepProp) ⊢ ⌜CalleeSavedPreserved rb0 rb'⌝ :=
        pure_intro (CalleeSavedPreserved.trans hcs01 hcs1)
      exact Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
        (Entails.trans (sepConj_mono hcs_ent Entails.rfl) (by sep_perm))
  · -- lock = tid: call __lockfile (returns 0), clear flags, return
    subst lock
    have hlk31 : (BitVec.zeroExtend 64 tid).getLsbD 31 = false := by rw [bit31_zext, htid.2.2]
    sym_branch
    dsimp only [lockfileSpec] at hLock
    sym_call hLock
    refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = if tid = 0#32 then 1#64 else 0#64⌝ ∗ _) (by sep_perm)
      (Reaches.pure_left fun hret => ?_)
    have hret0 : rb_ret.x0 = 0#64 := by simpa [htid.1] using hret
    sym_steps
    rw [trunc32_and_imm, hret0]
    sym_branch
    sym_steps
    sym_stack_free
    sym_ret

public theorem feof_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxLock ctxUnlock : SepProp} [SepPersistent ctxLock] [SepPersistent ctxUnlock]
    (tp f : BitVec 64) (dqTid dqF : Dfrac) (tid lock flags : BitVec 32)
    (hVen1 : pl.veneerAt iO_feof_unlockedAtom.id 48 = none)
    (hVen2 : pl.veneerAt iO_feof_unlockedAtom.id 68 = none)
    (hLock : AbiCallOk onExit (pl.symAddr "__lockfile") ctxLock (lockfileSpec tp f dqTid tid lock))
    (hUnlock : AbiCallOk onExit (pl.symAddr "__unlockfile") ctxUnlock (unlockfileSpec f tid)) :
    AbiCallOk onExit (pl.atomAddr iO_feof_unlockedAtom.id)
      (CodeAtomLoaded iO_feof_unlockedAtom pl ∗ ctxLock ∗ ctxUnlock)
      (feofSpec tp f dqTid dqF tid lock flags) := by
  intro rb0 cap hsp hcap
  dsimp only [feofSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = f ∧ ValidMuslTid tid ∧ ValidFileLock tid lock ∧
      (f + 0x8c#64).toNat % 4 = 0 ∧ (f + 0x8c#64).toNat + 4 ≤ 2 ^ 64⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, htid, hlock, hal, hbnd⟩ => ?_)
  have hcap32 : 32 ≤ cap := hcap
  have hlenFl : (leBytes32 flags).length = 4 := leBytes32_len_sa flags
  have hlenLk : (leBytes32 lock).length = 4 := leBytes32_len_sa lock
  sym_stack_alloc 32
  rw [← hx0] at hal hbnd hLock hUnlock ⊢
  sym_steps
  rcases hlock with hneg | hlk0 | hlkT
  · have hlk31 : (BitVec.zeroExtend 64 lock).getLsbD 31 = true := by rw [bit31_zext, hneg]
    sym_branch
    sym_steps
    rw [mov_w_zext, ubfx_bit_eq flags muslF_EOF 4 (by decide) mask_eof_bits]
    sym_stack_free
    sym_ret
  · subst hlk0
    have hlk31 : (BitVec.zeroExtend 64 (0#32 : BitVec 32)).getLsbD 31 = false := rfl
    sym_branch
    dsimp only [lockfileSpec] at hLock
    sym_call hLock
    refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = 1#64⌝ ∗ _) (by sep_perm)
      (Reaches.pure_left fun hret => ?_)
    sym_steps
    rw [hret]
    sym_branch
    sym_steps
    dsimp only [unlockfileSpec] at hUnlock
    have hu30 : tid.getLsbD 30 = false := htid.2.1
    sym_call hUnlock
    sym_steps
    rw [mov_w_zext, ubfx_bit_eq flags muslF_EOF 4 (by decide) mask_eof_bits]
    sym_stack_free
    sym_ret
  · subst lock
    have hlk31 : (BitVec.zeroExtend 64 tid).getLsbD 31 = false := by rw [bit31_zext, htid.2.2]
    sym_branch
    dsimp only [lockfileSpec] at hLock
    sym_call hLock
    refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = if tid = 0#32 then 1#64 else 0#64⌝ ∗ _) (by sep_perm)
      (Reaches.pure_left fun hret => ?_)
    have hret0 : rb_ret.x0 = 0#64 := by simpa [htid.1] using hret
    sym_steps
    rw [hret0]
    sym_branch
    sym_steps
    rw [mov_w_zext, ubfx_bit_eq flags muslF_EOF 4 (by decide) mask_eof_bits]
    sym_stack_free
    sym_ret

public theorem ferror_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxLock ctxUnlock : SepProp} [SepPersistent ctxLock] [SepPersistent ctxUnlock]
    (tp f : BitVec 64) (dqTid dqF : Dfrac) (tid lock flags : BitVec 32)
    (hVen1 : pl.veneerAt iO_ferror_unlockedAtom.id 48 = none)
    (hVen2 : pl.veneerAt iO_ferror_unlockedAtom.id 68 = none)
    (hLock : AbiCallOk onExit (pl.symAddr "__lockfile") ctxLock (lockfileSpec tp f dqTid tid lock))
    (hUnlock : AbiCallOk onExit (pl.symAddr "__unlockfile") ctxUnlock (unlockfileSpec f tid)) :
    AbiCallOk onExit (pl.atomAddr iO_ferror_unlockedAtom.id)
      (CodeAtomLoaded iO_ferror_unlockedAtom pl ∗ ctxLock ∗ ctxUnlock)
      (ferrorSpec tp f dqTid dqF tid lock flags) := by
  intro rb0 cap hsp hcap
  dsimp only [ferrorSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = f ∧ ValidMuslTid tid ∧ ValidFileLock tid lock ∧
      (f + 0x8c#64).toNat % 4 = 0 ∧ (f + 0x8c#64).toNat + 4 ≤ 2 ^ 64⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, htid, hlock, hal, hbnd⟩ => ?_)
  have hcap32 : 32 ≤ cap := hcap
  have hlenFl : (leBytes32 flags).length = 4 := leBytes32_len_sa flags
  have hlenLk : (leBytes32 lock).length = 4 := leBytes32_len_sa lock
  sym_stack_alloc 32
  rw [← hx0] at hal hbnd hLock hUnlock ⊢
  sym_steps
  rcases hlock with hneg | hlk0 | hlkT
  · have hlk31 : (BitVec.zeroExtend 64 lock).getLsbD 31 = true := by rw [bit31_zext, hneg]
    sym_branch
    sym_steps
    rw [mov_w_zext, ubfx_bit_eq flags muslF_ERR 5 (by decide) mask_err_bits]
    sym_stack_free
    sym_ret
  · subst hlk0
    have hlk31 : (BitVec.zeroExtend 64 (0#32 : BitVec 32)).getLsbD 31 = false := rfl
    sym_branch
    dsimp only [lockfileSpec] at hLock
    sym_call hLock
    refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = 1#64⌝ ∗ _) (by sep_perm)
      (Reaches.pure_left fun hret => ?_)
    sym_steps
    rw [hret]
    sym_branch
    sym_steps
    dsimp only [unlockfileSpec] at hUnlock
    have hu30 : tid.getLsbD 30 = false := htid.2.1
    sym_call hUnlock
    sym_steps
    rw [mov_w_zext, ubfx_bit_eq flags muslF_ERR 5 (by decide) mask_err_bits]
    sym_stack_free
    sym_ret
  · subst lock
    have hlk31 : (BitVec.zeroExtend 64 tid).getLsbD 31 = false := by rw [bit31_zext, htid.2.2]
    sym_branch
    dsimp only [lockfileSpec] at hLock
    sym_call hLock
    refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = if tid = 0#32 then 1#64 else 0#64⌝ ∗ _) (by sep_perm)
      (Reaches.pure_left fun hret => ?_)
    have hret0 : rb_ret.x0 = 0#64 := by simpa [htid.1] using hret
    sym_steps
    rw [hret0]
    sym_branch
    sym_steps
    rw [mov_w_zext, ubfx_bit_eq flags muslF_ERR 5 (by decide) mask_err_bits]
    sym_stack_free
    sym_ret

public theorem fileno_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxLock ctxUnlock ctxErrno : SepProp}
    [SepPersistent ctxLock] [SepPersistent ctxUnlock] [SepPersistent ctxErrno]
    (tp f : BitVec 64) (dqF : Dfrac) (tid lock fd oldErrno : BitVec 32)
    (hVen1 : pl.veneerAt filenoAtom.id 48 = none)
    (hVen2 : pl.veneerAt filenoAtom.id 64 = none)
    (hVen3 : pl.veneerAt filenoAtom.id 72 = none)
    (hLock : AbiCallOk onExit (pl.symAddr "__lockfile") ctxLock (lockfileSpec tp f .discarded tid lock))
    (hUnlock : AbiCallOk onExit (pl.symAddr "__unlockfile") ctxUnlock (unlockfileSpec f tid))
    (hErrno : AbiCallOk onExit (pl.symAddr "___errno_location") ctxErrno (errnoLocationSpec tp)) :
    AbiCallOk onExit (pl.atomAddr filenoAtom.id)
      (CodeAtomLoaded filenoAtom pl ∗ ctxLock ∗ ctxUnlock ∗ ctxErrno)
      (filenoSpec tp f dqF tid lock fd oldErrno) := by
  intro rb0 cap hsp hcap
  dsimp only [filenoSpec] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = f ∧ ValidMuslTid tid ∧ ValidFileLock tid lock ∧
      (f + 0x8c#64).toNat % 4 = 0 ∧ (f + 0x8c#64).toNat + 4 ≤ 2 ^ 64⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, htid, hlock, hal, hbnd⟩ => ?_)
  have hcap32 : 32 ≤ cap := hcap
  have hlenFd : (leBytes32 fd).length = 4 := leBytes32_len_sa fd
  have hlenLk : (leBytes32 lock).length = 4 := leBytes32_len_sa lock
  have hlenEr : (leBytes32 oldErrno).length = 4 := leBytes32_len_sa oldErrno
  sym_stack_alloc 32
  rw [← hx0] at hal hbnd hLock hUnlock ⊢
  sym_steps
  -- Helper continuation at +0x1c (tbnz w20, #31)
  have htail : ∀ (rb : MachineRegs),
      rb.x20 = BitVec.zeroExtend 64 fd →
      rb.x29 = rb0.sp - 32#64 →
      rb.sp = rb0.sp - 32#64 →
      CalleeSavedPreserved { rb0 with x19 := rb.x19, x20 := rb.x20, x29 := rb.x29, sp := rb.sp } rb →
      Reaches onExit (pl.atomAddr filenoAtom.id + 28#64)
        (CodeAtomLoaded filenoAtom pl ∗ regsOwn rb ∗
         (ctxErrno ∗
          ptsTo (rb0.sp - 32#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsTo (rb0.sp - 32#64 + 16#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
          StackBelow (rb0.sp - 32#64) (cap - 32) ∗
          muslTlsTidPtsTo tp .discarded tid ∗
          ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗
          ptsTo (rb0.x0 + 0x78#64) dqF (leBytes32 fd) ∗
          ptsTo (rb0.x0 + 0x8c#64) .full (leBytes32 lock)))
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp cap ∗
          ⌜rb'.x0 = if fd.getLsbD 31 then 0xffffffff#64 else BitVec.zeroExtend 64 fd⌝ ∗
          muslTlsTidPtsTo tp .discarded tid ∗
          ptsTo (tp - 0xa4#64) .full (leBytes32 (if fd.getLsbD 31 then 9#32 else oldErrno)) ∗
          ptsTo (rb0.x0 + 0x78#64) dqF (leBytes32 fd) ∗
          ptsTo (rb0.x0 + 0x8c#64) .full (leBytes32 lock)) := by
    intro rb hx20 hx29 hsprb hcsT
    have hrb : rb = { rb with x20 := BitVec.zeroExtend 64 fd, x29 := rb0.sp - 32#64, sp := rb0.sp - 32#64 } := by
      cases rb; simp_all
    rw [hrb]
    cases hfd31 : fd.getLsbD 31
    · -- fd ≥ 0: return fd
      have hfd31' : (BitVec.zeroExtend 64 fd).getLsbD 31 = false := by rw [bit31_zext, hfd31]
      simp only [Bool.false_eq_true, ↓reduceIte]
      sym_branch
      sym_steps
      rw [mov_w_zext]
      sym_stack_free
      sym_ret
    · -- fd < 0: set *errno = 9, return -1
      have hfd31' : (BitVec.zeroExtend 64 fd).getLsbD 31 = true := by rw [bit31_zext, hfd31]
      simp only [↓reduceIte]
      sym_branch
      dsimp only [muslTlsTidPtsTo, errnoLocationSpec] at hErrno ⊢
      sym_call hErrno
      refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = tp - 0xa4#64⌝ ∗ _) (by sep_perm)
        (Reaches.pure_left fun herrp => ?_)
      rw [herrp]
      sym_steps
      sym_stack_free
      sym_ret
  rcases hlock with hneg | hlk0 | hlkT
  · have hlk31 : (BitVec.zeroExtend 64 lock).getLsbD 31 = true := by rw [bit31_zext, hneg]
    sym_branch
    sym_step
    exact reaches_perm_tail_sa
      (htail _ rfl rfl rfl { x19_eq := rfl, x20_eq := rfl, x29_eq := rfl, sp_eq := rfl }) (by sep_cancel)
  · subst hlk0
    have hlk31 : (BitVec.zeroExtend 64 (0#32 : BitVec 32)).getLsbD 31 = false := rfl
    sym_branch
    dsimp only [lockfileSpec] at hLock
    sym_call hLock
    refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = 1#64⌝ ∗ _) (by sep_perm)
      (Reaches.pure_left fun hret => ?_)
    sym_steps
    rw [hret]
    sym_branch
    sym_steps
    dsimp only [unlockfileSpec] at hUnlock
    have hu30 : tid.getLsbD 30 = false := htid.2.1
    have hcs1 := hcs
    sym_call hUnlock
    sym_step
    refine reaches_perm_tail_sa
      (htail _ rfl rfl rfl ?_) (by sep_cancel)
    exact { x19_eq := rfl, x20_eq := rfl, x29_eq := rfl, sp_eq := rfl,
            x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
            x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl,
            d8_eq := hcs.d8_eq.trans hcs1.d8_eq, d9_eq := hcs.d9_eq.trans hcs1.d9_eq,
            d10_eq := hcs.d10_eq.trans hcs1.d10_eq, d11_eq := hcs.d11_eq.trans hcs1.d11_eq,
            d12_eq := hcs.d12_eq.trans hcs1.d12_eq, d13_eq := hcs.d13_eq.trans hcs1.d13_eq,
            d14_eq := hcs.d14_eq.trans hcs1.d14_eq, d15_eq := hcs.d15_eq.trans hcs1.d15_eq }
  · subst lock
    have hlk31 : (BitVec.zeroExtend 64 tid).getLsbD 31 = false := by rw [bit31_zext, htid.2.2]
    sym_branch
    dsimp only [lockfileSpec] at hLock
    sym_call hLock
    refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = if tid = 0#32 then 1#64 else 0#64⌝ ∗ _) (by sep_perm)
      (Reaches.pure_left fun hret => ?_)
    have hret0 : rb_ret.x0 = 0#64 := by simpa [htid.1] using hret
    sym_steps
    rw [hret0]
    sym_branch
    refine reaches_perm_tail_sa
      (htail _ rfl rfl rfl ?_) (by sep_cancel)
    exact { x19_eq := rfl, x20_eq := rfl, x29_eq := rfl, sp_eq := rfl,
            x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
            x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl,
            d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq, d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq,
            d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq, d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq }

public theorem fwrite_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxLock ctxUnlock ctxFwx : SepProp}
    [SepPersistent ctxLock] [SepPersistent ctxUnlock] [SepPersistent ctxFwx]
    (tp ptr size nmemb f written : BitVec 64) (dqTid : Dfrac)
    (tid lock : BitVec 32) (fwxStack : Nat) (P Q : SepProp)
    (hVen1 : pl.veneerAt fwriteAtom.id 56 = none)
    (hVen2 : pl.veneerAt fwriteAtom.id 108 = none)
    (hVen3 : pl.veneerAt fwriteAtom.id 128 = none)
    (hVen4 : pl.veneerAt fwriteAtom.id 144 = none)
    (hLock : AbiCallOk onExit (pl.symAddr "__lockfile") ctxLock (lockfileSpec tp f dqTid tid lock))
    (hUnlock : AbiCallOk onExit (pl.symAddr "__unlockfile") ctxUnlock (unlockfileSpec f tid))
    (hFwx : AbiCallOk onExit (pl.symAddr "__fwritex") ctxFwx
      (fwritexCallSpec ptr (size * nmemb) f written fwxStack P Q)) :
    AbiCallOk onExit (pl.atomAddr fwriteAtom.id)
      (CodeAtomLoaded fwriteAtom pl ∗ ctxLock ∗ ctxUnlock ∗ ctxFwx)
      (fwriteSpec tp ptr size nmemb f written dqTid tid lock fwxStack P Q) := by
  intro rb0 cap hsp hcap
  dsimp only [fwriteSpec] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = ptr ∧ rb0.x1 = size ∧ rb0.x2 = nmemb ∧ rb0.x3 = f ∧
      ValidMuslTid tid ∧ ValidFileLock tid lock ∧
      (f + 0x8c#64).toNat % 4 = 0 ∧ (f + 0x8c#64).toNat + 4 ≤ 2 ^ 64⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx2, hx3, htid, hlock, hal, hbnd⟩ => ?_)
  have hcap64 : 64 ≤ cap := by omega
  have hlenLk : (leBytes32 lock).length = 4 := leBytes32_len_sa lock
  sym_stack_alloc 64
  rw [← hx0, ← hx1, ← hx2] at hFwx ⊢
  rw [← hx3] at hal hbnd hLock hUnlock hFwx ⊢
  sym_steps
  -- Shared epilogue at +0x40
  have hepi : ∀ (rb : MachineRegs),
      rb.x19 = (if (rb0.x1 != 0#64) = true then rb0.x2 else 0#64) →
      rb.x21 = rb0.x1 →
      rb.x22 = written →
      rb.x23 = rb0.x1 * rb0.x2 →
      rb.x29 = rb0.sp - 64#64 →
      rb.sp = rb0.sp - 64#64 →
      CalleeSavedPreserved { rb0 with x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22, x23 := rb.x23, x24 := rb.x24, x29 := rb.x29, sp := rb.sp } rb →
      Reaches onExit (pl.atomAddr fwriteAtom.id + 64#64)
        (CodeAtomLoaded fwriteAtom pl ∗ regsOwn rb ∗
         (ptsTo (rb0.sp - 64#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsTo (rb0.sp - 64#64 + 16#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
          ptsTo (rb0.sp - 64#64 + 32#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
          ptsTo (rb0.sp - 64#64 + 16#64 + 32#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
          StackBelow (rb0.sp - 64#64) (cap - 64) ∗
          muslTlsTidPtsTo tp dqTid tid ∗
          ptsTo (rb0.x3 + 0x8c#64) .full (leBytes32 lock) ∗ Q))
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp cap ∗
          ⌜rb'.x0 = if written = rb0.x1 * rb0.x2 then (if rb0.x1 = 0#64 then 0#64 else rb0.x2) else written / rb0.x1⌝ ∗
          muslTlsTidPtsTo tp dqTid tid ∗
          ptsTo (rb0.x3 + 0x8c#64) .full (leBytes32 lock) ∗ Q) := by
    intro rb h19 h21 h22 h23 h29 hsprb hcsE
    have hrb : rb = { rb with x19 := (if (rb0.x1 != 0#64) = true then rb0.x2 else 0#64), x21 := rb0.x1, x22 := written, x23 := rb0.x1 * rb0.x2, x29 := rb0.sp - 64#64, sp := rb0.sp - 64#64 } := by
      cases rb; simp_all
    rw [hrb]
    sym_steps
    sym_branch
    · have heq : written = rb0.x1 * rb0.x2 := (beq_iff_eq.1 hbr).symm
      clear hbr
      sym_steps
      rw [word64OfBytesLE_pair_0_sa, word64OfBytesLE_pair_8_sa]
      sym_stack_free
      by_cases hs0 : rb0.x1 = 0#64
      · simp only [heq, hs0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; sym_ret
      · simp only [heq, hs0, bne_iff_ne.2 hs0, ↓reduceIte]; sym_ret
    · have hne : written ≠ rb0.x1 * rb0.x2 := fun h => by simp [h] at hbr
      clear hbr
      sym_steps
      rw [word64OfBytesLE_pair_0_sa, word64OfBytesLE_pair_8_sa]
      have hdiv : (if (rb0.x1 == 0#64) = true then 0#64 else written / rb0.x1) = written / rb0.x1 := by
        by_cases hs0 : rb0.x1 = 0#64
        · simp [hs0]
        · simp [hs0]
      rw [hdiv]
      sym_stack_free
      simp only [hne, ↓reduceIte]
      sym_ret
  rcases hlock with hneg | hlk0 | hlkT
  · have hlk31 : (BitVec.zeroExtend 64 lock).getLsbD 31 = true := by rw [bit31_zext, hneg]
    sym_branch
    sym_steps
    dsimp only [fwritexCallSpec] at hFwx
    sym_call hFwx
    refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = written⌝ ∗ _) (by sep_perm)
      (Reaches.pure_left fun hw => ?_)
    sym_step
    refine reaches_perm_tail_sa
      (hepi _ rfl rfl hw rfl rfl rfl ?_) (by sep_cancel)
    exact { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
            x29_eq := rfl, sp_eq := rfl, x25_eq := rfl, x26_eq := rfl,
            x27_eq := rfl, x28_eq := rfl, d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq,
            d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq, d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq,
            d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq }
  · subst lock
    have hlk31 : (BitVec.zeroExtend 64 (0#32 : BitVec 32)).getLsbD 31 = false := rfl
    sym_branch
    sym_steps
    dsimp only [lockfileSpec] at hLock
    sym_call hLock
    have hcs1 := hcs
    refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = 1#64⌝ ∗ _) (by sep_perm)
      (Reaches.pure_left fun hret => ?_)
    sym_steps
    dsimp only [fwritexCallSpec] at hFwx
    sym_call hFwx
    have hcs2 := hcs
    refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = written⌝ ∗ _) (by sep_perm)
      (Reaches.pure_left fun hw => ?_)
    sym_step
    rw [hret]
    sym_branch
    sym_steps
    dsimp only [unlockfileSpec] at hUnlock
    have hu30 : tid.getLsbD 30 = false := htid.2.1
    sym_call hUnlock
    sym_step
    refine reaches_perm_tail_sa
      (hepi _ rfl rfl hw rfl rfl rfl ?_) (by sep_cancel)
    exact { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
            x29_eq := rfl, sp_eq := rfl, x25_eq := rfl, x26_eq := rfl,
            x27_eq := rfl, x28_eq := rfl,
            d8_eq := (hcs.d8_eq.trans hcs2.d8_eq).trans hcs1.d8_eq,
            d9_eq := (hcs.d9_eq.trans hcs2.d9_eq).trans hcs1.d9_eq,
            d10_eq := (hcs.d10_eq.trans hcs2.d10_eq).trans hcs1.d10_eq,
            d11_eq := (hcs.d11_eq.trans hcs2.d11_eq).trans hcs1.d11_eq,
            d12_eq := (hcs.d12_eq.trans hcs2.d12_eq).trans hcs1.d12_eq,
            d13_eq := (hcs.d13_eq.trans hcs2.d13_eq).trans hcs1.d13_eq,
            d14_eq := (hcs.d14_eq.trans hcs2.d14_eq).trans hcs1.d14_eq,
            d15_eq := (hcs.d15_eq.trans hcs2.d15_eq).trans hcs1.d15_eq }
  · subst lock
    have hlk31 : (BitVec.zeroExtend 64 tid).getLsbD 31 = false := by rw [bit31_zext, htid.2.2]
    sym_branch
    sym_steps
    dsimp only [lockfileSpec] at hLock
    sym_call hLock
    have hcs1 := hcs
    refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = if tid = 0#32 then 1#64 else 0#64⌝ ∗ _) (by sep_perm)
      (Reaches.pure_left fun hret => ?_)
    have hret0 : rb_ret.x0 = 0#64 := by simpa [htid.1] using hret
    sym_steps
    dsimp only [fwritexCallSpec] at hFwx
    sym_call hFwx
    refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = written⌝ ∗ _) (by sep_perm)
      (Reaches.pure_left fun hw => ?_)
    sym_step
    rw [hret0]
    sym_branch
    refine reaches_perm_tail_sa
      (hepi _ rfl rfl hw rfl rfl rfl ?_) (by sep_cancel)
    exact { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
            x29_eq := rfl, sp_eq := rfl, x25_eq := rfl, x26_eq := rfl,
            x27_eq := rfl, x28_eq := rfl,
            d8_eq := hcs.d8_eq.trans hcs1.d8_eq, d9_eq := hcs.d9_eq.trans hcs1.d9_eq,
            d10_eq := hcs.d10_eq.trans hcs1.d10_eq, d11_eq := hcs.d11_eq.trans hcs1.d11_eq,
            d12_eq := hcs.d12_eq.trans hcs1.d12_eq, d13_eq := hcs.d13_eq.trans hcs1.d13_eq,
            d14_eq := hcs.d14_eq.trans hcs1.d14_eq, d15_eq := hcs.d15_eq.trans hcs1.d15_eq }

private theorem fputs_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxStrlen ctxFwrite : SepProp} [SepPersistent ctxStrlen] [SepPersistent ctxFwrite]
    (sPtr f written : BitVec 64) (dqS : Dfrac) (s pad : List (BitVec 8))
    (fwStack : Nat) (P Q : SepProp)
    (hVen1 : pl.veneerAt fputsAtom.id 24 = none)
    (hVen2 : pl.veneerAt fputsAtom.id 48 = none)
    (hStrlen : AbiCallOk onExit (pl.symAddr "strlen") ctxStrlen (strlenPaddedSpec sPtr dqS s pad))
    (hFwrite : AbiCallOk onExit (pl.symAddr "fwrite") ctxFwrite
      { stackNeed := fwStack,
        pre := fun rb => ⌜rb.x0 = sPtr ∧ rb.x1 = 1#64 ∧ rb.x2 = BitVec.ofNat 64 s.length ∧ rb.x3 = f⌝ ∗
          cstrPaddedPtsTo sPtr dqS s pad ∗ P,
        post := fun _ rb' => ⌜rb'.x0 = written⌝ ∗ cstrPaddedPtsTo sPtr dqS s pad ∗ Q }) :
    AbiCallOk onExit (pl.atomAddr fputsAtom.id)
      (CodeAtomLoaded fputsAtom pl ∗ ctxStrlen ∗ ctxFwrite)
      (fputsSpec sPtr f written dqS s pad fwStack P Q) := by
  intro rb0 cap hsp hcap
  dsimp only [fputsSpec] at hcap ⊢
  refine Reaches.mono_pre (P' := ⌜rb0.x0 = sPtr ∧ rb0.x1 = f⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun ⟨hx0, hx1⟩ => ?_)
  have hcap48 : 48 ≤ cap := by omega
  sym_stack_alloc 48
  rw [← hx0] at hStrlen hFwrite ⊢
  rw [← hx1] at hFwrite ⊢
  sym_steps
  sym_call hStrlen
  refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = BitVec.ofNat 64 s.length⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hlen => ?_)
  sym_steps
  rw [hlen]
  sym_call hFwrite
  refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = written⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hw => ?_)
  sym_steps
  rw [hw]
  sym_stack_free
  by_cases hweq : written = BitVec.ofNat 64 s.length
  · simp only [hweq, beq_self_eq_true, ↓reduceIte]; sym_ret
  · simp only [hweq, beq_false_of_ne hweq, Bool.false_eq_true, ↓reduceIte]; sym_ret

public theorem fmodeflags_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxStrchr : SepProp} [SepPersistent ctxStrchr]
    (ptr : BitVec 64) (dq : Dfrac) (mode pad : List (BitVec 8))
    (hVen1 : pl.veneerAt fmodeflagsAtom.id 24 = none)
    (hVen2 : pl.veneerAt fmodeflagsAtom.id 40 = none)
    (hVen3 : pl.veneerAt fmodeflagsAtom.id 64 = none)
    (hStrchr : AbiCallOk onExit (pl.symAddr "strchr") ctxStrchr (strchrSpec ptr dq mode pad)) :
    AbiCallOk onExit (pl.atomAddr fmodeflagsAtom.id)
      (CodeAtomLoaded fmodeflagsAtom pl ∗ ctxStrchr)
      (fmodeflagsSpec ptr dq mode pad) := by
  intro rb0 cap hsp hcap
  dsimp only [fmodeflagsSpec] at hcap ⊢
  refine Reaches.mono_pre (P' := ⌜rb0.x0 = ptr⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hx0 => ?_)
  have hcap32 : 32 ≤ cap := by omega
  sym_stack_alloc 32
  rw [← hx0] at hStrchr ⊢
  sym_steps
  -- Extract ptr ≠ 0 and bounds for byte[0] read later
  dsimp only [cstrPaddedPtsTo]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 ≠ 0#64 ∧ 0#8 ∉ mode ∧ 7 ≤ pad.length ∧ rb0.x0.toNat + mode.length + 1 + pad.length ≤ 2 ^ 64⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hp0, hm0, hpad, hbnd⟩ => ?_)
  have hptr_ne0 : ∀ k : Nat, k ≤ mode.length → rb0.x0 + BitVec.ofNat 64 k ≠ 0#64 := fun k hk h0 => by
    have := congrArg BitVec.toNat h0
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at this
    have h0' : (0#64 : BitVec 64).toNat = 0 := rfl
    have hp0' : 0 < rb0.x0.toNat := by
      by_cases hz : rb0.x0.toNat = 0
      · exact absurd (BitVec.eq_of_toNat_eq hz) hp0
      · omega
    omega
  have hfind_ne0 : ∀ (c : BitVec 8) (idx : Nat),
      bytesFindIdx (mode ++ [0#8]) c = some idx → rb0.x0 + BitVec.ofNat 64 idx ≠ 0#64 := by
    intro c idx hf
    have hlt : idx < (mode ++ [0#8]).length := by
      have : ∀ (bs : List (BitVec 8)) (i : Nat), bytesFindIdx.go c i bs = some idx → idx < i + bs.length := by
        intro bs; induction bs with
        | nil => intro _ h; simp [bytesFindIdx.go] at h
        | cons b rest ih =>
          intro i h; simp only [bytesFindIdx.go] at h
          split at h
          · simp only [Option.some.injEq] at h; simp; omega
          · have := ih (i + 1) h; simp; omega
      simpa [bytesFindIdx] using this (mode ++ [0#8]) 0 hf
    simp at hlt; exact hptr_ne0 idx (by omega)
  have hbyte0 : (readSlice (mode ++ [0#8] ++ pad) 0 1).getD 0 0#8 = mode.getD 0 0#8 := by
    cases mode with
    | nil => rfl
    | cons b _ => rfl
  have hlen_all : 1 ≤ (mode ++ [0#8] ++ pad).length := by simp; omega
  -- Shared continuation from +0x40 (at bl strchr('e')) after computing f1
  have hcont64 : ∀ (rb : MachineRegs) (f1 : BitVec 32),
      f1 = (let f0 := if (bytesFindIdx (mode ++ [0#8]) 0x2b#8).isSome then 2#32
                      else if mode.getD 0 0#8 = 0x72#8 then 0#32 else 1#32
            if (bytesFindIdx (mode ++ [0#8]) 0x78#8).isSome then f0 ||| 0x80#32 else f0) →
      rb.x0 = rb0.x0 →
      rb.x1 = BitVec.zeroExtend 64 (BitVec.truncate 32 101#64) →
      rb.x19 = BitVec.zeroExtend 64 f1 →
      rb.x20 = rb0.x0 →
      rb.x29 = rb0.sp - 32#64 →
      rb.sp = rb0.sp - 32#64 →
      CalleeSavedPreserved { rb0 with x19 := rb.x19, x20 := rb.x20, x29 := rb.x29, sp := rb.sp } rb →
      Reaches onExit (pl.atomAddr fmodeflagsAtom.id + 64#64)
        (CodeAtomLoaded fmodeflagsAtom pl ∗ regsOwn rb ∗
         (ctxStrchr ∗
          ptsTo (rb0.sp - 32#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsTo (rb0.sp - 32#64 + 16#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
          StackBelow (rb0.sp - 32#64) (cap - 32) ∗
          cstrPaddedPtsTo rb0.x0 dq mode pad))
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp cap ∗
          ⌜rb'.x0 = BitVec.zeroExtend 64 (fmodeflagsPure mode)⌝ ∗
          cstrPaddedPtsTo rb0.x0 dq mode pad) := by
    intro rb f1 hf1 hx0r hx1r hx19 hx20 hx29 hsprb hcs64
    have hrb : rb = { rb with x0 := rb0.x0, x1 := BitVec.zeroExtend 64 (BitVec.truncate 32 101#64), x19 := BitVec.zeroExtend 64 f1, x20 := rb0.x0, x29 := rb0.sp - 32#64, sp := rb0.sp - 32#64 } := by
      cases rb; simp_all
    rw [hrb]
    dsimp only [strchrSpec] at hStrchr
    sym_call hStrchr
    let f2 : BitVec 32 := if (bytesFindIdx (mode ++ [0#8]) 0x65#8).isSome then f1 ||| 0x80000#32 else f1
    have hf2_of : ∀ (x0 : BitVec 64),
        x0 = (match bytesFindIdx (mode ++ [0#8]) 0x65#8 with
              | some idx => rb0.x0 + BitVec.ofNat 64 idx | none => 0#64) →
        BitVec.zeroExtend 64
          (BitVec.truncate 32
            (if (x0 != 0#64) = true then
               BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 f1 ||| 2251799814209536#64))
             else BitVec.zeroExtend 64 f1)) = BitVec.zeroExtend 64 f2 := by
      intro x0 hx0'
      cases hfe : bytesFindIdx (mode ++ [0#8]) 0x65#8 with
      | none =>
        simp [hx0', f2, hfe]
      | some idxE =>
        have hneE := hfind_ne0 0x65#8 idxE hfe
        have hneB : (x0 != 0#64) = true := by rw [hx0', hfe]; exact bne_iff_ne.2 hneE
        simp only [hneB, ↓reduceIte, f2, hfe, Option.isSome_some]
        rw [trunc32_or_imm_sa]
        simp
    let rbE : MachineRegs :=
      { rb_ret with
        x19 := BitVec.zeroExtend 64 f1, x20 := rb0.x0,
        x21 := rb.x21, x22 := rb.x22, x23 := rb.x23, x24 := rb.x24,
        x25 := rb.x25, x26 := rb.x26, x27 := rb.x27, x28 := rb.x28,
        x29 := rb0.sp - 32#64, sp := rb0.sp - 32#64 }
    suffices hbody :
        rb_ret.x0 = (match bytesFindIdx (mode ++ [0#8]) 0x65#8 with
            | some idx => rb0.x0 + BitVec.ofNat 64 idx | none => 0#64) →
        Reaches onExit (pl.atomAddr fmodeflagsAtom.id + 68#64)
          (CodeAtomLoaded fmodeflagsAtom pl ∗ ctxStrchr ∗ regsOwn rbE ∗
           StackBelow (rb0.sp - 32#64) (cap - 32) ∗
           cstrPaddedPtsTo rb0.x0 dq mode pad ∗
           ptsTo (rb0.sp - 32#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
           ptsTo (rb0.sp - 32#64 + 16#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20))
          (fun pc' => ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
            ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp cap ∗
            ⌜rb'.x0 = BitVec.zeroExtend 64 (fmodeflagsPure mode)⌝ ∗
            cstrPaddedPtsTo rb0.x0 dq mode pad) by
      cases hfe : bytesFindIdx (mode ++ [0#8]) 0x65#8 with
      | none =>
        refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = 0#64⌝ ∗ _) (by simp [hfe]; sep_perm)
          (Reaches.pure_left fun hre => Reaches.mono_pre (by dsimp only [rbE]; sep_cancel) (hbody (by simp [hre, hfe])))
      | some idxE =>
        refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = rb0.x0 + BitVec.ofNat 64 idxE⌝ ∗ _) (by simp [hfe]; sep_perm)
          (Reaches.pure_left fun hre => Reaches.mono_pre (by dsimp only [rbE]; sep_cancel) (hbody (by simp [hre, hfe])))
    intro hre'
    dsimp only [rbE]
    have hcs_all : CalleeSavedPreserved
        { rb0 with x19 := rb_ret.x19, x20 := rb_ret.x20, x29 := rb_ret.x29, sp := rb_ret.sp } rb_ret :=
      { x19_eq := rfl, x20_eq := rfl, x29_eq := rfl, sp_eq := rfl,
        x21_eq := hcs.x21_eq.trans hcs64.x21_eq,
        x22_eq := hcs.x22_eq.trans hcs64.x22_eq,
        x23_eq := hcs.x23_eq.trans hcs64.x23_eq,
        x24_eq := hcs.x24_eq.trans hcs64.x24_eq,
        x25_eq := hcs.x25_eq.trans hcs64.x25_eq,
        x26_eq := hcs.x26_eq.trans hcs64.x26_eq,
        x27_eq := hcs.x27_eq.trans hcs64.x27_eq,
        x28_eq := hcs.x28_eq.trans hcs64.x28_eq,
        d8_eq := hcs.d8_eq.trans hcs64.d8_eq,
        d9_eq := hcs.d9_eq.trans hcs64.d9_eq,
        d10_eq := hcs.d10_eq.trans hcs64.d10_eq,
        d11_eq := hcs.d11_eq.trans hcs64.d11_eq,
        d12_eq := hcs.d12_eq.trans hcs64.d12_eq,
        d13_eq := hcs.d13_eq.trans hcs64.d13_eq,
        d14_eq := hcs.d14_eq.trans hcs64.d14_eq,
        d15_eq := hcs.d15_eq.trans hcs64.d15_eq }
    dsimp only [cstrPaddedPtsTo]
    sym_steps
    rw [hbyte0, hf2_of rb_ret.x0 hre']
    sym_branch
    · have hb_r : mode.getD 0 0#8 = 0x72#8 := by simp only [beq_iff_eq] at hbr; bv_omega
      clear hbr; sym_steps; sym_stack_free
      have hres : fmodeflagsPure mode = f2 := by
        dsimp only [fmodeflagsPure]; rw [← hf1]; dsimp only [f2]; rw [hb_r]; simp
      rw [hres]; sym_ret
    · have hb_nr : mode.getD 0 0#8 ≠ 0x72#8 := by intro h; rw [h] at hbr; revert hbr; decide
      clear hbr; sym_steps; sym_branch
      · have hb_nw : mode.getD 0 0#8 ≠ 0x77#8 := by intro h; rw [h] at hbr; revert hbr; decide
        clear hbr; sym_steps; sym_branch
        · have hb_na : mode.getD 0 0#8 ≠ 0x61#8 := by intro h; rw [h] at hbr; revert hbr; decide
          clear hbr; sym_steps; sym_stack_free
          have hres : fmodeflagsPure mode = f2 ||| 0x40#32 := by
            dsimp only [fmodeflagsPure]; rw [← hf1]; dsimp only [f2]; simp only [hb_nr, hb_nw, hb_na, ↓reduceIte]
          rw [mov_w_zext, trunc32_or_imm_sa, show BitVec.truncate 32 274877907008#64 = 0x40#32 from rfl, hres]; sym_ret
        · have hb_a : mode.getD 0 0#8 = 0x61#8 := by simp only [bne_eq_false_iff_eq] at hbr; bv_omega
          clear hbr; sym_steps; sym_stack_free
          have hres : fmodeflagsPure mode = f2 ||| 0x440#32 := by
            dsimp only [fmodeflagsPure]; rw [← hf1]; dsimp only [f2]; rw [hb_a]; simp
          rw [mov_w_zext, trunc32_or_imm_sa, show BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 1088#64)) = 0x440#32 from rfl, hres]; sym_ret
      · have hb_w : mode.getD 0 0#8 = 0x77#8 := by simp only [bne_eq_false_iff_eq] at hbr; bv_omega
        clear hbr; sym_steps; sym_stack_free
        have hres : fmodeflagsPure mode = f2 ||| 0x240#32 := by
          dsimp only [fmodeflagsPure]; rw [← hf1]; dsimp only [f2]; rw [hb_w]; simp
        rw [mov_w_zext, trunc32_or_imm_sa, show BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 576#64)) = 0x240#32 from rfl, hres]; sym_ret
  -- Shared continuation from +0x28 (at bl strchr('x')) after computing f0
  have hcont40 : ∀ (rb : MachineRegs) (f0 : BitVec 32),
      f0 = (if (bytesFindIdx (mode ++ [0#8]) 0x2b#8).isSome then 2#32
            else if mode.getD 0 0#8 = 0x72#8 then 0#32 else 1#32) →
      rb.x0 = rb0.x0 →
      rb.x1 = BitVec.zeroExtend 64 (BitVec.truncate 32 120#64) →
      rb.x19 = BitVec.zeroExtend 64 f0 →
      rb.x20 = rb0.x0 →
      rb.x29 = rb0.sp - 32#64 →
      rb.sp = rb0.sp - 32#64 →
      CalleeSavedPreserved { rb0 with x19 := rb.x19, x20 := rb.x20, x29 := rb.x29, sp := rb.sp } rb →
      Reaches onExit (pl.atomAddr fmodeflagsAtom.id + 40#64)
        (CodeAtomLoaded fmodeflagsAtom pl ∗ regsOwn rb ∗
         (ctxStrchr ∗
          ptsTo (rb0.sp - 32#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsTo (rb0.sp - 32#64 + 16#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
          StackBelow (rb0.sp - 32#64) (cap - 32) ∗
          cstrPaddedPtsTo rb0.x0 dq mode pad))
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp cap ∗
          ⌜rb'.x0 = BitVec.zeroExtend 64 (fmodeflagsPure mode)⌝ ∗
          cstrPaddedPtsTo rb0.x0 dq mode pad) := by
    intro rb f0 hf0 hx0r hx1r hx19 hx20 hx29 hsprb hcs40
    have hrb : rb = { rb with x0 := rb0.x0, x1 := BitVec.zeroExtend 64 (BitVec.truncate 32 120#64), x19 := BitVec.zeroExtend 64 f0, x20 := rb0.x0, x29 := rb0.sp - 32#64, sp := rb0.sp - 32#64 } := by
      cases rb; simp_all
    rw [hrb]
    dsimp only [strchrSpec] at hStrchr
    sym_call hStrchr
    let f1 : BitVec 32 := if (bytesFindIdx (mode ++ [0#8]) 0x78#8).isSome then f0 ||| 0x80#32 else f0
    have hf1_of : ∀ (x0 : BitVec 64),
        x0 = (match bytesFindIdx (mode ++ [0#8]) 0x78#8 with
              | some idx => rb0.x0 + BitVec.ofNat 64 idx | none => 0#64) →
        BitVec.zeroExtend 64
          (BitVec.truncate 32
            (if (x0 != 0#64) = true then
               BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 f0 ||| 549755814016#64))
             else BitVec.zeroExtend 64 f0)) = BitVec.zeroExtend 64 f1 := by
      intro x0 hx0'
      cases hfx : bytesFindIdx (mode ++ [0#8]) 0x78#8 with
      | none => simp [hx0', f1, hfx]
      | some idxX =>
        have hneX := hfind_ne0 0x78#8 idxX hfx
        have hneB : (x0 != 0#64) = true := by rw [hx0', hfx]; exact bne_iff_ne.2 hneX
        simp only [hneB, ↓reduceIte, f1, hfx, Option.isSome_some]
        rw [trunc32_or_imm_sa]
        simp
    let rbX : MachineRegs :=
      { rb_ret with
        x19 := BitVec.zeroExtend 64 f0, x20 := rb0.x0,
        x21 := rb.x21, x22 := rb.x22, x23 := rb.x23, x24 := rb.x24,
        x25 := rb.x25, x26 := rb.x26, x27 := rb.x27, x28 := rb.x28,
        x29 := rb0.sp - 32#64, sp := rb0.sp - 32#64 }
    suffices hbody :
        rb_ret.x0 = (match bytesFindIdx (mode ++ [0#8]) 0x78#8 with
            | some idx => rb0.x0 + BitVec.ofNat 64 idx | none => 0#64) →
        Reaches onExit (pl.atomAddr fmodeflagsAtom.id + 44#64)
          (CodeAtomLoaded fmodeflagsAtom pl ∗ ctxStrchr ∗ regsOwn rbX ∗
           StackBelow (rb0.sp - 32#64) (cap - 32) ∗
           cstrPaddedPtsTo rb0.x0 dq mode pad ∗
           ptsTo (rb0.sp - 32#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
           ptsTo (rb0.sp - 32#64 + 16#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20))
          (fun pc' => ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
            ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp cap ∗
            ⌜rb'.x0 = BitVec.zeroExtend 64 (fmodeflagsPure mode)⌝ ∗
            cstrPaddedPtsTo rb0.x0 dq mode pad) by
      cases hfx : bytesFindIdx (mode ++ [0#8]) 0x78#8 with
      | none =>
        refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = 0#64⌝ ∗ _) (by simp [hfx]; sep_perm)
          (Reaches.pure_left fun hrx => Reaches.mono_pre (by dsimp only [rbX]; sep_cancel) (hbody (by simp [hrx, hfx])))
      | some idxX =>
        refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = rb0.x0 + BitVec.ofNat 64 idxX⌝ ∗ _) (by simp [hfx]; sep_perm)
          (Reaches.pure_left fun hrx => Reaches.mono_pre (by dsimp only [rbX]; sep_cancel) (hbody (by simp [hrx, hfx])))
    intro hrx'
    dsimp only [rbX]
    sym_steps
    refine reaches_perm_tail_sa
      (hcont64 _ f1 (by simp [f1, hf0]) rfl rfl (hf1_of rb_ret.x0 hrx') rfl rfl rfl ?_)
      (by sep_cancel)
    exact { x19_eq := rfl, x20_eq := rfl, x29_eq := rfl, sp_eq := rfl,
            x21_eq := hcs40.x21_eq, x22_eq := hcs40.x22_eq,
            x23_eq := hcs40.x23_eq, x24_eq := hcs40.x24_eq,
            x25_eq := hcs40.x25_eq, x26_eq := hcs40.x26_eq,
            x27_eq := hcs40.x27_eq, x28_eq := hcs40.x28_eq,
            d8_eq := hcs.d8_eq.trans hcs40.d8_eq, d9_eq := hcs.d9_eq.trans hcs40.d9_eq,
            d10_eq := hcs.d10_eq.trans hcs40.d10_eq, d11_eq := hcs.d11_eq.trans hcs40.d11_eq,
            d12_eq := hcs.d12_eq.trans hcs40.d12_eq, d13_eq := hcs.d13_eq.trans hcs40.d13_eq,
            d14_eq := hcs.d14_eq.trans hcs40.d14_eq, d15_eq := hcs.d15_eq.trans hcs40.d15_eq }
  -- Re-pack cstrPaddedPtsTo before first strchr '+' call
  dsimp only [strchrSpec] at hStrchr
  have hrepack : (emp : SepProp) ⊢
      ⌜rb0.x0 ≠ 0#64 ∧ 0#8 ∉ mode ∧ 7 ≤ pad.length ∧ rb0.x0.toNat + mode.length + 1 + pad.length ≤ 2 ^ 64⌝ :=
    pure_intro ⟨hp0, hm0, hpad, hbnd⟩
  refine Reaches.mono_pre
    (P' := cstrPaddedPtsTo rb0.x0 dq mode pad ∗ _)
    (by
      unfold cstrPaddedPtsTo
      exact Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
        (Entails.trans (sepConj_mono hrepack Entails.rfl) (by sep_perm))) ?_
  sym_call hStrchr
  cases hfp : bytesFindIdx (mode ++ [0#8]) 0x2b#8 with
  | none =>
    refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = 0#64⌝ ∗ _) (by simp [hfp]; sep_perm)
      (Reaches.pure_left fun hrp => ?_)
    rw [hrp]
    sym_branch
    refine Reaches.mono_pre
      (P' := ptsTo rb0.x0 dq (mode ++ [0#8] ++ pad) ∗ _)
      (by unfold cstrPaddedPtsTo; sep_perm) ?_
    sym_steps
    rw [hbyte0]
    let f0 : BitVec 32 := if mode.getD 0 0#8 = 0x72#8 then 0#32 else 1#32
    have hx19_f0 : BitVec.zeroExtend 64
        (BitVec.truncate 32
          (if (BitVec.zeroExtend 32 (mode.getD 0 0#8) == BitVec.truncate 32 114#64) = true
           then BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)
           else BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64)) =
        BitVec.zeroExtend 64 f0 := by
      dsimp only [f0]
      by_cases hr : mode.getD 0 0#8 = 0x72#8
      · rw [hr]; decide
      · have hne : BitVec.zeroExtend 32 (mode.getD 0 0#8) ≠ BitVec.truncate 32 114#64 := by
          intro h; apply hr; bv_omega
        have hbeq : (BitVec.zeroExtend 32 (mode.getD 0 0#8) == BitVec.truncate 32 114#64) = false :=
          beq_false_of_ne hne
        rw [hbeq]; simp only [hr, ↓reduceIte, Bool.false_eq_true]; decide
    refine reaches_perm_tail_sa
      (hcont40 _ f0 (by simp [f0, hfp]) rfl rfl hx19_f0 rfl rfl rfl ?_)
      (by
        unfold cstrPaddedPtsTo
        exact Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
          (Entails.trans (sepConj_mono hrepack Entails.rfl) (by sep_cancel)))
    exact { x19_eq := rfl, x20_eq := rfl, x29_eq := rfl, sp_eq := rfl,
            x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
            x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl,
            d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq, d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq,
            d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq, d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq }
  | some idxP =>
    refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = rb0.x0 + BitVec.ofNat 64 idxP⌝ ∗ _) (by simp [hfp]; sep_perm)
      (Reaches.pure_left fun hrp => ?_)
    have hneP := hfind_ne0 0x2b#8 idxP hfp
    rw [hrp]
    sym_branch
    · simp [hneP] at hbr
    · clear hbr
      sym_steps
      refine reaches_perm_tail_sa
        (hcont40 _ 2#32 (by simp [hfp]) rfl rfl rfl rfl rfl rfl ?_) (by sep_cancel)
      exact { x19_eq := rfl, x20_eq := rfl, x29_eq := rfl, sp_eq := rfl,
              x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
              x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl,
              d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq, d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq,
              d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq, d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq }

/-! ## 4. Public Interface -/

public section

/-- Persistent code context for `clearerr`, `feof`, `ferror`, `fileno`, `fwrite`, `fputs`, `__fmodeflags`. -/
@[expose] def stdioAccessCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded clearerrAtom pl ∗
  CodeAtomLoaded iO_feof_unlockedAtom pl ∗
  CodeAtomLoaded iO_ferror_unlockedAtom pl ∗
  CodeAtomLoaded filenoAtom pl ∗
  CodeAtomLoaded fwriteAtom pl ∗
  CodeAtomLoaded fputsAtom pl ∗
  CodeAtomLoaded fmodeflagsAtom pl

instance instSepPersistentStdioAccessCodeCtx (pl : LinkPlacement) :
    SepPersistent (stdioAccessCodeCtx pl) := by
  unfold stdioAccessCodeCtx; infer_instance

/-- Placement conditions for `clearerr`, `feof`, `ferror`, `fileno`, `fwrite`, `fputs`, `__fmodeflags`. -/
@[expose] def StdioAccessPlacement (pl : LinkPlacement) : Prop :=
  pl.symAddr "clearerr" = pl.atomAddr clearerrAtom.id ∧
  pl.symAddr "feof" = pl.atomAddr iO_feof_unlockedAtom.id ∧
  pl.symAddr "ferror" = pl.atomAddr iO_ferror_unlockedAtom.id ∧
  pl.symAddr "fileno" = pl.atomAddr filenoAtom.id ∧
  pl.symAddr "fwrite" = pl.atomAddr fwriteAtom.id ∧
  pl.symAddr "fputs" = pl.atomAddr fputsAtom.id ∧
  pl.symAddr "__fmodeflags" = pl.atomAddr fmodeflagsAtom.id ∧
  pl.veneerAt clearerrAtom.id 48 = none ∧
  pl.veneerAt clearerrAtom.id 80 = none ∧
  pl.veneerAt iO_feof_unlockedAtom.id 48 = none ∧
  pl.veneerAt iO_feof_unlockedAtom.id 68 = none ∧
  pl.veneerAt iO_ferror_unlockedAtom.id 48 = none ∧
  pl.veneerAt iO_ferror_unlockedAtom.id 68 = none ∧
  pl.veneerAt filenoAtom.id 48 = none ∧
  pl.veneerAt filenoAtom.id 64 = none ∧
  pl.veneerAt filenoAtom.id 72 = none ∧
  pl.veneerAt fwriteAtom.id 56 = none ∧
  pl.veneerAt fwriteAtom.id 108 = none ∧
  pl.veneerAt fwriteAtom.id 128 = none ∧
  pl.veneerAt fwriteAtom.id 144 = none ∧
  pl.veneerAt fputsAtom.id 24 = none ∧
  pl.veneerAt fputsAtom.id 48 = none ∧
  pl.veneerAt fmodeflagsAtom.id 24 = none ∧
  pl.veneerAt fmodeflagsAtom.id 40 = none ∧
  pl.veneerAt fmodeflagsAtom.id 64 = none

/-- Existential interface bundle for `clearerr`, `feof`, `ferror`, `fileno`, `fwrite`, `fputs`, `__fmodeflags`. -/
structure StdioAccessIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  Ctx : SepProp
  [isPers : SepPersistent Ctx]
  clearerr_ok : ∀ tp f dqTid tid lock flags,
    AbiCallOk onExit (pl.symAddr "clearerr") Ctx (clearerrSpec tp f dqTid tid lock flags)
  feof_ok : ∀ tp f dqTid dqF tid lock flags,
    AbiCallOk onExit (pl.symAddr "feof") Ctx (feofSpec tp f dqTid dqF tid lock flags)
  ferror_ok : ∀ tp f dqTid dqF tid lock flags,
    AbiCallOk onExit (pl.symAddr "ferror") Ctx (ferrorSpec tp f dqTid dqF tid lock flags)
  fileno_ok : ∀ tp f dqF tid lock fd oldErrno,
    AbiCallOk onExit (pl.symAddr "fileno") Ctx (filenoSpec tp f dqF tid lock fd oldErrno)
  fwrite_ok : ∀ {ctxFwx : SepProp} [SepPersistent ctxFwx]
      (tp ptr size nmemb f written : BitVec 64) (dqTid : Dfrac)
      (tid lock : BitVec 32) (fwxStack : Nat) (P Q : SepProp),
    AbiCallOk onExit (pl.symAddr "__fwritex") ctxFwx
      (fwritexCallSpec ptr (size * nmemb) f written fwxStack P Q) →
    AbiCallOk onExit (pl.symAddr "fwrite") (Ctx ∗ ctxFwx)
      (fwriteSpec tp ptr size nmemb f written dqTid tid lock fwxStack P Q)
  fputs_ok : ∀ {ctxFwrite : SepProp} [SepPersistent ctxFwrite]
      (sPtr f written : BitVec 64) (dqS : Dfrac) (s pad : List (BitVec 8))
      (fwStack : Nat) (P Q : SepProp),
    AbiCallOk onExit (pl.symAddr "fwrite") ctxFwrite
      { stackNeed := fwStack,
        pre := fun rb => ⌜rb.x0 = sPtr ∧ rb.x1 = 1#64 ∧ rb.x2 = BitVec.ofNat 64 s.length ∧ rb.x3 = f⌝ ∗
          cstrPaddedPtsTo sPtr dqS s pad ∗ P,
        post := fun _ rb' => ⌜rb'.x0 = written⌝ ∗ cstrPaddedPtsTo sPtr dqS s pad ∗ Q } →
    AbiCallOk onExit (pl.symAddr "fputs") (Ctx ∗ ctxFwrite)
      (fputsSpec sPtr f written dqS s pad fwStack P Q)
  fmodeflags_ok : ∀ ptr dq mode pad,
    AbiCallOk onExit (pl.symAddr "__fmodeflags") Ctx (fmodeflagsSpec ptr dq mode pad)

attribute [instance] StdioAccessIface.isPers

/-- Build `StdioAccessIface` from `StdioAccessPlacement`, `StdioBasicIface`, `errno`, `strlen`, and `strchr`. -/
def mkStdioAccessIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxErrno ctxStrlen ctxStrchr : SepProp}
    [SepPersistent ctxErrno] [SepPersistent ctxStrlen] [SepPersistent ctxStrchr]
    (hPl : StdioAccessPlacement pl)
    (basic : StdioBasicIface onExit pl)
    (hErrno : ∀ tp, AbiCallOk onExit (pl.symAddr "___errno_location") ctxErrno (errnoLocationSpec tp))
    (hStrlen : ∀ ptr dq s pad, AbiCallOk onExit (pl.symAddr "strlen") ctxStrlen (strlenPaddedSpec ptr dq s pad))
    (hStrchr : ∀ ptr dq s pad, AbiCallOk onExit (pl.symAddr "strchr") ctxStrchr (strchrSpec ptr dq s pad)) :
    StdioAccessIface onExit pl where
  Ctx := stdioAccessCodeCtx pl ∗ basic.Ctx ∗ ctxErrno ∗ ctxStrlen ∗ ctxStrchr
  clearerr_ok tp f dqTid tid lock flags := by
    obtain ⟨hC, _, _, _, _, _, _, hv1, hv2, _⟩ := hPl; rw [hC]
    exact (clearerr_atom_ok onExit pl tp f dqTid tid lock flags hv1 hv2
      (basic.lockfile_ok tp f dqTid tid lock) (basic.unlockfile_ok f tid)).mono_ctx
      (by unfold stdioAccessCodeCtx; sep_cancel)
  feof_ok tp f dqTid dqF tid lock flags := by
    obtain ⟨_, hE, _, _, _, _, _, _, _, hv1, hv2, _⟩ := hPl; rw [hE]
    exact (feof_atom_ok onExit pl tp f dqTid dqF tid lock flags hv1 hv2
      (basic.lockfile_ok tp f dqTid tid lock) (basic.unlockfile_ok f tid)).mono_ctx
      (by unfold stdioAccessCodeCtx; sep_cancel)
  ferror_ok tp f dqTid dqF tid lock flags := by
    obtain ⟨_, _, hR, _, _, _, _, _, _, _, _, hv1, hv2, _⟩ := hPl; rw [hR]
    exact (ferror_atom_ok onExit pl tp f dqTid dqF tid lock flags hv1 hv2
      (basic.lockfile_ok tp f dqTid tid lock) (basic.unlockfile_ok f tid)).mono_ctx
      (by unfold stdioAccessCodeCtx; sep_cancel)
  fileno_ok tp f dqF tid lock fd oldErrno := by
    obtain ⟨_, _, _, hN, _, _, _, _, _, _, _, _, _, hv1, hv2, hv3, _⟩ := hPl; rw [hN]
    exact (fileno_atom_ok onExit pl tp f dqF tid lock fd oldErrno hv1 hv2 hv3
      (basic.lockfile_ok tp f .discarded tid lock) (basic.unlockfile_ok f tid) (hErrno tp)).mono_ctx
      (by unfold stdioAccessCodeCtx; sep_cancel)
  fwrite_ok tp ptr size nmemb f written dqTid tid lock fwxStack P Q hFwx := by
    obtain ⟨_, _, _, _, hW, _, _, _, _, _, _, _, _, _, _, _, hv1, hv2, hv3, hv4, _⟩ := hPl; rw [hW]
    exact (fwrite_atom_ok onExit pl tp ptr size nmemb f written dqTid tid lock fwxStack P Q
      hv1 hv2 hv3 hv4 (basic.lockfile_ok tp f dqTid tid lock) (basic.unlockfile_ok f tid) hFwx).mono_ctx
      (by unfold stdioAccessCodeCtx; sep_cancel)
  fputs_ok sPtr f written dqS s pad fwStack P Q hFwrite := by
    obtain ⟨_, _, _, _, _, hP, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hv1, hv2, _⟩ := hPl; rw [hP]
    exact (fputs_atom_ok onExit pl sPtr f written dqS s pad fwStack P Q
      hv1 hv2 (hStrlen sPtr dqS s pad) hFwrite).mono_ctx
      (by unfold stdioAccessCodeCtx; sep_cancel)
  fmodeflags_ok ptr dq mode pad := by
    obtain ⟨_, _, _, _, _, _, hM, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hv1, hv2, hv3⟩ := hPl; rw [hM]
    exact (fmodeflags_atom_ok onExit pl ptr dq mode pad hv1 hv2 hv3 (hStrchr ptr dq mode pad)).mono_ctx
      (by unfold stdioAccessCodeCtx; sep_cancel)

theorem mkStdioAccessIface_ctx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxErrno ctxStrlen ctxStrchr : SepProp}
    [SepPersistent ctxErrno] [SepPersistent ctxStrlen] [SepPersistent ctxStrchr]
    (hPl : StdioAccessPlacement pl)
    (basic : StdioBasicIface onExit pl)
    (hErrno : ∀ tp, AbiCallOk onExit (pl.symAddr "___errno_location") ctxErrno (errnoLocationSpec tp))
    (hStrlen : ∀ ptr dq s pad, AbiCallOk onExit (pl.symAddr "strlen") ctxStrlen (strlenPaddedSpec ptr dq s pad))
    (hStrchr : ∀ ptr dq s pad, AbiCallOk onExit (pl.symAddr "strchr") ctxStrchr (strchrSpec ptr dq s pad)) :
    (mkStdioAccessIface onExit pl hPl basic hErrno hStrlen hStrchr).Ctx =
      stdioAccessCodeCtx pl ∗ basic.Ctx ∗ ctxErrno ∗ ctxStrlen ∗ ctxStrchr := by rfl


@[fn_spec "clearerr"]
theorem clearerr_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxLock ctxUnlock : SepProp} [SepPersistent ctxLock] [SepPersistent ctxUnlock]
    (tp f : BitVec 64) (dqTid : Dfrac) (tid lock flags : BitVec 32)
    (hsym : pl.symAddr "clearerr" = pl.atomAddr clearerrAtom.id)
    (hVen1 : pl.veneerAt clearerrAtom.id 48 = none)
    (hVen2 : pl.veneerAt clearerrAtom.id 80 = none)
    (hLock : AbiCallOk onExit (pl.symAddr "__lockfile") ctxLock (lockfileSpec tp f dqTid tid lock))
    (hUnlock : AbiCallOk onExit (pl.symAddr "__unlockfile") ctxUnlock (unlockfileSpec f tid)) :
    AbiCallOk onExit (pl.symAddr "clearerr")
      (CodeAtomLoaded clearerrAtom pl ∗ ctxLock ∗ ctxUnlock)
      (clearerrSpec tp f dqTid tid lock flags) := by
  rw [hsym]
  exact clearerr_atom_ok onExit pl tp f dqTid tid lock flags hVen1 hVen2 hLock hUnlock

@[fn_spec "feof"]
theorem feof_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxLock ctxUnlock : SepProp} [SepPersistent ctxLock] [SepPersistent ctxUnlock]
    (tp f : BitVec 64) (dqTid dqF : Dfrac) (tid lock flags : BitVec 32)
    (hsym : pl.symAddr "feof" = pl.atomAddr iO_feof_unlockedAtom.id)
    (hVen1 : pl.veneerAt iO_feof_unlockedAtom.id 48 = none)
    (hVen2 : pl.veneerAt iO_feof_unlockedAtom.id 68 = none)
    (hLock : AbiCallOk onExit (pl.symAddr "__lockfile") ctxLock (lockfileSpec tp f dqTid tid lock))
    (hUnlock : AbiCallOk onExit (pl.symAddr "__unlockfile") ctxUnlock (unlockfileSpec f tid)) :
    AbiCallOk onExit (pl.symAddr "feof")
      (CodeAtomLoaded iO_feof_unlockedAtom pl ∗ ctxLock ∗ ctxUnlock)
      (feofSpec tp f dqTid dqF tid lock flags) := by
  rw [hsym]
  exact feof_atom_ok onExit pl tp f dqTid dqF tid lock flags hVen1 hVen2 hLock hUnlock

@[fn_spec "ferror"]
theorem ferror_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxLock ctxUnlock : SepProp} [SepPersistent ctxLock] [SepPersistent ctxUnlock]
    (tp f : BitVec 64) (dqTid dqF : Dfrac) (tid lock flags : BitVec 32)
    (hsym : pl.symAddr "ferror" = pl.atomAddr iO_ferror_unlockedAtom.id)
    (hVen1 : pl.veneerAt iO_ferror_unlockedAtom.id 48 = none)
    (hVen2 : pl.veneerAt iO_ferror_unlockedAtom.id 68 = none)
    (hLock : AbiCallOk onExit (pl.symAddr "__lockfile") ctxLock (lockfileSpec tp f dqTid tid lock))
    (hUnlock : AbiCallOk onExit (pl.symAddr "__unlockfile") ctxUnlock (unlockfileSpec f tid)) :
    AbiCallOk onExit (pl.symAddr "ferror")
      (CodeAtomLoaded iO_ferror_unlockedAtom pl ∗ ctxLock ∗ ctxUnlock)
      (ferrorSpec tp f dqTid dqF tid lock flags) := by
  rw [hsym]
  exact ferror_atom_ok onExit pl tp f dqTid dqF tid lock flags hVen1 hVen2 hLock hUnlock

@[fn_spec "fileno"]
theorem fileno_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxLock ctxUnlock ctxErrno : SepProp}
    [SepPersistent ctxLock] [SepPersistent ctxUnlock] [SepPersistent ctxErrno]
    (tp f : BitVec 64) (dqF : Dfrac) (tid lock fd oldErrno : BitVec 32)
    (hsym : pl.symAddr "fileno" = pl.atomAddr filenoAtom.id)
    (hVen1 : pl.veneerAt filenoAtom.id 48 = none)
    (hVen2 : pl.veneerAt filenoAtom.id 64 = none)
    (hVen3 : pl.veneerAt filenoAtom.id 72 = none)
    (hLock : AbiCallOk onExit (pl.symAddr "__lockfile") ctxLock (lockfileSpec tp f .discarded tid lock))
    (hUnlock : AbiCallOk onExit (pl.symAddr "__unlockfile") ctxUnlock (unlockfileSpec f tid))
    (hErrno : AbiCallOk onExit (pl.symAddr "___errno_location") ctxErrno (errnoLocationSpec tp)) :
    AbiCallOk onExit (pl.symAddr "fileno")
      (CodeAtomLoaded filenoAtom pl ∗ ctxLock ∗ ctxUnlock ∗ ctxErrno)
      (filenoSpec tp f dqF tid lock fd oldErrno) := by
  rw [hsym]
  exact fileno_atom_ok onExit pl tp f dqF tid lock fd oldErrno hVen1 hVen2 hVen3 hLock hUnlock hErrno

@[fn_spec "fwrite"]
theorem fwrite_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxLock ctxUnlock ctxFwx : SepProp}
    [SepPersistent ctxLock] [SepPersistent ctxUnlock] [SepPersistent ctxFwx]
    (tp ptr size nmemb f written : BitVec 64) (dqTid : Dfrac)
    (tid lock : BitVec 32) (fwxStack : Nat) (P Q : SepProp)
    (hsym : pl.symAddr "fwrite" = pl.atomAddr fwriteAtom.id)
    (hVen1 : pl.veneerAt fwriteAtom.id 56 = none)
    (hVen2 : pl.veneerAt fwriteAtom.id 108 = none)
    (hVen3 : pl.veneerAt fwriteAtom.id 128 = none)
    (hVen4 : pl.veneerAt fwriteAtom.id 144 = none)
    (hLock : AbiCallOk onExit (pl.symAddr "__lockfile") ctxLock (lockfileSpec tp f dqTid tid lock))
    (hUnlock : AbiCallOk onExit (pl.symAddr "__unlockfile") ctxUnlock (unlockfileSpec f tid))
    (hFwx : AbiCallOk onExit (pl.symAddr "__fwritex") ctxFwx
      (fwritexCallSpec ptr (size * nmemb) f written fwxStack P Q)) :
    AbiCallOk onExit (pl.symAddr "fwrite")
      (CodeAtomLoaded fwriteAtom pl ∗ ctxLock ∗ ctxUnlock ∗ ctxFwx)
      (fwriteSpec tp ptr size nmemb f written dqTid tid lock fwxStack P Q) := by
  rw [hsym]
  exact fwrite_atom_ok onExit pl tp ptr size nmemb f written dqTid tid lock fwxStack P Q
    hVen1 hVen2 hVen3 hVen4 hLock hUnlock hFwx

@[fn_spec "fputs"]
theorem fputs_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxStrlen ctxFwrite : SepProp} [SepPersistent ctxStrlen] [SepPersistent ctxFwrite]
    (sPtr f written : BitVec 64) (dqS : Dfrac) (s pad : List (BitVec 8))
    (fwStack : Nat) (P Q : SepProp)
    (hsym : pl.symAddr "fputs" = pl.atomAddr fputsAtom.id)
    (hVen1 : pl.veneerAt fputsAtom.id 24 = none)
    (hVen2 : pl.veneerAt fputsAtom.id 48 = none)
    (hStrlen : AbiCallOk onExit (pl.symAddr "strlen") ctxStrlen (strlenPaddedSpec sPtr dqS s pad))
    (hFwrite : AbiCallOk onExit (pl.symAddr "fwrite") ctxFwrite
      { stackNeed := fwStack,
        pre := fun rb => ⌜rb.x0 = sPtr ∧ rb.x1 = 1#64 ∧ rb.x2 = BitVec.ofNat 64 s.length ∧ rb.x3 = f⌝ ∗
          cstrPaddedPtsTo sPtr dqS s pad ∗ P,
        post := fun _ rb' => ⌜rb'.x0 = written⌝ ∗ cstrPaddedPtsTo sPtr dqS s pad ∗ Q }) :
    AbiCallOk onExit (pl.symAddr "fputs")
      (CodeAtomLoaded fputsAtom pl ∗ ctxStrlen ∗ ctxFwrite)
      (fputsSpec sPtr f written dqS s pad fwStack P Q) := by
  rw [hsym]
  exact fputs_atom_ok onExit pl sPtr f written dqS s pad fwStack P Q hVen1 hVen2 hStrlen hFwrite

@[fn_spec "__fmodeflags"]
theorem fmodeflags_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxStrchr : SepProp} [SepPersistent ctxStrchr]
    (ptr : BitVec 64) (dq : Dfrac) (mode pad : List (BitVec 8))
    (hsym : pl.symAddr "__fmodeflags" = pl.atomAddr fmodeflagsAtom.id)
    (hVen1 : pl.veneerAt fmodeflagsAtom.id 24 = none)
    (hVen2 : pl.veneerAt fmodeflagsAtom.id 40 = none)
    (hVen3 : pl.veneerAt fmodeflagsAtom.id 64 = none)
    (hStrchr : AbiCallOk onExit (pl.symAddr "strchr") ctxStrchr (strchrSpec ptr dq mode pad)) :
    AbiCallOk onExit (pl.symAddr "__fmodeflags")
      (CodeAtomLoaded fmodeflagsAtom pl ∗ ctxStrchr)
      (fmodeflagsSpec ptr dq mode pad) := by
  rw [hsym]
  exact fmodeflags_atom_ok onExit pl ptr dq mode pad hVen1 hVen2 hVen3 hStrchr

end

end VerifiedLibraries.MuslRust

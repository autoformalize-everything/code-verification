/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Stdio.FileInv
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms

set_option autoImplicit false

/-!
# Musl `FILE` Open / Close & Locked-File Registration Machine Proofs

Placement-generic AtomSep specifications and proofs for:
- `__register_locked_file` (9 insns, 0 stack)
- `fclose` (58 insns, 48B stack): unlocked (`f->lock < 0`) and locked (`f->lock ≥ 0`), both permanent
  (`F_PERM`) and heap-allocated (`!F_PERM`, unlinking from OFL and freeing `getln_buf` + `f`)
- `__fdopen` (101 insns, 64B stack): invalid mode (`EINVAL`), `malloc` OOM, and read-mode (`"r"`/`"rb"`)
  initialization (parametric over `strchr`, `malloc`, `memset`, `__ofl_add`)
- `fopen` (51 insns, 48B stack): invalid mode (`EINVAL`), `openat` failure, and `openat` + `__fdopen`
  success/OOM-close (parametric over `strchr`, `__fmodeflags`, `openat`/`close` `svc #0` hooks,
  `__syscall_ret`, and `__fdopen`)
-/

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure

namespace VerifiedLibraries.MuslRust

/-! ## 1. Public Specifications -/

public section

/-- `__register_locked_file(f, self)`: inserts `f` at the head of `self->locked_files` (`+0xb0`). -/
@[expose] def registerLockedFileSpec (f self oldHead : BitVec 64)
    (oldCnt oldPrev oldNext oldHeadPrev : BitVec 64) : AbiSpec :=
  { stackNeed := 0,
    pre := fun rb =>
      ⌜rb.x0 = f ∧ rb.x1 = self⌝ ∗
      ptsTo (f + 0x80#64) .full (leBytes64 oldCnt) ∗
      ptsTo (f + 0xd0#64) .full (leBytes64 oldPrev) ∗
      ptsTo (f + 0xd8#64) .full (leBytes64 oldNext) ∗
      ptsTo (self + 0xb0#64) .full (leBytes64 oldHead) ∗
      (if oldHead ≠ 0#64 then ptsTo (oldHead + 0xd0#64) .full (leBytes64 oldHeadPrev) else emp),
    post := fun _ _ =>
      ptsTo (f + 0x80#64) .full (leBytes64 1#64) ∗
      ptsTo (f + 0xd0#64) .full (leBytes64 0#64) ∗
      ptsTo (f + 0xd8#64) .full (leBytes64 oldHead) ∗
      ptsTo (self + 0xb0#64) .full (leBytes64 f) ∗
      (if oldHead ≠ 0#64 then ptsTo (oldHead + 0xd0#64) .full (leBytes64 f) else emp) }

/-- `fclose(f)` for an unlocked stream (`f->lock < 0`) with `F_PERM` set (permanent stream such as
    `stdin`/`stdout`/`stderr`): flushes and calls `f->close`, returning `flushRet ||| closeRet`. -/
@[expose] def fcloseUnlockedPermSpec (f : BitVec 64) (lock flags flushRet closeRet : BitVec 32)
    (dqLock dqFlags : Dfrac) (flStk clStk : Nat) (P Q : SepProp) : AbiSpec :=
  { stackNeed := 48 + max flStk clStk,
    pre := fun rb =>
      ⌜rb.x0 = f ∧ lock.toInt < 0 ∧ (flags &&& 1#32) ≠ 0#32⌝ ∗
      ptsTo (f + 0x8c#64) dqLock (leBytes32 lock) ∗ P,
    post := fun _ rb' =>
      ⌜BitVec.truncate 32 rb'.x0 = (flushRet ||| closeRet)⌝ ∗
      ptsTo (f + 0x8c#64) dqLock (leBytes32 lock) ∗
      ptsTo f dqFlags (leBytes32 flags) ∗ Q }

/-- `fclose(f)` for an unlocked heap stream (`f->lock < 0`, `F_PERM = 0`): flushes, calls `f->close`,
    unlists from locked files, unlinks from OFL, and frees `getln_buf` and `f`. -/
@[expose] def fcloseUnlockedHeapSpec (f : BitVec 64) (lock flushRet closeRet : BitVec 32)
    (dqLock : Dfrac) (stk : Nat) (P Q : SepProp) : AbiSpec :=
  { stackNeed := 48 + stk,
    pre := fun rb =>
      ⌜rb.x0 = f ∧ lock.toInt < 0⌝ ∗
      ptsTo (f + 0x8c#64) dqLock (leBytes32 lock) ∗ P,
    post := fun _ rb' =>
      ⌜BitVec.truncate 32 rb'.x0 = (flushRet ||| closeRet)⌝ ∗ Q }

/-- Address of the `"rwa\0"` literal referenced by `__fdopen`. -/
@[expose] def fdopenRwaAddr (pl : LinkPlacement) : BitVec 64 :=
  pl.atomAddr fdopen_str1_8AtomId

/-- Address of the `"rwa\0"` literal referenced by `fopen`. -/
@[expose] def fopenRwaAddr (pl : LinkPlacement) : BitVec 64 :=
  pl.atomAddr fopen_str1_8AtomId

/-- Layout of a freshly initialized read-mode (`"r"`/`"rb"`, `need_locks = 0`) musl `FILE` struct
    produced by `__fdopen` inside `[f, f + 0xe8)`. -/
@[expose] def fdopenReadFileFields (pl : LinkPlacement) (f : BitVec 64) (fd : BitVec 32) : SepProp :=
  ptsTo f .full (leBytes32 muslF_NOWR) ∗
  ptsTo (f + 0x04#64) .full (List.replicate 20 0#8) ∗
  ptsTo (f + 0x18#64) .full (leBytes64 (pl.symAddr "__stdio_close")) ∗
  ptsTo (f + 0x20#64) .full (List.replicate 32 0#8) ∗
  ptsTo (f + 0x40#64) .full (leBytes64 (pl.symAddr "__stdio_read") ++ leBytes64 (pl.symAddr "__stdio_write")) ∗
  ptsTo (f + 0x50#64) .full (leBytes64 (pl.symAddr "__stdio_seek")) ∗
  ptsTo (f + 0x58#64) .full (leBytes64 (f + 0xf0#64) ++ leBytes64 0x400#64) ∗
  ptsTo (f + 0x68#64) .full (List.replicate 16 0#8) ∗
  ptsTo (f + 0x78#64) .full (leBytes32 fd) ∗
  ptsTo (f + 0x7c#64) .full (List.replicate 16 0#8) ∗
  ptsTo (f + 0x8c#64) .full (leBytes32 (BitVec.ofInt 32 (-1))) ∗
  ptsTo (f + 0x90#64) .full (leBytes32 (BitVec.ofInt 32 (-1))) ∗
  ptsTo (f + 0x94#64) .full (List.replicate 84 0#8)

/-- `__fdopen(fd, mode)` on invalid mode (`strchr("rwa", mode[0]) = 0`): sets `errno = EINVAL` and returns `0`. -/
@[expose] def fdopenInvalidModeSpec (fd : BitVec 32) (modePtr : BitVec 64) (m0 : BitVec 8)
    (dqM : Dfrac) (stk : Nat) (P Q : SepProp) : AbiSpec :=
  { stackNeed := 64 + stk,
    pre := fun rb =>
      ⌜BitVec.truncate 32 rb.x0 = fd ∧ rb.x1 = modePtr⌝ ∗
      ptsTo modePtr dqM [m0] ∗ P,
    post := fun _ rb' =>
      ⌜rb'.x0 = 0#64⌝ ∗ ptsTo modePtr dqM [m0] ∗ Q }

/-- `__fdopen(fd, mode)` on read mode (`mode[0] = 'r'`, no `'+'`/`'e'`, single-threaded `need_locks = 0`). -/
@[expose] def fdopenReadOkSpec (pl : LinkPlacement) (fd : BitVec 32) (modePtr fRet : BitVec 64)
    (dqM dqLibc : Dfrac) (stk : Nat) (P Q : SepProp) : AbiSpec :=
  { stackNeed := 64 + stk,
    pre := fun rb =>
      ⌜BitVec.truncate 32 rb.x0 = fd ∧ rb.x1 = modePtr ∧ fRet ≠ 0#64⌝ ∗
      ptsTo modePtr dqM [0x72#8] ∗
      ptsTo (pl.symAddr "__libc" + 1#64) dqLibc [0#8] ∗ P,
    post := fun _ rb' =>
      ⌜rb'.x0 = fRet⌝ ∗
      ptsTo modePtr dqM [0x72#8] ∗
      ptsTo (pl.symAddr "__libc" + 1#64) dqLibc [0#8] ∗ Q }

/-- `fopen(filename, mode)` on invalid mode (`strchr("rwa", mode[0]) = 0`): sets `errno = EINVAL`, returns `0`. -/
@[expose] def fopenInvalidModeSpec (filePtr modePtr : BitVec 64) (m0 : BitVec 8)
    (dqM : Dfrac) (stk : Nat) (P Q : SepProp) : AbiSpec :=
  { stackNeed := 48 + stk,
    pre := fun rb =>
      ⌜rb.x0 = filePtr ∧ rb.x1 = modePtr⌝ ∗
      ptsTo modePtr dqM [m0] ∗ P,
    post := fun _ rb' =>
      ⌜rb'.x0 = 0#64⌝ ∗ ptsTo modePtr dqM [m0] ∗ Q }

/-- `fopen(filename, mode)` when `strchr("rwa", mode[0]) ≠ 0` and `openat` returns `fdRet` via `__syscall_ret`:
    returns `0` if `fdRet < 0`, else calls `__fdopen` (and `close(fdRet)` if `__fdopen` returns `0`). -/
@[expose] def fopenOpenSpec (filePtr modePtr fRet : BitVec 64) (m0 : BitVec 8)
    (dqM : Dfrac) (stk : Nat) (P Q : SepProp) : AbiSpec :=
  { stackNeed := 48 + stk,
    pre := fun rb =>
      ⌜rb.x0 = filePtr ∧ rb.x1 = modePtr⌝ ∗
      ptsTo modePtr dqM [m0] ∗ P,
    post := fun _ rb' =>
      ⌜rb'.x0 = fRet⌝ ∗ ptsTo modePtr dqM [m0] ∗ Q }

end

/-! ## 2. Private Helpers -/

private theorem leBytes32_len_oc (v : BitVec 32) : (leBytes32 v).length = 4 := by
  simp [leBytes32]

private theorem leBytes64_len_oc (v : BitVec 64) : (leBytes64 v).length = 8 := by
  simp [leBytes64]

private theorem leBytes64_pair_len_oc (a b : BitVec 64) : (leBytes64 a ++ leBytes64 b).length = 16 := by
  simp [leBytes64]

private theorem add_pageOf_lo12Of_oc (x : BitVec 64) :
    Add.add (Arm64.Obj.pageOf x) (Arm64.Obj.lo12Of x) = x :=
  AtomSep.Pure.pageOf_add_lo12Of x

private theorem split_ptsToUninit_48_oc (base : BitVec 64) :
    ptsToUninit base 48 ⊢
      ptsToUninit base 16 ∗ ptsToUninit (base + 16#64) 16 ∗
      ptsToUninit (base + 32#64) 8 ∗ ptsToUninit (base + 40#64) 8 := by
  have h1 := ptsToUninit_split base 16 32 (by decide)
  have h2 := ptsToUninit_split (base + 16#64) 16 16 (by decide)
  have h3 := ptsToUninit_split (base + 32#64) 8 8 (by decide)
  have ha1 : base + 16#64 + BitVec.ofNat 64 16 = base + 32#64 := by bv_omega
  have ha2 : base + 32#64 + BitVec.ofNat 64 8 = base + 40#64 := by bv_omega
  rw [ha1] at h2; rw [ha2] at h3
  have heq : ptsToUninit base 48 =
      (ptsToUninit base 16 ∗ ptsToUninit (base + 16#64) 16 ∗
       ptsToUninit (base + 32#64) 8 ∗ ptsToUninit (base + 40#64) 8) :=
    calc ptsToUninit base 48 = ptsToUninit base (16 + 32) := rfl
      _ = (ptsToUninit base 16 ∗ ptsToUninit (base + 16#64) (16 + 16)) := h1
      _ = (ptsToUninit base 16 ∗ (ptsToUninit (base + 16#64) 16 ∗ ptsToUninit (base + 32#64) (8 + 8))) := by rw [h2]
      _ = (ptsToUninit base 16 ∗ ptsToUninit (base + 16#64) 16 ∗
           ptsToUninit (base + 32#64) 8 ∗ ptsToUninit (base + 40#64) 8) := by rw [h3]
  rw [heq]; exact Entails.rfl

private theorem split_ptsToUninit_64_oc (base : BitVec 64) :
    ptsToUninit base 64 ⊢
      ptsToUninit base 16 ∗ ptsToUninit (base + 16#64) 16 ∗
      ptsToUninit (base + 32#64) 8 ∗ ptsToUninit (base + 40#64) 24 := by
  have h1 := ptsToUninit_split base 16 48 (by decide)
  have h2 := ptsToUninit_split (base + 16#64) 16 32 (by decide)
  have h3 := ptsToUninit_split (base + 32#64) 8 24 (by decide)
  have ha1 : base + 16#64 + BitVec.ofNat 64 16 = base + 32#64 := by bv_omega
  have ha2 : base + 32#64 + BitVec.ofNat 64 8 = base + 40#64 := by bv_omega
  rw [ha1] at h2; rw [ha2] at h3
  have heq : ptsToUninit base 64 =
      (ptsToUninit base 16 ∗ ptsToUninit (base + 16#64) 16 ∗
       ptsToUninit (base + 32#64) 8 ∗ ptsToUninit (base + 40#64) 24) :=
    calc ptsToUninit base 64 = ptsToUninit base (16 + 48) := rfl
      _ = (ptsToUninit base 16 ∗ ptsToUninit (base + 16#64) (16 + 32)) := h1
      _ = (ptsToUninit base 16 ∗ (ptsToUninit (base + 16#64) 16 ∗ ptsToUninit (base + 32#64) (8 + 24))) := by rw [h2]
      _ = (ptsToUninit base 16 ∗ ptsToUninit (base + 16#64) 16 ∗
           ptsToUninit (base + 32#64) 8 ∗ ptsToUninit (base + 40#64) 24) := by rw [h3]
  rw [heq]; exact Entails.rfl

private theorem bit31_of_lt_zero_oc (v : BitVec 32) (hlt : v.toInt < 0) :
    (BitVec.zeroExtend 64 v).getLsbD 31 = true := by
  have hb : (BitVec.zeroExtend 64 v).getLsbD 31 = v.msb := by
    simp [BitVec.zeroExtend, BitVec.msb_eq_getLsbD_last]
  rw [hb, BitVec.msb_eq_toInt]; exact decide_eq_true hlt

private theorem bit31_of_ge_zero_oc (v : BitVec 32) (hge : 0 ≤ v.toInt) :
    (BitVec.zeroExtend 64 v).getLsbD 31 = false := by
  have hb : (BitVec.zeroExtend 64 v).getLsbD 31 = v.msb := by
    simp [BitVec.zeroExtend, BitVec.msb_eq_getLsbD_last]
  rw [hb, BitVec.msb_eq_toInt]; exact decide_eq_false (by omega)

private theorem bit0_of_and1_ne_oc (v : BitVec 32) (hne : (v &&& 1#32) ≠ 0#32) :
    (BitVec.zeroExtend 64 v).getLsbD 0 = true := by
  cases h : v.getLsbD 0
  · exfalso; apply hne; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rcases i with _ | i
    · simpa using h
    · simp [BitVec.getLsbD_ofNat, Nat.testBit_succ]
  · simp [BitVec.zeroExtend, h]

private theorem bit0_of_and1_eq_oc (v : BitVec 32) (heq : (v &&& 1#32) = 0#32) :
    (BitVec.zeroExtend 64 v).getLsbD 0 = false := by
  have h0 := congrArg (fun x => x.getLsbD 0) heq
  simp at h0
  simp [BitVec.zeroExtend, h0]

private theorem orr_w_trunc32_oc (a b : BitVec 64) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
          BitVec.zeroExtend 64 (BitVec.truncate 32 a))) |||
        BitVec.zeroExtend 64 (BitVec.truncate 32 b)))) =
      (BitVec.truncate 32 a ||| BitVec.truncate 32 b) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.truncate, BitVec.zeroExtend, hi]

private theorem sxtw_orr_20000_oc (v : BitVec 32) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 v ||| 562949953552384#64)) &&&
        BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
      (if (BitVec.truncate 32 (BitVec.zeroExtend 64 v ||| 562949953552384#64)).getLsbD 31 = true then
        18446744073709551615#64 else 0#64) &&&
        ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) =
      (v ||| 0x20000#32).signExtend 64 := by
  have htr : BitVec.truncate 32 (BitVec.zeroExtend 64 v ||| 562949953552384#64) = v ||| 0x20000#32 := by
    have hmask : BitVec.truncate 32 562949953552384#64 = 0x20000#32 := by decide
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hb := congrArg (fun x => x.getLsbD i) hmask
    simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
      hi, decide_true, Bool.true_and, show i < 64 by omega] at hb ⊢
    rw [hb]
  rw [htr]
  generalize (v ||| 0x20000#32) = w
  have hmask1 : BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) = 0x00000000ffffffff#64 := by decide
  rw [hmask1]
  have hmlAll : ∀ i : Fin 64, (0x00000000ffffffff#64 : BitVec 64).getLsbD i.val = decide (i.val < 32) := by decide
  have hffAll : ∀ i : Fin 64, (18446744073709551615#64 : BitVec 64).getLsbD i.val = true := by decide
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hml := hmlAll ⟨i, hi⟩
  have hff := hffAll ⟨i, hi⟩
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hml, hi, decide_true, Bool.true_and]
  rw [BitVec.getLsbD_signExtend]
  by_cases h32 : i < 32
  · simp [BitVec.zeroExtend, h32, hi]
  · have hmsb : w.msb = w.getLsbD 31 := by simp [BitVec.msb_eq_getLsbD_last]
    cases hw : w.getLsbD 31
    · simp only [hmsb, hw, h32, hi, decide_false, Bool.and_false, Bool.false_or, Bool.not_false,
        Bool.and_true, Bool.false_eq_true, ↓reduceIte, decide_true, BitVec.getLsbD_zero]
    · simp only [hmsb, hw, h32, hi, decide_false, Bool.and_false, Bool.false_or, Bool.not_false,
        Bool.and_true, ↓reduceIte, decide_true]
      exact hff

private theorem mov_w_trunc32_oc (a : BitVec 64) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
        BitVec.zeroExtend 64 (BitVec.truncate 32 a))) =
      BitVec.zeroExtend 64 (BitVec.truncate 32 a) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.truncate, BitVec.zeroExtend, hi]

private theorem split_zero_232_file (f : BitVec 64) :
    ptsTo f .full (List.replicate 232 (0#8 : BitVec 8)) ⊢
      ptsTo f .full (List.replicate 4 0#8) ∗
      ptsTo (f + 0x04#64) .full (List.replicate 20 0#8) ∗
      ptsTo (f + 0x18#64) .full (List.replicate 8 0#8) ∗
      ptsTo (f + 0x20#64) .full (List.replicate 32 0#8) ∗
      ptsTo (f + 0x40#64) .full (List.replicate 16 0#8) ∗
      ptsTo (f + 0x50#64) .full (List.replicate 8 0#8) ∗
      ptsTo (f + 0x58#64) .full (List.replicate 16 0#8) ∗
      ptsTo (f + 0x68#64) .full (List.replicate 16 0#8) ∗
      ptsTo (f + 0x78#64) .full (List.replicate 4 0#8) ∗
      ptsTo (f + 0x7c#64) .full (List.replicate 16 0#8) ∗
      ptsTo (f + 0x8c#64) .full (List.replicate 4 0#8) ∗
      ptsTo (f + 0x90#64) .full (List.replicate 4 0#8) ∗
      ptsTo (f + 0x94#64) .full (List.replicate 84 0#8) := by
  have splitRep : ∀ (a : BitVec 64) (m n : Nat), m + n ≤ 232 →
      ptsTo a .full (List.replicate (m + n) (0#8 : BitVec 8)) =
      (ptsTo a .full (List.replicate m 0#8) ∗
       ptsTo (a + BitVec.ofNat 64 m) .full (List.replicate n 0#8)) := fun a m n hle => by
    have hlen : (List.replicate m (0#8 : BitVec 8)).length + (List.replicate n (0#8 : BitVec 8)).length ≤ 2 ^ 64 := by
      simp; omega
    have hrep : List.replicate (m + n) (0#8 : BitVec 8) = List.replicate m 0#8 ++ List.replicate n 0#8 := by
      clear hle hlen; induction m with
      | zero => simp
      | succ k ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]
    have happ := @ptsTo_append a .full (List.replicate m 0#8) (List.replicate n 0#8) hlen
    simp only [List.length_replicate] at happ
    rw [← hrep] at happ
    exact happ
  have s1 := splitRep f 4 228 (by decide)
  have s2 := splitRep (f + 0x04#64) 20 208 (by decide)
  have s3 := splitRep (f + 0x18#64) 8 200 (by decide)
  have s4 := splitRep (f + 0x20#64) 32 168 (by decide)
  have s5 := splitRep (f + 0x40#64) 16 152 (by decide)
  have s6 := splitRep (f + 0x50#64) 8 144 (by decide)
  have s7 := splitRep (f + 0x58#64) 16 128 (by decide)
  have s8 := splitRep (f + 0x68#64) 16 112 (by decide)
  have s9 := splitRep (f + 0x78#64) 4 108 (by decide)
  have s10 := splitRep (f + 0x7c#64) 16 92 (by decide)
  have s11 := splitRep (f + 0x8c#64) 4 88 (by decide)
  have s12 := splitRep (f + 0x90#64) 4 84 (by decide)
  have ha2 : f + 0x04#64 + BitVec.ofNat 64 20 = f + 0x18#64 := by bv_omega
  have ha3 : f + 0x18#64 + BitVec.ofNat 64 8 = f + 0x20#64 := by bv_omega
  have ha4 : f + 0x20#64 + BitVec.ofNat 64 32 = f + 0x40#64 := by bv_omega
  have ha5 : f + 0x40#64 + BitVec.ofNat 64 16 = f + 0x50#64 := by bv_omega
  have ha6 : f + 0x50#64 + BitVec.ofNat 64 8 = f + 0x58#64 := by bv_omega
  have ha7 : f + 0x58#64 + BitVec.ofNat 64 16 = f + 0x68#64 := by bv_omega
  have ha8 : f + 0x68#64 + BitVec.ofNat 64 16 = f + 0x78#64 := by bv_omega
  have ha9 : f + 0x78#64 + BitVec.ofNat 64 4 = f + 0x7c#64 := by bv_omega
  have ha10 : f + 0x7c#64 + BitVec.ofNat 64 16 = f + 0x8c#64 := by bv_omega
  have ha11 : f + 0x8c#64 + BitVec.ofNat 64 4 = f + 0x90#64 := by bv_omega
  have ha12 : f + 0x90#64 + BitVec.ofNat 64 4 = f + 0x94#64 := by bv_omega
  rw [ha2] at s2; rw [ha3] at s3; rw [ha4] at s4; rw [ha5] at s5; rw [ha6] at s6
  rw [ha7] at s7; rw [ha8] at s8; rw [ha9] at s9; rw [ha10] at s10; rw [ha11] at s11; rw [ha12] at s12
  rw [show (232 : Nat) = 4 + 228 by rfl, s1]
  rw [show (228 : Nat) = 20 + 208 by rfl, s2]
  rw [show (208 : Nat) = 8 + 200 by rfl, s3]
  rw [show (200 : Nat) = 32 + 168 by rfl, s4]
  rw [show (168 : Nat) = 16 + 152 by rfl, s5]
  rw [show (152 : Nat) = 8 + 144 by rfl, s6]
  rw [show (144 : Nat) = 16 + 128 by rfl, s7]
  rw [show (128 : Nat) = 16 + 112 by rfl, s8]
  rw [show (112 : Nat) = 4 + 108 by rfl, s9]
  rw [show (108 : Nat) = 16 + 92 by rfl, s10]
  rw [show (92 : Nat) = 4 + 88 by rfl, s11]
  rw [show (88 : Nat) = 4 + 84 by rfl, s12]
  sep_perm

/-! ## 3. Machine-Code Proofs: `__register_locked_file` -/

private theorem register_locked_file_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (f self oldHead oldCnt oldPrev oldNext oldHeadPrev : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr register_locked_fileAtom.id)
      (CodeAtomLoaded register_locked_fileAtom pl)
      (registerLockedFileSpec f self oldHead oldCnt oldPrev oldNext oldHeadPrev) := by
  intro rb0 cap hsp hcap
  dsimp only [registerLockedFileSpec] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = f ∧ rb0.x1 = self⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun ⟨hx0, hx1⟩ => ?_)
  rw [← hx0, ← hx1]
  have h1 : (leBytes64 oldCnt).length = 8 := leBytes64_len_oc _
  have h2 : (leBytes64 oldPrev).length = 8 := leBytes64_len_oc _
  have h3 : (leBytes64 oldNext).length = 8 := leBytes64_len_oc _
  have h4 : (leBytes64 oldHead).length = 8 := leBytes64_len_oc _
  by_cases hh : oldHead = 0#64
  · subst hh
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    sym_steps
    sym_ret
  · simp only [ite_eq_left_of_eq_true (h := eq_true hh)]
    have h5 : (leBytes64 oldHeadPrev).length = 8 := leBytes64_len_oc _
    sym_steps
    have hne : (oldHead == 0#64) = false := beq_false_of_ne hh
    sym_branch
    sym_steps
    sym_ret

/-! ## 4. Machine-Code Proofs: `fclose` -/

/-- Shared post-close continuation at `fclose + 0x30` for permanent (`F_PERM`) streams. -/
private theorem fclose_post_perm_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb0 : MachineRegs) (cap : Nat) (f : BitVec 64) (flags ret32 : BitVec 32)
    (dqFlags : Dfrac) (Q : SepProp)
    (hsp : rb0.sp.toNat % 16 = 0) (hspb : 48 ≤ rb0.sp.toNat) (hcap : 48 ≤ cap)
    (hPerm : (flags &&& 1#32) ≠ 0#32) :
    ∀ (rb : MachineRegs),
      rb.x19 = f → BitVec.truncate 32 rb.x20 = ret32 →
      rb.x29 = rb0.sp - 48#64 → rb.sp = rb0.sp - 48#64 →
      CalleeSavedPreserved { rb0 with x19 := rb.x19, x20 := rb.x20, x29 := rb.x29, sp := rb.sp } rb →
      Reaches onExit (pl.atomAddr fcloseAtom.id + 48#64)
        (CodeAtomLoaded fcloseAtom pl ∗ regsOwn rb ∗
         ptsTo (rb0.sp - 48#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
         ptsTo (rb0.sp - 48#64 + 16#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
         ptsToUninit (rb0.sp - 48#64 + 32#64) 8 ∗ ptsToUninit (rb0.sp - 48#64 + 40#64) 8 ∗
         StackBelow (rb0.sp - 48#64) (cap - 48) ∗
         ptsTo f dqFlags (leBytes32 flags) ∗ Q)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp cap ∗
          ⌜BitVec.truncate 32 rb'.x0 = ret32⌝ ∗ ptsTo f dqFlags (leBytes32 flags) ∗ Q) := by
  intro rb h19 h20 h29 hsprb hcs
  have hrb : rb = { rb with x19 := f, x29 := rb0.sp - 48#64, sp := rb0.sp - 48#64 } := by
    cases rb; dsimp only at h19 h29 hsprb; subst h19 h29 hsprb; rfl
  rw [hrb]
  have hlenFl : (leBytes32 flags).length = 4 := leBytes32_len_oc _
  have hb0 : (BitVec.zeroExtend 64 flags).getLsbD 0 = true := bit0_of_and1_ne_oc flags hPerm
  sym_steps
  sym_stack_free
  sym_ret

/-- Shared post-close continuation at `fclose + 0x30` for non-permanent (`F_PERM = 0`) heap streams. -/
private theorem fclose_post_heap_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxUnlist ctxOflLk ctxOflUlk ctxFree : SepProp}
    [SepPersistent ctxUnlist] [SepPersistent ctxOflLk]
    [SepPersistent ctxOflUlk] [SepPersistent ctxFree]
    (rb0 : MachineRegs) (cap : Nat) (f : BitVec 64) (flags ret32 : BitVec 32)
    (prevPtr nextPtr headSlot oflHead oldPrevNext oldNextPrev getlnBuf : BitVec 64)
    (unlistStk oflLkStk oflUlkStk free1Stk free2Stk : Nat)
    (P0 M1 M2 M3 M4 Q : SepProp)
    (hsp : rb0.sp.toNat % 16 = 0) (hspb : 48 ≤ rb0.sp.toNat)
    (hcap : 48 + max (max unlistStk (max oflLkStk oflUlkStk)) (max free1Stk free2Stk) ≤ cap)
    (hNotPerm : (flags &&& 1#32) = 0#32)
    (hDefUnlist : pl.isUndefWeakTarget (.sym "__unlist_locked_file" true) = false)
    (hVenUnlist : pl.veneerAt fcloseAtom.id 144 = none)
    (hVenOflLk : pl.veneerAt fcloseAtom.id 148 = none)
    (hVenOflUlk : pl.veneerAt fcloseAtom.id 196 = none)
    (hVenFree1 : pl.veneerAt fcloseAtom.id 204 = none)
    (hVenFree2 : pl.veneerAt fcloseAtom.id 212 = none)
    (hUnlist : AbiCallOk onExit (pl.symAddr "__unlist_locked_file") ctxUnlist
      { stackNeed := unlistStk, pre := fun rb => ⌜rb.x0 = f⌝ ∗ P0, post := fun _ _ => M1 })
    (hOflLk : AbiCallOk onExit (pl.symAddr "__ofl_lock") ctxOflLk
      { stackNeed := oflLkStk, pre := fun _ => M1,
        post := fun _ rb' => ⌜rb'.x0 = headSlot⌝ ∗
          ptsTo (f + 0x68#64) .full (leBytes64 prevPtr) ∗
          ptsTo (f + 0x70#64) .full (leBytes64 nextPtr) ∗
          ptsTo headSlot .full (leBytes64 oflHead) ∗
          (if prevPtr ≠ 0#64 then ptsTo (prevPtr + 0x70#64) .full (leBytes64 oldPrevNext) else emp) ∗
          (if nextPtr ≠ 0#64 then ptsTo (nextPtr + 0x68#64) .full (leBytes64 oldNextPrev) else emp) ∗ M2 })
    (hOflUlk : AbiCallOk onExit (pl.symAddr "__ofl_unlock") ctxOflUlk
      { stackNeed := oflUlkStk,
        pre := fun _ =>
          ptsTo (f + 0x68#64) .full (leBytes64 prevPtr) ∗
          ptsTo (f + 0x70#64) .full (leBytes64 nextPtr) ∗
          ptsTo headSlot .full (leBytes64 (if oflHead = f then nextPtr else oflHead)) ∗
          (if prevPtr ≠ 0#64 then ptsTo (prevPtr + 0x70#64) .full (leBytes64 nextPtr) else emp) ∗
          (if nextPtr ≠ 0#64 then ptsTo (nextPtr + 0x68#64) .full (leBytes64 prevPtr) else emp) ∗ M2,
        post := fun _ _ => ptsTo (f + 0xa8#64) .full (leBytes64 getlnBuf) ∗ M3 })
    (hFree1 : AbiCallOk onExit (pl.symAddr "free") ctxFree
      { stackNeed := free1Stk,
        pre := fun rb => ⌜rb.x0 = getlnBuf⌝ ∗
          ptsTo f .full (leBytes32 flags) ∗ ptsTo (f + 0xa8#64) .full (leBytes64 getlnBuf) ∗ M3,
        post := fun _ _ => M4 })
    (hFree2 : AbiCallOk onExit (pl.symAddr "free") ctxFree
      { stackNeed := free2Stk,
        pre := fun rb => ⌜rb.x0 = f⌝ ∗ M4,
        post := fun _ _ => Q }) :
    ∀ (rb : MachineRegs),
      rb.x19 = f → BitVec.truncate 32 rb.x20 = ret32 →
      rb.x29 = rb0.sp - 48#64 → rb.sp = rb0.sp - 48#64 →
      CalleeSavedPreserved { rb0 with x19 := rb.x19, x20 := rb.x20, x29 := rb.x29, sp := rb.sp } rb →
      Reaches onExit (pl.atomAddr fcloseAtom.id + 48#64)
        (CodeAtomLoaded fcloseAtom pl ∗ ctxUnlist ∗ ctxOflLk ∗ ctxOflUlk ∗ ctxFree ∗ regsOwn rb ∗
         ptsTo (rb0.sp - 48#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
         ptsTo (rb0.sp - 48#64 + 16#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
         ptsToUninit (rb0.sp - 48#64 + 32#64) 8 ∗ ptsToUninit (rb0.sp - 48#64 + 40#64) 8 ∗
         StackBelow (rb0.sp - 48#64) (cap - 48) ∗
         ptsTo f .full (leBytes32 flags) ∗ P0)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp cap ∗
          ⌜BitVec.truncate 32 rb'.x0 = ret32⌝ ∗ Q) := by
  intro rb h19 h20 h29 hsprb hcs
  have hcap48 : 48 ≤ cap := by omega
  have hrb : rb = { rb with x19 := f, x29 := rb0.sp - 48#64, sp := rb0.sp - 48#64 } := by
    cases rb; dsimp only at h19 h29 hsprb; subst h19 h29 hsprb; rfl
  rw [hrb]
  have hlenFl : (leBytes32 flags).length = 4 := leBytes32_len_oc _
  have hb0 : (BitVec.zeroExtend 64 flags).getLsbD 0 = false := bit0_of_and1_eq_oc flags hNotPerm
  sym_steps
  have hcsOuter := hcs
  sym_call hUnlist
  have hcsUn := hcs
  sym_call hOflLk
  have hcsOl := hcs
  refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = headSlot⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hhs => ?_)
  rw [hhs]
  have hlp : (leBytes64 prevPtr).length = 8 := leBytes64_len_oc _
  have hln : (leBytes64 nextPtr).length = 8 := leBytes64_len_oc _
  have hlh : (leBytes64 oflHead).length = 8 := leBytes64_len_oc _
  -- Step 1: unlink prevPtr
  have hcontPrev : ∀ (rb1 : MachineRegs),
      rb1.x0 = headSlot → rb1.x19 = f → BitVec.truncate 32 rb1.x20 = ret32 →
      rb1.x29 = rb0.sp - 48#64 → rb1.sp = rb0.sp - 48#64 →
      CalleeSavedPreserved { rb0 with x19 := rb1.x19, x20 := rb1.x20, x29 := rb1.x29, sp := rb1.sp } rb1 →
      Reaches onExit (pl.atomAddr fcloseAtom.id + 168#64)
        (CodeAtomLoaded fcloseAtom pl ∗ ctxOflUlk ∗ ctxFree ∗ regsOwn rb1 ∗
         ptsTo (rb0.sp - 48#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
         ptsTo (rb0.sp - 48#64 + 16#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
         ptsToUninit (rb0.sp - 48#64 + 32#64) 8 ∗ ptsToUninit (rb0.sp - 48#64 + 40#64) 8 ∗
         StackBelow (rb0.sp - 48#64) (cap - 48) ∗
         ptsTo f .full (leBytes32 flags) ∗
         ptsTo (f + 0x68#64) .full (leBytes64 prevPtr) ∗
         ptsTo (f + 0x70#64) .full (leBytes64 nextPtr) ∗
         ptsTo headSlot .full (leBytes64 oflHead) ∗
         (if prevPtr ≠ 0#64 then ptsTo (prevPtr + 0x70#64) .full (leBytes64 nextPtr) else emp) ∗
         (if nextPtr ≠ 0#64 then ptsTo (nextPtr + 0x68#64) .full (leBytes64 oldNextPrev) else emp) ∗ M2)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp cap ∗
          ⌜BitVec.truncate 32 rb'.x0 = ret32⌝ ∗ Q) := by
    intro rb1 hx01 h191 h201 h291 hsp1 hcs1
    have hrb1 : rb1 = { rb1 with x0 := headSlot, x19 := f, x29 := rb0.sp - 48#64, sp := rb0.sp - 48#64 } := by
      cases rb1; dsimp only at hx01 h191 h291 hsp1; subst hx01 h191 h291 hsp1; rfl
    rw [hrb1]
    have hcontNext : ∀ (rb2 : MachineRegs),
        rb2.x0 = headSlot → rb2.x19 = f → BitVec.truncate 32 rb2.x20 = ret32 →
        rb2.x29 = rb0.sp - 48#64 → rb2.sp = rb0.sp - 48#64 →
        CalleeSavedPreserved { rb0 with x19 := rb2.x19, x20 := rb2.x20, x29 := rb2.x29, sp := rb2.sp } rb2 →
        Reaches onExit (pl.atomAddr fcloseAtom.id + 184#64)
          (CodeAtomLoaded fcloseAtom pl ∗ ctxOflUlk ∗ ctxFree ∗ regsOwn rb2 ∗
           ptsTo (rb0.sp - 48#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
           ptsTo (rb0.sp - 48#64 + 16#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
           ptsToUninit (rb0.sp - 48#64 + 32#64) 8 ∗ ptsToUninit (rb0.sp - 48#64 + 40#64) 8 ∗
           StackBelow (rb0.sp - 48#64) (cap - 48) ∗
           ptsTo f .full (leBytes32 flags) ∗
           ptsTo (f + 0x68#64) .full (leBytes64 prevPtr) ∗
           ptsTo (f + 0x70#64) .full (leBytes64 nextPtr) ∗
           ptsTo headSlot .full (leBytes64 oflHead) ∗
           (if prevPtr ≠ 0#64 then ptsTo (prevPtr + 0x70#64) .full (leBytes64 nextPtr) else emp) ∗
           (if nextPtr ≠ 0#64 then ptsTo (nextPtr + 0x68#64) .full (leBytes64 prevPtr) else emp) ∗ M2)
          (fun pc' => ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
            ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp cap ∗
            ⌜BitVec.truncate 32 rb'.x0 = ret32⌝ ∗ Q) := by
      intro rb2 hx02 h192 h202 h292 hsp2 hcs2
      have hrb2 : rb2 = { rb2 with x0 := headSlot, x19 := f, x29 := rb0.sp - 48#64, sp := rb0.sp - 48#64 } := by
        cases rb2; dsimp only at hx02 h192 h292 hsp2; subst hx02 h192 h292 hsp2; rfl
      rw [hrb2]
      have hcontFree : ∀ (rb3 : MachineRegs),
          rb3.x19 = f → BitVec.truncate 32 rb3.x20 = ret32 →
          rb3.x29 = rb0.sp - 48#64 → rb3.sp = rb0.sp - 48#64 →
          CalleeSavedPreserved { rb0 with x19 := rb3.x19, x20 := rb3.x20, x29 := rb3.x29, sp := rb3.sp } rb3 →
          Reaches onExit (pl.atomAddr fcloseAtom.id + 196#64)
            (CodeAtomLoaded fcloseAtom pl ∗ ctxOflUlk ∗ ctxFree ∗ regsOwn rb3 ∗
             ptsTo (rb0.sp - 48#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
             ptsTo (rb0.sp - 48#64 + 16#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
             ptsToUninit (rb0.sp - 48#64 + 32#64) 8 ∗ ptsToUninit (rb0.sp - 48#64 + 40#64) 8 ∗
             StackBelow (rb0.sp - 48#64) (cap - 48) ∗
             ptsTo f .full (leBytes32 flags) ∗
             ptsTo (f + 0x68#64) .full (leBytes64 prevPtr) ∗
             ptsTo (f + 0x70#64) .full (leBytes64 nextPtr) ∗
             ptsTo headSlot .full (leBytes64 (if oflHead = f then nextPtr else oflHead)) ∗
             (if prevPtr ≠ 0#64 then ptsTo (prevPtr + 0x70#64) .full (leBytes64 nextPtr) else emp) ∗
             (if nextPtr ≠ 0#64 then ptsTo (nextPtr + 0x68#64) .full (leBytes64 prevPtr) else emp) ∗ M2)
            (fun pc' => ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
              ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp cap ∗
              ⌜BitVec.truncate 32 rb'.x0 = ret32⌝ ∗ Q) := by
        intro rb3 h193 h203 h293 hsp3 hcs3
        have hrb3 : rb3 = { rb3 with x19 := f, x29 := rb0.sp - 48#64, sp := rb0.sp - 48#64 } := by
          cases rb3; dsimp only at h193 h293 hsp3; subst h193 h293 hsp3; rfl
        rw [hrb3]
        sym_call hOflUlk
        have hlgl : (leBytes64 getlnBuf).length = 8 := leBytes64_len_oc _
        sym_steps
        sym_call hFree1
        sym_steps
        sym_call hFree2
        sym_steps
        sym_stack_free
        sym_ret
      sym_step; sym_step
      by_cases hhf : oflHead = f
      · subst hhf
        sym_step; sym_step; sym_step; sym_step
        rw [ite_eq_left_of_eq_true (h := eq_true rfl)] at hcontFree
        refine Reaches.mono_pre (by sep_cancel) (hcontFree _ ?_ ?_ ?_ ?_ ?_)
        · rfl
        · exact h202
        · rfl
        · rfl
        · exact { x19_eq := rfl, x20_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                  x21_eq := hcs2.x21_eq, x22_eq := hcs2.x22_eq, x23_eq := hcs2.x23_eq,
                  x24_eq := hcs2.x24_eq, x25_eq := hcs2.x25_eq, x26_eq := hcs2.x26_eq,
                  x27_eq := hcs2.x27_eq, x28_eq := hcs2.x28_eq, d8_eq := hcs2.d8_eq,
                  d9_eq := hcs2.d9_eq, d10_eq := hcs2.d10_eq, d11_eq := hcs2.d11_eq,
                  d12_eq := hcs2.d12_eq, d13_eq := hcs2.d13_eq, d14_eq := hcs2.d14_eq,
                  d15_eq := hcs2.d15_eq }
      · have hne : (oflHead == f) = false := beq_false_of_ne hhf
        sym_branch
        rw [ite_eq_right_of_eq_false (h := eq_false hhf)] at hcontFree
        refine Reaches.mono_pre (by sep_cancel) (hcontFree _ ?_ ?_ ?_ ?_ ?_)
        · rfl
        · exact h202
        · rfl
        · rfl
        · exact { x19_eq := rfl, x20_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                  x21_eq := hcs2.x21_eq, x22_eq := hcs2.x22_eq, x23_eq := hcs2.x23_eq,
                  x24_eq := hcs2.x24_eq, x25_eq := hcs2.x25_eq, x26_eq := hcs2.x26_eq,
                  x27_eq := hcs2.x27_eq, x28_eq := hcs2.x28_eq, d8_eq := hcs2.d8_eq,
                  d9_eq := hcs2.d9_eq, d10_eq := hcs2.d10_eq, d11_eq := hcs2.d11_eq,
                  d12_eq := hcs2.d12_eq, d13_eq := hcs2.d13_eq, d14_eq := hcs2.d14_eq,
                  d15_eq := hcs2.d15_eq }
    sym_step
    by_cases hn0 : nextPtr = 0#64
    · subst hn0
      simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hcontNext ⊢
      sym_step
      refine Reaches.mono_pre (by sep_cancel) (hcontNext _ ?_ ?_ ?_ ?_ ?_ ?_)
      · rfl
      · rfl
      · exact h201
      · rfl
      · rfl
      · exact { x19_eq := rfl, x20_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                x21_eq := hcs1.x21_eq, x22_eq := hcs1.x22_eq, x23_eq := hcs1.x23_eq,
                x24_eq := hcs1.x24_eq, x25_eq := hcs1.x25_eq, x26_eq := hcs1.x26_eq,
                x27_eq := hcs1.x27_eq, x28_eq := hcs1.x28_eq, d8_eq := hcs1.d8_eq,
                d9_eq := hcs1.d9_eq, d10_eq := hcs1.d10_eq, d11_eq := hcs1.d11_eq,
                d12_eq := hcs1.d12_eq, d13_eq := hcs1.d13_eq, d14_eq := hcs1.d14_eq,
                d15_eq := hcs1.d15_eq }
    · rw [ite_eq_left_of_eq_true (h := eq_true hn0)] at hcontNext ⊢
      have hne : (nextPtr == 0#64) = false := beq_false_of_ne hn0
      have hlnp : (leBytes64 oldNextPrev).length = 8 := leBytes64_len_oc _
      sym_branch
      sym_step; sym_step
      refine Reaches.mono_pre (by sep_cancel) (hcontNext _ ?_ ?_ ?_ ?_ ?_ ?_)
      · rfl
      · rfl
      · exact h201
      · rfl
      · rfl
      · exact { x19_eq := rfl, x20_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                x21_eq := hcs1.x21_eq, x22_eq := hcs1.x22_eq, x23_eq := hcs1.x23_eq,
                x24_eq := hcs1.x24_eq, x25_eq := hcs1.x25_eq, x26_eq := hcs1.x26_eq,
                x27_eq := hcs1.x27_eq, x28_eq := hcs1.x28_eq, d8_eq := hcs1.d8_eq,
                d9_eq := hcs1.d9_eq, d10_eq := hcs1.d10_eq, d11_eq := hcs1.d11_eq,
                d12_eq := hcs1.d12_eq, d13_eq := hcs1.d13_eq, d14_eq := hcs1.d14_eq,
                d15_eq := hcs1.d15_eq }
  sym_step
  by_cases hp0 : prevPtr = 0#64
  · subst hp0
    simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hcontPrev ⊢
    sym_step
    refine Reaches.mono_pre (by sep_cancel) (hcontPrev _ ?_ ?_ ?_ ?_ ?_ ?_)
    · rfl
    · rfl
    · exact h20
    · rfl
    · rfl
    · exact { x19_eq := rfl, x20_eq := rfl, x29_eq := rfl, sp_eq := rfl,
              x21_eq := hcsOuter.x21_eq, x22_eq := hcsOuter.x22_eq, x23_eq := hcsOuter.x23_eq,
              x24_eq := hcsOuter.x24_eq, x25_eq := hcsOuter.x25_eq, x26_eq := hcsOuter.x26_eq,
              x27_eq := hcsOuter.x27_eq, x28_eq := hcsOuter.x28_eq,
              d8_eq := hcsOl.d8_eq.trans (hcsUn.d8_eq.trans hcsOuter.d8_eq),
              d9_eq := hcsOl.d9_eq.trans (hcsUn.d9_eq.trans hcsOuter.d9_eq),
              d10_eq := hcsOl.d10_eq.trans (hcsUn.d10_eq.trans hcsOuter.d10_eq),
              d11_eq := hcsOl.d11_eq.trans (hcsUn.d11_eq.trans hcsOuter.d11_eq),
              d12_eq := hcsOl.d12_eq.trans (hcsUn.d12_eq.trans hcsOuter.d12_eq),
              d13_eq := hcsOl.d13_eq.trans (hcsUn.d13_eq.trans hcsOuter.d13_eq),
              d14_eq := hcsOl.d14_eq.trans (hcsUn.d14_eq.trans hcsOuter.d14_eq),
              d15_eq := hcsOl.d15_eq.trans (hcsUn.d15_eq.trans hcsOuter.d15_eq) }
  · rw [ite_eq_left_of_eq_true (h := eq_true hp0)] at hcontPrev ⊢
    have hne : (prevPtr == 0#64) = false := beq_false_of_ne hp0
    have hlpn : (leBytes64 oldPrevNext).length = 8 := leBytes64_len_oc _
    sym_branch
    sym_step; sym_step
    refine Reaches.mono_pre (by sep_cancel) (hcontPrev _ ?_ ?_ ?_ ?_ ?_ ?_)
    · rfl
    · rfl
    · exact h20
    · rfl
    · rfl
    · exact { x19_eq := rfl, x20_eq := rfl, x29_eq := rfl, sp_eq := rfl,
              x21_eq := hcsOuter.x21_eq, x22_eq := hcsOuter.x22_eq, x23_eq := hcsOuter.x23_eq,
              x24_eq := hcsOuter.x24_eq, x25_eq := hcsOuter.x25_eq, x26_eq := hcsOuter.x26_eq,
              x27_eq := hcsOuter.x27_eq, x28_eq := hcsOuter.x28_eq,
              d8_eq := hcsOl.d8_eq.trans (hcsUn.d8_eq.trans hcsOuter.d8_eq),
              d9_eq := hcsOl.d9_eq.trans (hcsUn.d9_eq.trans hcsOuter.d9_eq),
              d10_eq := hcsOl.d10_eq.trans (hcsUn.d10_eq.trans hcsOuter.d10_eq),
              d11_eq := hcsOl.d11_eq.trans (hcsUn.d11_eq.trans hcsOuter.d11_eq),
              d12_eq := hcsOl.d12_eq.trans (hcsUn.d12_eq.trans hcsOuter.d12_eq),
              d13_eq := hcsOl.d13_eq.trans (hcsUn.d13_eq.trans hcsOuter.d13_eq),
              d14_eq := hcsOl.d14_eq.trans (hcsUn.d14_eq.trans hcsOuter.d14_eq),
              d15_eq := hcsOl.d15_eq.trans (hcsUn.d15_eq.trans hcsOuter.d15_eq) }

private theorem fclose_unlocked_perm_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxFl ctxCl : SepProp} [SepPersistent ctxFl] [SepPersistent ctxCl]
    (f closeFn : BitVec 64) (lock flags flushRet closeRet : BitVec 32)
    (dqLock dqCl dqFlags : Dfrac) (flStk clStk : Nat) (P M Q : SepProp)
    (hVenFl : pl.veneerAt fcloseAtom.id 24 = none)
    (hFl : AbiCallOk onExit (pl.symAddr "fflush") ctxFl
      { stackNeed := flStk, pre := fun rb => ⌜rb.x0 = f⌝ ∗ P,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = flushRet⌝ ∗
          ptsTo (f + 0x18#64) dqCl (leBytes64 closeFn) ∗ M })
    (hCl : AbiCallOk onExit closeFn ctxCl
      { stackNeed := clStk,
        pre := fun rb => ⌜rb.x0 = f⌝ ∗ ptsTo (f + 0x18#64) dqCl (leBytes64 closeFn) ∗ M,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = closeRet⌝ ∗
          ptsTo f dqFlags (leBytes32 flags) ∗ Q }) :
    AbiCallOk onExit (pl.atomAddr fcloseAtom.id)
      (CodeAtomLoaded fcloseAtom pl ∗ ctxFl ∗ ctxCl)
      (fcloseUnlockedPermSpec f lock flags flushRet closeRet dqLock dqFlags flStk clStk P Q) := by
  intro rb0 cap hsp hcap
  dsimp only [fcloseUnlockedPermSpec] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = f ∧ lock.toInt < 0 ∧ (flags &&& 1#32) ≠ 0#32⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hlt, hPerm⟩ => ?_)
  have hcap48 : 48 ≤ cap := by omega
  sym_stack_alloc 48
  rw [← hx0] at hFl hCl ⊢
  refine Reaches.mono_pre
    (P' := (ptsToUninit (rb0.sp - 48#64) 16 ∗ ptsToUninit (rb0.sp - 48#64 + 16#64) 16 ∗
            ptsToUninit (rb0.sp - 48#64 + 32#64) 8 ∗ ptsToUninit (rb0.sp - 48#64 + 40#64) 8) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono (split_ptsToUninit_48_oc (rb0.sp - 48#64)) Entails.rfl)) ?_
  have hlenLk : (leBytes32 lock).length = 4 := leBytes32_len_oc _
  have hb31 : (BitVec.zeroExtend 64 lock).getLsbD 31 = true := bit31_of_lt_zero_oc lock hlt
  sym_steps
  sym_call hFl
  have hcs1 := hcs
  refine Reaches.mono_pre (P' := ⌜BitVec.truncate 32 rb_ret.x0 = flushRet⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hfl => ?_)
  have hlenCl : (leBytes64 closeFn).length = 8 := leBytes64_len_oc _
  sym_steps
  sym_call hCl
  have hcs2 := hcs
  refine Reaches.mono_pre (P' := ⌜BitVec.truncate 32 rb_ret.x0 = closeRet⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hcl => ?_)
  sym_step
  refine Reaches.conseq (by sep_cancel)
    (fun pc' => by
      refine Entails.trans (by sep_perm) ?_
      refine sepConj_mono Entails.rfl ?_
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb')
      sep_perm)
    (Reaches.frame (R := ptsTo (rb0.x0 + 0x8c#64) dqLock (leBytes32 lock))
      (fclose_post_perm_ok onExit pl rb0 cap rb0.x0 flags (flushRet ||| closeRet) dqFlags Q
        hsp hsp_bound hcap48 hPerm _ ?_ ?_ ?_ ?_ ?_))
  · rfl
  · dsimp only; rw [orr_w_trunc32_oc, hfl, hcl]
  · rfl
  · rfl
  · exact { x19_eq := rfl, x20_eq := rfl, x29_eq := rfl, sp_eq := rfl,
            d8_eq := hcs2.d8_eq.trans hcs1.d8_eq, d9_eq := hcs2.d9_eq.trans hcs1.d9_eq,
            d10_eq := hcs2.d10_eq.trans hcs1.d10_eq, d11_eq := hcs2.d11_eq.trans hcs1.d11_eq,
            d12_eq := hcs2.d12_eq.trans hcs1.d12_eq, d13_eq := hcs2.d13_eq.trans hcs1.d13_eq,
            d14_eq := hcs2.d14_eq.trans hcs1.d14_eq, d15_eq := hcs2.d15_eq.trans hcs1.d15_eq }

private theorem fclose_unlocked_heap_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxFl ctxCl ctxUnlist ctxOflLk ctxOflUlk ctxFree : SepProp}
    [SepPersistent ctxFl] [SepPersistent ctxCl] [SepPersistent ctxUnlist]
    [SepPersistent ctxOflLk] [SepPersistent ctxOflUlk] [SepPersistent ctxFree]
    (f closeFn : BitVec 64) (lock flags flushRet closeRet : BitVec 32)
    (prevPtr nextPtr headSlot oflHead oldPrevNext oldNextPrev getlnBuf : BitVec 64)
    (dqLock dqCl : Dfrac)
    (flStk clStk unlistStk oflLkStk oflUlkStk free1Stk free2Stk : Nat)
    (P M0 M1 M2 M3 M4 M5 Q : SepProp)
    (hNotPerm : (flags &&& 1#32) = 0#32)
    (hDefUnlist : pl.isUndefWeakTarget (.sym "__unlist_locked_file" true) = false)
    (hVenFl : pl.veneerAt fcloseAtom.id 24 = none)
    (hVenUnlist : pl.veneerAt fcloseAtom.id 144 = none)
    (hVenOflLk : pl.veneerAt fcloseAtom.id 148 = none)
    (hVenOflUlk : pl.veneerAt fcloseAtom.id 196 = none)
    (hVenFree1 : pl.veneerAt fcloseAtom.id 204 = none)
    (hVenFree2 : pl.veneerAt fcloseAtom.id 212 = none)
    (hFl : AbiCallOk onExit (pl.symAddr "fflush") ctxFl
      { stackNeed := flStk,
        pre := fun rb => ⌜rb.x0 = f⌝ ∗ ptsTo (f + 0x8c#64) dqLock (leBytes32 lock) ∗ P,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = flushRet⌝ ∗
          ptsTo (f + 0x18#64) dqCl (leBytes64 closeFn) ∗ M0 })
    (hCl : AbiCallOk onExit closeFn ctxCl
      { stackNeed := clStk,
        pre := fun rb => ⌜rb.x0 = f⌝ ∗ ptsTo (f + 0x18#64) dqCl (leBytes64 closeFn) ∗ M0,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = closeRet⌝ ∗
          ptsTo f .full (leBytes32 flags) ∗ M1 })
    (hUnlist : AbiCallOk onExit (pl.symAddr "__unlist_locked_file") ctxUnlist
      { stackNeed := unlistStk, pre := fun rb => ⌜rb.x0 = f⌝ ∗ M1, post := fun _ _ => M2 })
    (hOflLk : AbiCallOk onExit (pl.symAddr "__ofl_lock") ctxOflLk
      { stackNeed := oflLkStk, pre := fun _ => M2,
        post := fun _ rb' => ⌜rb'.x0 = headSlot⌝ ∗
          ptsTo (f + 0x68#64) .full (leBytes64 prevPtr) ∗
          ptsTo (f + 0x70#64) .full (leBytes64 nextPtr) ∗
          ptsTo headSlot .full (leBytes64 oflHead) ∗
          (if prevPtr ≠ 0#64 then ptsTo (prevPtr + 0x70#64) .full (leBytes64 oldPrevNext) else emp) ∗
          (if nextPtr ≠ 0#64 then ptsTo (nextPtr + 0x68#64) .full (leBytes64 oldNextPrev) else emp) ∗ M3 })
    (hOflUlk : AbiCallOk onExit (pl.symAddr "__ofl_unlock") ctxOflUlk
      { stackNeed := oflUlkStk,
        pre := fun _ =>
          ptsTo (f + 0x68#64) .full (leBytes64 prevPtr) ∗
          ptsTo (f + 0x70#64) .full (leBytes64 nextPtr) ∗
          ptsTo headSlot .full (leBytes64 (if oflHead = f then nextPtr else oflHead)) ∗
          (if prevPtr ≠ 0#64 then ptsTo (prevPtr + 0x70#64) .full (leBytes64 nextPtr) else emp) ∗
          (if nextPtr ≠ 0#64 then ptsTo (nextPtr + 0x68#64) .full (leBytes64 prevPtr) else emp) ∗ M3,
        post := fun _ _ => ptsTo (f + 0xa8#64) .full (leBytes64 getlnBuf) ∗ M4 })
    (hFree1 : AbiCallOk onExit (pl.symAddr "free") ctxFree
      { stackNeed := free1Stk,
        pre := fun rb => ⌜rb.x0 = getlnBuf⌝ ∗
          ptsTo f .full (leBytes32 flags) ∗ ptsTo (f + 0xa8#64) .full (leBytes64 getlnBuf) ∗ M4,
        post := fun _ _ => M5 })
    (hFree2 : AbiCallOk onExit (pl.symAddr "free") ctxFree
      { stackNeed := free2Stk, pre := fun rb => ⌜rb.x0 = f⌝ ∗ M5, post := fun _ _ => Q }) :
    AbiCallOk onExit (pl.atomAddr fcloseAtom.id)
      (CodeAtomLoaded fcloseAtom pl ∗ ctxFl ∗ ctxCl ∗ ctxUnlist ∗ ctxOflLk ∗ ctxOflUlk ∗ ctxFree)
      (fcloseUnlockedHeapSpec f lock flushRet closeRet dqLock
        (max (max flStk clStk) (max (max unlistStk (max oflLkStk oflUlkStk)) (max free1Stk free2Stk))) P Q) := by
  intro rb0 cap hsp hcap
  dsimp only [fcloseUnlockedHeapSpec] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = f ∧ lock.toInt < 0⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hlt⟩ => ?_)
  have hcap48 : 48 ≤ cap := by omega
  sym_stack_alloc 48
  rw [← hx0] at hFl hCl hUnlist hOflLk hOflUlk hFree1 hFree2 ⊢
  refine Reaches.mono_pre
    (P' := (ptsToUninit (rb0.sp - 48#64) 16 ∗ ptsToUninit (rb0.sp - 48#64 + 16#64) 16 ∗
            ptsToUninit (rb0.sp - 48#64 + 32#64) 8 ∗ ptsToUninit (rb0.sp - 48#64 + 40#64) 8) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono (split_ptsToUninit_48_oc (rb0.sp - 48#64)) Entails.rfl)) ?_
  have hlenLk : (leBytes32 lock).length = 4 := leBytes32_len_oc _
  have hb31 : (BitVec.zeroExtend 64 lock).getLsbD 31 = true := bit31_of_lt_zero_oc lock hlt
  sym_steps
  sym_call hFl
  have hcs1 := hcs
  refine Reaches.mono_pre (P' := ⌜BitVec.truncate 32 rb_ret.x0 = flushRet⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hfl => ?_)
  have hlenCl : (leBytes64 closeFn).length = 8 := leBytes64_len_oc _
  sym_steps
  sym_call hCl
  have hcs2 := hcs
  refine Reaches.mono_pre (P' := ⌜BitVec.truncate 32 rb_ret.x0 = closeRet⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hcl => ?_)
  sym_step
  refine Reaches.mono_pre (by sep_cancel)
    (fclose_post_heap_ok onExit pl rb0 cap rb0.x0 flags (flushRet ||| closeRet)
      prevPtr nextPtr headSlot oflHead oldPrevNext oldNextPrev getlnBuf
      unlistStk oflLkStk oflUlkStk free1Stk free2Stk M1 M2 M3 M4 M5 Q
      hsp hsp_bound (by omega) hNotPerm hDefUnlist hVenUnlist hVenOflLk hVenOflUlk hVenFree1 hVenFree2
      hUnlist hOflLk hOflUlk hFree1 hFree2 _ ?_ ?_ ?_ ?_ ?_)
  · rfl
  · dsimp only; rw [orr_w_trunc32_oc, hfl, hcl]
  · rfl
  · rfl
  · exact { x19_eq := rfl, x20_eq := rfl, x29_eq := rfl, sp_eq := rfl,
            d8_eq := hcs2.d8_eq.trans hcs1.d8_eq, d9_eq := hcs2.d9_eq.trans hcs1.d9_eq,
            d10_eq := hcs2.d10_eq.trans hcs1.d10_eq, d11_eq := hcs2.d11_eq.trans hcs1.d11_eq,
            d12_eq := hcs2.d12_eq.trans hcs1.d12_eq, d13_eq := hcs2.d13_eq.trans hcs1.d13_eq,
            d14_eq := hcs2.d14_eq.trans hcs1.d14_eq, d15_eq := hcs2.d15_eq.trans hcs1.d15_eq }

/-! ## 5. Machine-Code Proofs: `__fdopen` -/

private theorem fdopen_invalid_mode_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxStr ctxErr : SepProp} [SepPersistent ctxStr] [SepPersistent ctxErr]
    (fd : BitVec 32) (modePtr errPtr : BitVec 64) (m0 : BitVec 8) (oldErr : BitVec 32)
    (dqM : Dfrac) (strStk errStk : Nat) (P M : SepProp)
    (hVenStr : pl.veneerAt fdopenAtom.id 36 = none)
    (hVenErr : pl.veneerAt fdopenAtom.id 300 = none)
    (hStr : AbiCallOk onExit (pl.symAddr "strchr") ctxStr
      { stackNeed := strStk,
        pre := fun rb => ⌜rb.x0 = pl.atomAddr fdopen_str1_8AtomId ∧
          BitVec.truncate 32 rb.x1 = BitVec.zeroExtend 32 m0⌝ ∗ P,
        post := fun _ rb' => ⌜rb'.x0 = 0#64⌝ ∗ M })
    (hErr : AbiCallOk onExit (pl.symAddr "___errno_location") ctxErr
      { stackNeed := errStk, pre := fun _ => M,
        post := fun _ rb' => ⌜rb'.x0 = errPtr⌝ ∗ ptsTo errPtr .full (leBytes32 oldErr) ∗ P }) :
    AbiCallOk onExit (pl.atomAddr fdopenAtom.id)
      (CodeAtomLoaded fdopenAtom pl ∗ ctxStr ∗ ctxErr)
      (fdopenInvalidModeSpec fd modePtr m0 dqM (max strStk errStk) P
        (ptsTo errPtr .full (leBytes32 22#32) ∗ P)) := by
  intro rb0 cap hsp hcap
  dsimp only [fdopenInvalidModeSpec] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜BitVec.truncate 32 rb0.x0 = fd ∧ rb0.x1 = modePtr⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨_, hx1⟩ => ?_)
  have hcap64 : 64 ≤ cap := by omega
  sym_stack_alloc 64
  rw [← hx1]
  refine Reaches.mono_pre
    (P' := (ptsToUninit (rb0.sp - 64#64) 16 ∗ ptsToUninit (rb0.sp - 64#64 + 16#64) 16 ∗
            ptsToUninit (rb0.sp - 64#64 + 32#64) 8 ∗ ptsToUninit (rb0.sp - 64#64 + 40#64) 24) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono (split_ptsToUninit_64_oc (rb0.sp - 64#64)) Entails.rfl)) ?_
  sym_steps
  sym_call hStr
  refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = 0#64⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hs0 => ?_)
  rw [hs0]
  sym_steps
  sym_call hErr
  refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = errPtr⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun he => ?_)
  rw [he]
  have hle : (leBytes32 oldErr).length = 4 := leBytes32_len_oc _
  sym_steps
  sym_stack_free
  sym_ret

private theorem fdopen_read_ok_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxStr ctxMal ctxMem ctxOfl : SepProp}
    [SepPersistent ctxStr] [SepPersistent ctxMal] [SepPersistent ctxMem] [SepPersistent ctxOfl]
    (fd : BitVec 32) (modePtr fRet hitRwa : BitVec 64)
    (dqM dqLibc : Dfrac) (str1Stk malStk memStk str2Stk str3Stk oflStk : Nat)
    (P M1 M2 M3 M4 M5 Q : SepProp) (old232 : List (BitVec 8))
    (hHitNe : hitRwa ≠ 0#64) (_hOldLen : old232.length = 232)
    (hVenStr1 : pl.veneerAt fdopenAtom.id 36 = none)
    (hVenMal : pl.veneerAt fdopenAtom.id 48 = none)
    (hVenMem : pl.veneerAt fdopenAtom.id 68 = none)
    (hVenStr2 : pl.veneerAt fdopenAtom.id 80 = none)
    (hVenStr3 : pl.veneerAt fdopenAtom.id 96 = none)
    (hVenOfl : pl.veneerAt fdopenAtom.id 268 = none)
    (hStr1 : AbiCallOk onExit (pl.symAddr "strchr") ctxStr
      { stackNeed := str1Stk,
        pre := fun rb => ⌜rb.x0 = pl.atomAddr fdopen_str1_8AtomId ∧
          BitVec.truncate 32 rb.x1 = 0x72#32⌝ ∗ P,
        post := fun _ rb' => ⌜rb'.x0 = hitRwa⌝ ∗ M1 })
    (hMal : AbiCallOk onExit (pl.symAddr "malloc") ctxMal
      { stackNeed := malStk, pre := fun rb => ⌜rb.x0 = 0x4f0#64⌝ ∗ M1,
        post := fun _ rb' => ⌜rb'.x0 = fRet⌝ ∗ ptsTo fRet .full old232 ∗ M2 })
    (hMem : AbiCallOk onExit (pl.symAddr "memset") ctxMem
      { stackNeed := memStk,
        pre := fun rb => ⌜rb.x0 = fRet ∧ BitVec.truncate 32 rb.x1 = 0#32 ∧ rb.x2 = 0xe8#64⌝ ∗
          ptsTo fRet .full old232 ∗ M2,
        post := fun _ _ => ptsTo fRet .full (List.replicate 232 0#8) ∗ M3 })
    (hStr2 : AbiCallOk onExit (pl.symAddr "strchr") ctxStr
      { stackNeed := str2Stk,
        pre := fun rb => ⌜rb.x0 = modePtr ∧ BitVec.truncate 32 rb.x1 = 0x2b#32⌝ ∗ M3,
        post := fun _ rb' => ⌜rb'.x0 = 0#64⌝ ∗ M4 })
    (hStr3 : AbiCallOk onExit (pl.symAddr "strchr") ctxStr
      { stackNeed := str3Stk,
        pre := fun rb => ⌜rb.x0 = modePtr ∧ BitVec.truncate 32 rb.x1 = 0x65#32⌝ ∗ M4,
        post := fun _ rb' => ⌜rb'.x0 = 0#64⌝ ∗ M5 })
    (hOfl : AbiCallOk onExit (pl.symAddr "__ofl_add") ctxOfl
      { stackNeed := oflStk,
        pre := fun rb => ⌜rb.x0 = fRet⌝ ∗ fdopenReadFileFields pl fRet fd ∗ M5,
        post := fun _ rb' => ⌜rb'.x0 = fRet⌝ ∗ Q }) :
    AbiCallOk onExit (pl.atomAddr fdopenAtom.id)
      (CodeAtomLoaded fdopenAtom pl ∗ ctxStr ∗ ctxMal ∗ ctxMem ∗ ctxOfl)
      (fdopenReadOkSpec pl fd modePtr fRet dqM dqLibc
        (max (max str1Stk malStk) (max (max memStk str2Stk) (max str3Stk oflStk))) P Q) := by
  intro rb0 cap hsp hcap
  dsimp only [fdopenReadOkSpec] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜BitVec.truncate 32 rb0.x0 = fd ∧ rb0.x1 = modePtr ∧ fRet ≠ 0#64⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hfd, hx1, hfNe⟩ => ?_)
  have hcap64 : 64 ≤ cap := by omega
  sym_stack_alloc 64
  rw [← hx1] at hStr2 hStr3 ⊢
  refine Reaches.mono_pre
    (P' := (ptsToUninit (rb0.sp - 64#64) 16 ∗ ptsToUninit (rb0.sp - 64#64 + 16#64) 16 ∗
            ptsToUninit (rb0.sp - 64#64 + 32#64) 8 ∗ ptsToUninit (rb0.sp - 64#64 + 40#64) 24) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono (split_ptsToUninit_64_oc (rb0.sp - 64#64)) Entails.rfl)) ?_
  sym_steps
  sym_call hStr1
  refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = hitRwa⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hh => ?_)
  rw [hh]
  have hhNe : (hitRwa == 0#64) = false := beq_false_of_ne hHitNe
  sym_branch
  sym_steps
  sym_call hMal
  refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = fRet⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hf => ?_)
  rw [hf]
  have hfNeB : (fRet == 0#64) = false := beq_false_of_ne hfNe
  sym_branch
  sym_steps
  sym_call hMem
  refine Reaches.mono_pre
    (P' := (ptsTo fRet .full (List.replicate 4 0#8) ∗
            ptsTo (fRet + 0x04#64) .full (List.replicate 20 0#8) ∗
            ptsTo (fRet + 0x18#64) .full (List.replicate 8 0#8) ∗
            ptsTo (fRet + 0x20#64) .full (List.replicate 32 0#8) ∗
            ptsTo (fRet + 0x40#64) .full (List.replicate 16 0#8) ∗
            ptsTo (fRet + 0x50#64) .full (List.replicate 8 0#8) ∗
            ptsTo (fRet + 0x58#64) .full (List.replicate 16 0#8) ∗
            ptsTo (fRet + 0x68#64) .full (List.replicate 16 0#8) ∗
            ptsTo (fRet + 0x78#64) .full (List.replicate 4 0#8) ∗
            ptsTo (fRet + 0x7c#64) .full (List.replicate 16 0#8) ∗
            ptsTo (fRet + 0x8c#64) .full (List.replicate 4 0#8) ∗
            ptsTo (fRet + 0x90#64) .full (List.replicate 4 0#8) ∗
            ptsTo (fRet + 0x94#64) .full (List.replicate 84 0#8)) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono (split_zero_232_file fRet) Entails.rfl)) ?_
  sym_steps
  sym_call hStr2
  refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = 0#64⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hs2 => ?_)
  rw [hs2]
  sym_steps
  sym_call hStr3
  refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = 0#64⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hs3 => ?_)
  rw [hs3]
  sym_steps
  have hfdEq : BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
       BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x0)) = fd := by
    rw [← hfd]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.truncate, BitVec.zeroExtend, hi]
  have hneg1 : BitVec.truncate 32 (18446744073709551615#64 : BitVec 64) = BitVec.ofInt 32 (-1) := by decide
  have hnowr : BitVec.truncate 32 (8#64 : BitVec 64) = muslF_NOWR := by decide
  simp only [add_pageOf_lo12Of_oc, hfdEq, hneg1, hnowr]
  dsimp only [fdopenReadFileFields] at hOfl
  sym_call hOfl
  refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = fRet⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hofl => ?_)
  rw [hofl]
  sym_steps
  sym_stack_free
  sym_ret

/-! ## 6. Machine-Code Proofs: `fopen` -/

private theorem fopen_invalid_mode_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxStr ctxErr : SepProp} [SepPersistent ctxStr] [SepPersistent ctxErr]
    (filePtr modePtr errPtr : BitVec 64) (m0 : BitVec 8) (oldErr : BitVec 32)
    (dqM : Dfrac) (strStk errStk : Nat) (P M : SepProp)
    (hVenStr : pl.veneerAt fopenAtom.id 36 = none)
    (hVenErr : pl.veneerAt fopenAtom.id 164 = none)
    (hStr : AbiCallOk onExit (pl.symAddr "strchr") ctxStr
      { stackNeed := strStk,
        pre := fun rb => ⌜rb.x0 = pl.atomAddr fopen_str1_8AtomId ∧
          BitVec.truncate 32 rb.x1 = BitVec.zeroExtend 32 m0⌝ ∗ P,
        post := fun _ rb' => ⌜rb'.x0 = 0#64⌝ ∗ M })
    (hErr : AbiCallOk onExit (pl.symAddr "___errno_location") ctxErr
      { stackNeed := errStk, pre := fun _ => M,
        post := fun _ rb' => ⌜rb'.x0 = errPtr⌝ ∗ ptsTo errPtr .full (leBytes32 oldErr) ∗ P }) :
    AbiCallOk onExit (pl.atomAddr fopenAtom.id)
      (CodeAtomLoaded fopenAtom pl ∗ ctxStr ∗ ctxErr)
      (fopenInvalidModeSpec filePtr modePtr m0 dqM (max strStk errStk) P
        (ptsTo errPtr .full (leBytes32 22#32) ∗ P)) := by
  intro rb0 cap hsp hcap
  dsimp only [fopenInvalidModeSpec] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = filePtr ∧ rb0.x1 = modePtr⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨_, hx1⟩ => ?_)
  have hcap48 : 48 ≤ cap := by omega
  sym_stack_alloc 48
  rw [← hx1]
  refine Reaches.mono_pre
    (P' := (ptsToUninit (rb0.sp - 48#64) 16 ∗ ptsToUninit (rb0.sp - 48#64 + 16#64) 16 ∗
            ptsToUninit (rb0.sp - 48#64 + 32#64) 8 ∗ ptsToUninit (rb0.sp - 48#64 + 40#64) 8) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono (split_ptsToUninit_48_oc (rb0.sp - 48#64)) Entails.rfl)) ?_
  sym_steps
  sym_call hStr
  refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = 0#64⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hs0 => ?_)
  rw [hs0]
  sym_steps
  sym_call hErr
  refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = errPtr⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun he => ?_)
  rw [he]
  have hle : (leBytes32 oldErr).length = 4 := leBytes32_len_oc _
  sym_steps
  sym_stack_free
  sym_ret

private theorem fopen_open_ok_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxExtra ctxStr ctxFm ctxSys ctxFd : SepProp}
    [SepPersistent ctxExtra] [SepPersistent ctxStr] [SepPersistent ctxFm] [SepPersistent ctxSys] [SepPersistent ctxFd]
    (filePtr modePtr hitRwa rawRet fRet : BitVec 64) (m0 : BitVec 8)
    (fmFlags fd32 : BitVec 32) (dqM : Dfrac)
    (strStk fmStk sysStk fdStk : Nat) (P M1 M2 M3 M4 Q : SepProp)
    (hHitNe : hitRwa ≠ 0#64) (hNoCloexec : fmFlags.getLsbD 19 = false)
    (hFdGe : 0 ≤ fd32.toInt) (hfNe : fRet ≠ 0#64)
    (hVenStr : pl.veneerAt fopenAtom.id 36 = none)
    (hVenFm : pl.veneerAt fopenAtom.id 48 = none)
    (hVenSys : pl.veneerAt fopenAtom.id 84 = none)
    (hVenFd : pl.veneerAt fopenAtom.id 128 = none)
    (hStr : AbiCallOk onExit (pl.symAddr "strchr") ctxStr
      { stackNeed := strStk,
        pre := fun rb => ⌜rb.x0 = pl.atomAddr fopen_str1_8AtomId ∧
          BitVec.truncate 32 rb.x1 = BitVec.zeroExtend 32 m0⌝ ∗ P,
        post := fun _ rb' => ⌜rb'.x0 = hitRwa⌝ ∗ M1 })
    (hFm : AbiCallOk onExit (pl.symAddr "__fmodeflags") ctxFm
      { stackNeed := fmStk, pre := fun rb => ⌜rb.x0 = modePtr⌝ ∗ M1,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = fmFlags⌝ ∗ M2 })
    (hOpenAt : ∀ (rSvc : MachineRegs),
      rSvc.x8 = 56#64 → rSvc.x0 = BitVec.ofInt 64 (-100) → rSvc.x1 = filePtr →
      rSvc.x2 = (fmFlags ||| 0x20000#32).signExtend 64 → rSvc.x3 = 0x1b6#64 →
      Reaches onExit (pl.atomAddr fopenAtom.id + 80#64)
        (CodeAtomLoaded fopenAtom pl ∗ ctxExtra ∗ regsOwn rSvc ∗ M2)
        (fun pc' => ⌜pc' = pl.atomAddr fopenAtom.id + 84#64⌝ ∗
          CodeAtomLoaded fopenAtom pl ∗ ctxExtra ∗ regsOwn { rSvc with x0 := rawRet } ∗ M3))
    (hSys : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctxSys
      { stackNeed := sysStk, pre := fun rb => ⌜rb.x0 = rawRet⌝ ∗ M3,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = fd32⌝ ∗ M4 })
    (hFd : AbiCallOk onExit (pl.symAddr "__fdopen") ctxFd
      { stackNeed := fdStk,
        pre := fun rb => ⌜BitVec.truncate 32 rb.x0 = fd32 ∧ rb.x1 = modePtr⌝ ∗ M4,
        post := fun _ rb' => ⌜rb'.x0 = fRet⌝ ∗ Q }) :
    AbiCallOk onExit (pl.atomAddr fopenAtom.id)
      (CodeAtomLoaded fopenAtom pl ∗ ctxExtra ∗ ctxStr ∗ ctxFm ∗ ctxSys ∗ ctxFd)
      (fopenOpenSpec filePtr modePtr fRet m0 dqM (max (max strStk fmStk) (max sysStk fdStk)) P Q) := by
  intro rb0 cap hsp hcap
  dsimp only [fopenOpenSpec] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = filePtr ∧ rb0.x1 = modePtr⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1⟩ => ?_)
  have hcap48 : 48 ≤ cap := by omega
  sym_stack_alloc 48
  rw [← hx0] at hOpenAt
  rw [← hx1] at hFm hFd ⊢
  refine Reaches.mono_pre
    (P' := (ptsToUninit (rb0.sp - 48#64) 16 ∗ ptsToUninit (rb0.sp - 48#64 + 16#64) 16 ∗
            ptsToUninit (rb0.sp - 48#64 + 32#64) 8 ∗ ptsToUninit (rb0.sp - 48#64 + 40#64) 8) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono (split_ptsToUninit_48_oc (rb0.sp - 48#64)) Entails.rfl)) ?_
  sym_steps
  sym_call hStr
  refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = hitRwa⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hh => ?_)
  rw [hh]
  have hhNe : (hitRwa == 0#64) = false := beq_false_of_ne hHitNe
  sym_branch
  sym_steps
  sym_call hFm
  let rFm := rb_ret
  refine Reaches.mono_pre (P' := ⌜BitVec.truncate 32 rFm.x0 = fmFlags⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hfm => ?_)
  sym_steps
  refine Reaches.bind (Reaches.mono_pre (by sep_cancel)
    (Reaches.frame
      (R := ctxStr ∗ ctxFm ∗ ctxSys ∗ ctxFd ∗ StackBelow (rb0.sp - 48#64) (cap - 48) ∗
            ptsTo rb0.x1 dqM [m0] ∗
            ptsTo (rb0.sp - 48#64 + 32#64) .full (leBytes64 rb0.x21) ∗
            ptsTo (rb0.sp - 48#64 + 16#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
            ptsTo (rb0.sp - 48#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsToUninit (rb0.sp - 48#64 + 40#64) 8)
      (hOpenAt _ ?_ ?_ ?_ ?_ ?_))) fun pc' => ?_
  · rfl
  · rfl
  · rfl
  · dsimp only; rw [hfm]; exact sxtw_orr_20000_oc fmFlags
  · rfl
  refine Reaches.mono_pre (P' := ⌜pc' = pl.atomAddr fopenAtom.id + 84#64⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hpc => ?_)
  subst hpc
  sym_call hSys
  refine Reaches.mono_pre (P' := ⌜BitVec.truncate 32 rb_ret.x0 = fd32⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hfd => ?_)
  have hb31 : rb_ret.x0.getLsbD 31 = false := by
    have h1 : rb_ret.x0.getLsbD 31 = fd32.msb := by
      rw [← hfd]; simp [BitVec.truncate, BitVec.msb_eq_getLsbD_last]
    rw [h1, BitVec.msb_eq_toInt]; exact decide_eq_false (by omega)
  have hb19 : (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
       BitVec.zeroExtend 64 (BitVec.truncate 32 rFm.x0)))).getLsbD 19 = false := by
    rw [hfm]
    simpa [BitVec.truncate, BitVec.zeroExtend] using hNoCloexec
  dsimp only [rFm] at hb19
  sym_steps
  sym_call hFd
  refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = fRet⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hf => ?_)
  rw [hf]
  have hfNeB : (fRet == 0#64) = false := beq_false_of_ne hfNe
  sym_branch
  sym_steps
  sym_stack_free
  sym_ret

private theorem fopen_open_err_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxExtra ctxStr ctxFm ctxSys : SepProp}
    [SepPersistent ctxExtra] [SepPersistent ctxStr] [SepPersistent ctxFm] [SepPersistent ctxSys]
    (filePtr modePtr hitRwa rawRet : BitVec 64) (m0 : BitVec 8)
    (fmFlags fd32 : BitVec 32) (dqM : Dfrac)
    (strStk fmStk sysStk : Nat) (P M1 M2 M3 Q : SepProp)
    (hHitNe : hitRwa ≠ 0#64) (hFdLt : fd32.toInt < 0)
    (hVenStr : pl.veneerAt fopenAtom.id 36 = none)
    (hVenFm : pl.veneerAt fopenAtom.id 48 = none)
    (hVenSys : pl.veneerAt fopenAtom.id 84 = none)
    (hStr : AbiCallOk onExit (pl.symAddr "strchr") ctxStr
      { stackNeed := strStk,
        pre := fun rb => ⌜rb.x0 = pl.atomAddr fopen_str1_8AtomId ∧
          BitVec.truncate 32 rb.x1 = BitVec.zeroExtend 32 m0⌝ ∗ P,
        post := fun _ rb' => ⌜rb'.x0 = hitRwa⌝ ∗ M1 })
    (hFm : AbiCallOk onExit (pl.symAddr "__fmodeflags") ctxFm
      { stackNeed := fmStk, pre := fun rb => ⌜rb.x0 = modePtr⌝ ∗ M1,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = fmFlags⌝ ∗ M2 })
    (hOpenAt : ∀ (rSvc : MachineRegs),
      rSvc.x8 = 56#64 → rSvc.x0 = BitVec.ofInt 64 (-100) → rSvc.x1 = filePtr →
      rSvc.x2 = (fmFlags ||| 0x20000#32).signExtend 64 → rSvc.x3 = 0x1b6#64 →
      Reaches onExit (pl.atomAddr fopenAtom.id + 80#64)
        (CodeAtomLoaded fopenAtom pl ∗ ctxExtra ∗ regsOwn rSvc ∗ M2)
        (fun pc' => ⌜pc' = pl.atomAddr fopenAtom.id + 84#64⌝ ∗
          CodeAtomLoaded fopenAtom pl ∗ ctxExtra ∗ regsOwn { rSvc with x0 := rawRet } ∗ M3))
    (hSys : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctxSys
      { stackNeed := sysStk, pre := fun rb => ⌜rb.x0 = rawRet⌝ ∗ M3,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = fd32⌝ ∗ Q }) :
    AbiCallOk onExit (pl.atomAddr fopenAtom.id)
      (CodeAtomLoaded fopenAtom pl ∗ ctxExtra ∗ ctxStr ∗ ctxFm ∗ ctxSys)
      (fopenOpenSpec filePtr modePtr 0#64 m0 dqM (max (max strStk fmStk) sysStk) P Q) := by
  intro rb0 cap hsp hcap
  dsimp only [fopenOpenSpec] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = filePtr ∧ rb0.x1 = modePtr⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1⟩ => ?_)
  have hcap48 : 48 ≤ cap := by omega
  sym_stack_alloc 48
  rw [← hx0] at hOpenAt
  rw [← hx1] at hFm ⊢
  refine Reaches.mono_pre
    (P' := (ptsToUninit (rb0.sp - 48#64) 16 ∗ ptsToUninit (rb0.sp - 48#64 + 16#64) 16 ∗
            ptsToUninit (rb0.sp - 48#64 + 32#64) 8 ∗ ptsToUninit (rb0.sp - 48#64 + 40#64) 8) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono (split_ptsToUninit_48_oc (rb0.sp - 48#64)) Entails.rfl)) ?_
  sym_steps
  sym_call hStr
  refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = hitRwa⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hh => ?_)
  rw [hh]
  have hhNe : (hitRwa == 0#64) = false := beq_false_of_ne hHitNe
  sym_branch
  sym_steps
  sym_call hFm
  let rFm := rb_ret
  refine Reaches.mono_pre (P' := ⌜BitVec.truncate 32 rFm.x0 = fmFlags⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hfm => ?_)
  sym_steps
  refine Reaches.bind (Reaches.mono_pre (by sep_cancel)
    (Reaches.frame
      (R := ctxStr ∗ ctxFm ∗ ctxSys ∗ StackBelow (rb0.sp - 48#64) (cap - 48) ∗
            ptsTo rb0.x1 dqM [m0] ∗
            ptsTo (rb0.sp - 48#64 + 32#64) .full (leBytes64 rb0.x21) ∗
            ptsTo (rb0.sp - 48#64 + 16#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
            ptsTo (rb0.sp - 48#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsToUninit (rb0.sp - 48#64 + 40#64) 8)
      (hOpenAt _ ?_ ?_ ?_ ?_ ?_))) fun pc' => ?_
  · rfl
  · rfl
  · rfl
  · dsimp only; rw [hfm]; exact sxtw_orr_20000_oc fmFlags
  · rfl
  refine Reaches.mono_pre (P' := ⌜pc' = pl.atomAddr fopenAtom.id + 84#64⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hpc => ?_)
  subst hpc
  sym_call hSys
  refine Reaches.mono_pre (P' := ⌜BitVec.truncate 32 rb_ret.x0 = fd32⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hfd => ?_)
  have hb31 : rb_ret.x0.getLsbD 31 = true := by
    have h1 : rb_ret.x0.getLsbD 31 = fd32.msb := by
      rw [← hfd]; simp [BitVec.truncate, BitVec.msb_eq_getLsbD_last]
    rw [h1, BitVec.msb_eq_toInt]; exact decide_eq_true (by omega)
  sym_steps
  sym_stack_free
  sym_ret

/-! ## 7. Public Interface -/

public section

/-- Persistent code context for `__register_locked_file`, `fclose`, `__fdopen`, and `fopen`. -/
@[expose] def stdioOpenCloseCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded register_locked_fileAtom pl ∗
  CodeAtomLoaded fcloseAtom pl ∗
  CodeAtomLoaded fdopenAtom pl ∗
  CodeAtomLoaded fopenAtom pl

instance instSepPersistentStdioOpenCloseCodeCtx (pl : LinkPlacement) :
    SepPersistent (stdioOpenCloseCodeCtx pl) := by
  unfold stdioOpenCloseCodeCtx; infer_instance

/-- Placement conditions for `__register_locked_file`, `fclose`, `__fdopen`, and `fopen`. -/
@[expose] def StdioOpenClosePlacement (pl : LinkPlacement) : Prop :=
  pl.symAddr "__register_locked_file" = pl.atomAddr register_locked_fileAtom.id ∧
  pl.symAddr "fclose" = pl.atomAddr fcloseAtom.id ∧
  pl.symAddr "__fdopen" = pl.atomAddr fdopenAtom.id ∧
  pl.symAddr "fopen" = pl.atomAddr fopenAtom.id ∧
  pl.isUndefWeakTarget (.sym "__unlist_locked_file" true) = false ∧
  pl.veneerAt fcloseAtom.id 24 = none ∧
  pl.veneerAt fcloseAtom.id 76 = none ∧
  pl.veneerAt fcloseAtom.id 88 = none ∧
  pl.veneerAt fcloseAtom.id 120 = none ∧
  pl.veneerAt fcloseAtom.id 144 = none ∧
  pl.veneerAt fcloseAtom.id 148 = none ∧
  pl.veneerAt fcloseAtom.id 196 = none ∧
  pl.veneerAt fcloseAtom.id 204 = none ∧
  pl.veneerAt fcloseAtom.id 212 = none ∧
  pl.veneerAt fdopenAtom.id 36 = none ∧
  pl.veneerAt fdopenAtom.id 48 = none ∧
  pl.veneerAt fdopenAtom.id 68 = none ∧
  pl.veneerAt fdopenAtom.id 80 = none ∧
  pl.veneerAt fdopenAtom.id 96 = none ∧
  pl.veneerAt fdopenAtom.id 268 = none ∧
  pl.veneerAt fdopenAtom.id 300 = none ∧
  pl.veneerAt fopenAtom.id 36 = none ∧
  pl.veneerAt fopenAtom.id 48 = none ∧
  pl.veneerAt fopenAtom.id 84 = none ∧
  pl.veneerAt fopenAtom.id 128 = none ∧
  pl.veneerAt fopenAtom.id 164 = none

/-- Existential interface bundle for `__register_locked_file`, `fclose`, `__fdopen`, and `fopen`. -/
structure StdioOpenCloseIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  Ctx : SepProp
  [isPers : SepPersistent Ctx]
  register_locked_file_ok : ∀ f self oldHead oldCnt oldPrev oldNext oldHeadPrev,
    AbiCallOk onExit (pl.symAddr "__register_locked_file") Ctx
      (registerLockedFileSpec f self oldHead oldCnt oldPrev oldNext oldHeadPrev)
  fclose_unlocked_perm_ok : ∀ {ctxFl ctxCl : SepProp} [SepPersistent ctxFl] [SepPersistent ctxCl]
      (f closeFn : BitVec 64) (lock flags flushRet closeRet : BitVec 32)
      (dqLock dqCl dqFlags : Dfrac) (flStk clStk : Nat) (P M Q : SepProp),
    AbiCallOk onExit (pl.symAddr "fflush") ctxFl
      { stackNeed := flStk, pre := fun rb => ⌜rb.x0 = f⌝ ∗ P,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = flushRet⌝ ∗
          ptsTo (f + 0x18#64) dqCl (leBytes64 closeFn) ∗ M } →
    AbiCallOk onExit closeFn ctxCl
      { stackNeed := clStk,
        pre := fun rb => ⌜rb.x0 = f⌝ ∗ ptsTo (f + 0x18#64) dqCl (leBytes64 closeFn) ∗ M,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = closeRet⌝ ∗
          ptsTo f dqFlags (leBytes32 flags) ∗ Q } →
    AbiCallOk onExit (pl.symAddr "fclose") (Ctx ∗ ctxFl ∗ ctxCl)
      (fcloseUnlockedPermSpec f lock flags flushRet closeRet dqLock dqFlags flStk clStk P Q)
  fclose_unlocked_heap_ok : ∀ {ctxFl ctxCl ctxUnlist ctxOflLk ctxOflUlk ctxFree : SepProp}
      [SepPersistent ctxFl] [SepPersistent ctxCl] [SepPersistent ctxUnlist]
      [SepPersistent ctxOflLk] [SepPersistent ctxOflUlk] [SepPersistent ctxFree]
      (f closeFn : BitVec 64) (lock flags flushRet closeRet : BitVec 32)
      (prevPtr nextPtr headSlot oflHead oldPrevNext oldNextPrev getlnBuf : BitVec 64)
      (dqLock dqCl : Dfrac)
      (flStk clStk unlistStk oflLkStk oflUlkStk free1Stk free2Stk : Nat)
      (P M0 M1 M2 M3 M4 M5 Q : SepProp),
    (flags &&& 1#32) = 0#32 →
    AbiCallOk onExit (pl.symAddr "fflush") ctxFl
      { stackNeed := flStk,
        pre := fun rb => ⌜rb.x0 = f⌝ ∗ ptsTo (f + 0x8c#64) dqLock (leBytes32 lock) ∗ P,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = flushRet⌝ ∗
          ptsTo (f + 0x18#64) dqCl (leBytes64 closeFn) ∗ M0 } →
    AbiCallOk onExit closeFn ctxCl
      { stackNeed := clStk,
        pre := fun rb => ⌜rb.x0 = f⌝ ∗ ptsTo (f + 0x18#64) dqCl (leBytes64 closeFn) ∗ M0,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = closeRet⌝ ∗
          ptsTo f .full (leBytes32 flags) ∗ M1 } →
    AbiCallOk onExit (pl.symAddr "__unlist_locked_file") ctxUnlist
      { stackNeed := unlistStk, pre := fun rb => ⌜rb.x0 = f⌝ ∗ M1, post := fun _ _ => M2 } →
    AbiCallOk onExit (pl.symAddr "__ofl_lock") ctxOflLk
      { stackNeed := oflLkStk, pre := fun _ => M2,
        post := fun _ rb' => ⌜rb'.x0 = headSlot⌝ ∗
          ptsTo (f + 0x68#64) .full (leBytes64 prevPtr) ∗
          ptsTo (f + 0x70#64) .full (leBytes64 nextPtr) ∗
          ptsTo headSlot .full (leBytes64 oflHead) ∗
          (if prevPtr ≠ 0#64 then ptsTo (prevPtr + 0x70#64) .full (leBytes64 oldPrevNext) else emp) ∗
          (if nextPtr ≠ 0#64 then ptsTo (nextPtr + 0x68#64) .full (leBytes64 oldNextPrev) else emp) ∗ M3 } →
    AbiCallOk onExit (pl.symAddr "__ofl_unlock") ctxOflUlk
      { stackNeed := oflUlkStk,
        pre := fun _ =>
          ptsTo (f + 0x68#64) .full (leBytes64 prevPtr) ∗
          ptsTo (f + 0x70#64) .full (leBytes64 nextPtr) ∗
          ptsTo headSlot .full (leBytes64 (if oflHead = f then nextPtr else oflHead)) ∗
          (if prevPtr ≠ 0#64 then ptsTo (prevPtr + 0x70#64) .full (leBytes64 nextPtr) else emp) ∗
          (if nextPtr ≠ 0#64 then ptsTo (nextPtr + 0x68#64) .full (leBytes64 prevPtr) else emp) ∗ M3,
        post := fun _ _ => ptsTo (f + 0xa8#64) .full (leBytes64 getlnBuf) ∗ M4 } →
    AbiCallOk onExit (pl.symAddr "free") ctxFree
      { stackNeed := free1Stk,
        pre := fun rb => ⌜rb.x0 = getlnBuf⌝ ∗
          ptsTo f .full (leBytes32 flags) ∗ ptsTo (f + 0xa8#64) .full (leBytes64 getlnBuf) ∗ M4,
        post := fun _ _ => M5 } →
    AbiCallOk onExit (pl.symAddr "free") ctxFree
      { stackNeed := free2Stk, pre := fun rb => ⌜rb.x0 = f⌝ ∗ M5, post := fun _ _ => Q } →
    AbiCallOk onExit (pl.symAddr "fclose")
      (Ctx ∗ ctxFl ∗ ctxCl ∗ ctxUnlist ∗ ctxOflLk ∗ ctxOflUlk ∗ ctxFree)
      (fcloseUnlockedHeapSpec f lock flushRet closeRet dqLock
        (max (max flStk clStk) (max (max unlistStk (max oflLkStk oflUlkStk)) (max free1Stk free2Stk))) P Q)
  fdopen_read_ok : ∀ {ctxStr ctxMal ctxMem ctxOfl : SepProp}
      [SepPersistent ctxStr] [SepPersistent ctxMal] [SepPersistent ctxMem] [SepPersistent ctxOfl]
      (fd : BitVec 32) (modePtr fRet hitRwa : BitVec 64)
      (dqM dqLibc : Dfrac) (str1Stk malStk memStk str2Stk str3Stk oflStk : Nat)
      (P M1 M2 M3 M4 M5 Q : SepProp) (old232 : List (BitVec 8)),
    hitRwa ≠ 0#64 → old232.length = 232 →
    AbiCallOk onExit (pl.symAddr "strchr") ctxStr
      { stackNeed := str1Stk,
        pre := fun rb => ⌜rb.x0 = fdopenRwaAddr pl ∧
          BitVec.truncate 32 rb.x1 = 0x72#32⌝ ∗ P,
        post := fun _ rb' => ⌜rb'.x0 = hitRwa⌝ ∗ M1 } →
    AbiCallOk onExit (pl.symAddr "malloc") ctxMal
      { stackNeed := malStk, pre := fun rb => ⌜rb.x0 = 0x4f0#64⌝ ∗ M1,
        post := fun _ rb' => ⌜rb'.x0 = fRet⌝ ∗ ptsTo fRet .full old232 ∗ M2 } →
    AbiCallOk onExit (pl.symAddr "memset") ctxMem
      { stackNeed := memStk,
        pre := fun rb => ⌜rb.x0 = fRet ∧ BitVec.truncate 32 rb.x1 = 0#32 ∧ rb.x2 = 0xe8#64⌝ ∗
          ptsTo fRet .full old232 ∗ M2,
        post := fun _ _ => ptsTo fRet .full (List.replicate 232 0#8) ∗ M3 } →
    AbiCallOk onExit (pl.symAddr "strchr") ctxStr
      { stackNeed := str2Stk,
        pre := fun rb => ⌜rb.x0 = modePtr ∧ BitVec.truncate 32 rb.x1 = 0x2b#32⌝ ∗ M3,
        post := fun _ rb' => ⌜rb'.x0 = 0#64⌝ ∗ M4 } →
    AbiCallOk onExit (pl.symAddr "strchr") ctxStr
      { stackNeed := str3Stk,
        pre := fun rb => ⌜rb.x0 = modePtr ∧ BitVec.truncate 32 rb.x1 = 0x65#32⌝ ∗ M4,
        post := fun _ rb' => ⌜rb'.x0 = 0#64⌝ ∗ M5 } →
    AbiCallOk onExit (pl.symAddr "__ofl_add") ctxOfl
      { stackNeed := oflStk,
        pre := fun rb => ⌜rb.x0 = fRet⌝ ∗ fdopenReadFileFields pl fRet fd ∗ M5,
        post := fun _ rb' => ⌜rb'.x0 = fRet⌝ ∗ Q } →
    AbiCallOk onExit (pl.symAddr "__fdopen") (Ctx ∗ ctxStr ∗ ctxMal ∗ ctxMem ∗ ctxOfl)
      (fdopenReadOkSpec pl fd modePtr fRet dqM dqLibc
        (max (max str1Stk malStk) (max (max memStk str2Stk) (max str3Stk oflStk))) P Q)
  fopen_invalid_mode_ok : ∀ {ctxStr ctxErr : SepProp} [SepPersistent ctxStr] [SepPersistent ctxErr]
      (filePtr modePtr errPtr : BitVec 64) (m0 : BitVec 8) (oldErr : BitVec 32)
      (dqM : Dfrac) (strStk errStk : Nat) (P M : SepProp),
    AbiCallOk onExit (pl.symAddr "strchr") ctxStr
      { stackNeed := strStk,
        pre := fun rb => ⌜rb.x0 = fopenRwaAddr pl ∧
          BitVec.truncate 32 rb.x1 = BitVec.zeroExtend 32 m0⌝ ∗ P,
        post := fun _ rb' => ⌜rb'.x0 = 0#64⌝ ∗ M } →
    AbiCallOk onExit (pl.symAddr "___errno_location") ctxErr
      { stackNeed := errStk, pre := fun _ => M,
        post := fun _ rb' => ⌜rb'.x0 = errPtr⌝ ∗ ptsTo errPtr .full (leBytes32 oldErr) ∗ P } →
    AbiCallOk onExit (pl.symAddr "fopen") (Ctx ∗ ctxStr ∗ ctxErr)
      (fopenInvalidModeSpec filePtr modePtr m0 dqM (max strStk errStk) P
        (ptsTo errPtr .full (leBytes32 22#32) ∗ P))
  fopen_open_ok : ∀ {ctxStr ctxFm ctxSys ctxFd : SepProp}
      [SepPersistent ctxStr] [SepPersistent ctxFm] [SepPersistent ctxSys] [SepPersistent ctxFd]
      (filePtr modePtr hitRwa rawRet fRet : BitVec 64) (m0 : BitVec 8)
      (fmFlags fd32 : BitVec 32) (dqM : Dfrac)
      (strStk fmStk sysStk fdStk : Nat) (P M1 M2 M3 M4 Q : SepProp),
    hitRwa ≠ 0#64 → fmFlags.getLsbD 19 = false → 0 ≤ fd32.toInt → fRet ≠ 0#64 →
    AbiCallOk onExit (pl.symAddr "strchr") ctxStr
      { stackNeed := strStk,
        pre := fun rb => ⌜rb.x0 = fopenRwaAddr pl ∧
          BitVec.truncate 32 rb.x1 = BitVec.zeroExtend 32 m0⌝ ∗ P,
        post := fun _ rb' => ⌜rb'.x0 = hitRwa⌝ ∗ M1 } →
    AbiCallOk onExit (pl.symAddr "__fmodeflags") ctxFm
      { stackNeed := fmStk, pre := fun rb => ⌜rb.x0 = modePtr⌝ ∗ M1,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = fmFlags⌝ ∗ M2 } →
    (∀ (rSvc : MachineRegs),
      rSvc.x8 = 56#64 → rSvc.x0 = BitVec.ofInt 64 (-100) → rSvc.x1 = filePtr →
      rSvc.x2 = (fmFlags ||| 0x20000#32).signExtend 64 → rSvc.x3 = 0x1b6#64 →
      Reaches onExit (pl.symAddr "fopen" + 80#64)
        (Ctx ∗ regsOwn rSvc ∗ M2)
        (fun pc' => ⌜pc' = pl.symAddr "fopen" + 84#64⌝ ∗
          Ctx ∗ regsOwn { rSvc with x0 := rawRet } ∗ M3)) →
    AbiCallOk onExit (pl.symAddr "__syscall_ret") ctxSys
      { stackNeed := sysStk, pre := fun rb => ⌜rb.x0 = rawRet⌝ ∗ M3,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = fd32⌝ ∗ M4 } →
    AbiCallOk onExit (pl.symAddr "__fdopen") ctxFd
      { stackNeed := fdStk,
        pre := fun rb => ⌜BitVec.truncate 32 rb.x0 = fd32 ∧ rb.x1 = modePtr⌝ ∗ M4,
        post := fun _ rb' => ⌜rb'.x0 = fRet⌝ ∗ Q } →
    AbiCallOk onExit (pl.symAddr "fopen") (Ctx ∗ ctxStr ∗ ctxFm ∗ ctxSys ∗ ctxFd)
      (fopenOpenSpec filePtr modePtr fRet m0 dqM (max (max strStk fmStk) (max sysStk fdStk)) P Q)
  fopen_open_err_ok : ∀ {ctxStr ctxFm ctxSys : SepProp}
      [SepPersistent ctxStr] [SepPersistent ctxFm] [SepPersistent ctxSys]
      (filePtr modePtr hitRwa rawRet : BitVec 64) (m0 : BitVec 8)
      (fmFlags fd32 : BitVec 32) (dqM : Dfrac)
      (strStk fmStk sysStk : Nat) (P M1 M2 M3 Q : SepProp),
    hitRwa ≠ 0#64 → fd32.toInt < 0 →
    AbiCallOk onExit (pl.symAddr "strchr") ctxStr
      { stackNeed := strStk,
        pre := fun rb => ⌜rb.x0 = fopenRwaAddr pl ∧
          BitVec.truncate 32 rb.x1 = BitVec.zeroExtend 32 m0⌝ ∗ P,
        post := fun _ rb' => ⌜rb'.x0 = hitRwa⌝ ∗ M1 } →
    AbiCallOk onExit (pl.symAddr "__fmodeflags") ctxFm
      { stackNeed := fmStk, pre := fun rb => ⌜rb.x0 = modePtr⌝ ∗ M1,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = fmFlags⌝ ∗ M2 } →
    (∀ (rSvc : MachineRegs),
      rSvc.x8 = 56#64 → rSvc.x0 = BitVec.ofInt 64 (-100) → rSvc.x1 = filePtr →
      rSvc.x2 = (fmFlags ||| 0x20000#32).signExtend 64 → rSvc.x3 = 0x1b6#64 →
      Reaches onExit (pl.symAddr "fopen" + 80#64)
        (Ctx ∗ regsOwn rSvc ∗ M2)
        (fun pc' => ⌜pc' = pl.symAddr "fopen" + 84#64⌝ ∗
          Ctx ∗ regsOwn { rSvc with x0 := rawRet } ∗ M3)) →
    AbiCallOk onExit (pl.symAddr "__syscall_ret") ctxSys
      { stackNeed := sysStk, pre := fun rb => ⌜rb.x0 = rawRet⌝ ∗ M3,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = fd32⌝ ∗ Q } →
    AbiCallOk onExit (pl.symAddr "fopen") (Ctx ∗ ctxStr ∗ ctxFm ∗ ctxSys)
      (fopenOpenSpec filePtr modePtr 0#64 m0 dqM (max (max strStk fmStk) sysStk) P Q)

attribute [instance] StdioOpenCloseIface.isPers

/-- Build `StdioOpenCloseIface` from `StdioOpenClosePlacement`. -/
def mkStdioOpenCloseIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hPl : StdioOpenClosePlacement pl) : StdioOpenCloseIface onExit pl where
  Ctx := stdioOpenCloseCodeCtx pl
  register_locked_file_ok f self oldHead oldCnt oldPrev oldNext oldHeadPrev := by
    rw [hPl.1]
    exact AbiCallOk.mono_ctx (by unfold stdioOpenCloseCodeCtx; sep_cancel)
      (register_locked_file_atom_ok onExit pl f self oldHead oldCnt oldPrev oldNext oldHeadPrev)
  fclose_unlocked_perm_ok f closeFn lock flags flushRet closeRet dqLock dqCl dqFlags flStk clStk P M Q hFl hCl := by
    obtain ⟨_, hFc, _, _, _, hvFl, _⟩ := hPl; rw [hFc]
    exact AbiCallOk.mono_ctx (by unfold stdioOpenCloseCodeCtx; sep_cancel)
      (fclose_unlocked_perm_atom_ok onExit pl f closeFn lock flags flushRet closeRet dqLock dqCl dqFlags flStk clStk P M Q hvFl hFl hCl)
  fclose_unlocked_heap_ok f closeFn lock flags flushRet closeRet prevPtr nextPtr headSlot oflHead oldPrevNext oldNextPrev getlnBuf dqLock dqCl flStk clStk unlistStk oflLkStk oflUlkStk free1Stk free2Stk P M0 M1 M2 M3 M4 M5 Q hNP hFl hCl hUn hOL hOU hF1 hF2 := by
    obtain ⟨_, hFc, _, _, hDefUn, hvFl, _, _, _, hvUn, hvOL, hvOU, hvF1, hvF2, _⟩ := hPl; rw [hFc]
    exact AbiCallOk.mono_ctx (by unfold stdioOpenCloseCodeCtx; sep_cancel)
      (fclose_unlocked_heap_atom_ok onExit pl f closeFn lock flags flushRet closeRet prevPtr nextPtr headSlot oflHead oldPrevNext oldNextPrev getlnBuf dqLock dqCl flStk clStk unlistStk oflLkStk oflUlkStk free1Stk free2Stk P M0 M1 M2 M3 M4 M5 Q hNP hDefUn hvFl hvUn hvOL hvOU hvF1 hvF2 hFl hCl hUn hOL hOU hF1 hF2)
  fdopen_read_ok fd modePtr fRet hitRwa dqM dqLibc str1Stk malStk memStk str2Stk str3Stk oflStk P M1 M2 M3 M4 M5 Q old232 hHit hLen hS1 hMal hMem hS2 hS3 hOfl := by
    obtain ⟨_, _, hFd, _, _, _, _, _, _, _, _, _, _, _, hvS1, hvMal, hvMem, hvS2, hvS3, hvOfl, _⟩ := hPl; rw [hFd]
    exact AbiCallOk.mono_ctx (by unfold stdioOpenCloseCodeCtx; sep_cancel)
      (fdopen_read_ok_atom_ok onExit pl fd modePtr fRet hitRwa dqM dqLibc str1Stk malStk memStk str2Stk str3Stk oflStk P M1 M2 M3 M4 M5 Q old232 hHit hLen hvS1 hvMal hvMem hvS2 hvS3 hvOfl hS1 hMal hMem hS2 hS3 hOfl)
  fopen_invalid_mode_ok filePtr modePtr errPtr m0 oldErr dqM strStk errStk P M hStr hErr := by
    obtain ⟨_, _, _, hFo, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hvStr, _, _, _, hvErr⟩ := hPl; rw [hFo]
    exact AbiCallOk.mono_ctx (by unfold stdioOpenCloseCodeCtx; sep_cancel)
      (fopen_invalid_mode_atom_ok onExit pl filePtr modePtr errPtr m0 oldErr dqM strStk errStk P M hvStr hvErr hStr hErr)
  fopen_open_ok filePtr modePtr hitRwa rawRet fRet m0 fmFlags fd32 dqM strStk fmStk sysStk fdStk P M1 M2 M3 M4 Q hHit hNoCl hFdGe hfNe hStr hFm hOpenAt hSys hFd := by
    obtain ⟨_, _, _, hFo, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hvStr, hvFm, hvSys, hvFd, _⟩ := hPl; rw [hFo]
    refine AbiCallOk.mono_ctx (by unfold stdioOpenCloseCodeCtx; sep_perm)
      (fopen_open_ok_atom_ok onExit pl
        (ctxExtra := CodeAtomLoaded register_locked_fileAtom pl ∗ CodeAtomLoaded fcloseAtom pl ∗ CodeAtomLoaded fdopenAtom pl)
        filePtr modePtr hitRwa rawRet fRet m0 fmFlags fd32 dqM strStk fmStk sysStk fdStk P M1 M2 M3 M4 Q hHit hNoCl hFdGe hfNe hvStr hvFm hvSys hvFd hStr hFm ?_ hSys hFd)
    intro rSvc h8 h0 h1 h2 h3
    rw [hFo] at hOpenAt
    exact Reaches.conseq (by unfold stdioOpenCloseCodeCtx; sep_perm) (fun _ => by unfold stdioOpenCloseCodeCtx; sep_perm) (hOpenAt rSvc h8 h0 h1 h2 h3)
  fopen_open_err_ok filePtr modePtr hitRwa rawRet m0 fmFlags fd32 dqM strStk fmStk sysStk P M1 M2 M3 Q hHit hFdLt hStr hFm hOpenAt hSys := by
    obtain ⟨_, _, _, hFo, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hvStr, hvFm, hvSys, _, _⟩ := hPl; rw [hFo]
    refine AbiCallOk.mono_ctx (by unfold stdioOpenCloseCodeCtx; sep_perm)
      (fopen_open_err_atom_ok onExit pl
        (ctxExtra := CodeAtomLoaded register_locked_fileAtom pl ∗ CodeAtomLoaded fcloseAtom pl ∗ CodeAtomLoaded fdopenAtom pl)
        filePtr modePtr hitRwa rawRet m0 fmFlags fd32 dqM strStk fmStk sysStk P M1 M2 M3 Q hHit hFdLt hvStr hvFm hvSys hStr hFm ?_ hSys)
    intro rSvc h8 h0 h1 h2 h3
    rw [hFo] at hOpenAt
    exact Reaches.conseq (by unfold stdioOpenCloseCodeCtx; sep_perm) (fun _ => by unfold stdioOpenCloseCodeCtx; sep_perm) (hOpenAt rSvc h8 h0 h1 h2 h3)

theorem mkStdioOpenCloseIface_ctx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hPl : StdioOpenClosePlacement pl) :
    (mkStdioOpenCloseIface onExit pl hPl).Ctx = stdioOpenCloseCodeCtx pl := by rfl

@[fn_spec "__register_locked_file"]
theorem register_locked_file_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (f self oldHead oldCnt oldPrev oldNext oldHeadPrev : BitVec 64)
    (hsym : pl.symAddr "__register_locked_file" = pl.atomAddr register_locked_fileAtom.id) :
    AbiCallOk onExit (pl.symAddr "__register_locked_file")
      (CodeAtomLoaded register_locked_fileAtom pl)
      (registerLockedFileSpec f self oldHead oldCnt oldPrev oldNext oldHeadPrev) := by
  rw [hsym]; exact register_locked_file_atom_ok onExit pl f self oldHead oldCnt oldPrev oldNext oldHeadPrev

@[fn_spec "fclose"]
theorem fclose_unlocked_perm_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxFl ctxCl : SepProp} [SepPersistent ctxFl] [SepPersistent ctxCl]
    (f closeFn : BitVec 64) (lock flags flushRet closeRet : BitVec 32)
    (dqLock dqCl dqFlags : Dfrac) (flStk clStk : Nat) (P M Q : SepProp)
    (hsym : pl.symAddr "fclose" = pl.atomAddr fcloseAtom.id)
    (hvFl : pl.veneerAt fcloseAtom.id 24 = none)
    (hFl : AbiCallOk onExit (pl.symAddr "fflush") ctxFl
      { stackNeed := flStk, pre := fun rb => ⌜rb.x0 = f⌝ ∗ P,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = flushRet⌝ ∗
          ptsTo (f + 0x18#64) dqCl (leBytes64 closeFn) ∗ M })
    (hCl : AbiCallOk onExit closeFn ctxCl
      { stackNeed := clStk,
        pre := fun rb => ⌜rb.x0 = f⌝ ∗ ptsTo (f + 0x18#64) dqCl (leBytes64 closeFn) ∗ M,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = closeRet⌝ ∗
          ptsTo f dqFlags (leBytes32 flags) ∗ Q }) :
    AbiCallOk onExit (pl.symAddr "fclose")
      (CodeAtomLoaded fcloseAtom pl ∗ ctxFl ∗ ctxCl)
      (fcloseUnlockedPermSpec f lock flags flushRet closeRet dqLock dqFlags flStk clStk P Q) := by
  rw [hsym]
  exact fclose_unlocked_perm_atom_ok onExit pl f closeFn lock flags flushRet closeRet dqLock dqCl dqFlags flStk clStk P M Q hvFl hFl hCl

@[fn_spec "fopen"]
theorem fopen_invalid_mode_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxStr ctxErr : SepProp} [SepPersistent ctxStr] [SepPersistent ctxErr]
    (filePtr modePtr errPtr : BitVec 64) (m0 : BitVec 8) (oldErr : BitVec 32)
    (dqM : Dfrac) (strStk errStk : Nat) (P M : SepProp)
    (hsym : pl.symAddr "fopen" = pl.atomAddr fopenAtom.id)
    (hvStr : pl.veneerAt fopenAtom.id 36 = none)
    (hvErr : pl.veneerAt fopenAtom.id 164 = none)
    (hStr : AbiCallOk onExit (pl.symAddr "strchr") ctxStr
      { stackNeed := strStk,
        pre := fun rb => ⌜rb.x0 = fopenRwaAddr pl ∧
          BitVec.truncate 32 rb.x1 = BitVec.zeroExtend 32 m0⌝ ∗ P,
        post := fun _ rb' => ⌜rb'.x0 = 0#64⌝ ∗ M })
    (hErr : AbiCallOk onExit (pl.symAddr "___errno_location") ctxErr
      { stackNeed := errStk, pre := fun _ => M,
        post := fun _ rb' => ⌜rb'.x0 = errPtr⌝ ∗ ptsTo errPtr .full (leBytes32 oldErr) ∗ P }) :
    AbiCallOk onExit (pl.symAddr "fopen")
      (CodeAtomLoaded fopenAtom pl ∗ ctxStr ∗ ctxErr)
      (fopenInvalidModeSpec filePtr modePtr m0 dqM (max strStk errStk) P
        (ptsTo errPtr .full (leBytes32 22#32) ∗ P)) := by
  rw [hsym]
  exact fopen_invalid_mode_atom_ok onExit pl filePtr modePtr errPtr m0 oldErr dqM strStk errStk P M hvStr hvErr hStr hErr

/-- Existential-`fRet` + `ptsToUninit` variant of `__fdopen(fd, mode)` on read mode (`"r"`/`"rb"`),
    allowing `malloc(0x4f0)` to allocate a fresh existential pointer `fRet` with uninitialized memory. -/
@[fn_spec "__fdopen"]
theorem fdopen_read_ok_exists_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxStr ctxMal ctxMem ctxOfl : SepProp}
    [SepPersistent ctxStr] [SepPersistent ctxMal] [SepPersistent ctxMem] [SepPersistent ctxOfl]
    (hPl : StdioOpenClosePlacement pl)
    (fd : BitVec 32) (modePtr hitRwa : BitVec 64)
    (dqM dqLibc : Dfrac) (str1Stk malStk memStk str2Stk str3Stk oflStk : Nat)
    (P M1 : SepProp) (M2 M3 M4 M5 Q : BitVec 64 → SepProp)
    (hHitNe : hitRwa ≠ 0#64)
    (hStr1 : AbiCallOk onExit (pl.symAddr "strchr") ctxStr
      { stackNeed := str1Stk,
        pre := fun rb => ⌜rb.x0 = pl.atomAddr fdopen_str1_8AtomId ∧
          BitVec.truncate 32 rb.x1 = 0x72#32⌝ ∗ P,
        post := fun _ rb' => ⌜rb'.x0 = hitRwa⌝ ∗ M1 })
    (hMal : AbiCallOk onExit (pl.symAddr "malloc") ctxMal
      { stackNeed := malStk, pre := fun rb => ⌜rb.x0 = 0x4f0#64⌝ ∗ M1,
        post := fun _ rb' => ∃ₛ fRet : BitVec 64,
          ⌜rb'.x0 = fRet ∧ fRet ≠ 0#64⌝ ∗ ptsToUninit fRet 232 ∗ M2 fRet })
    (hMem : ∀ fRet : BitVec 64, AbiCallOk onExit (pl.symAddr "memset") ctxMem
      { stackNeed := memStk,
        pre := fun rb => ⌜rb.x0 = fRet ∧ BitVec.truncate 32 rb.x1 = 0#32 ∧ rb.x2 = 0xe8#64⌝ ∗
          ptsToUninit fRet 232 ∗ M2 fRet,
        post := fun _ _ => ptsTo fRet .full (List.replicate 232 0#8) ∗ M3 fRet })
    (hStr2 : ∀ fRet : BitVec 64, AbiCallOk onExit (pl.symAddr "strchr") ctxStr
      { stackNeed := str2Stk,
        pre := fun rb => ⌜rb.x0 = modePtr ∧ BitVec.truncate 32 rb.x1 = 0x2b#32⌝ ∗ M3 fRet,
        post := fun _ rb' => ⌜rb'.x0 = 0#64⌝ ∗ M4 fRet })
    (hStr3 : ∀ fRet : BitVec 64, AbiCallOk onExit (pl.symAddr "strchr") ctxStr
      { stackNeed := str3Stk,
        pre := fun rb => ⌜rb.x0 = modePtr ∧ BitVec.truncate 32 rb.x1 = 0x65#32⌝ ∗ M4 fRet,
        post := fun _ rb' => ⌜rb'.x0 = 0#64⌝ ∗ M5 fRet })
    (hOfl : ∀ fRet : BitVec 64, AbiCallOk onExit (pl.symAddr "__ofl_add") ctxOfl
      { stackNeed := oflStk,
        pre := fun rb => ⌜rb.x0 = fRet⌝ ∗ fdopenReadFileFields pl fRet fd ∗ M5 fRet,
        post := fun _ rb' => ⌜rb'.x0 = fRet⌝ ∗ Q fRet }) :
    AbiCallOk onExit (pl.symAddr "__fdopen")
      (stdioOpenCloseCodeCtx pl ∗ ctxStr ∗ ctxMal ∗ ctxMem ∗ ctxOfl)
      { stackNeed := 64 + max (max str1Stk malStk) (max (max memStk str2Stk) (max str3Stk oflStk))
        pre := fun rb =>
          ⌜BitVec.truncate 32 rb.x0 = fd ∧ rb.x1 = modePtr⌝ ∗
          ptsTo modePtr dqM [0x72#8] ∗
          ptsTo (pl.symAddr "__libc" + 1#64) dqLibc [0#8] ∗ P
        post := fun _ rb' =>
          ∃ₛ fRet : BitVec 64,
            ⌜rb'.x0 = fRet ∧ fRet ≠ 0#64⌝ ∗
            ptsTo modePtr dqM [0x72#8] ∗
            ptsTo (pl.symAddr "__libc" + 1#64) dqLibc [0#8] ∗ Q fRet } := by
  obtain ⟨_, _, hFd, _, _, _, _, _, _, _, _, _, _, _, hVenStr1, hVenMal, hVenMem, hVenStr2, hVenStr3, hVenOfl, _⟩ := hPl
  rw [hFd]
  refine AbiCallOk.mono_ctx (ctx := CodeAtomLoaded fdopenAtom pl ∗ ctxStr ∗ ctxMal ∗ ctxMem ∗ ctxOfl)
    (by unfold stdioOpenCloseCodeCtx; sep_cancel) ?_
  intro rb0 cap hsp hcap
  dsimp only [] at hcap ⊢
  refine Reaches.mono_pre (P' := ⌜BitVec.truncate 32 rb0.x0 = fd ∧ rb0.x1 = modePtr⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hfd, hx1⟩ => ?_)
  have hcap64 : 64 ≤ cap := by omega
  sym_stack_alloc 64
  rw [← hx1] at hStr2 hStr3 ⊢
  refine Reaches.mono_pre
    (P' := (ptsToUninit (rb0.sp - 64#64) 16 ∗ ptsToUninit (rb0.sp - 64#64 + 16#64) 16 ∗
            ptsToUninit (rb0.sp - 64#64 + 32#64) 8 ∗ ptsToUninit (rb0.sp - 64#64 + 40#64) 24) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono (split_ptsToUninit_64_oc (rb0.sp - 64#64)) Entails.rfl)) ?_
  sym_steps
  sym_call hStr1
  refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = hitRwa⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hh => ?_)
  rw [hh]
  have hhNe : (hitRwa == 0#64) = false := beq_false_of_ne hHitNe
  sym_branch
  sym_steps
  sym_call hMal
  refine Reaches.mono_pre
    (P' := (∃ₛ fRet : BitVec 64, ⌜rb_ret.x0 = fRet ∧ fRet ≠ 0#64⌝ ∗ ptsToUninit fRet 232 ∗ M2 fRet) ∗ _)
    (by sep_perm) ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun fRet => ?_
  rw [sepConj_assoc]; refine Reaches.pure_left fun ⟨hf, hfNe⟩ => ?_
  rw [hf]
  have hfNeB : (fRet == 0#64) = false := beq_false_of_ne hfNe
  sym_branch
  sym_steps
  sym_call (hMem fRet)
  refine Reaches.mono_pre
    (P' := (ptsTo fRet .full (List.replicate 4 0#8) ∗
            ptsTo (fRet + 0x04#64) .full (List.replicate 20 0#8) ∗
            ptsTo (fRet + 0x18#64) .full (List.replicate 8 0#8) ∗
            ptsTo (fRet + 0x20#64) .full (List.replicate 32 0#8) ∗
            ptsTo (fRet + 0x40#64) .full (List.replicate 16 0#8) ∗
            ptsTo (fRet + 0x50#64) .full (List.replicate 8 0#8) ∗
            ptsTo (fRet + 0x58#64) .full (List.replicate 16 0#8) ∗
            ptsTo (fRet + 0x68#64) .full (List.replicate 16 0#8) ∗
            ptsTo (fRet + 0x78#64) .full (List.replicate 4 0#8) ∗
            ptsTo (fRet + 0x7c#64) .full (List.replicate 16 0#8) ∗
            ptsTo (fRet + 0x8c#64) .full (List.replicate 4 0#8) ∗
            ptsTo (fRet + 0x90#64) .full (List.replicate 4 0#8) ∗
            ptsTo (fRet + 0x94#64) .full (List.replicate 84 0#8)) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono (split_zero_232_file fRet) Entails.rfl)) ?_
  sym_steps
  sym_call (hStr2 fRet)
  refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = 0#64⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hs2 => ?_)
  rw [hs2]
  sym_steps
  sym_call (hStr3 fRet)
  refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = 0#64⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hs3 => ?_)
  rw [hs3]
  sym_steps
  have hfdEq : BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
       BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x0)) = fd := by
    rw [← hfd]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.truncate, BitVec.zeroExtend, hi]
  have hneg1 : BitVec.truncate 32 (18446744073709551615#64 : BitVec 64) = BitVec.ofInt 32 (-1) := by decide
  have hnowr : BitVec.truncate 32 (8#64 : BitVec 64) = muslF_NOWR := by decide
  simp only [add_pageOf_lo12Of_oc, hfdEq, hneg1, hnowr]
  have hOflF := hOfl fRet
  dsimp only [fdopenReadFileFields] at hOflF
  sym_call hOflF
  refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = fRet⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hofl => ?_)
  rw [hofl]
  sym_steps
  sym_stack_free
  refine Reaches.mono_post (fun pc' => ?_) (by sym_ret : Reaches onExit _ _
    (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor .sysv rb0 rb'⌝ ∗
      regsOwn rb' ∗ StackBelow rb0.sp cap ∗
      ⌜rb'.x0 = fRet⌝ ∗ ptsTo rb0.x1 dqM [0x72#8] ∗
      ptsTo (pl.symAddr "__libc" + 1#64) dqLibc [0#8] ∗ Q fRet))
  refine sepConj_mono Entails.rfl (sepExists_mono fun rb' => sepConj_mono Entails.rfl
    (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_)))
  refine pure_sepConj_elim_left fun hret => ?_
  refine Entails.trans ?_ (sepExists_intro _ fRet)
  exact pure_sepConj_intro_left ⟨hret, hfNe⟩ Entails.rfl

/-- Existential-`fd` + existential-`fRet` variant of `fopen(filePtr, modePtr)` on the success path,
    handling freshly allocated kernel `fd`s from `openat` and freshly allocated heap `FILE*` pointers
    from `__fdopen`. -/
@[fn_spec "fopen"]
theorem fopen_open_ok_exists_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxExtra ctxStr ctxFm ctxSys ctxFd : SepProp}
    [SepPersistent ctxExtra] [SepPersistent ctxStr] [SepPersistent ctxFm] [SepPersistent ctxSys] [SepPersistent ctxFd]
    (hPl : StdioOpenClosePlacement pl)
    (filePtr modePtr hitRwa : BitVec 64) (m0 : BitVec 8) (fmFlags : BitVec 32)
    (dqM : Dfrac) (strStk fmStk sysStk fdStk : Nat)
    (P M1 M2 : SepProp) (M3 : BitVec 64 → SepProp) (M4 : BitVec 32 → SepProp)
    (Q : BitVec 32 → BitVec 64 → SepProp)
    (hHitNe : hitRwa ≠ 0#64) (hNoCloexec : fmFlags.getLsbD 19 = false)
    (hStr : AbiCallOk onExit (pl.symAddr "strchr") ctxStr
      { stackNeed := strStk,
        pre := fun rb => ⌜rb.x0 = pl.atomAddr fopen_str1_8AtomId ∧
          BitVec.truncate 32 rb.x1 = BitVec.zeroExtend 32 m0⌝ ∗ P,
        post := fun _ rb' => ⌜rb'.x0 = hitRwa⌝ ∗ M1 })
    (hFm : AbiCallOk onExit (pl.symAddr "__fmodeflags") ctxFm
      { stackNeed := fmStk, pre := fun rb => ⌜rb.x0 = modePtr⌝ ∗ M1,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = fmFlags⌝ ∗ M2 })
    (hOpenAt : ∀ (rSvc : MachineRegs),
      rSvc.x8 = 56#64 → rSvc.x0 = BitVec.ofInt 64 (-100) → rSvc.x1 = filePtr →
      rSvc.x2 = (fmFlags ||| 0x20000#32).signExtend 64 → rSvc.x3 = 0x1b6#64 →
      Reaches onExit (pl.symAddr "fopen" + 80#64)
        (stdioOpenCloseCodeCtx pl ∗ ctxExtra ∗ regsOwn rSvc ∗ M2)
        (fun pc' => ⌜pc' = pl.symAddr "fopen" + 84#64⌝ ∗
          ∃ₛ rawRet : BitVec 64,
            stdioOpenCloseCodeCtx pl ∗ ctxExtra ∗ regsOwn { rSvc with x0 := rawRet } ∗ M3 rawRet))
    (hSys : ∀ rawRet : BitVec 64, AbiCallOk onExit (pl.symAddr "__syscall_ret") ctxSys
      { stackNeed := sysStk, pre := fun rb => ⌜rb.x0 = rawRet⌝ ∗ M3 rawRet,
        post := fun _ rb' => ∃ₛ fd32 : BitVec 32,
          ⌜BitVec.truncate 32 rb'.x0 = fd32 ∧ 0 ≤ fd32.toInt⌝ ∗ M4 fd32 })
    (hFd : ∀ fd32 : BitVec 32, AbiCallOk onExit (pl.symAddr "__fdopen") ctxFd
      { stackNeed := fdStk,
        pre := fun rb => ⌜BitVec.truncate 32 rb.x0 = fd32 ∧ rb.x1 = modePtr⌝ ∗ M4 fd32,
        post := fun _ rb' => ∃ₛ fRet : BitVec 64,
          ⌜rb'.x0 = fRet ∧ fRet ≠ 0#64⌝ ∗ Q fd32 fRet }) :
    AbiCallOk onExit (pl.symAddr "fopen")
      (stdioOpenCloseCodeCtx pl ∗ ctxExtra ∗ ctxStr ∗ ctxFm ∗ ctxSys ∗ ctxFd)
      { stackNeed := 48 + max (max strStk fmStk) (max sysStk fdStk)
        pre := fun rb =>
          ⌜rb.x0 = filePtr ∧ rb.x1 = modePtr⌝ ∗ ptsTo modePtr dqM [m0] ∗ P
        post := fun _ rb' =>
          ∃ₛ (fd32 : BitVec 32) (fRet : BitVec 64),
            ⌜rb'.x0 = fRet ∧ fRet ≠ 0#64⌝ ∗ ptsTo modePtr dqM [m0] ∗ Q fd32 fRet } := by
  obtain ⟨_, _, _, hFo, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hVenStr, hVenFm, hVenSys, hVenFd, _⟩ := hPl
  rw [hFo] at hOpenAt ⊢
  intro rb0 cap hsp hcap
  dsimp only [] at hcap ⊢
  refine Reaches.mono_pre (P' := ⌜rb0.x0 = filePtr ∧ rb0.x1 = modePtr⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1⟩ => ?_)
  have hcap48 : 48 ≤ cap := by omega
  sym_stack_alloc 48
  rw [← hx0] at hOpenAt
  rw [← hx1] at hFm hFd ⊢
  refine Reaches.mono_pre
    (P' := (ptsToUninit (rb0.sp - 48#64) 16 ∗ ptsToUninit (rb0.sp - 48#64 + 16#64) 16 ∗
            ptsToUninit (rb0.sp - 48#64 + 32#64) 8 ∗ ptsToUninit (rb0.sp - 48#64 + 40#64) 8) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono (split_ptsToUninit_48_oc (rb0.sp - 48#64)) Entails.rfl)) ?_
  refine Reaches.mono_pre (P' := (CodeAtomLoaded fopenAtom pl ∗
      CodeAtomLoaded register_locked_fileAtom pl ∗ CodeAtomLoaded fcloseAtom pl ∗ CodeAtomLoaded fdopenAtom pl) ∗ _)
    (by unfold stdioOpenCloseCodeCtx; sep_perm) ?_
  sym_steps
  sym_call hStr
  refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = hitRwa⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hh => ?_)
  rw [hh]
  have hhNe : (hitRwa == 0#64) = false := beq_false_of_ne hHitNe
  sym_branch
  sym_steps
  sym_call hFm
  let rFm := rb_ret
  refine Reaches.mono_pre (P' := ⌜BitVec.truncate 32 rFm.x0 = fmFlags⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hfm => ?_)
  sym_steps
  refine Reaches.bind (Reaches.mono_pre (by unfold stdioOpenCloseCodeCtx; sep_cancel)
    (Reaches.frame
      (R := ctxStr ∗ ctxFm ∗ ctxSys ∗ ctxFd ∗ StackBelow (rb0.sp - 48#64) (cap - 48) ∗
            ptsTo rb0.x1 dqM [m0] ∗
            ptsTo (rb0.sp - 48#64 + 32#64) .full (leBytes64 rb0.x21) ∗
            ptsTo (rb0.sp - 48#64 + 16#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
            ptsTo (rb0.sp - 48#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsToUninit (rb0.sp - 48#64 + 40#64) 8)
      (hOpenAt _ ?_ ?_ ?_ ?_ ?_))) fun pc' => ?_
  · rfl
  · rfl
  · rfl
  · dsimp only; rw [hfm]; exact sxtw_orr_20000_oc fmFlags
  · rfl
  refine Reaches.mono_pre (P' := ⌜pc' = pl.atomAddr fopenAtom.id + 84#64⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hpc => ?_)
  subst hpc
  refine Reaches.mono_pre (sepConj_elim_right _ _) ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun rawRet => ?_
  refine Reaches.mono_pre (P' := (CodeAtomLoaded fopenAtom pl ∗
      CodeAtomLoaded register_locked_fileAtom pl ∗ CodeAtomLoaded fcloseAtom pl ∗ CodeAtomLoaded fdopenAtom pl) ∗ _)
    (by unfold stdioOpenCloseCodeCtx; sep_perm) ?_
  sym_call (hSys rawRet)
  refine Reaches.mono_pre (P' := (∃ₛ fd32 : BitVec 32,
      ⌜BitVec.truncate 32 rb_ret.x0 = fd32 ∧ 0 ≤ fd32.toInt⌝ ∗ M4 fd32) ∗ _) (by sep_perm) ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun fd32 => ?_
  rw [sepConj_assoc]; refine Reaches.pure_left fun ⟨hfd, hFdGe⟩ => ?_
  have hb31 : rb_ret.x0.getLsbD 31 = false := by
    have h1 : rb_ret.x0.getLsbD 31 = fd32.msb := by
      rw [← hfd]; simp [BitVec.truncate, BitVec.msb_eq_getLsbD_last]
    rw [h1, BitVec.msb_eq_toInt]; exact decide_eq_false (by omega)
  have hb19 : (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
       BitVec.zeroExtend 64 (BitVec.truncate 32 rFm.x0)))).getLsbD 19 = false := by
    rw [hfm]
    simpa [BitVec.truncate, BitVec.zeroExtend] using hNoCloexec
  dsimp only [rFm] at hb19
  sym_steps
  sym_call (hFd fd32)
  refine Reaches.mono_pre (P' := (∃ₛ fRet : BitVec 64,
      ⌜rb_ret.x0 = fRet ∧ fRet ≠ 0#64⌝ ∗ Q fd32 fRet) ∗ _) (by sep_perm) ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun fRet => ?_
  rw [sepConj_assoc]; refine Reaches.pure_left fun ⟨hf, hfNe⟩ => ?_
  rw [hf]
  have hfNeB : (fRet == 0#64) = false := beq_false_of_ne hfNe
  sym_branch
  sym_steps
  sym_stack_free
  refine Reaches.mono_post (fun pc' => ?_) (by sym_ret : Reaches onExit _ _
    (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor .sysv rb0 rb'⌝ ∗
      regsOwn rb' ∗ StackBelow rb0.sp cap ∗
      ⌜rb'.x0 = fRet⌝ ∗ ptsTo rb0.x1 dqM [m0] ∗ Q fd32 fRet))
  refine sepConj_mono Entails.rfl (sepExists_mono fun rb' => sepConj_mono Entails.rfl
    (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_)))
  refine pure_sepConj_elim_left fun hret => ?_
  refine Entails.trans ?_ (sepExists_intro _ fd32)
  refine Entails.trans ?_ (sepExists_intro _ fRet)
  exact pure_sepConj_intro_left ⟨hret, hfNe⟩ Entails.rfl

end

end VerifiedLibraries.MuslRust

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
# Musl `fputc`, `locking_putc`, and `puts` Machine Proofs

Placement-generic AtomSep specifications and proofs for:
- `locking_putc`: anonymous-lock LL/SC fast/slow putc + `__lockfile` contention path
- `fputc`: unlocked/same-thread fast & slow paths + tail-call to `locking_putc`
- `puts`: stdout locking + `fputs` + `'\n'` fast/overflow append + unlock
-/

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink

/-! ## 1. Public Specifications -/

public section

/-- `locking_putc(c, f)` fast buffered path with `f->lock = 0` (anonymous LL/SC lock/unlock). -/
@[expose] def lockingPutcFastSpec (f wend wpos : BitVec 64) (lbf : BitVec 32)
    (oldB : BitVec 8) (dqLbf : Dfrac) : AbiSpec :=
  { stackNeed := 48,
    pre := fun rb =>
      ⌜rb.x1 = f ∧ wpos ≠ wend ∧ BitVec.zeroExtend 32 (BitVec.truncate 8 rb.x0) ≠ lbf ∧
        (f + 0x8c#64).toNat % 4 = 0 ∧ (f + 0x8c#64).toNat + 4 ≤ 2 ^ 64⌝ ∗
      ptsTo (f + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗
      ptsTo (f + 0x8c#64) .full (leBytes32 0#32) ∗
      ptsTo (f + 0x90#64) dqLbf (leBytes32 lbf) ∗
      ptsTo wpos .full [oldB],
    post := fun rb0 rb' =>
      ⌜rb'.x0 = BitVec.zeroExtend 64 (BitVec.truncate 8 rb0.x0)⌝ ∗
      ptsTo (f + 0x20#64) .full (leBytes64 wend ++ leBytes64 (wpos + 1#64)) ∗
      ptsTo (f + 0x8c#64) .full (leBytes32 0#32) ∗
      ptsTo (f + 0x90#64) dqLbf (leBytes32 lbf) ∗
      ptsTo wpos .full [BitVec.truncate 8 rb0.x0] }

/-- `locking_putc(c, f)` slow overflow path with `f->lock = 0` (anonymous LL/SC lock/unlock). -/
@[expose] def lockingPutcSlowSpec (f wend wpos : BitVec 64) (lbf : BitVec 32) (dqLbf : Dfrac)
    (ovStk : Nat) (ovRet : BitVec 32) (P Q : SepProp) : AbiSpec :=
  { stackNeed := 48 + ovStk,
    pre := fun rb =>
      ⌜rb.x1 = f ∧ (wpos = wend ∨ BitVec.zeroExtend 32 (BitVec.truncate 8 rb.x0) = lbf) ∧
        (f + 0x8c#64).toNat % 4 = 0 ∧ (f + 0x8c#64).toNat + 4 ≤ 2 ^ 64⌝ ∗
      ptsTo (f + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗
      ptsTo (f + 0x8c#64) .full (leBytes32 0#32) ∗
      ptsTo (f + 0x90#64) dqLbf (leBytes32 lbf) ∗ P,
    post := fun _ rb' =>
      ⌜rb'.x0 = BitVec.zeroExtend 64 ovRet⌝ ∗
      ptsTo (f + 0x8c#64) .full (leBytes32 0#32) ∗ Q }

/-- `fputc(c, f)` unlocked fast buffered path (`f->lock < 0`, e.g., `F_NOLOCK`). -/
@[expose] def fputcUnlockedFastSpec (f wend wpos : BitVec 64) (lock lbf : BitVec 32)
    (oldB : BitVec 8) (dqLock dqLbf : Dfrac) : AbiSpec :=
  { stackNeed := 0,
    pre := fun rb =>
      ⌜rb.x1 = f ∧ lock.toInt < 0 ∧ wpos ≠ wend ∧
        BitVec.zeroExtend 32 (BitVec.truncate 8 rb.x0) ≠ lbf⌝ ∗
      ptsTo (f + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗
      ptsTo (f + 0x8c#64) dqLock (leBytes32 lock) ∗
      ptsTo (f + 0x90#64) dqLbf (leBytes32 lbf) ∗
      ptsTo wpos .full [oldB],
    post := fun rb0 rb' =>
      ⌜rb'.x0 = BitVec.zeroExtend 64 (BitVec.truncate 8 rb0.x0)⌝ ∗
      ptsTo (f + 0x20#64) .full (leBytes64 wend ++ leBytes64 (wpos + 1#64)) ∗
      ptsTo (f + 0x8c#64) dqLock (leBytes32 lock) ∗
      ptsTo (f + 0x90#64) dqLbf (leBytes32 lbf) ∗
      ptsTo wpos .full [BitVec.truncate 8 rb0.x0] }

/-- `fputc(c, f)` unlocked slow overflow path (`f->lock < 0`), tail-calling `__overflow`. -/
@[expose] def fputcUnlockedSlowSpec (f wend wpos : BitVec 64) (lock lbf : BitVec 32)
    (dqLock dqLbf : Dfrac) (ovStk : Nat) (P : SepProp) (Q : BitVec 8 → MachineRegs → SepProp) : AbiSpec :=
  { stackNeed := ovStk,
    pre := fun rb =>
      ⌜rb.x1 = f ∧ lock.toInt < 0 ∧
        (wpos = wend ∨ BitVec.zeroExtend 32 (BitVec.truncate 8 rb.x0) = lbf)⌝ ∗
      ptsTo (f + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗
      ptsTo (f + 0x8c#64) dqLock (leBytes32 lock) ∗
      ptsTo (f + 0x90#64) dqLbf (leBytes32 lbf) ∗ P,
    post := fun rb0 rb' => Q (BitVec.truncate 8 rb0.x0) rb' }

/-- `fputc(c, f)` locking path (`f->lock = 0`), tail-calling `locking_putc`. -/
@[expose] def fputcLockingSpec (f : BitVec 64) (lpStk : Nat)
    (P : BitVec 64 → SepProp) (Q : BitVec 64 → MachineRegs → SepProp) : AbiSpec :=
  { stackNeed := lpStk,
    pre := fun rb => ⌜rb.x1 = f⌝ ∗ ptsTo (f + 0x8c#64) .full (leBytes32 0#32) ∗ P rb.x0,
    post := fun rb0 rb' => Q rb0.x0 rb' }

/-- `puts(s)` fast path when `stdout` is unlocked (`lock < 0`) and `'\n'` fits in buffer (`lbf ≠ 10 ∧ wpos ≠ wend`). -/
@[expose] def putsUnlockedFastSpec (stdoutPtr wend wpos : BitVec 64) (lock lbf : BitVec 32)
    (dqLock dqLbf : Dfrac) (fputsStk : Nat) (P Q : SepProp) : AbiSpec :=
  { stackNeed := 48 + fputsStk,
    pre := fun _ =>
      ⌜lock.toInt < 0 ∧ wpos ≠ wend ∧ lbf ≠ 10#32⌝ ∗
      ptsTo (stdoutPtr + 0x8c#64) dqLock (leBytes32 lock) ∗ P,
    post := fun _ rb' =>
      ⌜rb'.x0 = 0#64⌝ ∗
      ptsTo (stdoutPtr + 0x20#64) .full (leBytes64 wend ++ leBytes64 (wpos + 1#64)) ∗
      ptsTo (stdoutPtr + 0x8c#64) dqLock (leBytes32 lock) ∗
      ptsTo (stdoutPtr + 0x90#64) dqLbf (leBytes32 lbf) ∗
      ptsTo wpos .full [10#8] ∗ Q }

/-- `puts(s)` overflow path when `stdout` is unlocked (`lock < 0`) and `'\n'` triggers `__overflow`. -/
@[expose] def putsUnlockedOverflowSpec (stdoutPtr wend wpos : BitVec 64) (lock lbf ovRet : BitVec 32)
    (dqLock : Dfrac) (fputsStk ovStk : Nat) (P Q : SepProp) : AbiSpec :=
  { stackNeed := 48 + max fputsStk ovStk,
    pre := fun _ =>
      ⌜lock.toInt < 0 ∧ (wpos = wend ∨ lbf = 10#32)⌝ ∗
      ptsTo (stdoutPtr + 0x8c#64) dqLock (leBytes32 lock) ∗ P,
    post := fun _ rb' =>
      ⌜rb'.x0 = BitVec.zeroExtend 64 (ovRet.sshiftRight 31)⌝ ∗
      ptsTo (stdoutPtr + 0x8c#64) dqLock (leBytes32 lock) ∗ Q }

/-- `puts(s)` locked path (`lock ≥ 0`): locks `stdout`, calls `fputs`, flushes `'\n'` via `__overflow`, unlocks. -/
@[expose] def putsLockedOverflowSpec (stdoutPtr wend wpos : BitVec 64) (lock lbf ovRet : BitVec 32)
    (lkStk fputsStk ovStk ulkStk : Nat) (P Q : SepProp) : AbiSpec :=
  { stackNeed := 48 + max (max lkStk fputsStk) (max ovStk ulkStk),
    pre := fun _ =>
      ⌜0 ≤ lock.toInt ∧ (wpos = wend ∨ lbf = 10#32)⌝ ∗
      ptsTo (stdoutPtr + 0x8c#64) .full (leBytes32 lock) ∗ P,
    post := fun _ rb' =>
      ⌜rb'.x0 = BitVec.zeroExtend 64 (ovRet.sshiftRight 31)⌝ ∗ Q }

end

/-! ## 2. Private Helpers -/

private theorem leBytes32_len_pc (v : BitVec 32) : (leBytes32 v).length = 4 := by
  simp [leBytes32]

private theorem leBytes64_len_pc (v : BitVec 64) : (leBytes64 v).length = 8 := by
  simp [leBytes64]

private theorem leBytes64_pair_len_pc (a b : BitVec 64) : (leBytes64 a ++ leBytes64 b).length = 16 := by
  simp [leBytes64]

private theorem add_pageOf_lo12Of_pc (x : BitVec 64) :
    Add.add (Arm64.Obj.pageOf x) (Arm64.Obj.lo12Of x) = x :=
  AtomSep.Pure.pageOf_add_lo12Of x

private theorem split_ptsTo_8_8_pc (a : BitVec 64) (x y : BitVec 64) :
    ptsTo a .full (leBytes64 x ++ leBytes64 y) ⊢
      ptsTo a .full (leBytes64 x) ∗ ptsTo (a + 8#64) .full (leBytes64 y) := by
  have h := ptsTo_append (addr := a) (dq := .full) (bs1 := leBytes64 x) (bs2 := leBytes64 y) (by simp [leBytes64])
  rw [h, leBytes64_len_pc]; exact Entails.rfl

private theorem merge_ptsTo_8_8_pc (a : BitVec 64) (x y : BitVec 64) :
    ptsTo a .full (leBytes64 x) ∗ ptsTo (a + 8#64) .full (leBytes64 y) ⊢
      ptsTo a .full (leBytes64 x ++ leBytes64 y) := by
  have h := ptsTo_append (addr := a) (dq := .full) (bs1 := leBytes64 x) (bs2 := leBytes64 y) (by simp [leBytes64])
  rw [h, leBytes64_len_pc]; exact Entails.rfl

private theorem split_ptsToUninit_48_pc (base : BitVec 64) :
    ptsToUninit base 48 ⊢
      ptsToUninit base 16 ∗ ptsToUninit (base + 16#64) 16 ∗
      ptsToUninit (base + 32#64) 8 ∗ ptsToUninit (base + 40#64) 8 := by
  have h1 := ptsToUninit_split base 16 32 (by decide)
  have h2 := ptsToUninit_split (base + 16#64) 16 16 (by decide)
  have h3 := ptsToUninit_split (base + 32#64) 8 8 (by decide)
  have ha1 : base + 16#64 + BitVec.ofNat 64 16 = base + 32#64 := by bv_omega
  have ha2 : base + 32#64 + BitVec.ofNat 64 8 = base + 40#64 := by bv_omega
  rw [ha1] at h2; rw [ha2] at h3
  rw [show (48 : Nat) = 16 + 32 from rfl, h1,
      show (32 : Nat) = 16 + 16 from rfl, h2,
      show (16 : Nat) = 8 + 8 from rfl, h3]
  exact Entails.rfl

private theorem and_ff_eq_zext_trunc8_pc (v : BitVec 64) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 v) &&& 1095216660735#64)) =
      BitVec.zeroExtend 64 (BitVec.truncate 8 v) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
    hi, decide_true, Bool.true_and]
  by_cases h8 : i < 8
  · have h32 : i < 32 := by omega
    have hm : (1095216660735#64 : BitVec 64).getLsbD i = true := by
      have : ∀ j : Fin 8, (1095216660735#64 : BitVec 64).getLsbD j.val = true := by decide
      exact this ⟨i, h8⟩
    simp only [h8, h32, decide_true, Bool.true_and, hm, Bool.and_true]
  · by_cases h32 : i < 32
    · have hm : (1095216660735#64 : BitVec 64).getLsbD i = false := by
        have : ∀ j : Fin 32, ¬(j.val < 8) → (1095216660735#64 : BitVec 64).getLsbD j.val = false := by decide
        exact this ⟨i, h32⟩ h8
      simp only [h8, h32, decide_true, decide_false, Bool.true_and, Bool.false_and, hm, Bool.and_false]
    · simp only [h8, h32, decide_false, Bool.false_and]

private theorem mov_w_zext8_pc (c8 : BitVec 8) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 c8)) =
      BitVec.zeroExtend 64 c8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.truncate, BitVec.zeroExtend, hi]

private theorem mov_w_zext32_pc (v : BitVec 32) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 v)) =
      BitVec.zeroExtend 64 v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.truncate, BitVec.zeroExtend, hi]

private theorem mov_w_trunc32_pc (v : BitVec 64) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 (BitVec.truncate 32 v))) =
      BitVec.zeroExtend 64 (BitVec.truncate 32 v) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.truncate, BitVec.zeroExtend, hi]

private theorem uxtb_mov_w_pc (v : BitVec 64) :
    BitVec.zeroExtend 32
      (BitVec.truncate 8
        (BitVec.zeroExtend 64
          (BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 (BitVec.truncate 32 v))))) =
      BitVec.zeroExtend 32 (BitVec.truncate 8 v) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases h8 : i < 8
  · have h32 : i < 32 := by omega
    have h64 : i < 64 := by omega
    simp [BitVec.truncate, BitVec.zeroExtend, h8, h32, h64]
  · simp [BitVec.truncate, BitVec.zeroExtend, h8, hi]

private theorem trunc8_mov_w_pc (v : BitVec 64) :
    BitVec.truncate 8
      (BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 (BitVec.truncate 32 v)))) =
      BitVec.truncate 8 v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h64 : i < 64 := by omega
  simp [BitVec.truncate, BitVec.zeroExtend, hi, h64]

private theorem and_ff_mov_w_pc (v : BitVec 64) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        (BitVec.zeroExtend 64
          (BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 (BitVec.truncate 32 v))) &&&
          1095216660735#64)) =
      BitVec.zeroExtend 64 (BitVec.truncate 8 v) := by
  rw [show BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 (BitVec.truncate 32 v)) =
      BitVec.truncate 32 v by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h64 : i < 64 := by omega
    simp [BitVec.truncate, BitVec.zeroExtend, hi, h64]]
  exact and_ff_eq_zext_trunc8_pc v

private theorem slt_zero_32 (v : BitVec 32) (hlt : v.toInt < 0) :
    BitVec.slt v (BitVec.truncate 32 0#64) = true := by
  have h0 : BitVec.truncate 32 0#64 = 0#32 := by decide
  rw [h0]
  simp only [BitVec.slt, BitVec.toInt_zero, decide_eq_true_eq]
  exact hlt

private theorem bit31_of_lt_zero_32 (v : BitVec 32) (hlt : v.toInt < 0) :
    (BitVec.zeroExtend 64 v).getLsbD 31 = true := by
  have hb : (BitVec.zeroExtend 64 v).getLsbD 31 = v.msb := by
    simp [BitVec.zeroExtend, BitVec.msb_eq_getLsbD_last]
  rw [hb, BitVec.msb_eq_toInt]; exact decide_eq_true hlt

private theorem bit31_of_ge_zero_32 (v : BitVec 32) (hge : 0 ≤ v.toInt) :
    (BitVec.zeroExtend 64 v).getLsbD 31 = false := by
  have hb : (BitVec.zeroExtend 64 v).getLsbD 31 = v.msb := by
    simp [BitVec.zeroExtend, BitVec.msb_eq_getLsbD_last]
  rw [hb, BitVec.msb_eq_toInt]; exact decide_eq_false (by omega)

private theorem trunc32_zext64_32_pc (v : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, BitVec.zeroExtend, hi]

private theorem trunc8_zext64_trunc32_pc (v : BitVec 64) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 v)) = BitVec.truncate 8 v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h64 : i < 64 := by omega
  simp [BitVec.truncate, BitVec.zeroExtend, hi, h64]

private theorem bit31_trunc32_of_ge_zero (x : BitVec 64) (v : BitVec 32)
    (ht : BitVec.truncate 32 x = v) (hge : 0 ≤ v.toInt) :
    x.getLsbD 31 = false := by
  have hmsb : v.msb = false := by rw [BitVec.msb_eq_toInt]; exact decide_eq_false (by omega)
  have h31 : v.getLsbD 31 = false := by simpa [BitVec.msb_eq_getLsbD_last] using hmsb
  have hxeq : (BitVec.truncate 32 x).getLsbD 31 = x.getLsbD 31 := by
    simp [BitVec.truncate]
  rw [← hxeq, ht]; exact h31

/-! ## 3. Machine-Code Proofs -/

private theorem locking_putc_release_loop_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb0 : MachineRegs) (cap : Nat) (f : BitVec 64) (retVal : BitVec 32) (Q : SepProp)
    (hsp : rb0.sp.toNat % 16 = 0) (hspb : 48 ≤ rb0.sp.toNat) (hcap48 : 48 ≤ cap)
    (hal : (f + 0x8c#64).toNat % 4 = 0) (_hbnd : (f + 0x8c#64).toNat + 4 ≤ 2 ^ 64) :
    ∀ (k : Nat) (rb : MachineRegs),
      rb.x1 = 0#64 →
      rb.x4 = BitVec.zeroExtend 64 retVal →
      rb.x19 = f + 0x8c#64 →
      rb.x29 = rb0.sp - 48#64 →
      rb.sp = rb0.sp - 48#64 →
      CalleeSavedPreserved { rb0 with x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x29 := rb.x29, sp := rb.sp } rb →
      Reaches onExit (pl.atomAddr locking_putcAtom.id + 108#64)
        (CodeAtomLoaded locking_putcAtom pl ∗ regsOwn rb ∗ exclFuel k ∗
         ptsTo (rb0.sp - 48#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
         ptsTo (rb0.sp - 48#64 + 16#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
         ptsTo (rb0.sp - 48#64 + 32#64) .full (leBytes64 rb0.x21) ∗
         ptsToUninit (rb0.sp - 48#64 + 40#64) 8 ∗
         StackBelow (rb0.sp - 48#64) (cap - 48) ∗
         ptsTo (f + 0x8c#64) .full (leBytes32 0x3fffffff#32) ∗ Q)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp cap ∗
          ⌜rb'.x0 = BitVec.zeroExtend 64 retVal⌝ ∗
          ptsTo (f + 0x8c#64) .full (leBytes32 0#32) ∗ Q) := by
  intro k
  induction k with
  | zero =>
    intro rb hx1 hx4 hx19 hx29 hsprb hcs
    have hrb : rb = { rb with x1 := 0#64, x4 := BitVec.zeroExtend 64 retVal,
                              x19 := f + 0x8c#64, x29 := rb0.sp - 48#64, sp := rb0.sp - 48#64 } := by
      cases rb; dsimp only at hx1 hx4 hx19 hx29 hsprb; subst hx1 hx4 hx19 hx29 hsprb; rfl
    rw [hrb]
    have hlenLk : (leBytes32 0x3fffffff#32).length = 4 := leBytes32_len_pc _
    have hlenX21 : (leBytes64 rb0.x21).length = 8 := leBytes64_len_pc _
    sym_steps
    sym_step
    · sym_steps
      rw [mov_w_zext32_pc]
      sym_stack_free
      sym_ret
    · omega
  | succ k' ih =>
    intro rb hx1 hx4 hx19 hx29 hsprb hcs
    have hrb : rb = { rb with x1 := 0#64, x4 := BitVec.zeroExtend 64 retVal,
                              x19 := f + 0x8c#64, x29 := rb0.sp - 48#64, sp := rb0.sp - 48#64 } := by
      cases rb; dsimp only at hx1 hx4 hx19 hx29 hsprb; subst hx1 hx4 hx19 hx29 hsprb; rfl
    rw [hrb]
    have hlenLk : (leBytes32 0x3fffffff#32).length = 4 := leBytes32_len_pc _
    have hlenX21 : (leBytes64 rb0.x21).length = 8 := leBytes64_len_pc _
    sym_steps
    sym_step
    · sym_steps
      rw [mov_w_zext32_pc]
      sym_stack_free
      sym_ret
    · sym_step
      refine Reaches.mono_pre (by sep_cancel) (ih _ ?_ ?_ ?_ ?_ ?_ ?_)
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                x22_eq := hcs.x22_eq, x23_eq := hcs.x23_eq, x24_eq := hcs.x24_eq, x25_eq := hcs.x25_eq,
                x26_eq := hcs.x26_eq, x27_eq := hcs.x27_eq, x28_eq := hcs.x28_eq,
                d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq, d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq,
                d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq, d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq }

private theorem locking_putc_acquire_loop_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb0 : MachineRegs) (cap : Nat) (f : BitVec 64) (P : SepProp) (post : BitVec 64 → SepProp)
    (hal : (f + 0x8c#64).toNat % 4 = 0) (_hbnd : (f + 0x8c#64).toNat + 4 ≤ 2 ^ 64)
    (hBody : ∀ (rb : MachineRegs),
      rb.x19 = f + 0x8c#64 → rb.x20 = f →
      rb.x21 = BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x0) →
      rb.x29 = rb0.sp - 48#64 → rb.sp = rb0.sp - 48#64 →
      CalleeSavedPreserved { rb0 with x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x29 := rb.x29, sp := rb.sp } rb →
      Reaches onExit (pl.atomAddr locking_putcAtom.id + 64#64)
        (CodeAtomLoaded locking_putcAtom pl ∗ regsOwn rb ∗
         ptsTo (rb0.sp - 48#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
         ptsTo (rb0.sp - 48#64 + 16#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
         ptsTo (rb0.sp - 48#64 + 32#64) .full (leBytes64 rb0.x21) ∗
         ptsToUninit (rb0.sp - 48#64 + 40#64) 8 ∗
         StackBelow (rb0.sp - 48#64) (cap - 48) ∗
         ptsTo (f + 0x8c#64) .full (leBytes32 0x3fffffff#32) ∗ P)
        post) :
    ∀ (k : Nat) (rb : MachineRegs),
      rb.x3 = 0x3fffffff#64 →
      rb.x19 = f + 0x8c#64 → rb.x20 = f →
      rb.x21 = BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x0) →
      rb.x29 = rb0.sp - 48#64 → rb.sp = rb0.sp - 48#64 →
      CalleeSavedPreserved { rb0 with x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x29 := rb.x29, sp := rb.sp } rb →
      Reaches onExit (pl.atomAddr locking_putcAtom.id + 32#64)
        (CodeAtomLoaded locking_putcAtom pl ∗ regsOwn rb ∗ exclFuel k ∗
         ptsTo (rb0.sp - 48#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
         ptsTo (rb0.sp - 48#64 + 16#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
         ptsTo (rb0.sp - 48#64 + 32#64) .full (leBytes64 rb0.x21) ∗
         ptsToUninit (rb0.sp - 48#64 + 40#64) 8 ∗
         StackBelow (rb0.sp - 48#64) (cap - 48) ∗
         ptsTo (f + 0x8c#64) .full (leBytes32 0#32) ∗ P)
        post := by
  intro k
  induction k with
  | zero =>
    intro rb hx3 hx19 hx20 hx21 hx29 hsprb hcs
    have hrb : rb = { rb with x3 := 0x3fffffff#64, x19 := f + 0x8c#64, x20 := f,
                              x21 := BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x0),
                              x29 := rb0.sp - 48#64, sp := rb0.sp - 48#64 } := by
      cases rb; dsimp only at hx3 hx19 hx20 hx21 hx29 hsprb; subst hx3 hx19 hx20 hx21 hx29 hsprb; rfl
    rw [hrb]
    have hlen0 : (leBytes32 0#32).length = 4 := leBytes32_len_pc _
    sym_steps
    sym_step
    · sym_steps
      refine Reaches.mono_pre (by sep_cancel) (hBody _ ?_ ?_ ?_ ?_ ?_ ?_)
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                x22_eq := hcs.x22_eq, x23_eq := hcs.x23_eq, x24_eq := hcs.x24_eq, x25_eq := hcs.x25_eq,
                x26_eq := hcs.x26_eq, x27_eq := hcs.x27_eq, x28_eq := hcs.x28_eq,
                d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq, d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq,
                d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq, d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq }
    · omega
  | succ k' ih =>
    intro rb hx3 hx19 hx20 hx21 hx29 hsprb hcs
    have hrb : rb = { rb with x3 := 0x3fffffff#64, x19 := f + 0x8c#64, x20 := f,
                              x21 := BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x0),
                              x29 := rb0.sp - 48#64, sp := rb0.sp - 48#64 } := by
      cases rb; dsimp only at hx3 hx19 hx20 hx21 hx29 hsprb; subst hx3 hx19 hx20 hx21 hx29 hsprb; rfl
    rw [hrb]
    have hlen0 : (leBytes32 0#32).length = 4 := leBytes32_len_pc _
    sym_steps
    sym_step
    · sym_steps
      refine Reaches.mono_pre (by sep_cancel) (hBody _ ?_ ?_ ?_ ?_ ?_ ?_)
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                x22_eq := hcs.x22_eq, x23_eq := hcs.x23_eq, x24_eq := hcs.x24_eq, x25_eq := hcs.x25_eq,
                x26_eq := hcs.x26_eq, x27_eq := hcs.x27_eq, x28_eq := hcs.x28_eq,
                d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq, d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq,
                d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq, d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq }
    · sym_step
      refine Reaches.mono_pre (by sep_cancel) (ih _ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                x22_eq := hcs.x22_eq, x23_eq := hcs.x23_eq, x24_eq := hcs.x24_eq, x25_eq := hcs.x25_eq,
                x26_eq := hcs.x26_eq, x27_eq := hcs.x27_eq, x28_eq := hcs.x28_eq,
                d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq, d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq,
                d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq, d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq }

private theorem locking_putc_fast_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (f wend wpos : BitVec 64) (lbf : BitVec 32) (oldB : BitVec 8) (dqLbf : Dfrac) :
    AbiCallOk onExit (pl.atomAddr locking_putcAtom.id)
      (CodeAtomLoaded locking_putcAtom pl) (lockingPutcFastSpec f wend wpos lbf oldB dqLbf) := by
  intro rb0 cap hsp hcap
  dsimp only [lockingPutcFastSpec] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜rb0.x1 = f ∧ wpos ≠ wend ∧ BitVec.zeroExtend 32 (BitVec.truncate 8 rb0.x0) ≠ lbf ∧
      (f + 0x8c#64).toNat % 4 = 0 ∧ (f + 0x8c#64).toNat + 4 ≤ 2 ^ 64⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx1, hwne, hlbf, hal, hbnd⟩ => ?_)
  have hcap48 : 48 ≤ cap := hcap
  sym_stack_alloc 48
  rw [← hx1] at hal hbnd ⊢
  refine Reaches.mono_pre
    (P' := (ptsToUninit (rb0.sp - 48#64) 16 ∗ ptsToUninit (rb0.sp - 48#64 + 16#64) 16 ∗
            ptsToUninit (rb0.sp - 48#64 + 32#64) 8 ∗ ptsToUninit (rb0.sp - 48#64 + 40#64) 8) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono (split_ptsToUninit_48_pc (rb0.sp - 48#64)) Entails.rfl)) ?_
  sym_step; sym_step; sym_step; sym_step; sym_step; sym_step; sym_step; sym_step
  rw [mov_w_trunc32_pc]
  refine Reaches.intro_exclFuel fun k1 => ?_
  refine Reaches.mono_pre (by sep_cancel)
    (locking_putc_acquire_loop_ok onExit pl rb0 cap rb0.x1
      (ptsTo (rb0.x1 + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗
       ptsTo (rb0.x1 + 0x90#64) dqLbf (leBytes32 lbf) ∗ ptsTo wpos .full [oldB]) _ hal hbnd
      (fun rb hx19 hx20 hx21 hx29 hsprb hcs => by
        have hrb : rb = { rb with x19 := rb0.x1 + 0x8c#64, x20 := rb0.x1,
                                  x21 := BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x0),
                                  x29 := rb0.sp - 48#64, sp := rb0.sp - 48#64 } := by
          cases rb; dsimp only at hx19 hx20 hx21 hx29 hsprb; subst hx19 hx20 hx21 hx29 hsprb; rfl
        rw [hrb]
        have hlenLbf : (leBytes32 lbf).length = 4 := leBytes32_len_pc _
        have hlenWp : (leBytes64 wend ++ leBytes64 wpos).length = 16 := leBytes64_pair_len_pc _ _
        sym_steps
        rw [and_ff_eq_zext_trunc8_pc, trunc8_zext64_trunc32_pc]
        have hneL : (lbf == BitVec.zeroExtend 32 (BitVec.truncate 8 rb0.x0)) = false := beq_false_of_ne (Ne.symm hlbf)
        sym_branch
        sym_steps
        have hneW : (wpos == wend) = false := beq_false_of_ne hwne
        sym_branch
        refine Reaches.mono_pre
          (P' := (ptsTo (rb0.x1 + 0x20#64) .full (leBytes64 wend) ∗
                  ptsTo (rb0.x1 + 0x20#64 + 8#64) .full (leBytes64 wpos)) ∗ _)
          (Entails.trans (by sep_perm) (sepConj_mono (split_ptsTo_8_8_pc (rb0.x1 + 0x20#64) wend wpos) Entails.rfl)) ?_
        have h28 : rb0.x1 + 0x20#64 + 8#64 = rb0.x1 + 0x28#64 := by bv_omega
        rw [h28]
        have hlenWpos : (leBytes64 wpos).length = 8 := leBytes64_len_pc _
        sym_step; sym_step; sym_step; sym_step
        rw [trunc8_zext64_trunc32_pc]
        have hm := merge_ptsTo_8_8_pc (rb0.x1 + 0x20#64) wend (wpos + 1#64)
        rw [h28] at hm
        refine Reaches.mono_pre
          (P' := ptsTo (rb0.x1 + 0x20#64) .full (leBytes64 wend ++ leBytes64 (wpos + 1#64)) ∗ _)
          (Entails.trans (by sep_perm) (sepConj_mono hm Entails.rfl)) ?_
        refine Reaches.intro_exclFuel fun k2 => ?_
        have hz8 : BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (BitVec.truncate 8 rb0.x0)) =
            BitVec.zeroExtend 64 (BitVec.truncate 8 rb0.x0) := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.zeroExtend, hi]
        refine Reaches.conseq (by sep_cancel)
          (fun pc' => by
            refine sepConj_mono Entails.rfl (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))
            rw [hz8]; sep_cancel)
          (locking_putc_release_loop_ok onExit pl rb0 cap rb0.x1 (BitVec.zeroExtend 32 (BitVec.truncate 8 rb0.x0))
            (ptsTo (rb0.x1 + 0x20#64) .full (leBytes64 wend ++ leBytes64 (wpos + 1#64)) ∗
             ptsTo (rb0.x1 + 0x90#64) dqLbf (leBytes32 lbf) ∗
             ptsTo wpos .full [BitVec.truncate 8 rb0.x0])
            hsp hsp_bound hcap48 hal hbnd k2 _ ?_ ?_ ?_ ?_ ?_ ?_)
        · rfl
        · exact hz8.symm
        · rfl
        · rfl
        · rfl
        · exact { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                  x22_eq := hcs.x22_eq, x23_eq := hcs.x23_eq, x24_eq := hcs.x24_eq, x25_eq := hcs.x25_eq,
                  x26_eq := hcs.x26_eq, x27_eq := hcs.x27_eq, x28_eq := hcs.x28_eq,
                  d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq, d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq,
                  d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq, d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq })
      k1 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x29_eq := rfl, sp_eq := rfl }

private theorem locking_putc_slow_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxOv : SepProp} [SepPersistent ctxOv]
    (f wend wpos : BitVec 64) (lbf : BitVec 32) (dqLbf : Dfrac)
    (ovStk : Nat) (ovRet : BitVec 32) (P Q : SepProp)
    (hVen : pl.veneerAt locking_putcAtom.id 180 = none)
    (hOv : ∀ (c8 : BitVec 8),
      AbiCallOk onExit (pl.symAddr "__overflow") ctxOv
        { stackNeed := ovStk,
          pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = BitVec.zeroExtend 64 c8⌝ ∗
            ptsTo (f + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗
            ptsTo (f + 0x90#64) dqLbf (leBytes32 lbf) ∗ P,
          post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = ovRet⌝ ∗ Q }) :
    AbiCallOk onExit (pl.atomAddr locking_putcAtom.id)
      (CodeAtomLoaded locking_putcAtom pl ∗ ctxOv)
      (lockingPutcSlowSpec f wend wpos lbf dqLbf ovStk ovRet P Q) := by
  intro rb0 cap hsp hcap
  dsimp only [lockingPutcSlowSpec] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜rb0.x1 = f ∧ (wpos = wend ∨ BitVec.zeroExtend 32 (BitVec.truncate 8 rb0.x0) = lbf) ∧
      (f + 0x8c#64).toNat % 4 = 0 ∧ (f + 0x8c#64).toNat + 4 ≤ 2 ^ 64⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx1, hcond, hal, hbnd⟩ => ?_)
  have hcap48 : 48 ≤ cap := by omega
  sym_stack_alloc 48
  rw [← hx1] at hal hbnd hOv ⊢
  refine Reaches.mono_pre
    (P' := (ptsToUninit (rb0.sp - 48#64) 16 ∗ ptsToUninit (rb0.sp - 48#64 + 16#64) 16 ∗
            ptsToUninit (rb0.sp - 48#64 + 32#64) 8 ∗ ptsToUninit (rb0.sp - 48#64 + 40#64) 8) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono (split_ptsToUninit_48_pc (rb0.sp - 48#64)) Entails.rfl)) ?_
  sym_step; sym_step; sym_step; sym_step; sym_step; sym_step; sym_step; sym_step
  rw [mov_w_trunc32_pc]
  refine Reaches.intro_exclFuel fun k1 => ?_
  refine Reaches.mono_pre (by sep_cancel)
    (locking_putc_acquire_loop_ok onExit pl rb0 cap rb0.x1
      (ctxOv ∗ ptsTo (rb0.x1 + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗
       ptsTo (rb0.x1 + 0x90#64) dqLbf (leBytes32 lbf) ∗ P) _ hal hbnd
      (fun rb hx19 hx20 hx21 hx29 hsprb hcs => by
        have hrb : rb = { rb with x19 := rb0.x1 + 0x8c#64, x20 := rb0.x1,
                                  x21 := BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x0),
                                  x29 := rb0.sp - 48#64, sp := rb0.sp - 48#64 } := by
          cases rb; dsimp only at hx19 hx20 hx21 hx29 hsprb; subst hx19 hx20 hx21 hx29 hsprb; rfl
        rw [hrb]
        have hlenLbf : (leBytes32 lbf).length = 4 := leBytes32_len_pc _
        have hlenWp : (leBytes64 wend ++ leBytes64 wpos).length = 16 := leBytes64_pair_len_pc _ _
        have hAC : ∀ (rb1 : MachineRegs),
            rb1.x4 = BitVec.zeroExtend 64 (BitVec.truncate 8 rb0.x0) →
            rb1.x19 = rb0.x1 + 0x8c#64 → rb1.x20 = rb0.x1 →
            rb1.x29 = rb0.sp - 48#64 → rb1.sp = rb0.sp - 48#64 →
            CalleeSavedPreserved { rb0 with x19 := rb1.x19, x20 := rb1.x20, x21 := rb1.x21, x29 := rb1.x29, sp := rb1.sp } rb1 →
            Reaches onExit (pl.atomAddr locking_putcAtom.id + 172#64)
              (CodeAtomLoaded locking_putcAtom pl ∗ ctxOv ∗ regsOwn rb1 ∗
               ptsTo (rb0.sp - 48#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
               ptsTo (rb0.sp - 48#64 + 16#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
               ptsTo (rb0.sp - 48#64 + 32#64) .full (leBytes64 rb0.x21) ∗
               ptsToUninit (rb0.sp - 48#64 + 40#64) 8 ∗
               StackBelow (rb0.sp - 48#64) (cap - 48) ∗
               ptsTo (rb0.x1 + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗
               ptsTo (rb0.x1 + 0x8c#64) .full (leBytes32 0x3fffffff#32) ∗
               ptsTo (rb0.x1 + 0x90#64) dqLbf (leBytes32 lbf) ∗ P)
              (fun pc' => ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
                ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp cap ∗
                ⌜rb'.x0 = BitVec.zeroExtend 64 ovRet⌝ ∗
                ptsTo (rb0.x1 + 0x8c#64) .full (leBytes32 0#32) ∗ Q) := by
          intro rb1 h4 h19 h20 h29 hsp1 hcs1
          have hrb1 : rb1 = { rb1 with x4 := BitVec.zeroExtend 64 (BitVec.truncate 8 rb0.x0),
                                       x19 := rb0.x1 + 0x8c#64, x20 := rb0.x1,
                                       x29 := rb0.sp - 48#64, sp := rb0.sp - 48#64 } := by
            cases rb1; dsimp only at h4 h19 h20 h29 hsp1; subst h4 h19 h20 h29 hsp1; rfl
          rw [hrb1]
          sym_steps
          rw [mov_w_zext8_pc]
          have hOvInst := hOv (BitVec.truncate 8 rb0.x0)
          sym_call hOvInst
          refine Reaches.mono_pre (P' := ⌜BitVec.truncate 32 rb_ret.x0 = ovRet⌝ ∗ _) (by sep_perm)
            (Reaches.pure_left fun hret => ?_)
          sym_step; sym_step; sym_step
          rw [mov_w_trunc32_pc, hret]
          refine Reaches.intro_exclFuel fun k2 => ?_
          refine Reaches.mono_pre (by sep_cancel)
            (locking_putc_release_loop_ok onExit pl rb0 cap rb0.x1 ovRet Q
              hsp hsp_bound hcap48 hal hbnd k2 _ ?_ ?_ ?_ ?_ ?_ ?_)
          · rfl
          · rfl
          · rfl
          · rfl
          · rfl
          · exact { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                    x22_eq := hcs1.x22_eq, x23_eq := hcs1.x23_eq, x24_eq := hcs1.x24_eq, x25_eq := hcs1.x25_eq,
                    x26_eq := hcs1.x26_eq, x27_eq := hcs1.x27_eq, x28_eq := hcs1.x28_eq,
                    d8_eq := hcs.d8_eq.trans hcs1.d8_eq, d9_eq := hcs.d9_eq.trans hcs1.d9_eq,
                    d10_eq := hcs.d10_eq.trans hcs1.d10_eq, d11_eq := hcs.d11_eq.trans hcs1.d11_eq,
                    d12_eq := hcs.d12_eq.trans hcs1.d12_eq, d13_eq := hcs.d13_eq.trans hcs1.d13_eq,
                    d14_eq := hcs.d14_eq.trans hcs1.d14_eq, d15_eq := hcs.d15_eq.trans hcs1.d15_eq }
        sym_steps
        rw [and_ff_eq_zext_trunc8_pc, trunc8_zext64_trunc32_pc]
        by_cases hl : BitVec.zeroExtend 32 (BitVec.truncate 8 rb0.x0) = lbf
        · have hleq : (lbf == BitVec.zeroExtend 32 (BitVec.truncate 8 rb0.x0)) = true := beq_iff_eq.2 hl.symm
          sym_branch
          refine Reaches.mono_pre (by sep_cancel) (hAC _ ?_ ?_ ?_ ?_ ?_ ?_)
          · rfl
          · rfl
          · rfl
          · rfl
          · rfl
          · exact { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                    x22_eq := hcs.x22_eq, x23_eq := hcs.x23_eq, x24_eq := hcs.x24_eq, x25_eq := hcs.x25_eq,
                    x26_eq := hcs.x26_eq, x27_eq := hcs.x27_eq, x28_eq := hcs.x28_eq,
                    d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq, d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq,
                    d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq, d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq }
        · have hw : wpos = wend := hcond.resolve_right hl
          have hneL : (lbf == BitVec.zeroExtend 32 (BitVec.truncate 8 rb0.x0)) = false := beq_false_of_ne (Ne.symm hl)
          sym_branch
          sym_steps
          have hweq : (wpos == wend) = true := beq_iff_eq.2 hw
          sym_branch
          refine Reaches.mono_pre (by sep_cancel) (hAC _ ?_ ?_ ?_ ?_ ?_ ?_)
          · rfl
          · rfl
          · rfl
          · rfl
          · rfl
          · exact { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                    x22_eq := hcs.x22_eq, x23_eq := hcs.x23_eq, x24_eq := hcs.x24_eq, x25_eq := hcs.x25_eq,
                    x26_eq := hcs.x26_eq, x27_eq := hcs.x27_eq, x28_eq := hcs.x28_eq,
                    d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq, d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq,
                    d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq, d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq })
      k1 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x29_eq := rfl, sp_eq := rfl }

private theorem fputc_unlocked_fast_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (f wend wpos : BitVec 64) (lock lbf : BitVec 32) (oldB : BitVec 8) (dqLock dqLbf : Dfrac) :
    AbiCallOk onExit (pl.atomAddr fputcAtom.id)
      (CodeAtomLoaded fputcAtom pl) (fputcUnlockedFastSpec f wend wpos lock lbf oldB dqLock dqLbf) := by
  intro rb0 cap hsp hcap
  dsimp only [fputcUnlockedFastSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x1 = f ∧ lock.toInt < 0 ∧ wpos ≠ wend ∧
      BitVec.zeroExtend 32 (BitVec.truncate 8 rb0.x0) ≠ lbf⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx1, hlt, hwne, hlbf⟩ => ?_)
  rw [← hx1]
  have hlenLk : (leBytes32 lock).length = 4 := leBytes32_len_pc _
  have hlenLbf : (leBytes32 lbf).length = 4 := leBytes32_len_pc _
  have hlenWp : (leBytes64 wend ++ leBytes64 wpos).length = 16 := leBytes64_pair_len_pc _ _
  sym_steps
  have hbrLt : BitVec.slt lock (BitVec.truncate 32 0#64) = true := slt_zero_32 lock hlt
  sym_branch
  sym_steps
  have hneL : (lbf == BitVec.zeroExtend 32 (BitVec.truncate 8 rb0.x0)) = false := beq_false_of_ne (Ne.symm hlbf)
  sym_branch
  sym_steps
  have hneW : (wpos == wend) = false := beq_false_of_ne hwne
  sym_branch
  refine Reaches.mono_pre
    (P' := (ptsTo (rb0.x1 + 0x20#64) .full (leBytes64 wend) ∗
            ptsTo (rb0.x1 + 0x20#64 + 8#64) .full (leBytes64 wpos)) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono (split_ptsTo_8_8_pc (rb0.x1 + 0x20#64) wend wpos) Entails.rfl)) ?_
  have h28 : rb0.x1 + 0x20#64 + 8#64 = rb0.x1 + 0x28#64 := by bv_omega
  rw [h28]
  have hlenWpos : (leBytes64 wpos).length = 8 := leBytes64_len_pc _
  sym_steps
  rw [and_ff_eq_zext_trunc8_pc, mov_w_zext8_pc]
  have hm := merge_ptsTo_8_8_pc (rb0.x1 + 0x20#64) wend (wpos + 1#64)
  rw [h28] at hm
  refine Reaches.mono_pre
    (P' := ptsTo (rb0.x1 + 0x20#64) .full (leBytes64 wend ++ leBytes64 (wpos + 1#64)) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono hm Entails.rfl)) ?_
  sym_ret

private theorem fputc_unlocked_slow_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxOv : SepProp} [SepPersistent ctxOv]
    (f wend wpos : BitVec 64) (lock lbf : BitVec 32) (dqLock dqLbf : Dfrac)
    (ovStk : Nat) (P : SepProp) (Q : BitVec 8 → MachineRegs → SepProp)
    (hVen : pl.veneerAt fputcAtom.id 100 = none)
    (hOv : ∀ (c8 : BitVec 8),
      AbiCallOk onExit (pl.symAddr "__overflow") ctxOv
        { stackNeed := ovStk,
          pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = BitVec.zeroExtend 64 c8⌝ ∗
            ptsTo (f + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗
            ptsTo (f + 0x8c#64) dqLock (leBytes32 lock) ∗
            ptsTo (f + 0x90#64) dqLbf (leBytes32 lbf) ∗ P,
          post := fun _ rb' => Q c8 rb' }) :
    AbiCallOk onExit (pl.atomAddr fputcAtom.id)
      (CodeAtomLoaded fputcAtom pl ∗ ctxOv)
      (fputcUnlockedSlowSpec f wend wpos lock lbf dqLock dqLbf ovStk P Q) := by
  intro rb0 cap hsp hcap
  dsimp only [fputcUnlockedSlowSpec] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜rb0.x1 = f ∧ lock.toInt < 0 ∧
      (wpos = wend ∨ BitVec.zeroExtend 32 (BitVec.truncate 8 rb0.x0) = lbf)⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx1, hlt, hcond⟩ => ?_)
  rw [← hx1] at hOv ⊢
  have hlenLk : (leBytes32 lock).length = 4 := leBytes32_len_pc _
  have hlenLbf : (leBytes32 lbf).length = 4 := leBytes32_len_pc _
  have hlenWp : (leBytes64 wend ++ leBytes64 wpos).length = 16 := leBytes64_pair_len_pc _ _
  have htail : ∀ (rb : MachineRegs),
      rb.x1 = BitVec.zeroExtend 64 (BitVec.truncate 8 rb0.x0) →
      rb.x2 = rb0.x1 → rb.x30 = rb0.x30 → rb.sp = rb0.sp →
      CalleeSavedPreserved rb0 rb →
      Reaches onExit (pl.atomAddr fputcAtom.id + 96#64)
        (CodeAtomLoaded fputcAtom pl ∗ ctxOv ∗ regsOwn rb ∗ StackBelow rb0.sp cap ∗
         ptsTo (rb0.x1 + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗
         ptsTo (rb0.x1 + 0x8c#64) dqLock (leBytes32 lock) ∗
         ptsTo (rb0.x1 + 0x90#64) dqLbf (leBytes32 lbf) ∗ P)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp cap ∗
          Q (BitVec.truncate 8 rb0.x0) rb') := by
    intro rb hx1' hx2 hx30 hsprb hcsT
    have hrb : rb = { rb with x1 := BitVec.zeroExtend 64 (BitVec.truncate 8 rb0.x0),
                              x2 := rb0.x1, x30 := rb0.x30, sp := rb0.sp } := by
      cases rb; dsimp only at hx1' hx2 hx30 hsprb; subst hx1' hx2 hx30 hsprb; rfl
    rw [hrb]
    sym_steps
    sym_step
    let rb1 : MachineRegs := { rb with x0 := rb0.x1, x1 := BitVec.zeroExtend 64 (BitVec.truncate 8 rb0.x0),
                                       x2 := rb0.x1, x30 := rb0.x30, sp := rb0.sp }
    have hcs01 : CalleeSavedPreserved rb0 rb1 := { hcsT with sp_eq := rfl }
    have hOvInst := hOv (BitVec.truncate 8 rb0.x0) rb1 cap hsp hcap
    have hpre : (emp : SepProp) ⊢ ⌜rb1.x0 = rb0.x1 ∧ rb1.x1 = BitVec.zeroExtend 64 (BitVec.truncate 8 rb0.x0)⌝ :=
      pure_intro ⟨rfl, rfl⟩
    refine Reaches.conseq ?_ (fun pc' => ?_) hOvInst
    · exact Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
        (Entails.trans (sepConj_mono hpre Entails.rfl) (by dsimp only [rb1]; sep_cancel))
    · refine Entails.trans (by sep_perm) ?_
      refine sepConj_mono Entails.rfl ?_
      refine sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb')
      refine Entails.trans (Q := ⌜CalleeSavedPreserved rb1 rb'⌝ ∗ _) (by sep_perm) ?_
      refine pure_sepConj_elim_left fun hcs1 => ?_
      exact Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
        (Entails.trans (sepConj_mono (pure_intro (CalleeSavedPreserved.trans hcs01 hcs1)) Entails.rfl) (by sep_perm))
  sym_steps
  have hbrLt : BitVec.slt lock (BitVec.truncate 32 0#64) = true := slt_zero_32 lock hlt
  sym_branch
  sym_steps
  rw [and_ff_eq_zext_trunc8_pc]
  by_cases hl : BitVec.zeroExtend 32 (BitVec.truncate 8 rb0.x0) = lbf
  · have hleq : (lbf == BitVec.zeroExtend 32 (BitVec.truncate 8 rb0.x0)) = true := beq_iff_eq.2 hl.symm
    sym_branch
    refine Reaches.mono_pre (by sep_cancel) (htail _ ?_ ?_ ?_ ?_ ?_)
    · rfl
    · rfl
    · rfl
    · rfl
    · exact {}
  · have hw : wpos = wend := hcond.resolve_right hl
    have hneL : (lbf == BitVec.zeroExtend 32 (BitVec.truncate 8 rb0.x0)) = false := beq_false_of_ne (Ne.symm hl)
    sym_branch
    sym_steps
    have hweq : (wpos == wend) = true := beq_iff_eq.2 hw
    sym_branch
    refine Reaches.mono_pre (by sep_cancel) (htail _ ?_ ?_ ?_ ?_ ?_)
    · rfl
    · rfl
    · rfl
    · rfl
    · exact {}

private theorem fputc_locking_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxLp : SepProp} [SepPersistent ctxLp]
    (f : BitVec 64) (lpStk : Nat) (P : BitVec 64 → SepProp) (Q : BitVec 64 → MachineRegs → SepProp)
    (hVen : pl.veneerAt fputcAtom.id 44 = none)
    (hLp : AbiCallOk onExit (pl.atomAddr locking_putcAtom.id) ctxLp
      { stackNeed := lpStk,
        pre := fun rb => ⌜rb.x1 = f⌝ ∗ ptsTo (f + 0x8c#64) .full (leBytes32 0#32) ∗ P rb.x0,
        post := fun rb0 rb' => Q rb0.x0 rb' }) :
    AbiCallOk onExit (pl.atomAddr fputcAtom.id)
      (CodeAtomLoaded fputcAtom pl ∗ ctxLp)
      (fputcLockingSpec f lpStk P Q) := by
  intro rb0 cap hsp hcap
  dsimp only [fputcLockingSpec] at hcap ⊢
  refine Reaches.mono_pre (P' := ⌜rb0.x1 = f⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hx1 => ?_)
  rw [← hx1] at hLp ⊢
  have hlen0 : (leBytes32 0#32).length = 4 := leBytes32_len_pc _
  sym_steps
  sym_step
  let rb1 : MachineRegs := { rb0 with x2 := rb0.x1, pstate := subPState 0#32 0#32 }
  have hcs01 : CalleeSavedPreserved rb0 rb1 := {}
  have hLpInst := hLp rb1 cap hsp hcap
  have hpre : (emp : SepProp) ⊢ ⌜rb1.x1 = rb0.x1⌝ := pure_intro rfl
  refine Reaches.conseq ?_ (fun pc' => ?_) hLpInst
  · exact Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
      (Entails.trans (sepConj_mono hpre Entails.rfl) (by dsimp only [rb1]; sep_cancel))
  · refine Entails.trans (by sep_perm) ?_
    refine sepConj_mono Entails.rfl ?_
    refine sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb')
    refine Entails.trans (Q := ⌜CalleeSavedPreserved rb1 rb'⌝ ∗ _) (by sep_perm) ?_
    refine pure_sepConj_elim_left fun hcs1 => ?_
    exact Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
      (Entails.trans (sepConj_mono (pure_intro (CalleeSavedPreserved.trans hcs01 hcs1)) Entails.rfl) (by sep_perm))

/-! ## 4. `puts` Machine Proofs -/

private theorem puts_unlocked_fast_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxFp : SepProp} [SepPersistent ctxFp]
    (wend wpos : BitVec 64) (lock lbf : BitVec 32) (oldB : BitVec 8)
    (dqLock dqLbf : Dfrac) (fputsStk : Nat) (fpRet : BitVec 32) (P Q : SepProp)
    (hFpNonneg : 0 ≤ fpRet.toInt)
    (hVen : pl.veneerAt putsAtom.id 44 = none)
    (hFp : ∀ (s : BitVec 64),
      AbiCallOk onExit (pl.symAddr "fputs") ctxFp
        { stackNeed := fputsStk,
          pre := fun rb => ⌜rb.x0 = s ∧ rb.x1 = pl.symAddr "__stdout_FILE"⌝ ∗ P,
          post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = fpRet⌝ ∗
            ptsTo (pl.symAddr "__stdout_FILE" + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗
            ptsTo (pl.symAddr "__stdout_FILE" + 0x90#64) dqLbf (leBytes32 lbf) ∗
            ptsTo wpos .full [oldB] ∗ Q }) :
    AbiCallOk onExit (pl.atomAddr putsAtom.id)
      (CodeAtomLoaded putsAtom pl ∗ ctxFp)
      (putsUnlockedFastSpec (pl.symAddr "__stdout_FILE") wend wpos lock lbf dqLock dqLbf fputsStk P Q) := by
  intro rb0 cap hsp hcap
  dsimp only [putsUnlockedFastSpec] at hcap ⊢
  refine Reaches.mono_pre (P' := ⌜lock.toInt < 0 ∧ wpos ≠ wend ∧ lbf ≠ 10#32⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun ⟨hlt, hwne, hlbf⟩ => ?_)
  have hcap48 : 48 ≤ cap := by omega
  sym_stack_alloc 48
  refine Reaches.mono_pre
    (P' := (ptsToUninit (rb0.sp - 48#64) 16 ∗ ptsToUninit (rb0.sp - 48#64 + 16#64) 16 ∗
            ptsToUninit (rb0.sp - 48#64 + 32#64) 8 ∗ ptsToUninit (rb0.sp - 48#64 + 40#64) 8) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono (split_ptsToUninit_48_pc (rb0.sp - 48#64)) Entails.rfl)) ?_
  have hlenLk : (leBytes32 lock).length = 4 := leBytes32_len_pc _
  sym_steps
  rw [add_pageOf_lo12Of_pc]
  sym_steps
  have hb31 : (BitVec.zeroExtend 64 lock).getLsbD 31 = true := bit31_of_lt_zero_32 lock hlt
  sym_branch
  sym_steps
  have hFpInst := hFp rb0.x0
  sym_call hFpInst
  refine Reaches.mono_pre (P' := ⌜BitVec.truncate 32 rb_ret.x0 = fpRet⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hret => ?_)
  have hb31Fp : rb_ret.x0.getLsbD 31 = false := bit31_trunc32_of_ge_zero rb_ret.x0 fpRet hret hFpNonneg
  sym_branch
  have hlenLbf : (leBytes32 lbf).length = 4 := leBytes32_len_pc _
  have hlenWp : (leBytes64 wend ++ leBytes64 wpos).length = 16 := leBytes64_pair_len_pc _ _
  sym_steps
  rw [add_pageOf_lo12Of_pc]
  sym_steps
  rw [show BitVec.truncate 32 10#64 = 10#32 by decide]
  have hneL : (lbf == 10#32) = false := beq_false_of_ne hlbf
  sym_branch
  sym_steps
  have hneW : (wpos == wend) = false := beq_false_of_ne hwne
  sym_branch
  refine Reaches.mono_pre
    (P' := (ptsTo (pl.symAddr "__stdout_FILE" + 0x20#64) .full (leBytes64 wend) ∗
            ptsTo (pl.symAddr "__stdout_FILE" + 0x20#64 + 8#64) .full (leBytes64 wpos)) ∗ _)
    (Entails.trans (by sep_perm)
      (sepConj_mono (split_ptsTo_8_8_pc (pl.symAddr "__stdout_FILE" + 0x20#64) wend wpos) Entails.rfl)) ?_
  have h28 : pl.symAddr "__stdout_FILE" + 0x20#64 + 8#64 = pl.symAddr "__stdout_FILE" + 0x28#64 := by bv_omega
  rw [h28]
  have hlenWpos : (leBytes64 wpos).length = 8 := leBytes64_len_pc _
  have hlenX21 : (leBytes64 rb0.x21).length = 8 := leBytes64_len_pc _
  sym_steps
  have hm := merge_ptsTo_8_8_pc (pl.symAddr "__stdout_FILE" + 0x20#64) wend (wpos + 1#64)
  rw [h28] at hm
  refine Reaches.mono_pre
    (P' := ptsTo (pl.symAddr "__stdout_FILE" + 0x20#64) .full (leBytes64 wend ++ leBytes64 (wpos + 1#64)) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono hm Entails.rfl)) ?_
  sym_stack_free
  sym_ret

private theorem puts_unlocked_overflow_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxFp ctxOv : SepProp} [SepPersistent ctxFp] [SepPersistent ctxOv]
    (wend wpos : BitVec 64) (lock lbf ovRet : BitVec 32) (dqLock dqLbf : Dfrac)
    (fputsStk ovStk : Nat) (fpRet : BitVec 32) (P M Q : SepProp)
    (hFpNonneg : 0 ≤ fpRet.toInt)
    (hVenFp : pl.veneerAt putsAtom.id 44 = none)
    (hVenOv : pl.veneerAt putsAtom.id 172 = none)
    (hFp : ∀ (s : BitVec 64),
      AbiCallOk onExit (pl.symAddr "fputs") ctxFp
        { stackNeed := fputsStk,
          pre := fun rb => ⌜rb.x0 = s ∧ rb.x1 = pl.symAddr "__stdout_FILE"⌝ ∗ P,
          post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = fpRet⌝ ∗
            ptsTo (pl.symAddr "__stdout_FILE" + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗
            ptsTo (pl.symAddr "__stdout_FILE" + 0x90#64) dqLbf (leBytes32 lbf) ∗ M })
    (hOv : AbiCallOk onExit (pl.symAddr "__overflow") ctxOv
      { stackNeed := ovStk,
        pre := fun rb => ⌜rb.x0 = pl.symAddr "__stdout_FILE" ∧ rb.x1 = 10#64⌝ ∗
          ptsTo (pl.symAddr "__stdout_FILE" + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗
          ptsTo (pl.symAddr "__stdout_FILE" + 0x90#64) dqLbf (leBytes32 lbf) ∗ M,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = ovRet⌝ ∗ Q }) :
    AbiCallOk onExit (pl.atomAddr putsAtom.id)
      (CodeAtomLoaded putsAtom pl ∗ ctxFp ∗ ctxOv)
      (putsUnlockedOverflowSpec (pl.symAddr "__stdout_FILE") wend wpos lock lbf ovRet dqLock fputsStk ovStk P Q) := by
  intro rb0 cap hsp hcap
  dsimp only [putsUnlockedOverflowSpec] at hcap ⊢
  refine Reaches.mono_pre (P' := ⌜lock.toInt < 0 ∧ (wpos = wend ∨ lbf = 10#32)⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun ⟨hlt, hcond⟩ => ?_)
  have hcap48 : 48 ≤ cap := by omega
  sym_stack_alloc 48
  refine Reaches.mono_pre
    (P' := (ptsToUninit (rb0.sp - 48#64) 16 ∗ ptsToUninit (rb0.sp - 48#64 + 16#64) 16 ∗
            ptsToUninit (rb0.sp - 48#64 + 32#64) 8 ∗ ptsToUninit (rb0.sp - 48#64 + 40#64) 8) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono (split_ptsToUninit_48_pc (rb0.sp - 48#64)) Entails.rfl)) ?_
  have hlenLk : (leBytes32 lock).length = 4 := leBytes32_len_pc _
  sym_steps
  rw [add_pageOf_lo12Of_pc]
  sym_steps
  have hb31 : (BitVec.zeroExtend 64 lock).getLsbD 31 = true := bit31_of_lt_zero_32 lock hlt
  sym_branch
  sym_steps
  have hFpInst := hFp rb0.x0
  sym_call hFpInst
  refine Reaches.mono_pre (P' := ⌜BitVec.truncate 32 rb_ret.x0 = fpRet⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hret => ?_)
  have hb31Fp : rb_ret.x0.getLsbD 31 = false := bit31_trunc32_of_ge_zero rb_ret.x0 fpRet hret hFpNonneg
  sym_branch
  have hlenLbf : (leBytes32 lbf).length = 4 := leBytes32_len_pc _
  have hlenWp : (leBytes64 wend ++ leBytes64 wpos).length = 16 := leBytes64_pair_len_pc _ _
  have hlenX21 : (leBytes64 rb0.x21).length = 8 := leBytes64_len_pc _
  have hA4 : ∀ (rb1 : MachineRegs),
      rb1.x20 = 0#64 → rb1.x21 = Arm64.Obj.pageOf (pl.symAddr "__stdout_FILE") →
      rb1.x29 = rb0.sp - 48#64 → rb1.sp = rb0.sp - 48#64 →
      CalleeSavedPreserved { rb0 with x19 := rb1.x19, x20 := rb1.x20, x21 := rb1.x21, x29 := rb1.x29, sp := rb1.sp } rb1 →
      Reaches onExit (pl.atomAddr putsAtom.id + 164#64)
        (CodeAtomLoaded putsAtom pl ∗ ctxOv ∗ regsOwn rb1 ∗
         ptsTo (rb0.sp - 48#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
         ptsTo (rb0.sp - 48#64 + 16#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
         ptsTo (rb0.sp - 48#64 + 32#64) .full (leBytes64 rb0.x21) ∗
         ptsToUninit (rb0.sp - 48#64 + 40#64) 8 ∗
         StackBelow (rb0.sp - 48#64) (cap - 48) ∗
         ptsTo (pl.symAddr "__stdout_FILE" + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗
         ptsTo (pl.symAddr "__stdout_FILE" + 0x8c#64) dqLock (leBytes32 lock) ∗
         ptsTo (pl.symAddr "__stdout_FILE" + 0x90#64) dqLbf (leBytes32 lbf) ∗ M)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp cap ∗
          ⌜rb'.x0 = BitVec.zeroExtend 64 (ovRet.sshiftRight 31)⌝ ∗
          ptsTo (pl.symAddr "__stdout_FILE" + 0x8c#64) dqLock (leBytes32 lock) ∗ Q) := by
    intro rb1 h20 h21 h29 hsp1 hcs1
    have hrb1 : rb1 = { rb1 with x20 := 0#64, x21 := Arm64.Obj.pageOf (pl.symAddr "__stdout_FILE"),
                                 x29 := rb0.sp - 48#64, sp := rb0.sp - 48#64 } := by
      cases rb1; dsimp only at h20 h21 h29 hsp1; subst h20 h21 h29 hsp1; rfl
    rw [hrb1]
    sym_steps
    rw [add_pageOf_lo12Of_pc]
    sym_call hOv
    refine Reaches.mono_pre (P' := ⌜BitVec.truncate 32 rb_ret.x0 = ovRet⌝ ∗ _) (by sep_perm)
      (Reaches.pure_left fun hov => ?_)
    sym_steps
    rw [hov]
    simp only [show (BitfieldOp.SBFM == BitfieldOp.UBFM) = false by decide,
      show (BitfieldOp.SBFM == BitfieldOp.SBFM) = true by decide,
      Bool.false_eq_true, ↓reduceIte, trunc32_zext64_32_pc, mov_w_zext32_pc]
    sym_stack_free
    sym_ret
  sym_steps
  rw [add_pageOf_lo12Of_pc]
  sym_steps
  rw [show BitVec.truncate 32 10#64 = 10#32 by decide]
  by_cases hl : lbf = 10#32
  · have hleq : (lbf == 10#32) = true := beq_iff_eq.2 hl
    sym_branch
    refine Reaches.mono_pre (by sep_cancel) (hA4 _ ?_ ?_ ?_ ?_ ?_)
    · rfl
    · rfl
    · rfl
    · rfl
    · exact { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x29_eq := rfl, sp_eq := rfl,
              x22_eq := rfl, x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl,
              d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq, d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq,
              d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq, d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq }
  · have hneL : (lbf == 10#32) = false := beq_false_of_ne hl
    sym_branch
    sym_step; sym_step
    have hw : wpos = wend := hcond.resolve_right hl
    have hweq : (wpos == wend) = true := beq_iff_eq.2 hw
    sym_branch
    refine Reaches.mono_pre (by sep_cancel) (hA4 _ ?_ ?_ ?_ ?_ ?_)
    · rfl
    · rfl
    · rfl
    · rfl
    · exact { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x29_eq := rfl, sp_eq := rfl,
              x22_eq := rfl, x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl,
              d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq, d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq,
              d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq, d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq }

private theorem puts_locked_overflow_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxLk ctxFp ctxOv ctxUlk : SepProp}
    [SepPersistent ctxLk] [SepPersistent ctxFp] [SepPersistent ctxOv] [SepPersistent ctxUlk]
    (wend wpos : BitVec 64) (lock lbf ovRet lkRet fpRet : BitVec 32) (dqLbf : Dfrac)
    (lkStk fputsStk ovStk ulkStk : Nat) (P M1 M2 M3 Q : SepProp)
    (hFpNonneg : 0 ≤ fpRet.toInt)
    (hVenLk : pl.veneerAt putsAtom.id 132 = none)
    (hVenFp : pl.veneerAt putsAtom.id 152 = none)
    (hVenOv : pl.veneerAt putsAtom.id 172 = none)
    (hVenUlk : pl.veneerAt putsAtom.id 188 = none)
    (hLk : AbiCallOk onExit (pl.symAddr "__lockfile") ctxLk
      { stackNeed := lkStk,
        pre := fun rb => ⌜rb.x0 = pl.symAddr "__stdout_FILE"⌝ ∗
          ptsTo (pl.symAddr "__stdout_FILE" + 0x8c#64) .full (leBytes32 lock) ∗ P,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = lkRet⌝ ∗ M1 })
    (hFp : ∀ (s : BitVec 64),
      AbiCallOk onExit (pl.symAddr "fputs") ctxFp
        { stackNeed := fputsStk,
          pre := fun rb => ⌜rb.x0 = s ∧ rb.x1 = pl.symAddr "__stdout_FILE"⌝ ∗ M1,
          post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = fpRet⌝ ∗
            ptsTo (pl.symAddr "__stdout_FILE" + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗
            ptsTo (pl.symAddr "__stdout_FILE" + 0x90#64) dqLbf (leBytes32 lbf) ∗ M2 })
    (hOv : AbiCallOk onExit (pl.symAddr "__overflow") ctxOv
      { stackNeed := ovStk,
        pre := fun rb => ⌜rb.x0 = pl.symAddr "__stdout_FILE" ∧ rb.x1 = 10#64⌝ ∗
          ptsTo (pl.symAddr "__stdout_FILE" + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗
          ptsTo (pl.symAddr "__stdout_FILE" + 0x90#64) dqLbf (leBytes32 lbf) ∗ M2,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = ovRet⌝ ∗ M3 })
    (hUlk : if lkRet ≠ 0#32 then
        AbiCallOk onExit (pl.symAddr "__unlockfile") ctxUlk
          { stackNeed := ulkStk, pre := fun rb => ⌜rb.x0 = pl.symAddr "__stdout_FILE"⌝ ∗ M3, post := fun _ _ => Q }
      else (M3 ⊢ Q)) :
    AbiCallOk onExit (pl.atomAddr putsAtom.id)
      (CodeAtomLoaded putsAtom pl ∗ ctxLk ∗ ctxFp ∗ ctxOv ∗ ctxUlk)
      (putsLockedOverflowSpec (pl.symAddr "__stdout_FILE") wend wpos lock lbf ovRet lkStk fputsStk ovStk ulkStk P Q) := by
  intro rb0 cap hsp hcap
  dsimp only [putsLockedOverflowSpec] at hcap ⊢
  refine Reaches.mono_pre (P' := ⌜0 ≤ lock.toInt ∧ (wpos = wend ∨ lbf = 10#32)⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun ⟨hge, hcond⟩ => ?_)
  have hcap48 : 48 ≤ cap := by omega
  sym_stack_alloc 48
  refine Reaches.mono_pre
    (P' := (ptsToUninit (rb0.sp - 48#64) 16 ∗ ptsToUninit (rb0.sp - 48#64 + 16#64) 16 ∗
            ptsToUninit (rb0.sp - 48#64 + 32#64) 8 ∗ ptsToUninit (rb0.sp - 48#64 + 40#64) 8) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono (split_ptsToUninit_48_pc (rb0.sp - 48#64)) Entails.rfl)) ?_
  have hlenLk : (leBytes32 lock).length = 4 := leBytes32_len_pc _
  sym_steps
  rw [add_pageOf_lo12Of_pc]
  sym_steps
  have hb31 : (BitVec.zeroExtend 64 lock).getLsbD 31 = false := bit31_of_ge_zero_32 lock hge
  sym_branch
  sym_steps
  sym_call hLk
  have hcsLk := hcs
  refine Reaches.mono_pre (P' := ⌜BitVec.truncate 32 rb_ret.x0 = lkRet⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hlk => ?_)
  sym_steps
  rw [mov_w_trunc32_pc, hlk]
  have hFpInst := hFp rb0.x0
  sym_call hFpInst
  refine Reaches.mono_pre (P' := ⌜BitVec.truncate 32 rb_ret.x0 = fpRet⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hret => ?_)
  have hb31Fp : rb_ret.x0.getLsbD 31 = false := bit31_trunc32_of_ge_zero rb_ret.x0 fpRet hret hFpNonneg
  sym_branch
  have hlenLbf : (leBytes32 lbf).length = 4 := leBytes32_len_pc _
  have hlenWp : (leBytes64 wend ++ leBytes64 wpos).length = 16 := leBytes64_pair_len_pc _ _
  have hlenX21 : (leBytes64 rb0.x21).length = 8 := leBytes64_len_pc _
  have hA4 : ∀ (rb1 : MachineRegs),
      rb1.x20 = BitVec.zeroExtend 64 lkRet → rb1.x21 = Arm64.Obj.pageOf (pl.symAddr "__stdout_FILE") →
      rb1.x29 = rb0.sp - 48#64 → rb1.sp = rb0.sp - 48#64 →
      CalleeSavedPreserved { rb0 with x19 := rb1.x19, x20 := rb1.x20, x21 := rb1.x21, x29 := rb1.x29, sp := rb1.sp } rb1 →
      Reaches onExit (pl.atomAddr putsAtom.id + 164#64)
        (CodeAtomLoaded putsAtom pl ∗ ctxOv ∗ ctxUlk ∗ regsOwn rb1 ∗
         ptsTo (rb0.sp - 48#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
         ptsTo (rb0.sp - 48#64 + 16#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
         ptsTo (rb0.sp - 48#64 + 32#64) .full (leBytes64 rb0.x21) ∗
         ptsToUninit (rb0.sp - 48#64 + 40#64) 8 ∗
         StackBelow (rb0.sp - 48#64) (cap - 48) ∗
         ptsTo (pl.symAddr "__stdout_FILE" + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗
         ptsTo (pl.symAddr "__stdout_FILE" + 0x90#64) dqLbf (leBytes32 lbf) ∗ M2)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp cap ∗
          ⌜rb'.x0 = BitVec.zeroExtend 64 (ovRet.sshiftRight 31)⌝ ∗ Q) := by
    intro rb1 h20 h21 h29 hsp1 hcs1
    have hrb1 : rb1 = { rb1 with x20 := BitVec.zeroExtend 64 lkRet,
                                 x21 := Arm64.Obj.pageOf (pl.symAddr "__stdout_FILE"),
                                 x29 := rb0.sp - 48#64, sp := rb0.sp - 48#64 } := by
      cases rb1; dsimp only at h20 h21 h29 hsp1; subst h20 h21 h29 hsp1; rfl
    rw [hrb1]
    sym_steps
    rw [add_pageOf_lo12Of_pc]
    sym_call hOv
    refine Reaches.mono_pre (P' := ⌜BitVec.truncate 32 rb_ret.x0 = ovRet⌝ ∗ _) (by sep_perm)
      (Reaches.pure_left fun hov => ?_)
    sym_steps
    rw [hov]
    simp only [show (BitfieldOp.SBFM == BitfieldOp.UBFM) = false by decide,
      show (BitfieldOp.SBFM == BitfieldOp.SBFM) = true by decide,
      Bool.false_eq_true, ↓reduceIte, trunc32_zext64_32_pc]
    by_cases hlk0 : lkRet = 0#32
    · subst hlk0
      rw [ite_eq_right_of_eq_false (h := eq_false (by decide))] at hUlk
      sym_steps
      rw [mov_w_zext32_pc]
      refine Reaches.mono_pre (P' := Q ∗ _)
        (Entails.trans (by sep_perm) (sepConj_mono hUlk Entails.rfl)) ?_
      sym_stack_free
      sym_ret
    · rw [ite_eq_left_of_eq_true (h := eq_true hlk0)] at hUlk
      sym_branch
      · sym_steps
        rw [add_pageOf_lo12Of_pc]
        sym_call hUlk
        sym_steps
        rw [mov_w_zext32_pc]
        sym_stack_free
        sym_ret
      · exfalso; simp [hlk0] at hbr
  sym_steps
  rw [add_pageOf_lo12Of_pc]
  sym_steps
  rw [show BitVec.truncate 32 10#64 = 10#32 by decide]
  by_cases hl : lbf = 10#32
  · have hleq : (lbf == 10#32) = true := beq_iff_eq.2 hl
    sym_branch
    refine Reaches.mono_pre (by sep_cancel) (hA4 _ ?_ ?_ ?_ ?_ ?_)
    · rfl
    · rfl
    · rfl
    · rfl
    · exact { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x29_eq := rfl, sp_eq := rfl,
              x22_eq := rfl, x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl,
              d8_eq := hcs.d8_eq.trans hcsLk.d8_eq, d9_eq := hcs.d9_eq.trans hcsLk.d9_eq,
              d10_eq := hcs.d10_eq.trans hcsLk.d10_eq, d11_eq := hcs.d11_eq.trans hcsLk.d11_eq,
              d12_eq := hcs.d12_eq.trans hcsLk.d12_eq, d13_eq := hcs.d13_eq.trans hcsLk.d13_eq,
              d14_eq := hcs.d14_eq.trans hcsLk.d14_eq, d15_eq := hcs.d15_eq.trans hcsLk.d15_eq }
  · have hneL : (lbf == 10#32) = false := beq_false_of_ne hl
    sym_branch
    sym_step; sym_step
    have hw : wpos = wend := hcond.resolve_right hl
    have hweq : (wpos == wend) = true := beq_iff_eq.2 hw
    sym_branch
    refine Reaches.mono_pre (by sep_cancel) (hA4 _ ?_ ?_ ?_ ?_ ?_)
    · rfl
    · rfl
    · rfl
    · rfl
    · exact { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x29_eq := rfl, sp_eq := rfl,
              x22_eq := rfl, x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl,
              d8_eq := hcs.d8_eq.trans hcsLk.d8_eq, d9_eq := hcs.d9_eq.trans hcsLk.d9_eq,
              d10_eq := hcs.d10_eq.trans hcsLk.d10_eq, d11_eq := hcs.d11_eq.trans hcsLk.d11_eq,
              d12_eq := hcs.d12_eq.trans hcsLk.d12_eq, d13_eq := hcs.d13_eq.trans hcsLk.d13_eq,
              d14_eq := hcs.d14_eq.trans hcsLk.d14_eq, d15_eq := hcs.d15_eq.trans hcsLk.d15_eq }

/-! ## 5. Public Interface -/

public section

/-- Persistent code context for `locking_putc`, `fputc`, and `puts`. -/
@[expose] def stdioPutcCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded locking_putcAtom pl ∗
  CodeAtomLoaded fputcAtom pl ∗
  CodeAtomLoaded putsAtom pl

instance instSepPersistentStdioPutcCodeCtx (pl : LinkPlacement) :
    SepPersistent (stdioPutcCodeCtx pl) := by
  unfold stdioPutcCodeCtx; infer_instance

/-- Placement conditions for `locking_putc`, `fputc`, and `puts`. -/
@[expose] def StdioPutcPlacement (pl : LinkPlacement) : Prop :=
  pl.symAddr "fputc" = pl.atomAddr fputcAtom.id ∧
  pl.symAddr "puts" = pl.atomAddr putsAtom.id ∧
  pl.veneerAt locking_putcAtom.id 180 = none ∧
  pl.veneerAt fputcAtom.id 44 = none ∧
  pl.veneerAt fputcAtom.id 100 = none ∧
  pl.veneerAt putsAtom.id 44 = none ∧
  pl.veneerAt putsAtom.id 132 = none ∧
  pl.veneerAt putsAtom.id 152 = none ∧
  pl.veneerAt putsAtom.id 172 = none ∧
  pl.veneerAt putsAtom.id 188 = none

/-- Existential interface bundle for `locking_putc`, `fputc`, and `puts`. -/
structure StdioPutcIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  Ctx : SepProp
  [isPers : SepPersistent Ctx]
  fputc_unlocked_fast_ok : ∀ f wend wpos lock lbf oldB dqLock dqLbf,
    AbiCallOk onExit (pl.symAddr "fputc") Ctx
      (fputcUnlockedFastSpec f wend wpos lock lbf oldB dqLock dqLbf)
  fputc_unlocked_slow_ok : ∀ {ctxOv : SepProp} [SepPersistent ctxOv]
      (f wend wpos : BitVec 64) (lock lbf : BitVec 32) (dqLock dqLbf : Dfrac)
      (ovStk : Nat) (P : SepProp) (Q : BitVec 8 → MachineRegs → SepProp),
    (∀ (c8 : BitVec 8), AbiCallOk onExit (pl.symAddr "__overflow") ctxOv
      { stackNeed := ovStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = BitVec.zeroExtend 64 c8⌝ ∗
          ptsTo (f + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗
          ptsTo (f + 0x8c#64) dqLock (leBytes32 lock) ∗
          ptsTo (f + 0x90#64) dqLbf (leBytes32 lbf) ∗ P,
        post := fun _ rb' => Q c8 rb' }) →
    AbiCallOk onExit (pl.symAddr "fputc") (Ctx ∗ ctxOv)
      (fputcUnlockedSlowSpec f wend wpos lock lbf dqLock dqLbf ovStk P Q)
  fputc_locking_fast_ok : ∀ f wend wpos lbf oldB dqLbf,
    AbiCallOk onExit (pl.symAddr "fputc") Ctx
      (lockingPutcFastSpec f wend wpos lbf oldB dqLbf)
  fputc_locking_slow_ok : ∀ {ctxOv : SepProp} [SepPersistent ctxOv]
      (f wend wpos : BitVec 64) (lbf : BitVec 32) (dqLbf : Dfrac)
      (ovStk : Nat) (ovRet : BitVec 32) (P Q : SepProp),
    (∀ (c8 : BitVec 8), AbiCallOk onExit (pl.symAddr "__overflow") ctxOv
      { stackNeed := ovStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = BitVec.zeroExtend 64 c8⌝ ∗
          ptsTo (f + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗
          ptsTo (f + 0x90#64) dqLbf (leBytes32 lbf) ∗ P,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = ovRet⌝ ∗ Q }) →
    AbiCallOk onExit (pl.symAddr "fputc") (Ctx ∗ ctxOv)
      (lockingPutcSlowSpec f wend wpos lbf dqLbf ovStk ovRet P Q)
  puts_unlocked_fast_ok : ∀ {ctxFp : SepProp} [SepPersistent ctxFp]
      (wend wpos : BitVec 64) (lock lbf : BitVec 32) (oldB : BitVec 8)
      (dqLock dqLbf : Dfrac) (fputsStk : Nat) (fpRet : BitVec 32) (P Q : SepProp),
    0 ≤ fpRet.toInt →
    (∀ s, AbiCallOk onExit (pl.symAddr "fputs") ctxFp
      { stackNeed := fputsStk,
        pre := fun rb => ⌜rb.x0 = s ∧ rb.x1 = pl.symAddr "__stdout_FILE"⌝ ∗ P,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = fpRet⌝ ∗
          ptsTo (pl.symAddr "__stdout_FILE" + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗
          ptsTo (pl.symAddr "__stdout_FILE" + 0x90#64) dqLbf (leBytes32 lbf) ∗
          ptsTo wpos .full [oldB] ∗ Q }) →
    AbiCallOk onExit (pl.symAddr "puts") (Ctx ∗ ctxFp)
      (putsUnlockedFastSpec (pl.symAddr "__stdout_FILE") wend wpos lock lbf dqLock dqLbf fputsStk P Q)
  puts_unlocked_overflow_ok : ∀ {ctxFp ctxOv : SepProp} [SepPersistent ctxFp] [SepPersistent ctxOv]
      (wend wpos : BitVec 64) (lock lbf ovRet : BitVec 32) (dqLock dqLbf : Dfrac)
      (fputsStk ovStk : Nat) (fpRet : BitVec 32) (P M Q : SepProp),
    0 ≤ fpRet.toInt →
    (∀ s, AbiCallOk onExit (pl.symAddr "fputs") ctxFp
      { stackNeed := fputsStk,
        pre := fun rb => ⌜rb.x0 = s ∧ rb.x1 = pl.symAddr "__stdout_FILE"⌝ ∗ P,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = fpRet⌝ ∗
          ptsTo (pl.symAddr "__stdout_FILE" + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗
          ptsTo (pl.symAddr "__stdout_FILE" + 0x90#64) dqLbf (leBytes32 lbf) ∗ M }) →
    AbiCallOk onExit (pl.symAddr "__overflow") ctxOv
      { stackNeed := ovStk,
        pre := fun rb => ⌜rb.x0 = pl.symAddr "__stdout_FILE" ∧ rb.x1 = 10#64⌝ ∗
          ptsTo (pl.symAddr "__stdout_FILE" + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗
          ptsTo (pl.symAddr "__stdout_FILE" + 0x90#64) dqLbf (leBytes32 lbf) ∗ M,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = ovRet⌝ ∗ Q } →
    AbiCallOk onExit (pl.symAddr "puts") (Ctx ∗ ctxFp ∗ ctxOv)
      (putsUnlockedOverflowSpec (pl.symAddr "__stdout_FILE") wend wpos lock lbf ovRet dqLock fputsStk ovStk P Q)
  puts_locked_overflow_ok : ∀ {ctxLk ctxFp ctxOv ctxUlk : SepProp}
      [SepPersistent ctxLk] [SepPersistent ctxFp] [SepPersistent ctxOv] [SepPersistent ctxUlk]
      (wend wpos : BitVec 64) (lock lbf ovRet lkRet fpRet : BitVec 32) (dqLbf : Dfrac)
      (lkStk fputsStk ovStk ulkStk : Nat) (P M1 M2 M3 Q : SepProp),
    0 ≤ fpRet.toInt →
    AbiCallOk onExit (pl.symAddr "__lockfile") ctxLk
      { stackNeed := lkStk,
        pre := fun rb => ⌜rb.x0 = pl.symAddr "__stdout_FILE"⌝ ∗
          ptsTo (pl.symAddr "__stdout_FILE" + 0x8c#64) .full (leBytes32 lock) ∗ P,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = lkRet⌝ ∗ M1 } →
    (∀ s, AbiCallOk onExit (pl.symAddr "fputs") ctxFp
      { stackNeed := fputsStk,
        pre := fun rb => ⌜rb.x0 = s ∧ rb.x1 = pl.symAddr "__stdout_FILE"⌝ ∗ M1,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = fpRet⌝ ∗
          ptsTo (pl.symAddr "__stdout_FILE" + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗
          ptsTo (pl.symAddr "__stdout_FILE" + 0x90#64) dqLbf (leBytes32 lbf) ∗ M2 }) →
    AbiCallOk onExit (pl.symAddr "__overflow") ctxOv
      { stackNeed := ovStk,
        pre := fun rb => ⌜rb.x0 = pl.symAddr "__stdout_FILE" ∧ rb.x1 = 10#64⌝ ∗
          ptsTo (pl.symAddr "__stdout_FILE" + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗
          ptsTo (pl.symAddr "__stdout_FILE" + 0x90#64) dqLbf (leBytes32 lbf) ∗ M2,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = ovRet⌝ ∗ M3 } →
    (if lkRet ≠ 0#32 then
        AbiCallOk onExit (pl.symAddr "__unlockfile") ctxUlk
          { stackNeed := ulkStk, pre := fun rb => ⌜rb.x0 = pl.symAddr "__stdout_FILE"⌝ ∗ M3, post := fun _ _ => Q }
      else (M3 ⊢ Q)) →
    AbiCallOk onExit (pl.symAddr "puts") (Ctx ∗ ctxLk ∗ ctxFp ∗ ctxOv ∗ ctxUlk)
      (putsLockedOverflowSpec (pl.symAddr "__stdout_FILE") wend wpos lock lbf ovRet lkStk fputsStk ovStk ulkStk P Q)

attribute [instance] StdioPutcIface.isPers

/-- Build `StdioPutcIface` from `StdioPutcPlacement`. -/
def mkStdioPutcIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hPl : StdioPutcPlacement pl) : StdioPutcIface onExit pl where
  Ctx := stdioPutcCodeCtx pl
  fputc_unlocked_fast_ok f wend wpos lock lbf oldB dqLock dqLbf := by
    obtain ⟨hFp, _⟩ := hPl; rw [hFp]
    exact (fputc_unlocked_fast_atom_ok onExit pl f wend wpos lock lbf oldB dqLock dqLbf).mono_ctx
      (by unfold stdioPutcCodeCtx; sep_cancel)
  fputc_unlocked_slow_ok f wend wpos lock lbf dqLock dqLbf ovStk P Q hOv := by
    obtain ⟨hFp, _, _, _, hvFpOv, _⟩ := hPl; rw [hFp]
    exact (fputc_unlocked_slow_atom_ok onExit pl f wend wpos lock lbf dqLock dqLbf ovStk P Q hvFpOv hOv).mono_ctx
      (by unfold stdioPutcCodeCtx; sep_cancel)
  fputc_locking_fast_ok f wend wpos lbf oldB dqLbf := by
    obtain ⟨hFp, _, _, hvFpLp, _⟩ := hPl; rw [hFp]
    have hLp := locking_putc_fast_atom_ok onExit pl f wend wpos lbf oldB dqLbf
    let Pf : BitVec 64 → SepProp := fun x0 =>
      ⌜wpos ≠ wend ∧ BitVec.zeroExtend 32 (BitVec.truncate 8 x0) ≠ lbf ∧
        (f + 0x8c#64).toNat % 4 = 0 ∧ (f + 0x8c#64).toNat + 4 ≤ 2 ^ 64⌝ ∗
      ptsTo (f + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗
      ptsTo (f + 0x90#64) dqLbf (leBytes32 lbf) ∗ ptsTo wpos .full [oldB]
    let Qf : BitVec 64 → MachineRegs → SepProp := fun x0 rb' =>
      ⌜rb'.x0 = BitVec.zeroExtend 64 (BitVec.truncate 8 x0)⌝ ∗
      ptsTo (f + 0x20#64) .full (leBytes64 wend ++ leBytes64 (wpos + 1#64)) ∗
      ptsTo (f + 0x8c#64) .full (leBytes32 0#32) ∗
      ptsTo (f + 0x90#64) dqLbf (leBytes32 lbf) ∗ ptsTo wpos .full [BitVec.truncate 8 x0]
    have hLp' : AbiCallOk onExit (pl.atomAddr locking_putcAtom.id) (CodeAtomLoaded locking_putcAtom pl)
        { stackNeed := 48,
          pre := fun rb => ⌜rb.x1 = f⌝ ∗ ptsTo (f + 0x8c#64) .full (leBytes32 0#32) ∗ Pf rb.x0,
          post := fun rb0 rb' => Qf rb0.x0 rb' } := by
      intro rb0 cap hsp hcap
      refine Reaches.mono_pre ?_ (hLp rb0 cap hsp hcap)
      dsimp only [Pf, Qf, lockingPutcFastSpec]
      refine Entails.trans (by sep_perm : _ ⊢ ⌜rb0.x1 = f⌝ ∗ ⌜wpos ≠ wend ∧ BitVec.zeroExtend 32 (BitVec.truncate 8 rb0.x0) ≠ lbf ∧ (f + 0x8c#64).toNat % 4 = 0 ∧ (f + 0x8c#64).toNat + 4 ≤ 2 ^ 64⌝ ∗ _) ?_
      refine pure_sepConj_elim_left fun hx1 => pure_sepConj_elim_left fun hrest => ?_
      exact Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
        (Entails.trans (sepConj_mono (pure_intro (And.intro hx1 hrest)) Entails.rfl) (by sep_perm))
    have hComb := (fputc_locking_atom_ok onExit pl f 48 Pf Qf hvFpLp hLp').mono_ctx
      (ctx' := stdioPutcCodeCtx pl) (by unfold stdioPutcCodeCtx; sep_cancel)
    intro rb0 cap hsp hcap
    refine Reaches.mono_pre ?_ (hComb rb0 cap hsp hcap)
    dsimp only [fputcLockingSpec, Pf, Qf, lockingPutcFastSpec]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜rb0.x1 = f ∧ wpos ≠ wend ∧ BitVec.zeroExtend 32 (BitVec.truncate 8 rb0.x0) ≠ lbf ∧ (f + 0x8c#64).toNat % 4 = 0 ∧ (f + 0x8c#64).toNat + 4 ≤ 2 ^ 64⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun ⟨hx1, hrest⟩ => ?_
    exact Entails.trans (by sep_perm : _ ⊢ emp ∗ emp ∗ _)
      (Entails.trans (sepConj_mono (pure_intro hx1) (sepConj_mono (pure_intro hrest) Entails.rfl)) (by sep_perm))
  fputc_locking_slow_ok {ctxOv} [_] f wend wpos lbf dqLbf ovStk ovRet P Q hOv := by
    obtain ⟨hFp, _, hvLp, hvFpLp, _⟩ := hPl; rw [hFp]
    have hLp := locking_putc_slow_atom_ok onExit pl f wend wpos lbf dqLbf ovStk ovRet P Q hvLp hOv
    let Ps : BitVec 64 → SepProp := fun x0 =>
      ⌜(wpos = wend ∨ BitVec.zeroExtend 32 (BitVec.truncate 8 x0) = lbf) ∧
        (f + 0x8c#64).toNat % 4 = 0 ∧ (f + 0x8c#64).toNat + 4 ≤ 2 ^ 64⌝ ∗
      ptsTo (f + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗
      ptsTo (f + 0x90#64) dqLbf (leBytes32 lbf) ∗ P
    let Qs : BitVec 64 → MachineRegs → SepProp := fun _ rb' =>
      ⌜rb'.x0 = BitVec.zeroExtend 64 ovRet⌝ ∗
      ptsTo (f + 0x8c#64) .full (leBytes32 0#32) ∗ Q
    have hLp' : AbiCallOk onExit (pl.atomAddr locking_putcAtom.id) (CodeAtomLoaded locking_putcAtom pl ∗ ctxOv)
        { stackNeed := 48 + ovStk,
          pre := fun rb => ⌜rb.x1 = f⌝ ∗ ptsTo (f + 0x8c#64) .full (leBytes32 0#32) ∗ Ps rb.x0,
          post := fun rb0 rb' => Qs rb0.x0 rb' } := by
      intro rb0 cap hsp hcap
      refine Reaches.mono_pre ?_ (hLp rb0 cap hsp hcap)
      dsimp only [Ps, Qs, lockingPutcSlowSpec]
      refine Entails.trans (by sep_perm : _ ⊢ ⌜rb0.x1 = f⌝ ∗ ⌜(wpos = wend ∨ BitVec.zeroExtend 32 (BitVec.truncate 8 rb0.x0) = lbf) ∧ (f + 0x8c#64).toNat % 4 = 0 ∧ (f + 0x8c#64).toNat + 4 ≤ 2 ^ 64⌝ ∗ _) ?_
      refine pure_sepConj_elim_left fun hx1 => pure_sepConj_elim_left fun hrest => ?_
      exact Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
        (Entails.trans (sepConj_mono (pure_intro (And.intro hx1 hrest)) Entails.rfl) (by sep_perm))
    have hComb := (fputc_locking_atom_ok onExit pl f (48 + ovStk) Ps Qs hvFpLp hLp').mono_ctx
      (ctx' := stdioPutcCodeCtx pl ∗ ctxOv) (by unfold stdioPutcCodeCtx; sep_cancel)
    intro rb0 cap hsp hcap
    refine Reaches.mono_pre ?_ (hComb rb0 cap hsp hcap)
    dsimp only [fputcLockingSpec, Ps, Qs, lockingPutcSlowSpec]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜rb0.x1 = f ∧ (wpos = wend ∨ BitVec.zeroExtend 32 (BitVec.truncate 8 rb0.x0) = lbf) ∧ (f + 0x8c#64).toNat % 4 = 0 ∧ (f + 0x8c#64).toNat + 4 ≤ 2 ^ 64⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun ⟨hx1, hrest⟩ => ?_
    exact Entails.trans (by sep_perm : _ ⊢ emp ∗ emp ∗ _)
      (Entails.trans (sepConj_mono (pure_intro hx1) (sepConj_mono (pure_intro hrest) Entails.rfl)) (by sep_perm))
  puts_unlocked_fast_ok wend wpos lock lbf oldB dqLock dqLbf fputsStk fpRet P Q hNn hFp := by
    obtain ⟨_, hPuts, _, _, _, hvP1, _⟩ := hPl; rw [hPuts]
    exact (puts_unlocked_fast_atom_ok onExit pl wend wpos lock lbf oldB dqLock dqLbf fputsStk fpRet P Q hNn hvP1 hFp).mono_ctx
      (by unfold stdioPutcCodeCtx; sep_cancel)
  puts_unlocked_overflow_ok wend wpos lock lbf ovRet dqLock dqLbf fputsStk ovStk fpRet P M Q hNn hFp hOv := by
    obtain ⟨_, hPuts, _, _, _, hvP1, _, _, hvP4, _⟩ := hPl; rw [hPuts]
    exact (puts_unlocked_overflow_atom_ok onExit pl wend wpos lock lbf ovRet dqLock dqLbf fputsStk ovStk fpRet P M Q hNn hvP1 hvP4 hFp hOv).mono_ctx
      (by unfold stdioPutcCodeCtx; sep_cancel)
  puts_locked_overflow_ok wend wpos lock lbf ovRet lkRet fpRet dqLbf lkStk fputsStk ovStk ulkStk P M1 M2 M3 Q hNn hLk hFp hOv hUlk := by
    obtain ⟨_, hPuts, _, _, _, _, hvP2, hvP3, hvP4, hvP5⟩ := hPl; rw [hPuts]
    exact (puts_locked_overflow_atom_ok onExit pl wend wpos lock lbf ovRet lkRet fpRet dqLbf lkStk fputsStk ovStk ulkStk P M1 M2 M3 Q hNn hvP2 hvP3 hvP4 hvP5 hLk hFp hOv hUlk).mono_ctx
      (by unfold stdioPutcCodeCtx; sep_cancel)

theorem mkStdioPutcIface_ctx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hPl : StdioPutcPlacement pl) :
    (mkStdioPutcIface onExit pl hPl).Ctx = stdioPutcCodeCtx pl := by rfl

@[fn_spec "fputc"]
theorem fputc_unlocked_fast_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (f wend wpos : BitVec 64) (lock lbf : BitVec 32) (oldB : BitVec 8) (dqLock dqLbf : Dfrac)
    (hsym : pl.symAddr "fputc" = pl.atomAddr fputcAtom.id) :
    AbiCallOk onExit (pl.symAddr "fputc")
      (CodeAtomLoaded fputcAtom pl)
      (fputcUnlockedFastSpec f wend wpos lock lbf oldB dqLock dqLbf) := by
  rw [hsym]; exact fputc_unlocked_fast_atom_ok onExit pl f wend wpos lock lbf oldB dqLock dqLbf

@[fn_spec "fputc"]
theorem fputc_unlocked_slow_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxOv : SepProp} [SepPersistent ctxOv]
    (f wend wpos : BitVec 64) (lock lbf : BitVec 32) (dqLock dqLbf : Dfrac)
    (ovStk : Nat) (P : SepProp) (Q : BitVec 8 → MachineRegs → SepProp)
    (hsym : pl.symAddr "fputc" = pl.atomAddr fputcAtom.id)
    (hvFpOv : pl.veneerAt fputcAtom.id 100 = none)
    (hOv : ∀ (c8 : BitVec 8), AbiCallOk onExit (pl.symAddr "__overflow") ctxOv
      { stackNeed := ovStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = BitVec.zeroExtend 64 c8⌝ ∗
          ptsTo (f + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗
          ptsTo (f + 0x8c#64) dqLock (leBytes32 lock) ∗
          ptsTo (f + 0x90#64) dqLbf (leBytes32 lbf) ∗ P,
        post := fun _ rb' => Q c8 rb' }) :
    AbiCallOk onExit (pl.symAddr "fputc")
      (CodeAtomLoaded fputcAtom pl ∗ ctxOv)
      (fputcUnlockedSlowSpec f wend wpos lock lbf dqLock dqLbf ovStk P Q) := by
  rw [hsym]
  exact fputc_unlocked_slow_atom_ok onExit pl f wend wpos lock lbf dqLock dqLbf ovStk P Q hvFpOv hOv

@[fn_spec "puts"]
theorem puts_unlocked_fast_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxFp : SepProp} [SepPersistent ctxFp]
    (wend wpos : BitVec 64) (lock lbf : BitVec 32) (oldB : BitVec 8)
    (dqLock dqLbf : Dfrac) (fputsStk : Nat) (fpRet : BitVec 32) (P Q : SepProp)
    (hNn : 0 ≤ fpRet.toInt)
    (hsym : pl.symAddr "puts" = pl.atomAddr putsAtom.id)
    (hvP1 : pl.veneerAt putsAtom.id 44 = none)
    (hFp : ∀ s, AbiCallOk onExit (pl.symAddr "fputs") ctxFp
      { stackNeed := fputsStk,
        pre := fun rb => ⌜rb.x0 = s ∧ rb.x1 = pl.symAddr "__stdout_FILE"⌝ ∗ P,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = fpRet⌝ ∗
          ptsTo (pl.symAddr "__stdout_FILE" + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗
          ptsTo (pl.symAddr "__stdout_FILE" + 0x90#64) dqLbf (leBytes32 lbf) ∗
          ptsTo wpos .full [oldB] ∗ Q }) :
    AbiCallOk onExit (pl.symAddr "puts")
      (CodeAtomLoaded putsAtom pl ∗ ctxFp)
      (putsUnlockedFastSpec (pl.symAddr "__stdout_FILE") wend wpos lock lbf dqLock dqLbf fputsStk P Q) := by
  rw [hsym]
  exact puts_unlocked_fast_atom_ok onExit pl wend wpos lock lbf oldB dqLock dqLbf fputsStk fpRet P Q hNn hvP1 hFp

@[fn_spec "puts"]
theorem puts_unlocked_overflow_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxFp ctxOv : SepProp} [SepPersistent ctxFp] [SepPersistent ctxOv]
    (wend wpos : BitVec 64) (lock lbf ovRet : BitVec 32) (dqLock dqLbf : Dfrac)
    (fputsStk ovStk : Nat) (fpRet : BitVec 32) (P M Q : SepProp)
    (hNn : 0 ≤ fpRet.toInt)
    (hsym : pl.symAddr "puts" = pl.atomAddr putsAtom.id)
    (hvP1 : pl.veneerAt putsAtom.id 44 = none)
    (hvP4 : pl.veneerAt putsAtom.id 172 = none)
    (hFp : ∀ s, AbiCallOk onExit (pl.symAddr "fputs") ctxFp
      { stackNeed := fputsStk,
        pre := fun rb => ⌜rb.x0 = s ∧ rb.x1 = pl.symAddr "__stdout_FILE"⌝ ∗ P,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = fpRet⌝ ∗
          ptsTo (pl.symAddr "__stdout_FILE" + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗
          ptsTo (pl.symAddr "__stdout_FILE" + 0x90#64) dqLbf (leBytes32 lbf) ∗ M })
    (hOv : AbiCallOk onExit (pl.symAddr "__overflow") ctxOv
      { stackNeed := ovStk,
        pre := fun rb => ⌜rb.x0 = pl.symAddr "__stdout_FILE" ∧ rb.x1 = 10#64⌝ ∗
          ptsTo (pl.symAddr "__stdout_FILE" + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗
          ptsTo (pl.symAddr "__stdout_FILE" + 0x90#64) dqLbf (leBytes32 lbf) ∗ M,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = ovRet⌝ ∗ Q }) :
    AbiCallOk onExit (pl.symAddr "puts")
      (CodeAtomLoaded putsAtom pl ∗ ctxFp ∗ ctxOv)
      (putsUnlockedOverflowSpec (pl.symAddr "__stdout_FILE") wend wpos lock lbf ovRet dqLock fputsStk ovStk P Q) := by
  rw [hsym]
  exact puts_unlocked_overflow_atom_ok onExit pl wend wpos lock lbf ovRet dqLock dqLbf fputsStk ovStk fpRet P M Q hNn hvP1 hvP4 hFp hOv

@[fn_spec "puts"]
theorem puts_locked_overflow_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxLk ctxFp ctxOv ctxUlk : SepProp}
    [SepPersistent ctxLk] [SepPersistent ctxFp] [SepPersistent ctxOv] [SepPersistent ctxUlk]
    (wend wpos : BitVec 64) (lock lbf ovRet lkRet fpRet : BitVec 32) (dqLbf : Dfrac)
    (lkStk fputsStk ovStk ulkStk : Nat) (P M1 M2 M3 Q : SepProp)
    (hNn : 0 ≤ fpRet.toInt)
    (hsym : pl.symAddr "puts" = pl.atomAddr putsAtom.id)
    (hvP2 : pl.veneerAt putsAtom.id 132 = none)
    (hvP3 : pl.veneerAt putsAtom.id 152 = none)
    (hvP4 : pl.veneerAt putsAtom.id 172 = none)
    (hvP5 : pl.veneerAt putsAtom.id 188 = none)
    (hLk : AbiCallOk onExit (pl.symAddr "__lockfile") ctxLk
      { stackNeed := lkStk,
        pre := fun rb => ⌜rb.x0 = pl.symAddr "__stdout_FILE"⌝ ∗
          ptsTo (pl.symAddr "__stdout_FILE" + 0x8c#64) .full (leBytes32 lock) ∗ P,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = lkRet⌝ ∗ M1 })
    (hFp : ∀ s, AbiCallOk onExit (pl.symAddr "fputs") ctxFp
      { stackNeed := fputsStk,
        pre := fun rb => ⌜rb.x0 = s ∧ rb.x1 = pl.symAddr "__stdout_FILE"⌝ ∗ M1,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = fpRet⌝ ∗
          ptsTo (pl.symAddr "__stdout_FILE" + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗
          ptsTo (pl.symAddr "__stdout_FILE" + 0x90#64) dqLbf (leBytes32 lbf) ∗ M2 })
    (hOv : AbiCallOk onExit (pl.symAddr "__overflow") ctxOv
      { stackNeed := ovStk,
        pre := fun rb => ⌜rb.x0 = pl.symAddr "__stdout_FILE" ∧ rb.x1 = 10#64⌝ ∗
          ptsTo (pl.symAddr "__stdout_FILE" + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗
          ptsTo (pl.symAddr "__stdout_FILE" + 0x90#64) dqLbf (leBytes32 lbf) ∗ M2,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = ovRet⌝ ∗ M3 })
    (hUlk : if lkRet ≠ 0#32 then
        AbiCallOk onExit (pl.symAddr "__unlockfile") ctxUlk
          { stackNeed := ulkStk, pre := fun rb => ⌜rb.x0 = pl.symAddr "__stdout_FILE"⌝ ∗ M3, post := fun _ _ => Q }
      else (M3 ⊢ Q)) :
    AbiCallOk onExit (pl.symAddr "puts")
      (CodeAtomLoaded putsAtom pl ∗ ctxLk ∗ ctxFp ∗ ctxOv ∗ ctxUlk)
      (putsLockedOverflowSpec (pl.symAddr "__stdout_FILE") wend wpos lock lbf ovRet lkStk fputsStk ovStk ulkStk P Q) := by
  rw [hsym]
  exact puts_locked_overflow_atom_ok onExit pl wend wpos lock lbf ovRet lkRet fpRet dqLbf lkStk fputsStk ovStk ulkStk P M1 M2 M3 Q hNn hvP2 hvP3 hvP4 hvP5 hLk hFp hOv hUlk

end

end VerifiedLibraries.MuslRust

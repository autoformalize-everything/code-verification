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
# Musl `FILE` Buffer Transitions & Unlocked Single-Byte Output

Machine-code correctness proofs for 5 musl 1.2.5 stdio core routines in
`VerifiedLibraries/MuslRust/Generated/MuslRustAtoms.lean`:
- `__toread` (31 insns, 32B stack): transitions a `FILE` into read mode, flushing
  pending write data via `f->write(f, 0, 0)` when `wpos ≠ wbase`
- `__uflow` (19 insns, 48B stack): calls `__toread` then `f->read(f, &c, 1)`
- `__overflow` (35 insns, 48B stack): calls `__towrite` when `wend = 0`, then either
  buffers `c` in place or flushes via `f->write(f, &c, 1)`
- `putc_unlocked` (`iO_putc_unlocked`, 16 insns) and `putchar_unlocked` (17 insns):
  fast-path buffered byte write and tail-jump to `__overflow`
-/

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure

namespace VerifiedLibraries.MuslRust

/-! ## 1. Pure Models & Public Specifications -/

public section

/-- Pure post-flush state and return value of `__toread(f)` given the `FILE` state `st1`
    immediately after any `f->write(f, 0, 0)` flush. -/
@[expose] def toreadPostState (st1 : MuslFileState) : MuslFileState × BitVec 64 :=
  if (st1.flags &&& muslF_NORD) ≠ 0#32 then
    ({ st1 with wend := 0#64, wpos := 0#64, wbase := 0#64,
                flags := st1.flags ||| muslF_ERR }, 0xffffffff#64)
  else
    let e := st1.buf + st1.bufSize
    let ret : BitVec 64 := if (st1.flags &&& muslF_EOF) ≠ 0#32 then 0xffffffffffffffff#64 else 0#64
    ({ st1 with wend := 0#64, wpos := 0#64, wbase := 0#64, rpos := e, rend := e }, ret)

/-- `AbiSpec` for `__toread(f) -> int` when no write flush is pending (`st.wpos = st.wbase`). -/
@[expose] def toreadNoFlushSpec (f : BitVec 64) (st : MuslFileState) : AbiSpec where
  stackNeed := 32
  pre rb :=
    ⌜rb.x0 = f ∧ st.wpos = st.wbase⌝ ∗
    muslFilePtsTo f .full st
  post _ rb' :=
    let st1 := { st with mode := (st.mode - 1#32) ||| st.mode }
    let res := toreadPostState st1
    ⌜rb'.x0 = res.2⌝ ∗
    muslFilePtsTo f .full res.1

/-- `AbiSpec` for `__toread(f) -> int` when write data is pending (`st.wpos ≠ st.wbase`),
    flushing via `f->write(f, 0, 0)`. -/
@[expose] def toreadFlushSpec (f : BitVec 64) (st st1 : MuslFileState) (flushStk : Nat)
    (P Q : SepProp) : AbiSpec where
  stackNeed := 32 + flushStk
  pre rb :=
    ⌜rb.x0 = f ∧ st.wpos ≠ st.wbase⌝ ∗
    muslFilePtsTo f .full st ∗ P
  post _ rb' :=
    let res := toreadPostState st1
    ⌜rb'.x0 = res.2⌝ ∗
    muslFilePtsTo f .full res.1 ∗ Q

/-- `AbiSpec` for `__uflow(f) -> int` when `__toread(f)` fails (`trRet ≠ 0`). -/
@[expose] def uflowToreadFailSpec (f : BitVec 64) (trStk : Nat) (P Q : SepProp) : AbiSpec where
  stackNeed := 48 + trStk
  pre rb := ⌜rb.x0 = f⌝ ∗ P
  post _ rb' := ⌜rb'.x0 = 0xffffffff#64⌝ ∗ Q

/-- `AbiSpec` for `__uflow(f) -> int` when `__toread(f)` succeeds (`= 0`), calling `f->read(f, &c, 1)`. -/
@[expose] def uflowReadSpec (f readFn rdRet : BitVec 64) (b : BitVec 8)
    (dqR : Dfrac) (trStk rdStk : Nat) (P Q : SepProp) : AbiSpec where
  stackNeed := 48 + max trStk rdStk
  pre rb := ⌜rb.x0 = f⌝ ∗ P
  post _ rb' :=
    ⌜rb'.x0 = if rdRet = 1#64 then BitVec.zeroExtend 64 b else 0xffffffff#64⌝ ∗
    ptsTo (f + 0x40#64) dqR (leBytes64 readFn) ∗ Q

/-- `AbiSpec` for `__overflow(f, c) -> int` on the fast buffered path (`wend ≠ 0`, `wpos ≠ wend`,
    `c ≠ lbf`), storing `(c &&& 0xff)` at `*wpos` and incrementing `wpos`. -/
@[expose] def overflowBufSpec (f wend wpos : BitVec 64) (lbf : BitVec 32)
    (oldB : BitVec 8) (dqLbf : Dfrac) : AbiSpec where
  stackNeed := 48
  pre rb :=
    let c8 : BitVec 8 := BitVec.truncate 8 rb.x1
    ⌜rb.x0 = f ∧ wend ≠ 0#64 ∧ wpos ≠ wend ∧ BitVec.zeroExtend 32 c8 ≠ lbf⌝ ∗
    ptsTo (f + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗
    ptsTo (f + 0x90#64) dqLbf (leBytes32 lbf) ∗
    ptsTo wpos .full [oldB]
  post rb0 rb' :=
    let c8 : BitVec 8 := BitVec.truncate 8 rb0.x1
    ⌜rb'.x0 = BitVec.zeroExtend 64 c8⌝ ∗
    ptsTo (f + 0x20#64) .full (leBytes64 wend ++ leBytes64 (wpos + 1#64)) ∗
    ptsTo (f + 0x90#64) dqLbf (leBytes32 lbf) ∗
    ptsTo wpos .full [c8]

/-- `AbiSpec` for `__overflow(f, c) -> int` on the flush path (`wend ≠ 0`, `wpos = wend ∨ c = lbf`),
    delegating to `f->write(f, &c, 1)`. -/
@[expose] def overflowFlushSpec (f wend wpos writeFn wRet : BitVec 64) (lbf : BitVec 32)
    (dqLbf dqW : Dfrac) (wStk : Nat) (P : SepProp) (Q : BitVec 8 → SepProp) : AbiSpec where
  stackNeed := 48 + wStk
  pre rb :=
    let c8 : BitVec 8 := BitVec.truncate 8 rb.x1
    ⌜rb.x0 = f ∧ wend ≠ 0#64 ∧ (wpos = wend ∨ BitVec.zeroExtend 32 c8 = lbf)⌝ ∗
    ptsTo (f + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗
    ptsTo (f + 0x48#64) dqW (leBytes64 writeFn) ∗
    ptsTo (f + 0x90#64) dqLbf (leBytes32 lbf) ∗ P
  post rb0 rb' :=
    let c8 : BitVec 8 := BitVec.truncate 8 rb0.x1
    ⌜rb'.x0 = if wRet = 1#64 then BitVec.zeroExtend 64 c8 else 0xffffffff#64⌝ ∗ Q c8

/-- `AbiSpec` for `__overflow(f, c) -> int` when `wend = 0` and `__towrite(f)` fails (`≠ 0`). -/
@[expose] def overflowTowriteFailSpec (f wpos : BitVec 64) (twStk : Nat) (P Q : SepProp) : AbiSpec where
  stackNeed := 48 + twStk
  pre rb :=
    ⌜rb.x0 = f⌝ ∗
    ptsTo (f + 0x20#64) .full (leBytes64 0#64 ++ leBytes64 wpos) ∗ P
  post _ rb' :=
    ⌜rb'.x0 = 0xffffffff#64⌝ ∗ Q

/-- `AbiSpec` for `__overflow(f, c) -> int` when `wend = 0`, `__towrite(f)` succeeds (`= 0`)
    producing `wend1`, `wpos1`, and the resulting byte is buffered (`wpos1 ≠ wend1 ∧ c ≠ lbf`). -/
@[expose] def overflowTowriteBufSpec (f wpos wend1 wpos1 : BitVec 64) (lbf : BitVec 32)
    (oldB : BitVec 8) (dqLbf : Dfrac) (twStk : Nat) (P Q : SepProp) : AbiSpec where
  stackNeed := 48 + twStk
  pre rb :=
    let c8 : BitVec 8 := BitVec.truncate 8 rb.x1
    ⌜rb.x0 = f ∧ wpos1 ≠ wend1 ∧ BitVec.zeroExtend 32 c8 ≠ lbf⌝ ∗
    ptsTo (f + 0x20#64) .full (leBytes64 0#64 ++ leBytes64 wpos) ∗
    ptsTo (f + 0x90#64) dqLbf (leBytes32 lbf) ∗
    ptsTo wpos1 .full [oldB] ∗ P
  post rb0 rb' :=
    let c8 : BitVec 8 := BitVec.truncate 8 rb0.x1
    ⌜rb'.x0 = BitVec.zeroExtend 64 c8⌝ ∗
    ptsTo (f + 0x20#64) .full (leBytes64 wend1 ++ leBytes64 (wpos1 + 1#64)) ∗
    ptsTo (f + 0x90#64) dqLbf (leBytes32 lbf) ∗
    ptsTo wpos1 .full [c8] ∗ Q

/-- `AbiSpec` for `__overflow(f, c) -> int` when `wend = 0`, `__towrite(f)` succeeds (`= 0`),
    and the resulting state hits the `f->write(f, &c, 1)` flush path (`wpos1 = wend1 ∨ c = lbf`). -/
@[expose] def overflowTowriteFlushSpec (f wpos wend1 wpos1 writeFn wRet : BitVec 64)
    (lbf : BitVec 32) (dqLbf dqW : Dfrac) (twStk wStk : Nat) (P : SepProp) (Q : BitVec 8 → SepProp) : AbiSpec where
  stackNeed := 48 + max twStk wStk
  pre rb :=
    let c8 : BitVec 8 := BitVec.truncate 8 rb.x1
    ⌜rb.x0 = f ∧ (wpos1 = wend1 ∨ BitVec.zeroExtend 32 c8 = lbf)⌝ ∗
    ptsTo (f + 0x20#64) .full (leBytes64 0#64 ++ leBytes64 wpos) ∗
    ptsTo (f + 0x48#64) dqW (leBytes64 writeFn) ∗
    ptsTo (f + 0x90#64) dqLbf (leBytes32 lbf) ∗ P
  post rb0 rb' :=
    let c8 : BitVec 8 := BitVec.truncate 8 rb0.x1
    ⌜rb'.x0 = if wRet = 1#64 then BitVec.zeroExtend 64 c8 else 0xffffffff#64⌝ ∗ Q c8

/-- `AbiSpec` for `putc_unlocked(c, f)` on the fast buffered path (`c ≠ lbf ∧ wpos ≠ wend`). -/
@[expose] def putcUnlockedFastSpec (f wend wpos : BitVec 64) (lbf : BitVec 32)
    (oldB : BitVec 8) (dqLbf : Dfrac) : AbiSpec where
  stackNeed := 0
  pre rb :=
    let c8 : BitVec 8 := BitVec.truncate 8 rb.x0
    ⌜rb.x1 = f ∧ wpos ≠ wend ∧ BitVec.zeroExtend 32 c8 ≠ lbf⌝ ∗
    ptsTo (f + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗
    ptsTo (f + 0x90#64) dqLbf (leBytes32 lbf) ∗
    ptsTo wpos .full [oldB]
  post rb0 rb' :=
    let c8 : BitVec 8 := BitVec.truncate 8 rb0.x0
    ⌜rb'.x0 = BitVec.zeroExtend 64 c8⌝ ∗
    ptsTo (f + 0x20#64) .full (leBytes64 wend ++ leBytes64 (wpos + 1#64)) ∗
    ptsTo (f + 0x90#64) dqLbf (leBytes32 lbf) ∗
    ptsTo wpos .full [c8]

/-- `AbiSpec` for `putc_unlocked(c, f)` on the slow path (`c = lbf ∨ wpos = wend`),
    tail-jumping to `__overflow(f, c &&& 0xff)`. -/
@[expose] def putcUnlockedSlowSpec (f wend wpos : BitVec 64) (lbf : BitVec 32)
    (dqLbf : Dfrac) (ovStk : Nat) (P : SepProp) (Q : BitVec 8 → MachineRegs → SepProp) : AbiSpec where
  stackNeed := ovStk
  pre rb :=
    let c8 : BitVec 8 := BitVec.truncate 8 rb.x0
    ⌜rb.x1 = f ∧ (wpos = wend ∨ BitVec.zeroExtend 32 c8 = lbf)⌝ ∗
    ptsTo (f + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗
    ptsTo (f + 0x90#64) dqLbf (leBytes32 lbf) ∗ P
  post rb0 rb' := Q (BitVec.truncate 8 rb0.x0) rb'

/-- `AbiSpec` for `putchar_unlocked(c)` on the fast buffered path (`c ≠ lbf ∧ wpos ≠ wend`). -/
@[expose] def putcharUnlockedFastSpec (stdoutAddr wend wpos : BitVec 64) (lbf : BitVec 32)
    (oldB : BitVec 8) (dqLbf : Dfrac) : AbiSpec where
  stackNeed := 0
  pre rb :=
    let c8 : BitVec 8 := BitVec.truncate 8 rb.x0
    ⌜wpos ≠ wend ∧ BitVec.zeroExtend 32 c8 ≠ lbf⌝ ∗
    ptsTo (stdoutAddr + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗
    ptsTo (stdoutAddr + 0x90#64) dqLbf (leBytes32 lbf) ∗
    ptsTo wpos .full [oldB]
  post rb0 rb' :=
    let c8 : BitVec 8 := BitVec.truncate 8 rb0.x0
    ⌜rb'.x0 = BitVec.zeroExtend 64 c8⌝ ∗
    ptsTo (stdoutAddr + 0x20#64) .full (leBytes64 wend ++ leBytes64 (wpos + 1#64)) ∗
    ptsTo (stdoutAddr + 0x90#64) dqLbf (leBytes32 lbf) ∗
    ptsTo wpos .full [c8]

/-- `AbiSpec` for `putchar_unlocked(c)` on the slow path (`c = lbf ∨ wpos = wend`),
    tail-jumping to `__overflow(__stdout_FILE, c &&& 0xff)`. -/
@[expose] def putcharUnlockedSlowSpec (stdoutAddr wend wpos : BitVec 64) (lbf : BitVec 32)
    (dqLbf : Dfrac) (ovStk : Nat) (P : SepProp) (Q : BitVec 8 → MachineRegs → SepProp) : AbiSpec where
  stackNeed := ovStk
  pre rb :=
    let c8 : BitVec 8 := BitVec.truncate 8 rb.x0
    ⌜wpos = wend ∨ BitVec.zeroExtend 32 c8 = lbf⌝ ∗
    ptsTo (stdoutAddr + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗
    ptsTo (stdoutAddr + 0x90#64) dqLbf (leBytes32 lbf) ∗ P
  post rb0 rb' := Q (BitVec.truncate 8 rb0.x0) rb'

end

/-! ## 2. Pure BitVec & Memory Helpers -/

private theorem leBytes32_len_buf (v : BitVec 32) : (leBytes32 v).length = 4 := by simp [leBytes32]
private theorem leBytes64_len_buf (v : BitVec 64) : (leBytes64 v).length = 8 := by simp [leBytes64]
private theorem leBytes64_pair_len_buf (a b : BitVec 64) : (leBytes64 a ++ leBytes64 b).length = 16 := by simp [leBytes64]

private theorem reaches_perm_tail_buf {onExit pc} {A B C : SepProp} {Q : BitVec 64 → SepProp} {rb : MachineRegs}
    (hr : Reaches onExit pc (A ∗ regsOwn rb ∗ C) Q) (h : B ⊢ C) :
    Reaches onExit pc (A ∗ regsOwn rb ∗ B) Q :=
  Reaches.mono_pre (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl h)) hr

private theorem bit2_iff_and_nord (flags : BitVec 32) :
    (BitVec.zeroExtend 64 flags).getLsbD 2 = decide ((flags &&& muslF_NORD) ≠ 0#32) := by
  unfold muslF_NORD
  by_cases h : flags.getLsbD 2 = true
  · have hne : flags &&& 0x04#32 ≠ 0#32 := by
      intro h0
      have := congrArg (fun v : BitVec 32 => v.getLsbD 2) h0
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, h, Bool.true_and] at this
      exact absurd this (by decide)
    simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth, show (2 : Nat) < 64 by decide, decide_true,
      Bool.true_and, h, decide_eq_true hne]
  · have hf : flags.getLsbD 2 = false := by cases hc : flags.getLsbD 2 <;> simp_all
    have heq : flags &&& 0x04#32 = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
      by_cases hi2 : i = 2
      · subst hi2; rw [hf]; rfl
      · have h0 : (0x04#32 : BitVec 32).getLsbD i = false := by
          have : ∀ j : Fin 32, j.val ≠ 2 → (0x04#32 : BitVec 32).getLsbD j.val = false := by decide
          exact this ⟨i, hi⟩ hi2
        rw [h0, Bool.and_false]
    simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth, show (2 : Nat) < 64 by decide, decide_true,
      Bool.true_and, hf, heq, ne_eq, not_true_eq_false, decide_false]

private theorem sbfx_bit4_eq_eof (flags : BitVec 32) :
    (BitVec.zeroExtend 64 flags >>> 4 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 1 - 1) |||
      (if (BitVec.zeroExtend 64 flags).getLsbD 4 = true then 0xffffffffffffffff#64 else 0#64) &&&
        ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 1 - 1)) =
      if (flags &&& muslF_EOF) ≠ 0#32 then 0xffffffffffffffff#64 else 0#64 := by
  unfold muslF_EOF
  have hb4 : (BitVec.zeroExtend 64 flags).getLsbD 4 = flags.getLsbD 4 := by
    simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth, show (4 : Nat) < 64 by decide, decide_true, Bool.true_and]
  rw [hb4]
  by_cases h : flags.getLsbD 4 = true
  · have hne : flags &&& 0x10#32 ≠ 0#32 := by
      intro h0
      have := congrArg (fun v : BitVec 32 => v.getLsbD 4) h0
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, h, Bool.true_and] at this
      exact absurd this (by decide)
    rw [ite_eq_left_of_eq_true (h := eq_true hne)]
    simp only [h, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_not,
      BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    by_cases hi0 : i = 0
    · subst hi0
      have hm1 : (BitVec.ofNat 64 (Nat.shiftLeft 1 1 - 1)).getLsbD 0 = true := by decide
      have hf1 : (0xffffffffffffffff#64 : BitVec 64).getLsbD 0 = true := by decide
      simp only [Nat.add_zero, show (4 : Nat) < 64 by decide, decide_true, Bool.true_and, h, hm1, hf1]; rfl
    · have hm0 : (BitVec.ofNat 64 (Nat.shiftLeft 1 1 - 1)).getLsbD i = false := by
        have : ∀ j : Fin 64, j.val ≠ 0 → (BitVec.ofNat 64 (Nat.shiftLeft 1 1 - 1)).getLsbD j.val = false := by decide
        exact this ⟨i, hi⟩ hi0
      have hf1 : (0xffffffffffffffff#64 : BitVec 64).getLsbD i = true := by
        have : ∀ j : Fin 64, (0xffffffffffffffff#64 : BitVec 64).getLsbD j.val = true := by decide
        exact this ⟨i, hi⟩
      rw [hm0, hf1]; simp
  · have hf : flags.getLsbD 4 = false := by cases hc : flags.getLsbD 4 <;> simp_all
    have heq : flags &&& 0x10#32 = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
      by_cases hi4 : i = 4
      · subst hi4; rw [hf]; rfl
      · have h0 : (0x10#32 : BitVec 32).getLsbD i = false := by
          have : ∀ j : Fin 32, j.val ≠ 4 → (0x10#32 : BitVec 32).getLsbD j.val = false := by decide
          exact this ⟨i, hi⟩ hi4
        rw [h0, Bool.and_false]
    simp only [hf, heq, ne_eq, not_true_eq_false, Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero,
      BitVec.zeroExtend, BitVec.getLsbD_setWidth, Bool.false_and, Bool.or_false]
    by_cases hi0 : i = 0
    · subst hi0
      simp only [Nat.add_zero, show (4 : Nat) < 64 by decide, decide_true, Bool.true_and, hf, Bool.false_and]
    · have hm0 : (BitVec.ofNat 64 (Nat.shiftLeft 1 1 - 1)).getLsbD i = false := by
        have : ∀ j : Fin 64, j.val ≠ 0 → (BitVec.ofNat 64 (Nat.shiftLeft 1 1 - 1)).getLsbD j.val = false := by decide
        exact this ⟨i, hi⟩ hi0
      rw [hm0, Bool.and_false]

private theorem trunc32_or_err (flags : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 flags ||| 137438953504#64) = flags ||| muslF_ERR := by
  unfold muslF_ERR
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi64 : i < 64 := by omega
  have hbit : (137438953504#64 : BitVec 64).getLsbD i = (0x20#32 : BitVec 32).getLsbD i := by
    have : ∀ j : Fin 32, (137438953504#64 : BitVec 64).getLsbD j.val = (0x20#32 : BitVec 32).getLsbD j.val := by decide
    exact this ⟨i, hi⟩
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
    hi, hi64, decide_true, Bool.true_and, hbit]

private theorem trunc32_mode_step (m : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (m - BitVec.truncate 32 1#64) ||| BitVec.zeroExtend 64 m) =
      (m - 1#32) ||| m := by
  have h1 : BitVec.truncate 32 1#64 = 1#32 := by decide
  rw [h1]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi64 : i < 64 := by omega
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
    hi, hi64, decide_true, Bool.true_and]

private theorem and_ff_eq_zext_trunc8 (v : BitVec 64) :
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

private theorem uxtb_mov_w_eq (v : BitVec 64) :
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

private theorem mov_w_zext8 (c8 : BitVec 8) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 c8)) =
      BitVec.zeroExtend 64 c8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.truncate, BitVec.zeroExtend, hi]

private theorem add_pageOf_lo12Of (x : BitVec 64) :
    Add.add (Arm64.Obj.pageOf x) (Arm64.Obj.lo12Of x) = x :=
  AtomSep.Pure.pageOf_add_lo12Of x

private theorem split_ptsTo_8_8 (a : BitVec 64) (x y : BitVec 64) :
    ptsTo a .full (leBytes64 x ++ leBytes64 y) ⊢
      ptsTo a .full (leBytes64 x) ∗ ptsTo (a + 8#64) .full (leBytes64 y) := by
  have h := ptsTo_append (addr := a) (dq := .full) (bs1 := leBytes64 x) (bs2 := leBytes64 y) (by simp [leBytes64])
  rw [h, leBytes64_len_buf]; exact Entails.rfl

private theorem merge_ptsTo_8_8 (a : BitVec 64) (x y : BitVec 64) :
    ptsTo a .full (leBytes64 x) ∗ ptsTo (a + 8#64) .full (leBytes64 y) ⊢
      ptsTo a .full (leBytes64 x ++ leBytes64 y) := by
  have h := ptsTo_append (addr := a) (dq := .full) (bs1 := leBytes64 x) (bs2 := leBytes64 y) (by simp [leBytes64])
  rw [h, leBytes64_len_buf]; exact Entails.rfl

private theorem split_ptsToUninit_32 (base : BitVec 64) :
    ptsToUninit base 32 ⊢
      ptsToUninit base 16 ∗ ptsToUninit (base + 16#64) 8 ∗ ptsToUninit (base + 24#64) 8 := by
  have h1 := ptsToUninit_split base 16 16 (by decide)
  have h2 := ptsToUninit_split (base + 16#64) 8 8 (by decide)
  have ha : base + 16#64 + BitVec.ofNat 64 8 = base + 24#64 := by bv_omega
  rw [ha] at h2
  rw [show (32 : Nat) = 16 + 16 from rfl, h1, show (16 : Nat) = 8 + 8 from rfl, h2]
  exact Entails.rfl

private theorem split_ptsToUninit_48 (base : BitVec 64) :
    ptsToUninit base 48 ⊢
      ptsToUninit base 16 ∗ ptsToUninit (base + 16#64) 8 ∗
      ptsToUninit (base + 24#64) 23 ∗ ptsToUninit (base + 47#64) 1 := by
  have h1 := ptsToUninit_split base 16 32 (by decide)
  have h2 := ptsToUninit_split (base + 16#64) 8 24 (by decide)
  have h3 := ptsToUninit_split (base + 24#64) 23 1 (by decide)
  have ha1 : base + 16#64 + BitVec.ofNat 64 8 = base + 24#64 := by bv_omega
  have ha2 : base + 24#64 + BitVec.ofNat 64 23 = base + 47#64 := by bv_omega
  rw [ha1] at h2; rw [ha2] at h3
  rw [show (48 : Nat) = 16 + 32 from rfl, h1,
      show (32 : Nat) = 8 + 24 from rfl, h2,
      show (24 : Nat) = 23 + 1 from rfl, h3]
  exact Entails.rfl

/-! ## 3. Machine-Code Proofs -/

private theorem toread_cont40_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb0 rb : MachineRegs) (cap : Nat) (st1 : MuslFileState) (Q : SepProp)
    (hsp : rb0.sp.toNat % 16 = 0) (hspb : 32 ≤ rb0.sp.toNat) (hcap32 : 32 ≤ cap)
    (hx19 : rb.x19 = rb0.x0) (hx29 : rb.x29 = rb0.sp - 32#64) (hsprb : rb.sp = rb0.sp - 32#64)
    (hcs : CalleeSavedPreserved { rb0 with x19 := rb.x19, x29 := rb.x29, sp := rb.sp } rb) :
    Reaches onExit (pl.atomAddr toreadAtom.id + 64#64)
      (CodeAtomLoaded toreadAtom pl ∗ regsOwn rb ∗
       (ptsTo (rb0.sp - 32#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (rb0.sp - 32#64 + 16#64) .full (leBytes64 rb0.x19) ∗
        ptsToUninit (rb0.sp - 32#64 + 24#64) 8 ∗
        StackBelow (rb0.sp - 32#64) (cap - 32) ∗
        muslFilePtsTo rb0.x0 .full st1 ∗ Q))
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp cap ∗
        ⌜rb'.x0 = (toreadPostState st1).2⌝ ∗ muslFilePtsTo rb0.x0 .full (toreadPostState st1).1 ∗ Q) := by
  have hrb : rb = { rb with x19 := rb0.x0, x29 := rb0.sp - 32#64, sp := rb0.sp - 32#64 } := by
    cases rb; simp_all
  rw [hrb]
  dsimp only [muslFilePtsTo]
  have hlenFl : (leBytes32 st1.flags).length = 4 := leBytes32_len_buf _
  have hlenWp : (leBytes64 st1.wend ++ leBytes64 st1.wpos).length = 16 := leBytes64_pair_len_buf _ _
  have hlenWb : (leBytes64 st1.wbase).length = 8 := leBytes64_len_buf _
  have hlenRp : (leBytes64 st1.rpos ++ leBytes64 st1.rend).length = 16 := leBytes64_pair_len_buf _ _
  have hlenBf : (leBytes64 st1.buf ++ leBytes64 st1.bufSize).length = 16 := leBytes64_pair_len_buf _ _
  have hlenX19 : (leBytes64 rb0.x19).length = 8 := leBytes64_len_buf _
  sym_steps
  by_cases hnord : (st1.flags &&& muslF_NORD) ≠ 0#32
  · have hb2 : (BitVec.zeroExtend 64 st1.flags).getLsbD 2 = true := by
      rw [bit2_iff_and_nord]; exact decide_eq_true hnord
    sym_branch
    sym_steps
    rw [trunc32_or_err]
    dsimp only [toreadPostState]
    rw [ite_eq_left_of_eq_true (h := eq_true hnord)]
    sym_stack_free
    sym_ret
  · have hb2 : (BitVec.zeroExtend 64 st1.flags).getLsbD 2 = false := by
      rw [bit2_iff_and_nord]; exact decide_eq_false hnord
    sym_branch
    sym_steps
    rw [sbfx_bit4_eq_eof]
    dsimp only [toreadPostState]
    rw [ite_eq_right (fun hc => absurd hc hnord)]
    sym_stack_free
    sym_ret

private theorem toread_noflush_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (f : BitVec 64) (st : MuslFileState) :
    AbiCallOk onExit (pl.atomAddr toreadAtom.id)
      (CodeAtomLoaded toreadAtom pl) (toreadNoFlushSpec f st) := by
  intro rb0 cap hsp hcap
  dsimp only [toreadNoFlushSpec] at hcap ⊢
  refine Reaches.mono_pre (P' := ⌜rb0.x0 = f ∧ st.wpos = st.wbase⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun ⟨hx0, hw⟩ => ?_)
  have hcap32 : 32 ≤ cap := hcap
  sym_stack_alloc 32
  rw [← hx0]
  dsimp only [muslFilePtsTo]
  have hlenMd : (leBytes32 st.mode).length = 4 := leBytes32_len_buf _
  have hlenWb : (leBytes64 st.wbase).length = 8 := leBytes64_len_buf _
  refine Reaches.mono_pre
    (P' := (ptsToUninit (rb0.sp - 32#64) 16 ∗ ptsToUninit (rb0.sp - 32#64 + 16#64) 8 ∗
            ptsToUninit (rb0.sp - 32#64 + 24#64) 8) ∗
           (ptsTo (rb0.x0 + 0x20#64) .full (leBytes64 st.wend) ∗
            ptsTo (rb0.x0 + 0x20#64 + 8#64) .full (leBytes64 st.wpos)) ∗ _)
    (Entails.trans (by sep_perm)
      (sepConj_mono (split_ptsToUninit_32 (rb0.sp - 32#64))
        (sepConj_mono (split_ptsTo_8_8 (rb0.x0 + 0x20#64) st.wend st.wpos) Entails.rfl))) ?_
  have h28 : rb0.x0 + 0x20#64 + 8#64 = rb0.x0 + 0x28#64 := by bv_omega
  rw [h28]
  have hlenWpos : (leBytes64 st.wpos).length = 8 := leBytes64_len_buf _
  sym_steps
  rw [trunc32_mode_step]
  have heqB : (st.wpos == st.wbase) = true := beq_iff_eq.2 hw
  sym_branch
  have hm := merge_ptsTo_8_8 (rb0.x0 + 0x20#64) st.wend st.wpos
  rw [h28] at hm
  refine Reaches.mono_pre
    (P' := ptsTo (rb0.x0 + 0x20#64) .full (leBytes64 st.wend ++ leBytes64 st.wpos) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono hm Entails.rfl)) ?_
  refine Reaches.conseq (by dsimp only [muslFilePtsTo]; sep_cancel)
    (fun pc' => by
      refine sepConj_mono Entails.rfl (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))
      dsimp only [muslFilePtsTo]; sep_cancel)
    (toread_cont40_ok onExit pl rb0 _ cap { st with mode := (st.mode - 1#32) ||| st.mode } emp
      hsp hsp_bound hcap32 ?_ ?_ ?_ ?_)
  · rfl
  · rfl
  · rfl
  · exact { x19_eq := rfl, x29_eq := rfl, sp_eq := rfl }

private theorem toread_flush_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxWrite : SepProp} [SepPersistent ctxWrite]
    (f : BitVec 64) (st st1 : MuslFileState) (flushStk : Nat) (P Q : SepProp)
    (hFlush : AbiCallOk onExit st.writeFn ctxWrite
      { stackNeed := flushStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = 0#64 ∧ rb.x2 = 0#64⌝ ∗
          muslFilePtsTo f .full { st with mode := (st.mode - 1#32) ||| st.mode } ∗ P,
        post := fun _ _ => muslFilePtsTo f .full st1 ∗ Q }) :
    AbiCallOk onExit (pl.atomAddr toreadAtom.id)
      (CodeAtomLoaded toreadAtom pl ∗ ctxWrite)
      (toreadFlushSpec f st st1 flushStk P Q) := by
  intro rb0 cap hsp hcap
  dsimp only [toreadFlushSpec] at hcap ⊢
  refine Reaches.mono_pre (P' := ⌜rb0.x0 = f ∧ st.wpos ≠ st.wbase⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun ⟨hx0, hne⟩ => ?_)
  have hcap32 : 32 ≤ cap := by omega
  sym_stack_alloc 32
  rw [← hx0] at hFlush ⊢
  dsimp only [muslFilePtsTo]
  have hlenMd : (leBytes32 st.mode).length = 4 := leBytes32_len_buf _
  have hlenWb : (leBytes64 st.wbase).length = 8 := leBytes64_len_buf _
  have hlenWf : (leBytes64 st.writeFn).length = 8 := leBytes64_len_buf _
  refine Reaches.mono_pre
    (P' := (ptsToUninit (rb0.sp - 32#64) 16 ∗ ptsToUninit (rb0.sp - 32#64 + 16#64) 8 ∗
            ptsToUninit (rb0.sp - 32#64 + 24#64) 8) ∗
           (ptsTo (rb0.x0 + 0x20#64) .full (leBytes64 st.wend) ∗
            ptsTo (rb0.x0 + 0x20#64 + 8#64) .full (leBytes64 st.wpos)) ∗ _)
    (Entails.trans (by sep_perm)
      (sepConj_mono (split_ptsToUninit_32 (rb0.sp - 32#64))
        (sepConj_mono (split_ptsTo_8_8 (rb0.x0 + 0x20#64) st.wend st.wpos) Entails.rfl))) ?_
  have h28 : rb0.x0 + 0x20#64 + 8#64 = rb0.x0 + 0x28#64 := by bv_omega
  rw [h28]
  have hlenWpos : (leBytes64 st.wpos).length = 8 := leBytes64_len_buf _
  sym_steps
  rw [trunc32_mode_step]
  have hneB : (st.wpos == st.wbase) = false := beq_false_of_ne hne
  sym_branch
  sym_steps
  have hm := merge_ptsTo_8_8 (rb0.x0 + 0x20#64) st.wend st.wpos
  rw [h28] at hm
  refine Reaches.mono_pre
    (P' := muslFilePtsTo rb0.x0 .full { st with mode := (st.mode - 1#32) ||| st.mode } ∗ _)
    (by
      dsimp only [muslFilePtsTo]
      exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono hm Entails.rfl) (by sep_perm))) ?_
  sym_call hFlush
  refine Reaches.mono_pre (by sep_cancel)
    (toread_cont40_ok onExit pl rb0 _ cap st1 Q hsp hsp_bound hcap32 ?_ ?_ ?_ ?_)
  · rfl
  · rfl
  · rfl
  · exact { x19_eq := rfl, x29_eq := rfl, sp_eq := rfl,
            x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
            x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl,
            d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq, d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq,
            d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq, d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq }

private theorem uflow_fail_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxTr : SepProp} [SepPersistent ctxTr]
    (f trRet : BitVec 64) (trStk : Nat) (P Q : SepProp)
    (hNe : BitVec.truncate 32 trRet ≠ 0#32)
    (hVen : pl.veneerAt uflowAtom.id 16 = none)
    (hTr : AbiCallOk onExit (pl.symAddr "__toread") ctxTr
      { stackNeed := trStk,
        pre := fun rb => ⌜rb.x0 = f⌝ ∗ P,
        post := fun _ rb' => ⌜rb'.x0 = trRet⌝ ∗ Q }) :
    AbiCallOk onExit (pl.atomAddr uflowAtom.id)
      (CodeAtomLoaded uflowAtom pl ∗ ctxTr)
      (uflowToreadFailSpec f trStk P Q) := by
  intro rb0 cap hsp hcap
  dsimp only [uflowToreadFailSpec] at hcap ⊢
  refine Reaches.mono_pre (P' := ⌜rb0.x0 = f⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hx0 => ?_)
  have hcap48 : 48 ≤ cap := by omega
  sym_stack_alloc 48
  rw [← hx0] at hTr ⊢
  refine Reaches.mono_pre
    (P' := (ptsToUninit (rb0.sp - 48#64) 16 ∗ ptsToUninit (rb0.sp - 48#64 + 16#64) 8 ∗
            ptsToUninit (rb0.sp - 48#64 + 24#64) 23 ∗ ptsToUninit (rb0.sp - 48#64 + 47#64) 1) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono (split_ptsToUninit_48 (rb0.sp - 48#64)) Entails.rfl)) ?_
  sym_steps
  sym_call hTr
  refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = trRet⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hret => ?_)
  rw [hret]
  have hneB : (BitVec.truncate 32 trRet == 0#32) = false := beq_false_of_ne hNe
  sym_branch
  sym_steps
  sym_stack_free
  sym_ret

private theorem uflow_read_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxTr ctxRd : SepProp} [SepPersistent ctxTr] [SepPersistent ctxRd]
    (f readFn rdRet : BitVec 64) (b : BitVec 8) (dqR : Dfrac)
    (trStk rdStk : Nat) (P M Q : SepProp)
    (hVen : pl.veneerAt uflowAtom.id 16 = none)
    (hTr : AbiCallOk onExit (pl.symAddr "__toread") ctxTr
      { stackNeed := trStk,
        pre := fun rb => ⌜rb.x0 = f⌝ ∗ P,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = 0#32⌝ ∗
          ptsTo (f + 0x40#64) dqR (leBytes64 readFn) ∗ M })
    (hRd : ∀ (bufPtr : BitVec 64),
      AbiCallOk onExit readFn ctxRd
        { stackNeed := rdStk,
          pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = bufPtr ∧ rb.x2 = 1#64⌝ ∗
            ptsToUninit bufPtr 1 ∗ M,
          post := fun _ rb' => ⌜rb'.x0 = rdRet⌝ ∗
            (if rdRet = 1#64 then ptsTo bufPtr .full [b] else ptsToUninit bufPtr 1) ∗ Q }) :
    AbiCallOk onExit (pl.atomAddr uflowAtom.id)
      (CodeAtomLoaded uflowAtom pl ∗ ctxTr ∗ ctxRd)
      (uflowReadSpec f readFn rdRet b dqR trStk rdStk P Q) := by
  intro rb0 cap hsp hcap
  dsimp only [uflowReadSpec] at hcap ⊢
  refine Reaches.mono_pre (P' := ⌜rb0.x0 = f⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hx0 => ?_)
  have hcap48 : 48 ≤ cap := by omega
  sym_stack_alloc 48
  rw [← hx0] at hTr hRd ⊢
  refine Reaches.mono_pre
    (P' := (ptsToUninit (rb0.sp - 48#64) 16 ∗ ptsToUninit (rb0.sp - 48#64 + 16#64) 8 ∗
            ptsToUninit (rb0.sp - 48#64 + 24#64) 23 ∗ ptsToUninit (rb0.sp - 48#64 + 47#64) 1) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono (split_ptsToUninit_48 (rb0.sp - 48#64)) Entails.rfl)) ?_
  sym_steps
  sym_call hTr
  refine Reaches.mono_pre (P' := ⌜BitVec.truncate 32 rb_ret.x0 = 0#32⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hret0 => ?_)
  sym_branch
  · exfalso; simp [hret0] at hbr
  have hlenRf : (leBytes64 readFn).length = 8 := leBytes64_len_buf _
  sym_steps
  have hRdInst := hRd (rb0.sp - 48#64 + 47#64)
  sym_call hRdInst
  refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = rdRet⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hrd => ?_)
  rw [hrd]
  by_cases h1 : rdRet = 1#64
  · subst h1
    simp only [↓reduceIte]
    sym_steps
    sym_stack_free
    sym_ret
  · have hne1 : (rdRet == 1#64) = false := beq_false_of_ne h1
    rw [ite_eq_right_of_eq_false (h := eq_false h1), ite_eq_right_of_eq_false (h := eq_false h1)]
    sym_steps
    sym_branch
    · sym_steps
      sym_stack_free
      sym_ret
    · exfalso; simp [h1] at hbr

private theorem overflow_cont1c_buf_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb0 rb : MachineRegs) (cap : Nat) (wend wpos : BitVec 64) (lbf : BitVec 32)
    (oldB : BitVec 8) (dqLbf : Dfrac) (Q : SepProp)
    (hsp : rb0.sp.toNat % 16 = 0) (hspb : 48 ≤ rb0.sp.toNat) (hcap48 : 48 ≤ cap)
    (hwne : wpos ≠ wend) (hlbf : BitVec.zeroExtend 32 (BitVec.truncate 8 rb0.x1) ≠ lbf)
    (hx1 : rb.x1 = wend) (hx19 : rb.x19 = rb0.x0) (hx29 : rb.x29 = rb0.sp - 48#64) (hsprb : rb.sp = rb0.sp - 48#64)
    (hcs : CalleeSavedPreserved { rb0 with x19 := rb.x19, x29 := rb.x29, sp := rb.sp } rb) :
    Reaches onExit (pl.atomAddr overflowAtom.id + 28#64)
      (CodeAtomLoaded overflowAtom pl ∗ regsOwn rb ∗
       (ptsTo (rb0.sp - 48#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (rb0.sp - 48#64 + 16#64) .full (leBytes64 rb0.x19) ∗
        ptsToUninit (rb0.sp - 48#64 + 24#64) 23 ∗
        ptsTo (rb0.sp - 48#64 + 47#64) .full [BitVec.truncate 8 rb0.x1] ∗
        StackBelow (rb0.sp - 48#64) (cap - 48) ∗
        ptsTo (rb0.x0 + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗
        ptsTo (rb0.x0 + 0x90#64) dqLbf (leBytes32 lbf) ∗
        ptsTo wpos .full [oldB] ∗ Q))
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp cap ∗
        ⌜rb'.x0 = BitVec.zeroExtend 64 (BitVec.truncate 8 rb0.x1)⌝ ∗
        ptsTo (rb0.x0 + 0x20#64) .full (leBytes64 wend ++ leBytes64 (wpos + 1#64)) ∗
        ptsTo (rb0.x0 + 0x90#64) dqLbf (leBytes32 lbf) ∗
        ptsTo wpos .full [BitVec.truncate 8 rb0.x1] ∗ Q) := by
  have hrb : rb = { rb with x1 := wend, x19 := rb0.x0, x29 := rb0.sp - 48#64, sp := rb0.sp - 48#64 } := by
    cases rb; simp_all
  rw [hrb]
  refine Reaches.mono_pre
    (P' := (ptsTo (rb0.x0 + 0x20#64) .full (leBytes64 wend) ∗
            ptsTo (rb0.x0 + 0x20#64 + 8#64) .full (leBytes64 wpos)) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono (split_ptsTo_8_8 (rb0.x0 + 0x20#64) wend wpos) Entails.rfl)) ?_
  have h28 : rb0.x0 + 0x20#64 + 8#64 = rb0.x0 + 0x28#64 := by bv_omega
  rw [h28]
  have hlenWp : (leBytes64 wpos).length = 8 := leBytes64_len_buf _
  have hlenLbf : (leBytes32 lbf).length = 4 := leBytes32_len_buf _
  sym_steps
  have hneW : (wpos == wend) = false := beq_false_of_ne hwne
  sym_branch
  sym_steps
  have hneL : (BitVec.zeroExtend 32 (BitVec.truncate 8 rb0.x1) == lbf) = false := beq_false_of_ne hlbf
  sym_branch
  sym_steps
  have hm := merge_ptsTo_8_8 (rb0.x0 + 0x20#64) wend (wpos + 1#64)
  rw [h28] at hm
  refine Reaches.mono_pre
    (P' := ptsTo (rb0.x0 + 0x20#64) .full (leBytes64 wend ++ leBytes64 (wpos + 1#64)) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono hm Entails.rfl)) ?_
  sym_stack_free
  sym_ret

private theorem overflow_cont1c_flush_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxW : SepProp} [SepPersistent ctxW]
    (rb0 rb : MachineRegs) (cap : Nat) (wend wpos writeFn wRet : BitVec 64) (lbf : BitVec 32)
    (dqLbf dqW : Dfrac) (wStk : Nat) (P Q : SepProp)
    (hsp : rb0.sp.toNat % 16 = 0) (hspb : 48 ≤ rb0.sp.toNat) (hcap : 48 + wStk ≤ cap)
    (hcond : wpos = wend ∨ BitVec.zeroExtend 32 (BitVec.truncate 8 rb0.x1) = lbf)
    (hx1 : rb.x1 = wend) (hx19 : rb.x19 = rb0.x0) (hx29 : rb.x29 = rb0.sp - 48#64) (hsprb : rb.sp = rb0.sp - 48#64)
    (hcs : CalleeSavedPreserved { rb0 with x19 := rb.x19, x29 := rb.x29, sp := rb.sp } rb)
    (hW : ∀ (bufPtr : BitVec 64),
      AbiCallOk onExit writeFn ctxW
        { stackNeed := wStk,
          pre := fun rb => ⌜rb.x0 = rb0.x0 ∧ rb.x1 = bufPtr ∧ rb.x2 = 1#64⌝ ∗
            ptsTo bufPtr .full [BitVec.truncate 8 rb0.x1] ∗
            ptsTo (rb0.x0 + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗
            ptsTo (rb0.x0 + 0x48#64) dqW (leBytes64 writeFn) ∗
            ptsTo (rb0.x0 + 0x90#64) dqLbf (leBytes32 lbf) ∗ P,
          post := fun _ rb' => ⌜rb'.x0 = wRet⌝ ∗ ptsTo bufPtr .full [BitVec.truncate 8 rb0.x1] ∗ Q }) :
    Reaches onExit (pl.atomAddr overflowAtom.id + 28#64)
      (CodeAtomLoaded overflowAtom pl ∗ ctxW ∗ regsOwn rb ∗
       (ptsTo (rb0.sp - 48#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (rb0.sp - 48#64 + 16#64) .full (leBytes64 rb0.x19) ∗
        ptsToUninit (rb0.sp - 48#64 + 24#64) 23 ∗
        ptsTo (rb0.sp - 48#64 + 47#64) .full [BitVec.truncate 8 rb0.x1] ∗
        StackBelow (rb0.sp - 48#64) (cap - 48) ∗
        ptsTo (rb0.x0 + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗
        ptsTo (rb0.x0 + 0x48#64) dqW (leBytes64 writeFn) ∗
        ptsTo (rb0.x0 + 0x90#64) dqLbf (leBytes32 lbf) ∗ P))
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp cap ∗
        ⌜rb'.x0 = if wRet = 1#64 then BitVec.zeroExtend 64 (BitVec.truncate 8 rb0.x1) else 0xffffffff#64⌝ ∗ Q) := by
  have hrb : rb = { rb with x1 := wend, x19 := rb0.x0, x29 := rb0.sp - 48#64, sp := rb0.sp - 48#64 } := by
    cases rb; simp_all
  rw [hrb]
  have hcap48 : 48 ≤ cap := by omega
  have hlenLbf : (leBytes32 lbf).length = 4 := leBytes32_len_buf _
  have hlenWf : (leBytes64 writeFn).length = 8 := leBytes64_len_buf _
  have h60 : ∀ (rb1 : MachineRegs),
      rb1.x19 = rb0.x0 → rb1.x29 = rb0.sp - 48#64 → rb1.sp = rb0.sp - 48#64 →
      CalleeSavedPreserved { rb0 with x19 := rb1.x19, x29 := rb1.x29, sp := rb1.sp } rb1 →
      Reaches onExit (pl.atomAddr overflowAtom.id + 96#64)
        (CodeAtomLoaded overflowAtom pl ∗ ctxW ∗ regsOwn rb1 ∗
         (ptsTo (rb0.sp - 48#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsTo (rb0.sp - 48#64 + 16#64) .full (leBytes64 rb0.x19) ∗
          ptsToUninit (rb0.sp - 48#64 + 24#64) 23 ∗
          ptsTo (rb0.sp - 48#64 + 47#64) .full [BitVec.truncate 8 rb0.x1] ∗
          StackBelow (rb0.sp - 48#64) (cap - 48) ∗
          ptsTo (rb0.x0 + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗
          ptsTo (rb0.x0 + 0x48#64) dqW (leBytes64 writeFn) ∗
          ptsTo (rb0.x0 + 0x90#64) dqLbf (leBytes32 lbf) ∗ P))
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp cap ∗
          ⌜rb'.x0 = if wRet = 1#64 then BitVec.zeroExtend 64 (BitVec.truncate 8 rb0.x1) else 0xffffffff#64⌝ ∗ Q) := by
    intro rb1 h19 h29 hsp1 hcs1
    have hrb1 : rb1 = { rb1 with x19 := rb0.x0, x29 := rb0.sp - 48#64, sp := rb0.sp - 48#64 } := by
      cases rb1; dsimp only at h19 h29 hsp1; subst h19 h29 hsp1; rfl
    rw [hrb1]
    sym_steps
    have hWInst := hW (rb0.sp - 48#64 + 47#64)
    sym_call hWInst
    refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = wRet⌝ ∗ _) (by sep_perm)
      (Reaches.pure_left fun hwr => ?_)
    rw [hwr]
    by_cases h1 : wRet = 1#64
    · subst h1
      simp only [↓reduceIte]
      sym_steps
      sym_stack_free
      sym_ret
    · have hne1 : (wRet == 1#64) = false := beq_false_of_ne h1
      rw [ite_eq_right (fun hc => absurd hc h1)]
      sym_steps
      sym_branch
      · sym_steps
        sym_stack_free
        sym_ret
      · exfalso; simp [h1] at hbr
  refine Reaches.mono_pre
    (P' := (ptsTo (rb0.x0 + 0x20#64) .full (leBytes64 wend) ∗
            ptsTo (rb0.x0 + 0x20#64 + 8#64) .full (leBytes64 wpos)) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono (split_ptsTo_8_8 (rb0.x0 + 0x20#64) wend wpos) Entails.rfl)) ?_
  have h28 : rb0.x0 + 0x20#64 + 8#64 = rb0.x0 + 0x28#64 := by bv_omega
  rw [h28]
  have hlenWp : (leBytes64 wpos).length = 8 := leBytes64_len_buf _
  have hm := merge_ptsTo_8_8 (rb0.x0 + 0x20#64) wend wpos
  rw [h28] at hm
  sym_steps
  by_cases hw : wpos = wend
  · have hweq : (wpos == wend) = true := beq_iff_eq.2 hw
    sym_branch
    refine Reaches.mono_pre
      (P' := ptsTo (rb0.x0 + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗ _)
      (Entails.trans (by sep_perm) (sepConj_mono hm Entails.rfl)) ?_
    refine Reaches.mono_pre (by sep_cancel) (h60 _ ?_ ?_ ?_ ?_)
    · rfl
    · rfl
    · rfl
    · exact { x19_eq := rfl, x29_eq := rfl, sp_eq := rfl,
              x20_eq := hcs.x20_eq, x21_eq := hcs.x21_eq, x22_eq := hcs.x22_eq, x23_eq := hcs.x23_eq,
              x24_eq := hcs.x24_eq, x25_eq := hcs.x25_eq, x26_eq := hcs.x26_eq, x27_eq := hcs.x27_eq,
              x28_eq := hcs.x28_eq, d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq, d10_eq := hcs.d10_eq,
              d11_eq := hcs.d11_eq, d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq, d14_eq := hcs.d14_eq,
              d15_eq := hcs.d15_eq }
  · have hlbf : BitVec.zeroExtend 32 (BitVec.truncate 8 rb0.x1) = lbf := hcond.resolve_left hw
    have hwne : (wpos == wend) = false := beq_false_of_ne hw
    sym_branch
    sym_steps
    have hleq : (BitVec.zeroExtend 32 (BitVec.truncate 8 rb0.x1) == lbf) = true := beq_iff_eq.2 hlbf
    sym_branch
    refine Reaches.mono_pre
      (P' := ptsTo (rb0.x0 + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗ _)
      (Entails.trans (by sep_perm) (sepConj_mono hm Entails.rfl)) ?_
    refine Reaches.mono_pre (by sep_cancel) (h60 _ ?_ ?_ ?_ ?_)
    · rfl
    · rfl
    · rfl
    · exact { x19_eq := rfl, x29_eq := rfl, sp_eq := rfl,
              x20_eq := hcs.x20_eq, x21_eq := hcs.x21_eq, x22_eq := hcs.x22_eq, x23_eq := hcs.x23_eq,
              x24_eq := hcs.x24_eq, x25_eq := hcs.x25_eq, x26_eq := hcs.x26_eq, x27_eq := hcs.x27_eq,
              x28_eq := hcs.x28_eq, d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq, d10_eq := hcs.d10_eq,
              d11_eq := hcs.d11_eq, d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq, d14_eq := hcs.d14_eq,
              d15_eq := hcs.d15_eq }

private theorem overflow_buf_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (f wend wpos : BitVec 64) (lbf : BitVec 32) (oldB : BitVec 8) (dqLbf : Dfrac) :
    AbiCallOk onExit (pl.atomAddr overflowAtom.id)
      (CodeAtomLoaded overflowAtom pl) (overflowBufSpec f wend wpos lbf oldB dqLbf) := by
  intro rb0 cap hsp hcap
  dsimp only [overflowBufSpec] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = f ∧ wend ≠ 0#64 ∧ wpos ≠ wend ∧ BitVec.zeroExtend 32 (BitVec.truncate 8 rb0.x1) ≠ lbf⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hwend, hwne, hlbf⟩ => ?_)
  have hcap48 : 48 ≤ cap := hcap
  sym_stack_alloc 48
  rw [← hx0]
  refine Reaches.mono_pre
    (P' := (ptsToUninit (rb0.sp - 48#64) 16 ∗ ptsToUninit (rb0.sp - 48#64 + 16#64) 8 ∗
            ptsToUninit (rb0.sp - 48#64 + 24#64) 23 ∗ ptsToUninit (rb0.sp - 48#64 + 47#64) 1) ∗
           (ptsTo (rb0.x0 + 0x20#64) .full (leBytes64 wend) ∗
            ptsTo (rb0.x0 + 0x20#64 + 8#64) .full (leBytes64 wpos)) ∗ _)
    (Entails.trans (by sep_perm)
      (sepConj_mono (split_ptsToUninit_48 (rb0.sp - 48#64))
        (sepConj_mono (split_ptsTo_8_8 (rb0.x0 + 0x20#64) wend wpos) Entails.rfl))) ?_
  have hlenWend : (leBytes64 wend).length = 8 := leBytes64_len_buf _
  sym_steps
  have hne0 : (wend == 0#64) = false := beq_false_of_ne hwend
  sym_branch
  refine Reaches.mono_pre
    (P' := ptsTo (rb0.x0 + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono (merge_ptsTo_8_8 (rb0.x0 + 0x20#64) wend wpos) Entails.rfl)) ?_
  refine Reaches.conseq (by sep_cancel)
    (fun pc' => by
      refine sepConj_mono Entails.rfl (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))
      sep_cancel)
    (overflow_cont1c_buf_ok onExit pl rb0 _ cap wend wpos lbf oldB dqLbf emp
      hsp hsp_bound hcap48 hwne hlbf ?_ ?_ ?_ ?_ ?_)
  · rfl
  · rfl
  · rfl
  · rfl
  · exact { x19_eq := rfl, x29_eq := rfl, sp_eq := rfl }

private theorem overflow_flush_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxW : SepProp} [SepPersistent ctxW]
    (f wend wpos writeFn wRet : BitVec 64) (lbf : BitVec 32)
    (dqLbf dqW : Dfrac) (wStk : Nat) (P : SepProp) (Q : BitVec 8 → SepProp)
    (hW : ∀ (c8 : BitVec 8) (bufPtr : BitVec 64),
      AbiCallOk onExit writeFn ctxW
        { stackNeed := wStk,
          pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = bufPtr ∧ rb.x2 = 1#64⌝ ∗
            ptsTo bufPtr .full [c8] ∗
            ptsTo (f + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗
            ptsTo (f + 0x48#64) dqW (leBytes64 writeFn) ∗
            ptsTo (f + 0x90#64) dqLbf (leBytes32 lbf) ∗ P,
          post := fun _ rb' => ⌜rb'.x0 = wRet⌝ ∗ ptsTo bufPtr .full [c8] ∗ Q c8 }) :
    AbiCallOk onExit (pl.atomAddr overflowAtom.id)
      (CodeAtomLoaded overflowAtom pl ∗ ctxW)
      (overflowFlushSpec f wend wpos writeFn wRet lbf dqLbf dqW wStk P Q) := by
  intro rb0 cap hsp hcap
  dsimp only [overflowFlushSpec] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = f ∧ wend ≠ 0#64 ∧ (wpos = wend ∨ BitVec.zeroExtend 32 (BitVec.truncate 8 rb0.x1) = lbf)⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hwend, hcond⟩ => ?_)
  have hcap48 : 48 ≤ cap := by omega
  sym_stack_alloc 48
  rw [← hx0] at hW ⊢
  refine Reaches.mono_pre
    (P' := (ptsToUninit (rb0.sp - 48#64) 16 ∗ ptsToUninit (rb0.sp - 48#64 + 16#64) 8 ∗
            ptsToUninit (rb0.sp - 48#64 + 24#64) 23 ∗ ptsToUninit (rb0.sp - 48#64 + 47#64) 1) ∗
           (ptsTo (rb0.x0 + 0x20#64) .full (leBytes64 wend) ∗
            ptsTo (rb0.x0 + 0x20#64 + 8#64) .full (leBytes64 wpos)) ∗ _)
    (Entails.trans (by sep_perm)
      (sepConj_mono (split_ptsToUninit_48 (rb0.sp - 48#64))
        (sepConj_mono (split_ptsTo_8_8 (rb0.x0 + 0x20#64) wend wpos) Entails.rfl))) ?_
  have hlenWend : (leBytes64 wend).length = 8 := leBytes64_len_buf _
  sym_steps
  have hne0 : (wend == 0#64) = false := beq_false_of_ne hwend
  sym_branch
  refine Reaches.mono_pre
    (P' := ptsTo (rb0.x0 + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono (merge_ptsTo_8_8 (rb0.x0 + 0x20#64) wend wpos) Entails.rfl)) ?_
  refine Reaches.mono_pre (by sep_cancel)
    (overflow_cont1c_flush_ok onExit pl rb0 _ cap wend wpos writeFn wRet lbf dqLbf dqW wStk P (Q (BitVec.truncate 8 rb0.x1))
      hsp hsp_bound hcap hcond ?_ ?_ ?_ ?_ ?_ (hW (BitVec.truncate 8 rb0.x1)))
  · rfl
  · rfl
  · rfl
  · rfl
  · exact { x19_eq := rfl, x29_eq := rfl, sp_eq := rfl }

private theorem overflow_towrite_fail_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxTw : SepProp} [SepPersistent ctxTw]
    (f wpos twRet : BitVec 64) (twStk : Nat) (P Q : SepProp)
    (hNe : BitVec.truncate 32 twRet ≠ 0#32)
    (hVen : pl.veneerAt overflowAtom.id 72 = none)
    (hTw : AbiCallOk onExit (pl.symAddr "__towrite") ctxTw
      { stackNeed := twStk,
        pre := fun rb => ⌜rb.x0 = f⌝ ∗ ptsTo (f + 0x20#64) .full (leBytes64 0#64 ++ leBytes64 wpos) ∗ P,
        post := fun _ rb' => ⌜rb'.x0 = twRet⌝ ∗ Q }) :
    AbiCallOk onExit (pl.atomAddr overflowAtom.id)
      (CodeAtomLoaded overflowAtom pl ∗ ctxTw)
      (overflowTowriteFailSpec f wpos twStk P Q) := by
  intro rb0 cap hsp hcap
  dsimp only [overflowTowriteFailSpec] at hcap ⊢
  refine Reaches.mono_pre (P' := ⌜rb0.x0 = f⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hx0 => ?_)
  have hcap48 : 48 ≤ cap := by omega
  sym_stack_alloc 48
  rw [← hx0] at hTw ⊢
  refine Reaches.mono_pre
    (P' := (ptsToUninit (rb0.sp - 48#64) 16 ∗ ptsToUninit (rb0.sp - 48#64 + 16#64) 8 ∗
            ptsToUninit (rb0.sp - 48#64 + 24#64) 23 ∗ ptsToUninit (rb0.sp - 48#64 + 47#64) 1) ∗
           (ptsTo (rb0.x0 + 0x20#64) .full (leBytes64 0#64) ∗
            ptsTo (rb0.x0 + 0x20#64 + 8#64) .full (leBytes64 wpos)) ∗ _)
    (Entails.trans (by sep_perm)
      (sepConj_mono (split_ptsToUninit_48 (rb0.sp - 48#64))
        (sepConj_mono (split_ptsTo_8_8 (rb0.x0 + 0x20#64) 0#64 wpos) Entails.rfl))) ?_
  have hlen0 : (leBytes64 0#64).length = 8 := leBytes64_len_buf _
  sym_steps
  refine Reaches.mono_pre
    (P' := ptsTo (rb0.x0 + 0x20#64) .full (leBytes64 0#64 ++ leBytes64 wpos) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono (merge_ptsTo_8_8 (rb0.x0 + 0x20#64) 0#64 wpos) Entails.rfl)) ?_
  sym_call hTw
  refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = twRet⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hret => ?_)
  rw [hret]
  have hneB : (BitVec.truncate 32 twRet == 0#32) = false := beq_false_of_ne hNe
  sym_branch
  sym_steps
  sym_stack_free
  sym_ret

public theorem overflow_towrite_buf_full_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxTw : SepProp} [SepPersistent ctxTw]
    (f wpos wend1 wpos1 : BitVec 64) (lbf : BitVec 32) (oldB : BitVec 8) (dqLbf : Dfrac)
    (twStk : Nat) (P Q : SepProp)
    (hVen : pl.veneerAt overflowAtom.id 72 = none)
    (hTw : AbiCallOk onExit (pl.symAddr "__towrite") ctxTw
      { stackNeed := twStk,
        pre := fun rb => ⌜rb.x0 = f⌝ ∗ ptsTo (f + 0x20#64) .full (leBytes64 0#64 ++ leBytes64 wpos) ∗
          ptsTo (f + 0x90#64) dqLbf (leBytes32 lbf) ∗ P,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = 0#32⌝ ∗
          ptsTo (f + 0x20#64) .full (leBytes64 wend1 ++ leBytes64 wpos1) ∗
          ptsTo (f + 0x90#64) dqLbf (leBytes32 lbf) ∗ Q }) :
    AbiCallOk onExit (pl.atomAddr overflowAtom.id)
      (CodeAtomLoaded overflowAtom pl ∗ ctxTw)
      (overflowTowriteBufSpec f wpos wend1 wpos1 lbf oldB dqLbf twStk P Q) := by
  intro rb0 cap hsp hcap
  dsimp only [overflowTowriteBufSpec] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = f ∧ wpos1 ≠ wend1 ∧ BitVec.zeroExtend 32 (BitVec.truncate 8 rb0.x1) ≠ lbf⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hwne, hlbf⟩ => ?_)
  have hcap48 : 48 ≤ cap := by omega
  sym_stack_alloc 48
  rw [← hx0] at hTw ⊢
  refine Reaches.mono_pre
    (P' := (ptsToUninit (rb0.sp - 48#64) 16 ∗ ptsToUninit (rb0.sp - 48#64 + 16#64) 8 ∗
            ptsToUninit (rb0.sp - 48#64 + 24#64) 23 ∗ ptsToUninit (rb0.sp - 48#64 + 47#64) 1) ∗
           (ptsTo (rb0.x0 + 0x20#64) .full (leBytes64 0#64) ∗
            ptsTo (rb0.x0 + 0x20#64 + 8#64) .full (leBytes64 wpos)) ∗ _)
    (Entails.trans (by sep_perm)
      (sepConj_mono (split_ptsToUninit_48 (rb0.sp - 48#64))
        (sepConj_mono (split_ptsTo_8_8 (rb0.x0 + 0x20#64) 0#64 wpos) Entails.rfl))) ?_
  have hlen0 : (leBytes64 0#64).length = 8 := leBytes64_len_buf _
  sym_steps
  refine Reaches.mono_pre
    (P' := ptsTo (rb0.x0 + 0x20#64) .full (leBytes64 0#64 ++ leBytes64 wpos) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono (merge_ptsTo_8_8 (rb0.x0 + 0x20#64) 0#64 wpos) Entails.rfl)) ?_
  sym_call hTw
  refine Reaches.mono_pre (P' := ⌜BitVec.truncate 32 rb_ret.x0 = 0#32⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hret0 => ?_)
  sym_branch
  · exfalso; simp [hret0] at hbr
  refine Reaches.mono_pre
    (P' := (ptsTo (rb0.x0 + 0x20#64) .full (leBytes64 wend1) ∗
            ptsTo (rb0.x0 + 0x20#64 + 8#64) .full (leBytes64 wpos1)) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono (split_ptsTo_8_8 (rb0.x0 + 0x20#64) wend1 wpos1) Entails.rfl)) ?_
  have hlenWend1 : (leBytes64 wend1).length = 8 := leBytes64_len_buf _
  sym_step; sym_step
  refine Reaches.mono_pre
    (P' := ptsTo (rb0.x0 + 0x20#64) .full (leBytes64 wend1 ++ leBytes64 wpos1) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono (merge_ptsTo_8_8 (rb0.x0 + 0x20#64) wend1 wpos1) Entails.rfl)) ?_
  refine Reaches.mono_pre (by sep_cancel)
    (overflow_cont1c_buf_ok onExit pl rb0 _ cap wend1 wpos1 lbf oldB dqLbf Q
      hsp hsp_bound hcap48 hwne hlbf ?_ ?_ ?_ ?_ ?_)
  · rfl
  · rfl
  · rfl
  · rfl
  · exact { x19_eq := rfl, x29_eq := rfl, sp_eq := rfl,
            x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
            x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl,
            d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq, d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq,
            d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq, d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq }

private theorem overflow_towrite_buf_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxTw : SepProp} [SepPersistent ctxTw]
    (f wpos wend1 wpos1 : BitVec 64) (lbf : BitVec 32) (oldB : BitVec 8) (dqLbf : Dfrac)
    (twStk : Nat) (P Q : SepProp)
    (hVen : pl.veneerAt overflowAtom.id 72 = none)
    (hTw : AbiCallOk onExit (pl.symAddr "__towrite") ctxTw
      { stackNeed := twStk,
        pre := fun rb => ⌜rb.x0 = f⌝ ∗ ptsTo (f + 0x20#64) .full (leBytes64 0#64 ++ leBytes64 wpos) ∗ P,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = 0#32⌝ ∗
          ptsTo (f + 0x20#64) .full (leBytes64 wend1 ++ leBytes64 wpos1) ∗ Q }) :
    AbiCallOk onExit (pl.atomAddr overflowAtom.id)
      (CodeAtomLoaded overflowAtom pl ∗ ctxTw)
      (overflowTowriteBufSpec f wpos wend1 wpos1 lbf oldB dqLbf twStk P Q) :=
  overflow_towrite_buf_full_ok onExit pl f wpos wend1 wpos1 lbf oldB dqLbf twStk P Q hVen
    (AbiCallOk.conseq (by dsimp only [AbiSpec.frame]; omega)
      (fun _ => by dsimp only [AbiSpec.frame]; sep_perm)
      (fun _ _ => by dsimp only [AbiSpec.frame]; sep_perm)
      (hTw.frame (ptsTo (f + 0x90#64) dqLbf (leBytes32 lbf))))

public theorem overflow_towrite_flush_full_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxTw ctxW : SepProp} [SepPersistent ctxTw] [SepPersistent ctxW]
    (f wpos wend1 wpos1 writeFn wRet : BitVec 64) (lbf : BitVec 32)
    (dqLbf dqW : Dfrac) (twStk wStk : Nat) (P M : SepProp) (Q : BitVec 8 → SepProp)
    (hVen : pl.veneerAt overflowAtom.id 72 = none)
    (hTw : AbiCallOk onExit (pl.symAddr "__towrite") ctxTw
      { stackNeed := twStk,
        pre := fun rb => ⌜rb.x0 = f⌝ ∗ ptsTo (f + 0x20#64) .full (leBytes64 0#64 ++ leBytes64 wpos) ∗
          ptsTo (f + 0x48#64) dqW (leBytes64 writeFn) ∗ ptsTo (f + 0x90#64) dqLbf (leBytes32 lbf) ∗ P,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = 0#32⌝ ∗
          ptsTo (f + 0x20#64) .full (leBytes64 wend1 ++ leBytes64 wpos1) ∗
          ptsTo (f + 0x48#64) dqW (leBytes64 writeFn) ∗ ptsTo (f + 0x90#64) dqLbf (leBytes32 lbf) ∗ M })
    (hW : ∀ (c8 : BitVec 8) (bufPtr : BitVec 64),
      AbiCallOk onExit writeFn ctxW
        { stackNeed := wStk,
          pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = bufPtr ∧ rb.x2 = 1#64⌝ ∗
            ptsTo bufPtr .full [c8] ∗
            ptsTo (f + 0x20#64) .full (leBytes64 wend1 ++ leBytes64 wpos1) ∗
            ptsTo (f + 0x48#64) dqW (leBytes64 writeFn) ∗
            ptsTo (f + 0x90#64) dqLbf (leBytes32 lbf) ∗ M,
          post := fun _ rb' => ⌜rb'.x0 = wRet⌝ ∗ ptsTo bufPtr .full [c8] ∗ Q c8 }) :
    AbiCallOk onExit (pl.atomAddr overflowAtom.id)
      (CodeAtomLoaded overflowAtom pl ∗ ctxTw ∗ ctxW)
      (overflowTowriteFlushSpec f wpos wend1 wpos1 writeFn wRet lbf dqLbf dqW twStk wStk P Q) := by
  intro rb0 cap hsp hcap
  dsimp only [overflowTowriteFlushSpec] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = f ∧ (wpos1 = wend1 ∨ BitVec.zeroExtend 32 (BitVec.truncate 8 rb0.x1) = lbf)⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hcond⟩ => ?_)
  have hcap48 : 48 ≤ cap := by omega
  have hcapW : 48 + wStk ≤ cap := by omega
  sym_stack_alloc 48
  rw [← hx0] at hTw hW ⊢
  refine Reaches.mono_pre
    (P' := (ptsToUninit (rb0.sp - 48#64) 16 ∗ ptsToUninit (rb0.sp - 48#64 + 16#64) 8 ∗
            ptsToUninit (rb0.sp - 48#64 + 24#64) 23 ∗ ptsToUninit (rb0.sp - 48#64 + 47#64) 1) ∗
           (ptsTo (rb0.x0 + 0x20#64) .full (leBytes64 0#64) ∗
            ptsTo (rb0.x0 + 0x20#64 + 8#64) .full (leBytes64 wpos)) ∗ _)
    (Entails.trans (by sep_perm)
      (sepConj_mono (split_ptsToUninit_48 (rb0.sp - 48#64))
        (sepConj_mono (split_ptsTo_8_8 (rb0.x0 + 0x20#64) 0#64 wpos) Entails.rfl))) ?_
  have hlen0 : (leBytes64 0#64).length = 8 := leBytes64_len_buf _
  sym_steps
  refine Reaches.mono_pre
    (P' := ptsTo (rb0.x0 + 0x20#64) .full (leBytes64 0#64 ++ leBytes64 wpos) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono (merge_ptsTo_8_8 (rb0.x0 + 0x20#64) 0#64 wpos) Entails.rfl)) ?_
  sym_call hTw
  refine Reaches.mono_pre (P' := ⌜BitVec.truncate 32 rb_ret.x0 = 0#32⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hret0 => ?_)
  sym_branch
  · exfalso; simp [hret0] at hbr
  refine Reaches.mono_pre
    (P' := (ptsTo (rb0.x0 + 0x20#64) .full (leBytes64 wend1) ∗
            ptsTo (rb0.x0 + 0x20#64 + 8#64) .full (leBytes64 wpos1)) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono (split_ptsTo_8_8 (rb0.x0 + 0x20#64) wend1 wpos1) Entails.rfl)) ?_
  have hlenWend1 : (leBytes64 wend1).length = 8 := leBytes64_len_buf _
  sym_step; sym_step
  refine Reaches.mono_pre
    (P' := ptsTo (rb0.x0 + 0x20#64) .full (leBytes64 wend1 ++ leBytes64 wpos1) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono (merge_ptsTo_8_8 (rb0.x0 + 0x20#64) wend1 wpos1) Entails.rfl)) ?_
  refine Reaches.mono_pre (by sep_cancel)
    (overflow_cont1c_flush_ok onExit pl rb0 _ cap wend1 wpos1 writeFn wRet lbf dqLbf dqW wStk M (Q (BitVec.truncate 8 rb0.x1))
      hsp hsp_bound hcapW hcond ?_ ?_ ?_ ?_ ?_ (hW (BitVec.truncate 8 rb0.x1)))
  · rfl
  · rfl
  · rfl
  · rfl
  · exact { x19_eq := rfl, x29_eq := rfl, sp_eq := rfl,
            x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
            x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl,
            d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq, d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq,
            d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq, d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq }

private theorem overflow_towrite_flush_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxTw ctxW : SepProp} [SepPersistent ctxTw] [SepPersistent ctxW]
    (f wpos wend1 wpos1 writeFn wRet : BitVec 64) (lbf : BitVec 32)
    (dqLbf dqW : Dfrac) (twStk wStk : Nat) (P M : SepProp) (Q : BitVec 8 → SepProp)
    (hVen : pl.veneerAt overflowAtom.id 72 = none)
    (hTw : AbiCallOk onExit (pl.symAddr "__towrite") ctxTw
      { stackNeed := twStk,
        pre := fun rb => ⌜rb.x0 = f⌝ ∗ ptsTo (f + 0x20#64) .full (leBytes64 0#64 ++ leBytes64 wpos) ∗ P,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = 0#32⌝ ∗
          ptsTo (f + 0x20#64) .full (leBytes64 wend1 ++ leBytes64 wpos1) ∗ M })
    (hW : ∀ (c8 : BitVec 8) (bufPtr : BitVec 64),
      AbiCallOk onExit writeFn ctxW
        { stackNeed := wStk,
          pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = bufPtr ∧ rb.x2 = 1#64⌝ ∗
            ptsTo bufPtr .full [c8] ∗
            ptsTo (f + 0x20#64) .full (leBytes64 wend1 ++ leBytes64 wpos1) ∗
            ptsTo (f + 0x48#64) dqW (leBytes64 writeFn) ∗
            ptsTo (f + 0x90#64) dqLbf (leBytes32 lbf) ∗ M,
          post := fun _ rb' => ⌜rb'.x0 = wRet⌝ ∗ ptsTo bufPtr .full [c8] ∗ Q c8 }) :
    AbiCallOk onExit (pl.atomAddr overflowAtom.id)
      (CodeAtomLoaded overflowAtom pl ∗ ctxTw ∗ ctxW)
      (overflowTowriteFlushSpec f wpos wend1 wpos1 writeFn wRet lbf dqLbf dqW twStk wStk P Q) :=
  overflow_towrite_flush_full_ok onExit pl f wpos wend1 wpos1 writeFn wRet lbf dqLbf dqW twStk wStk P M Q hVen
    (AbiCallOk.conseq (by dsimp only [AbiSpec.frame]; omega)
      (fun _ => by dsimp only [AbiSpec.frame]; sep_perm)
      (fun _ _ => by dsimp only [AbiSpec.frame]; sep_perm)
      (hTw.frame (ptsTo (f + 0x48#64) dqW (leBytes64 writeFn) ∗ ptsTo (f + 0x90#64) dqLbf (leBytes32 lbf)))) hW

private theorem putc_unlocked_fast_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (f wend wpos : BitVec 64) (lbf : BitVec 32) (oldB : BitVec 8) (dqLbf : Dfrac) :
    AbiCallOk onExit (pl.atomAddr iO_putc_unlockedAtom.id)
      (CodeAtomLoaded iO_putc_unlockedAtom pl) (putcUnlockedFastSpec f wend wpos lbf oldB dqLbf) := by
  intro rb0 cap hsp hcap
  dsimp only [putcUnlockedFastSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x1 = f ∧ wpos ≠ wend ∧ BitVec.zeroExtend 32 (BitVec.truncate 8 rb0.x0) ≠ lbf⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx1, hwne, hlbf⟩ => ?_)
  rw [← hx1]
  have hlenLbf : (leBytes32 lbf).length = 4 := leBytes32_len_buf _
  have hlenWp : (leBytes64 wend ++ leBytes64 wpos).length = 16 := leBytes64_pair_len_buf _ _
  sym_steps
  rw [uxtb_mov_w_eq]
  have hneL : (lbf == BitVec.zeroExtend 32 (BitVec.truncate 8 rb0.x0)) = false := beq_false_of_ne (Ne.symm hlbf)
  sym_branch
  sym_steps
  have hneW : (wpos == wend) = false := beq_false_of_ne hwne
  sym_branch
  refine Reaches.mono_pre
    (P' := (ptsTo (rb0.x1 + 0x20#64) .full (leBytes64 wend) ∗
            ptsTo (rb0.x1 + 0x20#64 + 8#64) .full (leBytes64 wpos)) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono (split_ptsTo_8_8 (rb0.x1 + 0x20#64) wend wpos) Entails.rfl)) ?_
  have h28 : rb0.x1 + 0x20#64 + 8#64 = rb0.x1 + 0x28#64 := by bv_omega
  rw [h28]
  have hlenWpos : (leBytes64 wpos).length = 8 := leBytes64_len_buf _
  sym_steps
  rw [and_ff_eq_zext_trunc8]
  have hm := merge_ptsTo_8_8 (rb0.x1 + 0x20#64) wend (wpos + 1#64)
  rw [h28] at hm
  refine Reaches.mono_pre
    (P' := ptsTo (rb0.x1 + 0x20#64) .full (leBytes64 wend ++ leBytes64 (wpos + 1#64)) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono hm Entails.rfl)) ?_
  sym_ret

private theorem putc_unlocked_slow_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxOv : SepProp} [SepPersistent ctxOv]
    (f wend wpos : BitVec 64) (lbf : BitVec 32) (dqLbf : Dfrac)
    (ovStk : Nat) (P : SepProp) (Q : BitVec 8 → MachineRegs → SepProp)
    (hVen : pl.veneerAt iO_putc_unlockedAtom.id 60 = none)
    (hOv : ∀ (c8 : BitVec 8),
      AbiCallOk onExit (pl.symAddr "__overflow") ctxOv
        { stackNeed := ovStk,
          pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = BitVec.zeroExtend 64 c8⌝ ∗
            ptsTo (f + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗
            ptsTo (f + 0x90#64) dqLbf (leBytes32 lbf) ∗ P,
          post := fun _ rb' => Q c8 rb' }) :
    AbiCallOk onExit (pl.atomAddr iO_putc_unlockedAtom.id)
      (CodeAtomLoaded iO_putc_unlockedAtom pl ∗ ctxOv)
      (putcUnlockedSlowSpec f wend wpos lbf dqLbf ovStk P Q) := by
  intro rb0 cap hsp hcap
  dsimp only [putcUnlockedSlowSpec] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜rb0.x1 = f ∧ (wpos = wend ∨ BitVec.zeroExtend 32 (BitVec.truncate 8 rb0.x0) = lbf)⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx1, hcond⟩ => ?_)
  rw [← hx1] at hOv ⊢
  have hlenLbf : (leBytes32 lbf).length = 4 := leBytes32_len_buf _
  have hlenWp : (leBytes64 wend ++ leBytes64 wpos).length = 16 := leBytes64_pair_len_buf _ _
  have htail : ∀ (rb : MachineRegs),
      rb.x0 = BitVec.zeroExtend 64 (BitVec.truncate 8 rb0.x0) →
      rb.x2 = rb0.x1 →
      rb.x30 = rb0.x30 → rb.sp = rb0.sp →
      CalleeSavedPreserved rb0 rb →
      Reaches onExit (pl.atomAddr iO_putc_unlockedAtom.id + 52#64)
        (CodeAtomLoaded iO_putc_unlockedAtom pl ∗ ctxOv ∗ regsOwn rb ∗ StackBelow rb0.sp cap ∗
         ptsTo (rb0.x1 + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗
         ptsTo (rb0.x1 + 0x90#64) dqLbf (leBytes32 lbf) ∗ P)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp cap ∗
          Q (BitVec.truncate 8 rb0.x0) rb') := by
    intro rb hx0 hx2 hx30 hsprb hcsT
    have hrb : rb = { rb with x0 := BitVec.zeroExtend 64 (BitVec.truncate 8 rb0.x0), x2 := rb0.x1, x30 := rb0.x30, sp := rb0.sp } := by
      cases rb; simp_all
    rw [hrb]
    sym_steps
    rw [mov_w_zext8]
    sym_step
    let rb1 : MachineRegs := { rb with x0 := rb0.x1, x1 := BitVec.zeroExtend 64 (BitVec.truncate 8 rb0.x0), x2 := rb0.x1, x30 := rb0.x30, sp := rb0.sp }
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
  rw [uxtb_mov_w_eq, and_ff_eq_zext_trunc8]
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

private theorem putchar_unlocked_fast_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (wend wpos : BitVec 64) (lbf : BitVec 32) (oldB : BitVec 8) (dqLbf : Dfrac) :
    AbiCallOk onExit (pl.atomAddr putchar_unlockedAtom.id)
      (CodeAtomLoaded putchar_unlockedAtom pl)
      (putcharUnlockedFastSpec (pl.symAddr "__stdout_FILE") wend wpos lbf oldB dqLbf) := by
  intro rb0 cap hsp hcap
  dsimp only [putcharUnlockedFastSpec]
  refine Reaches.mono_pre
    (P' := ⌜wpos ≠ wend ∧ BitVec.zeroExtend 32 (BitVec.truncate 8 rb0.x0) ≠ lbf⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hwne, hlbf⟩ => ?_)
  have hlenLbf : (leBytes32 lbf).length = 4 := leBytes32_len_buf _
  have hlenWp : (leBytes64 wend ++ leBytes64 wpos).length = 16 := leBytes64_pair_len_buf _ _
  sym_steps
  rw [add_pageOf_lo12Of]
  sym_steps
  rw [uxtb_mov_w_eq]
  have hneL : (lbf == BitVec.zeroExtend 32 (BitVec.truncate 8 rb0.x0)) = false := beq_false_of_ne (Ne.symm hlbf)
  sym_branch
  sym_steps
  have hneW : (wpos == wend) = false := beq_false_of_ne hwne
  sym_branch
  refine Reaches.mono_pre
    (P' := (ptsTo (pl.symAddr "__stdout_FILE" + 0x20#64) .full (leBytes64 wend) ∗
            ptsTo (pl.symAddr "__stdout_FILE" + 0x20#64 + 8#64) .full (leBytes64 wpos)) ∗ _)
    (Entails.trans (by sep_perm)
      (sepConj_mono (split_ptsTo_8_8 (pl.symAddr "__stdout_FILE" + 0x20#64) wend wpos) Entails.rfl)) ?_
  have h28 : pl.symAddr "__stdout_FILE" + 0x20#64 + 8#64 = pl.symAddr "__stdout_FILE" + 0x28#64 := by bv_omega
  rw [h28]
  have hlenWpos : (leBytes64 wpos).length = 8 := leBytes64_len_buf _
  sym_steps
  rw [and_ff_eq_zext_trunc8]
  have hm := merge_ptsTo_8_8 (pl.symAddr "__stdout_FILE" + 0x20#64) wend (wpos + 1#64)
  rw [h28] at hm
  refine Reaches.mono_pre
    (P' := ptsTo (pl.symAddr "__stdout_FILE" + 0x20#64) .full (leBytes64 wend ++ leBytes64 (wpos + 1#64)) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono hm Entails.rfl)) ?_
  sym_ret

private theorem putchar_unlocked_slow_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxOv : SepProp} [SepPersistent ctxOv]
    (wend wpos : BitVec 64) (lbf : BitVec 32) (dqLbf : Dfrac)
    (ovStk : Nat) (P : SepProp) (Q : BitVec 8 → MachineRegs → SepProp)
    (hVen : pl.veneerAt putchar_unlockedAtom.id 64 = none)
    (hOv : ∀ (c8 : BitVec 8),
      AbiCallOk onExit (pl.symAddr "__overflow") ctxOv
        { stackNeed := ovStk,
          pre := fun rb => ⌜rb.x0 = pl.symAddr "__stdout_FILE" ∧ rb.x1 = BitVec.zeroExtend 64 c8⌝ ∗
            ptsTo (pl.symAddr "__stdout_FILE" + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗
            ptsTo (pl.symAddr "__stdout_FILE" + 0x90#64) dqLbf (leBytes32 lbf) ∗ P,
          post := fun _ rb' => Q c8 rb' }) :
    AbiCallOk onExit (pl.atomAddr putchar_unlockedAtom.id)
      (CodeAtomLoaded putchar_unlockedAtom pl ∗ ctxOv)
      (putcharUnlockedSlowSpec (pl.symAddr "__stdout_FILE") wend wpos lbf dqLbf ovStk P Q) := by
  intro rb0 cap hsp hcap
  dsimp only [putcharUnlockedSlowSpec] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜wpos = wend ∨ BitVec.zeroExtend 32 (BitVec.truncate 8 rb0.x0) = lbf⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun hcond => ?_)
  have hlenLbf : (leBytes32 lbf).length = 4 := leBytes32_len_buf _
  have hlenWp : (leBytes64 wend ++ leBytes64 wpos).length = 16 := leBytes64_pair_len_buf _ _
  have htail : ∀ (rb : MachineRegs),
      rb.x0 = BitVec.zeroExtend 64 (BitVec.truncate 8 rb0.x0) →
      rb.x5 = Arm64.Obj.pageOf (pl.symAddr "__stdout_FILE") →
      rb.x30 = rb0.x30 → rb.sp = rb0.sp →
      CalleeSavedPreserved rb0 rb →
      Reaches onExit (pl.atomAddr putchar_unlockedAtom.id + 56#64)
        (CodeAtomLoaded putchar_unlockedAtom pl ∗ ctxOv ∗ regsOwn rb ∗ StackBelow rb0.sp cap ∗
         ptsTo (pl.symAddr "__stdout_FILE" + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗
         ptsTo (pl.symAddr "__stdout_FILE" + 0x90#64) dqLbf (leBytes32 lbf) ∗ P)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp cap ∗
          Q (BitVec.truncate 8 rb0.x0) rb') := by
    intro rb hx0 hx5 hx30 hsprb hcsT
    have hrb : rb = { rb with x0 := BitVec.zeroExtend 64 (BitVec.truncate 8 rb0.x0), x5 := Arm64.Obj.pageOf (pl.symAddr "__stdout_FILE"), x30 := rb0.x30, sp := rb0.sp } := by
      cases rb; dsimp only at hx0 hx5 hx30 hsprb; subst hx0 hx5 hx30 hsprb; rfl
    rw [hrb]
    sym_steps
    rw [mov_w_zext8, add_pageOf_lo12Of]
    sym_step
    let rb1 : MachineRegs := { rb with x0 := pl.symAddr "__stdout_FILE", x1 := BitVec.zeroExtend 64 (BitVec.truncate 8 rb0.x0), x5 := Arm64.Obj.pageOf (pl.symAddr "__stdout_FILE"), x30 := rb0.x30, sp := rb0.sp }
    have hcs01 : CalleeSavedPreserved rb0 rb1 := { hcsT with sp_eq := rfl }
    have hOvInst := hOv (BitVec.truncate 8 rb0.x0) rb1 cap hsp hcap
    have hpre : (emp : SepProp) ⊢ ⌜rb1.x0 = pl.symAddr "__stdout_FILE" ∧ rb1.x1 = BitVec.zeroExtend 64 (BitVec.truncate 8 rb0.x0)⌝ :=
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
  rw [add_pageOf_lo12Of]
  sym_steps
  rw [uxtb_mov_w_eq, and_ff_eq_zext_trunc8]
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

/-! ## 4. Public Interface -/

public section

/-- Persistent code context for `__toread`, `__uflow`, `__overflow`, `putc_unlocked`, `putchar_unlocked`. -/
@[expose] def stdioBufferCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded toreadAtom pl ∗
  CodeAtomLoaded uflowAtom pl ∗
  CodeAtomLoaded overflowAtom pl ∗
  CodeAtomLoaded iO_putc_unlockedAtom pl ∗
  CodeAtomLoaded putchar_unlockedAtom pl

instance instSepPersistentStdioBufferCodeCtx (pl : LinkPlacement) :
    SepPersistent (stdioBufferCodeCtx pl) := by
  unfold stdioBufferCodeCtx; infer_instance

/-- Placement conditions for `__toread`, `__uflow`, `__overflow`, `putc_unlocked`, `putchar_unlocked`. -/
@[expose] def StdioBufferPlacement (pl : LinkPlacement) : Prop :=
  pl.symAddr "__toread" = pl.atomAddr toreadAtom.id ∧
  pl.symAddr "__uflow" = pl.atomAddr uflowAtom.id ∧
  pl.symAddr "__overflow" = pl.atomAddr overflowAtom.id ∧
  pl.symAddr "putc_unlocked" = pl.atomAddr iO_putc_unlockedAtom.id ∧
  pl.symAddr "putchar_unlocked" = pl.atomAddr putchar_unlockedAtom.id ∧
  pl.veneerAt uflowAtom.id 16 = none ∧
  pl.veneerAt overflowAtom.id 72 = none ∧
  pl.veneerAt iO_putc_unlockedAtom.id 60 = none ∧
  pl.veneerAt putchar_unlockedAtom.id 64 = none

/-- Existential interface bundle for `__toread`, `__uflow`, `__overflow`, `putc_unlocked`, `putchar_unlocked`. -/
structure StdioBufferIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  Ctx : SepProp
  [isPers : SepPersistent Ctx]
  toread_noflush_ok : ∀ f st,
    AbiCallOk onExit (pl.symAddr "__toread") Ctx (toreadNoFlushSpec f st)
  toread_flush_ok : ∀ {ctxW : SepProp} [SepPersistent ctxW] (f : BitVec 64)
      (st st1 : MuslFileState) (flushStk : Nat) (P Q : SepProp),
    AbiCallOk onExit st.writeFn ctxW
      { stackNeed := flushStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = 0#64 ∧ rb.x2 = 0#64⌝ ∗
          muslFilePtsTo f .full { st with mode := (st.mode - 1#32) ||| st.mode } ∗ P,
        post := fun _ _ => muslFilePtsTo f .full st1 ∗ Q } →
    AbiCallOk onExit (pl.symAddr "__toread") (Ctx ∗ ctxW) (toreadFlushSpec f st st1 flushStk P Q)
  uflow_fail_ok : ∀ {ctxTr : SepProp} [SepPersistent ctxTr]
      (f trRet : BitVec 64) (trStk : Nat) (P Q : SepProp),
    BitVec.truncate 32 trRet ≠ 0#32 →
    AbiCallOk onExit (pl.symAddr "__toread") ctxTr
      { stackNeed := trStk, pre := fun rb => ⌜rb.x0 = f⌝ ∗ P, post := fun _ rb' => ⌜rb'.x0 = trRet⌝ ∗ Q } →
    AbiCallOk onExit (pl.symAddr "__uflow") (Ctx ∗ ctxTr) (uflowToreadFailSpec f trStk P Q)
  uflow_read_ok : ∀ {ctxTr ctxRd : SepProp} [SepPersistent ctxTr] [SepPersistent ctxRd]
      (f readFn rdRet : BitVec 64) (b : BitVec 8) (dqR : Dfrac) (trStk rdStk : Nat) (P M Q : SepProp),
    AbiCallOk onExit (pl.symAddr "__toread") ctxTr
      { stackNeed := trStk, pre := fun rb => ⌜rb.x0 = f⌝ ∗ P,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = 0#32⌝ ∗ ptsTo (f + 0x40#64) dqR (leBytes64 readFn) ∗ M } →
    (∀ (bufPtr : BitVec 64),
      AbiCallOk onExit readFn ctxRd
        { stackNeed := rdStk,
          pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = bufPtr ∧ rb.x2 = 1#64⌝ ∗ ptsToUninit bufPtr 1 ∗ M,
          post := fun _ rb' => ⌜rb'.x0 = rdRet⌝ ∗
            (if rdRet = 1#64 then ptsTo bufPtr .full [b] else ptsToUninit bufPtr 1) ∗ Q }) →
    AbiCallOk onExit (pl.symAddr "__uflow") (Ctx ∗ ctxTr ∗ ctxRd)
      (uflowReadSpec f readFn rdRet b dqR trStk rdStk P Q)
  overflow_buf_ok : ∀ f wend wpos lbf oldB dqLbf,
    AbiCallOk onExit (pl.symAddr "__overflow") Ctx (overflowBufSpec f wend wpos lbf oldB dqLbf)
  overflow_flush_ok : ∀ {ctxW : SepProp} [SepPersistent ctxW]
      (f wend wpos writeFn wRet : BitVec 64) (lbf : BitVec 32) (dqLbf dqW : Dfrac) (wStk : Nat) (P : SepProp) (Q : BitVec 8 → SepProp),
    (∀ (c8 : BitVec 8) (bufPtr : BitVec 64),
      AbiCallOk onExit writeFn ctxW
        { stackNeed := wStk,
          pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = bufPtr ∧ rb.x2 = 1#64⌝ ∗ ptsTo bufPtr .full [c8] ∗
            ptsTo (f + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗
            ptsTo (f + 0x48#64) dqW (leBytes64 writeFn) ∗ ptsTo (f + 0x90#64) dqLbf (leBytes32 lbf) ∗ P,
          post := fun _ rb' => ⌜rb'.x0 = wRet⌝ ∗ ptsTo bufPtr .full [c8] ∗ Q c8 }) →
    AbiCallOk onExit (pl.symAddr "__overflow") (Ctx ∗ ctxW)
      (overflowFlushSpec f wend wpos writeFn wRet lbf dqLbf dqW wStk P Q)
  overflow_towrite_fail_ok : ∀ {ctxTw : SepProp} [SepPersistent ctxTw]
      (f wpos twRet : BitVec 64) (twStk : Nat) (P Q : SepProp),
    BitVec.truncate 32 twRet ≠ 0#32 →
    AbiCallOk onExit (pl.symAddr "__towrite") ctxTw
      { stackNeed := twStk, pre := fun rb => ⌜rb.x0 = f⌝ ∗ ptsTo (f + 0x20#64) .full (leBytes64 0#64 ++ leBytes64 wpos) ∗ P,
        post := fun _ rb' => ⌜rb'.x0 = twRet⌝ ∗ Q } →
    AbiCallOk onExit (pl.symAddr "__overflow") (Ctx ∗ ctxTw) (overflowTowriteFailSpec f wpos twStk P Q)
  overflow_towrite_buf_ok : ∀ {ctxTw : SepProp} [SepPersistent ctxTw]
      (f wpos wend1 wpos1 : BitVec 64) (lbf : BitVec 32) (oldB : BitVec 8) (dqLbf : Dfrac) (twStk : Nat) (P Q : SepProp),
    AbiCallOk onExit (pl.symAddr "__towrite") ctxTw
      { stackNeed := twStk, pre := fun rb => ⌜rb.x0 = f⌝ ∗ ptsTo (f + 0x20#64) .full (leBytes64 0#64 ++ leBytes64 wpos) ∗ P,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = 0#32⌝ ∗ ptsTo (f + 0x20#64) .full (leBytes64 wend1 ++ leBytes64 wpos1) ∗ Q } →
    AbiCallOk onExit (pl.symAddr "__overflow") (Ctx ∗ ctxTw)
      (overflowTowriteBufSpec f wpos wend1 wpos1 lbf oldB dqLbf twStk P Q)
  overflow_towrite_flush_ok : ∀ {ctxTw ctxW : SepProp} [SepPersistent ctxTw] [SepPersistent ctxW]
      (f wpos wend1 wpos1 writeFn wRet : BitVec 64) (lbf : BitVec 32) (dqLbf dqW : Dfrac) (twStk wStk : Nat) (P M : SepProp) (Q : BitVec 8 → SepProp),
    AbiCallOk onExit (pl.symAddr "__towrite") ctxTw
      { stackNeed := twStk, pre := fun rb => ⌜rb.x0 = f⌝ ∗ ptsTo (f + 0x20#64) .full (leBytes64 0#64 ++ leBytes64 wpos) ∗ P,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = 0#32⌝ ∗ ptsTo (f + 0x20#64) .full (leBytes64 wend1 ++ leBytes64 wpos1) ∗ M } →
    (∀ (c8 : BitVec 8) (bufPtr : BitVec 64),
      AbiCallOk onExit writeFn ctxW
        { stackNeed := wStk,
          pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = bufPtr ∧ rb.x2 = 1#64⌝ ∗ ptsTo bufPtr .full [c8] ∗
            ptsTo (f + 0x20#64) .full (leBytes64 wend1 ++ leBytes64 wpos1) ∗
            ptsTo (f + 0x48#64) dqW (leBytes64 writeFn) ∗ ptsTo (f + 0x90#64) dqLbf (leBytes32 lbf) ∗ M,
          post := fun _ rb' => ⌜rb'.x0 = wRet⌝ ∗ ptsTo bufPtr .full [c8] ∗ Q c8 }) →
    AbiCallOk onExit (pl.symAddr "__overflow") (Ctx ∗ ctxTw ∗ ctxW)
      (overflowTowriteFlushSpec f wpos wend1 wpos1 writeFn wRet lbf dqLbf dqW twStk wStk P Q)
  putc_unlocked_fast_ok : ∀ f wend wpos lbf oldB dqLbf,
    AbiCallOk onExit (pl.symAddr "putc_unlocked") Ctx (putcUnlockedFastSpec f wend wpos lbf oldB dqLbf)
  putc_unlocked_slow_ok : ∀ {ctxOv : SepProp} [SepPersistent ctxOv]
      (f wend wpos : BitVec 64) (lbf : BitVec 32) (dqLbf : Dfrac) (ovStk : Nat) (P : SepProp) (Q : BitVec 8 → MachineRegs → SepProp),
    (∀ c8, AbiCallOk onExit (pl.symAddr "__overflow") ctxOv
      { stackNeed := ovStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = BitVec.zeroExtend 64 c8⌝ ∗
          ptsTo (f + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗
          ptsTo (f + 0x90#64) dqLbf (leBytes32 lbf) ∗ P,
        post := fun _ rb' => Q c8 rb' }) →
    AbiCallOk onExit (pl.symAddr "putc_unlocked") (Ctx ∗ ctxOv)
      (putcUnlockedSlowSpec f wend wpos lbf dqLbf ovStk P Q)
  putchar_unlocked_fast_ok : ∀ wend wpos lbf oldB dqLbf,
    AbiCallOk onExit (pl.symAddr "putchar_unlocked") Ctx
      (putcharUnlockedFastSpec (pl.symAddr "__stdout_FILE") wend wpos lbf oldB dqLbf)
  putchar_unlocked_slow_ok : ∀ {ctxOv : SepProp} [SepPersistent ctxOv]
      (wend wpos : BitVec 64) (lbf : BitVec 32) (dqLbf : Dfrac) (ovStk : Nat) (P : SepProp) (Q : BitVec 8 → MachineRegs → SepProp),
    (∀ c8, AbiCallOk onExit (pl.symAddr "__overflow") ctxOv
      { stackNeed := ovStk,
        pre := fun rb => ⌜rb.x0 = pl.symAddr "__stdout_FILE" ∧ rb.x1 = BitVec.zeroExtend 64 c8⌝ ∗
          ptsTo (pl.symAddr "__stdout_FILE" + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗
          ptsTo (pl.symAddr "__stdout_FILE" + 0x90#64) dqLbf (leBytes32 lbf) ∗ P,
        post := fun _ rb' => Q c8 rb' }) →
    AbiCallOk onExit (pl.symAddr "putchar_unlocked") (Ctx ∗ ctxOv)
      (putcharUnlockedSlowSpec (pl.symAddr "__stdout_FILE") wend wpos lbf dqLbf ovStk P Q)

attribute [instance] StdioBufferIface.isPers

/-- Build `StdioBufferIface` from `StdioBufferPlacement`. -/
def mkStdioBufferIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hPl : StdioBufferPlacement pl) : StdioBufferIface onExit pl where
  Ctx := stdioBufferCodeCtx pl
  toread_noflush_ok f st := by
    obtain ⟨hTr, _⟩ := hPl; rw [hTr]
    exact (toread_noflush_atom_ok onExit pl f st).mono_ctx (by unfold stdioBufferCodeCtx; sep_cancel)
  toread_flush_ok f st st1 flushStk P Q hFlush := by
    obtain ⟨hTr, _⟩ := hPl; rw [hTr]
    exact (toread_flush_atom_ok onExit pl f st st1 flushStk P Q hFlush).mono_ctx (by unfold stdioBufferCodeCtx; sep_cancel)
  uflow_fail_ok f trRet trStk P Q hNe hTr := by
    obtain ⟨_, hUf, _, _, _, hvUf, _⟩ := hPl; rw [hUf]
    exact (uflow_fail_atom_ok onExit pl f trRet trStk P Q hNe hvUf hTr).mono_ctx (by unfold stdioBufferCodeCtx; sep_cancel)
  uflow_read_ok f readFn rdRet b dqR trStk rdStk P M Q hTr hRd := by
    obtain ⟨_, hUf, _, _, _, hvUf, _⟩ := hPl; rw [hUf]
    exact (uflow_read_atom_ok onExit pl f readFn rdRet b dqR trStk rdStk P M Q hvUf hTr hRd).mono_ctx (by unfold stdioBufferCodeCtx; sep_cancel)
  overflow_buf_ok f wend wpos lbf oldB dqLbf := by
    obtain ⟨_, _, hOv, _⟩ := hPl; rw [hOv]
    exact (overflow_buf_atom_ok onExit pl f wend wpos lbf oldB dqLbf).mono_ctx (by unfold stdioBufferCodeCtx; sep_cancel)
  overflow_flush_ok f wend wpos writeFn wRet lbf dqLbf dqW wStk P Q hW := by
    obtain ⟨_, _, hOv, _⟩ := hPl; rw [hOv]
    exact (overflow_flush_atom_ok onExit pl f wend wpos writeFn wRet lbf dqLbf dqW wStk P Q hW).mono_ctx (by unfold stdioBufferCodeCtx; sep_cancel)
  overflow_towrite_fail_ok f wpos twRet twStk P Q hNe hTw := by
    obtain ⟨_, _, hOv, _, _, _, hvOv, _⟩ := hPl; rw [hOv]
    exact (overflow_towrite_fail_atom_ok onExit pl f wpos twRet twStk P Q hNe hvOv hTw).mono_ctx (by unfold stdioBufferCodeCtx; sep_cancel)
  overflow_towrite_buf_ok f wpos wend1 wpos1 lbf oldB dqLbf twStk P Q hTw := by
    obtain ⟨_, _, hOv, _, _, _, hvOv, _⟩ := hPl; rw [hOv]
    exact (overflow_towrite_buf_atom_ok onExit pl f wpos wend1 wpos1 lbf oldB dqLbf twStk P Q hvOv hTw).mono_ctx (by unfold stdioBufferCodeCtx; sep_cancel)
  overflow_towrite_flush_ok f wpos wend1 wpos1 writeFn wRet lbf dqLbf dqW twStk wStk P M Q hTw hW := by
    obtain ⟨_, _, hOv, _, _, _, hvOv, _⟩ := hPl; rw [hOv]
    exact (overflow_towrite_flush_atom_ok onExit pl f wpos wend1 wpos1 writeFn wRet lbf dqLbf dqW twStk wStk P M Q hvOv hTw hW).mono_ctx (by unfold stdioBufferCodeCtx; sep_cancel)
  putc_unlocked_fast_ok f wend wpos lbf oldB dqLbf := by
    obtain ⟨_, _, _, hPc, _⟩ := hPl; rw [hPc]
    exact (putc_unlocked_fast_atom_ok onExit pl f wend wpos lbf oldB dqLbf).mono_ctx (by unfold stdioBufferCodeCtx; sep_cancel)
  putc_unlocked_slow_ok f wend wpos lbf dqLbf ovStk P Q hOv := by
    obtain ⟨_, _, _, hPc, _, _, _, hvPc, _⟩ := hPl; rw [hPc]
    exact (putc_unlocked_slow_atom_ok onExit pl f wend wpos lbf dqLbf ovStk P Q hvPc hOv).mono_ctx (by unfold stdioBufferCodeCtx; sep_cancel)
  putchar_unlocked_fast_ok wend wpos lbf oldB dqLbf := by
    obtain ⟨_, _, _, _, hPch, _⟩ := hPl; rw [hPch]
    exact (putchar_unlocked_fast_atom_ok onExit pl wend wpos lbf oldB dqLbf).mono_ctx (by unfold stdioBufferCodeCtx; sep_cancel)
  putchar_unlocked_slow_ok wend wpos lbf dqLbf ovStk P Q hOv := by
    obtain ⟨_, _, _, _, hPch, _, _, _, hvPch⟩ := hPl; rw [hPch]
    exact (putchar_unlocked_slow_atom_ok onExit pl wend wpos lbf dqLbf ovStk P Q hvPch hOv).mono_ctx (by unfold stdioBufferCodeCtx; sep_cancel)

theorem mkStdioBufferIface_ctx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hPl : StdioBufferPlacement pl) :
    (mkStdioBufferIface onExit pl hPl).Ctx = stdioBufferCodeCtx pl := by rfl

@[fn_spec "__toread"]
theorem toread_noflush_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (f : BitVec 64) (st : MuslFileState)
    (hsym : pl.symAddr "__toread" = pl.atomAddr toreadAtom.id) :
    AbiCallOk onExit (pl.symAddr "__toread")
      (CodeAtomLoaded toreadAtom pl) (toreadNoFlushSpec f st) := by
  rw [hsym]; exact toread_noflush_atom_ok onExit pl f st

@[fn_spec "__toread"]
theorem toread_flush_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxW : SepProp} [SepPersistent ctxW]
    (f : BitVec 64) (st st1 : MuslFileState) (flushStk : Nat) (P Q : SepProp)
    (hsym : pl.symAddr "__toread" = pl.atomAddr toreadAtom.id)
    (hW : AbiCallOk onExit st.writeFn ctxW
      { stackNeed := flushStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = 0#64 ∧ rb.x2 = 0#64⌝ ∗
          muslFilePtsTo f .full { st with mode := (st.mode - 1#32) ||| st.mode } ∗ P,
        post := fun _ _ => muslFilePtsTo f .full st1 ∗ Q }) :
    AbiCallOk onExit (pl.symAddr "__toread")
      (CodeAtomLoaded toreadAtom pl ∗ ctxW) (toreadFlushSpec f st st1 flushStk P Q) := by
  rw [hsym]; exact toread_flush_atom_ok onExit pl f st st1 flushStk P Q hW

@[fn_spec "__uflow"]
theorem uflow_fail_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxTr : SepProp} [SepPersistent ctxTr]
    (f trRet : BitVec 64) (trStk : Nat) (P Q : SepProp)
    (hNe : BitVec.truncate 32 trRet ≠ 0#32)
    (hsym : pl.symAddr "__uflow" = pl.atomAddr uflowAtom.id)
    (hvUf : pl.veneerAt uflowAtom.id 16 = none)
    (hTr : AbiCallOk onExit (pl.symAddr "__toread") ctxTr
      { stackNeed := trStk, pre := fun rb => ⌜rb.x0 = f⌝ ∗ P, post := fun _ rb' => ⌜rb'.x0 = trRet⌝ ∗ Q }) :
    AbiCallOk onExit (pl.symAddr "__uflow")
      (CodeAtomLoaded uflowAtom pl ∗ ctxTr) (uflowToreadFailSpec f trStk P Q) := by
  rw [hsym]; exact uflow_fail_atom_ok onExit pl f trRet trStk P Q hNe hvUf hTr

@[fn_spec "__uflow"]
theorem uflow_read_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxTr ctxRd : SepProp} [SepPersistent ctxTr] [SepPersistent ctxRd]
    (f readFn rdRet : BitVec 64) (b : BitVec 8) (dqR : Dfrac) (trStk rdStk : Nat) (P M Q : SepProp)
    (hsym : pl.symAddr "__uflow" = pl.atomAddr uflowAtom.id)
    (hvUf : pl.veneerAt uflowAtom.id 16 = none)
    (hTr : AbiCallOk onExit (pl.symAddr "__toread") ctxTr
      { stackNeed := trStk, pre := fun rb => ⌜rb.x0 = f⌝ ∗ P,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = 0#32⌝ ∗ ptsTo (f + 0x40#64) dqR (leBytes64 readFn) ∗ M })
    (hRd : ∀ (bufPtr : BitVec 64),
      AbiCallOk onExit readFn ctxRd
        { stackNeed := rdStk,
          pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = bufPtr ∧ rb.x2 = 1#64⌝ ∗ ptsToUninit bufPtr 1 ∗ M,
          post := fun _ rb' => ⌜rb'.x0 = rdRet⌝ ∗
            (if rdRet = 1#64 then ptsTo bufPtr .full [b] else ptsToUninit bufPtr 1) ∗ Q }) :
    AbiCallOk onExit (pl.symAddr "__uflow")
      (CodeAtomLoaded uflowAtom pl ∗ ctxTr ∗ ctxRd)
      (uflowReadSpec f readFn rdRet b dqR trStk rdStk P Q) := by
  rw [hsym]; exact uflow_read_atom_ok onExit pl f readFn rdRet b dqR trStk rdStk P M Q hvUf hTr hRd

@[fn_spec "__overflow"]
theorem overflow_buf_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (f wend wpos : BitVec 64) (lbf : BitVec 32) (oldB : BitVec 8) (dqLbf : Dfrac)
    (hsym : pl.symAddr "__overflow" = pl.atomAddr overflowAtom.id) :
    AbiCallOk onExit (pl.symAddr "__overflow")
      (CodeAtomLoaded overflowAtom pl) (overflowBufSpec f wend wpos lbf oldB dqLbf) := by
  rw [hsym]; exact overflow_buf_atom_ok onExit pl f wend wpos lbf oldB dqLbf

@[fn_spec "__overflow"]
theorem overflow_flush_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxW : SepProp} [SepPersistent ctxW]
    (f wend wpos writeFn wRet : BitVec 64) (lbf : BitVec 32) (dqLbf dqW : Dfrac)
    (wStk : Nat) (P : SepProp) (Q : BitVec 8 → SepProp)
    (hsym : pl.symAddr "__overflow" = pl.atomAddr overflowAtom.id)
    (hW : ∀ (c8 : BitVec 8) (bufPtr : BitVec 64),
      AbiCallOk onExit writeFn ctxW
        { stackNeed := wStk,
          pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = bufPtr ∧ rb.x2 = 1#64⌝ ∗ ptsTo bufPtr .full [c8] ∗
            ptsTo (f + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗
            ptsTo (f + 0x48#64) dqW (leBytes64 writeFn) ∗ ptsTo (f + 0x90#64) dqLbf (leBytes32 lbf) ∗ P,
          post := fun _ rb' => ⌜rb'.x0 = wRet⌝ ∗ ptsTo bufPtr .full [c8] ∗ Q c8 }) :
    AbiCallOk onExit (pl.symAddr "__overflow")
      (CodeAtomLoaded overflowAtom pl ∗ ctxW)
      (overflowFlushSpec f wend wpos writeFn wRet lbf dqLbf dqW wStk P Q) := by
  rw [hsym]; exact overflow_flush_atom_ok onExit pl f wend wpos writeFn wRet lbf dqLbf dqW wStk P Q hW

@[fn_spec "__overflow"]
theorem overflow_towrite_fail_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxTw : SepProp} [SepPersistent ctxTw]
    (f wpos twRet : BitVec 64) (twStk : Nat) (P Q : SepProp)
    (hNe : BitVec.truncate 32 twRet ≠ 0#32)
    (hsym : pl.symAddr "__overflow" = pl.atomAddr overflowAtom.id)
    (hvOv : pl.veneerAt overflowAtom.id 72 = none)
    (hTw : AbiCallOk onExit (pl.symAddr "__towrite") ctxTw
      { stackNeed := twStk, pre := fun rb => ⌜rb.x0 = f⌝ ∗ ptsTo (f + 0x20#64) .full (leBytes64 0#64 ++ leBytes64 wpos) ∗ P,
        post := fun _ rb' => ⌜rb'.x0 = twRet⌝ ∗ Q }) :
    AbiCallOk onExit (pl.symAddr "__overflow")
      (CodeAtomLoaded overflowAtom pl ∗ ctxTw) (overflowTowriteFailSpec f wpos twStk P Q) := by
  rw [hsym]; exact overflow_towrite_fail_atom_ok onExit pl f wpos twRet twStk P Q hNe hvOv hTw

@[fn_spec "putc_unlocked"]
theorem putc_unlocked_fast_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (f wend wpos : BitVec 64) (lbf : BitVec 32) (oldB : BitVec 8) (dqLbf : Dfrac)
    (hsym : pl.symAddr "putc_unlocked" = pl.atomAddr iO_putc_unlockedAtom.id) :
    AbiCallOk onExit (pl.symAddr "putc_unlocked")
      (CodeAtomLoaded iO_putc_unlockedAtom pl) (putcUnlockedFastSpec f wend wpos lbf oldB dqLbf) := by
  rw [hsym]; exact putc_unlocked_fast_atom_ok onExit pl f wend wpos lbf oldB dqLbf

@[fn_spec "putc_unlocked"]
theorem putc_unlocked_slow_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxOv : SepProp} [SepPersistent ctxOv]
    (f wend wpos : BitVec 64) (lbf : BitVec 32) (dqLbf : Dfrac)
    (ovStk : Nat) (P : SepProp) (Q : BitVec 8 → MachineRegs → SepProp)
    (hsym : pl.symAddr "putc_unlocked" = pl.atomAddr iO_putc_unlockedAtom.id)
    (hvPc : pl.veneerAt iO_putc_unlockedAtom.id 60 = none)
    (hOv : ∀ c8, AbiCallOk onExit (pl.symAddr "__overflow") ctxOv
      { stackNeed := ovStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = BitVec.zeroExtend 64 c8⌝ ∗
          ptsTo (f + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗
          ptsTo (f + 0x90#64) dqLbf (leBytes32 lbf) ∗ P,
        post := fun _ rb' => Q c8 rb' }) :
    AbiCallOk onExit (pl.symAddr "putc_unlocked")
      (CodeAtomLoaded iO_putc_unlockedAtom pl ∗ ctxOv)
      (putcUnlockedSlowSpec f wend wpos lbf dqLbf ovStk P Q) := by
  rw [hsym]; exact putc_unlocked_slow_atom_ok onExit pl f wend wpos lbf dqLbf ovStk P Q hvPc hOv

@[fn_spec "putchar_unlocked"]
theorem putchar_unlocked_fast_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (wend wpos : BitVec 64) (lbf : BitVec 32) (oldB : BitVec 8) (dqLbf : Dfrac)
    (hsym : pl.symAddr "putchar_unlocked" = pl.atomAddr putchar_unlockedAtom.id) :
    AbiCallOk onExit (pl.symAddr "putchar_unlocked")
      (CodeAtomLoaded putchar_unlockedAtom pl)
      (putcharUnlockedFastSpec (pl.symAddr "__stdout_FILE") wend wpos lbf oldB dqLbf) := by
  rw [hsym]; exact putchar_unlocked_fast_atom_ok onExit pl wend wpos lbf oldB dqLbf

@[fn_spec "putchar_unlocked"]
theorem putchar_unlocked_slow_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxOv : SepProp} [SepPersistent ctxOv]
    (wend wpos : BitVec 64) (lbf : BitVec 32) (dqLbf : Dfrac)
    (ovStk : Nat) (P : SepProp) (Q : BitVec 8 → MachineRegs → SepProp)
    (hsym : pl.symAddr "putchar_unlocked" = pl.atomAddr putchar_unlockedAtom.id)
    (hvPch : pl.veneerAt putchar_unlockedAtom.id 64 = none)
    (hOv : ∀ c8, AbiCallOk onExit (pl.symAddr "__overflow") ctxOv
      { stackNeed := ovStk,
        pre := fun rb => ⌜rb.x0 = pl.symAddr "__stdout_FILE" ∧ rb.x1 = BitVec.zeroExtend 64 c8⌝ ∗
          ptsTo (pl.symAddr "__stdout_FILE" + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗
          ptsTo (pl.symAddr "__stdout_FILE" + 0x90#64) dqLbf (leBytes32 lbf) ∗ P,
        post := fun _ rb' => Q c8 rb' }) :
    AbiCallOk onExit (pl.symAddr "putchar_unlocked")
      (CodeAtomLoaded putchar_unlockedAtom pl ∗ ctxOv)
      (putcharUnlockedSlowSpec (pl.symAddr "__stdout_FILE") wend wpos lbf dqLbf ovStk P Q) := by
  rw [hsym]; exact putchar_unlocked_slow_atom_ok onExit pl wend wpos lbf dqLbf ovStk P Q hvPch hOv

@[fn_spec "__overflow"]
theorem overflow_towrite_buf_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxTw : SepProp} [SepPersistent ctxTw]
    (hPl : StdioBufferPlacement pl)
    (f wpos wend1 wpos1 : BitVec 64) (lbf : BitVec 32) (oldB : BitVec 8) (dqLbf : Dfrac)
    (twStk : Nat) (P Q : SepProp)
    (hTw : AbiCallOk onExit (pl.symAddr "__towrite") ctxTw
      { stackNeed := twStk,
        pre := fun rb => ⌜rb.x0 = f⌝ ∗ ptsTo (f + 0x20#64) .full (leBytes64 0#64 ++ leBytes64 wpos) ∗
          ptsTo (f + 0x90#64) dqLbf (leBytes32 lbf) ∗ P,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = 0#32⌝ ∗
          ptsTo (f + 0x20#64) .full (leBytes64 wend1 ++ leBytes64 wpos1) ∗
          ptsTo (f + 0x90#64) dqLbf (leBytes32 lbf) ∗ Q }) :
    AbiCallOk onExit (pl.symAddr "__overflow") (stdioBufferCodeCtx pl ∗ ctxTw)
      (overflowTowriteBufSpec f wpos wend1 wpos1 lbf oldB dqLbf twStk P Q) := by
  obtain ⟨_, _, hOv, _, _, _, hvOv, _⟩ := hPl; rw [hOv]
  exact (overflow_towrite_buf_full_ok onExit pl f wpos wend1 wpos1 lbf oldB dqLbf twStk P Q hvOv hTw).mono_ctx
    (by unfold stdioBufferCodeCtx; sep_cancel)

@[fn_spec "__overflow"]
theorem overflow_towrite_flush_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxTw ctxW : SepProp} [SepPersistent ctxTw] [SepPersistent ctxW]
    (hPl : StdioBufferPlacement pl)
    (f wpos wend1 wpos1 writeFn wRet : BitVec 64) (lbf : BitVec 32)
    (dqLbf dqW : Dfrac) (twStk wStk : Nat) (P M : SepProp) (Q : BitVec 8 → SepProp)
    (hTw : AbiCallOk onExit (pl.symAddr "__towrite") ctxTw
      { stackNeed := twStk,
        pre := fun rb => ⌜rb.x0 = f⌝ ∗ ptsTo (f + 0x20#64) .full (leBytes64 0#64 ++ leBytes64 wpos) ∗
          ptsTo (f + 0x48#64) dqW (leBytes64 writeFn) ∗ ptsTo (f + 0x90#64) dqLbf (leBytes32 lbf) ∗ P,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = 0#32⌝ ∗
          ptsTo (f + 0x20#64) .full (leBytes64 wend1 ++ leBytes64 wpos1) ∗
          ptsTo (f + 0x48#64) dqW (leBytes64 writeFn) ∗ ptsTo (f + 0x90#64) dqLbf (leBytes32 lbf) ∗ M })
    (hW : ∀ (c8 : BitVec 8) (bufPtr : BitVec 64),
      AbiCallOk onExit writeFn ctxW
        { stackNeed := wStk,
          pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = bufPtr ∧ rb.x2 = 1#64⌝ ∗
            ptsTo bufPtr .full [c8] ∗
            ptsTo (f + 0x20#64) .full (leBytes64 wend1 ++ leBytes64 wpos1) ∗
            ptsTo (f + 0x48#64) dqW (leBytes64 writeFn) ∗
            ptsTo (f + 0x90#64) dqLbf (leBytes32 lbf) ∗ M,
          post := fun _ rb' => ⌜rb'.x0 = wRet⌝ ∗ ptsTo bufPtr .full [c8] ∗ Q c8 }) :
    AbiCallOk onExit (pl.symAddr "__overflow") (stdioBufferCodeCtx pl ∗ ctxTw ∗ ctxW)
      (overflowTowriteFlushSpec f wpos wend1 wpos1 writeFn wRet lbf dqLbf dqW twStk wStk P Q) := by
  obtain ⟨_, _, hOv, _, _, _, hvOv, _⟩ := hPl; rw [hOv]
  exact (overflow_towrite_flush_full_ok onExit pl f wpos wend1 wpos1 writeFn wRet lbf dqLbf dqW twStk wStk P M Q hvOv hTw hW).mono_ctx
    (by unfold stdioBufferCodeCtx; sep_cancel)

end

end VerifiedLibraries.MuslRust

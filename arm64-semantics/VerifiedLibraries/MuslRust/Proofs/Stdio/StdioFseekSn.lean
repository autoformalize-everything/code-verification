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
# Musl `__fseeko_unlocked`, `__fseeko`, `sn_write`, and `__shgetc` Machine Proofs

Placement-generic AtomSep specifications and proofs for 4 musl 1.2.5 stdio routines:
- `__fseeko_unlocked` (55 insns, 48B stack): seeks with optional write-buffer flush and `SEEK_CUR` read-buffer offset adjustment
- `__fseeko` (25 insns, 48B stack): unlocked tail-call or lock/unlock wrapper around `__fseeko_unlocked`
- `sn_write` (44 insns, 64B stack): `vsnprintf` cookie writer with `memcpy` + NUL termination
- `__shgetc` (42 insns, 32B stack): scan-helper refill via `__uflow` (unbounded `shlim = 0` success & EOF)
-/

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure

namespace VerifiedLibraries.MuslRust

/-! ## 1. Pure Helpers & Public Specifications -/

public section

/-- Effective seek offset passed to `f->seek` by `__fseeko_unlocked(f, off, whence)`. -/
@[expose] def fseekoAdjOff (off : BitVec 64) (whence : BitVec 32) (rpos rend : BitVec 64) : BitVec 64 :=
  if whence = 1#32 ∧ rend ≠ 0#64 then off - (rend - rpos) else off

/-- `__fseeko_unlocked(f, off, whence)` when `whence ≤ 2` and `wpos = wbase` (no write flush needed). -/
@[expose] def fseekoUnlockedNoFlushSpec (f off seekFn seekRet : BitVec 64) (whence flags : BitVec 32)
    (rpos rend wend wpos : BitVec 64) (dqSeek : Dfrac) (seekStk : Nat) (P Q : SepProp) : AbiSpec :=
  { stackNeed := 48 + seekStk,
    pre := fun rb =>
      ⌜rb.x0 = f ∧ rb.x1 = off ∧ BitVec.truncate 32 rb.x2 = whence ∧ whence ≤ 2#32⌝ ∗
      ptsTo f .full (leBytes32 flags) ∗
      ptsTo (f + 0x08#64) .full (leBytes64 rpos ++ leBytes64 rend) ∗
      ptsTo (f + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗
      ptsTo (f + 0x38#64) .full (leBytes64 wpos) ∗
      ptsTo (f + 0x50#64) dqSeek (leBytes64 seekFn) ∗ P,
    post := fun _ rb' =>
      if seekRet.getLsbD 63 then
        ⌜rb'.x0 = 0xffffffff#64⌝ ∗
        ptsTo f .full (leBytes32 flags) ∗
        ptsTo (f + 0x08#64) .full (leBytes64 rpos ++ leBytes64 rend) ∗
        ptsTo (f + 0x20#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
        ptsTo (f + 0x38#64) .full (leBytes64 0#64) ∗
        ptsTo (f + 0x50#64) dqSeek (leBytes64 seekFn) ∗ Q
      else
        ⌜rb'.x0 = 0#64⌝ ∗
        ptsTo f .full (leBytes32 (flags &&& 0xffffffef#32)) ∗
        ptsTo (f + 0x08#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
        ptsTo (f + 0x20#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
        ptsTo (f + 0x38#64) .full (leBytes64 0#64) ∗
        ptsTo (f + 0x50#64) dqSeek (leBytes64 seekFn) ∗ Q }

/-- `__fseeko(f, off, whence)` unlocked tail-call path (`f->lock < 0`). -/
@[expose] def fseekoUnlockedTailSpec (f off : BitVec 64) (whence lock : BitVec 32)
    (dqLock : Dfrac) (uStk : Nat) (P : SepProp) (Q : MachineRegs → SepProp) : AbiSpec :=
  { stackNeed := uStk,
    pre := fun rb =>
      ⌜rb.x0 = f ∧ rb.x1 = off ∧ BitVec.truncate 32 rb.x2 = whence ∧ lock.toInt < 0⌝ ∗
      ptsTo (f + 0x8c#64) dqLock (leBytes32 lock) ∗ P,
    post := fun _ rb' => Q rb' }

/-- `__fseeko(f, off, whence)` locked path (`f->lock ≥ 0`): locks, seeks, unlocks if needed. -/
@[expose] def fseekoLockedSpec (f off : BitVec 64) (whence lock ret : BitVec 32)
    (lkStk uStk ulkStk : Nat) (P Q : SepProp) : AbiSpec :=
  { stackNeed := 48 + max lkStk (max uStk ulkStk),
    pre := fun rb =>
      ⌜rb.x0 = f ∧ rb.x1 = off ∧ BitVec.truncate 32 rb.x2 = whence ∧ 0 ≤ lock.toInt⌝ ∗
      ptsTo (f + 0x8c#64) .full (leBytes32 lock) ∗ P,
    post := fun _ rb' => ⌜rb'.x0 = BitVec.zeroExtend 64 ret⌝ ∗ Q }

/-- `sn_write(f, s, l)` for a cookie `{ dst, rem }` when `wpos = wbase` (empty FILE write buffer)
    and `k = min(l, rem)`: copies `k` bytes from `s` into `dst`, writes NUL at `dst + k`,
    resets `wpos = wbase = buf`, and returns `l`. -/
@[expose] def snWriteSpec (f s cookie dst rem wpos buf : BitVec 64)
    (src dstOld : List (BitVec 8)) (oldNul : BitVec 8) (dqS dqCk dqBuf : Dfrac) (mcStk : Nat) : AbiSpec :=
  let k : Nat := min src.length rem.toNat
  { stackNeed := 64 + mcStk,
    pre := fun rb =>
      ⌜rb.x0 = f ∧ rb.x1 = s ∧ rb.x2 = BitVec.ofNat 64 src.length ∧
        src.length < 2 ^ 64 ∧ dstOld.length = k⌝ ∗
      ptsTo (f + 0x28#64) .full (leBytes64 wpos) ∗
      ptsTo (f + 0x38#64) .full (leBytes64 wpos) ∗
      ptsTo (f + 0x58#64) dqBuf (leBytes64 buf) ∗
      ptsTo (f + 0x98#64) dqCk (leBytes64 cookie) ∗
      ptsTo cookie .full (leBytes64 dst ++ leBytes64 rem) ∗
      ptsTo s dqS src ∗
      ptsTo dst .full dstOld ∗
      ptsTo (dst + BitVec.ofNat 64 k) .full [oldNul],
    post := fun _ rb' =>
      ⌜rb'.x0 = BitVec.ofNat 64 src.length⌝ ∗
      ptsTo (f + 0x28#64) .full (leBytes64 buf) ∗
      ptsTo (f + 0x38#64) .full (leBytes64 buf) ∗
      ptsTo (f + 0x58#64) dqBuf (leBytes64 buf) ∗
      ptsTo (f + 0x98#64) dqCk (leBytes64 cookie) ∗
      ptsTo cookie .full (leBytes64 (dst + BitVec.ofNat 64 k) ++ leBytes64 (rem - BitVec.ofNat 64 k)) ∗
      ptsTo s dqS src ∗
      ptsTo dst .full (src.take k) ∗
      ptsTo (dst + BitVec.ofNat 64 k) .full [0#8] }

/-- `__shgetc(f)` when `shlim = 0` (unbounded scan), `__uflow(f)` returns `ufRet ≥ 0`, and `buf < rpos1` (no pushback write needed). -/
@[expose] def shgetcUnboundedOkSpec (f rpos0 buf0 shcnt0 rpos1 rend1 buf1 oldShend : BitVec 64)
    (ufRet : BitVec 32) (ufStk : Nat) (P Q : SepProp) : AbiSpec :=
  let cnt := (rpos0 - buf0) + shcnt0
  { stackNeed := 32 + ufStk,
    pre := fun rb =>
      ⌜rb.x0 = f ∧ 0 ≤ ufRet.toInt ∧ buf1 < rpos1⌝ ∗
      ptsTo (f + 0x08#64) .full (leBytes64 rpos0) ∗
      ptsTo (f + 0x58#64) .full (leBytes64 buf0) ∗
      ptsTo (f + 0xb8#64) .full (leBytes64 oldShend) ∗
      ptsTo (f + 0xc0#64) .full (leBytes64 0#64 ++ leBytes64 shcnt0) ∗ P,
    post := fun _ rb' =>
      ⌜rb'.x0 = BitVec.zeroExtend 64 ufRet⌝ ∗
      ptsTo (f + 0x08#64) .full (leBytes64 rpos1 ++ leBytes64 rend1) ∗
      ptsTo (f + 0x58#64) .full (leBytes64 buf1) ∗
      ptsTo (f + 0xb8#64) .full (leBytes64 rend1) ∗
      ptsTo (f + 0xc0#64) .full (leBytes64 0#64 ++ leBytes64 ((buf1 - rpos1) + (cnt + 1#64))) ∗ Q }

/-- `__shgetc(f)` when `shlim = 0` and `__uflow(f)` returns EOF (`ufRet < 0`). -/
@[expose] def shgetcUnboundedEofSpec (f rpos0 buf0 shcnt0 rpos1 buf1 oldShend : BitVec 64)
    (ufRet : BitVec 32) (ufStk : Nat) (P Q : SepProp) : AbiSpec :=
  let cnt := (rpos0 - buf0) + shcnt0
  { stackNeed := 32 + ufStk,
    pre := fun rb =>
      ⌜rb.x0 = f ∧ ufRet.toInt < 0⌝ ∗
      ptsTo (f + 0x08#64) .full (leBytes64 rpos0) ∗
      ptsTo (f + 0x58#64) .full (leBytes64 buf0) ∗
      ptsTo (f + 0xb8#64) .full (leBytes64 oldShend) ∗
      ptsTo (f + 0xc0#64) .full (leBytes64 0#64 ++ leBytes64 shcnt0) ∗ P,
    post := fun _ rb' =>
      ⌜rb'.x0 = 0xffffffff#64⌝ ∗
      ptsTo (f + 0x08#64) .full (leBytes64 rpos1) ∗
      ptsTo (f + 0x58#64) .full (leBytes64 buf1) ∗
      ptsTo (f + 0xb8#64) .full (leBytes64 rpos1) ∗
      ptsTo (f + 0xc0#64) .full (leBytes64 0xffffffffffffffff#64 ++ leBytes64 ((buf1 - rpos1) + cnt)) ∗ Q }

end

/-! ## 2. Private Helpers -/

private theorem leBytes32_len_fs (v : BitVec 32) : (leBytes32 v).length = 4 := by
  simp [leBytes32]

private theorem leBytes64_len_fs (v : BitVec 64) : (leBytes64 v).length = 8 := by
  simp [leBytes64]

private theorem leBytes64_pair_len_fs (a b : BitVec 64) : (leBytes64 a ++ leBytes64 b).length = 16 := by
  simp [leBytes64]

private theorem split_ptsTo_8_8_fs (a : BitVec 64) (x y : BitVec 64) :
    ptsTo a .full (leBytes64 x ++ leBytes64 y) ⊢
      ptsTo a .full (leBytes64 x) ∗ ptsTo (a + 8#64) .full (leBytes64 y) := by
  have h := ptsTo_append (addr := a) (dq := .full) (bs1 := leBytes64 x) (bs2 := leBytes64 y) (by simp [leBytes64])
  rw [h, leBytes64_len_fs]; exact Entails.rfl

private theorem merge_ptsTo_8_8_fs (a : BitVec 64) (x y : BitVec 64) :
    ptsTo a .full (leBytes64 x) ∗ ptsTo (a + 8#64) .full (leBytes64 y) ⊢
      ptsTo a .full (leBytes64 x ++ leBytes64 y) := by
  have h := ptsTo_append (addr := a) (dq := .full) (bs1 := leBytes64 x) (bs2 := leBytes64 y) (by simp [leBytes64])
  rw [h, leBytes64_len_fs]; exact Entails.rfl

private theorem split_ptsToUninit_32_fs (base : BitVec 64) :
    ptsToUninit base 32 ⊢ ptsToUninit base 16 ∗ ptsToUninit (base + 16#64) 16 := by
  have h1 := ptsToUninit_split base 16 16 (by decide)
  rw [show (32 : Nat) = 16 + 16 from rfl, h1]; exact Entails.rfl

private theorem split_ptsToUninit_48_fs (base : BitVec 64) :
    ptsToUninit base 48 ⊢
      ptsToUninit base 16 ∗ ptsToUninit (base + 16#64) 16 ∗
      ptsToUninit (base + 32#64) 8 ∗ ptsToUninit (base + 40#64) 8 := by
  have h1 := ptsToUninit_split base 16 32 (by decide)
  have h2 := ptsToUninit_split (base + 16#64) 16 16 (by decide)
  have h3 := ptsToUninit_split (base + 32#64) 8 8 (by decide)
  have ha1 : base + 16#64 + BitVec.ofNat 64 16 = base + 32#64 := by bv_omega
  have ha2 : base + 32#64 + BitVec.ofNat 64 8 = base + 40#64 := by bv_omega
  rw [ha1] at h2; rw [ha2] at h3
  rw [show (48 : Nat) = 16 + 32 from rfl, h1, show (32 : Nat) = 16 + 16 from rfl, h2,
      show (16 : Nat) = 8 + 8 from rfl, h3]
  exact Entails.rfl

private theorem split_ptsToUninit_48_3x16_fs (base : BitVec 64) :
    ptsToUninit base 48 ⊢
      ptsToUninit base 16 ∗ ptsToUninit (base + 16#64) 16 ∗ ptsToUninit (base + 32#64) 16 := by
  have h1 := ptsToUninit_split base 16 32 (by decide)
  have h2 := ptsToUninit_split (base + 16#64) 16 16 (by decide)
  have ha1 : base + 16#64 + BitVec.ofNat 64 16 = base + 32#64 := by bv_omega
  rw [ha1] at h2
  rw [show (48 : Nat) = 16 + 32 from rfl, h1, show (32 : Nat) = 16 + 16 from rfl, h2]
  exact Entails.rfl

private theorem split_ptsToUninit_64_fs (base : BitVec 64) :
    ptsToUninit base 64 ⊢
      ptsToUninit base 16 ∗ ptsToUninit (base + 16#64) 16 ∗
      ptsToUninit (base + 32#64) 16 ∗ ptsToUninit (base + 48#64) 8 ∗ ptsToUninit (base + 56#64) 8 := by
  have h1 := ptsToUninit_split base 16 48 (by decide)
  have h2 := ptsToUninit_split (base + 16#64) 16 32 (by decide)
  have h3 := ptsToUninit_split (base + 32#64) 16 16 (by decide)
  have h4 := ptsToUninit_split (base + 48#64) 8 8 (by decide)
  have ha1 : base + 16#64 + BitVec.ofNat 64 16 = base + 32#64 := by bv_omega
  have ha2 : base + 32#64 + BitVec.ofNat 64 16 = base + 48#64 := by bv_omega
  have ha3 : base + 48#64 + BitVec.ofNat 64 8 = base + 56#64 := by bv_omega
  rw [ha1] at h2; rw [ha2] at h3; rw [ha3] at h4
  have heq : ptsToUninit base 64 =
      (ptsToUninit base 16 ∗ ptsToUninit (base + 16#64) 16 ∗
       ptsToUninit (base + 32#64) 16 ∗ ptsToUninit (base + 48#64) 8 ∗ ptsToUninit (base + 56#64) 8) :=
    calc ptsToUninit base 64 = ptsToUninit base (16 + 48) := rfl
      _ = (ptsToUninit base 16 ∗ ptsToUninit (base + 16#64) (16 + 32)) := h1
      _ = (ptsToUninit base 16 ∗ (ptsToUninit (base + 16#64) 16 ∗ ptsToUninit (base + 32#64) (16 + 16))) := by rw [h2]
      _ = (ptsToUninit base 16 ∗ (ptsToUninit (base + 16#64) 16 ∗ (ptsToUninit (base + 32#64) 16 ∗ ptsToUninit (base + 48#64) (8 + 8)))) := by rw [h3]
      _ = (ptsToUninit base 16 ∗ ptsToUninit (base + 16#64) 16 ∗
           ptsToUninit (base + 32#64) 16 ∗ ptsToUninit (base + 48#64) 8 ∗ ptsToUninit (base + 56#64) 8) := by rw [h4]
  rw [heq]; exact Entails.rfl

private theorem bit31_of_lt_zero_fs (v : BitVec 32) (hlt : v.toInt < 0) :
    (BitVec.zeroExtend 64 v).getLsbD 31 = true := by
  have hb : (BitVec.zeroExtend 64 v).getLsbD 31 = v.msb := by
    simp [BitVec.zeroExtend, BitVec.msb_eq_getLsbD_last]
  rw [hb, BitVec.msb_eq_toInt]; exact decide_eq_true hlt

private theorem bit31_of_ge_zero_fs (v : BitVec 32) (hge : 0 ≤ v.toInt) :
    (BitVec.zeroExtend 64 v).getLsbD 31 = false := by
  have hb : (BitVec.zeroExtend 64 v).getLsbD 31 = v.msb := by
    simp [BitVec.zeroExtend, BitVec.msb_eq_getLsbD_last]
  rw [hb, BitVec.msb_eq_toInt]; exact decide_eq_false (by omega)

private theorem bit31_trunc32_of_ge_zero_fs (x : BitVec 64) (v : BitVec 32)
    (ht : BitVec.truncate 32 x = v) (hge : 0 ≤ v.toInt) :
    x.getLsbD 31 = false := by
  have hmsb : v.msb = false := by rw [BitVec.msb_eq_toInt]; exact decide_eq_false (by omega)
  have h31 : v.getLsbD 31 = false := by simpa [BitVec.msb_eq_getLsbD_last] using hmsb
  have hxeq : (BitVec.truncate 32 x).getLsbD 31 = x.getLsbD 31 := by simp [BitVec.truncate]
  rw [← hxeq, ht]; exact h31

private theorem bit31_trunc32_of_lt_zero_fs (x : BitVec 64) (v : BitVec 32)
    (ht : BitVec.truncate 32 x = v) (hlt : v.toInt < 0) :
    x.getLsbD 31 = true := by
  have hmsb : v.msb = true := by rw [BitVec.msb_eq_toInt]; exact decide_eq_true hlt
  have h31 : v.getLsbD 31 = true := by simpa [BitVec.msb_eq_getLsbD_last] using hmsb
  have hxeq : (BitVec.truncate 32 x).getLsbD 31 = x.getLsbD 31 := by simp [BitVec.truncate]
  rw [← hxeq, ht]; exact h31

private theorem mov_w_zext32_fs (v : BitVec 32) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 v)) =
      BitVec.zeroExtend 64 v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.truncate, BitVec.zeroExtend, hi]

private theorem mov_w_trunc32_fs (v : BitVec 64) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 (BitVec.truncate 32 v))) =
      BitVec.zeroExtend 64 (BitVec.truncate 32 v) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.truncate, BitVec.zeroExtend, hi]

private theorem and_clear_eof_fs (flags : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 flags &&& 18446744004990074863#64) = flags &&& 0xffffffef#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi64 : i < 64 := by omega
  have hbit : (18446744004990074863#64 : BitVec 64).getLsbD i = (0xffffffef#32 : BitVec 32).getLsbD i := by
    have : ∀ j : Fin 32, (18446744004990074863#64 : BitVec 64).getLsbD j.val = (0xffffffef#32 : BitVec 32).getLsbD j.val := by decide
    exact this ⟨i, hi⟩
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
    hi, hi64, decide_true, Bool.true_and, hbit]

/-! ## 3. Machine-Code Proofs -/

private theorem fseeko_unlocked_noflush_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxSeek : SepProp} [SepPersistent ctxSeek]
    (f off seekFn seekRet : BitVec 64) (whence flags : BitVec 32)
    (rpos rend wend wpos : BitVec 64) (dqSeek : Dfrac) (seekStk : Nat) (P Q : SepProp)
    (hSeek : AbiCallOk onExit seekFn ctxSeek
      { stackNeed := seekStk,
        pre := fun rb =>
          ⌜rb.x0 = f ∧ rb.x1 = fseekoAdjOff off whence rpos rend ∧
            rb.x2 = BitVec.zeroExtend 64 whence⌝ ∗
          ptsTo f .full (leBytes32 flags) ∗
          ptsTo (f + 0x08#64) .full (leBytes64 rpos ++ leBytes64 rend) ∗
          ptsTo (f + 0x20#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
          ptsTo (f + 0x38#64) .full (leBytes64 0#64) ∗
          ptsTo (f + 0x50#64) dqSeek (leBytes64 seekFn) ∗ P,
        post := fun _ rb' =>
          ⌜rb'.x0 = seekRet⌝ ∗
          ptsTo f .full (leBytes32 flags) ∗
          ptsTo (f + 0x08#64) .full (leBytes64 rpos ++ leBytes64 rend) ∗
          ptsTo (f + 0x20#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
          ptsTo (f + 0x38#64) .full (leBytes64 0#64) ∗
          ptsTo (f + 0x50#64) dqSeek (leBytes64 seekFn) ∗ Q }) :
    AbiCallOk onExit (pl.atomAddr fseeko_unlockedAtom.id)
      (CodeAtomLoaded fseeko_unlockedAtom pl ∗ ctxSeek)
      (fseekoUnlockedNoFlushSpec f off seekFn seekRet whence flags rpos rend wend wpos dqSeek seekStk P Q) := by
  intro rb0 cap hsp hcap
  dsimp only [fseekoUnlockedNoFlushSpec] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = f ∧ rb0.x1 = off ∧ BitVec.truncate 32 rb0.x2 = whence ∧ whence ≤ 2#32⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx2, hwle⟩ => ?_)
  have hcap48 : 48 ≤ cap := by omega
  sym_stack_alloc 48
  rw [← hx0, ← hx1] at hSeek ⊢
  refine Reaches.mono_pre
    (P' := (ptsToUninit (rb0.sp - 48#64) 16 ∗ ptsToUninit (rb0.sp - 48#64 + 16#64) 16 ∗
            ptsToUninit (rb0.sp - 48#64 + 32#64) 8 ∗ ptsToUninit (rb0.sp - 48#64 + 40#64) 8) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono (split_ptsToUninit_48_fs (rb0.sp - 48#64)) Entails.rfl)) ?_
  have hlenFl : (leBytes32 flags).length = 4 := leBytes32_len_fs _
  have hlenRp : (leBytes64 rpos ++ leBytes64 rend).length = 16 := leBytes64_pair_len_fs _ _
  have hlenWp : (leBytes64 wend ++ leBytes64 wpos).length = 16 := leBytes64_pair_len_fs _ _
  have hlenWb : (leBytes64 wpos).length = 8 := leBytes64_len_fs _
  have hlenSk : (leBytes64 seekFn).length = 8 := leBytes64_len_fs _
  have hlenX21 : (leBytes64 rb0.x21).length = 8 := leBytes64_len_fs _
  have h2C : ∀ (rb : MachineRegs),
      rb.x19 = rb0.x0 → rb.x20 = BitVec.zeroExtend 64 whence →
      rb.x21 = fseekoAdjOff rb0.x1 whence rpos rend →
      rb.x29 = rb0.sp - 48#64 → rb.sp = rb0.sp - 48#64 →
      CalleeSavedPreserved { rb0 with x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x29 := rb.x29, sp := rb.sp } rb →
      Reaches onExit (pl.atomAddr fseeko_unlockedAtom.id + 44#64)
        (CodeAtomLoaded fseeko_unlockedAtom pl ∗ ctxSeek ∗ regsOwn rb ∗
         ptsTo (rb0.sp - 48#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
         ptsTo (rb0.sp - 48#64 + 16#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
         ptsTo (rb0.sp - 48#64 + 32#64) .full (leBytes64 rb0.x21) ∗
         ptsToUninit (rb0.sp - 48#64 + 40#64) 8 ∗
         StackBelow (rb0.sp - 48#64) (cap - 48) ∗
         ptsTo rb0.x0 .full (leBytes32 flags) ∗
         ptsTo (rb0.x0 + 0x08#64) .full (leBytes64 rpos ++ leBytes64 rend) ∗
         ptsTo (rb0.x0 + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗
         ptsTo (rb0.x0 + 0x38#64) .full (leBytes64 wpos) ∗
         ptsTo (rb0.x0 + 0x50#64) dqSeek (leBytes64 seekFn) ∗ P)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp cap ∗
          if seekRet.getLsbD 63 then
            ⌜rb'.x0 = 0xffffffff#64⌝ ∗ ptsTo rb0.x0 .full (leBytes32 flags) ∗
            ptsTo (rb0.x0 + 0x08#64) .full (leBytes64 rpos ++ leBytes64 rend) ∗
            ptsTo (rb0.x0 + 0x20#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
            ptsTo (rb0.x0 + 0x38#64) .full (leBytes64 0#64) ∗
            ptsTo (rb0.x0 + 0x50#64) dqSeek (leBytes64 seekFn) ∗ Q
          else
            ⌜rb'.x0 = 0#64⌝ ∗ ptsTo rb0.x0 .full (leBytes32 (flags &&& 0xffffffef#32)) ∗
            ptsTo (rb0.x0 + 0x08#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
            ptsTo (rb0.x0 + 0x20#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
            ptsTo (rb0.x0 + 0x38#64) .full (leBytes64 0#64) ∗
            ptsTo (rb0.x0 + 0x50#64) dqSeek (leBytes64 seekFn) ∗ Q) := by
    intro rb h19 h20 h21 h29 hsprb hcs
    have hrb : rb = { rb with x19 := rb0.x0, x20 := BitVec.zeroExtend 64 whence,
                              x21 := fseekoAdjOff rb0.x1 whence rpos rend,
                              x29 := rb0.sp - 48#64, sp := rb0.sp - 48#64 } := by
      cases rb; dsimp only at h19 h20 h21 h29 hsprb; subst h19 h20 h21 h29 hsprb; rfl
    rw [hrb]
    refine Reaches.mono_pre
      (P' := (ptsTo (rb0.x0 + 0x20#64) .full (leBytes64 wend) ∗
              ptsTo (rb0.x0 + 0x20#64 + 8#64) .full (leBytes64 wpos)) ∗ _)
      (Entails.trans (by sep_perm) (sepConj_mono (split_ptsTo_8_8_fs (rb0.x0 + 0x20#64) wend wpos) Entails.rfl)) ?_
    have h28 : rb0.x0 + 0x20#64 + 8#64 = rb0.x0 + 0x28#64 := by bv_omega
    rw [h28]
    have hlenWpos : (leBytes64 wpos).length = 8 := leBytes64_len_fs _
    sym_step; sym_step; sym_step; sym_step
    have hm := merge_ptsTo_8_8_fs (rb0.x0 + 0x20#64) wend wpos
    rw [h28] at hm
    refine Reaches.mono_pre
      (P' := ptsTo (rb0.x0 + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗ _)
      (Entails.trans (by sep_perm) (sepConj_mono hm Entails.rfl)) ?_
    sym_steps
    rw [mov_w_zext32_fs]
    sym_call hSeek
    refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = seekRet⌝ ∗ _) (by sep_perm)
      (Reaches.pure_left fun hsr => ?_)
    rw [hsr]
    cases hs63 : seekRet.getLsbD 63
    · simp only [Bool.false_eq_true, ↓reduceIte]
      sym_branch
      sym_steps
      rw [and_clear_eof_fs]
      sym_stack_free
      sym_ret
    · simp only [↓reduceIte]
      sym_branch
      sym_steps
      sym_stack_free
      sym_ret
  sym_steps
  rw [hx2]
  have h2 : BitVec.truncate 32 2#64 = 2#32 := by decide
  rw [h2]
  have hnhi : decide (2#32 < whence) = false := decide_eq_false (by bv_omega)
  sym_branch
  sym_steps
  rw [mov_w_trunc32_fs, hx2]
  have h1 : BitVec.truncate 32 1#64 = 1#32 := by decide
  rw [h1]
  by_cases hw1 : whence = 1#32
  · have hweq1 : (whence == 1#32) = true := beq_iff_eq.2 hw1
    sym_branch
    refine Reaches.mono_pre
      (P' := (ptsTo (rb0.x0 + 0x08#64) .full (leBytes64 rpos) ∗
              ptsTo (rb0.x0 + 0x08#64 + 8#64) .full (leBytes64 rend)) ∗ _)
      (Entails.trans (by sep_perm) (sepConj_mono (split_ptsTo_8_8_fs (rb0.x0 + 0x08#64) rpos rend) Entails.rfl)) ?_
    have h10 : rb0.x0 + 0x08#64 + 8#64 = rb0.x0 + 0x10#64 := by bv_omega
    rw [h10]
    have hlenRpos : (leBytes64 rpos).length = 8 := leBytes64_len_fs _
    have hlenRend : (leBytes64 rend).length = 8 := leBytes64_len_fs _
    have hm := merge_ptsTo_8_8_fs (rb0.x0 + 0x08#64) rpos rend
    rw [h10] at hm
    sym_step
    by_cases hr0 : rend = 0#64
    · subst hr0
      sym_step
      refine Reaches.mono_pre
        (P' := ptsTo (rb0.x0 + 0x08#64) .full (leBytes64 rpos ++ leBytes64 0#64) ∗ _)
        (Entails.trans (by sep_perm) (sepConj_mono hm Entails.rfl)) ?_
      refine Reaches.mono_pre (by sep_cancel) (h2C _ ?_ ?_ ?_ ?_ ?_ ?_)
      · rfl
      · rfl
      · simp [fseekoAdjOff, hw1]
      · rfl
      · rfl
      · exact { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x29_eq := rfl, sp_eq := rfl }
    · have hrne : (rend == 0#64) = false := beq_false_of_ne hr0
      sym_branch
      sym_step; sym_step; sym_step; sym_step
      refine Reaches.mono_pre
        (P' := ptsTo (rb0.x0 + 0x08#64) .full (leBytes64 rpos ++ leBytes64 rend) ∗ _)
        (Entails.trans (by sep_perm) (sepConj_mono hm Entails.rfl)) ?_
      refine Reaches.mono_pre (by sep_cancel) (h2C _ ?_ ?_ ?_ ?_ ?_ ?_)
      · rfl
      · rfl
      · simp [fseekoAdjOff, hw1, hr0]
      · rfl
      · rfl
      · exact { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x29_eq := rfl, sp_eq := rfl }
  · have hwne1 : (whence == 1#32) = false := beq_false_of_ne hw1
    sym_branch
    refine Reaches.mono_pre (by sep_cancel) (h2C _ ?_ ?_ ?_ ?_ ?_ ?_)
    · rfl
    · rfl
    · simp [fseekoAdjOff, hw1]
    · rfl
    · rfl
    · exact { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x29_eq := rfl, sp_eq := rfl }

private theorem fseeko_unlocked_tail_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxU : SepProp} [SepPersistent ctxU]
    (f off : BitVec 64) (whence lock : BitVec 32) (dqLock : Dfrac) (uStk : Nat)
    (P : SepProp) (Q : MachineRegs → SepProp)
    (hVen : pl.veneerAt fseekoAtom.id 8 = none)
    (hU : AbiCallOk onExit (pl.symAddr "__fseeko_unlocked") ctxU
      { stackNeed := uStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = off ∧ BitVec.truncate 32 rb.x2 = whence⌝ ∗
          ptsTo (f + 0x8c#64) dqLock (leBytes32 lock) ∗ P,
        post := fun _ rb' => Q rb' }) :
    AbiCallOk onExit (pl.atomAddr fseekoAtom.id)
      (CodeAtomLoaded fseekoAtom pl ∗ ctxU)
      (fseekoUnlockedTailSpec f off whence lock dqLock uStk P Q) := by
  intro rb0 cap hsp hcap
  dsimp only [fseekoUnlockedTailSpec] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = f ∧ rb0.x1 = off ∧ BitVec.truncate 32 rb0.x2 = whence ∧ lock.toInt < 0⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx2, hlt⟩ => ?_)
  rw [← hx0, ← hx1] at hU ⊢
  have hlenLk : (leBytes32 lock).length = 4 := leBytes32_len_fs _
  sym_steps
  have hb31 : (BitVec.zeroExtend 64 lock).getLsbD 31 = true := bit31_of_lt_zero_fs lock hlt
  sym_branch
  sym_step
  let rb1 : MachineRegs := { rb0 with x3 := BitVec.zeroExtend 64 lock }
  have hcs01 : CalleeSavedPreserved rb0 rb1 := {}
  have hUInst := hU rb1 cap hsp hcap
  have hpre : (emp : SepProp) ⊢ ⌜rb1.x0 = rb0.x0 ∧ rb1.x1 = rb0.x1 ∧ BitVec.truncate 32 rb1.x2 = whence⌝ :=
    pure_intro ⟨rfl, rfl, hx2⟩
  refine Reaches.conseq ?_ (fun pc' => ?_) hUInst
  · exact Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
      (Entails.trans (sepConj_mono hpre Entails.rfl) (by dsimp only [rb1]; sep_cancel))
  · refine Entails.trans (by sep_perm) ?_
    refine sepConj_mono Entails.rfl ?_
    refine sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb')
    refine Entails.trans (Q := ⌜CalleeSavedPreserved rb1 rb'⌝ ∗ _) (by sep_perm) ?_
    refine pure_sepConj_elim_left fun hcs1 => ?_
    exact Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
      (Entails.trans (sepConj_mono (pure_intro (CalleeSavedPreserved.trans hcs01 hcs1)) Entails.rfl) (by sep_perm))

private theorem fseeko_locked_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxLk ctxU ctxUlk : SepProp} [SepPersistent ctxLk] [SepPersistent ctxU] [SepPersistent ctxUlk]
    (f off : BitVec 64) (whence lock lkRet ret : BitVec 32)
    (lkStk uStk ulkStk : Nat) (P M1 M2 Q : SepProp)
    (hVenLk : pl.veneerAt fseekoAtom.id 40 = none)
    (hVenU : pl.veneerAt fseekoAtom.id 60 = none)
    (hVenUlk : pl.veneerAt fseekoAtom.id 76 = none)
    (hLk : AbiCallOk onExit (pl.symAddr "__lockfile") ctxLk
      { stackNeed := lkStk,
        pre := fun rb => ⌜rb.x0 = f⌝ ∗ ptsTo (f + 0x8c#64) .full (leBytes32 lock) ∗ P,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = lkRet⌝ ∗ M1 })
    (hU : AbiCallOk onExit (pl.symAddr "__fseeko_unlocked") ctxU
      { stackNeed := uStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = off ∧ rb.x2 = BitVec.zeroExtend 64 whence⌝ ∗ M1,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = ret⌝ ∗ M2 })
    (hUlk : if lkRet ≠ 0#32 then
        AbiCallOk onExit (pl.symAddr "__unlockfile") ctxUlk
          { stackNeed := ulkStk, pre := fun rb => ⌜rb.x0 = f⌝ ∗ M2, post := fun _ _ => Q }
      else (M2 ⊢ Q)) :
    AbiCallOk onExit (pl.atomAddr fseekoAtom.id)
      (CodeAtomLoaded fseekoAtom pl ∗ ctxLk ∗ ctxU ∗ ctxUlk)
      (fseekoLockedSpec f off whence lock ret lkStk uStk ulkStk P Q) := by
  intro rb0 cap hsp hcap
  dsimp only [fseekoLockedSpec] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = f ∧ rb0.x1 = off ∧ BitVec.truncate 32 rb0.x2 = whence ∧ 0 ≤ lock.toInt⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx2, hge⟩ => ?_)
  have hcap48 : 48 ≤ cap := by omega
  rw [← hx0] at hLk hU hUlk ⊢
  rw [← hx1] at hU ⊢
  have hlenLk : (leBytes32 lock).length = 4 := leBytes32_len_fs _
  sym_steps
  have hb31 : (BitVec.zeroExtend 64 lock).getLsbD 31 = false := bit31_of_ge_zero_fs lock hge
  sym_branch
  sym_stack_alloc 48
  refine Reaches.mono_pre
    (P' := (ptsToUninit (rb0.sp - 48#64) 16 ∗ ptsToUninit (rb0.sp - 48#64 + 16#64) 16 ∗
            ptsToUninit (rb0.sp - 48#64 + 32#64) 16) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono (split_ptsToUninit_48_3x16_fs (rb0.sp - 48#64)) Entails.rfl)) ?_
  sym_steps
  rw [mov_w_trunc32_fs, hx2]
  sym_call hLk
  refine Reaches.mono_pre (P' := ⌜BitVec.truncate 32 rb_ret.x0 = lkRet⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hlk => ?_)
  sym_steps
  rw [mov_w_trunc32_fs, hlk, mov_w_zext32_fs]
  sym_call hU
  refine Reaches.mono_pre (P' := ⌜BitVec.truncate 32 rb_ret.x0 = ret⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hret => ?_)
  sym_steps
  rw [mov_w_trunc32_fs, hret]
  by_cases hlk0 : lkRet = 0#32
  · subst hlk0
    rw [ite_eq_right_of_eq_false (h := eq_false (by decide))] at hUlk
    sym_steps
    rw [mov_w_zext32_fs]
    refine Reaches.mono_pre (P' := Q ∗ _)
      (Entails.trans (by sep_perm) (sepConj_mono hUlk Entails.rfl)) ?_
    sym_stack_free
    sym_ret
  · rw [ite_eq_left_of_eq_true (h := eq_true hlk0)] at hUlk
    sym_branch
    · exfalso; simp [hlk0] at hbr
    sym_steps
    sym_call hUlk
    sym_steps
    rw [mov_w_zext32_fs]
    sym_stack_free
    sym_ret

private theorem sn_write_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxMc : SepProp} [SepPersistent ctxMc]
    (f s cookie dst rem wpos buf : BitVec 64)
    (src dstOld : List (BitVec 8)) (oldNul : BitVec 8) (dqS dqCk dqBuf : Dfrac) (mcStk : Nat)
    (hVen : pl.veneerAt sn_writeAtom.id 152 = none)
    (hMc : min src.length rem.toNat ≠ 0 →
      AbiCallOk onExit (pl.symAddr "memcpy") ctxMc
        { stackNeed := mcStk,
          pre := fun rb =>
            ⌜rb.x0 = dst ∧ rb.x1 = s ∧ rb.x2 = BitVec.ofNat 64 (min src.length rem.toNat)⌝ ∗
            ptsTo dst .full dstOld ∗ ptsTo s dqS (src.take (min src.length rem.toNat)),
          post := fun _ _ =>
            ptsTo dst .full (src.take (min src.length rem.toNat)) ∗
            ptsTo s dqS (src.take (min src.length rem.toNat)) }) :
    AbiCallOk onExit (pl.atomAddr sn_writeAtom.id)
      (CodeAtomLoaded sn_writeAtom pl ∗ ctxMc)
      (snWriteSpec f s cookie dst rem wpos buf src dstOld oldNul dqS dqCk dqBuf mcStk) := by
  intro rb0 cap hsp hcap
  dsimp only [snWriteSpec] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = f ∧ rb0.x1 = s ∧ rb0.x2 = BitVec.ofNat 64 src.length ∧
      src.length < 2 ^ 64 ∧ dstOld.length = min src.length rem.toNat⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx2, hlen64, hdstLen⟩ => ?_)
  have hcap64 : 64 ≤ cap := by omega
  sym_stack_alloc 64
  rw [← hx1] at hMc ⊢
  rw [← hx0]
  refine Reaches.mono_pre
    (P' := (ptsToUninit (rb0.sp - 64#64) 16 ∗ ptsToUninit (rb0.sp - 64#64 + 16#64) 16 ∗
            ptsToUninit (rb0.sp - 64#64 + 32#64) 16 ∗ ptsToUninit (rb0.sp - 64#64 + 48#64) 8 ∗
            ptsToUninit (rb0.sp - 64#64 + 56#64) 8) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono (split_ptsToUninit_64_fs (rb0.sp - 64#64)) Entails.rfl)) ?_
  have hlenWp : (leBytes64 wpos).length = 8 := leBytes64_len_fs _
  have hlenCk : (leBytes64 cookie).length = 8 := leBytes64_len_fs _
  have hlenBuf : (leBytes64 buf).length = 8 := leBytes64_len_fs _
  have hlenPair : (leBytes64 dst ++ leBytes64 rem).length = 16 := leBytes64_pair_len_fs _ _
  have hlenX23 : (leBytes64 rb0.x23).length = 8 := leBytes64_len_fs _
  sym_steps
  have h0le : decide (0#64 ≤ rem) = true := decide_eq_true (by bv_omega)
  rw [h0le]
  simp only [↓reduceIte]
  sym_steps
  rw [hx2]
  have hmin : (if decide (BitVec.ofNat 64 src.length ≤ rem) = true then BitVec.ofNat 64 src.length else rem) =
      BitVec.ofNat 64 (min src.length rem.toNat) := by
    by_cases hle : src.length ≤ rem.toNat
    · have hbv : BitVec.ofNat 64 src.length ≤ rem := by
        simp only [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64]; exact hle
      rw [decide_eq_true hbv]; simp [Nat.min_eq_left hle]
    · have hbv : ¬(BitVec.ofNat 64 src.length ≤ rem) := by
        simp only [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64]; exact hle
      rw [decide_eq_false hbv]; simp [Nat.min_eq_right (by omega : rem.toNat ≤ src.length)]
  rw [hmin]
  by_cases hk0 : min src.length rem.toNat = 0
  · rw [hk0]
    have hdstNil : dstOld = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hdstNil
    simp only [List.take_zero, BitVec.add_zero, BitVec.sub_zero]
    sym_steps
    sym_stack_free
    sym_ret
  · have hk64 : min src.length rem.toNat < 2 ^ 64 := by omega
    have hkne : (BitVec.ofNat 64 (min src.length rem.toNat) == 0#64) = false := by
      apply beq_false_of_ne; intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64] at this; omega
    sym_branch
    have heqS : ptsTo rb0.x1 dqS src =
        (ptsTo rb0.x1 dqS (src.take (min src.length rem.toNat)) ∗
        ptsTo (rb0.x1 + BitVec.ofNat 64 (min src.length rem.toNat)) dqS (src.drop (min src.length rem.toNat))) := by
      have h := ptsTo_append (addr := rb0.x1) (dq := dqS)
        (bs1 := src.take (min src.length rem.toNat)) (bs2 := src.drop (min src.length rem.toNat))
        (by rw [List.length_take, List.length_drop]; omega)
      have hlen_t : (src.take (min src.length rem.toNat)).length = min src.length rem.toNat := by
        rw [List.length_take]; omega
      calc ptsTo rb0.x1 dqS src
          = ptsTo rb0.x1 dqS (src.take (min src.length rem.toNat) ++ src.drop (min src.length rem.toNat)) := by
              rw [List.take_append_drop]
        _ = (ptsTo rb0.x1 dqS (src.take (min src.length rem.toNat)) ∗
              ptsTo (rb0.x1 + BitVec.ofNat 64 (min src.length rem.toNat)) dqS (src.drop (min src.length rem.toNat))) := by
              rw [h, hlen_t]
    have hsplitS : ptsTo rb0.x1 dqS src ⊢
        ptsTo rb0.x1 dqS (src.take (min src.length rem.toNat)) ∗
        ptsTo (rb0.x1 + BitVec.ofNat 64 (min src.length rem.toNat)) dqS (src.drop (min src.length rem.toNat)) := by
      rw [heqS]; exact Entails.rfl
    have hmergeS :
        ptsTo rb0.x1 dqS (src.take (min src.length rem.toNat)) ∗
        ptsTo (rb0.x1 + BitVec.ofNat 64 (min src.length rem.toNat)) dqS (src.drop (min src.length rem.toNat)) ⊢
        ptsTo rb0.x1 dqS src := by
      rw [heqS]; exact Entails.rfl
    sym_steps
    refine Reaches.mono_pre
      (P' := (ptsTo rb0.x1 dqS (src.take (min src.length rem.toNat)) ∗
              ptsTo (rb0.x1 + BitVec.ofNat 64 (min src.length rem.toNat)) dqS (src.drop (min src.length rem.toNat))) ∗ _)
      (Entails.trans (by sep_perm) (sepConj_mono hsplitS Entails.rfl)) ?_
    have hMcInst := hMc hk0
    sym_call hMcInst
    sym_steps
    refine Reaches.mono_pre (P' := ptsTo rb0.x1 dqS src ∗ _)
      (Entails.trans (by sep_perm) (sepConj_mono hmergeS Entails.rfl)) ?_
    sym_stack_free
    sym_ret

private theorem shgetc_unbounded_ok_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxUf : SepProp} [SepPersistent ctxUf]
    (f rpos0 buf0 shcnt0 rpos1 rend1 buf1 oldShend : BitVec 64)
    (ufRet : BitVec 32) (ufStk : Nat) (P Q : SepProp)
    (hVen : pl.veneerAt shgetcAtom.id 48 = none)
    (hUf : AbiCallOk onExit (pl.symAddr "__uflow") ctxUf
      { stackNeed := ufStk,
        pre := fun rb => ⌜rb.x0 = f⌝ ∗
          ptsTo (f + 0x08#64) .full (leBytes64 rpos0) ∗
          ptsTo (f + 0x58#64) .full (leBytes64 buf0) ∗
          ptsTo (f + 0xb8#64) .full (leBytes64 oldShend) ∗
          ptsTo (f + 0xc0#64) .full (leBytes64 0#64 ++ leBytes64 shcnt0) ∗ P,
        post := fun _ rb' => ⌜rb'.x0 = BitVec.zeroExtend 64 ufRet⌝ ∗
          ptsTo (f + 0x08#64) .full (leBytes64 rpos1 ++ leBytes64 rend1) ∗
          ptsTo (f + 0x58#64) .full (leBytes64 buf1) ∗
          ptsTo (f + 0xb8#64) .full (leBytes64 oldShend) ∗
          ptsTo (f + 0xc0#64) .full (leBytes64 0#64 ++ leBytes64 shcnt0) ∗ Q }) :
    AbiCallOk onExit (pl.atomAddr shgetcAtom.id)
      (CodeAtomLoaded shgetcAtom pl ∗ ctxUf)
      (shgetcUnboundedOkSpec f rpos0 buf0 shcnt0 rpos1 rend1 buf1 oldShend ufRet ufStk P Q) := by
  intro rb0 cap hsp hcap
  dsimp only [shgetcUnboundedOkSpec] at hcap ⊢
  refine Reaches.mono_pre (P' := ⌜rb0.x0 = f ∧ 0 ≤ ufRet.toInt ∧ buf1 < rpos1⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun ⟨hx0, hge, hlt⟩ => ?_)
  have hcap32 : 32 ≤ cap := by omega
  sym_stack_alloc 32
  rw [← hx0] at hUf ⊢
  refine Reaches.mono_pre
    (P' := (ptsToUninit (rb0.sp - 32#64) 16 ∗ ptsToUninit (rb0.sp - 32#64 + 16#64) 16) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono (split_ptsToUninit_32_fs (rb0.sp - 32#64)) Entails.rfl)) ?_
  have hlenR0 : (leBytes64 rpos0).length = 8 := leBytes64_len_fs _
  have hlenB0 : (leBytes64 buf0).length = 8 := leBytes64_len_fs _
  have hlenSh : (leBytes64 0#64 ++ leBytes64 shcnt0).length = 16 := leBytes64_pair_len_fs _ _
  sym_steps
  sym_step
  sym_steps
  sym_call hUf
  refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = BitVec.zeroExtend 64 ufRet⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun huf => ?_)
  rw [huf]
  have hb31 : (BitVec.zeroExtend 64 ufRet).getLsbD 31 = false := bit31_of_ge_zero_fs ufRet hge
  sym_branch
  refine Reaches.mono_pre
    (P' := (ptsTo (rb0.x0 + 0xc0#64) .full (leBytes64 0#64) ∗
            ptsTo (rb0.x0 + 0xc0#64 + 8#64) .full (leBytes64 shcnt0)) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono (split_ptsTo_8_8_fs (rb0.x0 + 0xc0#64) 0#64 shcnt0) Entails.rfl)) ?_
  have hc8 : rb0.x0 + 0xc0#64 + 8#64 = rb0.x0 + 0xc8#64 := by bv_omega
  rw [hc8]
  have hlen0 : (leBytes64 0#64).length = 8 := leBytes64_len_fs _
  have hlenR1 : (leBytes64 rpos1 ++ leBytes64 rend1).length = 16 := leBytes64_pair_len_fs _ _
  have hlenB1 : (leBytes64 buf1).length = 8 := leBytes64_len_fs _
  have hlenO : (leBytes64 oldShend).length = 8 := leBytes64_len_fs _
  have hlenSc : (leBytes64 shcnt0).length = 8 := leBytes64_len_fs _
  sym_steps
  have hlo : decide (buf1 < rpos1) = true := decide_eq_true hlt
  sym_branch
  sym_steps
  have hm := merge_ptsTo_8_8_fs (rb0.x0 + 0xc0#64) 0#64 ((buf1 - rpos1) + (rpos0 - buf0 + shcnt0 + 1#64))
  rw [hc8] at hm
  refine Reaches.mono_pre
    (P' := ptsTo (rb0.x0 + 0xc0#64) .full (leBytes64 0#64 ++ leBytes64 ((buf1 - rpos1) + (rpos0 - buf0 + shcnt0 + 1#64))) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono hm Entails.rfl)) ?_
  sym_stack_free
  sym_ret

private theorem shgetc_unbounded_eof_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxUf : SepProp} [SepPersistent ctxUf]
    (f rpos0 buf0 shcnt0 rpos1 buf1 oldShend : BitVec 64)
    (ufRet : BitVec 32) (ufStk : Nat) (P Q : SepProp)
    (hVen : pl.veneerAt shgetcAtom.id 48 = none)
    (hUf : AbiCallOk onExit (pl.symAddr "__uflow") ctxUf
      { stackNeed := ufStk,
        pre := fun rb => ⌜rb.x0 = f⌝ ∗
          ptsTo (f + 0x08#64) .full (leBytes64 rpos0) ∗
          ptsTo (f + 0x58#64) .full (leBytes64 buf0) ∗
          ptsTo (f + 0xb8#64) .full (leBytes64 oldShend) ∗
          ptsTo (f + 0xc0#64) .full (leBytes64 0#64 ++ leBytes64 shcnt0) ∗ P,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = ufRet⌝ ∗
          ptsTo (f + 0x08#64) .full (leBytes64 rpos1) ∗
          ptsTo (f + 0x58#64) .full (leBytes64 buf1) ∗
          ptsTo (f + 0xb8#64) .full (leBytes64 oldShend) ∗
          ptsTo (f + 0xc0#64) .full (leBytes64 0#64 ++ leBytes64 shcnt0) ∗ Q }) :
    AbiCallOk onExit (pl.atomAddr shgetcAtom.id)
      (CodeAtomLoaded shgetcAtom pl ∗ ctxUf)
      (shgetcUnboundedEofSpec f rpos0 buf0 shcnt0 rpos1 buf1 oldShend ufRet ufStk P Q) := by
  intro rb0 cap hsp hcap
  dsimp only [shgetcUnboundedEofSpec] at hcap ⊢
  refine Reaches.mono_pre (P' := ⌜rb0.x0 = f ∧ ufRet.toInt < 0⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun ⟨hx0, hlt⟩ => ?_)
  have hcap32 : 32 ≤ cap := by omega
  sym_stack_alloc 32
  rw [← hx0] at hUf ⊢
  refine Reaches.mono_pre
    (P' := (ptsToUninit (rb0.sp - 32#64) 16 ∗ ptsToUninit (rb0.sp - 32#64 + 16#64) 16) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono (split_ptsToUninit_32_fs (rb0.sp - 32#64)) Entails.rfl)) ?_
  have hlenR0 : (leBytes64 rpos0).length = 8 := leBytes64_len_fs _
  have hlenB0 : (leBytes64 buf0).length = 8 := leBytes64_len_fs _
  have hlenSh : (leBytes64 0#64 ++ leBytes64 shcnt0).length = 16 := leBytes64_pair_len_fs _ _
  sym_steps
  sym_step
  sym_steps
  sym_call hUf
  refine Reaches.mono_pre (P' := ⌜BitVec.truncate 32 rb_ret.x0 = ufRet⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun huf => ?_)
  have hb31 : rb_ret.x0.getLsbD 31 = true := bit31_trunc32_of_lt_zero_fs rb_ret.x0 ufRet huf hlt
  sym_branch
  refine Reaches.mono_pre
    (P' := (ptsTo (rb0.x0 + 0xc0#64) .full (leBytes64 0#64) ∗
            ptsTo (rb0.x0 + 0xc0#64 + 8#64) .full (leBytes64 shcnt0)) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono (split_ptsTo_8_8_fs (rb0.x0 + 0xc0#64) 0#64 shcnt0) Entails.rfl)) ?_
  have hc8 : rb0.x0 + 0xc0#64 + 8#64 = rb0.x0 + 0xc8#64 := by bv_omega
  rw [hc8]
  have hmB8 := merge_ptsTo_8_8_fs (rb0.x0 + 0xb8#64) oldShend 0#64
  have hc0 : rb0.x0 + 0xb8#64 + 8#64 = rb0.x0 + 0xc0#64 := by bv_omega
  rw [hc0] at hmB8
  refine Reaches.mono_pre
    (P' := ptsTo (rb0.x0 + 0xb8#64) .full (leBytes64 oldShend ++ leBytes64 0#64) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono hmB8 Entails.rfl)) ?_
  have hlenR1 : (leBytes64 rpos1).length = 8 := leBytes64_len_fs _
  have hlenB1 : (leBytes64 buf1).length = 8 := leBytes64_len_fs _
  have hlenSc : (leBytes64 shcnt0).length = 8 := leBytes64_len_fs _
  sym_steps
  have hsB8 := split_ptsTo_8_8_fs (rb0.x0 + 0xb8#64) rpos1 0xffffffffffffffff#64
  rw [hc0] at hsB8
  refine Reaches.mono_pre
    (P' := (ptsTo (rb0.x0 + 0xb8#64) .full (leBytes64 rpos1) ∗
            ptsTo (rb0.x0 + 0xc0#64) .full (leBytes64 0xffffffffffffffff#64)) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono hsB8 Entails.rfl)) ?_
  have hmC0 := merge_ptsTo_8_8_fs (rb0.x0 + 0xc0#64) 0xffffffffffffffff#64 ((buf1 - rpos1) + (rpos0 - buf0 + shcnt0))
  rw [hc8] at hmC0
  refine Reaches.mono_pre
    (P' := ptsTo (rb0.x0 + 0xc0#64) .full (leBytes64 0xffffffffffffffff#64 ++ leBytes64 ((buf1 - rpos1) + (rpos0 - buf0 + shcnt0))) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono hmC0 Entails.rfl)) ?_
  sym_stack_free
  sym_ret

/-! ## 4. Public Interface -/

public section

/-- Persistent code context for `__fseeko_unlocked`, `__fseeko`, `sn_write`, `__shgetc`. -/
@[expose] def stdioFseekSnCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded fseeko_unlockedAtom pl ∗
  CodeAtomLoaded fseekoAtom pl ∗
  CodeAtomLoaded sn_writeAtom pl ∗
  CodeAtomLoaded shgetcAtom pl

instance instSepPersistentStdioFseekSnCodeCtx (pl : LinkPlacement) :
    SepPersistent (stdioFseekSnCodeCtx pl) := by
  unfold stdioFseekSnCodeCtx; infer_instance

/-- Placement conditions for `__fseeko_unlocked`, `__fseeko`, `sn_write`, `__shgetc`. -/
@[expose] def StdioFseekSnPlacement (pl : LinkPlacement) : Prop :=
  pl.symAddr "__fseeko_unlocked" = pl.atomAddr fseeko_unlockedAtom.id ∧
  pl.symAddr "__fseeko" = pl.atomAddr fseekoAtom.id ∧
  pl.symAddr "sn_write" = pl.atomAddr sn_writeAtom.id ∧
  pl.symAddr "__shgetc" = pl.atomAddr shgetcAtom.id ∧
  pl.veneerAt fseekoAtom.id 8 = none ∧
  pl.veneerAt fseekoAtom.id 40 = none ∧
  pl.veneerAt fseekoAtom.id 60 = none ∧
  pl.veneerAt fseekoAtom.id 76 = none ∧
  pl.veneerAt sn_writeAtom.id 152 = none ∧
  pl.veneerAt shgetcAtom.id 48 = none

/-- Existential interface bundle for `__fseeko_unlocked`, `__fseeko`, `sn_write`, `__shgetc`. -/
structure StdioFseekSnIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  Ctx : SepProp
  [isPers : SepPersistent Ctx]
  fseeko_unlocked_noflush_ok : ∀ {ctxSeek : SepProp} [SepPersistent ctxSeek]
      (f off seekFn seekRet : BitVec 64) (whence flags : BitVec 32)
      (rpos rend wend wpos : BitVec 64) (dqSeek : Dfrac) (seekStk : Nat) (P Q : SepProp),
    AbiCallOk onExit seekFn ctxSeek
      { stackNeed := seekStk,
        pre := fun rb =>
          ⌜rb.x0 = f ∧ rb.x1 = fseekoAdjOff off whence rpos rend ∧
            rb.x2 = BitVec.zeroExtend 64 whence⌝ ∗
          ptsTo f .full (leBytes32 flags) ∗
          ptsTo (f + 0x08#64) .full (leBytes64 rpos ++ leBytes64 rend) ∗
          ptsTo (f + 0x20#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
          ptsTo (f + 0x38#64) .full (leBytes64 0#64) ∗
          ptsTo (f + 0x50#64) dqSeek (leBytes64 seekFn) ∗ P,
        post := fun _ rb' =>
          ⌜rb'.x0 = seekRet⌝ ∗
          ptsTo f .full (leBytes32 flags) ∗
          ptsTo (f + 0x08#64) .full (leBytes64 rpos ++ leBytes64 rend) ∗
          ptsTo (f + 0x20#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
          ptsTo (f + 0x38#64) .full (leBytes64 0#64) ∗
          ptsTo (f + 0x50#64) dqSeek (leBytes64 seekFn) ∗ Q } →
    AbiCallOk onExit (pl.symAddr "__fseeko_unlocked") (Ctx ∗ ctxSeek)
      (fseekoUnlockedNoFlushSpec f off seekFn seekRet whence flags rpos rend wend wpos dqSeek seekStk P Q)
  fseeko_unlocked_tail_ok : ∀ {ctxU : SepProp} [SepPersistent ctxU]
      (f off : BitVec 64) (whence lock : BitVec 32) (dqLock : Dfrac) (uStk : Nat)
      (P : SepProp) (Q : MachineRegs → SepProp),
    AbiCallOk onExit (pl.symAddr "__fseeko_unlocked") ctxU
      { stackNeed := uStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = off ∧ BitVec.truncate 32 rb.x2 = whence⌝ ∗
          ptsTo (f + 0x8c#64) dqLock (leBytes32 lock) ∗ P,
        post := fun _ rb' => Q rb' } →
    AbiCallOk onExit (pl.symAddr "__fseeko") (Ctx ∗ ctxU)
      (fseekoUnlockedTailSpec f off whence lock dqLock uStk P Q)
  fseeko_locked_ok : ∀ {ctxLk ctxU ctxUlk : SepProp}
      [SepPersistent ctxLk] [SepPersistent ctxU] [SepPersistent ctxUlk]
      (f off : BitVec 64) (whence lock lkRet ret : BitVec 32)
      (lkStk uStk ulkStk : Nat) (P M1 M2 Q : SepProp),
    AbiCallOk onExit (pl.symAddr "__lockfile") ctxLk
      { stackNeed := lkStk,
        pre := fun rb => ⌜rb.x0 = f⌝ ∗ ptsTo (f + 0x8c#64) .full (leBytes32 lock) ∗ P,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = lkRet⌝ ∗ M1 } →
    AbiCallOk onExit (pl.symAddr "__fseeko_unlocked") ctxU
      { stackNeed := uStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = off ∧ rb.x2 = BitVec.zeroExtend 64 whence⌝ ∗ M1,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = ret⌝ ∗ M2 } →
    (if lkRet ≠ 0#32 then
        AbiCallOk onExit (pl.symAddr "__unlockfile") ctxUlk
          { stackNeed := ulkStk, pre := fun rb => ⌜rb.x0 = f⌝ ∗ M2, post := fun _ _ => Q }
      else (M2 ⊢ Q)) →
    AbiCallOk onExit (pl.symAddr "__fseeko") (Ctx ∗ ctxLk ∗ ctxU ∗ ctxUlk)
      (fseekoLockedSpec f off whence lock ret lkStk uStk ulkStk P Q)
  sn_write_ok : ∀ {ctxMc : SepProp} [SepPersistent ctxMc]
      (f s cookie dst rem wpos buf : BitVec 64)
      (src dstOld : List (BitVec 8)) (oldNul : BitVec 8) (dqS dqCk dqBuf : Dfrac) (mcStk : Nat),
    (min src.length rem.toNat ≠ 0 →
      AbiCallOk onExit (pl.symAddr "memcpy") ctxMc
        { stackNeed := mcStk,
          pre := fun rb =>
            ⌜rb.x0 = dst ∧ rb.x1 = s ∧ rb.x2 = BitVec.ofNat 64 (min src.length rem.toNat)⌝ ∗
            ptsTo dst .full dstOld ∗ ptsTo s dqS (src.take (min src.length rem.toNat)),
          post := fun _ _ =>
            ptsTo dst .full (src.take (min src.length rem.toNat)) ∗
            ptsTo s dqS (src.take (min src.length rem.toNat)) }) →
    AbiCallOk onExit (pl.symAddr "sn_write") (Ctx ∗ ctxMc)
      (snWriteSpec f s cookie dst rem wpos buf src dstOld oldNul dqS dqCk dqBuf mcStk)
  shgetc_unbounded_ok : ∀ {ctxUf : SepProp} [SepPersistent ctxUf]
      (f rpos0 buf0 shcnt0 rpos1 rend1 buf1 oldShend : BitVec 64)
      (ufRet : BitVec 32) (ufStk : Nat) (P Q : SepProp),
    AbiCallOk onExit (pl.symAddr "__uflow") ctxUf
      { stackNeed := ufStk,
        pre := fun rb => ⌜rb.x0 = f⌝ ∗
          ptsTo (f + 0x08#64) .full (leBytes64 rpos0) ∗
          ptsTo (f + 0x58#64) .full (leBytes64 buf0) ∗
          ptsTo (f + 0xb8#64) .full (leBytes64 oldShend) ∗
          ptsTo (f + 0xc0#64) .full (leBytes64 0#64 ++ leBytes64 shcnt0) ∗ P,
        post := fun _ rb' => ⌜rb'.x0 = BitVec.zeroExtend 64 ufRet⌝ ∗
          ptsTo (f + 0x08#64) .full (leBytes64 rpos1 ++ leBytes64 rend1) ∗
          ptsTo (f + 0x58#64) .full (leBytes64 buf1) ∗
          ptsTo (f + 0xb8#64) .full (leBytes64 oldShend) ∗
          ptsTo (f + 0xc0#64) .full (leBytes64 0#64 ++ leBytes64 shcnt0) ∗ Q } →
    AbiCallOk onExit (pl.symAddr "__shgetc") (Ctx ∗ ctxUf)
      (shgetcUnboundedOkSpec f rpos0 buf0 shcnt0 rpos1 rend1 buf1 oldShend ufRet ufStk P Q)
  shgetc_unbounded_eof_ok : ∀ {ctxUf : SepProp} [SepPersistent ctxUf]
      (f rpos0 buf0 shcnt0 rpos1 buf1 oldShend : BitVec 64)
      (ufRet : BitVec 32) (ufStk : Nat) (P Q : SepProp),
    AbiCallOk onExit (pl.symAddr "__uflow") ctxUf
      { stackNeed := ufStk,
        pre := fun rb => ⌜rb.x0 = f⌝ ∗
          ptsTo (f + 0x08#64) .full (leBytes64 rpos0) ∗
          ptsTo (f + 0x58#64) .full (leBytes64 buf0) ∗
          ptsTo (f + 0xb8#64) .full (leBytes64 oldShend) ∗
          ptsTo (f + 0xc0#64) .full (leBytes64 0#64 ++ leBytes64 shcnt0) ∗ P,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = ufRet⌝ ∗
          ptsTo (f + 0x08#64) .full (leBytes64 rpos1) ∗
          ptsTo (f + 0x58#64) .full (leBytes64 buf1) ∗
          ptsTo (f + 0xb8#64) .full (leBytes64 oldShend) ∗
          ptsTo (f + 0xc0#64) .full (leBytes64 0#64 ++ leBytes64 shcnt0) ∗ Q } →
    AbiCallOk onExit (pl.symAddr "__shgetc") (Ctx ∗ ctxUf)
      (shgetcUnboundedEofSpec f rpos0 buf0 shcnt0 rpos1 buf1 oldShend ufRet ufStk P Q)

attribute [instance] StdioFseekSnIface.isPers

/-- Build `StdioFseekSnIface` from `StdioFseekSnPlacement`. -/
def mkStdioFseekSnIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hPl : StdioFseekSnPlacement pl) : StdioFseekSnIface onExit pl where
  Ctx := stdioFseekSnCodeCtx pl
  fseeko_unlocked_noflush_ok f off seekFn seekRet whence flags rpos rend wend wpos dqSeek seekStk P Q hSeek := by
    obtain ⟨hFu, _⟩ := hPl; rw [hFu]
    exact (fseeko_unlocked_noflush_atom_ok onExit pl f off seekFn seekRet whence flags rpos rend wend wpos dqSeek seekStk P Q hSeek).mono_ctx
      (by unfold stdioFseekSnCodeCtx; sep_cancel)
  fseeko_unlocked_tail_ok f off whence lock dqLock uStk P Q hU := by
    obtain ⟨_, hFs, _, _, hv1, _⟩ := hPl; rw [hFs]
    exact (fseeko_unlocked_tail_atom_ok onExit pl f off whence lock dqLock uStk P Q hv1 hU).mono_ctx
      (by unfold stdioFseekSnCodeCtx; sep_cancel)
  fseeko_locked_ok f off whence lock lkRet ret lkStk uStk ulkStk P M1 M2 Q hLk hU hUlk := by
    obtain ⟨_, hFs, _, _, _, hv2, hv3, hv4, _⟩ := hPl; rw [hFs]
    exact (fseeko_locked_atom_ok onExit pl f off whence lock lkRet ret lkStk uStk ulkStk P M1 M2 Q hv2 hv3 hv4 hLk hU hUlk).mono_ctx
      (by unfold stdioFseekSnCodeCtx; sep_cancel)
  sn_write_ok f s cookie dst rem wpos buf src dstOld oldNul dqS dqCk dqBuf mcStk hMc := by
    obtain ⟨_, _, hSn, _, _, _, _, _, hvSn, _⟩ := hPl; rw [hSn]
    exact (sn_write_atom_ok onExit pl f s cookie dst rem wpos buf src dstOld oldNul dqS dqCk dqBuf mcStk hvSn hMc).mono_ctx
      (by unfold stdioFseekSnCodeCtx; sep_cancel)
  shgetc_unbounded_ok f rpos0 buf0 shcnt0 rpos1 rend1 buf1 oldShend ufRet ufStk P Q hUf := by
    obtain ⟨_, _, _, hSh, _, _, _, _, _, hvSh⟩ := hPl; rw [hSh]
    exact (shgetc_unbounded_ok_atom_ok onExit pl f rpos0 buf0 shcnt0 rpos1 rend1 buf1 oldShend ufRet ufStk P Q hvSh hUf).mono_ctx
      (by unfold stdioFseekSnCodeCtx; sep_cancel)
  shgetc_unbounded_eof_ok f rpos0 buf0 shcnt0 rpos1 buf1 oldShend ufRet ufStk P Q hUf := by
    obtain ⟨_, _, _, hSh, _, _, _, _, _, hvSh⟩ := hPl; rw [hSh]
    exact (shgetc_unbounded_eof_atom_ok onExit pl f rpos0 buf0 shcnt0 rpos1 buf1 oldShend ufRet ufStk P Q hvSh hUf).mono_ctx
      (by unfold stdioFseekSnCodeCtx; sep_cancel)

/-- Context projection for `mkStdioFseekSnIface`. -/
theorem mkStdioFseekSnIface_ctx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hPl : StdioFseekSnPlacement pl) :
    (mkStdioFseekSnIface onExit pl hPl).Ctx = stdioFseekSnCodeCtx pl := by rfl

@[fn_spec "__fseeko_unlocked"]
theorem fseeko_unlocked_noflush_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxSeek : SepProp} [SepPersistent ctxSeek]
    (f off seekFn seekRet : BitVec 64) (whence flags : BitVec 32)
    (rpos rend wend wpos : BitVec 64) (dqSeek : Dfrac) (seekStk : Nat) (P Q : SepProp)
    (hsym : pl.symAddr "__fseeko_unlocked" = pl.atomAddr fseeko_unlockedAtom.id)
    (hSeek : AbiCallOk onExit seekFn ctxSeek
      { stackNeed := seekStk,
        pre := fun rb =>
          ⌜rb.x0 = f ∧ rb.x1 = fseekoAdjOff off whence rpos rend ∧
            rb.x2 = BitVec.zeroExtend 64 whence⌝ ∗
          ptsTo f .full (leBytes32 flags) ∗
          ptsTo (f + 0x08#64) .full (leBytes64 rpos ++ leBytes64 rend) ∗
          ptsTo (f + 0x20#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
          ptsTo (f + 0x38#64) .full (leBytes64 0#64) ∗
          ptsTo (f + 0x50#64) dqSeek (leBytes64 seekFn) ∗ P,
        post := fun _ rb' =>
          ⌜rb'.x0 = seekRet⌝ ∗
          ptsTo f .full (leBytes32 flags) ∗
          ptsTo (f + 0x08#64) .full (leBytes64 rpos ++ leBytes64 rend) ∗
          ptsTo (f + 0x20#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
          ptsTo (f + 0x38#64) .full (leBytes64 0#64) ∗
          ptsTo (f + 0x50#64) dqSeek (leBytes64 seekFn) ∗ Q }) :
    AbiCallOk onExit (pl.symAddr "__fseeko_unlocked")
      (CodeAtomLoaded fseeko_unlockedAtom pl ∗ ctxSeek)
      (fseekoUnlockedNoFlushSpec f off seekFn seekRet whence flags rpos rend wend wpos dqSeek seekStk P Q) := by
  rw [hsym]
  exact fseeko_unlocked_noflush_atom_ok onExit pl f off seekFn seekRet whence flags rpos rend wend wpos dqSeek seekStk P Q hSeek

@[fn_spec "__fseeko"]
theorem fseeko_unlocked_tail_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxU : SepProp} [SepPersistent ctxU]
    (f off : BitVec 64) (whence lock : BitVec 32) (dqLock : Dfrac) (uStk : Nat)
    (P : SepProp) (Q : MachineRegs → SepProp)
    (hsym : pl.symAddr "__fseeko" = pl.atomAddr fseekoAtom.id)
    (hv1 : pl.veneerAt fseekoAtom.id 8 = none)
    (hU : AbiCallOk onExit (pl.symAddr "__fseeko_unlocked") ctxU
      { stackNeed := uStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = off ∧ BitVec.truncate 32 rb.x2 = whence⌝ ∗
          ptsTo (f + 0x8c#64) dqLock (leBytes32 lock) ∗ P,
        post := fun _ rb' => Q rb' }) :
    AbiCallOk onExit (pl.symAddr "__fseeko")
      (CodeAtomLoaded fseekoAtom pl ∗ ctxU)
      (fseekoUnlockedTailSpec f off whence lock dqLock uStk P Q) := by
  rw [hsym]; exact fseeko_unlocked_tail_atom_ok onExit pl f off whence lock dqLock uStk P Q hv1 hU

@[fn_spec "__fseeko"]
theorem fseeko_locked_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxLk ctxU ctxUlk : SepProp}
    [SepPersistent ctxLk] [SepPersistent ctxU] [SepPersistent ctxUlk]
    (f off : BitVec 64) (whence lock lkRet ret : BitVec 32)
    (lkStk uStk ulkStk : Nat) (P M1 M2 Q : SepProp)
    (hsym : pl.symAddr "__fseeko" = pl.atomAddr fseekoAtom.id)
    (hv2 : pl.veneerAt fseekoAtom.id 40 = none)
    (hv3 : pl.veneerAt fseekoAtom.id 60 = none)
    (hv4 : pl.veneerAt fseekoAtom.id 76 = none)
    (hLk : AbiCallOk onExit (pl.symAddr "__lockfile") ctxLk
      { stackNeed := lkStk,
        pre := fun rb => ⌜rb.x0 = f⌝ ∗ ptsTo (f + 0x8c#64) .full (leBytes32 lock) ∗ P,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = lkRet⌝ ∗ M1 })
    (hU : AbiCallOk onExit (pl.symAddr "__fseeko_unlocked") ctxU
      { stackNeed := uStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = off ∧ rb.x2 = BitVec.zeroExtend 64 whence⌝ ∗ M1,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = ret⌝ ∗ M2 })
    (hUlk : if lkRet ≠ 0#32 then
        AbiCallOk onExit (pl.symAddr "__unlockfile") ctxUlk
          { stackNeed := ulkStk, pre := fun rb => ⌜rb.x0 = f⌝ ∗ M2, post := fun _ _ => Q }
      else (M2 ⊢ Q)) :
    AbiCallOk onExit (pl.symAddr "__fseeko")
      (CodeAtomLoaded fseekoAtom pl ∗ ctxLk ∗ ctxU ∗ ctxUlk)
      (fseekoLockedSpec f off whence lock ret lkStk uStk ulkStk P Q) := by
  rw [hsym]
  exact fseeko_locked_atom_ok onExit pl f off whence lock lkRet ret lkStk uStk ulkStk P M1 M2 Q hv2 hv3 hv4 hLk hU hUlk

@[fn_spec "sn_write"]
theorem sn_write_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxMc : SepProp} [SepPersistent ctxMc]
    (f s cookie dst rem wpos buf : BitVec 64)
    (src dstOld : List (BitVec 8)) (oldNul : BitVec 8) (dqS dqCk dqBuf : Dfrac) (mcStk : Nat)
    (hsym : pl.symAddr "sn_write" = pl.atomAddr sn_writeAtom.id)
    (hvSn : pl.veneerAt sn_writeAtom.id 152 = none)
    (hMc : min src.length rem.toNat ≠ 0 →
      AbiCallOk onExit (pl.symAddr "memcpy") ctxMc
        { stackNeed := mcStk,
          pre := fun rb =>
            ⌜rb.x0 = dst ∧ rb.x1 = s ∧ rb.x2 = BitVec.ofNat 64 (min src.length rem.toNat)⌝ ∗
            ptsTo dst .full dstOld ∗ ptsTo s dqS (src.take (min src.length rem.toNat)),
          post := fun _ _ =>
            ptsTo dst .full (src.take (min src.length rem.toNat)) ∗
            ptsTo s dqS (src.take (min src.length rem.toNat)) }) :
    AbiCallOk onExit (pl.symAddr "sn_write")
      (CodeAtomLoaded sn_writeAtom pl ∗ ctxMc)
      (snWriteSpec f s cookie dst rem wpos buf src dstOld oldNul dqS dqCk dqBuf mcStk) := by
  rw [hsym]
  exact sn_write_atom_ok onExit pl f s cookie dst rem wpos buf src dstOld oldNul dqS dqCk dqBuf mcStk hvSn hMc

@[fn_spec "__shgetc"]
theorem shgetc_unbounded_ok_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxUf : SepProp} [SepPersistent ctxUf]
    (f rpos0 buf0 shcnt0 rpos1 rend1 buf1 oldShend : BitVec 64)
    (ufRet : BitVec 32) (ufStk : Nat) (P Q : SepProp)
    (hsym : pl.symAddr "__shgetc" = pl.atomAddr shgetcAtom.id)
    (hvSh : pl.veneerAt shgetcAtom.id 48 = none)
    (hUf : AbiCallOk onExit (pl.symAddr "__uflow") ctxUf
      { stackNeed := ufStk,
        pre := fun rb => ⌜rb.x0 = f⌝ ∗
          ptsTo (f + 0x08#64) .full (leBytes64 rpos0) ∗
          ptsTo (f + 0x58#64) .full (leBytes64 buf0) ∗
          ptsTo (f + 0xb8#64) .full (leBytes64 oldShend) ∗
          ptsTo (f + 0xc0#64) .full (leBytes64 0#64 ++ leBytes64 shcnt0) ∗ P,
        post := fun _ rb' => ⌜rb'.x0 = BitVec.zeroExtend 64 ufRet⌝ ∗
          ptsTo (f + 0x08#64) .full (leBytes64 rpos1 ++ leBytes64 rend1) ∗
          ptsTo (f + 0x58#64) .full (leBytes64 buf1) ∗
          ptsTo (f + 0xb8#64) .full (leBytes64 oldShend) ∗
          ptsTo (f + 0xc0#64) .full (leBytes64 0#64 ++ leBytes64 shcnt0) ∗ Q }) :
    AbiCallOk onExit (pl.symAddr "__shgetc")
      (CodeAtomLoaded shgetcAtom pl ∗ ctxUf)
      (shgetcUnboundedOkSpec f rpos0 buf0 shcnt0 rpos1 rend1 buf1 oldShend ufRet ufStk P Q) := by
  rw [hsym]
  exact shgetc_unbounded_ok_atom_ok onExit pl f rpos0 buf0 shcnt0 rpos1 rend1 buf1 oldShend ufRet ufStk P Q hvSh hUf

@[fn_spec "__shgetc"]
theorem shgetc_unbounded_eof_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxUf : SepProp} [SepPersistent ctxUf]
    (f rpos0 buf0 shcnt0 rpos1 buf1 oldShend : BitVec 64)
    (ufRet : BitVec 32) (ufStk : Nat) (P Q : SepProp)
    (hsym : pl.symAddr "__shgetc" = pl.atomAddr shgetcAtom.id)
    (hvSh : pl.veneerAt shgetcAtom.id 48 = none)
    (hUf : AbiCallOk onExit (pl.symAddr "__uflow") ctxUf
      { stackNeed := ufStk,
        pre := fun rb => ⌜rb.x0 = f⌝ ∗
          ptsTo (f + 0x08#64) .full (leBytes64 rpos0) ∗
          ptsTo (f + 0x58#64) .full (leBytes64 buf0) ∗
          ptsTo (f + 0xb8#64) .full (leBytes64 oldShend) ∗
          ptsTo (f + 0xc0#64) .full (leBytes64 0#64 ++ leBytes64 shcnt0) ∗ P,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = ufRet⌝ ∗
          ptsTo (f + 0x08#64) .full (leBytes64 rpos1) ∗
          ptsTo (f + 0x58#64) .full (leBytes64 buf1) ∗
          ptsTo (f + 0xb8#64) .full (leBytes64 oldShend) ∗
          ptsTo (f + 0xc0#64) .full (leBytes64 0#64 ++ leBytes64 shcnt0) ∗ Q }) :
    AbiCallOk onExit (pl.symAddr "__shgetc")
      (CodeAtomLoaded shgetcAtom pl ∗ ctxUf)
      (shgetcUnboundedEofSpec f rpos0 buf0 shcnt0 rpos1 buf1 oldShend ufRet ufStk P Q) := by
  rw [hsym]
  exact shgetc_unbounded_eof_atom_ok onExit pl f rpos0 buf0 shcnt0 rpos1 buf1 oldShend ufRet ufStk P Q hvSh hUf

end

end VerifiedLibraries.MuslRust

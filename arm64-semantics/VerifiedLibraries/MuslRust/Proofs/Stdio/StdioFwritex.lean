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
# Musl `__fwritex` Machine Proof

Placement-generic AtomSep specifications and proofs for `__fwritex(s, l, f)` (62 insns, 48B stack):
- `fwritexDirectSpec`: `wend ≠ 0`, `wend - wpos < l` → tail-calls `f->write(f, s, l)`
- `fwritexBufNoFlushSpec`: `wend ≠ 0`, `l ≤ wend - wpos`, and either `lbf < 0` or no `'\n'` in `s[0..l)` →
  copies `s[0..l)` to `wpos` via `memcpy`, advances `f->wpos += l`, returns `l`
- `fwritexBufLineFlushSpec`: `wend ≠ 0`, `l ≤ wend - wpos`, `0 ≤ lbf`, `i = findLastNl bs bs.length > 0` →
  calls `f->write(f, s, i)`; if `n < i` returns `n`, else copies remaining `l - i` bytes to new `wpos'` via `memcpy`
- `fwritexTowriteFailSpec`: `wend = 0` and `__towrite(f) ≠ 0` → returns `0`
- `fwritexTowriteDirectSpec` / `fwritexTowriteBufNoFlushSpec`: `wend = 0`, `__towrite(f) = 0`, then direct or buffered path
-/

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure

namespace VerifiedLibraries.MuslRust

/-! ## 1. Pure Newline-Split Helper & Public Specifications -/

public section

/-- Backward scan for the last `'\n'` (`0x0a`) in `bs[0..k)`: returns `1 + idx` if found, `0` otherwise. -/
@[expose] def findLastNl (bs : List (BitVec 8)) : Nat → Nat
  | 0 => 0
  | k + 1 => if bs.getD k 0#8 == 0x0a#8 then k + 1 else findLastNl bs k

/-- `__fwritex(s, l, f)` when `wend ≠ 0` and `wend - wpos < l`: tail-calls `f->write(f, s, l)`. -/
@[expose] def fwritexDirectSpec (s l f wend wpos writeFn : BitVec 64) (dqW : Dfrac)
    (wStk : Nat) (P : SepProp) (Q : MachineRegs → SepProp) : AbiSpec :=
  { stackNeed := max 48 wStk,
    pre := fun rb =>
      ⌜rb.x0 = s ∧ rb.x1 = l ∧ rb.x2 = f ∧ wend ≠ 0#64 ∧ wend - wpos < l⌝ ∗
      ptsTo (f + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗
      ptsTo (f + 0x48#64) dqW (leBytes64 writeFn) ∗ P,
    post := fun _ rb' => Q rb' }

/-- `__fwritex(s, l, f)` buffered path without flush (`lbf < 0`, or `0 ≤ lbf` with no `'\n'` in `bs`). -/
@[expose] def fwritexBufNoFlushSpec (s f wend wpos : BitVec 64) (lbf : BitVec 32)
    (bs dstOld : List (BitVec 8)) (dqS dqLbf : Dfrac) (mcStk : Nat) : AbiSpec :=
  { stackNeed := 48 + mcStk,
    pre := fun rb =>
      ⌜rb.x0 = s ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧ rb.x2 = f ∧
        wend ≠ 0#64 ∧ BitVec.ofNat 64 bs.length ≤ wend - wpos ∧
        bs.length < 2 ^ 64 ∧ dstOld.length = bs.length ∧
        (lbf.toInt < 0 ∨ findLastNl bs bs.length = 0)⌝ ∗
      ptsTo s dqS bs ∗
      ptsTo wpos .full dstOld ∗
      ptsTo (f + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗
      ptsTo (f + 0x90#64) dqLbf (leBytes32 lbf),
    post := fun _ rb' =>
      ⌜rb'.x0 = BitVec.ofNat 64 bs.length⌝ ∗
      ptsTo s dqS bs ∗
      ptsTo wpos .full bs ∗
      ptsTo (f + 0x20#64) .full (leBytes64 wend ++ leBytes64 (wpos + BitVec.ofNat 64 bs.length)) ∗
      ptsTo (f + 0x90#64) dqLbf (leBytes32 lbf) }

/-- `__fwritex(s, l, f)` line-buffered flush path (`0 ≤ lbf`, `i = findLastNl bs bs.length > 0`). -/
@[expose] def fwritexBufLineFlushSpec (s f wend wpos wpos1 writeFn wRet : BitVec 64) (lbf : BitVec 32)
    (bs dstOld : List (BitVec 8)) (dqS dqLbf dqW : Dfrac) (wStk mcStk : Nat) (P Q : SepProp) : AbiSpec :=
  let i := findLastNl bs bs.length
  let rem := bs.length - i
  { stackNeed := 48 + max wStk mcStk,
    pre := fun rb =>
      ⌜rb.x0 = s ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧ rb.x2 = f ∧
        wend ≠ 0#64 ∧ BitVec.ofNat 64 bs.length ≤ wend - wpos ∧
        bs.length < 2 ^ 64 ∧ 0 ≤ lbf.toInt ∧ 0 < i ∧
        (BitVec.ofNat 64 i ≤ wRet → dstOld.length = rem)⌝ ∗
      ptsTo s dqS bs ∗
      ptsTo (f + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗
      ptsTo (f + 0x48#64) dqW (leBytes64 writeFn) ∗
      ptsTo (f + 0x90#64) dqLbf (leBytes32 lbf) ∗ P,
    post := fun _ rb' =>
      if wRet < BitVec.ofNat 64 i then
        ⌜rb'.x0 = wRet⌝ ∗ ptsTo s dqS bs ∗ Q
      else
        ⌜rb'.x0 = BitVec.ofNat 64 bs.length⌝ ∗ ptsTo s dqS bs ∗
        ptsTo wpos1 .full (bs.drop i) ∗
        ptsTo (f + 0x28#64) .full (leBytes64 (wpos1 + BitVec.ofNat 64 rem)) ∗ Q }

/-- `__fwritex(s, l, f)` when `wend = 0` and `__towrite(f)` returns nonzero (`0`). -/
@[expose] def fwritexTowriteFailSpec (s l f wpos : BitVec 64) (twStk : Nat) (P Q : SepProp) : AbiSpec :=
  { stackNeed := 48 + twStk,
    pre := fun rb =>
      ⌜rb.x0 = s ∧ rb.x1 = l ∧ rb.x2 = f⌝ ∗
      ptsTo (f + 0x20#64) .full (leBytes64 0#64 ++ leBytes64 wpos) ∗ P,
    post := fun _ rb' => ⌜rb'.x0 = 0#64⌝ ∗ Q }

/-- `__fwritex(s, l, f)` when `wend = 0`, `__towrite(f)` succeeds producing `(wend1, wpos1)` with
    `wend1 - wpos1 < l`, and `__fwritex` tail-calls `f->write(f, s, l)`. -/
@[expose] def fwritexTowriteDirectSpec (s l f wpos wend1 wpos1 : BitVec 64)
    (twStk wStk : Nat) (P : SepProp) (Q : MachineRegs → SepProp) : AbiSpec :=
  { stackNeed := max (48 + twStk) wStk,
    pre := fun rb =>
      ⌜rb.x0 = s ∧ rb.x1 = l ∧ rb.x2 = f ∧ wend1 - wpos1 < l⌝ ∗
      ptsTo (f + 0x20#64) .full (leBytes64 0#64 ++ leBytes64 wpos) ∗ P,
    post := fun _ rb' => Q rb' }

/-- `__fwritex(s, l, f)` when `wend = 0`, `__towrite(f)` succeeds producing `(wend1, wpos1)` with
    `bs.length ≤ wend1 - wpos1`, and buffers `bs` via `memcpy` without flushing. -/
@[expose] def fwritexTowriteBufNoFlushSpec (s f wpos wend1 wpos1 : BitVec 64) (lbf : BitVec 32)
    (bs dstOld : List (BitVec 8)) (dqS dqLbf : Dfrac) (twStk mcStk : Nat) (P M : SepProp) : AbiSpec :=
  { stackNeed := 48 + max twStk mcStk,
    pre := fun rb =>
      ⌜rb.x0 = s ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧ rb.x2 = f ∧
        BitVec.ofNat 64 bs.length ≤ wend1 - wpos1 ∧
        bs.length < 2 ^ 64 ∧ dstOld.length = bs.length ∧
        (lbf.toInt < 0 ∨ findLastNl bs bs.length = 0)⌝ ∗
      ptsTo s dqS bs ∗
      ptsTo wpos1 .full dstOld ∗
      ptsTo (f + 0x20#64) .full (leBytes64 0#64 ++ leBytes64 wpos) ∗ P,
    post := fun _ rb' =>
      ⌜rb'.x0 = BitVec.ofNat 64 bs.length⌝ ∗
      ptsTo s dqS bs ∗
      ptsTo wpos1 .full bs ∗
      ptsTo (f + 0x20#64) .full (leBytes64 wend1 ++ leBytes64 (wpos1 + BitVec.ofNat 64 bs.length)) ∗
      ptsTo (f + 0x90#64) dqLbf (leBytes32 lbf) ∗ M }

/-- `__fwritex(s, l, f)` when `wend = 0`, `__towrite(f)` succeeds producing `(wend1, wpos1)` with
    `bs.length ≤ wend1 - wpos1`, and flushes up to the last `'\n'` via `f->write` then `memcpy`s tail. -/
@[expose] def fwritexTowriteBufLineFlushSpec (s f wpos wend1 wpos1 wpos2 wRet : BitVec 64) (lbf : BitVec 32)
    (bs dstOld : List (BitVec 8)) (dqS : Dfrac) (twStk wStk mcStk : Nat) (P Q : SepProp) : AbiSpec :=
  let i := findLastNl bs bs.length
  let rem := bs.length - i
  { stackNeed := 48 + max twStk (max wStk mcStk),
    pre := fun rb =>
      ⌜rb.x0 = s ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧ rb.x2 = f ∧
        BitVec.ofNat 64 bs.length ≤ wend1 - wpos1 ∧
        bs.length < 2 ^ 64 ∧ 0 ≤ lbf.toInt ∧ 0 < i ∧
        (BitVec.ofNat 64 i ≤ wRet → dstOld.length = rem)⌝ ∗
      ptsTo s dqS bs ∗
      ptsTo (f + 0x20#64) .full (leBytes64 0#64 ++ leBytes64 wpos) ∗ P,
    post := fun _ rb' =>
      if wRet < BitVec.ofNat 64 i then
        ⌜rb'.x0 = wRet⌝ ∗ ptsTo s dqS bs ∗ Q
      else
        ⌜rb'.x0 = BitVec.ofNat 64 bs.length⌝ ∗ ptsTo s dqS bs ∗
        ptsTo wpos2 .full (bs.drop i) ∗
        ptsTo (f + 0x28#64) .full (leBytes64 (wpos2 + BitVec.ofNat 64 rem)) ∗ Q }

end

/-! ## 2. Private Helpers -/

private theorem leBytes32_len_fx (v : BitVec 32) : (leBytes32 v).length = 4 := by
  simp [leBytes32]

private theorem leBytes64_len_fx (v : BitVec 64) : (leBytes64 v).length = 8 := by
  simp [leBytes64]

private theorem split_ptsTo_8_8_fx (a : BitVec 64) (x y : BitVec 64) :
    ptsTo a .full (leBytes64 x ++ leBytes64 y) ⊢
      ptsTo a .full (leBytes64 x) ∗ ptsTo (a + 8#64) .full (leBytes64 y) := by
  have h := ptsTo_append (addr := a) (dq := .full) (bs1 := leBytes64 x) (bs2 := leBytes64 y) (by simp [leBytes64])
  rw [h, leBytes64_len_fx]; exact Entails.rfl

private theorem merge_ptsTo_8_8_fx (a : BitVec 64) (x y : BitVec 64) :
    ptsTo a .full (leBytes64 x) ∗ ptsTo (a + 8#64) .full (leBytes64 y) ⊢
      ptsTo a .full (leBytes64 x ++ leBytes64 y) := by
  have h := ptsTo_append (addr := a) (dq := .full) (bs1 := leBytes64 x) (bs2 := leBytes64 y) (by simp [leBytes64])
  rw [h, leBytes64_len_fx]; exact Entails.rfl

private theorem split_ptsToUninit_48_fx (base : BitVec 64) :
    ptsToUninit base 48 ⊢
      ptsToUninit base 16 ∗ ptsToUninit (base + 16#64) 16 ∗ ptsToUninit (base + 32#64) 16 := by
  have h1 := ptsToUninit_split base 16 32 (by decide)
  have h2 := ptsToUninit_split (base + 16#64) 16 16 (by decide)
  have ha1 : base + 16#64 + BitVec.ofNat 64 16 = base + 32#64 := by bv_omega
  rw [ha1] at h2
  rw [show (48 : Nat) = 16 + 32 from rfl, h1, show (32 : Nat) = 16 + 16 from rfl, h2]
  exact Entails.rfl

private theorem bit31_of_lt_zero_fx (v : BitVec 32) (hlt : v.toInt < 0) :
    (BitVec.zeroExtend 64 v).getLsbD 31 = true := by
  have hb : (BitVec.zeroExtend 64 v).getLsbD 31 = v.msb := by
    simp [BitVec.zeroExtend, BitVec.msb_eq_getLsbD_last]
  rw [hb, BitVec.msb_eq_toInt]; exact decide_eq_true hlt

private theorem bit31_of_ge_zero_fx (v : BitVec 32) (hge : 0 ≤ v.toInt) :
    (BitVec.zeroExtend 64 v).getLsbD 31 = false := by
  have hb : (BitVec.zeroExtend 64 v).getLsbD 31 = v.msb := by
    simp [BitVec.zeroExtend, BitVec.msb_eq_getLsbD_last]
  rw [hb, BitVec.msb_eq_toInt]; exact decide_eq_false (by omega)

private theorem findLastNl_le (bs : List (BitVec 8)) : ∀ k, findLastNl bs k ≤ k
  | 0 => Nat.le_refl 0
  | k + 1 => by
    unfold findLastNl
    split
    · exact Nat.le_refl _
    · exact Nat.le_succ_of_le (findLastNl_le bs k)

private theorem ofNat_sub_one_fx {k : Nat} :
    BitVec.ofNat 64 (k + 1) - 1#64 = BitVec.ofNat 64 k := by
  bv_omega

private theorem ofNat_ne_zero_fx {k : Nat} (hk : k + 1 < 2 ^ 64) :
    BitVec.ofNat 64 (k + 1) ≠ 0#64 := by
  intro h
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk] at this
  omega

private theorem zext32_eq_10_iff (b : BitVec 8) :
    (BitVec.zeroExtend 32 b == BitVec.truncate 32 10#64) = (b == 10#8) := by
  have h10 : BitVec.truncate 32 10#64 = 10#32 := by decide
  rw [h10]
  cases hb : (b == 10#8)
  · have hne : b ≠ 10#8 := by intro heq; simp [heq] at hb
    apply beq_false_of_ne
    intro heq
    apply hne
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have := congrArg (fun v : BitVec 32 => v.getLsbD i) heq
    have hi32 : i < 32 := by omega
    simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi32, decide_true, Bool.true_and] at this
    rw [this]
    have : ∀ j : Fin 8, (10#32 : BitVec 32).getLsbD j.val = (10#8 : BitVec 8).getLsbD j.val := by decide
    exact this ⟨i, hi⟩
  · have heq : b = 10#8 := beq_iff_eq.1 hb
    subst heq; decide

/-! ## 3. Machine-Code Proofs -/

private theorem fwritex_scan_loop_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb0 : MachineRegs) (s f wpos : BitVec 64) (bs : List (BitVec 8)) (dqS : Dfrac)
    (R : SepProp) (post : BitVec 64 → SepProp)
    (hlen64 : bs.length < 2 ^ 64)
    (hZero : findLastNl bs bs.length = 0 → ∀ (rb : MachineRegs),
      rb.x0 = wpos → rb.x19 = 0#64 → rb.x20 = s → rb.x21 = f → rb.x22 = BitVec.ofNat 64 bs.length →
      rb.x29 = rb0.sp - 48#64 → rb.sp = rb0.sp - 48#64 →
      CalleeSavedPreserved { rb0 with x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
                                      x29 := rb.x29, sp := rb.sp } rb →
      Reaches onExit (pl.atomAddr fwritexAtom.id + 192#64)
        (CodeAtomLoaded fwritexAtom pl ∗ regsOwn rb ∗
         ptsTo s dqS bs ∗ R) post)
    (hFound : ∀ (i : Nat) (rb : MachineRegs),
      i = findLastNl bs bs.length → 0 < i →
      rb.x0 = wpos → rb.x19 = BitVec.ofNat 64 i → rb.x20 = s → rb.x21 = f → rb.x22 = BitVec.ofNat 64 bs.length →
      rb.x29 = rb0.sp - 48#64 → rb.sp = rb0.sp - 48#64 →
      CalleeSavedPreserved { rb0 with x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
                                      x29 := rb.x29, sp := rb.sp } rb →
      Reaches onExit (pl.atomAddr fwritexAtom.id + 148#64)
        (CodeAtomLoaded fwritexAtom pl ∗ regsOwn rb ∗
         ptsTo s dqS bs ∗ R) post) :
    ∀ (k : Nat), k ≤ bs.length →
      findLastNl bs k = findLastNl bs bs.length →
      ∀ (rb : MachineRegs),
        rb.x0 = wpos → rb.x19 = BitVec.ofNat 64 k → rb.x20 = s → rb.x21 = f → rb.x22 = BitVec.ofNat 64 bs.length →
        rb.x29 = rb0.sp - 48#64 → rb.sp = rb0.sp - 48#64 →
        CalleeSavedPreserved { rb0 with x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
                                        x29 := rb.x29, sp := rb.sp } rb →
        Reaches onExit (pl.atomAddr fwritexAtom.id + 128#64)
          (CodeAtomLoaded fwritexAtom pl ∗ regsOwn rb ∗
           ptsTo s dqS bs ∗ R) post := by
  intro k
  induction k with
  | zero =>
    intro _ hfn rb h0 h19 h20 h21 h22 h29 hsprb hcs
    have hfn0 : findLastNl bs bs.length = 0 := hfn.symm
    have hrb : rb = { rb with x0 := wpos, x19 := 0#64, x20 := s, x21 := f, x22 := BitVec.ofNat 64 bs.length,
                              x29 := rb0.sp - 48#64, sp := rb0.sp - 48#64 } := by
      cases rb; dsimp only at h0 h19 h20 h21 h22 h29 hsprb; subst h0 h19 h20 h21 h22 h29 hsprb; rfl
    rw [hrb]
    sym_step; sym_step
    refine Reaches.mono_pre (by sep_cancel) (hZero hfn0 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x29_eq := rfl, sp_eq := rfl,
              x23_eq := hcs.x23_eq, x24_eq := hcs.x24_eq, x25_eq := hcs.x25_eq, x26_eq := hcs.x26_eq,
              x27_eq := hcs.x27_eq, x28_eq := hcs.x28_eq, d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq,
              d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq, d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq,
              d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq }
  | succ k' ih =>
    intro hk hfn rb h0 h19 h20 h21 h22 h29 hsprb hcs
    have hk64 : k' + 1 < 2 ^ 64 := by omega
    have hrb : rb = { rb with x0 := wpos, x19 := BitVec.ofNat 64 (k' + 1), x20 := s, x21 := f,
                              x22 := BitVec.ofNat 64 bs.length,
                              x29 := rb0.sp - 48#64, sp := rb0.sp - 48#64 } := by
      cases rb; dsimp only at h0 h19 h20 h21 h22 h29 hsprb; subst h0 h19 h20 h21 h22 h29 hsprb; rfl
    rw [hrb]
    have hne0 : (BitVec.ofNat 64 (k' + 1) == 0#64) = false := beq_false_of_ne (ofNat_ne_zero_fx hk64)
    sym_step; sym_branch
    rw [ofNat_sub_one_fx]
    have hk_lt : k' < bs.length := by omega
    have heqSplit : ptsTo s dqS bs =
        (ptsTo s dqS (bs.take k') ∗ ptsTo (s + BitVec.ofNat 64 k') dqS [bs.getD k' 0#8] ∗
        ptsTo (s + BitVec.ofNat 64 (k' + 1)) dqS (bs.drop (k' + 1))) := by
      have h1 := ptsTo_append (addr := s) (dq := dqS) (bs1 := bs.take k') (bs2 := bs.drop k')
        (by rw [List.length_take, List.length_drop]; omega)
      have h2 := ptsTo_append (addr := s + BitVec.ofNat 64 k') (dq := dqS)
        (bs1 := [bs.getD k' 0#8]) (bs2 := bs.drop (k' + 1))
        (by simp only [List.length_singleton, List.length_drop]; omega)
      have htake_drop : bs.take k' ++ bs.drop k' = bs := List.take_append_drop k' bs
      have hdrop_eq : bs.drop k' = bs.getD k' 0#8 :: bs.drop (k' + 1) := by
        rw [List.drop_eq_getElem_cons hk_lt]; simp [List.getD, hk_lt]
      have hlen_take : (bs.take k').length = k' := by rw [List.length_take]; omega
      have haddr : s + BitVec.ofNat 64 k' + BitVec.ofNat 64 1 = s + BitVec.ofNat 64 (k' + 1) := by bv_omega
      calc ptsTo s dqS bs
          = ptsTo s dqS (bs.take k' ++ bs.drop k') := by rw [htake_drop]
        _ = (ptsTo s dqS (bs.take k') ∗ ptsTo (s + BitVec.ofNat 64 k') dqS (bs.drop k')) := by rw [h1, hlen_take]
        _ = (ptsTo s dqS (bs.take k') ∗ ptsTo (s + BitVec.ofNat 64 k') dqS ([bs.getD k' 0#8] ++ bs.drop (k' + 1))) := by
              rw [hdrop_eq]; rfl
        _ = (ptsTo s dqS (bs.take k') ∗ ptsTo (s + BitVec.ofNat 64 k') dqS [bs.getD k' 0#8] ∗
              ptsTo (s + BitVec.ofNat 64 (k' + 1)) dqS (bs.drop (k' + 1))) := by
              rw [h2, List.length_singleton, haddr]
    have hsplit : ptsTo s dqS bs ⊢
        ptsTo s dqS (bs.take k') ∗ ptsTo (s + BitVec.ofNat 64 k') dqS [bs.getD k' 0#8] ∗
        ptsTo (s + BitVec.ofNat 64 (k' + 1)) dqS (bs.drop (k' + 1)) := by
      rw [heqSplit]; exact Entails.rfl
    have hmerge :
        ptsTo s dqS (bs.take k') ∗ ptsTo (s + BitVec.ofNat 64 k') dqS [bs.getD k' 0#8] ∗
        ptsTo (s + BitVec.ofNat 64 (k' + 1)) dqS (bs.drop (k' + 1)) ⊢ ptsTo s dqS bs := by
      rw [heqSplit]; exact Entails.rfl
    refine Reaches.mono_pre
      (P' := (ptsTo s dqS (bs.take k') ∗ ptsTo (s + BitVec.ofNat 64 k') dqS [bs.getD k' 0#8] ∗
              ptsTo (s + BitVec.ofNat 64 (k' + 1)) dqS (bs.drop (k' + 1))) ∗ _)
      (Entails.trans (by sep_perm) (sepConj_mono hsplit Entails.rfl)) ?_
    sym_steps
    cases hnl : (bs.getD k' 0#8 == 0x0a#8)
    · have hne10 : (BitVec.zeroExtend 32 (bs.getD k' 0#8) != BitVec.truncate 32 10#64) = true := by
        simp only [bne, zext32_eq_10_iff, hnl]; decide
      sym_branch
      sym_step
      have hfn' : findLastNl bs k' = findLastNl bs bs.length := by
        simp only [findLastNl, hnl, Bool.false_eq_true, ↓reduceIte] at hfn; exact hfn
      refine Reaches.mono_pre
        (P' := ptsTo s dqS bs ∗ _)
        (Entails.trans (by sep_perm) (sepConj_mono hmerge Entails.rfl)) ?_
      refine Reaches.mono_pre (by sep_cancel) (ih (by omega) hfn' _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                x23_eq := hcs.x23_eq, x24_eq := hcs.x24_eq, x25_eq := hcs.x25_eq, x26_eq := hcs.x26_eq,
                x27_eq := hcs.x27_eq, x28_eq := hcs.x28_eq, d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq,
                d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq, d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq,
                d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq }
    · have heq10 : (BitVec.zeroExtend 32 (bs.getD k' 0#8) != BitVec.truncate 32 10#64) = false := by
        simp only [bne, zext32_eq_10_iff, hnl]; decide
      sym_branch
      have hfn_eq : k' + 1 = findLastNl bs bs.length := by
        simp only [findLastNl, hnl, ↓reduceIte] at hfn; exact hfn
      refine Reaches.mono_pre
        (P' := ptsTo s dqS bs ∗ _)
        (Entails.trans (by sep_perm) (sepConj_mono hmerge Entails.rfl)) ?_
      refine Reaches.mono_pre (by sep_cancel) (hFound (k' + 1) _ hfn_eq (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                x23_eq := hcs.x23_eq, x24_eq := hcs.x24_eq, x25_eq := hcs.x25_eq, x26_eq := hcs.x26_eq,
                x27_eq := hcs.x27_eq, x28_eq := hcs.x28_eq, d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq,
                d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq, d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq,
                d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq }

private theorem fwritex_direct_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxW : SepProp} [SepPersistent ctxW]
    (s l f wend wpos writeFn : BitVec 64) (dqW : Dfrac) (wStk : Nat)
    (P : SepProp) (Q : MachineRegs → SepProp)
    (hW : AbiCallOk onExit writeFn ctxW
      { stackNeed := wStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = s ∧ rb.x2 = l⌝ ∗
          ptsTo (f + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗
          ptsTo (f + 0x48#64) dqW (leBytes64 writeFn) ∗ P,
        post := fun _ rb' => Q rb' }) :
    AbiCallOk onExit (pl.atomAddr fwritexAtom.id)
      (CodeAtomLoaded fwritexAtom pl ∗ ctxW)
      (fwritexDirectSpec s l f wend wpos writeFn dqW wStk P Q) := by
  intro rb0 cap hsp hcap
  dsimp only [fwritexDirectSpec] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = s ∧ rb0.x1 = l ∧ rb0.x2 = f ∧ wend ≠ 0#64 ∧ wend - wpos < l⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx2, hwend, hlt⟩ => ?_)
  have hcap48 : 48 ≤ cap := by omega
  have hcapW : wStk ≤ cap := by omega
  sym_stack_alloc 48
  rw [← hx0, ← hx1, ← hx2] at hW ⊢
  rw [← hx1] at hlt
  refine Reaches.mono_pre
    (P' := (ptsToUninit (rb0.sp - 48#64) 16 ∗ ptsToUninit (rb0.sp - 48#64 + 16#64) 16 ∗
            ptsToUninit (rb0.sp - 48#64 + 32#64) 16) ∗
           (ptsTo (rb0.x2 + 0x20#64) .full (leBytes64 wend) ∗
            ptsTo (rb0.x2 + 0x20#64 + 8#64) .full (leBytes64 wpos)) ∗ _)
    (Entails.trans (by sep_perm)
      (sepConj_mono (split_ptsToUninit_48_fx (rb0.sp - 48#64))
        (sepConj_mono (split_ptsTo_8_8_fx (rb0.x2 + 0x20#64) wend wpos) Entails.rfl))) ?_
  have h28 : rb0.x2 + 0x20#64 + 8#64 = rb0.x2 + 0x28#64 := by bv_omega
  rw [h28]
  have hlenWend : (leBytes64 wend).length = 8 := leBytes64_len_fx _
  have hlenWpos : (leBytes64 wpos).length = 8 := leBytes64_len_fx _
  have hlenWf : (leBytes64 writeFn).length = 8 := leBytes64_len_fx _
  sym_steps
  have hne0 : (wend == 0#64) = false := beq_false_of_ne hwend
  sym_branch
  sym_steps
  have hlo : decide (wend - wpos < rb0.x1) = true := decide_eq_true hlt
  sym_branch
  sym_steps
  sym_stack_free
  have hm := merge_ptsTo_8_8_fx (rb0.x2 + 0x20#64) wend wpos
  rw [h28] at hm
  refine Reaches.mono_pre
    (P' := ptsTo (rb0.x2 + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono hm Entails.rfl)) ?_
  sym_step
  let rb1 : MachineRegs := { rb0 with x0 := rb0.x2, x1 := rb0.x0, x2 := rb0.x1, x3 := writeFn, x16 := writeFn,
                                      pstate := subPState (wend - wpos) rb0.x1 }
  have hcs01 : CalleeSavedPreserved rb0 rb1 := {}
  have hWInst := hW rb1 cap hsp hcapW
  have hpre : (emp : SepProp) ⊢ ⌜rb1.x0 = rb0.x2 ∧ rb1.x1 = rb0.x0 ∧ rb1.x2 = rb0.x1⌝ :=
    pure_intro ⟨rfl, rfl, rfl⟩
  refine Reaches.conseq ?_ (fun pc' => ?_) hWInst
  · exact Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
      (Entails.trans (sepConj_mono hpre Entails.rfl) (by dsimp only [rb1]; sep_cancel))
  · refine Entails.trans (by sep_perm) ?_
    refine sepConj_mono Entails.rfl ?_
    refine sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb')
    refine Entails.trans (Q := ⌜CalleeSavedPreserved rb1 rb'⌝ ∗ _) (by sep_perm) ?_
    refine pure_sepConj_elim_left fun hcs1 => ?_
    exact Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
      (Entails.trans (sepConj_mono (pure_intro (CalleeSavedPreserved.trans hcs01 hcs1)) Entails.rfl) (by sep_perm))

private theorem fwritex_buf_noflush_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxMc : SepProp} [SepPersistent ctxMc]
    (s f wend wpos : BitVec 64) (lbf : BitVec 32)
    (bs dstOld : List (BitVec 8)) (dqS dqLbf : Dfrac) (mcStk : Nat)
    (hVen : pl.veneerAt fwritexAtom.id 204 = none)
    (hMc : AbiCallOk onExit (pl.symAddr "memcpy") ctxMc
      { stackNeed := mcStk,
        pre := fun rb => ⌜rb.x0 = wpos ∧ rb.x1 = s ∧ rb.x2 = BitVec.ofNat 64 bs.length⌝ ∗
          ptsTo wpos .full dstOld ∗ ptsTo s dqS bs,
        post := fun _ _ => ptsTo wpos .full bs ∗ ptsTo s dqS bs }) :
    AbiCallOk onExit (pl.atomAddr fwritexAtom.id)
      (CodeAtomLoaded fwritexAtom pl ∗ ctxMc)
      (fwritexBufNoFlushSpec s f wend wpos lbf bs dstOld dqS dqLbf mcStk) := by
  intro rb0 cap hsp hcap
  dsimp only [fwritexBufNoFlushSpec] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = s ∧ rb0.x1 = BitVec.ofNat 64 bs.length ∧ rb0.x2 = f ∧
      wend ≠ 0#64 ∧ BitVec.ofNat 64 bs.length ≤ wend - wpos ∧
      bs.length < 2 ^ 64 ∧ dstOld.length = bs.length ∧
      (lbf.toInt < 0 ∨ findLastNl bs bs.length = 0)⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx2, hwend, hle, hlen64, hdst, hcond⟩ => ?_)
  have hcap48 : 48 ≤ cap := by omega
  sym_stack_alloc 48
  rw [← hx0] at hMc ⊢
  rw [← hx2]
  refine Reaches.mono_pre
    (P' := (ptsToUninit (rb0.sp - 48#64) 16 ∗ ptsToUninit (rb0.sp - 48#64 + 16#64) 16 ∗
            ptsToUninit (rb0.sp - 48#64 + 32#64) 16) ∗
           (ptsTo (rb0.x2 + 0x20#64) .full (leBytes64 wend) ∗
            ptsTo (rb0.x2 + 0x20#64 + 8#64) .full (leBytes64 wpos)) ∗ _)
    (Entails.trans (by sep_perm)
      (sepConj_mono (split_ptsToUninit_48_fx (rb0.sp - 48#64))
        (sepConj_mono (split_ptsTo_8_8_fx (rb0.x2 + 0x20#64) wend wpos) Entails.rfl))) ?_
  have h28 : rb0.x2 + 0x20#64 + 8#64 = rb0.x2 + 0x28#64 := by bv_omega
  rw [h28]
  have hlenWend : (leBytes64 wend).length = 8 := leBytes64_len_fx _
  have hlenWpos : (leBytes64 wpos).length = 8 := leBytes64_len_fx _
  have hlenLbf : (leBytes32 lbf).length = 4 := leBytes32_len_fx _
  have hC4 : ∀ (rb : MachineRegs),
      rb.x0 = wpos → rb.x19 = BitVec.ofNat 64 bs.length → rb.x20 = rb0.x0 → rb.x21 = rb0.x2 →
      rb.x22 = BitVec.ofNat 64 bs.length → rb.x29 = rb0.sp - 48#64 → rb.sp = rb0.sp - 48#64 →
      CalleeSavedPreserved { rb0 with x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
                                      x29 := rb.x29, sp := rb.sp } rb →
      Reaches onExit (pl.atomAddr fwritexAtom.id + 196#64)
        (CodeAtomLoaded fwritexAtom pl ∗ ctxMc ∗ regsOwn rb ∗
         ptsTo (rb0.sp - 48#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
         ptsTo (rb0.sp - 48#64 + 16#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
         ptsTo (rb0.sp - 48#64 + 32#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
         StackBelow (rb0.sp - 48#64) (cap - 48) ∗
         ptsTo rb0.x0 dqS bs ∗ ptsTo wpos .full dstOld ∗
         ptsTo (rb0.x2 + 0x20#64) .full (leBytes64 wend) ∗
         ptsTo (rb0.x2 + 0x28#64) .full (leBytes64 wpos) ∗
         ptsTo (rb0.x2 + 0x90#64) dqLbf (leBytes32 lbf))
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp cap ∗
          ⌜rb'.x0 = BitVec.ofNat 64 bs.length⌝ ∗
          ptsTo rb0.x0 dqS bs ∗ ptsTo wpos .full bs ∗
          ptsTo (rb0.x2 + 0x20#64) .full (leBytes64 wend ++ leBytes64 (wpos + BitVec.ofNat 64 bs.length)) ∗
          ptsTo (rb0.x2 + 0x90#64) dqLbf (leBytes32 lbf)) := by
    intro rb h0 h19 h20 h21 h22 h29 hsprb hcs
    have hrb : rb = { rb with x0 := wpos, x19 := BitVec.ofNat 64 bs.length, x20 := rb0.x0,
                              x21 := rb0.x2, x22 := BitVec.ofNat 64 bs.length,
                              x29 := rb0.sp - 48#64, sp := rb0.sp - 48#64 } := by
      cases rb; dsimp only at h0 h19 h20 h21 h22 h29 hsprb; subst h0 h19 h20 h21 h22 h29 hsprb; rfl
    rw [hrb]
    sym_steps
    sym_call hMc
    sym_steps
    have hm := merge_ptsTo_8_8_fx (rb0.x2 + 0x20#64) wend (wpos + BitVec.ofNat 64 bs.length)
    rw [h28] at hm
    refine Reaches.mono_pre
      (P' := ptsTo (rb0.x2 + 0x20#64) .full (leBytes64 wend ++ leBytes64 (wpos + BitVec.ofNat 64 bs.length)) ∗ _)
      (Entails.trans (by sep_perm) (sepConj_mono hm Entails.rfl)) ?_
    sym_stack_free
    sym_ret
  sym_steps
  have hne0 : (wend == 0#64) = false := beq_false_of_ne hwend
  sym_branch
  sym_steps
  rw [hx1]
  have hge : decide (wend - wpos < BitVec.ofNat 64 bs.length) = false :=
    decide_eq_false (by bv_omega)
  sym_branch
  sym_steps
  by_cases hlbf : lbf.toInt < 0
  · have hb31 : (BitVec.zeroExtend 64 lbf).getLsbD 31 = true := bit31_of_lt_zero_fx lbf hlbf
    sym_branch
    sym_step
    refine Reaches.mono_pre (by sep_cancel) (hC4 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x29_eq := rfl, sp_eq := rfl }
  · have hnoNl : findLastNl bs bs.length = 0 := hcond.resolve_left hlbf
    have hb31 : (BitVec.zeroExtend 64 lbf).getLsbD 31 = false := bit31_of_ge_zero_fx lbf (by omega)
    sym_branch
    refine Reaches.mono_pre (by sep_cancel)
      (fwritex_scan_loop_ok onExit pl rb0 rb0.x0 rb0.x2 wpos bs dqS
        (ctxMc ∗
         ptsTo (rb0.sp - 48#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
         ptsTo (rb0.sp - 48#64 + 16#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
         ptsTo (rb0.sp - 48#64 + 32#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
         StackBelow (rb0.sp - 48#64) (cap - 48) ∗
         ptsTo wpos .full dstOld ∗
         ptsTo (rb0.x2 + 0x20#64) .full (leBytes64 wend) ∗
         ptsTo (rb0.x2 + 0x28#64) .full (leBytes64 wpos) ∗
         ptsTo (rb0.x2 + 0x90#64) dqLbf (leBytes32 lbf)) _ hlen64
        (fun _ rb h0 h19 h20 h21 h22 h29 hsprb hcs => by
          have hrb : rb = { rb with x0 := wpos, x19 := 0#64, x20 := rb0.x0, x21 := rb0.x2,
                                    x22 := BitVec.ofNat 64 bs.length,
                                    x29 := rb0.sp - 48#64, sp := rb0.sp - 48#64 } := by
            cases rb; dsimp only at h0 h19 h20 h21 h22 h29 hsprb; subst h0 h19 h20 h21 h22 h29 hsprb; rfl
          rw [hrb]
          sym_step
          refine Reaches.mono_pre (by sep_cancel) (hC4 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
          · rfl
          · rfl
          · rfl
          · rfl
          · rfl
          · rfl
          · rfl
          · exact { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                    x23_eq := hcs.x23_eq, x24_eq := hcs.x24_eq, x25_eq := hcs.x25_eq, x26_eq := hcs.x26_eq,
                    x27_eq := hcs.x27_eq, x28_eq := hcs.x28_eq, d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq,
                    d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq, d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq,
                    d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq })
        (fun i _ hi hpos => by omega)
        bs.length (Nat.le_refl _) rfl _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x29_eq := rfl, sp_eq := rfl }

private theorem fwritex_towrite_fail_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxTw : SepProp} [SepPersistent ctxTw]
    (s l f wpos twRet : BitVec 64) (twStk : Nat) (P Q : SepProp)
    (hNe : BitVec.truncate 32 twRet ≠ 0#32)
    (hVen : pl.veneerAt fwritexAtom.id 72 = none)
    (hTw : AbiCallOk onExit (pl.symAddr "__towrite") ctxTw
      { stackNeed := twStk,
        pre := fun rb => ⌜rb.x0 = f⌝ ∗ ptsTo (f + 0x20#64) .full (leBytes64 0#64 ++ leBytes64 wpos) ∗ P,
        post := fun _ rb' => ⌜rb'.x0 = twRet⌝ ∗ Q }) :
    AbiCallOk onExit (pl.atomAddr fwritexAtom.id)
      (CodeAtomLoaded fwritexAtom pl ∗ ctxTw)
      (fwritexTowriteFailSpec s l f wpos twStk P Q) := by
  intro rb0 cap hsp hcap
  dsimp only [fwritexTowriteFailSpec] at hcap ⊢
  refine Reaches.mono_pre (P' := ⌜rb0.x0 = s ∧ rb0.x1 = l ∧ rb0.x2 = f⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun ⟨hx0, hx1, hx2⟩ => ?_)
  have hcap48 : 48 ≤ cap := by omega
  sym_stack_alloc 48
  rw [← hx2] at hTw ⊢
  refine Reaches.mono_pre
    (P' := (ptsToUninit (rb0.sp - 48#64) 16 ∗ ptsToUninit (rb0.sp - 48#64 + 16#64) 16 ∗
            ptsToUninit (rb0.sp - 48#64 + 32#64) 16) ∗
           (ptsTo (rb0.x2 + 0x20#64) .full (leBytes64 0#64) ∗
            ptsTo (rb0.x2 + 0x20#64 + 8#64) .full (leBytes64 wpos)) ∗ _)
    (Entails.trans (by sep_perm)
      (sepConj_mono (split_ptsToUninit_48_fx (rb0.sp - 48#64))
        (sepConj_mono (split_ptsTo_8_8_fx (rb0.x2 + 0x20#64) 0#64 wpos) Entails.rfl))) ?_
  have hlen0 : (leBytes64 0#64).length = 8 := leBytes64_len_fx _
  sym_steps
  refine Reaches.mono_pre
    (P' := ptsTo (rb0.x2 + 0x20#64) .full (leBytes64 0#64 ++ leBytes64 wpos) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono (merge_ptsTo_8_8_fx (rb0.x2 + 0x20#64) 0#64 wpos) Entails.rfl)) ?_
  sym_call hTw
  refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = twRet⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hret => ?_)
  rw [hret]
  have hneB : (BitVec.truncate 32 twRet == 0#32) = false := beq_false_of_ne hNe
  sym_branch
  sym_steps
  sym_stack_free
  sym_ret

private theorem fwritex_buf_lineflush_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxW ctxMc : SepProp} [SepPersistent ctxW] [SepPersistent ctxMc]
    (s f wend wpos wpos1 writeFn wRet : BitVec 64) (lbf : BitVec 32)
    (bs dstOld : List (BitVec 8)) (dqS dqLbf dqW : Dfrac) (wStk mcStk : Nat) (P Q : SepProp)
    (hVen : pl.veneerAt fwritexAtom.id 204 = none)
    (hW : AbiCallOk onExit writeFn ctxW
      { stackNeed := wStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = s ∧ rb.x2 = BitVec.ofNat 64 (findLastNl bs bs.length)⌝ ∗
          ptsTo s dqS (bs.take (findLastNl bs bs.length)) ∗
          ptsTo (f + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗
          ptsTo (f + 0x48#64) dqW (leBytes64 writeFn) ∗
          ptsTo (f + 0x90#64) dqLbf (leBytes32 lbf) ∗ P,
        post := fun _ rb' => ⌜rb'.x0 = wRet⌝ ∗
          ptsTo s dqS (bs.take (findLastNl bs bs.length)) ∗
          (if wRet < BitVec.ofNat 64 (findLastNl bs bs.length) then Q
           else ptsTo (f + 0x28#64) .full (leBytes64 wpos1) ∗ ptsTo wpos1 .full dstOld ∗ Q) })
    (hMc : BitVec.ofNat 64 (findLastNl bs bs.length) ≤ wRet →
      AbiCallOk onExit (pl.symAddr "memcpy") ctxMc
        { stackNeed := mcStk,
          pre := fun rb =>
            ⌜rb.x0 = wpos1 ∧ rb.x1 = s + BitVec.ofNat 64 (findLastNl bs bs.length) ∧
              rb.x2 = BitVec.ofNat 64 (bs.length - findLastNl bs bs.length)⌝ ∗
            ptsTo wpos1 .full dstOld ∗
            ptsTo (s + BitVec.ofNat 64 (findLastNl bs bs.length)) dqS (bs.drop (findLastNl bs bs.length)),
          post := fun _ _ =>
            ptsTo wpos1 .full (bs.drop (findLastNl bs bs.length)) ∗
            ptsTo (s + BitVec.ofNat 64 (findLastNl bs bs.length)) dqS (bs.drop (findLastNl bs bs.length)) }) :
    AbiCallOk onExit (pl.atomAddr fwritexAtom.id)
      (CodeAtomLoaded fwritexAtom pl ∗ ctxW ∗ ctxMc)
      (fwritexBufLineFlushSpec s f wend wpos wpos1 writeFn wRet lbf bs dstOld dqS dqLbf dqW wStk mcStk P Q) := by
  intro rb0 cap hsp hcap
  dsimp only [fwritexBufLineFlushSpec] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = s ∧ rb0.x1 = BitVec.ofNat 64 bs.length ∧ rb0.x2 = f ∧
      wend ≠ 0#64 ∧ BitVec.ofNat 64 bs.length ≤ wend - wpos ∧
      bs.length < 2 ^ 64 ∧ 0 ≤ lbf.toInt ∧ 0 < findLastNl bs bs.length ∧
      (BitVec.ofNat 64 (findLastNl bs bs.length) ≤ wRet → dstOld.length = bs.length - findLastNl bs bs.length)⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx2, hwend, hle, hlen64, hlbfGe, hpos, _⟩ => ?_)
  have hcap48 : 48 ≤ cap := by omega
  sym_stack_alloc 48
  rw [← hx0] at hW hMc ⊢
  rw [← hx2] at hW ⊢
  refine Reaches.mono_pre
    (P' := (ptsToUninit (rb0.sp - 48#64) 16 ∗ ptsToUninit (rb0.sp - 48#64 + 16#64) 16 ∗
            ptsToUninit (rb0.sp - 48#64 + 32#64) 16) ∗
           (ptsTo (rb0.x2 + 0x20#64) .full (leBytes64 wend) ∗
            ptsTo (rb0.x2 + 0x20#64 + 8#64) .full (leBytes64 wpos)) ∗ _)
    (Entails.trans (by sep_perm)
      (sepConj_mono (split_ptsToUninit_48_fx (rb0.sp - 48#64))
        (sepConj_mono (split_ptsTo_8_8_fx (rb0.x2 + 0x20#64) wend wpos) Entails.rfl))) ?_
  have h28 : rb0.x2 + 0x20#64 + 8#64 = rb0.x2 + 0x28#64 := by bv_omega
  rw [h28]
  have hlenWend : (leBytes64 wend).length = 8 := leBytes64_len_fx _
  have hlenWpos : (leBytes64 wpos).length = 8 := leBytes64_len_fx _
  have hlenLbf : (leBytes32 lbf).length = 4 := leBytes32_len_fx _
  have hlenWf : (leBytes64 writeFn).length = 8 := leBytes64_len_fx _
  sym_steps
  have hne0 : (wend == 0#64) = false := beq_false_of_ne hwend
  sym_branch
  sym_steps
  rw [hx1]
  have hge : decide (wend - wpos < BitVec.ofNat 64 bs.length) = false :=
    decide_eq_false (by bv_omega)
  sym_branch
  sym_steps
  have hb31 : (BitVec.zeroExtend 64 lbf).getLsbD 31 = false := bit31_of_ge_zero_fx lbf hlbfGe
  sym_branch
  refine Reaches.mono_pre (by sep_cancel)
    (fwritex_scan_loop_ok onExit pl rb0 rb0.x0 rb0.x2 wpos bs dqS
      (ctxW ∗ ctxMc ∗
       ptsTo (rb0.sp - 48#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
       ptsTo (rb0.sp - 48#64 + 16#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
       ptsTo (rb0.sp - 48#64 + 32#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
       StackBelow (rb0.sp - 48#64) (cap - 48) ∗
       ptsTo (rb0.x2 + 0x20#64) .full (leBytes64 wend) ∗
       ptsTo (rb0.x2 + 0x28#64) .full (leBytes64 wpos) ∗
       ptsTo (rb0.x2 + 0x48#64) dqW (leBytes64 writeFn) ∗
       ptsTo (rb0.x2 + 0x90#64) dqLbf (leBytes32 lbf) ∗ P) _ hlen64
      (fun hfn0 _ _ _ _ _ _ _ _ _ => by omega)
      (fun i rb hi _ _ h19 h20 h21 h22 h29 hsprb hcs => by
        subst hi
        have hrb : rb = { rb with x19 := BitVec.ofNat 64 (findLastNl bs bs.length), x20 := rb0.x0,
                                  x21 := rb0.x2, x22 := BitVec.ofNat 64 bs.length,
                                  x29 := rb0.sp - 48#64, sp := rb0.sp - 48#64 } := by
          cases rb; dsimp only at h19 h20 h21 h22 h29 hsprb; subst h19 h20 h21 h22 h29 hsprb; rfl
        rw [hrb]
        have hi_le : findLastNl bs bs.length ≤ bs.length := findLastNl_le bs bs.length
        have heqS : ptsTo rb0.x0 dqS bs =
            (ptsTo rb0.x0 dqS (bs.take (findLastNl bs bs.length)) ∗
            ptsTo (rb0.x0 + BitVec.ofNat 64 (findLastNl bs bs.length)) dqS (bs.drop (findLastNl bs bs.length))) := by
          have h := ptsTo_append (addr := rb0.x0) (dq := dqS)
            (bs1 := bs.take (findLastNl bs bs.length)) (bs2 := bs.drop (findLastNl bs bs.length))
            (by rw [List.length_take, List.length_drop]; omega)
          have hlen_t : (bs.take (findLastNl bs bs.length)).length = findLastNl bs bs.length := by
            rw [List.length_take]; omega
          calc ptsTo rb0.x0 dqS bs
              = ptsTo rb0.x0 dqS (bs.take (findLastNl bs bs.length) ++ bs.drop (findLastNl bs bs.length)) := by
                  rw [List.take_append_drop]
            _ = (ptsTo rb0.x0 dqS (bs.take (findLastNl bs bs.length)) ∗
                  ptsTo (rb0.x0 + BitVec.ofNat 64 (findLastNl bs bs.length)) dqS (bs.drop (findLastNl bs bs.length))) := by
                  rw [h, hlen_t]
        have hsplitS : ptsTo rb0.x0 dqS bs ⊢
            ptsTo rb0.x0 dqS (bs.take (findLastNl bs bs.length)) ∗
            ptsTo (rb0.x0 + BitVec.ofNat 64 (findLastNl bs bs.length)) dqS (bs.drop (findLastNl bs bs.length)) := by
          rw [heqS]; exact Entails.rfl
        have hmergeS :
            ptsTo rb0.x0 dqS (bs.take (findLastNl bs bs.length)) ∗
            ptsTo (rb0.x0 + BitVec.ofNat 64 (findLastNl bs bs.length)) dqS (bs.drop (findLastNl bs bs.length)) ⊢
            ptsTo rb0.x0 dqS bs := by
          rw [heqS]; exact Entails.rfl
        have hm := merge_ptsTo_8_8_fx (rb0.x2 + 0x20#64) wend wpos
        rw [h28] at hm
        sym_steps
        refine Reaches.mono_pre
          (P' := (ptsTo rb0.x0 dqS (bs.take (findLastNl bs bs.length)) ∗
                  ptsTo (rb0.x0 + BitVec.ofNat 64 (findLastNl bs bs.length)) dqS (bs.drop (findLastNl bs bs.length))) ∗
                 ptsTo (rb0.x2 + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗ _)
          (Entails.trans (by sep_perm) (sepConj_mono hsplitS (sepConj_mono hm Entails.rfl))) ?_
        sym_call hW
        refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = wRet⌝ ∗ _) (by sep_perm)
          (Reaches.pure_left fun hwr => ?_)
        rw [hwr]
        by_cases hltW : wRet < BitVec.ofNat 64 (findLastNl bs bs.length)
        · simp only [ite_eq_left_of_eq_true (h := eq_true hltW)]
          have hhi : decide (wRet < BitVec.ofNat 64 (findLastNl bs bs.length)) = true := decide_eq_true hltW
          sym_steps
          refine Reaches.mono_pre (P' := ptsTo rb0.x0 dqS bs ∗ _)
            (Entails.trans (by sep_perm) (sepConj_mono hmergeS Entails.rfl)) ?_
          sym_stack_free
          sym_ret
        · simp only [ite_eq_right_of_eq_false (h := eq_false hltW)]
          have hleW : BitVec.ofNat 64 (findLastNl bs bs.length) ≤ wRet := by bv_omega
          have hhi : decide (wRet < BitVec.ofNat 64 (findLastNl bs bs.length)) = false := decide_eq_false hltW
          have hlenWpos1 : (leBytes64 wpos1).length = 8 := leBytes64_len_fx _
          have hsub_rem : BitVec.ofNat 64 bs.length - BitVec.ofNat 64 (findLastNl bs bs.length) =
              BitVec.ofNat 64 (bs.length - findLastNl bs bs.length) := by
            have : findLastNl bs bs.length < 2 ^ 64 := by omega
            bv_omega
          sym_steps
          rw [hsub_rem]
          have hMcInst := hMc hleW
          sym_call hMcInst
          sym_steps
          refine Reaches.mono_pre (P' := ptsTo rb0.x0 dqS bs ∗ _)
            (Entails.trans (by sep_perm) (sepConj_mono hmergeS Entails.rfl)) ?_
          sym_stack_free
          sym_ret)
      bs.length (Nat.le_refl _) rfl _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x29_eq := rfl, sp_eq := rfl }

/-- Shared `__fwritex` entry when `wend = 0`: allocates 48B frame, calls `__towrite(f)` (succeeding
    with `w0 = 0` and producing `(wend1, wpos1)`), reloads `x1 = wend1`, and jumps to `+0x24`. -/
private theorem fwritex_towrite_enter (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxTw ctxRest : SepProp} [SepPersistent ctxTw] [SepPersistent ctxRest]
    (rb0 : MachineRegs) (cap : Nat) (wpos wend1 wpos1 : BitVec 64) (twStk : Nat)
    (P M : SepProp) (Q : BitVec 64 → SepProp)
    (hsp : rb0.sp.toNat % 16 = 0) (hcap : 48 + twStk ≤ cap)
    (hVenTw : pl.veneerAt fwritexAtom.id 72 = none)
    (hTw : AbiCallOk onExit (pl.symAddr "__towrite") ctxTw
      { stackNeed := twStk,
        pre := fun rb => ⌜rb.x0 = rb0.x2⌝ ∗
          ptsTo (rb0.x2 + 0x20#64) .full (leBytes64 0#64 ++ leBytes64 wpos) ∗ P,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = 0#32⌝ ∗
          ptsTo (rb0.x2 + 0x20#64) .full (leBytes64 wend1 ++ leBytes64 wpos1) ∗ M })
    (hCont : ∀ (rb : MachineRegs),
      48 ≤ rb0.sp.toNat →
      rb.x1 = wend1 → rb.x20 = rb0.x0 → rb.x21 = rb0.x2 → rb.x22 = rb0.x1 →
      rb.x29 = rb0.sp - 48#64 → rb.sp = rb0.sp - 48#64 →
      CalleeSavedPreserved { rb0 with x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
                                      x29 := rb.x29, sp := rb.sp } rb →
      Reaches onExit (pl.atomAddr fwritexAtom.id + 36#64)
        (CodeAtomLoaded fwritexAtom pl ∗ ctxTw ∗ ctxRest ∗ regsOwn rb ∗
         ptsTo (rb0.sp - 48#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
         ptsTo (rb0.sp - 48#64 + 16#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
         ptsTo (rb0.sp - 48#64 + 32#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
         StackBelow (rb0.sp - 48#64) (cap - 48) ∗
         ptsTo (rb0.x2 + 0x20#64) .full (leBytes64 wend1) ∗
         ptsTo (rb0.x2 + 0x28#64) .full (leBytes64 wpos1) ∗ M) Q) :
    Reaches onExit (pl.atomAddr fwritexAtom.id)
      (CodeAtomLoaded fwritexAtom pl ∗ ctxTw ∗ ctxRest ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗
       ptsTo (rb0.x2 + 0x20#64) .full (leBytes64 0#64 ++ leBytes64 wpos) ∗ P) Q := by
  have hcap48 : 48 ≤ cap := by omega
  sym_stack_alloc 48
  refine Reaches.mono_pre
    (P' := (ptsToUninit (rb0.sp - 48#64) 16 ∗ ptsToUninit (rb0.sp - 48#64 + 16#64) 16 ∗
            ptsToUninit (rb0.sp - 48#64 + 32#64) 16) ∗
           (ptsTo (rb0.x2 + 0x20#64) .full (leBytes64 0#64) ∗
            ptsTo (rb0.x2 + 0x20#64 + 8#64) .full (leBytes64 wpos)) ∗ _)
    (Entails.trans (by sep_perm)
      (sepConj_mono (split_ptsToUninit_48_fx (rb0.sp - 48#64))
        (sepConj_mono (split_ptsTo_8_8_fx (rb0.x2 + 0x20#64) 0#64 wpos) Entails.rfl))) ?_
  have h28 : rb0.x2 + 0x20#64 + 8#64 = rb0.x2 + 0x28#64 := by bv_omega
  rw [h28]
  have hlen0 : (leBytes64 0#64).length = 8 := leBytes64_len_fx _
  sym_steps
  have hm0 := merge_ptsTo_8_8_fx (rb0.x2 + 0x20#64) 0#64 wpos
  rw [h28] at hm0
  refine Reaches.mono_pre
    (P' := ptsTo (rb0.x2 + 0x20#64) .full (leBytes64 0#64 ++ leBytes64 wpos) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono hm0 Entails.rfl)) ?_
  sym_call hTw
  refine Reaches.mono_pre (P' := ⌜BitVec.truncate 32 rb_ret.x0 = 0#32⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hret => ?_)
  have hs1 := split_ptsTo_8_8_fx (rb0.x2 + 0x20#64) wend1 wpos1
  rw [h28] at hs1
  refine Reaches.mono_pre
    (P' := (ptsTo (rb0.x2 + 0x20#64) .full (leBytes64 wend1) ∗
            ptsTo (rb0.x2 + 0x28#64) .full (leBytes64 wpos1)) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono hs1 Entails.rfl)) ?_
  have hlenWend1 : (leBytes64 wend1).length = 8 := leBytes64_len_fx _
  have hretB : (BitVec.truncate 32 rb_ret.x0 == 0#32) = true := beq_iff_eq.mpr hret
  sym_branch
  sym_step
  sym_step
  refine Reaches.mono_pre (by sep_cancel) (hCont _ hsp_bound ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x29_eq := rfl, sp_eq := rfl,
            x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl,
            d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq, d10_eq := hcs.d10_eq,
            d11_eq := hcs.d11_eq, d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq,
            d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq }

private theorem fwritex_towrite_direct_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxTw ctxW : SepProp} [SepPersistent ctxTw] [SepPersistent ctxW]
    (s l f wpos wend1 wpos1 writeFn : BitVec 64) (dqW : Dfrac) (twStk wStk : Nat)
    (P M : SepProp) (Q : MachineRegs → SepProp)
    (hVenTw : pl.veneerAt fwritexAtom.id 72 = none)
    (hTw : AbiCallOk onExit (pl.symAddr "__towrite") ctxTw
      { stackNeed := twStk,
        pre := fun rb => ⌜rb.x0 = f⌝ ∗
          ptsTo (f + 0x20#64) .full (leBytes64 0#64 ++ leBytes64 wpos) ∗ P,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = 0#32⌝ ∗
          ptsTo (f + 0x20#64) .full (leBytes64 wend1 ++ leBytes64 wpos1) ∗
          ptsTo (f + 0x48#64) dqW (leBytes64 writeFn) ∗ M })
    (hW : AbiCallOk onExit writeFn ctxW
      { stackNeed := wStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = s ∧ rb.x2 = l⌝ ∗
          ptsTo (f + 0x20#64) .full (leBytes64 wend1 ++ leBytes64 wpos1) ∗
          ptsTo (f + 0x48#64) dqW (leBytes64 writeFn) ∗ M,
        post := fun _ rb' => Q rb' }) :
    AbiCallOk onExit (pl.atomAddr fwritexAtom.id)
      (CodeAtomLoaded fwritexAtom pl ∗ ctxTw ∗ ctxW)
      (fwritexTowriteDirectSpec s l f wpos wend1 wpos1 twStk wStk P Q) := by
  intro rb0 cap hsp hcap
  dsimp only [fwritexTowriteDirectSpec] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = s ∧ rb0.x1 = l ∧ rb0.x2 = f ∧ wend1 - wpos1 < l⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx2, hlt⟩ => ?_)
  have hcapW : wStk ≤ cap := by omega
  rw [← hx2] at hTw
  rw [← hx0, ← hx1, ← hx2] at hW ⊢
  rw [← hx1] at hlt
  refine Reaches.mono_pre (by sep_cancel)
    (fwritex_towrite_enter onExit pl (ctxRest := ctxW) rb0 cap wpos wend1 wpos1 twStk P
      (ptsTo (rb0.x2 + 0x48#64) dqW (leBytes64 writeFn) ∗ M) _ hsp (by omega) hVenTw hTw
      fun rb hsp_bound h1 h20 h21 h22 h29 hsprb hcs => ?_)
  have hrb : rb = { rb with x1 := wend1, x20 := rb0.x0, x21 := rb0.x2, x22 := rb0.x1,
                            x29 := rb0.sp - 48#64, sp := rb0.sp - 48#64 } := by
    cases rb; dsimp only at h1 h20 h21 h22 h29 hsprb; subst h1 h20 h21 h22 h29 hsprb; rfl
  rw [hrb]
  have h28 : rb0.x2 + 0x20#64 + 8#64 = rb0.x2 + 0x28#64 := by bv_omega
  have hlenWpos1 : (leBytes64 wpos1).length = 8 := leBytes64_len_fx _
  have hlenWf : (leBytes64 writeFn).length = 8 := leBytes64_len_fx _
  sym_steps
  have hlo : decide (wend1 - wpos1 < rb0.x1) = true := decide_eq_true hlt
  sym_branch
  sym_steps
  sym_stack_free
  have hm := merge_ptsTo_8_8_fx (rb0.x2 + 0x20#64) wend1 wpos1
  rw [h28] at hm
  refine Reaches.mono_pre
    (P' := ptsTo (rb0.x2 + 0x20#64) .full (leBytes64 wend1 ++ leBytes64 wpos1) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono hm Entails.rfl)) ?_
  sym_step
  let rb1 : MachineRegs := { rb with x0 := rb0.x2, x1 := rb0.x0, x2 := rb0.x1, x3 := writeFn, x16 := writeFn,
                                     x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
                                     x29 := rb0.x29, x30 := rb0.x30, sp := rb0.sp,
                                     pstate := subPState (wend1 - wpos1) rb0.x1 }
  have hcs01 : CalleeSavedPreserved rb0 rb1 :=
    { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x29_eq := rfl, sp_eq := rfl,
      x23_eq := hcs.x23_eq, x24_eq := hcs.x24_eq, x25_eq := hcs.x25_eq, x26_eq := hcs.x26_eq,
      x27_eq := hcs.x27_eq, x28_eq := hcs.x28_eq, d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq,
      d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq, d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq,
      d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq }
  have hWInst := hW rb1 cap hsp hcapW
  have hpre : (emp : SepProp) ⊢ ⌜rb1.x0 = rb0.x2 ∧ rb1.x1 = rb0.x0 ∧ rb1.x2 = rb0.x1⌝ :=
    pure_intro ⟨rfl, rfl, rfl⟩
  refine Reaches.conseq ?_ (fun pc' => ?_) hWInst
  · exact Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
      (Entails.trans (sepConj_mono hpre Entails.rfl) (by dsimp only [rb1]; sep_cancel))
  · refine Entails.trans (by sep_perm) ?_
    refine sepConj_mono Entails.rfl ?_
    refine sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb')
    refine Entails.trans (Q := ⌜CalleeSavedPreserved rb1 rb'⌝ ∗ _) (by sep_perm) ?_
    refine pure_sepConj_elim_left fun hcs1 => ?_
    exact Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
      (Entails.trans (sepConj_mono (pure_intro (CalleeSavedPreserved.trans hcs01 hcs1)) Entails.rfl) (by sep_perm))

private theorem fwritex_towrite_buf_noflush_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxTw ctxMc : SepProp} [SepPersistent ctxTw] [SepPersistent ctxMc]
    (s f wpos wend1 wpos1 : BitVec 64) (lbf : BitVec 32)
    (bs dstOld : List (BitVec 8)) (dqS dqLbf : Dfrac) (twStk mcStk : Nat) (P M : SepProp)
    (hVenTw : pl.veneerAt fwritexAtom.id 72 = none)
    (hVenMc : pl.veneerAt fwritexAtom.id 204 = none)
    (hTw : AbiCallOk onExit (pl.symAddr "__towrite") ctxTw
      { stackNeed := twStk,
        pre := fun rb => ⌜rb.x0 = f⌝ ∗
          ptsTo (f + 0x20#64) .full (leBytes64 0#64 ++ leBytes64 wpos) ∗ P,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = 0#32⌝ ∗
          ptsTo (f + 0x20#64) .full (leBytes64 wend1 ++ leBytes64 wpos1) ∗
          ptsTo (f + 0x90#64) dqLbf (leBytes32 lbf) ∗ M })
    (hMc : AbiCallOk onExit (pl.symAddr "memcpy") ctxMc
      { stackNeed := mcStk,
        pre := fun rb => ⌜rb.x0 = wpos1 ∧ rb.x1 = s ∧ rb.x2 = BitVec.ofNat 64 bs.length⌝ ∗
          ptsTo wpos1 .full dstOld ∗ ptsTo s dqS bs,
        post := fun _ _ => ptsTo wpos1 .full bs ∗ ptsTo s dqS bs }) :
    AbiCallOk onExit (pl.atomAddr fwritexAtom.id)
      (CodeAtomLoaded fwritexAtom pl ∗ ctxTw ∗ ctxMc)
      (fwritexTowriteBufNoFlushSpec s f wpos wend1 wpos1 lbf bs dstOld dqS dqLbf twStk mcStk P M) := by
  intro rb0 cap hsp hcap
  dsimp only [fwritexTowriteBufNoFlushSpec] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = s ∧ rb0.x1 = BitVec.ofNat 64 bs.length ∧ rb0.x2 = f ∧
      BitVec.ofNat 64 bs.length ≤ wend1 - wpos1 ∧
      bs.length < 2 ^ 64 ∧ dstOld.length = bs.length ∧
      (lbf.toInt < 0 ∨ findLastNl bs bs.length = 0)⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx2, hle, hlen64, hdst, hcond⟩ => ?_)
  rw [← hx0] at hMc ⊢
  rw [← hx2] at hTw ⊢
  have hTw' : AbiCallOk onExit (pl.symAddr "__towrite") ctxTw
      { stackNeed := twStk,
        pre := fun rb => ⌜rb.x0 = rb0.x2⌝ ∗
          ptsTo (rb0.x2 + 0x20#64) .full (leBytes64 0#64 ++ leBytes64 wpos) ∗
          (ptsTo rb0.x0 dqS bs ∗ ptsTo wpos1 .full dstOld ∗ P),
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = 0#32⌝ ∗
          ptsTo (rb0.x2 + 0x20#64) .full (leBytes64 wend1 ++ leBytes64 wpos1) ∗
          (ptsTo rb0.x0 dqS bs ∗ ptsTo wpos1 .full dstOld ∗
           ptsTo (rb0.x2 + 0x90#64) dqLbf (leBytes32 lbf) ∗ M) } :=
    AbiCallOk.conseq (by dsimp only [AbiSpec.frame]; omega) (fun _ => by dsimp only [AbiSpec.frame]; sep_perm)
      (fun _ _ => by dsimp only [AbiSpec.frame]; sep_perm)
      (hTw.frame (ptsTo rb0.x0 dqS bs ∗ ptsTo wpos1 .full dstOld))
  refine Reaches.mono_pre (by sep_cancel)
    (fwritex_towrite_enter onExit pl (ctxRest := ctxMc) rb0 cap wpos wend1 wpos1 twStk
      (ptsTo rb0.x0 dqS bs ∗ ptsTo wpos1 .full dstOld ∗ P)
      (ptsTo rb0.x0 dqS bs ∗ ptsTo wpos1 .full dstOld ∗ ptsTo (rb0.x2 + 0x90#64) dqLbf (leBytes32 lbf) ∗ M)
      _ hsp (by omega) hVenTw hTw'
      fun rb hsp_bound h1 h20 h21 h22 h29 hsprb hcs => ?_)
  have hrb : rb = { rb with x1 := wend1, x20 := rb0.x0, x21 := rb0.x2, x22 := rb0.x1,
                            x29 := rb0.sp - 48#64, sp := rb0.sp - 48#64 } := by
    cases rb; dsimp only at h1 h20 h21 h22 h29 hsprb; subst h1 h20 h21 h22 h29 hsprb; rfl
  rw [hrb]
  have h28 : rb0.x2 + 0x20#64 + 8#64 = rb0.x2 + 0x28#64 := by bv_omega
  have hlenWpos1 : (leBytes64 wpos1).length = 8 := leBytes64_len_fx _
  have hlenLbf : (leBytes32 lbf).length = 4 := leBytes32_len_fx _
  have hC4 : ∀ (rbc : MachineRegs),
      rbc.x0 = wpos1 → rbc.x19 = BitVec.ofNat 64 bs.length → rbc.x20 = rb0.x0 → rbc.x21 = rb0.x2 →
      rbc.x22 = BitVec.ofNat 64 bs.length → rbc.x29 = rb0.sp - 48#64 → rbc.sp = rb0.sp - 48#64 →
      CalleeSavedPreserved { rb0 with x19 := rbc.x19, x20 := rbc.x20, x21 := rbc.x21, x22 := rbc.x22,
                                      x29 := rbc.x29, sp := rbc.sp } rbc →
      Reaches onExit (pl.atomAddr fwritexAtom.id + 196#64)
        (CodeAtomLoaded fwritexAtom pl ∗ ctxTw ∗ ctxMc ∗ regsOwn rbc ∗
         ptsTo (rb0.sp - 48#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
         ptsTo (rb0.sp - 48#64 + 16#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
         ptsTo (rb0.sp - 48#64 + 32#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
         StackBelow (rb0.sp - 48#64) (cap - 48) ∗
         ptsTo rb0.x0 dqS bs ∗ ptsTo wpos1 .full dstOld ∗
         ptsTo (rb0.x2 + 0x20#64) .full (leBytes64 wend1) ∗
         ptsTo (rb0.x2 + 0x28#64) .full (leBytes64 wpos1) ∗
         ptsTo (rb0.x2 + 0x90#64) dqLbf (leBytes32 lbf) ∗ M)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp cap ∗
          ⌜rb'.x0 = BitVec.ofNat 64 bs.length⌝ ∗
          ptsTo rb0.x0 dqS bs ∗ ptsTo wpos1 .full bs ∗
          ptsTo (rb0.x2 + 0x20#64) .full (leBytes64 wend1 ++ leBytes64 (wpos1 + BitVec.ofNat 64 bs.length)) ∗
          ptsTo (rb0.x2 + 0x90#64) dqLbf (leBytes32 lbf) ∗ M) := by
    intro rbc h0 h19 h20c h21c h22c h29c hspc hcsC
    have hrbc : rbc = { rbc with x0 := wpos1, x19 := BitVec.ofNat 64 bs.length, x20 := rb0.x0,
                                 x21 := rb0.x2, x22 := BitVec.ofNat 64 bs.length,
                                 x29 := rb0.sp - 48#64, sp := rb0.sp - 48#64 } := by
      cases rbc; dsimp only at h0 h19 h20c h21c h22c h29c hspc; subst h0 h19 h20c h21c h22c h29c hspc; rfl
    rw [hrbc]
    sym_steps
    sym_call hMc
    sym_steps
    have hm := merge_ptsTo_8_8_fx (rb0.x2 + 0x20#64) wend1 (wpos1 + BitVec.ofNat 64 bs.length)
    rw [h28] at hm
    refine Reaches.mono_pre
      (P' := ptsTo (rb0.x2 + 0x20#64) .full (leBytes64 wend1 ++ leBytes64 (wpos1 + BitVec.ofNat 64 bs.length)) ∗ _)
      (Entails.trans (by sep_perm) (sepConj_mono hm Entails.rfl)) ?_
    sym_stack_free
    sym_ret
  sym_steps
  rw [hx1]
  have hge : decide (wend1 - wpos1 < BitVec.ofNat 64 bs.length) = false :=
    decide_eq_false (by bv_omega)
  sym_branch
  sym_steps
  by_cases hlbf : lbf.toInt < 0
  · have hb31 : (BitVec.zeroExtend 64 lbf).getLsbD 31 = true := bit31_of_lt_zero_fx lbf hlbf
    sym_branch
    sym_step
    refine Reaches.mono_pre (by sep_cancel) (hC4 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x29_eq := rfl, sp_eq := rfl,
              x23_eq := hcs.x23_eq, x24_eq := hcs.x24_eq, x25_eq := hcs.x25_eq, x26_eq := hcs.x26_eq,
              x27_eq := hcs.x27_eq, x28_eq := hcs.x28_eq, d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq,
              d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq, d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq,
              d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq }
  · have hnoNl : findLastNl bs bs.length = 0 := hcond.resolve_left hlbf
    have hb31 : (BitVec.zeroExtend 64 lbf).getLsbD 31 = false := bit31_of_ge_zero_fx lbf (by omega)
    sym_branch
    refine Reaches.mono_pre (by sep_cancel)
      (fwritex_scan_loop_ok onExit pl rb0 rb0.x0 rb0.x2 wpos1 bs dqS
        (ctxTw ∗ ctxMc ∗
         ptsTo (rb0.sp - 48#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
         ptsTo (rb0.sp - 48#64 + 16#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
         ptsTo (rb0.sp - 48#64 + 32#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
         StackBelow (rb0.sp - 48#64) (cap - 48) ∗
         ptsTo wpos1 .full dstOld ∗
         ptsTo (rb0.x2 + 0x20#64) .full (leBytes64 wend1) ∗
         ptsTo (rb0.x2 + 0x28#64) .full (leBytes64 wpos1) ∗
         ptsTo (rb0.x2 + 0x90#64) dqLbf (leBytes32 lbf) ∗ M) _ hlen64
        (fun _ rbs h0 h19 h20s h21s h22s h29s hsps hcsS => by
          have hrbs : rbs = { rbs with x0 := wpos1, x19 := 0#64, x20 := rb0.x0, x21 := rb0.x2,
                                       x22 := BitVec.ofNat 64 bs.length,
                                       x29 := rb0.sp - 48#64, sp := rb0.sp - 48#64 } := by
            cases rbs; dsimp only at h0 h19 h20s h21s h22s h29s hsps; subst h0 h19 h20s h21s h22s h29s hsps; rfl
          rw [hrbs]
          sym_step
          refine Reaches.mono_pre (by sep_cancel) (hC4 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
          · rfl
          · rfl
          · rfl
          · rfl
          · rfl
          · rfl
          · rfl
          · exact { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                    x23_eq := hcsS.x23_eq, x24_eq := hcsS.x24_eq, x25_eq := hcsS.x25_eq, x26_eq := hcsS.x26_eq,
                    x27_eq := hcsS.x27_eq, x28_eq := hcsS.x28_eq, d8_eq := hcsS.d8_eq, d9_eq := hcsS.d9_eq,
                    d10_eq := hcsS.d10_eq, d11_eq := hcsS.d11_eq, d12_eq := hcsS.d12_eq, d13_eq := hcsS.d13_eq,
                    d14_eq := hcsS.d14_eq, d15_eq := hcsS.d15_eq })
        (fun i _ hi hpos => by omega)
        bs.length (Nat.le_refl _) rfl _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x29_eq := rfl, sp_eq := rfl,
              x23_eq := hcs.x23_eq, x24_eq := hcs.x24_eq, x25_eq := hcs.x25_eq, x26_eq := hcs.x26_eq,
              x27_eq := hcs.x27_eq, x28_eq := hcs.x28_eq, d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq,
              d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq, d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq,
              d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq }

private theorem fwritex_towrite_buf_lineflush_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxTw ctxW ctxMc : SepProp} [SepPersistent ctxTw] [SepPersistent ctxW] [SepPersistent ctxMc]
    (s f wpos wend1 wpos1 wpos2 writeFn wRet : BitVec 64) (lbf : BitVec 32)
    (bs dstOld : List (BitVec 8)) (dqS dqLbf dqW : Dfrac) (twStk wStk mcStk : Nat) (P M Q : SepProp)
    (hVenTw : pl.veneerAt fwritexAtom.id 72 = none)
    (hVenMc : pl.veneerAt fwritexAtom.id 204 = none)
    (hTw : AbiCallOk onExit (pl.symAddr "__towrite") ctxTw
      { stackNeed := twStk,
        pre := fun rb => ⌜rb.x0 = f⌝ ∗
          ptsTo (f + 0x20#64) .full (leBytes64 0#64 ++ leBytes64 wpos) ∗ P,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = 0#32⌝ ∗
          ptsTo (f + 0x20#64) .full (leBytes64 wend1 ++ leBytes64 wpos1) ∗
          ptsTo (f + 0x48#64) dqW (leBytes64 writeFn) ∗
          ptsTo (f + 0x90#64) dqLbf (leBytes32 lbf) ∗ M })
    (hW : AbiCallOk onExit writeFn ctxW
      { stackNeed := wStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = s ∧ rb.x2 = BitVec.ofNat 64 (findLastNl bs bs.length)⌝ ∗
          ptsTo s dqS (bs.take (findLastNl bs bs.length)) ∗
          ptsTo (f + 0x20#64) .full (leBytes64 wend1 ++ leBytes64 wpos1) ∗
          ptsTo (f + 0x48#64) dqW (leBytes64 writeFn) ∗
          ptsTo (f + 0x90#64) dqLbf (leBytes32 lbf) ∗ M,
        post := fun _ rb' => ⌜rb'.x0 = wRet⌝ ∗
          ptsTo s dqS (bs.take (findLastNl bs bs.length)) ∗
          (if wRet < BitVec.ofNat 64 (findLastNl bs bs.length) then Q
           else ptsTo (f + 0x28#64) .full (leBytes64 wpos2) ∗ ptsTo wpos2 .full dstOld ∗ Q) })
    (hMc : BitVec.ofNat 64 (findLastNl bs bs.length) ≤ wRet →
      AbiCallOk onExit (pl.symAddr "memcpy") ctxMc
        { stackNeed := mcStk,
          pre := fun rb =>
            ⌜rb.x0 = wpos2 ∧ rb.x1 = s + BitVec.ofNat 64 (findLastNl bs bs.length) ∧
              rb.x2 = BitVec.ofNat 64 (bs.length - findLastNl bs bs.length)⌝ ∗
            ptsTo wpos2 .full dstOld ∗
            ptsTo (s + BitVec.ofNat 64 (findLastNl bs bs.length)) dqS (bs.drop (findLastNl bs bs.length)),
          post := fun _ _ =>
            ptsTo wpos2 .full (bs.drop (findLastNl bs bs.length)) ∗
            ptsTo (s + BitVec.ofNat 64 (findLastNl bs bs.length)) dqS (bs.drop (findLastNl bs bs.length)) }) :
    AbiCallOk onExit (pl.atomAddr fwritexAtom.id)
      (CodeAtomLoaded fwritexAtom pl ∗ ctxTw ∗ ctxW ∗ ctxMc)
      (fwritexTowriteBufLineFlushSpec s f wpos wend1 wpos1 wpos2 wRet lbf bs dstOld dqS twStk wStk mcStk P Q) := by
  intro rb0 cap hsp hcap
  dsimp only [fwritexTowriteBufLineFlushSpec] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = s ∧ rb0.x1 = BitVec.ofNat 64 bs.length ∧ rb0.x2 = f ∧
      BitVec.ofNat 64 bs.length ≤ wend1 - wpos1 ∧
      bs.length < 2 ^ 64 ∧ 0 ≤ lbf.toInt ∧ 0 < findLastNl bs bs.length ∧
      (BitVec.ofNat 64 (findLastNl bs bs.length) ≤ wRet → dstOld.length = bs.length - findLastNl bs bs.length)⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx2, hle, hlen64, hlbfGe, hpos, _⟩ => ?_)
  rw [← hx0] at hW hMc ⊢
  rw [← hx2] at hTw hW ⊢
  have hTw' : AbiCallOk onExit (pl.symAddr "__towrite") ctxTw
      { stackNeed := twStk,
        pre := fun rb => ⌜rb.x0 = rb0.x2⌝ ∗
          ptsTo (rb0.x2 + 0x20#64) .full (leBytes64 0#64 ++ leBytes64 wpos) ∗ (ptsTo rb0.x0 dqS bs ∗ P),
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = 0#32⌝ ∗
          ptsTo (rb0.x2 + 0x20#64) .full (leBytes64 wend1 ++ leBytes64 wpos1) ∗
          (ptsTo rb0.x0 dqS bs ∗ ptsTo (rb0.x2 + 0x48#64) dqW (leBytes64 writeFn) ∗
           ptsTo (rb0.x2 + 0x90#64) dqLbf (leBytes32 lbf) ∗ M) } :=
    AbiCallOk.conseq (by dsimp only [AbiSpec.frame]; omega) (fun _ => by dsimp only [AbiSpec.frame]; sep_perm)
      (fun _ _ => by dsimp only [AbiSpec.frame]; sep_perm) (hTw.frame (ptsTo rb0.x0 dqS bs))
  refine Reaches.mono_pre (by sep_cancel)
    (fwritex_towrite_enter onExit pl (ctxRest := ctxW ∗ ctxMc) rb0 cap wpos wend1 wpos1 twStk
      (ptsTo rb0.x0 dqS bs ∗ P)
      (ptsTo rb0.x0 dqS bs ∗ ptsTo (rb0.x2 + 0x48#64) dqW (leBytes64 writeFn) ∗
       ptsTo (rb0.x2 + 0x90#64) dqLbf (leBytes32 lbf) ∗ M)
      _ hsp (by omega) hVenTw hTw'
      fun rb hsp_bound h1 h20 h21 h22 h29 hsprb hcs => ?_)
  have hrb : rb = { rb with x1 := wend1, x20 := rb0.x0, x21 := rb0.x2, x22 := rb0.x1,
                            x29 := rb0.sp - 48#64, sp := rb0.sp - 48#64 } := by
    cases rb; dsimp only at h1 h20 h21 h22 h29 hsprb; subst h1 h20 h21 h22 h29 hsprb; rfl
  rw [hrb]
  have h28 : rb0.x2 + 0x20#64 + 8#64 = rb0.x2 + 0x28#64 := by bv_omega
  have hlenWpos1 : (leBytes64 wpos1).length = 8 := leBytes64_len_fx _
  have hlenLbf : (leBytes32 lbf).length = 4 := leBytes32_len_fx _
  have hlenWf : (leBytes64 writeFn).length = 8 := leBytes64_len_fx _
  sym_steps
  rw [hx1]
  have hge : decide (wend1 - wpos1 < BitVec.ofNat 64 bs.length) = false :=
    decide_eq_false (by bv_omega)
  sym_branch
  sym_steps
  have hb31 : (BitVec.zeroExtend 64 lbf).getLsbD 31 = false := bit31_of_ge_zero_fx lbf hlbfGe
  sym_branch
  refine Reaches.mono_pre (by sep_cancel)
    (fwritex_scan_loop_ok onExit pl rb0 rb0.x0 rb0.x2 wpos1 bs dqS
      (ctxTw ∗ ctxW ∗ ctxMc ∗
       ptsTo (rb0.sp - 48#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
       ptsTo (rb0.sp - 48#64 + 16#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
       ptsTo (rb0.sp - 48#64 + 32#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
       StackBelow (rb0.sp - 48#64) (cap - 48) ∗
       ptsTo (rb0.x2 + 0x20#64) .full (leBytes64 wend1) ∗
       ptsTo (rb0.x2 + 0x28#64) .full (leBytes64 wpos1) ∗
       ptsTo (rb0.x2 + 0x48#64) dqW (leBytes64 writeFn) ∗
       ptsTo (rb0.x2 + 0x90#64) dqLbf (leBytes32 lbf) ∗ M) _ hlen64
      (fun hfn0 _ _ _ _ _ _ _ _ _ => by omega)
      (fun i rbs hi _ _ h19 h20s h21s h22s h29s hsps hcsS => by
        subst hi
        have hrbs : rbs = { rbs with x19 := BitVec.ofNat 64 (findLastNl bs bs.length), x20 := rb0.x0,
                                     x21 := rb0.x2, x22 := BitVec.ofNat 64 bs.length,
                                     x29 := rb0.sp - 48#64, sp := rb0.sp - 48#64 } := by
          cases rbs; dsimp only at h19 h20s h21s h22s h29s hsps; subst h19 h20s h21s h22s h29s hsps; rfl
        rw [hrbs]
        have hi_le : findLastNl bs bs.length ≤ bs.length := findLastNl_le bs bs.length
        have heqS : ptsTo rb0.x0 dqS bs =
            (ptsTo rb0.x0 dqS (bs.take (findLastNl bs bs.length)) ∗
            ptsTo (rb0.x0 + BitVec.ofNat 64 (findLastNl bs bs.length)) dqS (bs.drop (findLastNl bs bs.length))) := by
          have h := ptsTo_append (addr := rb0.x0) (dq := dqS)
            (bs1 := bs.take (findLastNl bs bs.length)) (bs2 := bs.drop (findLastNl bs bs.length))
            (by rw [List.length_take, List.length_drop]; omega)
          have hlen_t : (bs.take (findLastNl bs bs.length)).length = findLastNl bs bs.length := by
            rw [List.length_take]; omega
          calc ptsTo rb0.x0 dqS bs
              = ptsTo rb0.x0 dqS (bs.take (findLastNl bs bs.length) ++ bs.drop (findLastNl bs bs.length)) := by
                  rw [List.take_append_drop]
            _ = (ptsTo rb0.x0 dqS (bs.take (findLastNl bs bs.length)) ∗
                  ptsTo (rb0.x0 + BitVec.ofNat 64 (findLastNl bs bs.length)) dqS (bs.drop (findLastNl bs bs.length))) := by
                  rw [h, hlen_t]
        have hsplitS : ptsTo rb0.x0 dqS bs ⊢
            ptsTo rb0.x0 dqS (bs.take (findLastNl bs bs.length)) ∗
            ptsTo (rb0.x0 + BitVec.ofNat 64 (findLastNl bs bs.length)) dqS (bs.drop (findLastNl bs bs.length)) := by
          rw [heqS]; exact Entails.rfl
        have hmergeS :
            ptsTo rb0.x0 dqS (bs.take (findLastNl bs bs.length)) ∗
            ptsTo (rb0.x0 + BitVec.ofNat 64 (findLastNl bs bs.length)) dqS (bs.drop (findLastNl bs bs.length)) ⊢
            ptsTo rb0.x0 dqS bs := by
          rw [heqS]; exact Entails.rfl
        have hm := merge_ptsTo_8_8_fx (rb0.x2 + 0x20#64) wend1 wpos1
        rw [h28] at hm
        sym_steps
        refine Reaches.mono_pre
          (P' := (ptsTo rb0.x0 dqS (bs.take (findLastNl bs bs.length)) ∗
                  ptsTo (rb0.x0 + BitVec.ofNat 64 (findLastNl bs bs.length)) dqS (bs.drop (findLastNl bs bs.length))) ∗
                 ptsTo (rb0.x2 + 0x20#64) .full (leBytes64 wend1 ++ leBytes64 wpos1) ∗ _)
          (Entails.trans (by sep_perm) (sepConj_mono hsplitS (sepConj_mono hm Entails.rfl))) ?_
        sym_call hW
        refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = wRet⌝ ∗ _) (by sep_perm)
          (Reaches.pure_left fun hwr => ?_)
        rw [hwr]
        by_cases hltW : wRet < BitVec.ofNat 64 (findLastNl bs bs.length)
        · simp only [ite_eq_left_of_eq_true (h := eq_true hltW)]
          have hhi : decide (wRet < BitVec.ofNat 64 (findLastNl bs bs.length)) = true := decide_eq_true hltW
          sym_steps
          refine Reaches.mono_pre (P' := ptsTo rb0.x0 dqS bs ∗ _)
            (Entails.trans (by sep_perm) (sepConj_mono hmergeS Entails.rfl)) ?_
          sym_stack_free
          sym_ret
        · simp only [ite_eq_right_of_eq_false (h := eq_false hltW)]
          have hleW : BitVec.ofNat 64 (findLastNl bs bs.length) ≤ wRet := by bv_omega
          have hhi : decide (wRet < BitVec.ofNat 64 (findLastNl bs bs.length)) = false := decide_eq_false hltW
          have hlenWpos2 : (leBytes64 wpos2).length = 8 := leBytes64_len_fx _
          have hsub_rem : BitVec.ofNat 64 bs.length - BitVec.ofNat 64 (findLastNl bs bs.length) =
              BitVec.ofNat 64 (bs.length - findLastNl bs bs.length) := by
            have : findLastNl bs bs.length < 2 ^ 64 := by omega
            bv_omega
          sym_steps
          rw [hsub_rem]
          have hMcInst := hMc hleW
          sym_call hMcInst
          sym_steps
          refine Reaches.mono_pre (P' := ptsTo rb0.x0 dqS bs ∗ _)
            (Entails.trans (by sep_perm) (sepConj_mono hmergeS Entails.rfl)) ?_
          sym_stack_free
          sym_ret)
      bs.length (Nat.le_refl _) rfl _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x29_eq := rfl, sp_eq := rfl,
            x23_eq := hcs.x23_eq, x24_eq := hcs.x24_eq, x25_eq := hcs.x25_eq, x26_eq := hcs.x26_eq,
            x27_eq := hcs.x27_eq, x28_eq := hcs.x28_eq, d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq,
            d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq, d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq,
            d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq }

/-! ## 4. Public Interface -/

public section

/-- Persistent code context for `__fwritex`. -/
@[expose] def stdioFwritexCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded fwritexAtom pl

instance instSepPersistentStdioFwritexCodeCtx (pl : LinkPlacement) :
    SepPersistent (stdioFwritexCodeCtx pl) := by
  unfold stdioFwritexCodeCtx; infer_instance

/-- Placement conditions for `__fwritex`. -/
@[expose] def StdioFwritexPlacement (pl : LinkPlacement) : Prop :=
  pl.symAddr "__fwritex" = pl.atomAddr fwritexAtom.id ∧
  pl.veneerAt fwritexAtom.id 72 = none ∧
  pl.veneerAt fwritexAtom.id 204 = none

/-- Existential interface bundle for `__fwritex`. -/
structure StdioFwritexIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  Ctx : SepProp
  [isPers : SepPersistent Ctx]
  fwritex_direct_ok : ∀ {ctxW : SepProp} [SepPersistent ctxW]
      (s l f wend wpos writeFn : BitVec 64) (dqW : Dfrac) (wStk : Nat)
      (P : SepProp) (Q : MachineRegs → SepProp),
    AbiCallOk onExit writeFn ctxW
      { stackNeed := wStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = s ∧ rb.x2 = l⌝ ∗
          ptsTo (f + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗
          ptsTo (f + 0x48#64) dqW (leBytes64 writeFn) ∗ P,
        post := fun _ rb' => Q rb' } →
    AbiCallOk onExit (pl.symAddr "__fwritex") (Ctx ∗ ctxW)
      (fwritexDirectSpec s l f wend wpos writeFn dqW wStk P Q)
  fwritex_buf_noflush_ok : ∀ {ctxMc : SepProp} [SepPersistent ctxMc]
      (s f wend wpos : BitVec 64) (lbf : BitVec 32)
      (bs dstOld : List (BitVec 8)) (dqS dqLbf : Dfrac) (mcStk : Nat),
    AbiCallOk onExit (pl.symAddr "memcpy") ctxMc
      { stackNeed := mcStk,
        pre := fun rb => ⌜rb.x0 = wpos ∧ rb.x1 = s ∧ rb.x2 = BitVec.ofNat 64 bs.length⌝ ∗
          ptsTo wpos .full dstOld ∗ ptsTo s dqS bs,
        post := fun _ _ => ptsTo wpos .full bs ∗ ptsTo s dqS bs } →
    AbiCallOk onExit (pl.symAddr "__fwritex") (Ctx ∗ ctxMc)
      (fwritexBufNoFlushSpec s f wend wpos lbf bs dstOld dqS dqLbf mcStk)
  fwritex_buf_lineflush_ok : ∀ {ctxW ctxMc : SepProp} [SepPersistent ctxW] [SepPersistent ctxMc]
      (s f wend wpos wpos1 writeFn wRet : BitVec 64) (lbf : BitVec 32)
      (bs dstOld : List (BitVec 8)) (dqS dqLbf dqW : Dfrac) (wStk mcStk : Nat) (P Q : SepProp),
    AbiCallOk onExit writeFn ctxW
      { stackNeed := wStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = s ∧ rb.x2 = BitVec.ofNat 64 (findLastNl bs bs.length)⌝ ∗
          ptsTo s dqS (bs.take (findLastNl bs bs.length)) ∗
          ptsTo (f + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗
          ptsTo (f + 0x48#64) dqW (leBytes64 writeFn) ∗
          ptsTo (f + 0x90#64) dqLbf (leBytes32 lbf) ∗ P,
        post := fun _ rb' => ⌜rb'.x0 = wRet⌝ ∗
          ptsTo s dqS (bs.take (findLastNl bs bs.length)) ∗
          (if wRet < BitVec.ofNat 64 (findLastNl bs bs.length) then Q
           else ptsTo (f + 0x28#64) .full (leBytes64 wpos1) ∗ ptsTo wpos1 .full dstOld ∗ Q) } →
    (BitVec.ofNat 64 (findLastNl bs bs.length) ≤ wRet →
      AbiCallOk onExit (pl.symAddr "memcpy") ctxMc
        { stackNeed := mcStk,
          pre := fun rb =>
            ⌜rb.x0 = wpos1 ∧ rb.x1 = s + BitVec.ofNat 64 (findLastNl bs bs.length) ∧
              rb.x2 = BitVec.ofNat 64 (bs.length - findLastNl bs bs.length)⌝ ∗
            ptsTo wpos1 .full dstOld ∗
            ptsTo (s + BitVec.ofNat 64 (findLastNl bs bs.length)) dqS (bs.drop (findLastNl bs bs.length)),
          post := fun _ _ =>
            ptsTo wpos1 .full (bs.drop (findLastNl bs bs.length)) ∗
            ptsTo (s + BitVec.ofNat 64 (findLastNl bs bs.length)) dqS (bs.drop (findLastNl bs bs.length)) }) →
    AbiCallOk onExit (pl.symAddr "__fwritex") (Ctx ∗ ctxW ∗ ctxMc)
      (fwritexBufLineFlushSpec s f wend wpos wpos1 writeFn wRet lbf bs dstOld dqS dqLbf dqW wStk mcStk P Q)
  fwritex_towrite_fail_ok : ∀ {ctxTw : SepProp} [SepPersistent ctxTw]
      (s l f wpos twRet : BitVec 64) (twStk : Nat) (P Q : SepProp),
    BitVec.truncate 32 twRet ≠ 0#32 →
    AbiCallOk onExit (pl.symAddr "__towrite") ctxTw
      { stackNeed := twStk,
        pre := fun rb => ⌜rb.x0 = f⌝ ∗ ptsTo (f + 0x20#64) .full (leBytes64 0#64 ++ leBytes64 wpos) ∗ P,
        post := fun _ rb' => ⌜rb'.x0 = twRet⌝ ∗ Q } →
    AbiCallOk onExit (pl.symAddr "__fwritex") (Ctx ∗ ctxTw)
      (fwritexTowriteFailSpec s l f wpos twStk P Q)
  fwritex_towrite_direct_ok : ∀ {ctxTw ctxW : SepProp} [SepPersistent ctxTw] [SepPersistent ctxW]
      (s l f wpos wend1 wpos1 writeFn : BitVec 64) (dqW : Dfrac) (twStk wStk : Nat)
      (P M : SepProp) (Q : MachineRegs → SepProp),
    AbiCallOk onExit (pl.symAddr "__towrite") ctxTw
      { stackNeed := twStk,
        pre := fun rb => ⌜rb.x0 = f⌝ ∗
          ptsTo (f + 0x20#64) .full (leBytes64 0#64 ++ leBytes64 wpos) ∗ P,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = 0#32⌝ ∗
          ptsTo (f + 0x20#64) .full (leBytes64 wend1 ++ leBytes64 wpos1) ∗
          ptsTo (f + 0x48#64) dqW (leBytes64 writeFn) ∗ M } →
    AbiCallOk onExit writeFn ctxW
      { stackNeed := wStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = s ∧ rb.x2 = l⌝ ∗
          ptsTo (f + 0x20#64) .full (leBytes64 wend1 ++ leBytes64 wpos1) ∗
          ptsTo (f + 0x48#64) dqW (leBytes64 writeFn) ∗ M,
        post := fun _ rb' => Q rb' } →
    AbiCallOk onExit (pl.symAddr "__fwritex") (Ctx ∗ ctxTw ∗ ctxW)
      (fwritexTowriteDirectSpec s l f wpos wend1 wpos1 twStk wStk P Q)
  fwritex_towrite_buf_noflush_ok : ∀ {ctxTw ctxMc : SepProp} [SepPersistent ctxTw] [SepPersistent ctxMc]
      (s f wpos wend1 wpos1 : BitVec 64) (lbf : BitVec 32)
      (bs dstOld : List (BitVec 8)) (dqS dqLbf : Dfrac) (twStk mcStk : Nat) (P M : SepProp),
    AbiCallOk onExit (pl.symAddr "__towrite") ctxTw
      { stackNeed := twStk,
        pre := fun rb => ⌜rb.x0 = f⌝ ∗
          ptsTo (f + 0x20#64) .full (leBytes64 0#64 ++ leBytes64 wpos) ∗ P,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = 0#32⌝ ∗
          ptsTo (f + 0x20#64) .full (leBytes64 wend1 ++ leBytes64 wpos1) ∗
          ptsTo (f + 0x90#64) dqLbf (leBytes32 lbf) ∗ M } →
    AbiCallOk onExit (pl.symAddr "memcpy") ctxMc
      { stackNeed := mcStk,
        pre := fun rb => ⌜rb.x0 = wpos1 ∧ rb.x1 = s ∧ rb.x2 = BitVec.ofNat 64 bs.length⌝ ∗
          ptsTo wpos1 .full dstOld ∗ ptsTo s dqS bs,
        post := fun _ _ => ptsTo wpos1 .full bs ∗ ptsTo s dqS bs } →
    AbiCallOk onExit (pl.symAddr "__fwritex") (Ctx ∗ ctxTw ∗ ctxMc)
      (fwritexTowriteBufNoFlushSpec s f wpos wend1 wpos1 lbf bs dstOld dqS dqLbf twStk mcStk P M)
  fwritex_towrite_buf_lineflush_ok : ∀ {ctxTw ctxW ctxMc : SepProp}
      [SepPersistent ctxTw] [SepPersistent ctxW] [SepPersistent ctxMc]
      (s f wpos wend1 wpos1 wpos2 writeFn wRet : BitVec 64) (lbf : BitVec 32)
      (bs dstOld : List (BitVec 8)) (dqS dqLbf dqW : Dfrac) (twStk wStk mcStk : Nat) (P M Q : SepProp),
    AbiCallOk onExit (pl.symAddr "__towrite") ctxTw
      { stackNeed := twStk,
        pre := fun rb => ⌜rb.x0 = f⌝ ∗
          ptsTo (f + 0x20#64) .full (leBytes64 0#64 ++ leBytes64 wpos) ∗ P,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = 0#32⌝ ∗
          ptsTo (f + 0x20#64) .full (leBytes64 wend1 ++ leBytes64 wpos1) ∗
          ptsTo (f + 0x48#64) dqW (leBytes64 writeFn) ∗
          ptsTo (f + 0x90#64) dqLbf (leBytes32 lbf) ∗ M } →
    AbiCallOk onExit writeFn ctxW
      { stackNeed := wStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = s ∧ rb.x2 = BitVec.ofNat 64 (findLastNl bs bs.length)⌝ ∗
          ptsTo s dqS (bs.take (findLastNl bs bs.length)) ∗
          ptsTo (f + 0x20#64) .full (leBytes64 wend1 ++ leBytes64 wpos1) ∗
          ptsTo (f + 0x48#64) dqW (leBytes64 writeFn) ∗
          ptsTo (f + 0x90#64) dqLbf (leBytes32 lbf) ∗ M,
        post := fun _ rb' => ⌜rb'.x0 = wRet⌝ ∗
          ptsTo s dqS (bs.take (findLastNl bs bs.length)) ∗
          (if wRet < BitVec.ofNat 64 (findLastNl bs bs.length) then Q
           else ptsTo (f + 0x28#64) .full (leBytes64 wpos2) ∗ ptsTo wpos2 .full dstOld ∗ Q) } →
    (BitVec.ofNat 64 (findLastNl bs bs.length) ≤ wRet →
      AbiCallOk onExit (pl.symAddr "memcpy") ctxMc
        { stackNeed := mcStk,
          pre := fun rb =>
            ⌜rb.x0 = wpos2 ∧ rb.x1 = s + BitVec.ofNat 64 (findLastNl bs bs.length) ∧
              rb.x2 = BitVec.ofNat 64 (bs.length - findLastNl bs bs.length)⌝ ∗
            ptsTo wpos2 .full dstOld ∗
            ptsTo (s + BitVec.ofNat 64 (findLastNl bs bs.length)) dqS (bs.drop (findLastNl bs bs.length)),
          post := fun _ _ =>
            ptsTo wpos2 .full (bs.drop (findLastNl bs bs.length)) ∗
            ptsTo (s + BitVec.ofNat 64 (findLastNl bs bs.length)) dqS (bs.drop (findLastNl bs bs.length)) }) →
    AbiCallOk onExit (pl.symAddr "__fwritex") (Ctx ∗ ctxTw ∗ ctxW ∗ ctxMc)
      (fwritexTowriteBufLineFlushSpec s f wpos wend1 wpos1 wpos2 wRet lbf bs dstOld dqS twStk wStk mcStk P Q)

attribute [instance] StdioFwritexIface.isPers

/-- Build `StdioFwritexIface` from `StdioFwritexPlacement`. -/
def mkStdioFwritexIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hPl : StdioFwritexPlacement pl) : StdioFwritexIface onExit pl where
  Ctx := stdioFwritexCodeCtx pl
  fwritex_direct_ok s l f wend wpos writeFn dqW wStk P Q hW := by
    obtain ⟨hFx, _⟩ := hPl; rw [hFx]
    exact fwritex_direct_atom_ok onExit pl s l f wend wpos writeFn dqW wStk P Q hW
  fwritex_buf_noflush_ok s f wend wpos lbf bs dstOld dqS dqLbf mcStk hMc := by
    obtain ⟨hFx, _, hvMc⟩ := hPl; rw [hFx]
    exact fwritex_buf_noflush_atom_ok onExit pl s f wend wpos lbf bs dstOld dqS dqLbf mcStk hvMc hMc
  fwritex_buf_lineflush_ok s f wend wpos wpos1 writeFn wRet lbf bs dstOld dqS dqLbf dqW wStk mcStk P Q hW hMc := by
    obtain ⟨hFx, _, hvMc⟩ := hPl; rw [hFx]
    exact fwritex_buf_lineflush_atom_ok onExit pl s f wend wpos wpos1 writeFn wRet lbf bs dstOld dqS dqLbf dqW wStk mcStk P Q hvMc hW hMc
  fwritex_towrite_fail_ok s l f wpos twRet twStk P Q hNe hTw := by
    obtain ⟨hFx, hvTw, _⟩ := hPl; rw [hFx]
    exact fwritex_towrite_fail_atom_ok onExit pl s l f wpos twRet twStk P Q hNe hvTw hTw
  fwritex_towrite_direct_ok s l f wpos wend1 wpos1 writeFn dqW twStk wStk P M Q hTw hW := by
    obtain ⟨hFx, hvTw, _⟩ := hPl; rw [hFx]
    exact fwritex_towrite_direct_atom_ok onExit pl s l f wpos wend1 wpos1 writeFn dqW twStk wStk P M Q hvTw hTw hW
  fwritex_towrite_buf_noflush_ok s f wpos wend1 wpos1 lbf bs dstOld dqS dqLbf twStk mcStk P M hTw hMc := by
    obtain ⟨hFx, hvTw, hvMc⟩ := hPl; rw [hFx]
    exact fwritex_towrite_buf_noflush_atom_ok onExit pl s f wpos wend1 wpos1 lbf bs dstOld dqS dqLbf twStk mcStk P M hvTw hvMc hTw hMc
  fwritex_towrite_buf_lineflush_ok s f wpos wend1 wpos1 wpos2 writeFn wRet lbf bs dstOld dqS dqLbf dqW twStk wStk mcStk P M Q hTw hW hMc := by
    obtain ⟨hFx, hvTw, hvMc⟩ := hPl; rw [hFx]
    exact fwritex_towrite_buf_lineflush_atom_ok onExit pl s f wpos wend1 wpos1 wpos2 writeFn wRet lbf bs dstOld dqS dqLbf dqW twStk wStk mcStk P M Q hvTw hvMc hTw hW hMc

theorem mkStdioFwritexIface_ctx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hPl : StdioFwritexPlacement pl) :
    (mkStdioFwritexIface onExit pl hPl).Ctx = stdioFwritexCodeCtx pl := by rfl

@[fn_spec "__fwritex"]
theorem fwritex_direct_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxW : SepProp} [SepPersistent ctxW]
    (s l f wend wpos writeFn : BitVec 64) (dqW : Dfrac) (wStk : Nat)
    (P : SepProp) (Q : MachineRegs → SepProp)
    (hsym : pl.symAddr "__fwritex" = pl.atomAddr fwritexAtom.id)
    (hW : AbiCallOk onExit writeFn ctxW
      { stackNeed := wStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = s ∧ rb.x2 = l⌝ ∗
          ptsTo (f + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗
          ptsTo (f + 0x48#64) dqW (leBytes64 writeFn) ∗ P,
        post := fun _ rb' => Q rb' }) :
    AbiCallOk onExit (pl.symAddr "__fwritex")
      (CodeAtomLoaded fwritexAtom pl ∗ ctxW)
      (fwritexDirectSpec s l f wend wpos writeFn dqW wStk P Q) := by
  rw [hsym]; exact fwritex_direct_atom_ok onExit pl s l f wend wpos writeFn dqW wStk P Q hW

@[fn_spec "__fwritex"]
theorem fwritex_buf_noflush_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxMc : SepProp} [SepPersistent ctxMc]
    (s f wend wpos : BitVec 64) (lbf : BitVec 32)
    (bs dstOld : List (BitVec 8)) (dqS dqLbf : Dfrac) (mcStk : Nat)
    (hsym : pl.symAddr "__fwritex" = pl.atomAddr fwritexAtom.id)
    (hvMc : pl.veneerAt fwritexAtom.id 204 = none)
    (hMc : AbiCallOk onExit (pl.symAddr "memcpy") ctxMc
      { stackNeed := mcStk,
        pre := fun rb => ⌜rb.x0 = wpos ∧ rb.x1 = s ∧ rb.x2 = BitVec.ofNat 64 bs.length⌝ ∗
          ptsTo wpos .full dstOld ∗ ptsTo s dqS bs,
        post := fun _ _ => ptsTo wpos .full bs ∗ ptsTo s dqS bs }) :
    AbiCallOk onExit (pl.symAddr "__fwritex")
      (CodeAtomLoaded fwritexAtom pl ∗ ctxMc)
      (fwritexBufNoFlushSpec s f wend wpos lbf bs dstOld dqS dqLbf mcStk) := by
  rw [hsym]; exact fwritex_buf_noflush_atom_ok onExit pl s f wend wpos lbf bs dstOld dqS dqLbf mcStk hvMc hMc

@[fn_spec "__fwritex"]
theorem fwritex_buf_lineflush_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxW ctxMc : SepProp} [SepPersistent ctxW] [SepPersistent ctxMc]
    (s f wend wpos wpos1 writeFn wRet : BitVec 64) (lbf : BitVec 32)
    (bs dstOld : List (BitVec 8)) (dqS dqLbf dqW : Dfrac) (wStk mcStk : Nat) (P Q : SepProp)
    (hsym : pl.symAddr "__fwritex" = pl.atomAddr fwritexAtom.id)
    (hvMc : pl.veneerAt fwritexAtom.id 204 = none)
    (hW : AbiCallOk onExit writeFn ctxW
      { stackNeed := wStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = s ∧ rb.x2 = BitVec.ofNat 64 (findLastNl bs bs.length)⌝ ∗
          ptsTo s dqS (bs.take (findLastNl bs bs.length)) ∗
          ptsTo (f + 0x20#64) .full (leBytes64 wend ++ leBytes64 wpos) ∗
          ptsTo (f + 0x48#64) dqW (leBytes64 writeFn) ∗
          ptsTo (f + 0x90#64) dqLbf (leBytes32 lbf) ∗ P,
        post := fun _ rb' => ⌜rb'.x0 = wRet⌝ ∗
          ptsTo s dqS (bs.take (findLastNl bs bs.length)) ∗
          (if wRet < BitVec.ofNat 64 (findLastNl bs bs.length) then Q
           else ptsTo (f + 0x28#64) .full (leBytes64 wpos1) ∗ ptsTo wpos1 .full dstOld ∗ Q) })
    (hMc : BitVec.ofNat 64 (findLastNl bs bs.length) ≤ wRet →
      AbiCallOk onExit (pl.symAddr "memcpy") ctxMc
        { stackNeed := mcStk,
          pre := fun rb =>
            ⌜rb.x0 = wpos1 ∧ rb.x1 = s + BitVec.ofNat 64 (findLastNl bs bs.length) ∧
              rb.x2 = BitVec.ofNat 64 (bs.length - findLastNl bs bs.length)⌝ ∗
            ptsTo wpos1 .full dstOld ∗
            ptsTo (s + BitVec.ofNat 64 (findLastNl bs bs.length)) dqS (bs.drop (findLastNl bs bs.length)),
          post := fun _ _ =>
            ptsTo wpos1 .full (bs.drop (findLastNl bs bs.length)) ∗
            ptsTo (s + BitVec.ofNat 64 (findLastNl bs bs.length)) dqS (bs.drop (findLastNl bs bs.length)) }) :
    AbiCallOk onExit (pl.symAddr "__fwritex")
      (CodeAtomLoaded fwritexAtom pl ∗ ctxW ∗ ctxMc)
      (fwritexBufLineFlushSpec s f wend wpos wpos1 writeFn wRet lbf bs dstOld dqS dqLbf dqW wStk mcStk P Q) := by
  rw [hsym]
  exact fwritex_buf_lineflush_atom_ok onExit pl s f wend wpos wpos1 writeFn wRet lbf bs dstOld dqS dqLbf dqW wStk mcStk P Q hvMc hW hMc

@[fn_spec "__fwritex"]
theorem fwritex_towrite_fail_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxTw : SepProp} [SepPersistent ctxTw]
    (s l f wpos twRet : BitVec 64) (twStk : Nat) (P Q : SepProp)
    (hNe : BitVec.truncate 32 twRet ≠ 0#32)
    (hsym : pl.symAddr "__fwritex" = pl.atomAddr fwritexAtom.id)
    (hvTw : pl.veneerAt fwritexAtom.id 72 = none)
    (hTw : AbiCallOk onExit (pl.symAddr "__towrite") ctxTw
      { stackNeed := twStk,
        pre := fun rb => ⌜rb.x0 = f⌝ ∗ ptsTo (f + 0x20#64) .full (leBytes64 0#64 ++ leBytes64 wpos) ∗ P,
        post := fun _ rb' => ⌜rb'.x0 = twRet⌝ ∗ Q }) :
    AbiCallOk onExit (pl.symAddr "__fwritex")
      (CodeAtomLoaded fwritexAtom pl ∗ ctxTw)
      (fwritexTowriteFailSpec s l f wpos twStk P Q) := by
  rw [hsym]; exact fwritex_towrite_fail_atom_ok onExit pl s l f wpos twRet twStk P Q hNe hvTw hTw

@[fn_spec "__fwritex"]
theorem fwritex_towrite_direct_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxTw ctxW : SepProp} [SepPersistent ctxTw] [SepPersistent ctxW]
    (s l f wpos wend1 wpos1 writeFn : BitVec 64) (dqW : Dfrac) (twStk wStk : Nat)
    (P M : SepProp) (Q : MachineRegs → SepProp)
    (hsym : pl.symAddr "__fwritex" = pl.atomAddr fwritexAtom.id)
    (hvTw : pl.veneerAt fwritexAtom.id 72 = none)
    (hTw : AbiCallOk onExit (pl.symAddr "__towrite") ctxTw
      { stackNeed := twStk,
        pre := fun rb => ⌜rb.x0 = f⌝ ∗
          ptsTo (f + 0x20#64) .full (leBytes64 0#64 ++ leBytes64 wpos) ∗ P,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = 0#32⌝ ∗
          ptsTo (f + 0x20#64) .full (leBytes64 wend1 ++ leBytes64 wpos1) ∗
          ptsTo (f + 0x48#64) dqW (leBytes64 writeFn) ∗ M })
    (hW : AbiCallOk onExit writeFn ctxW
      { stackNeed := wStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = s ∧ rb.x2 = l⌝ ∗
          ptsTo (f + 0x20#64) .full (leBytes64 wend1 ++ leBytes64 wpos1) ∗
          ptsTo (f + 0x48#64) dqW (leBytes64 writeFn) ∗ M,
        post := fun _ rb' => Q rb' }) :
    AbiCallOk onExit (pl.symAddr "__fwritex")
      (CodeAtomLoaded fwritexAtom pl ∗ ctxTw ∗ ctxW)
      (fwritexTowriteDirectSpec s l f wpos wend1 wpos1 twStk wStk P Q) := by
  rw [hsym]
  exact fwritex_towrite_direct_atom_ok onExit pl s l f wpos wend1 wpos1 writeFn dqW twStk wStk P M Q hvTw hTw hW

@[fn_spec "__fwritex"]
theorem fwritex_towrite_buf_noflush_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxTw ctxMc : SepProp} [SepPersistent ctxTw] [SepPersistent ctxMc]
    (s f wpos wend1 wpos1 : BitVec 64) (lbf : BitVec 32)
    (bs dstOld : List (BitVec 8)) (dqS dqLbf : Dfrac) (twStk mcStk : Nat) (P M : SepProp)
    (hsym : pl.symAddr "__fwritex" = pl.atomAddr fwritexAtom.id)
    (hvTw : pl.veneerAt fwritexAtom.id 72 = none)
    (hvMc : pl.veneerAt fwritexAtom.id 204 = none)
    (hTw : AbiCallOk onExit (pl.symAddr "__towrite") ctxTw
      { stackNeed := twStk,
        pre := fun rb => ⌜rb.x0 = f⌝ ∗
          ptsTo (f + 0x20#64) .full (leBytes64 0#64 ++ leBytes64 wpos) ∗ P,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = 0#32⌝ ∗
          ptsTo (f + 0x20#64) .full (leBytes64 wend1 ++ leBytes64 wpos1) ∗
          ptsTo (f + 0x90#64) dqLbf (leBytes32 lbf) ∗ M })
    (hMc : AbiCallOk onExit (pl.symAddr "memcpy") ctxMc
      { stackNeed := mcStk,
        pre := fun rb => ⌜rb.x0 = wpos1 ∧ rb.x1 = s ∧ rb.x2 = BitVec.ofNat 64 bs.length⌝ ∗
          ptsTo wpos1 .full dstOld ∗ ptsTo s dqS bs,
        post := fun _ _ => ptsTo wpos1 .full bs ∗ ptsTo s dqS bs }) :
    AbiCallOk onExit (pl.symAddr "__fwritex")
      (CodeAtomLoaded fwritexAtom pl ∗ ctxTw ∗ ctxMc)
      (fwritexTowriteBufNoFlushSpec s f wpos wend1 wpos1 lbf bs dstOld dqS dqLbf twStk mcStk P M) := by
  rw [hsym]
  exact fwritex_towrite_buf_noflush_atom_ok onExit pl s f wpos wend1 wpos1 lbf bs dstOld dqS dqLbf twStk mcStk P M hvTw hvMc hTw hMc

@[fn_spec "__fwritex"]
theorem fwritex_towrite_buf_lineflush_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxTw ctxW ctxMc : SepProp}
    [SepPersistent ctxTw] [SepPersistent ctxW] [SepPersistent ctxMc]
    (s f wpos wend1 wpos1 wpos2 writeFn wRet : BitVec 64) (lbf : BitVec 32)
    (bs dstOld : List (BitVec 8)) (dqS dqLbf dqW : Dfrac) (twStk wStk mcStk : Nat) (P M Q : SepProp)
    (hsym : pl.symAddr "__fwritex" = pl.atomAddr fwritexAtom.id)
    (hvTw : pl.veneerAt fwritexAtom.id 72 = none)
    (hvMc : pl.veneerAt fwritexAtom.id 204 = none)
    (hTw : AbiCallOk onExit (pl.symAddr "__towrite") ctxTw
      { stackNeed := twStk,
        pre := fun rb => ⌜rb.x0 = f⌝ ∗
          ptsTo (f + 0x20#64) .full (leBytes64 0#64 ++ leBytes64 wpos) ∗ P,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = 0#32⌝ ∗
          ptsTo (f + 0x20#64) .full (leBytes64 wend1 ++ leBytes64 wpos1) ∗
          ptsTo (f + 0x48#64) dqW (leBytes64 writeFn) ∗
          ptsTo (f + 0x90#64) dqLbf (leBytes32 lbf) ∗ M })
    (hW : AbiCallOk onExit writeFn ctxW
      { stackNeed := wStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = s ∧ rb.x2 = BitVec.ofNat 64 (findLastNl bs bs.length)⌝ ∗
          ptsTo s dqS (bs.take (findLastNl bs bs.length)) ∗
          ptsTo (f + 0x20#64) .full (leBytes64 wend1 ++ leBytes64 wpos1) ∗
          ptsTo (f + 0x48#64) dqW (leBytes64 writeFn) ∗
          ptsTo (f + 0x90#64) dqLbf (leBytes32 lbf) ∗ M,
        post := fun _ rb' => ⌜rb'.x0 = wRet⌝ ∗
          ptsTo s dqS (bs.take (findLastNl bs bs.length)) ∗
          (if wRet < BitVec.ofNat 64 (findLastNl bs bs.length) then Q
           else ptsTo (f + 0x28#64) .full (leBytes64 wpos2) ∗ ptsTo wpos2 .full dstOld ∗ Q) })
    (hMc : BitVec.ofNat 64 (findLastNl bs bs.length) ≤ wRet →
      AbiCallOk onExit (pl.symAddr "memcpy") ctxMc
        { stackNeed := mcStk,
          pre := fun rb =>
            ⌜rb.x0 = wpos2 ∧ rb.x1 = s + BitVec.ofNat 64 (findLastNl bs bs.length) ∧
              rb.x2 = BitVec.ofNat 64 (bs.length - findLastNl bs bs.length)⌝ ∗
            ptsTo wpos2 .full dstOld ∗
            ptsTo (s + BitVec.ofNat 64 (findLastNl bs bs.length)) dqS (bs.drop (findLastNl bs bs.length)),
          post := fun _ _ =>
            ptsTo wpos2 .full (bs.drop (findLastNl bs bs.length)) ∗
            ptsTo (s + BitVec.ofNat 64 (findLastNl bs bs.length)) dqS (bs.drop (findLastNl bs bs.length)) }) :
    AbiCallOk onExit (pl.symAddr "__fwritex")
      (CodeAtomLoaded fwritexAtom pl ∗ ctxTw ∗ ctxW ∗ ctxMc)
      (fwritexTowriteBufLineFlushSpec s f wpos wend1 wpos1 wpos2 wRet lbf bs dstOld dqS twStk wStk mcStk P Q) := by
  rw [hsym]
  exact fwritex_towrite_buf_lineflush_atom_ok onExit pl s f wpos wend1 wpos1 wpos2 writeFn wRet lbf bs dstOld dqS dqLbf dqW twStk wStk mcStk P M Q hvTw hvMc hTw hW hMc

end

end VerifiedLibraries.MuslRust

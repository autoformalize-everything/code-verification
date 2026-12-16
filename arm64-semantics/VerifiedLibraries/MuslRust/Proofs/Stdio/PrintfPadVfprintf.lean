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
# Musl `pad.part.0` & `vfprintf` Machine Proofs

Placement-generic AtomSep specifications and proofs for:
- `pad.part.0` (43 insns, 320B stack): `memset`s a stack pad buffer of `min(w - l, 256)` copies of
  `c & 0xff`, then writes `(w - l) / 256` chunks of 256 bytes and `(w - l) % 256` trailing bytes
  via `__fwritex`, stopping early if `F_ERR` (`0x20`) is set
- `vfprintf` (96 insns, 416B stack): two-pass `printf_core` wrapper covering:
  - pass-1 format error (`< 0` → returns `-1`)
  - unlocked buffered stream (`f->lock < 0`, `f->buf_size ≠ 0`, `f->wend ≠ 0`)
  - unlocked unbuffered / `vsnprintf` stream (`f->lock < 0`, `f->buf_size = 0`, 80B temp stack buffer)
-/

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure

namespace VerifiedLibraries.MuslRust

/-! ## 1. Public Specifications -/

public section

/-- Address of musl's internal `printf_core` atom. -/
@[expose] def vfprintfPrintfCoreAddr (pl : LinkPlacement) : BitVec 64 :=
  pl.atomAddr printf_coreAtom.id

/-- Inductive chunk-write predicate for the `pad.part.0` 256-byte `__fwritex` loop. -/
def PadChunkSteps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctxFw : SepProp) [SepPersistent ctxFw]
    (f buf : BitVec 64) (padByte : BitVec 8) (fwStk : Nat) :
    Nat → BitVec 32 → SepProp → SepProp → Prop
  | 0, flags, P, Q =>
      ptsTo f .full (leBytes32 flags) ∗ P ⊢ ptsTo f .full (leBytes32 flags) ∗ Q
  | n + 1, flags, P, Q =>
      if (flags &&& 0x20#32) ≠ 0#32 then
        ptsTo f .full (leBytes32 flags) ∗ P ⊢ ptsTo f .full (leBytes32 flags) ∗ Q
      else
        ∃ (flags' : BitVec 32) (M : SepProp),
          AbiCallOk onExit (pl.symAddr "__fwritex") ctxFw
            { stackNeed := fwStk,
              pre := fun rb => ⌜rb.x0 = buf ∧ rb.x1 = 256#64 ∧ rb.x2 = f⌝ ∗
                ptsTo buf .full (List.replicate 256 padByte) ∗
                ptsTo f .full (leBytes32 flags) ∗ P,
              post := fun _ _ =>
                ptsTo buf .full (List.replicate 256 padByte) ∗
                ptsTo f .full (leBytes32 flags') ∗ M } ∧
          PadChunkSteps onExit pl ctxFw f buf padByte fwStk n flags' M Q

/-- `pad.part.0(f, c, w, l)` for `0 < w - l < 256` (the common single-chunk case where `f` has no
    `F_ERR`): fills `w - l` bytes of `c & 0xff` on the stack and calls `__fwritex` once. -/
@[expose] def padShortSpec (f : BitVec 64) (c w l flags : BitVec 32)
    (memStk fwStk : Nat) (P Q : SepProp) : AbiSpec :=
  { stackNeed := 320 + max memStk fwStk,
    pre := fun rb =>
      ⌜rb.x0 = f ∧ BitVec.truncate 32 rb.x1 = c ∧
        BitVec.truncate 32 rb.x2 = w ∧ BitVec.truncate 32 rb.x3 = l ∧
        0 < (w - l).toInt ∧ (w - l).toInt < 256 ∧ (flags &&& 0x20#32) = 0#32⌝ ∗
      ptsTo f .full (leBytes32 flags) ∗ P,
    post := fun _ _ => Q }

/-- `vfprintf(f, fmt, ap)` when pass-1 `printf_core(NULL, fmt, ap2, nl_arg, nl_type)` returns `< 0`:
    immediately returns `-1`. -/
@[expose] def vfprintfPass1FailSpec (f fmt ap : BitVec 64) (apLo apHi : List (BitVec 8))
    (dqAp : Dfrac) (coreStk : Nat) (P Q : SepProp) : AbiSpec :=
  { stackNeed := 416 + coreStk,
    pre := fun rb =>
      ⌜rb.x0 = f ∧ rb.x1 = fmt ∧ rb.x2 = ap ∧ apLo.length = 16 ∧ apHi.length = 16⌝ ∗
      ptsTo ap dqAp apLo ∗ ptsTo (ap + 16#64) dqAp apHi ∗ P,
    post := fun _ rb' =>
      ⌜BitVec.truncate 32 rb'.x0 = BitVec.ofInt 32 (-1)⌝ ∗
      ptsTo ap dqAp apLo ∗ ptsTo (ap + 16#64) dqAp apHi ∗ Q }

/-- `vfprintf(f, fmt, ap)` on an unlocked buffered stream (`f->lock < 0`, `f->buf_size ≠ 0`,
    `f->wend ≠ 0`) when pass 1 returns `≥ 0` and pass 2 returns `ret32`. -/
@[expose] def vfprintfBufferedSpec (f fmt ap bufSize wend : BitVec 64)
    (lock flagsIn flagsOut ret32 : BitVec 32) (apLo apHi : List (BitVec 8))
    (dqAp dqLock dqBufSz dqWend : Dfrac) (coreStk : Nat) (P Q : SepProp) : AbiSpec :=
  let finalRet := if (flagsOut &&& 0x20#32) ≠ 0#32 then BitVec.ofInt 32 (-1) else ret32
  { stackNeed := 416 + coreStk,
    pre := fun rb =>
      ⌜rb.x0 = f ∧ rb.x1 = fmt ∧ rb.x2 = ap ∧ apLo.length = 16 ∧ apHi.length = 16 ∧
        lock.toInt < 0 ∧ bufSize ≠ 0#64 ∧ wend ≠ 0#64⌝ ∗
      ptsTo ap dqAp apLo ∗ ptsTo (ap + 16#64) dqAp apHi ∗
      ptsTo f .full (leBytes32 flagsIn) ∗
      ptsTo (f + 0x20#64) dqWend (leBytes64 wend) ∗
      ptsTo (f + 0x60#64) dqBufSz (leBytes64 bufSize) ∗
      ptsTo (f + 0x8c#64) dqLock (leBytes32 lock) ∗ P,
    post := fun _ rb' =>
      ⌜BitVec.truncate 32 rb'.x0 = finalRet⌝ ∗
      ptsTo ap dqAp apLo ∗ ptsTo (ap + 16#64) dqAp apHi ∗
      ptsTo f .full (leBytes32 ((flagsIn &&& 0x20#32) ||| flagsOut)) ∗
      ptsTo (f + 0x20#64) dqWend (leBytes64 wend) ∗
      ptsTo (f + 0x60#64) dqBufSz (leBytes64 bufSize) ∗
      ptsTo (f + 0x8c#64) dqLock (leBytes32 lock) ∗ Q }

end

/-! ## 2. Private Helpers -/

private theorem leBytes32_len_pv (v : BitVec 32) : (leBytes32 v).length = 4 := by
  simp [leBytes32]

private theorem leBytes64_len_pv (v : BitVec 64) : (leBytes64 v).length = 8 := by
  simp [leBytes64]

private theorem pair16_word64OfBytesLE_pv (bs : List (BitVec 8)) (h : bs.length = 16) :
    leBytes64 (word64OfBytesLE bs 0) ++ leBytes64 (word64OfBytesLE bs 8) = bs := by
  rw [leBytes64_word64OfBytesLE (by omega), leBytes64_word64OfBytesLE (by omega)]
  simp only [List.drop_zero]
  have h1 : (bs.drop 8).take 8 = bs.drop 8 := List.take_of_length_le (by simp [h])
  rw [h1, List.take_append_drop]

private theorem bit31_of_lt_zero_pv (v : BitVec 32) (hlt : v.toInt < 0) :
    (BitVec.zeroExtend 64 v).getLsbD 31 = true := by
  have hb : (BitVec.zeroExtend 64 v).getLsbD 31 = v.msb := by
    simp [BitVec.zeroExtend, BitVec.msb_eq_getLsbD_last]
  rw [hb, BitVec.msb_eq_toInt]; exact decide_eq_true hlt

private theorem bit31_trunc_lt_zero_pv (v : BitVec 64) (hlt : (BitVec.truncate 32 v).toInt < 0) :
    v.getLsbD 31 = true := by
  have hb : v.getLsbD 31 = (BitVec.truncate 32 v).msb := by
    simp [BitVec.truncate, BitVec.msb_eq_getLsbD_last]
  rw [hb, BitVec.msb_eq_toInt]; exact decide_eq_true hlt

private theorem bit31_trunc_ge_zero_pv (v : BitVec 64) (hge : 0 ≤ (BitVec.truncate 32 v).toInt) :
    v.getLsbD 31 = false := by
  have hb : v.getLsbD 31 = (BitVec.truncate 32 v).msb := by
    simp [BitVec.truncate, BitVec.msb_eq_getLsbD_last]
  rw [hb, BitVec.msb_eq_toInt]; exact decide_eq_false (by omega)

private theorem split_ptsToUninit_320_pad (base : BitVec 64) :
    ptsToUninit base 320 ⊢
      ptsToUninit base 16 ∗ ptsToUninit (base + 16#64) 16 ∗
      ptsToUninit (base + 32#64) 16 ∗ ptsToUninit (base + 48#64) 8 ∗
      ptsToUninit (base + 56#64) 8 ∗ ptsToUninit (base + 64#64) 256 := by
  have step : ∀ (a : BitVec 64) (m n : Nat), m + n ≤ 320 →
      ptsToUninit a (m + n) ⊢ ptsToUninit a m ∗ ptsToUninit (a + BitVec.ofNat 64 m) n :=
    fun a m n h => by rw [ptsToUninit_split a m n (by omega)]; exact Entails.rfl
  have a1 : base + 16#64 + BitVec.ofNat 64 16 = base + 32#64 := by bv_omega
  have a2 : base + 32#64 + BitVec.ofNat 64 16 = base + 48#64 := by bv_omega
  have a3 : base + 48#64 + BitVec.ofNat 64 8 = base + 56#64 := by bv_omega
  have a4 : base + 56#64 + BitVec.ofNat 64 8 = base + 64#64 := by bv_omega
  have s0 := step base 16 304 (by decide)
  have s1 := step (base + 16#64) 16 288 (by decide); rw [a1] at s1
  have s2 := step (base + 32#64) 16 272 (by decide); rw [a2] at s2
  have s3 := step (base + 48#64) 8 264 (by decide); rw [a3] at s3
  have s4 := step (base + 56#64) 8 256 (by decide); rw [a4] at s4
  refine Entails.trans s0 (Entails.trans (sepConj_mono Entails.rfl s1)
    (Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl s2))
    (Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl s3)))
    (Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl s4))))
    (by sep_perm)))))

private theorem split_ptsToUninit_416_vf (base : BitVec 64) :
    ptsToUninit base 416 ⊢
      ptsToUninit base 16 ∗ ptsToUninit (base + 16#64) 16 ∗
      ptsToUninit (base + 32#64) 16 ∗ ptsToUninit (base + 48#64) 16 ∗
      ptsToUninit (base + 64#64) 16 ∗ ptsToUninit (base + 80#64) 8 ∗
      ptsToUninit (base + 88#64) 16 ∗ ptsToUninit (base + 104#64) 16 ∗
      ptsToUninit (base + 120#64) 16 ∗ ptsToUninit (base + 136#64) 16 ∗
      ptsToUninit (base + 152#64) 16 ∗ ptsToUninit (base + 168#64) 8 ∗
      ptsToUninit (base + 176#64) 80 ∗ ptsToUninit (base + 256#64) 160 := by
  have step : ∀ (a : BitVec 64) (m n : Nat), m + n ≤ 416 →
      ptsToUninit a (m + n) ⊢ ptsToUninit a m ∗ ptsToUninit (a + BitVec.ofNat 64 m) n :=
    fun a m n h => by rw [ptsToUninit_split a m n (by omega)]; exact Entails.rfl
  have a1 : base + 16#64 + BitVec.ofNat 64 16 = base + 32#64 := by bv_omega
  have a2 : base + 32#64 + BitVec.ofNat 64 16 = base + 48#64 := by bv_omega
  have a3 : base + 48#64 + BitVec.ofNat 64 16 = base + 64#64 := by bv_omega
  have a4 : base + 64#64 + BitVec.ofNat 64 16 = base + 80#64 := by bv_omega
  have a5 : base + 80#64 + BitVec.ofNat 64 8 = base + 88#64 := by bv_omega
  have a6 : base + 88#64 + BitVec.ofNat 64 16 = base + 104#64 := by bv_omega
  have a7 : base + 104#64 + BitVec.ofNat 64 16 = base + 120#64 := by bv_omega
  have a8 : base + 120#64 + BitVec.ofNat 64 16 = base + 136#64 := by bv_omega
  have a9 : base + 136#64 + BitVec.ofNat 64 16 = base + 152#64 := by bv_omega
  have a10 : base + 152#64 + BitVec.ofNat 64 16 = base + 168#64 := by bv_omega
  have a11 : base + 168#64 + BitVec.ofNat 64 8 = base + 176#64 := by bv_omega
  have a12 : base + 176#64 + BitVec.ofNat 64 80 = base + 256#64 := by bv_omega
  have s0 := step base 16 400 (by decide)
  have s1 := step (base + 16#64) 16 384 (by decide); rw [a1] at s1
  have s2 := step (base + 32#64) 16 368 (by decide); rw [a2] at s2
  have s3 := step (base + 48#64) 16 352 (by decide); rw [a3] at s3
  have s4 := step (base + 64#64) 16 336 (by decide); rw [a4] at s4
  have s5 := step (base + 80#64) 8 328 (by decide); rw [a5] at s5
  have s6 := step (base + 88#64) 16 312 (by decide); rw [a6] at s6
  have s7 := step (base + 104#64) 16 296 (by decide); rw [a7] at s7
  have s8 := step (base + 120#64) 16 280 (by decide); rw [a8] at s8
  have s9 := step (base + 136#64) 16 264 (by decide); rw [a9] at s9
  have s10 := step (base + 152#64) 16 248 (by decide); rw [a10] at s10
  have s11 := step (base + 168#64) 8 240 (by decide); rw [a11] at s11
  have s12 := step (base + 176#64) 80 160 (by decide); rw [a12] at s12
  refine Entails.trans s0 (Entails.trans (sepConj_mono Entails.rfl s1)
    (Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl s2))
    (Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl s3)))
    (Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl s4))))
    (Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl s5)))))
    (Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl s6))))))
    (Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl s7)))))))
    (Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl s8))))))))
    (Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl s9)))))))))
    (Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl s10))))))))))
    (Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl s11)))))))))))
    (Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl s12))))))))))))
    (by sep_perm)))))))))))))

private theorem pad_and_ff_eq_self (d : BitVec 32) (hpos : 0 < d.toInt) (hlt : d.toInt < 256) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 d &&& 1095216660735#64) = d := by
  have hd : d.toNat < 256 := by
    have h1 : d.toInt = (d.toNat : Int) := BitVec.toInt_eq_toNat_of_lt (by
      have := d.isLt; rw [BitVec.toInt_eq_toNat_cond] at hpos hlt; split at hpos <;> omega)
    omega
  have hmask : BitVec.truncate 32 1095216660735#64 = 0xff#32 := by decide
  have h2 : BitVec.truncate 32 (BitVec.zeroExtend 64 d &&& 1095216660735#64) = d &&& 0xff#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hb := congrArg (fun x => x.getLsbD i) hmask
    simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
      hi, decide_true, Bool.true_and, show i < 64 by omega] at hb ⊢
    rw [hb]
  rw [h2]; apply BitVec.eq_of_toNat_eq
  have hff : (0xff#32 : BitVec 32).toNat = 2 ^ 8 - 1 := by decide
  rw [BitVec.toNat_and, hff, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hd]

private theorem pad_sxtw_pos (d : BitVec 32) (hpos : 0 < d.toInt) (hlt : d.toInt < 256) :
    (BitVec.zeroExtend 64 d &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
      (if d.getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
        ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) = BitVec.zeroExtend 64 d := by
  have hd : d.toNat < 256 := by
    rw [BitVec.toInt_eq_toNat_cond] at hpos hlt; split at hpos <;> omega
  have hb31 : d.getLsbD 31 = false := by
    have hmsb : d.msb = d.getLsbD 31 := by simp [BitVec.msb_eq_getLsbD_last]
    rw [← hmsb, BitVec.msb_eq_toInt]; exact decide_eq_false (by omega)
  rw [hb31]; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.zero_and, BitVec.or_zero]
  have hm : BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) = 0xffffffff#64 := by decide
  rw [hm]
  have hmlAll : ∀ i : Fin 64, (0xffffffff#64 : BitVec 64).getLsbD i.val = decide (i.val < 32) := by decide
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hml := hmlAll ⟨i, hi⟩
  simp only [BitVec.getLsbD_and, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hml, hi, decide_true, Bool.true_and]
  by_cases h32 : i < 32
  · simp [h32]
  · have hlti : d.toNat < 2 ^ i :=
      Nat.lt_of_lt_of_le d.isLt (Nat.pow_le_pow_right (by omega) (by omega))
    simp [h32, BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlti]

private theorem vf_clear_ferr (f : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 f &&& 18446743936270598111#64) = f &&& ~~~0x20#32 := by
  have hmask : BitVec.truncate 32 18446743936270598111#64 = ~~~0x20#32 := by decide
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hb := congrArg (fun x => x.getLsbD i) hmask
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
    hi, decide_true, Bool.true_and, show i < 64 by omega] at hb ⊢
  rw [hb]

private theorem vf_and_ferr (f : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 f &&& 137438953504#64) = f &&& 0x20#32 := by
  have hmask : BitVec.truncate 32 137438953504#64 = 0x20#32 := by decide
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hb := congrArg (fun x => x.getLsbD i) hmask
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
    hi, decide_true, Bool.true_and, show i < 64 by omega] at hb ⊢
  rw [hb]

private theorem vf_ferr_zero_iff (flagsOut : BitVec 32) :
    (BitVec.setWidth 64 flagsOut &&& 32#64 = 0#64) ↔ (flagsOut &&& 32#32 = 0#32) := by
  have h64 : ∀ i : Fin 64, (32#64 : BitVec 64).getLsbD i.val = decide (i.val = 5) := by decide
  have h32 : ∀ i : Fin 32, (32#32 : BitVec 32).getLsbD i.val = decide (i.val = 5) := by decide
  constructor
  · intro h; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hb := congrArg (fun x => x.getLsbD i) h
    have hi64 : i < 64 := by omega
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hi64, decide_true, Bool.true_and,
      BitVec.getLsbD_zero, h64 ⟨i, hi64⟩, h32 ⟨i, hi⟩] at hb ⊢
    exact hb
  · intro h; apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h5 : i = 5
    · subst h5
      have hb := congrArg (fun x => x.getLsbD 5) h
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_zero,
        h64 ⟨5, by omega⟩, h32 ⟨5, by omega⟩] at hb ⊢
      exact hb
    · simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, h64 ⟨i, hi⟩, decide_eq_false h5, Bool.and_false]

/-! ## 3. Machine-Code Proofs: `pad.part.0` -/

private theorem pad_short_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxMem ctxFw : SepProp} [SepPersistent ctxMem] [SepPersistent ctxFw]
    (f : BitVec 64) (c w l flags : BitVec 32) (memStk fwStk : Nat) (P Q : SepProp)
    (hVenMem : pl.veneerAt pad_part_0Atom.id 56 = none)
    (hVenFw2 : pl.veneerAt pad_part_0Atom.id 164 = none)
    (hMem : ∀ (buf : BitVec 64),
      AbiCallOk onExit (pl.symAddr "memset") ctxMem
        { stackNeed := memStk,
          pre := fun rb =>
            ⌜rb.x0 = buf ∧ BitVec.truncate 32 rb.x1 = (c &&& 0xff#32) ∧
              rb.x2 = BitVec.zeroExtend 64 (w - l)⌝ ∗ ptsToUninit buf 256,
          post := fun _ _ => ptsTo buf .full (List.replicate (w - l).toNat (BitVec.truncate 8 c)) ∗
            ptsToUninit (buf + BitVec.zeroExtend 64 (w - l)) (256 - (w - l).toNat) })
    (hFw : ∀ (buf : BitVec 64),
      AbiCallOk onExit (pl.symAddr "__fwritex") ctxFw
        { stackNeed := fwStk,
          pre := fun rb =>
            ⌜rb.x0 = buf ∧ rb.x1 = BitVec.zeroExtend 64 (w - l) ∧ rb.x2 = f⌝ ∗
            ptsTo buf .full (List.replicate (w - l).toNat (BitVec.truncate 8 c)) ∗
            ptsTo f .full (leBytes32 flags) ∗ P,
          post := fun _ _ =>
            ptsTo buf .full (List.replicate (w - l).toNat (BitVec.truncate 8 c)) ∗ Q }) :
    AbiCallOk onExit (pl.atomAddr pad_part_0Atom.id)
      (CodeAtomLoaded pad_part_0Atom pl ∗ ctxMem ∗ ctxFw)
      (padShortSpec f c w l flags memStk fwStk P Q) := by
  intro rb0 cap hsp hcap
  dsimp only [padShortSpec] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = f ∧ BitVec.truncate 32 rb0.x1 = c ∧
      BitVec.truncate 32 rb0.x2 = w ∧ BitVec.truncate 32 rb0.x3 = l ∧
      0 < (w - l).toInt ∧ (w - l).toInt < 256 ∧ (flags &&& 0x20#32) = 0#32⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx2, hx3, hpos, hlt, hnoErr⟩ => ?_)
  have hcap320 : 320 ≤ cap := by omega
  sym_stack_alloc 320
  rw [← hx0] at hFw ⊢
  refine Reaches.mono_pre
    (P' := (ptsToUninit (rb0.sp - 320#64) 16 ∗ ptsToUninit (rb0.sp - 320#64 + 16#64) 16 ∗
            ptsToUninit (rb0.sp - 320#64 + 32#64) 16 ∗ ptsToUninit (rb0.sp - 320#64 + 48#64) 8 ∗
            ptsToUninit (rb0.sp - 320#64 + 56#64) 8 ∗ ptsToUninit (rb0.sp - 320#64 + 64#64) 256) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono (split_ptsToUninit_320_pad (rb0.sp - 320#64)) Entails.rfl)) ?_
  sym_steps
  have hdiff : BitVec.truncate 32 rb0.x2 - BitVec.truncate 32 rb0.x3 = w - l := by rw [hx2, hx3]
  have hle256 : (BitVec.sle (w - l) (BitVec.truncate 32 256#64)) = true := by
    have h256 : (BitVec.truncate 32 256#64).toInt = 256 := by decide
    simp only [BitVec.sle, h256]; exact decide_eq_true (by omega)
  have hcm1 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x1) &&& 1095216660735#64) = c &&& 0xff#32 := by
    rw [hx1]
    have hmask : BitVec.truncate 32 1095216660735#64 = 0xff#32 := by decide
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hb := congrArg (fun x => x.getLsbD i) hmask
    simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
      hi, decide_true, Bool.true_and, show i < 64 by omega] at hb ⊢
    rw [hb]
  have hMemB := hMem (rb0.sp - 320#64 + 64#64)
  have hFwB := hFw (rb0.sp - 320#64 + 64#64)
  have hcsel : (if BitVec.sle (BitVec.truncate 32 rb0.x2 - BitVec.truncate 32 rb0.x3) (BitVec.truncate 32 256#64) = true
      then BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x2 - BitVec.truncate 32 rb0.x3)
      else BitVec.zeroExtend 64 (BitVec.truncate 32 256#64)) = BitVec.zeroExtend 64 (w - l) := by
    rw [hdiff, hle256]; simp
  rw [hcsel]
  have htrw : BitVec.truncate 32 (BitVec.zeroExtend 64 (w - l)) = w - l := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, BitVec.zeroExtend, hi]
  rw [htrw, pad_sxtw_pos (w - l) hpos hlt]
  sym_call hMemB
  have hlenF : (leBytes32 flags).length = 4 := leBytes32_len_pv _
  have hffEq := pad_and_ff_eq_self (w - l) hpos hlt
  have hferr0 : BitVec.truncate 32 (BitVec.zeroExtend 64 flags &&& 137438953504#64) = 0#32 := by
    rw [vf_and_ferr, hnoErr]
  have hzeroOr : BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 (w - l)) = w - l := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, BitVec.zeroExtend, hi]
  sym_steps
  rw [hdiff, hffEq, hferr0, hzeroOr]
  sym_steps
  rw [hffEq, pad_sxtw_pos (w - l) hpos hlt]
  sym_call hFwB
  sym_steps
  have hwd : (w - l).toNat < 256 := by
    rw [BitVec.toInt_eq_toNat_cond] at hpos hlt; split at hpos <;> omega
  have hremerge : (ptsTo (rb0.sp - 320#64 + 64#64) .full (List.replicate (w - l).toNat (BitVec.truncate 8 c)) ∗
      ptsToUninit (rb0.sp - 320#64 + 64#64 + BitVec.zeroExtend 64 (w - l)) (256 - (w - l).toNat)) ⊢
      |==> ptsToUninit (rb0.sp - 320#64 + 64#64) 256 := by
    have hze : BitVec.ofNat 64 (w - l).toNat = BitVec.zeroExtend 64 (w - l) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.zeroExtend]
    exact stackFrame_join_bupd_uninit
      (carve_uninit_0 _ _ (rb0.sp - 320#64 + 64#64) _ (w - l).toNat Entails.rfl List.length_replicate rfl)
      (ptsToUninit_remerge_eq (by omega) (by rw [hze]) (by omega))
  refine Reaches.bupd_in_pre_left (by sep_perm) hremerge ?_
  sym_stack_free
  sym_ret

/-! ## 4. Machine-Code Proofs: `vfprintf` -/

private theorem vfprintf_pass1_fail_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxCore : SepProp} [SepPersistent ctxCore]
    (f fmt ap : BitVec 64) (apLo apHi : List (BitVec 8))
    (dqAp : Dfrac) (errRet : BitVec 32) (coreStk : Nat) (P Q : SepProp)
    (hErrLt : errRet.toInt < 0)
    (hVen1 : pl.veneerAt vfprintfAtom.id 88 = none)
    (hCore1 : ∀ (base : BitVec 64),
      let ap2 := base + 104#64
      let nlType := base + 136#64
      let nlArg := base + 256#64
      AbiCallOk onExit (pl.atomAddr printf_coreAtom.id) ctxCore
        { stackNeed := coreStk,
          pre := fun rb => ⌜rb.x0 = 0#64 ∧ rb.x1 = fmt ∧ rb.x2 = ap2 ∧ rb.x3 = nlArg ∧ rb.x4 = nlType⌝ ∗
            ptsTo ap2 .full apLo ∗ ptsTo (ap2 + 16#64) .full apHi ∗
            ptsTo nlType .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
            ptsTo (nlType + 16#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
            ptsTo (nlType + 32#64) .full (leBytes64 0#64) ∗
            ptsToUninit nlArg 160 ∗ P,
          post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = errRet⌝ ∗
            ptsToUninit ap2 72 ∗ ptsToUninit nlArg 160 ∗ Q }) :
    AbiCallOk onExit (pl.atomAddr vfprintfAtom.id)
      (CodeAtomLoaded vfprintfAtom pl ∗ ctxCore)
      (vfprintfPass1FailSpec f fmt ap apLo apHi dqAp coreStk P Q) := by
  intro rb0 cap hsp hcap
  dsimp only [vfprintfPass1FailSpec] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = f ∧ rb0.x1 = fmt ∧ rb0.x2 = ap ∧ apLo.length = 16 ∧ apHi.length = 16⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨_, hx1, hx2, hlo, hhi⟩ => ?_)
  have hcap416 : 416 ≤ cap := by omega
  sym_stack_alloc 416
  rw [← hx1] at hCore1
  rw [← hx2]
  refine Reaches.mono_pre
    (P' := (ptsToUninit (rb0.sp - 416#64) 16 ∗ ptsToUninit (rb0.sp - 416#64 + 16#64) 16 ∗
            ptsToUninit (rb0.sp - 416#64 + 32#64) 16 ∗ ptsToUninit (rb0.sp - 416#64 + 48#64) 16 ∗
            ptsToUninit (rb0.sp - 416#64 + 64#64) 16 ∗ ptsToUninit (rb0.sp - 416#64 + 80#64) 8 ∗
            ptsToUninit (rb0.sp - 416#64 + 88#64) 16 ∗ ptsToUninit (rb0.sp - 416#64 + 104#64) 16 ∗
            ptsToUninit (rb0.sp - 416#64 + 120#64) 16 ∗ ptsToUninit (rb0.sp - 416#64 + 136#64) 16 ∗
            ptsToUninit (rb0.sp - 416#64 + 152#64) 16 ∗ ptsToUninit (rb0.sp - 416#64 + 168#64) 8 ∗
            ptsToUninit (rb0.sp - 416#64 + 176#64) 80 ∗ ptsToUninit (rb0.sp - 416#64 + 256#64) 160) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono (split_ptsToUninit_416_vf (rb0.sp - 416#64)) Entails.rfl)) ?_
  sym_steps
  have hloEq := pair16_word64OfBytesLE_pv apLo hlo
  have hhiEq := pair16_word64OfBytesLE_pv apHi hhi
  have a120 : rb0.sp - 416#64 + 104#64 + 16#64 = rb0.sp - 416#64 + 120#64 := by bv_omega
  have a152 : rb0.sp - 416#64 + 136#64 + 16#64 = rb0.sp - 416#64 + 152#64 := by bv_omega
  have a168 : rb0.sp - 416#64 + 136#64 + 32#64 = rb0.sp - 416#64 + 168#64 := by bv_omega
  have hC1 := hCore1 (rb0.sp - 416#64)
  simp only [a120, a152, a168] at hC1
  rw [hloEq, hhiEq]
  sym_call hC1
  refine Reaches.mono_pre (P' := ⌜BitVec.truncate 32 rb_ret.x0 = errRet⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun herr => ?_)
  have hb31 : rb_ret.x0.getLsbD 31 = true := bit31_trunc_lt_zero_pv rb_ret.x0 (by rw [herr]; exact hErrLt)
  sym_steps
  sym_stack_free
  sym_ret

private theorem vfprintf_buffered_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxCore : SepProp} [SepPersistent ctxCore]
    (f fmt ap bufSize wend : BitVec 64)
    (lock flagsIn flagsOut pass1Ret ret32 : BitVec 32) (apLo apHi : List (BitVec 8))
    (dqAp dqLock dqBufSz dqWend : Dfrac) (coreStk : Nat) (P M1 Q : SepProp)
    (hP1Ge : 0 ≤ pass1Ret.toInt)
    (hVen1 : pl.veneerAt vfprintfAtom.id 88 = none)
    (hVen2 : pl.veneerAt vfprintfAtom.id 228 = none)
    (hCore1 : ∀ (base : BitVec 64),
      let ap2 := base + 104#64
      let nlType := base + 136#64
      let nlArg := base + 256#64
      AbiCallOk onExit (pl.atomAddr printf_coreAtom.id) ctxCore
        { stackNeed := coreStk,
          pre := fun rb => ⌜rb.x0 = 0#64 ∧ rb.x1 = fmt ∧ rb.x2 = ap2 ∧ rb.x3 = nlArg ∧ rb.x4 = nlType⌝ ∗
            ptsTo ap2 .full apLo ∗ ptsTo (ap2 + 16#64) .full apHi ∗
            ptsTo nlType .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
            ptsTo (nlType + 16#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
            ptsTo (nlType + 32#64) .full (leBytes64 0#64) ∗
            ptsToUninit nlArg 160 ∗ P,
          post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = pass1Ret⌝ ∗ M1 })
    (hCore2 : ∀ (base : BitVec 64),
      let ap2 := base + 104#64
      let nlType := base + 136#64
      let nlArg := base + 256#64
      AbiCallOk onExit (pl.atomAddr printf_coreAtom.id) ctxCore
        { stackNeed := coreStk,
          pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = fmt ∧ rb.x2 = ap2 ∧ rb.x3 = nlArg ∧ rb.x4 = nlType⌝ ∗
            ptsTo f .full (leBytes32 (flagsIn &&& ~~~0x20#32)) ∗
            ptsTo (f + 0x20#64) dqWend (leBytes64 wend) ∗
            ptsTo (f + 0x60#64) dqBufSz (leBytes64 bufSize) ∗
            M1,
          post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = ret32⌝ ∗
            ptsTo f .full (leBytes32 flagsOut) ∗
            ptsTo (f + 0x20#64) dqWend (leBytes64 wend) ∗
            ptsTo (f + 0x60#64) dqBufSz (leBytes64 bufSize) ∗
            ptsToUninit ap2 72 ∗ ptsToUninit nlArg 160 ∗ Q }) :
    AbiCallOk onExit (pl.atomAddr vfprintfAtom.id)
      (CodeAtomLoaded vfprintfAtom pl ∗ ctxCore)
      (vfprintfBufferedSpec f fmt ap bufSize wend lock flagsIn flagsOut ret32 apLo apHi
        dqAp dqLock dqBufSz dqWend coreStk P Q) := by
  intro rb0 cap hsp hcap
  dsimp only [vfprintfBufferedSpec] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = f ∧ rb0.x1 = fmt ∧ rb0.x2 = ap ∧ apLo.length = 16 ∧ apHi.length = 16 ∧
      lock.toInt < 0 ∧ bufSize ≠ 0#64 ∧ wend ≠ 0#64⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx2, hlo, hhi, hlt, hbsNe, hweNe⟩ => ?_)
  have hcap416 : 416 ≤ cap := by omega
  sym_stack_alloc 416
  rw [← hx0] at hCore2 ⊢
  rw [← hx1] at hCore1 hCore2
  rw [← hx2]
  refine Reaches.mono_pre
    (P' := (ptsToUninit (rb0.sp - 416#64) 16 ∗ ptsToUninit (rb0.sp - 416#64 + 16#64) 16 ∗
            ptsToUninit (rb0.sp - 416#64 + 32#64) 16 ∗ ptsToUninit (rb0.sp - 416#64 + 48#64) 16 ∗
            ptsToUninit (rb0.sp - 416#64 + 64#64) 16 ∗ ptsToUninit (rb0.sp - 416#64 + 80#64) 8 ∗
            ptsToUninit (rb0.sp - 416#64 + 88#64) 16 ∗ ptsToUninit (rb0.sp - 416#64 + 104#64) 16 ∗
            ptsToUninit (rb0.sp - 416#64 + 120#64) 16 ∗ ptsToUninit (rb0.sp - 416#64 + 136#64) 16 ∗
            ptsToUninit (rb0.sp - 416#64 + 152#64) 16 ∗ ptsToUninit (rb0.sp - 416#64 + 168#64) 8 ∗
            ptsToUninit (rb0.sp - 416#64 + 176#64) 80 ∗ ptsToUninit (rb0.sp - 416#64 + 256#64) 160) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono (split_ptsToUninit_416_vf (rb0.sp - 416#64)) Entails.rfl)) ?_
  sym_steps
  have hloEq := pair16_word64OfBytesLE_pv apLo hlo
  have hhiEq := pair16_word64OfBytesLE_pv apHi hhi
  have a120 : rb0.sp - 416#64 + 104#64 + 16#64 = rb0.sp - 416#64 + 120#64 := by bv_omega
  have a152 : rb0.sp - 416#64 + 136#64 + 16#64 = rb0.sp - 416#64 + 152#64 := by bv_omega
  have a168 : rb0.sp - 416#64 + 136#64 + 32#64 = rb0.sp - 416#64 + 168#64 := by bv_omega
  have hC1 := hCore1 (rb0.sp - 416#64)
  have hC2 := hCore2 (rb0.sp - 416#64)
  simp only [a120, a152, a168] at hC1 hC2
  rw [hloEq, hhiEq]
  sym_call hC1
  refine Reaches.mono_pre (P' := ⌜BitVec.truncate 32 rb_ret.x0 = pass1Ret⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hp1 => ?_)
  have hb31p1 : rb_ret.x0.getLsbD 31 = false := bit31_trunc_ge_zero_pv rb_ret.x0 (by rw [hp1]; exact hP1Ge)
  have hlenLk : (leBytes32 lock).length = 4 := leBytes32_len_pv _
  have hlenFl : (leBytes32 flagsIn).length = 4 := leBytes32_len_pv _
  have hlenBs : (leBytes64 bufSize).length = 8 := leBytes64_len_pv _
  have hlenWe : (leBytes64 wend).length = 8 := leBytes64_len_pv _
  have hb31lk : (BitVec.zeroExtend 64 lock).getLsbD 31 = true := bit31_of_lt_zero_pv lock hlt
  have hbsB : (bufSize == 0#64) = false := beq_false_of_ne hbsNe
  have hweB : (wend == 0#64) = false := beq_false_of_ne hweNe
  sym_steps
  rw [vf_clear_ferr]
  sym_call hC2
  refine Reaches.mono_pre (P' := ⌜BitVec.truncate 32 rb_ret.x0 = ret32⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hr2 => ?_)
  have hlenFo : (leBytes32 flagsOut).length = 4 := leBytes32_len_pv _
  sym_steps
  have horrEq : BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 flagsIn &&& 137438953504#64)) |||
       BitVec.zeroExtend 64 flagsOut) = (flagsIn &&& 0x20#32) ||| flagsOut := by
    rw [vf_and_ferr]
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, BitVec.zeroExtend, hi]
  rw [horrEq]
  sym_stack_free
  sym_ret
  · have heq := vf_ferr_zero_iff flagsOut
    by_cases herr : flagsOut &&& 32#32 = 0#32
    · have herr64 : BitVec.setWidth 64 flagsOut &&& 32#64 = 0#64 := heq.mpr herr
      simp only [herr, herr64, ↓reduceIte]
      rw [← hr2]
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, hi]
    · have herr64 : BitVec.setWidth 64 flagsOut &&& 32#64 ≠ 0#64 := fun h => herr (heq.mp h)
      simp only [herr, herr64, ↓reduceIte]; decide

/-! ## 5. Public Interface -/

public section

/-- Persistent code context for `pad.part.0` and `vfprintf`. -/
@[expose] def printfPadVfprintfCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded pad_part_0Atom pl ∗
  CodeAtomLoaded vfprintfAtom pl

instance instSepPersistentPrintfPadVfprintfCodeCtx (pl : LinkPlacement) :
    SepPersistent (printfPadVfprintfCodeCtx pl) := by
  unfold printfPadVfprintfCodeCtx; infer_instance

/-- Placement conditions for `pad.part.0` and `vfprintf`. -/
@[expose] def PrintfPadVfprintfPlacement (pl : LinkPlacement) : Prop :=
  pl.symAddr "vfprintf" = pl.atomAddr vfprintfAtom.id ∧
  pl.veneerAt pad_part_0Atom.id 56 = none ∧
  pl.veneerAt pad_part_0Atom.id 92 = none ∧
  pl.veneerAt pad_part_0Atom.id 164 = none ∧
  pl.veneerAt vfprintfAtom.id 88 = none ∧
  pl.veneerAt vfprintfAtom.id 168 = none ∧
  pl.veneerAt vfprintfAtom.id 184 = none ∧
  pl.veneerAt vfprintfAtom.id 228 = none ∧
  pl.veneerAt vfprintfAtom.id 344 = none ∧
  pl.veneerAt vfprintfAtom.id 368 = none

/-- Address of the static `pad.part.0` helper atom in the binary. -/
@[expose] def padPart0Addr (pl : LinkPlacement) : BitVec 64 := pl.atomAddr pad_part_0Atom.id

/-- Existential interface bundle for `pad.part.0` and `vfprintf`. -/
structure PrintfPadVfprintfIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  Ctx : SepProp
  [isPers : SepPersistent Ctx]
  pad_short_ok : ∀ {ctxMem ctxFw : SepProp} [SepPersistent ctxMem] [SepPersistent ctxFw]
      (f : BitVec 64) (c w l flags : BitVec 32) (memStk fwStk : Nat) (P Q : SepProp),
    (∀ buf, AbiCallOk onExit (pl.symAddr "memset") ctxMem
      { stackNeed := memStk,
        pre := fun rb =>
          ⌜rb.x0 = buf ∧ BitVec.truncate 32 rb.x1 = (c &&& 0xff#32) ∧
            rb.x2 = BitVec.zeroExtend 64 (w - l)⌝ ∗ ptsToUninit buf 256,
        post := fun _ _ => ptsTo buf .full (List.replicate (w - l).toNat (BitVec.truncate 8 c)) ∗
          ptsToUninit (buf + BitVec.zeroExtend 64 (w - l)) (256 - (w - l).toNat) }) →
    (∀ buf, AbiCallOk onExit (pl.symAddr "__fwritex") ctxFw
      { stackNeed := fwStk,
        pre := fun rb =>
          ⌜rb.x0 = buf ∧ rb.x1 = BitVec.zeroExtend 64 (w - l) ∧ rb.x2 = f⌝ ∗
          ptsTo buf .full (List.replicate (w - l).toNat (BitVec.truncate 8 c)) ∗
          ptsTo f .full (leBytes32 flags) ∗ P,
        post := fun _ _ =>
          ptsTo buf .full (List.replicate (w - l).toNat (BitVec.truncate 8 c)) ∗ Q }) →
    AbiCallOk onExit (padPart0Addr pl) (Ctx ∗ ctxMem ∗ ctxFw)
      (padShortSpec f c w l flags memStk fwStk P Q)
  vfprintf_pass1_fail_ok : ∀ {ctxCore : SepProp} [SepPersistent ctxCore]
      (f fmt ap : BitVec 64) (apLo apHi : List (BitVec 8))
      (dqAp : Dfrac) (errRet : BitVec 32) (coreStk : Nat) (P Q : SepProp),
    errRet.toInt < 0 →
    (∀ base, AbiCallOk onExit (vfprintfPrintfCoreAddr pl) ctxCore
      { stackNeed := coreStk,
        pre := fun rb => ⌜rb.x0 = 0#64 ∧ rb.x1 = fmt ∧ rb.x2 = base + 104#64 ∧
            rb.x3 = base + 256#64 ∧ rb.x4 = base + 136#64⌝ ∗
          ptsTo (base + 104#64) .full apLo ∗ ptsTo (base + 104#64 + 16#64) .full apHi ∗
          ptsTo (base + 136#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
          ptsTo (base + 136#64 + 16#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
          ptsTo (base + 136#64 + 32#64) .full (leBytes64 0#64) ∗
          ptsToUninit (base + 256#64) 160 ∗ P,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = errRet⌝ ∗
          ptsToUninit (base + 104#64) 72 ∗ ptsToUninit (base + 256#64) 160 ∗ Q }) →
    AbiCallOk onExit (pl.symAddr "vfprintf") (Ctx ∗ ctxCore)
      (vfprintfPass1FailSpec f fmt ap apLo apHi dqAp coreStk P Q)
  vfprintf_buffered_ok : ∀ {ctxCore : SepProp} [SepPersistent ctxCore]
      (f fmt ap bufSize wend : BitVec 64)
      (lock flagsIn flagsOut pass1Ret ret32 : BitVec 32) (apLo apHi : List (BitVec 8))
      (dqAp dqLock dqBufSz dqWend : Dfrac) (coreStk : Nat) (P M1 Q : SepProp),
    0 ≤ pass1Ret.toInt →
    (∀ base, AbiCallOk onExit (vfprintfPrintfCoreAddr pl) ctxCore
      { stackNeed := coreStk,
        pre := fun rb => ⌜rb.x0 = 0#64 ∧ rb.x1 = fmt ∧ rb.x2 = base + 104#64 ∧
            rb.x3 = base + 256#64 ∧ rb.x4 = base + 136#64⌝ ∗
          ptsTo (base + 104#64) .full apLo ∗ ptsTo (base + 104#64 + 16#64) .full apHi ∗
          ptsTo (base + 136#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
          ptsTo (base + 136#64 + 16#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
          ptsTo (base + 136#64 + 32#64) .full (leBytes64 0#64) ∗
          ptsToUninit (base + 256#64) 160 ∗ P,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = pass1Ret⌝ ∗ M1 }) →
    (∀ base, AbiCallOk onExit (vfprintfPrintfCoreAddr pl) ctxCore
      { stackNeed := coreStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = fmt ∧ rb.x2 = base + 104#64 ∧
            rb.x3 = base + 256#64 ∧ rb.x4 = base + 136#64⌝ ∗
          ptsTo f .full (leBytes32 (flagsIn &&& ~~~0x20#32)) ∗
          ptsTo (f + 0x20#64) dqWend (leBytes64 wend) ∗
          ptsTo (f + 0x60#64) dqBufSz (leBytes64 bufSize) ∗ M1,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = ret32⌝ ∗
          ptsTo f .full (leBytes32 flagsOut) ∗
          ptsTo (f + 0x20#64) dqWend (leBytes64 wend) ∗
          ptsTo (f + 0x60#64) dqBufSz (leBytes64 bufSize) ∗
          ptsToUninit (base + 104#64) 72 ∗ ptsToUninit (base + 256#64) 160 ∗ Q }) →
    AbiCallOk onExit (pl.symAddr "vfprintf") (Ctx ∗ ctxCore)
      (vfprintfBufferedSpec f fmt ap bufSize wend lock flagsIn flagsOut ret32 apLo apHi
        dqAp dqLock dqBufSz dqWend coreStk P Q)

attribute [instance] PrintfPadVfprintfIface.isPers

/-- Build `PrintfPadVfprintfIface` from `PrintfPadVfprintfPlacement`. -/
def mkPrintfPadVfprintfIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hPl : PrintfPadVfprintfPlacement pl) : PrintfPadVfprintfIface onExit pl where
  Ctx := printfPadVfprintfCodeCtx pl
  pad_short_ok f c w l flags memStk fwStk P Q hMem hFw := by
    obtain ⟨_, hvMem, _, hvFw2, _⟩ := hPl
    exact AbiCallOk.mono_ctx (by unfold printfPadVfprintfCodeCtx; sep_cancel)
      (pad_short_atom_ok onExit pl f c w l flags memStk fwStk P Q hvMem hvFw2 hMem hFw)
  vfprintf_pass1_fail_ok f fmt ap apLo apHi dqAp errRet coreStk P Q hLt hC1 := by
    obtain ⟨hVf, _, _, _, hv1, _⟩ := hPl; rw [hVf]
    exact AbiCallOk.mono_ctx (by unfold printfPadVfprintfCodeCtx; sep_cancel)
      (vfprintf_pass1_fail_atom_ok onExit pl f fmt ap apLo apHi dqAp errRet coreStk P Q hLt hv1 hC1)
  vfprintf_buffered_ok f fmt ap bufSize wend lock flagsIn flagsOut pass1Ret ret32 apLo apHi dqAp dqLock dqBufSz dqWend coreStk P M1 Q hGe hC1 hC2 := by
    obtain ⟨hVf, _, _, _, hv1, _, _, hv2, _⟩ := hPl; rw [hVf]
    exact AbiCallOk.mono_ctx (by unfold printfPadVfprintfCodeCtx; sep_cancel)
      (vfprintf_buffered_atom_ok onExit pl f fmt ap bufSize wend lock flagsIn flagsOut pass1Ret ret32 apLo apHi dqAp dqLock dqBufSz dqWend coreStk P M1 Q hGe hv1 hv2 hC1 hC2)

theorem mkPrintfPadVfprintfIface_ctx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hPl : PrintfPadVfprintfPlacement pl) :
    (mkPrintfPadVfprintfIface onExit pl hPl).Ctx = printfPadVfprintfCodeCtx pl := by rfl

@[fn_spec "vfprintf"]
theorem vfprintf_pass1_fail_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxCore : SepProp} [SepPersistent ctxCore]
    (f fmt ap : BitVec 64) (apLo apHi : List (BitVec 8))
    (dqAp : Dfrac) (errRet : BitVec 32) (coreStk : Nat) (P Q : SepProp)
    (hLt : errRet.toInt < 0)
    (hsym : pl.symAddr "vfprintf" = pl.atomAddr vfprintfAtom.id)
    (hv1 : pl.veneerAt vfprintfAtom.id 88 = none)
    (hC1 : ∀ base, AbiCallOk onExit (vfprintfPrintfCoreAddr pl) ctxCore
      { stackNeed := coreStk,
        pre := fun rb => ⌜rb.x0 = 0#64 ∧ rb.x1 = fmt ∧ rb.x2 = base + 104#64 ∧
            rb.x3 = base + 256#64 ∧ rb.x4 = base + 136#64⌝ ∗
          ptsTo (base + 104#64) .full apLo ∗ ptsTo (base + 104#64 + 16#64) .full apHi ∗
          ptsTo (base + 136#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
          ptsTo (base + 136#64 + 16#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
          ptsTo (base + 136#64 + 32#64) .full (leBytes64 0#64) ∗
          ptsToUninit (base + 256#64) 160 ∗ P,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = errRet⌝ ∗
          ptsToUninit (base + 104#64) 72 ∗ ptsToUninit (base + 256#64) 160 ∗ Q }) :
    AbiCallOk onExit (pl.symAddr "vfprintf")
      (CodeAtomLoaded vfprintfAtom pl ∗ ctxCore)
      (vfprintfPass1FailSpec f fmt ap apLo apHi dqAp coreStk P Q) := by
  rw [hsym]
  exact vfprintf_pass1_fail_atom_ok onExit pl f fmt ap apLo apHi dqAp errRet coreStk P Q hLt hv1 hC1

@[fn_spec "vfprintf"]
theorem vfprintf_buffered_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxCore : SepProp} [SepPersistent ctxCore]
    (f fmt ap bufSize wend : BitVec 64)
    (lock flagsIn flagsOut pass1Ret ret32 : BitVec 32) (apLo apHi : List (BitVec 8))
    (dqAp dqLock dqBufSz dqWend : Dfrac) (coreStk : Nat) (P M1 Q : SepProp)
    (hGe : 0 ≤ pass1Ret.toInt)
    (hsym : pl.symAddr "vfprintf" = pl.atomAddr vfprintfAtom.id)
    (hv1 : pl.veneerAt vfprintfAtom.id 88 = none)
    (hv2 : pl.veneerAt vfprintfAtom.id 228 = none)
    (hC1 : ∀ base, AbiCallOk onExit (vfprintfPrintfCoreAddr pl) ctxCore
      { stackNeed := coreStk,
        pre := fun rb => ⌜rb.x0 = 0#64 ∧ rb.x1 = fmt ∧ rb.x2 = base + 104#64 ∧
            rb.x3 = base + 256#64 ∧ rb.x4 = base + 136#64⌝ ∗
          ptsTo (base + 104#64) .full apLo ∗ ptsTo (base + 104#64 + 16#64) .full apHi ∗
          ptsTo (base + 136#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
          ptsTo (base + 136#64 + 16#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
          ptsTo (base + 136#64 + 32#64) .full (leBytes64 0#64) ∗
          ptsToUninit (base + 256#64) 160 ∗ P,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = pass1Ret⌝ ∗ M1 })
    (hC2 : ∀ base, AbiCallOk onExit (vfprintfPrintfCoreAddr pl) ctxCore
      { stackNeed := coreStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = fmt ∧ rb.x2 = base + 104#64 ∧
            rb.x3 = base + 256#64 ∧ rb.x4 = base + 136#64⌝ ∗
          ptsTo f .full (leBytes32 (flagsIn &&& ~~~0x20#32)) ∗
          ptsTo (f + 0x20#64) dqWend (leBytes64 wend) ∗
          ptsTo (f + 0x60#64) dqBufSz (leBytes64 bufSize) ∗ M1,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = ret32⌝ ∗
          ptsTo f .full (leBytes32 flagsOut) ∗
          ptsTo (f + 0x20#64) dqWend (leBytes64 wend) ∗
          ptsTo (f + 0x60#64) dqBufSz (leBytes64 bufSize) ∗
          ptsToUninit (base + 104#64) 72 ∗ ptsToUninit (base + 256#64) 160 ∗ Q }) :
    AbiCallOk onExit (pl.symAddr "vfprintf")
      (CodeAtomLoaded vfprintfAtom pl ∗ ctxCore)
      (vfprintfBufferedSpec f fmt ap bufSize wend lock flagsIn flagsOut ret32 apLo apHi
        dqAp dqLock dqBufSz dqWend coreStk P Q) := by
  rw [hsym]
  exact vfprintf_buffered_atom_ok onExit pl f fmt ap bufSize wend lock flagsIn flagsOut pass1Ret ret32 apLo apHi dqAp dqLock dqBufSz dqWend coreStk P M1 Q hGe hv1 hv2 hC1 hC2

end

end VerifiedLibraries.MuslRust

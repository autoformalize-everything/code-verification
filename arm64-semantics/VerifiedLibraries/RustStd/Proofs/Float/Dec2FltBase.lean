/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Proofs.Pure.Float.Dec2FltDecimal
import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
meta import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
import VerifiedLibraries.RustStd.Generated.RustStdAtoms
meta import VerifiedLibraries.RustStd.Generated.RustStdAtoms

/-!
# Shared `dec2flt` Atoms, Placement, `DecimalSeqAt`, & 8-Lane SWAR Lemmas (`VerifiedLibraries.RustStd.Proofs.Float.Dec2FltBase`)

Shared definitions and helper lemmas imported in parallel by `Dec2FltDecimal`, `Dec2FltParse`,
`Dec2FltLemire`, and `Dec2FltFromStr` so those modules compile concurrently instead of serially:
1. Reified `CodeAtom` / `ObjDataAtom` definitions for `dec2flt::decimal_seq` and `memset`/`memcpy`.
2. `Dec2FltDecimalPlacement`, `Dec2FltDecimalLoadedCtx`, and `DecimalSeqAt`.
3. `umulh_magic10_lsr3`, `word64OfBytesLE_eight_toNat`, and 8-lane SWAR ASCII-digit lemmas
   (`swar8_all_digits_iff`, `swar8_sub30_leBytes64`, `swar8_pack_val`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.MuslRust
open VerifiedLibraries.RustStd.Pure.Float
open VerifiedLibraries.RustStd.Pure.Float.Dec2Flt

/-! ## 1. Reified Atoms, Link-Placement Bundle, & `DecimalSeqAt` Layout -/

@[expose] def dec2fltMemsetAtom : CodeAtom :=
  reify_gen_atom% "VerifiedLibraries.MuslRust.memsetAtom"
@[expose] def dec2fltMemcpyAtom : CodeAtom :=
  reify_gen_atom% "VerifiedLibraries.MuslRust.memcpyAtom"
@[expose] def decSeqRoundAtom : CodeAtom :=
  reify_gen_atom% "VerifiedLibraries.RustStd.rNvMs_NtNtNtNtCs2kXltWtc1W_4core3num3imp7dec2flt11decimal_seqNtB4_10DecimalSeq5roundAtom"
@[expose] def decSeqRightShiftAtom : CodeAtom :=
  reify_gen_atom% "VerifiedLibraries.RustStd.rNvMs_NtNtNtNtCs2kXltWtc1W_4core3num3imp7dec2flt11decimal_seqNtB4_10DecimalSeq11right_shiftAtom"
@[expose] def decSeqLeftShiftAtom : CodeAtom :=
  reify_gen_atom% "VerifiedLibraries.RustStd.rNvMs_NtNtNtNtCs2kXltWtc1W_4core3num3imp7dec2flt11decimal_seqNtB4_10DecimalSeq10left_shiftAtom"
@[expose] def parseDecimalSeqAtom : CodeAtom :=
  reify_gen_atom% "VerifiedLibraries.RustStd.rNvNtNtNtNtCs2kXltWtc1W_4core3num3imp7dec2flt11decimal_seq17parse_decimal_seqAtom"
@[expose] def leftShiftOffs270Atom : ObjDataAtom :=
  reify_gen_atom% "VerifiedLibraries.RustStd.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_270Atom"
@[expose] def leftShiftDigits271Atom : ObjDataAtom :=
  reify_gen_atom% "VerifiedLibraries.RustStd.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_271Atom"

/-- Abstract link-placement hypotheses required by `Dec2FltDecimal.lean`. -/
structure Dec2FltDecimalPlacement (pl : LinkPlacement) : Prop where
  sym_memset : pl.symAddr "memset" = pl.atomAddr dec2fltMemsetAtom.id := by rfl
  sym_memcpy : pl.symAddr "memcpy" = pl.atomAddr dec2fltMemcpyAtom.id := by rfl
  sym_round :
    pl.symAddr "_RNvMs_NtNtNtNtCs2kXltWtc1W_4core3num3imp7dec2flt11decimal_seqNtB4_10DecimalSeq5round" =
      pl.atomAddr decSeqRoundAtom.id := by rfl
  sym_right_shift :
    pl.symAddr "_RNvMs_NtNtNtNtCs2kXltWtc1W_4core3num3imp7dec2flt11decimal_seqNtB4_10DecimalSeq11right_shift" =
      pl.atomAddr decSeqRightShiftAtom.id := by rfl
  sym_left_shift :
    pl.symAddr "_RNvMs_NtNtNtNtCs2kXltWtc1W_4core3num3imp7dec2flt11decimal_seqNtB4_10DecimalSeq10left_shift" =
      pl.atomAddr decSeqLeftShiftAtom.id := by rfl
  sym_parse_decimal_seq :
    pl.symAddr "_RNvNtNtNtNtCs2kXltWtc1W_4core3num3imp7dec2flt11decimal_seq17parse_decimal_seq" =
      pl.atomAddr parseDecimalSeqAtom.id := by rfl
  ven_parse_dec_0x34 : pl.veneerAt parseDecimalSeqAtom.id 0x34 = none := by rfl
  ven_parse_dec_0x3a0 : pl.veneerAt parseDecimalSeqAtom.id 0x3a0 = none := by rfl
  ven_parse_dec_0x3b0 : pl.veneerAt parseDecimalSeqAtom.id 0x3b0 = none := by rfl

/-- Persistent code + `.rodata` bundle for `Dec2FltDecimal`. -/
@[expose] def Dec2FltDecimalLoadedCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded dec2fltMemsetAtom pl ∗
  CodeAtomLoaded dec2fltMemcpyAtom pl ∗
  CodeAtomLoaded decSeqRoundAtom pl ∗
  CodeAtomLoaded decSeqRightShiftAtom pl ∗
  CodeAtomLoaded decSeqLeftShiftAtom pl ∗
  CodeAtomLoaded parseDecimalSeqAtom pl ∗
  RODataAtomLoaded leftShiftOffs270Atom pl ∗
  RODataAtomLoaded leftShiftDigits271Atom pl

instance instSepPersistentDec2FltDecimalLoadedCtx (pl : LinkPlacement) :
    SepPersistent (Dec2FltDecimalLoadedCtx pl) := by
  unfold Dec2FltDecimalLoadedCtx
  infer_instance

/-- 784-byte in-memory layout of `core::num::dec2flt::decimal_seq::DecimalSeq`:
    - `[ptr .. ptr + 8)`: `num_digits : u64` (`= ds.digits.length ≤ 768`)
    - `[ptr + 8 .. ptr + 776)`: `digits : [u8; 768]` whose first `ds.digits.length` bytes equal
      `ds.digits.map (BitVec.ofNat 8)`
    - `[ptr + 776 .. ptr + 780)`: `decimal_point : i32` (`= ds.dp`)
    - `[ptr + 780 .. ptr + 781)`: `truncated : bool` (`1#8` or `0#8`)
    - `[ptr + 781 .. ptr + 784)`: 3 trailing padding bytes. -/
@[expose] def DecimalSeqAt (ptr : BitVec 64) (dq : Dfrac) (ds : PureDecSeq) : SepProp :=
  ∃ₛ (buf padTail : List (BitVec 8)),
    ⌜ds.digits.length ≤ 768 ∧
      buf.length = 768 ∧
      buf.take ds.digits.length = ds.digits.map (BitVec.ofNat 8) ∧
      padTail.length = 3 ∧
      ptr.toNat + 784 ≤ 2 ^ 64⌝ ∗
    ptsToU64 ptr dq (BitVec.ofNat 64 ds.digits.length) ∗
    ptsTo (ptr + 8#64) dq buf ∗
    ptsToU32 (ptr + 776#64) dq ds.dp ∗
    ptsToU8 (ptr + 780#64) dq (if ds.truncated then 1#8 else 0#8) ∗
    ptsTo (ptr + 781#64) dq padTail

theorem decimalSeqAt_def (ptr : BitVec 64) (dq : Dfrac) (ds : PureDecSeq) :
    DecimalSeqAt ptr dq ds =
      ∃ₛ (buf padTail : List (BitVec 8)),
        ⌜ds.digits.length ≤ 768 ∧
          buf.length = 768 ∧
          buf.take ds.digits.length = ds.digits.map (BitVec.ofNat 8) ∧
          padTail.length = 3 ∧
          ptr.toNat + 784 ≤ 2 ^ 64⌝ ∗
        ptsToU64 ptr dq (BitVec.ofNat 64 ds.digits.length) ∗
        ptsTo (ptr + 8#64) dq buf ∗
        ptsToU32 (ptr + 776#64) dq ds.dp ∗
        ptsToU8 (ptr + 780#64) dq (if ds.truncated then 1#8 else 0#8) ∗
        ptsTo (ptr + 781#64) dq padTail := rfl

private theorem sep_pure_left_elim {φ : Prop} {P Q : SepProp} (h : φ → (P ⊢ Q)) :
    (⌜φ⌝ ∗ P) ⊢ Q :=
  sepImp_elim (AtomSep.pure_elim fun hφ =>
    sepImp_intro (Entails.trans (by sep_perm : emp ∗ P ⊢ P) (h hφ)))

/-- Convert a `.full` `DecimalSeqAt` back into `ptsToUninit ptr 784` for stack-frame deallocation. -/
theorem decimalSeqAt_to_uninit (ptr : BitVec 64) (ds : PureDecSeq) :
    DecimalSeqAt ptr .full ds ⊢ |==> ptsToUninit ptr 784 := by
  rw [decimalSeqAt_def]
  dsimp only [ptsToU64, ptsToU32, ptsToU8]
  apply sepExists_elim; intro buf
  apply sepExists_elim; intro padTail
  apply sep_pure_left_elim; rintro ⟨_, hbuf_len, _, hpad_len, hva⟩
  have hmerge :
      ptsTo ptr .full
        (leBytes64 (BitVec.ofNat 64 ds.digits.length) ++
          (buf ++ (leBytes32 ds.dp ++ ([if ds.truncated then 1#8 else 0#8] ++ padTail)))) =
        (ptsTo ptr .full (leBytes64 (BitVec.ofNat 64 ds.digits.length)) ∗
         ptsTo (ptr + 8#64) .full buf ∗
         ptsTo (ptr + 776#64) .full (leBytes32 ds.dp) ∗
         ptsTo (ptr + 780#64) .full [if ds.truncated then 1#8 else 0#8] ∗
         ptsTo (ptr + 781#64) .full padTail) := by
    have m4 : ptsTo (ptr + 780#64) .full ([if ds.truncated then 1#8 else 0#8] ++ padTail) =
        (ptsTo (ptr + 780#64) .full [if ds.truncated then 1#8 else 0#8] ∗
         ptsTo (ptr + 781#64) .full padTail) := by
      rw [ptsTo_append (by simp [hpad_len]), List.length_singleton]
      have ha : ptr + 780#64 + BitVec.ofNat 64 1 = ptr + 781#64 := by
        rw [BitVec.add_assoc]; rfl
      rw [ha]
    have m3 : ptsTo (ptr + 776#64) .full (leBytes32 ds.dp ++ ([if ds.truncated then 1#8 else 0#8] ++ padTail)) =
        (ptsTo (ptr + 776#64) .full (leBytes32 ds.dp) ∗
         ptsTo (ptr + 780#64) .full ([if ds.truncated then 1#8 else 0#8] ++ padTail)) := by
      rw [ptsTo_append (by simp [hpad_len]), length_leBytes32]
      have ha : ptr + 776#64 + BitVec.ofNat 64 4 = ptr + 780#64 := by
        rw [BitVec.add_assoc]; rfl
      rw [ha]
    have m2 : ptsTo (ptr + 8#64) .full (buf ++ (leBytes32 ds.dp ++ ([if ds.truncated then 1#8 else 0#8] ++ padTail))) =
        (ptsTo (ptr + 8#64) .full buf ∗
         ptsTo (ptr + 776#64) .full (leBytes32 ds.dp ++ ([if ds.truncated then 1#8 else 0#8] ++ padTail))) := by
      rw [ptsTo_append (by simp [hbuf_len, hpad_len]), hbuf_len]
      have ha : ptr + 8#64 + BitVec.ofNat 64 768 = ptr + 776#64 := by
        rw [BitVec.add_assoc]; rfl
      rw [ha]
    have m1 : ptsTo ptr .full
          (leBytes64 (BitVec.ofNat 64 ds.digits.length) ++
            (buf ++ (leBytes32 ds.dp ++ ([if ds.truncated then 1#8 else 0#8] ++ padTail)))) =
        (ptsTo ptr .full (leBytes64 (BitVec.ofNat 64 ds.digits.length)) ∗
         ptsTo (ptr + 8#64) .full (buf ++ (leBytes32 ds.dp ++ ([if ds.truncated then 1#8 else 0#8] ++ padTail)))) := by
      rw [ptsTo_append (by simp [hbuf_len, hpad_len]), length_leBytes64]
    rw [m1, m2, m3, m4]
  have htot_len :
      (leBytes64 (BitVec.ofNat 64 ds.digits.length) ++
        (buf ++ (leBytes32 ds.dp ++ ([if ds.truncated then 1#8 else 0#8] ++ padTail)))).length = 784 := by
    simp [hbuf_len, hpad_len]
  have huninit := ptsTo_uninit_of_full ptr
    (leBytes64 (BitVec.ofNat 64 ds.digits.length) ++
      (buf ++ (leBytes32 ds.dp ++ ([if ds.truncated then 1#8 else 0#8] ++ padTail))))
  rw [htot_len] at huninit
  refine Entails.trans ?_ huninit
  rw [hmerge]
  sep_perm

/-! ## 2. Magic `/ 10` & 8-Lane SWAR Helpers -/

/-- Exact 64-bit unsigned division by 10 via `umulh v 0xcccccccccccccccd#64 >>> 3`. -/
theorem umulh_magic10_lsr3 (v : BitVec 64) :
    (BitVec.ofNat 64 ((v.toNat * (0xcccccccccccccccd#64 : BitVec 64).toNat) / 2 ^ 64)) >>> 3 =
      BitVec.ofNat 64 (v.toNat / 10) := by
  apply BitVec.eq_of_toNat_eq
  have hv := v.isLt
  have hm : (0xcccccccccccccccd#64 : BitVec 64).toNat = 14757395258967641293 := rfl
  rw [hm, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow]
  have hhi_lt : (v.toNat * 14757395258967641293) / 2 ^ 64 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hhi_lt, Nat.div_div_eq_div_mul,
      Nat.mod_eq_of_lt (by omega : v.toNat / 10 < 2 ^ 64)]
  omega

private theorem nat_testBit_eq (n i : Nat) :
    n.testBit i = decide ((n / 2 ^ i) % 2 = 1) :=
  @Nat.testBit_eq_decide_div_mod_eq i n

private theorem shl_or_eq_mul_add (a n b : Nat) (_hn : n = 8 ∨ n = 32) (hb : b < 2 ^ n) :
    (a <<< n) ||| b = a * 2 ^ n + b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hin : i < n
  · have hge : ¬(i ≥ n) := by omega
    simp only [decide_eq_false hge, Bool.false_and, Bool.false_or]
    rw [nat_testBit_eq, nat_testBit_eq]
    have hp : 2 ^ n = 2 ^ i * 2 ^ (n - i) := by
      rw [← Nat.pow_add, show i + (n - i) = n by omega]
    have hdiv : (a * 2 ^ n + b) / 2 ^ i = a * 2 ^ (n - i) + b / 2 ^ i := by
      rw [hp, ← Nat.mul_assoc, Nat.mul_comm a (2 ^ i), Nat.mul_assoc,
          Nat.mul_add_div (Nat.two_pow_pos i)]
    have heven : 2 ∣ 2 ^ (n - i) := by
      rw [show n - i = (n - 1 - i) + 1 by omega, Nat.pow_succ]
      exact Nat.dvd_mul_left 2 _
    rcases heven with ⟨q, hq⟩
    rw [hdiv, hq, ← Nat.mul_assoc, Nat.mul_right_comm a 2 q, Nat.mul_comm (a * q) 2, Nat.mul_add_mod]
  · have hge : i ≥ n := by omega
    have hlo_false : b.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) hge))
    simp only [decide_eq_true hge, Bool.true_and, hlo_false, Bool.or_false]
    rw [nat_testBit_eq, nat_testBit_eq]
    have hp : 2 ^ i = 2 ^ n * 2 ^ (i - n) := by
      rw [← Nat.pow_add, show n + (i - n) = i by omega]
    rw [hp, ← Nat.div_div_eq_div_mul]
    have hdiv : (a * 2 ^ n + b) / 2 ^ n = a := by
      rw [Nat.mul_comm a (2 ^ n), Nat.mul_add_div (Nat.two_pow_pos n),
          Nat.div_eq_of_lt hb, Nat.add_zero]
    rw [hdiv]

/-- Explicit polynomial expansion of `word64OfBytesLE [b0, .., b7] 0`. -/
theorem word64OfBytesLE_eight_toNat (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    (Arm64.word64OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0).toNat =
      b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * (b3.toNat +
        256 * (b4.toNat + 256 * (b5.toNat + 256 * (b6.toNat + 256 * b7.toNat)))))) := by
  dsimp only [Arm64.word64OfBytesLE, Arm64.word32OfBytesLE]
  simp only [Nat.zero_add, Nat.reduceAdd, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  rw [BitVec.toNat_append, shl_or_eq_mul_add _ 32 _ (Or.inr rfl) (BitVec.isLt _),
      BitVec.toNat_append, shl_or_eq_mul_add _ 8 _ (Or.inl rfl) b4.isLt,
      BitVec.toNat_append, shl_or_eq_mul_add _ 8 _ (Or.inl rfl) b5.isLt,
      BitVec.toNat_append, shl_or_eq_mul_add _ 8 _ (Or.inl rfl) b6.isLt,
      BitVec.toNat_append, shl_or_eq_mul_add _ 8 _ (Or.inl rfl) b0.isLt,
      BitVec.toNat_append, shl_or_eq_mul_add _ 8 _ (Or.inl rfl) b1.isLt,
      BitVec.toNat_append, shl_or_eq_mul_add _ 8 _ (Or.inl rfl) b2.isLt]
  have hreassoc (x0 x1 x2 x3 hi : Nat) :
      hi * 2 ^ 32 + (((x3 * 2 ^ 8 + x2) * 2 ^ 8 + x1) * 2 ^ 8 + x0) =
        x0 + 256 * (x1 + 256 * (x2 + 256 * (x3 + 256 * hi))) := by omega
  have hreassoc4 (x4 x5 x6 x7 : Nat) :
      ((x7 * 2 ^ 8 + x6) * 2 ^ 8 + x5) * 2 ^ 8 + x4 =
        x4 + 256 * (x5 + 256 * (x6 + 256 * x7)) := by omega
  rw [hreassoc4, hreassoc]

private theorem leBytes64_word64OfBytesLE_eight (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    Arm64.leBytes64 (Arm64.word64OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0) =
      [b0, b1, b2, b3, b4, b5, b6, b7] := by
  dsimp only [Arm64.leBytes64, Arm64.word64OfBytesLE, Arm64.word32OfBytesLE]
  have bit8 (x y : BitVec 8)
      (h0 : x.getLsbD 0 = y.getLsbD 0) (h1 : x.getLsbD 1 = y.getLsbD 1)
      (h2 : x.getLsbD 2 = y.getLsbD 2) (h3 : x.getLsbD 3 = y.getLsbD 3)
      (h4 : x.getLsbD 4 = y.getLsbD 4) (h5 : x.getLsbD 5 = y.getLsbD 5)
      (h6 : x.getLsbD 6 = y.getLsbD 6) (h7 : x.getLsbD 7 = y.getLsbD 7) : x = y := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    match i, hi with
    | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2 | 3, _ => exact h3
    | 4, _ => exact h4 | 5, _ => exact h5 | 6, _ => exact h6 | 7, _ => exact h7
  simp only [List.cons.injEq, and_true]
  refine ⟨bit8 _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
          bit8 _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
          bit8 _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
          bit8 _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
          bit8 _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
          bit8 _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
          bit8 _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
          bit8 _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
    (simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; rfl)

private def packL : List Nat → Nat
  | [] => 0
  | x :: xs => x + 256 * packL xs

private theorem packL_append (xs ys : List Nat) :
    packL (xs ++ ys) = packL xs + 256 ^ xs.length * packL ys := by
  induction xs with
  | nil => simp [packL]
  | cons x rest ih =>
    simp only [List.cons_append, packL, List.length_cons, ih, Nat.pow_succ, Nat.mul_add]
    rw [← Nat.mul_assoc, Nat.mul_comm 256 (256 ^ rest.length), Nat.add_assoc]

private theorem packL_lt {xs : List Nat} (h : ∀ x ∈ xs, x < 256) :
    packL xs < 256 ^ xs.length := by
  induction xs with
  | nil => decide
  | cons x rest ih =>
    have hx : x < 256 := h x (List.Mem.head _)
    have hrest : packL rest < 256 ^ rest.length := ih (fun y hy => h y (List.Mem.tail _ hy))
    simp only [packL, List.length_cons, Nat.pow_succ]
    have h1 : x + 256 * packL rest < 256 * (packL rest + 1) := by omega
    have h2 : 256 * (packL rest + 1) ≤ 256 * 256 ^ rest.length := Nat.mul_le_mul_left 256 hrest
    rw [Nat.mul_comm (256 ^ rest.length) 256]
    exact Nat.lt_of_lt_of_le h1 h2

private theorem packL_add_rep (xs : List Nat) (c : Nat) :
    packL xs + packL (List.replicate xs.length c) = packL (xs.map (· + c)) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.length_cons, List.replicate_succ, List.map_cons, packL]
    rw [← ih]
    omega

private theorem packL_add_carry_207 {xs : List Nat} (h : ∀ x ∈ xs, 48 ≤ x) :
    packL xs + 1 + packL (List.replicate xs.length 207) =
      packL (xs.map (· - 48)) + 256 ^ xs.length := by
  induction xs with
  | nil => simp [packL]
  | cons x rest ih =>
    have hx : 48 ≤ x := h x (List.Mem.head _)
    have hrest := ih (fun y hy => h y (List.Mem.tail _ hy))
    simp only [List.length_cons, List.replicate_succ, List.map_cons, packL, Nat.pow_succ]
    have hstep :
        (x + 256 * packL rest) + 1 + (207 + 256 * packL (List.replicate rest.length 207)) =
          (x - 48) + 256 * (packL rest + 1 + packL (List.replicate rest.length 207)) := by omega
    rw [hstep, hrest, Nat.mul_add, Nat.add_assoc, Nat.mul_comm 256 (256 ^ rest.length)]

private theorem non_digit_swar_bit {b : Nat} (hb : b < 256) (hnd : ¬(48 ≤ b ∧ b ≤ 57)) :
    ((b + 70) / 128) % 2 = 1 ∨ ((b + 208) / 128) % 2 = 1 := by
  omega

private theorem pow2_8k_plus_7 (k : Nat) : 2 ^ (8 * k + 7) = 256 ^ k * 128 := by
  have h1 : 256 = 2 ^ 8 := by decide
  have h2 : 128 = 2 ^ 7 := by decide
  rw [h1, h2, ← Nat.pow_mul, ← Nat.pow_add]

private theorem pow256_dvd_2_64 {k : Nat} (hk : k < 8) :
    2 ^ 64 = 256 ^ (k + 1) * 256 ^ (7 - k) := by
  have h1 : 256 = 2 ^ 8 := by decide
  rw [← Nat.pow_add, show (k + 1) + (7 - k) = 8 by omega, h1, ← Nat.pow_mul]

private theorem getLsbD_byte_bit7_of_decomp (w : BitVec 64) (A Q k mid hi : Nat) (hk : k < 8)
    (hw : w.toNat = A % 2 ^ 64)
    (hA : A = Q * 256 ^ (k + 1) + mid * 256 ^ k + hi)
    (hhi : hi < 256 ^ k) :
    w.getLsbD (8 * k + 7) = decide ((mid / 128) % 2 = 1) := by
  rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat, nat_testBit_eq]
  apply congrArg (fun v => decide (v = 1))
  have hpow : 2 ^ (8 * k + 7) = 256 ^ k * 128 := pow2_8k_plus_7 k
  have hdiv_mod : (A % 2 ^ 64 / 2 ^ (8 * k + 7)) % 2 = (A / 2 ^ (8 * k + 7)) % 2 := by
    have h64 : 2 ^ 64 = 2 ^ (8 * k + 7) * (2 * 256 ^ (7 - k)) := by
      have h1 := pow256_dvd_2_64 hk
      rw [hpow]
      rw [Nat.pow_succ] at h1
      have h256 : 256 = 128 * 2 := by decide
      rw [h256] at h1
      calc 2 ^ 64 = 256 ^ k * (128 * 2) * 256 ^ (7 - k) := h1
        _ = 256 ^ k * 128 * (2 * 256 ^ (7 - k)) := by simp only [Nat.mul_assoc]
    have hq := Nat.div_add_mod A (2 ^ 64)
    have hsplit : A = 2 ^ (8 * k + 7) * (2 * (256 ^ (7 - k) * (A / 2 ^ 64))) + A % 2 ^ 64 := by
      calc A = 2 ^ 64 * (A / 2 ^ 64) + A % 2 ^ 64 := hq.symm
        _ = 2 ^ (8 * k + 7) * (2 * 256 ^ (7 - k)) * (A / 2 ^ 64) + A % 2 ^ 64 := by rw [h64]
        _ = 2 ^ (8 * k + 7) * (2 * (256 ^ (7 - k) * (A / 2 ^ 64))) + A % 2 ^ 64 := by
            simp only [Nat.mul_assoc]
    conv => rhs; rw [hsplit]
    rw [Nat.mul_add_div (Nat.two_pow_pos _), Nat.mul_add_mod]
  rw [hw, hdiv_mod, hA, hpow, ← Nat.div_div_eq_div_mul]
  have hdiv256 : (Q * 256 ^ (k + 1) + mid * 256 ^ k + hi) / 256 ^ k = 256 * Q + mid := by
    have hpos : 0 < 256 ^ k := Nat.pow_pos (by decide)
    have hrew : Q * 256 ^ (k + 1) + mid * 256 ^ k + hi =
        256 ^ k * (256 * Q + mid) + hi := by
      rw [Nat.pow_succ, Nat.mul_add, Nat.mul_comm (256 ^ k) mid]
      have hq : Q * (256 ^ k * 256) = 256 ^ k * (256 * Q) := by
        rw [Nat.mul_comm Q, Nat.mul_assoc, Nat.mul_comm 256 Q]
      rw [hq]
    rw [hrew, Nat.mul_add_div hpos, Nat.div_eq_of_lt hhi, Nat.add_zero]
  rw [hdiv256]
  have h256q : 256 * Q + mid = 128 * (2 * Q) + mid := by omega
  rw [h256q, Nat.mul_add_div (by decide), Nat.mul_add_mod]

private theorem getLsbD_word64_eight_bit7 (x0 x1 x2 x3 x4 x5 x6 x7 : BitVec 8)
    (hx0 : x0.getLsbD 7 = false) (hx1 : x1.getLsbD 7 = false)
    (hx2 : x2.getLsbD 7 = false) (hx3 : x3.getLsbD 7 = false)
    (hx4 : x4.getLsbD 7 = false) (hx5 : x5.getLsbD 7 = false)
    (hx6 : x6.getLsbD 7 = false) (hx7 : x7.getLsbD 7 = false)
    (k : Nat) (hk : k = 7 ∨ k = 15 ∨ k = 23 ∨ k = 31 ∨ k = 39 ∨ k = 47 ∨ k = 55 ∨ k = 63) :
    (Arm64.word64OfBytesLE [x0, x1, x2, x3, x4, x5, x6, x7] 0).getLsbD k = false := by
  dsimp only [Arm64.word64OfBytesLE, Arm64.word32OfBytesLE]
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [BitVec.getLsbD_append]; exact hx0
  · simp only [BitVec.getLsbD_append]; exact hx1
  · simp only [BitVec.getLsbD_append]; exact hx2
  · simp only [BitVec.getLsbD_append]; exact hx3
  · simp only [BitVec.getLsbD_append]; exact hx4
  · simp only [BitVec.getLsbD_append]; exact hx5
  · simp only [BitVec.getLsbD_append]; exact hx6
  · simp only [BitVec.getLsbD_append]; exact hx7

private theorem replicate_add {α : Type} (m n : Nat) (a : α) :
    List.replicate (m + n) a = List.replicate m a ++ List.replicate n a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

private theorem first_non_digit_split {xs : List Nat}
    (hnot : ¬ ∀ x ∈ xs, 48 ≤ x ∧ x ≤ 57) :
    ∃ (pref suff : List Nat) (b : Nat),
      xs = pref ++ b :: suff ∧
      (∀ x ∈ pref, 48 ≤ x ∧ x ≤ 57) ∧
      ¬(48 ≤ b ∧ b ≤ 57) := by
  induction xs with
  | nil => exact absurd (fun _ h => nomatch h) hnot
  | cons a rest ih =>
    by_cases ha : 48 ≤ a ∧ a ≤ 57
    · have hnot_rest : ¬ ∀ x ∈ rest, 48 ≤ x ∧ x ≤ 57 := by
        intro hall
        apply hnot
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hr
        · exact ha
        · exact hall x hr
      rcases ih hnot_rest with ⟨pref, suff, b, heq, hpref, hb⟩
      refine ⟨a :: pref, suff, b, by simp [heq], ?_, hb⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hp
      · exact ha
      · exact hpref x hp
    · exact ⟨[], rest, a, rfl, fun _ h => absurd h List.not_mem_nil, ha⟩

private theorem packL_rep8_70 : packL (List.replicate 8 70) = 5063812098665367110 := by
  decide

private theorem packL_rep8_207 : 1 + packL (List.replicate 8 207) = 14974415777481871312 := by
  decide

private theorem pow256_8_eq : (256 ^ 8 : Nat) = 2 ^ 64 := by decide

private theorem swar_decomp_46 (pref suff : List Nat) (b : Nat)
    (hlen : pref.length + 1 + suff.length = 8) :
    packL (pref ++ b :: suff) + 5063812098665367110 =
      (packL suff + packL (List.replicate suff.length 70)) * 256 ^ (pref.length + 1) +
        (b + 70) * 256 ^ pref.length + packL (pref.map (· + 70)) := by
  have hc : (5063812098665367110 : Nat) = packL (List.replicate 8 70) := packL_rep8_70.symm
  have hrep : List.replicate 8 70 =
      List.replicate pref.length 70 ++ 70 :: List.replicate suff.length 70 := by
    rw [show (8 : Nat) = pref.length + (1 + suff.length) by omega,
        replicate_add, replicate_add]; rfl
  rw [hc, hrep, packL_append, packL_append]
  simp only [List.length_replicate, packL]
  rw [Nat.pow_succ, ← packL_add_rep pref 70]
  generalize 256 ^ pref.length = P
  have h1 : P * (b + 256 * packL suff) + P * (70 + 256 * packL (List.replicate suff.length 70)) =
      (packL suff + packL (List.replicate suff.length 70)) * (P * 256) + (b + 70) * P := by
    rw [← Nat.mul_add]
    have hinner : (b + 256 * packL suff) + (70 + 256 * packL (List.replicate suff.length 70)) =
        256 * (packL suff + packL (List.replicate suff.length 70)) + (b + 70) := by omega
    rw [hinner, Nat.mul_add, Nat.mul_comm (b + 70) P, ← Nat.mul_assoc,
        Nat.mul_comm (P * 256)]
  omega

private theorem swar_decomp_cf (pref suff : List Nat) (b : Nat)
    (hlen : pref.length + 1 + suff.length = 8)
    (hpref : ∀ x ∈ pref, 48 ≤ x) :
    packL (pref ++ b :: suff) + 14974415777481871312 =
      (packL suff + packL (List.replicate suff.length 207)) * 256 ^ (pref.length + 1) +
        (b + 208) * 256 ^ pref.length + packL (pref.map (· - 48)) := by
  have hc : (14974415777481871312 : Nat) = 1 + packL (List.replicate 8 207) := packL_rep8_207.symm
  have hrep : List.replicate 8 207 =
      List.replicate pref.length 207 ++ 207 :: List.replicate suff.length 207 := by
    rw [show (8 : Nat) = pref.length + (1 + suff.length) by omega,
        replicate_add, replicate_add]; rfl
  rw [hc, hrep, packL_append, packL_append]
  simp only [List.length_replicate, packL]
  rw [Nat.pow_succ]
  have hcarry := packL_add_carry_207 hpref
  generalize 256 ^ pref.length = P at hcarry ⊢
  have h1 :
      (packL pref + P * (b + 256 * packL suff)) +
        (1 + (packL (List.replicate pref.length 207) +
          P * (207 + 256 * packL (List.replicate suff.length 207)))) =
      (packL pref + 1 + packL (List.replicate pref.length 207)) +
        P * ((b + 207) + 256 * (packL suff + packL (List.replicate suff.length 207))) := by
    have ha : P * (b + 256 * packL suff) + P * (207 + 256 * packL (List.replicate suff.length 207)) =
        P * ((b + 207) + 256 * (packL suff + packL (List.replicate suff.length 207))) := by
      rw [← Nat.mul_add]
      congr 1
      omega
    omega
  rw [h1, hcarry]
  have hmul : P * ((b + 207) + 256 * (packL suff + packL (List.replicate suff.length 207))) + P =
      (packL suff + packL (List.replicate suff.length 207)) * (P * 256) + (b + 208) * P := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (P * 256), Nat.mul_comm P (b + 207),
        show (b + 208) * P = (b + 207) * P + P by rw [Nat.succ_mul]]
    omega
  omega

/-- Shared 8-lane SWAR ASCII-digit test (`'0'..'9'` in all 8 bytes iff the SWAR mask is `0#64`),
    exported for reuse in `Extern.FloatFastLemire` (`parse_number`). -/
theorem swar8_all_digits_iff (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    let w := Arm64.word64OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0
    (((w + 0x4646464646464646#64) ||| (w + 0xcfcfcfcfcfcfcfd0#64)) &&&
      0x8080808080808080#64) = 0#64 ↔
      (isAsciiDigitB b0 = true ∧ isAsciiDigitB b1 = true ∧ isAsciiDigitB b2 = true ∧
       isAsciiDigitB b3 = true ∧ isAsciiDigitB b4 = true ∧ isAsciiDigitB b5 = true ∧
       isAsciiDigitB b6 = true ∧ isAsciiDigitB b7 = true) := by
  intro w
  have hw_pack : w.toNat =
      packL [b0.toNat, b1.toNat, b2.toNat, b3.toNat, b4.toNat, b5.toNat, b6.toNat, b7.toNat] := by
    simpa [packL] using word64OfBytesLE_eight_toNat b0 b1 b2 b3 b4 b5 b6 b7
  have hd_iff (b : BitVec 8) : isAsciiDigitB b = true ↔ (48 ≤ b.toNat ∧ b.toNat ≤ 57) := by
    simp [isAsciiDigitB]
  constructor
  · intro hzero
    apply Classical.byContradiction
    intro hnot
    simp only [hd_iff] at hnot
    let xs := [b0.toNat, b1.toNat, b2.toNat, b3.toNat, b4.toNat, b5.toNat, b6.toNat, b7.toNat]
    have hnot_all : ¬ ∀ x ∈ xs, 48 ≤ x ∧ x ≤ 57 := by
      intro hall
      apply hnot
      exact ⟨hall _ (by simp [xs]), hall _ (by simp [xs]), hall _ (by simp [xs]),
             hall _ (by simp [xs]), hall _ (by simp [xs]), hall _ (by simp [xs]),
             hall _ (by simp [xs]), hall _ (by simp [xs])⟩
    rcases first_non_digit_split hnot_all with ⟨pref, suff, b, hxs, hpref, hnd⟩
    have hlen : pref.length + 1 + suff.length = 8 := by
      have h1 := congrArg List.length hxs
      simp only [xs, List.length_cons, List.length_nil, List.length_append] at h1
      omega
    have hk : pref.length < 8 := by omega
    have hb_lt : b < 256 := by
      have hmem : b ∈ xs := by rw [hxs]; simp
      simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact BitVec.isLt _
    have hbit_zero :
        (w + 0x4646464646464646#64).getLsbD (8 * pref.length + 7) = false ∧
        (w + 0xcfcfcfcfcfcfcfd0#64).getLsbD (8 * pref.length + 7) = false := by
      have hz := congrArg (fun x : BitVec 64 => x.getLsbD (8 * pref.length + 7)) hzero
      have hm : (0x8080808080808080#64 : BitVec 64).getLsbD (8 * pref.length + 7) = true := by
        have hfin : ∀ j : Fin 8,
            (0x8080808080808080#64 : BitVec 64).getLsbD (8 * j.val + 7) = true := by decide
        exact hfin ⟨pref.length, hk⟩
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, hm, Bool.and_true,
        BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hz
      exact hz
    have hw46 : (w + 0x4646464646464646#64).toNat = (w.toNat + 5063812098665367110) % 2 ^ 64 := by
      rw [BitVec.toNat_add]; rfl
    have hwcf : (w + 0xcfcfcfcfcfcfcfd0#64).toNat = (w.toNat + 14974415777481871312) % 2 ^ 64 := by
      rw [BitVec.toNat_add]; rfl
    have hhi1 : packL (pref.map (· + 70)) < 256 ^ pref.length := by
      have h := packL_lt (xs := pref.map (· + 70)) (by
        intro y hy
        rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
        have := hpref x hx; omega)
      simpa using h
    have hhi2 : packL (pref.map (· - 48)) < 256 ^ pref.length := by
      have h := packL_lt (xs := pref.map (· - 48)) (by
        intro y hy
        rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
        have := hpref x hx; omega)
      simpa using h
    have g1 := getLsbD_byte_bit7_of_decomp (w + 0x4646464646464646#64)
      (w.toNat + 5063812098665367110)
      (packL suff + packL (List.replicate suff.length 70)) pref.length (b + 70)
      (packL (pref.map (· + 70))) hk hw46
      (by rw [hw_pack]; change packL xs + _ = _; rw [hxs]; exact swar_decomp_46 pref suff b hlen)
      hhi1
    have g2 := getLsbD_byte_bit7_of_decomp (w + 0xcfcfcfcfcfcfcfd0#64)
      (w.toNat + 14974415777481871312)
      (packL suff + packL (List.replicate suff.length 207)) pref.length (b + 208)
      (packL (pref.map (· - 48))) hk hwcf
      (by
        rw [hw_pack]; change packL xs + _ = _; rw [hxs]
        exact swar_decomp_cf pref suff b hlen (fun x hx => (hpref x hx).1))
      hhi2
    rcases non_digit_swar_bit hb_lt hnd with h | h
    · rw [hbit_zero.1, decide_eq_true h] at g1; cases g1
    · rw [hbit_zero.2, decide_eq_true h] at g2; cases g2
  · rintro ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩
    rw [hd_iff] at d0 d1 d2 d3 d4 d5 d6 d7
    have hu1 : w + 0x4646464646464646#64 =
        Arm64.word64OfBytesLE
          [b0 + 0x46#8, b1 + 0x46#8, b2 + 0x46#8, b3 + 0x46#8,
           b4 + 0x46#8, b5 + 0x46#8, b6 + 0x46#8, b7 + 0x46#8] 0 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, hw_pack, word64OfBytesLE_eight_toNat]
      have hc46 : (0x4646464646464646#64 : BitVec 64).toNat = packL (List.replicate 8 70) := by
        exact packL_rep8_70.symm
      let xs := [b0.toNat, b1.toNat, b2.toNat, b3.toNat, b4.toNat, b5.toNat, b6.toNat, b7.toNat]
      have hxs_len : xs.length = 8 := rfl
      have hrep70 : List.replicate 8 70 = List.replicate xs.length 70 := by rw [hxs_len]
      rw [hc46]
      change (packL xs + packL (List.replicate 8 70)) % 2 ^ 64 = _
      rw [hrep70, packL_add_rep]
      have hlt : packL (xs.map (· + 70)) < 2 ^ 64 := by
        have h := packL_lt (xs := xs.map (· + 70)) (by
          simp only [xs, List.map, List.mem_cons, List.not_mem_nil, or_false]
          rintro y (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> omega)
        rw [List.length_map, hxs_len, pow256_8_eq] at h
        exact h
      rw [Nat.mod_eq_of_lt hlt]
      have hbyte (b : BitVec 8) (hb : 48 ≤ b.toNat ∧ b.toNat ≤ 57) :
          (b + 0x46#8).toNat = b.toNat + 70 := by
        rw [BitVec.toNat_add]; change (b.toNat + 70) % 256 = b.toNat + 70; omega
      simp only [xs, List.map, packL, Nat.mul_zero, Nat.add_zero,
        hbyte b0 d0, hbyte b1 d1, hbyte b2 d2, hbyte b3 d3,
        hbyte b4 d4, hbyte b5 d5, hbyte b6 d6, hbyte b7 d7]
    have hu2 : w + 0xcfcfcfcfcfcfcfd0#64 =
        Arm64.word64OfBytesLE
          [b0 - 0x30#8, b1 - 0x30#8, b2 - 0x30#8, b3 - 0x30#8,
           b4 - 0x30#8, b5 - 0x30#8, b6 - 0x30#8, b7 - 0x30#8] 0 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, hw_pack, word64OfBytesLE_eight_toNat]
      have hccf : (0xcfcfcfcfcfcfcfd0#64 : BitVec 64).toNat = 1 + packL (List.replicate 8 207) :=
        packL_rep8_207.symm
      let xs := [b0.toNat, b1.toNat, b2.toNat, b3.toNat, b4.toNat, b5.toNat, b6.toNat, b7.toNat]
      have hxs_len : xs.length = 8 := rfl
      have hrep207 : List.replicate 8 207 = List.replicate xs.length 207 := by rw [hxs_len]
      rw [hccf, ← Nat.add_assoc]
      change (packL xs + 1 + packL (List.replicate 8 207)) % 2 ^ 64 = _
      rw [hrep207]
      have hcarry := packL_add_carry_207 (xs := xs) (by
        simp only [xs, List.mem_cons, List.not_mem_nil, or_false]
        rintro y (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> omega)
      rw [hcarry, hxs_len, pow256_8_eq, Nat.add_mod_right]
      have hlt : packL (xs.map (· - 48)) < 2 ^ 64 := by
        have h := packL_lt (xs := xs.map (· - 48)) (by
          simp only [xs, List.map, List.mem_cons, List.not_mem_nil, or_false]
          rintro y (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> omega)
        rw [List.length_map, hxs_len, pow256_8_eq] at h
        exact h
      rw [Nat.mod_eq_of_lt hlt]
      have hbyte (b : BitVec 8) (hb : 48 ≤ b.toNat ∧ b.toNat ≤ 57) :
          (b - 0x30#8).toNat = b.toNat - 48 := by
        rw [BitVec.toNat_sub]; change (256 - 48 + b.toNat) % 256 = b.toNat - 48; omega
      simp only [xs, List.map, packL, Nat.mul_zero, Nat.add_zero,
        hbyte b0 d0, hbyte b1 d1, hbyte b2 d2, hbyte b3 d3,
        hbyte b4 d4, hbyte b5 d5, hbyte b6 d6, hbyte b7 d7]
    have hb7_false {x : BitVec 8} (hx : x.toNat < 128) : x.getLsbD 7 = false := by
      rw [BitVec.getLsbD_eq_getElem (by decide), BitVec.getElem_eq_testBit_toNat]
      exact Nat.testBit_lt_two_pow hx
    have hlt1 (b : BitVec 8) (hb : 48 ≤ b.toNat ∧ b.toNat ≤ 57) : (b + 0x46#8).toNat < 128 := by
      rw [BitVec.toNat_add]; change (b.toNat + 70) % 256 < 128; omega
    have hlt2 (b : BitVec 8) (hb : 48 ≤ b.toNat ∧ b.toNat ≤ 57) : (b - 0x30#8).toNat < 128 := by
      rw [BitVec.toNat_sub]; change (256 - 48 + b.toNat) % 256 < 128; omega
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases hm : (0x8080808080808080#64 : BitVec 64).getLsbD i = true
    · have hi_form : i = 7 ∨ i = 15 ∨ i = 23 ∨ i = 31 ∨ i = 39 ∨ i = 47 ∨ i = 55 ∨ i = 63 := by
        have hfin : ∀ k : Fin 64, (0x8080808080808080#64 : BitVec 64).getLsbD k.val = true →
            k.val = 7 ∨ k.val = 15 ∨ k.val = 23 ∨ k.val = 31 ∨
            k.val = 39 ∨ k.val = 47 ∨ k.val = 55 ∨ k.val = 63 := by decide
        exact hfin ⟨i, hi⟩ hm
      rw [BitVec.getLsbD_and, BitVec.getLsbD_or, hm, Bool.and_true, BitVec.getLsbD_zero,
          hu1, hu2,
          getLsbD_word64_eight_bit7 _ _ _ _ _ _ _ _
            (hb7_false (hlt1 b0 d0)) (hb7_false (hlt1 b1 d1))
            (hb7_false (hlt1 b2 d2)) (hb7_false (hlt1 b3 d3))
            (hb7_false (hlt1 b4 d4)) (hb7_false (hlt1 b5 d5))
            (hb7_false (hlt1 b6 d6)) (hb7_false (hlt1 b7 d7)) i hi_form,
          getLsbD_word64_eight_bit7 _ _ _ _ _ _ _ _
            (hb7_false (hlt2 b0 d0)) (hb7_false (hlt2 b1 d1))
            (hb7_false (hlt2 b2 d2)) (hb7_false (hlt2 b3 d3))
            (hb7_false (hlt2 b4 d4)) (hb7_false (hlt2 b5 d5))
            (hb7_false (hlt2 b6 d6)) (hb7_false (hlt2 b7 d7)) i hi_form]
      rfl
    · have hmF : (0x8080808080808080#64 : BitVec 64).getLsbD i = false :=
        Bool.eq_false_iff.mpr hm
      simp [BitVec.getLsbD_and, hmF]

/-- When all 8 bytes are ASCII digits, `leBytes64 (w + 0xcfcfcfcfcfcfcfd0#64)` unpacks to the 8
    digit values `0..9`. -/
theorem swar8_sub30_leBytes64 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8)
    (d0 : isAsciiDigitB b0 = true) (d1 : isAsciiDigitB b1 = true)
    (d2 : isAsciiDigitB b2 = true) (d3 : isAsciiDigitB b3 = true)
    (d4 : isAsciiDigitB b4 = true) (d5 : isAsciiDigitB b5 = true)
    (d6 : isAsciiDigitB b6 = true) (d7 : isAsciiDigitB b7 = true) :
    Arm64.leBytes64
      (Arm64.word64OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0 + 0xcfcfcfcfcfcfcfd0#64) =
      [b0, b1, b2, b3, b4, b5, b6, b7].map (fun (b : BitVec 8) => BitVec.ofNat 8 (b.toNat - 0x30)) := by
  simp only [isAsciiDigitB, Bool.and_eq_true, decide_eq_true_eq] at d0 d1 d2 d3 d4 d5 d6 d7
  have hu2 :
      Arm64.word64OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0 + 0xcfcfcfcfcfcfcfd0#64 =
        Arm64.word64OfBytesLE
          [BitVec.ofNat 8 (b0.toNat - 0x30), BitVec.ofNat 8 (b1.toNat - 0x30),
           BitVec.ofNat 8 (b2.toNat - 0x30), BitVec.ofNat 8 (b3.toNat - 0x30),
           BitVec.ofNat 8 (b4.toNat - 0x30), BitVec.ofNat 8 (b5.toNat - 0x30),
           BitVec.ofNat 8 (b6.toNat - 0x30), BitVec.ofNat 8 (b7.toNat - 0x30)] 0 := by
    apply BitVec.eq_of_toNat_eq
    have hw_pack : (Arm64.word64OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0).toNat =
        packL [b0.toNat, b1.toNat, b2.toNat, b3.toNat, b4.toNat, b5.toNat, b6.toNat, b7.toNat] := by
      rw [word64OfBytesLE_eight_toNat]; simp only [packL, Nat.mul_zero, Nat.add_zero]
    rw [BitVec.toNat_add, hw_pack, word64OfBytesLE_eight_toNat]
    have hccf : (0xcfcfcfcfcfcfcfd0#64 : BitVec 64).toNat = 1 + packL (List.replicate 8 207) :=
      packL_rep8_207.symm
    let xs := [b0.toNat, b1.toNat, b2.toNat, b3.toNat, b4.toNat, b5.toNat, b6.toNat, b7.toNat]
    have hxs_len : xs.length = 8 := rfl
    have hrep207 : List.replicate 8 207 = List.replicate xs.length 207 := by rw [hxs_len]
    rw [hccf, ← Nat.add_assoc]
    change (packL xs + 1 + packL (List.replicate 8 207)) % 2 ^ 64 = _
    rw [hrep207]
    have hcarry := packL_add_carry_207 (xs := xs) (by
      simp only [xs, List.mem_cons, List.not_mem_nil, or_false]
      rintro y (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> omega)
    rw [hcarry, hxs_len, pow256_8_eq, Nat.add_mod_right]
    have hlt : packL (xs.map (· - 48)) < 2 ^ 64 := by
      have h := packL_lt (xs := xs.map (· - 48)) (by
        simp only [xs, List.map, List.mem_cons, List.not_mem_nil, or_false]
        rintro y (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> omega)
      rw [List.length_map, hxs_len, pow256_8_eq] at h
      exact h
    rw [Nat.mod_eq_of_lt hlt]
    have hbyte (b : BitVec 8) (hb : 48 ≤ b.toNat ∧ b.toNat ≤ 57) :
        (BitVec.ofNat 8 (b.toNat - 0x30)).toNat = b.toNat - 48 := by
      rw [BitVec.toNat_ofNat]; omega
    simp only [xs, List.map, packL, Nat.mul_zero, Nat.add_zero,
      hbyte b0 d0, hbyte b1 d1, hbyte b2 d2, hbyte b3 d3,
      hbyte b4 d4, hbyte b5 d5, hbyte b6 d6, hbyte b7 d7]
  rw [hu2, leBytes64_word64OfBytesLE_eight]
  rfl

private theorem div_mod2_low8 {a b r i : Nat} (hi : i < 8) (_hr : r < 256) :
    ((256 * a + r) / 2 ^ i) % 2 = ((256 * b + r) / 2 ^ i) % 2 := by
  have hp : 256 = 2 ^ i * 2 ^ (8 - i) := by
    rw [← Nat.pow_add, show i + (8 - i) = 8 by omega]
  have heven : 2 ∣ 2 ^ (8 - i) := by
    rw [show 8 - i = (7 - i) + 1 by omega, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
  rcases heven with ⟨q, hq⟩
  have hfn (k : Nat) : ((256 * k + r) / 2 ^ i) % 2 = (r / 2 ^ i) % 2 := by
    have h1 : 256 * k + r = 2 ^ i * (2 * (q * k)) + r := by
      rw [hp, hq]; simp only [Nat.mul_assoc, Nat.mul_left_comm]
    rw [h1, Nat.mul_add_div (Nat.two_pow_pos i), Nat.mul_add_mod]
  rw [hfn a, hfn b]

private theorem hand_mask_ff000000ff (x : BitVec 64) :
    (x &&& 0xff000000ff#64).toNat =
      (x.toNat % 256) + ((x.toNat / 2 ^ 32) % 256) * 2 ^ 32 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [BitVec.toNat_and, Nat.testBit_and]
  have hbit_mask : (0xff000000ff#64 : BitVec 64).toNat.testBit i =
      (0xff000000ff#64 : BitVec 64).getLsbD i := by
    by_cases hi64 : i < 64
    · rw [BitVec.getLsbD_eq_getElem hi64, BitVec.getElem_eq_testBit_toNat]
    · simp only [BitVec.getLsbD]
  rw [hbit_mask]
  by_cases hi8 : i < 8
  · have hm : (0xff000000ff#64 : BitVec 64).getLsbD i = true := by
      have hfin : ∀ k : Fin 8, (0xff000000ff#64 : BitVec 64).getLsbD k.val = true := by decide
      exact hfin ⟨i, hi8⟩
    rw [hm, Bool.and_true, nat_testBit_eq, nat_testBit_eq]
    apply congrArg (fun v => decide (v = 1))
    have hx_div := (Nat.div_add_mod x.toNat 256).symm
    have hrew : (x.toNat % 256) + ((x.toNat / 2 ^ 32) % 256) * 2 ^ 32 =
        256 * (((x.toNat / 2 ^ 32) % 256) * 2 ^ 24) + (x.toNat % 256) := by
      have h32 : (2 ^ 32 : Nat) = 256 * 2 ^ 24 := by decide
      rw [h32]; omega
    rw [hrew]; conv => lhs; rw [hx_div]
    exact div_mod2_low8 hi8 (Nat.mod_lt _ (by decide))
  · by_cases hi32 : i < 32
    · have hm : (0xff000000ff#64 : BitVec 64).getLsbD i = false := by
        have hfin : ∀ k : Fin 32, ¬(k.val < 8) →
            (0xff000000ff#64 : BitVec 64).getLsbD k.val = false := by decide
        exact hfin ⟨i, hi32⟩ hi8
      rw [hm, Bool.and_false, nat_testBit_eq]
      have hp : 2 ^ 32 = 2 ^ i * 2 ^ (32 - i) := by
        rw [← Nat.pow_add, show i + (32 - i) = 32 by omega]
      have hlt : x.toNat % 256 < 2 ^ i :=
        @Nat.lt_of_lt_of_le (x.toNat % 256) (2 ^ 8) (2 ^ i) (Nat.mod_lt _ (show 0 < 2 ^ 8 by decide))
          (Nat.pow_le_pow_right (show 0 < 2 by decide) (by omega))
      have hdiv : ((x.toNat % 256) + ((x.toNat / 2 ^ 32) % 256) * 2 ^ 32) / 2 ^ i =
          ((x.toNat / 2 ^ 32) % 256) * 2 ^ (32 - i) := by
        rw [hp, ← Nat.mul_assoc, Nat.mul_comm _ (2 ^ i), Nat.mul_assoc,
            Nat.add_comm, Nat.mul_add_div (Nat.two_pow_pos i), Nat.div_eq_of_lt hlt, Nat.add_zero]
      have heven : 2 ∣ 2 ^ (32 - i) := by
        rw [show 32 - i = (31 - i) + 1 by omega, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
      rcases heven with ⟨q, hq⟩
      rw [hdiv, hq, ← Nat.mul_assoc, Nat.mul_right_comm _ 2 q, Nat.mul_mod_left]
      simp
    · by_cases hi40 : i < 40
      · have hm : (0xff000000ff#64 : BitVec 64).getLsbD i = true := by
          have hfin : ∀ k : Fin 40, ¬(k.val < 32) →
              (0xff000000ff#64 : BitVec 64).getLsbD k.val = true := by decide
          exact hfin ⟨i, hi40⟩ hi32
        rw [hm, Bool.and_true, nat_testBit_eq, nat_testBit_eq]
        have hp : 2 ^ i = 2 ^ 32 * 2 ^ (i - 32) := by
          rw [← Nat.pow_add, show 32 + (i - 32) = i by omega]
        rw [hp, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
        let q4 := x.toNat / 2 ^ 32
        have hd2 : ((x.toNat % 256) + (q4 % 256) * 2 ^ 32) / 2 ^ 32 = q4 % 256 := by
          have hr0 : x.toNat % 256 < 2 ^ 32 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
          rw [Nat.add_comm, Nat.mul_comm (q4 % 256), Nat.mul_add_div (by decide),
              Nat.div_eq_of_lt hr0, Nat.add_zero]
        apply congrArg (fun v => decide (v = 1))
        change (q4 / 2 ^ (i - 32)) % 2 = (((x.toNat % 256) + (q4 % 256) * 2 ^ 32) / 2 ^ 32 / 2 ^ (i - 32)) % 2
        rw [hd2]
        have hq4_div := (Nat.div_add_mod q4 256).symm
        have hzero : q4 % 256 = 256 * 0 + q4 % 256 := by omega
        conv => lhs; rw [hq4_div]
        conv => rhs; rw [hzero]
        exact div_mod2_low8 (by omega) (Nat.mod_lt _ (by decide))
      · have hm : (0xff000000ff#64 : BitVec 64).getLsbD i = false := by
          by_cases hi64 : i < 64
          · have hfin : ∀ k : Fin 64, ¬(k.val < 40) →
                (0xff000000ff#64 : BitVec 64).getLsbD k.val = false := by decide
            exact hfin ⟨i, hi64⟩ hi40
          · simp only [BitVec.getLsbD]
            exact Nat.testBit_lt_two_pow (@Nat.lt_of_lt_of_le _ (2 ^ 64) (2 ^ i) (BitVec.isLt _)
              (Nat.pow_le_pow_right (show 0 < 2 by decide) (by omega)))
        rw [hm, Bool.and_false]
        symm
        apply Nat.testBit_lt_two_pow
        have hlt40 : (x.toNat % 256) + ((x.toNat / 2 ^ 32) % 256) * 2 ^ 32 < 2 ^ 40 := by
          have h1 : x.toNat % 256 < 256 := Nat.mod_lt _ (by decide)
          have h2 : (x.toNat / 2 ^ 32) % 256 < 256 := Nat.mod_lt _ (by decide)
          omega
        exact Nat.lt_of_lt_of_le hlt40
          (Nat.pow_le_pow_right (show 0 < 2 by decide) (by omega : 40 ≤ i))

private theorem pack8_mul10_add_shift_step (a b c : Nat) :
    (a + 256 * (b + 256 * c)) * 10 + (b + 256 * c) =
      (10 * a + b) + 256 * ((b + 256 * c) * 10 + c) := by
  omega

private theorem pack8_split_hi32 (c0 c1 c2 c3 c4 c5 c6 c7 : Nat) :
    c0 + 256 * (c1 + 256 * (c2 + 256 * (c3 + 256 * (c4 + 256 * (c5 + 256 * (c6 + 256 * c7)))))) =
      4294967296 * (c4 + 256 * (c5 + 256 * (c6 + 256 * c7))) +
        (c0 + 256 * (c1 + 256 * (c2 + 256 * c3))) := by
  generalize c4 + 256 * (c5 + 256 * (c6 + 256 * c7)) = hi
  omega

private theorem pack8_split_hi16 (c0 c1 hi : Nat) :
    c0 + 256 * (c1 + 256 * hi) = 65536 * hi + (c0 + 256 * c1) := by
  omega

private theorem mul_lo32_hi32_magic (a b m : Nat) :
    (a + b * 2 ^ 32) * (m * 2 ^ 32 + 1) =
      2 ^ 64 * (m * b) + (a + (m * a + b) * 2 ^ 32) := by
  have h64 : (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 := by decide
  rw [h64]
  generalize (2 ^ 32 : Nat) = B
  calc (a + b * B) * (m * B + 1)
      = a * (m * B) + b * B * (m * B) + (a * 1 + b * B * 1) := by
          simp only [Nat.mul_add, Nat.add_mul]
    _ = B * B * (m * b) + (a + (m * a + b) * B) := by
          simp only [Nat.mul_one, Nat.add_mul]
          have h1 : b * B * (m * B) = B * B * (m * b) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm B, ← Nat.mul_assoc, Nat.mul_comm b m,
                Nat.mul_comm (m * b), ← Nat.mul_assoc]
          have h2 : a * (m * B) = m * a * B := by
            rw [← Nat.mul_assoc, Nat.mul_comm a m]
          rw [h1, h2]
          omega

private theorem mul_lo32_hi32_magic100 (a b : Nat) :
    (a + b * 2 ^ 32) * (1000000 * 2 ^ 32 + 100) =
      2 ^ 64 * (1000000 * b) + (100 * a + (1000000 * a + 100 * b) * 2 ^ 32) := by
  have hf : (1000000 * 2 ^ 32 + 100 : Nat) = (10000 * 2 ^ 32 + 1) * 100 := by decide
  rw [hf, ← Nat.mul_assoc, mul_lo32_hi32_magic a b 10000, Nat.add_mul, Nat.add_mul, Nat.mul_assoc]
  have h1 : 10000 * b * 100 = 1000000 * b := by omega
  have h2 : a * 100 = 100 * a := by omega
  have h3 : (10000 * a + b) * 2 ^ 32 * 100 = (1000000 * a + 100 * b) * 2 ^ 32 := by
    rw [Nat.mul_right_comm, Nat.add_mul]
    have h4 : 10000 * a * 100 = 1000000 * a := by omega
    have h5 : b * 100 = 100 * b := by omega
    rw [h4, h5]
  rw [h1, h2, h3]

private theorem add_mul_2pow32_lt_2pow64 {lo hi : Nat} (hlo : lo < 2 ^ 32) (hhi : hi < 2 ^ 32) :
    lo + hi * 2 ^ 32 < 2 ^ 64 := by
  have h1 : hi + 1 ≤ 2 ^ 32 := hhi
  have h2 : (hi + 1) * 2 ^ 32 ≤ 2 ^ 32 * 2 ^ 32 := Nat.mul_le_mul_right _ h1
  have h3 : 2 ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
  rw [Nat.add_mul, Nat.one_mul, h3] at h2
  have h4 : lo + hi * 2 ^ 32 < 2 ^ 32 + hi * 2 ^ 32 := Nat.add_lt_add_right hlo _
  rw [Nat.add_comm (hi * 2 ^ 32)] at h2
  exact Nat.lt_of_lt_of_le h4 h2

/-- Shared 8-digit SWAR base-10 value evaluation used by `parse_number`. -/
theorem swar8_pack_val (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8)
    (d0 : isAsciiDigitB b0 = true) (d1 : isAsciiDigitB b1 = true)
    (d2 : isAsciiDigitB b2 = true) (d3 : isAsciiDigitB b3 = true)
    (d4 : isAsciiDigitB b4 = true) (d5 : isAsciiDigitB b5 = true)
    (d6 : isAsciiDigitB b6 = true) (d7 : isAsciiDigitB b7 = true) :
    let u := Arm64.word64OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0 + 0xcfcfcfcfcfcfcfd0#64
    let p1 := (u * 10#64) + (u >>> 8)
    let p2 := (((p1 >>> 16) &&& 0xff000000ff#64) * 0x0000271000000001#64) +
              ((p1 &&& 0xff000000ff#64) * 0x000f424000000064#64)
    (p2 >>> 32) =
      BitVec.ofNat 64
        (decDigitsVal ([b0, b1, b2, b3, b4, b5, b6, b7].map fun b => b.toNat - 0x30)) := by
  intro u p1 p2
  have hu_def : u = Arm64.word64OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0 + 0xcfcfcfcfcfcfcfd0#64 := rfl
  clear_value u
  have hp1_eq : p1 = (u * 10#64) + (u >>> 8) := rfl
  clear_value p1
  have hp2_eq : p2 = (((p1 >>> 16) &&& 0xff000000ff#64) * 0x0000271000000001#64) +
      ((p1 &&& 0xff000000ff#64) * 0x000f424000000064#64) := rfl
  clear_value p2
  simp only [isAsciiDigitB, Bool.and_eq_true, decide_eq_true_eq] at d0 d1 d2 d3 d4 d5 d6 d7
  let n0 := b0.toNat - 48; let n1 := b1.toNat - 48; let n2 := b2.toNat - 48; let n3 := b3.toNat - 48
  let n4 := b4.toNat - 48; let n5 := b5.toNat - 48; let n6 := b6.toNat - 48; let n7 := b7.toNat - 48
  have hn0 : n0 < 10 := by omega
  have hn1 : n1 < 10 := by omega
  have hn2 : n2 < 10 := by omega
  have hn3 : n3 < 10 := by omega
  have hn4 : n4 < 10 := by omega
  have hn5 : n5 < 10 := by omega
  have hn6 : n6 < 10 := by omega
  have hn7 : n7 < 10 := by omega
  let ut := n1 + 256 * (n2 + 256 * (n3 + 256 * (n4 + 256 * (n5 + 256 * (n6 + 256 * n7)))))
  have hut_lt : ut < 256 ^ 7 := by
    have h := packL_lt (xs := [n1, n2, n3, n4, n5, n6, n7]) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro y (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> omega)
    simpa only [packL, Nat.mul_zero, Nat.add_zero, List.length_cons, List.length_nil] using h
  have hw_sub :
      (Arm64.word64OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0).toNat + 14974415777481871312 =
        2 ^ 64 * 1 + (n0 + 256 * ut) := by
    have hw_pack : (Arm64.word64OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0).toNat =
        packL [b0.toNat, b1.toNat, b2.toNat, b3.toNat, b4.toNat, b5.toNat, b6.toNat, b7.toNat] := by
      rw [word64OfBytesLE_eight_toNat]; simp only [packL, Nat.mul_zero, Nat.add_zero]
    let xs := [b0.toNat, b1.toNat, b2.toNat, b3.toNat, b4.toNat, b5.toNat, b6.toNat, b7.toNat]
    have hxs_len : xs.length = 8 := rfl
    have hrep207 : List.replicate 8 207 = List.replicate xs.length 207 := by rw [hxs_len]
    rw [hw_pack, ← packL_rep8_207, ← Nat.add_assoc]
    change packL xs + 1 + packL (List.replicate 8 207) = _
    rw [hrep207]
    have hcarry := packL_add_carry_207 (xs := xs) (by
      simp only [xs, List.mem_cons, List.not_mem_nil, or_false]
      rintro y (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> omega)
    rw [hcarry, hxs_len, pow256_8_eq, Nat.add_comm, Nat.mul_one]
    congr 1
  let c0 := 10 * n0 + n1
  let c1 := 10 * n1 + n2
  let c2 := 10 * n2 + n3
  let c3 := 10 * n3 + n4
  let c4 := 10 * n4 + n5
  let c5 := 10 * n5 + n6
  let c6 := 10 * n6 + n7
  let c7 := n7 * 10
  have hc_lt : c0 < 100 ∧ c1 < 100 ∧ c2 < 100 ∧ c3 < 100 ∧ c4 < 100 ∧ c5 < 100 ∧ c6 < 100 ∧ c7 < 100 := by
    dsimp only [c0, c1, c2, c3, c4, c5, c6, c7]; omega
  have hut_lin : (n0 + 256 * ut) * 10 + ut =
      c0 + 256 * (c1 + 256 * (c2 + 256 * (c3 + 256 * (c4 + 256 * (c5 + 256 * (c6 + 256 * c7)))))) := by
    dsimp only [ut, c0, c1, c2, c3, c4, c5, c6, c7]
    rw [pack8_mul10_add_shift_step, pack8_mul10_add_shift_step, pack8_mul10_add_shift_step,
        pack8_mul10_add_shift_step, pack8_mul10_add_shift_step, pack8_mul10_add_shift_step]
    have hlast : (n6 + 256 * n7) * 10 + n7 = (10 * n6 + n7) + 256 * (n7 * 10) := by omega
    rw [hlast]
  have hdec_eq :
      decDigitsVal ([b0, b1, b2, b3, b4, b5, b6, b7].map fun b => b.toNat - 0x30) =
        1000000 * c0 + 10000 * c2 + 100 * c4 + c6 := by
    simp only [List.map, decDigitsVal, List.foldl]
    change (((((((0 * 10 + n0) * 10 + n1) * 10 + n2) * 10 + n3) * 10 + n4) * 10 + n5) * 10 + n6) * 10 + n7 =
      1000000 * (10 * n0 + n1) + 10000 * (10 * n2 + n3) + 100 * (10 * n4 + n5) + (10 * n6 + n7)
    clear p2 hp2_eq hp1_eq hu_def hw_sub hut_lin hut_lt p1 u ut c0 c1 c2 c3 c4 c5 c6 c7 hc_lt d0 d1 d2 d3 d4 d5 d6 d7
    omega
  clear_value n0 n1 n2 n3 n4 n5 n6 n7 ut c0 c1 c2 c3 c4 c5 c6 c7
  have hu_lt : n0 + 256 * ut < 2 ^ 64 := by
    have h1 : n0 + 256 * ut < 256 * (ut + 1) := by
      clear hp1_eq hp2_eq hu_def hw_sub hut_lin hdec_eq hc_lt; omega
    have h2 : 256 * (ut + 1) ≤ 256 * 256 ^ 7 := Nat.mul_le_mul_left 256 hut_lt
    exact Nat.lt_of_lt_of_le h1 (Nat.le_trans h2 (by decide))
  have hu : u.toNat = n0 + 256 * ut := by
    rw [hu_def, BitVec.toNat_add]
    have hccf : (0xcfcfcfcfcfcfcfd0#64 : BitVec 64).toNat = 14974415777481871312 := rfl
    rw [hccf, hw_sub, Nat.mul_add_mod, Nat.mod_eq_of_lt hu_lt]
  clear hu_def hw_sub
  have hudiv : u.toNat / 256 = ut := by
    rw [hu, Nat.add_comm, Nat.mul_add_div (by decide), Nat.div_eq_of_lt (Nat.lt_trans hn0 (by decide)), Nat.add_zero]
  have hp1_lt_2_64 : (n0 + 256 * ut) * 10 + ut < 2 ^ 64 := by
    rw [hut_lin]
    have h := packL_lt (xs := [c0, c1, c2, c3, c4, c5, c6, c7]) (by
      rcases hc_lt with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro y (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        exact Nat.lt_trans (by assumption) (by decide))
    rw [show ([c0, c1, c2, c3, c4, c5, c6, c7]).length = 8 from rfl, pow256_8_eq] at h
    simpa only [packL, Nat.mul_zero, Nat.add_zero] using h
  have hp1 : p1.toNat =
      c0 + 256 * (c1 + 256 * (c2 + 256 * (c3 + 256 * (c4 + 256 * (c5 + 256 * (c6 + 256 * c7)))))) := by
    rw [hp1_eq, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    change ((u.toNat * 10) % 2 ^ 64 + u.toNat / 256) % 2 ^ 64 = _
    rw [hudiv, hu]
    have hlt1 : (n0 + 256 * ut) * 10 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hp1_lt_2_64
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hp1_lt_2_64, hut_lin]
  clear hp1_eq hu hudiv hut_lin hut_lt hu_lt hp1_lt_2_64 d0 d1 d2 d3 d4 d5 d6 d7 u ut hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 n0 n1 n2 n3 n4 n5 n6 n7
  rcases hc_lt with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩
  have hlt4 {a0 a1 a2 a3 : Nat} (h0 : a0 < 100) (h1 : a1 < 100) (h2 : a2 < 100) (h3 : a3 < 100) :
      a0 + 256 * (a1 + 256 * (a2 + 256 * a3)) < 4294967296 := by omega
  have hp1_m0 : p1.toNat % 256 = c0 := by
    rw [hp1, Nat.add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.lt_trans hc0 (by decide))]
  have hp1_d32 : p1.toNat / 2 ^ 32 = c4 + 256 * (c5 + 256 * (c6 + 256 * c7)) := by
    have heq := hp1.trans (pack8_split_hi32 c0 c1 c2 c3 c4 c5 c6 c7)
    change p1.toNat / 4294967296 = _
    rw [heq, Nat.mul_add_div (by decide), Nat.div_eq_of_lt (hlt4 hc0 hc1 hc2 hc3), Nat.add_zero]
  have hp1_m4 : (p1.toNat / 2 ^ 32) % 256 = c4 := by
    rw [hp1_d32, Nat.add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.lt_trans hc4 (by decide))]
  have hp1_s16 : (p1 >>> 16).toNat =
      c2 + 256 * (c3 + 256 * (c4 + 256 * (c5 + 256 * (c6 + 256 * c7)))) := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have heq := hp1.trans (pack8_split_hi16 c0 c1 _)
    change p1.toNat / 65536 = _
    have hlt2 : c0 + 256 * c1 < 65536 := by clear hp1 hp1_d32 hp1_m0 hp1_m4; omega
    rw [heq, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hlt2, Nat.add_zero]
  have hs16_m0 : (p1 >>> 16).toNat % 256 = c2 := by
    rw [hp1_s16, Nat.add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.lt_trans hc2 (by decide))]
  have hs16_d32 : (p1 >>> 16).toNat / 2 ^ 32 = c6 + 256 * c7 := by
    have heq : (p1 >>> 16).toNat =
        4294967296 * (c6 + 256 * c7) + (c2 + 256 * (c3 + 256 * (c4 + 256 * c5))) := by
      rw [hp1_s16]; generalize c6 + 256 * c7 = hi; clear hp1 hp1_s16 hp1_d32 hp1_m0 hp1_m4 hs16_m0; omega
    change (p1 >>> 16).toNat / 4294967296 = _
    rw [heq, Nat.mul_add_div (by decide), Nat.div_eq_of_lt (hlt4 hc2 hc3 hc4 hc5), Nat.add_zero]
  have hs16_m4 : ((p1 >>> 16).toNat / 2 ^ 32) % 256 = c6 := by
    rw [hs16_d32, Nat.add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.lt_trans hc6 (by decide))]
  clear hp1 hp1_d32 hp1_s16 hs16_d32
  have hmul1 : (((p1 >>> 16) &&& 0xff000000ff#64) * 0x0000271000000001#64).toNat =
      c2 + (10000 * c2 + c6) * 2 ^ 32 := by
    rw [BitVec.toNat_mul, hand_mask_ff000000ff, hs16_m0, hs16_m4]
    have hc_eq : (0x0000271000000001#64 : BitVec 64).toNat = 10000 * 2 ^ 32 + 1 := rfl
    rw [hc_eq, mul_lo32_hi32_magic c2 c6 10000, Nat.mul_add_mod]
    have hrem : c2 + (10000 * c2 + c6) * 2 ^ 32 < 2 ^ 64 :=
      add_mul_2pow32_lt_2pow64 (by omega) (by omega)
    rw [Nat.mod_eq_of_lt hrem]
  have hmul2 : ((p1 &&& 0xff000000ff#64) * 0x000f424000000064#64).toNat =
      100 * c0 + (1000000 * c0 + 100 * c4) * 2 ^ 32 := by
    rw [BitVec.toNat_mul, hand_mask_ff000000ff, hp1_m0, hp1_m4]
    have hc_eq : (0x000f424000000064#64 : BitVec 64).toNat = 1000000 * 2 ^ 32 + 100 := rfl
    rw [hc_eq, mul_lo32_hi32_magic100 c0 c4, Nat.mul_add_mod]
    have hrem : 100 * c0 + (1000000 * c0 + 100 * c4) * 2 ^ 32 < 2 ^ 64 :=
      add_mul_2pow32_lt_2pow64 (by omega) (by omega)
    rw [Nat.mod_eq_of_lt hrem]
  apply BitVec.eq_of_toNat_eq
  rw [hp2_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add, hmul1, hmul2,
      hdec_eq, BitVec.toNat_ofNat]
  clear hdec_eq hp2_eq hmul1 hmul2 hs16_m4 hs16_m0 hp1_m4 hp1_m0 p2 p1
  have heq :
      (c2 + (10000 * c2 + c6) * 2 ^ 32) + (100 * c0 + (1000000 * c0 + 100 * c4) * 2 ^ 32) =
        (c2 + 100 * c0) + (1000000 * c0 + 10000 * c2 + 100 * c4 + c6) * 2 ^ 32 := by
    rw [← Nat.add_assoc]
    have hstep :
        (c2 + (10000 * c2 + c6) * 2 ^ 32) + 100 * c0 + (1000000 * c0 + 100 * c4) * 2 ^ 32 =
        (c2 + 100 * c0) + ((10000 * c2 + c6) + (1000000 * c0 + 100 * c4)) * 2 ^ 32 := by
      rw [Nat.add_mul]; omega
    rw [hstep]
    congr 2; omega
  have hsum_lt :
      (c2 + (10000 * c2 + c6) * 2 ^ 32) + (100 * c0 + (1000000 * c0 + 100 * c4) * 2 ^ 32) <
        2 ^ 64 := by
    rw [heq]
    exact add_mul_2pow32_lt_2pow64 (by omega) (by omega)
  have hrhs_lt : 1000000 * c0 + 10000 * c2 + 100 * c4 + c6 < 2 ^ 64 := by
    have h1 : 1000000 * c0 + 10000 * c2 + 100 * c4 + c6 < 2 ^ 32 := by omega
    exact Nat.lt_trans h1 (by decide)
  rw [Nat.mod_eq_of_lt hsum_lt, Nat.mod_eq_of_lt hrhs_lt, heq, Nat.add_comm, Nat.mul_comm _ (2 ^ 32),
      Nat.mul_add_div (by decide), Nat.div_eq_of_lt (by omega : c2 + 100 * c0 < 2 ^ 32), Nat.add_zero]

end VerifiedLibraries.RustStd

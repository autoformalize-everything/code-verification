/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.Curve25519
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.PointCodec
import GeneratedLean.VDec.ScalarAsRadix16Decomp
import ProofLib.VDec.V2
import LibsignalBinary.Proofs.Crypto.Curve25519.CurveV2Defs

/-!
# Verification of `Scalar::as_radix_16` & `Rev<Map<Range<usize>, Scalar::bits_le>>::nth` (`ScalarRecode`)

Proves `0-sorry` pure mathematical properties and `AbiCallOk` contracts for scalar recoding and
bit-iteration in `curve25519-dalek` (`LibsignalBinary`):
1. `Scalar::as_radix_16` (`scalar_as_radix_16_atom_ok`, `scalar_as_radix_16_sym_ok`) and
   `scalarAsRadix16_props` (64 signed radix-16 digits in `[-8, 8]` evaluating to `leBytesToNat bs`).
2. `<Rev<Map<Range<usize>, Scalar::bits_le>> as Iterator>::nth`
   (`scalar_bits_le_rev_nth_atom_ok`, `scalar_bits_le_rev_nth_sym_ok`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.ScalarRecode

open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp Dfrac MachineRegs AbiSpec AbiCallOk Reaches regsOwn StackBelow ptsTo ptsToUninit ptsToU64)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (CallSig CallSpec FnSpecAt abiCallOk_of_fnSpecAt_conseq)
open LibsignalBinary.Proofs.Crypto.Curve25519.CurveV2Defs (ptsTo_split_prefix c2_readArgs)
open VerifiedLibraries.Common (leBytesToNat)
open LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.PointCodec (leBytesToNat_cons)
open LibsignalBinary.Generated.Crypto (
  rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16Atom
  rNvXs_NtNtNtCs2kXltWtc1W_4core4iter8adapters3revINtB4_3RevINtNtB6_3map3MapINtNtNtBa_3ops5range5RangejENCNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB1K_6Scalar7bits_le0EENtNtNtB8_6traits8iterator8Iterator3nthB1MAtom
)
open GeneratedLean.VDec.ScalarAsRadix16Decomp (
  scalarAsRadix16MachCFG scalarAsRadix16Hints scalarAsRadix16IR scalarAsRadix16_decompiled
  scalarAsRadix16_ir_0 scalarAsRadix16_ir_1 scalarAsRadix16_ir_2 scalarAsRadix16_ir_3
  scalarAsRadix16_ir_4 scalarAsRadix16_ir_5 scalarAsRadix16_ir_6
)

/-! ## 1. Pure Signed Radix-16 Recoding (`scalarAsRadix16` & `radix16Eval`) -/

/-- Evaluate a little-endian list of signed 8-bit digits in base 16. -/
@[expose] def radix16Eval : List (BitVec 8) → Int
  | [] => 0
  | d :: ds => d.toInt + 16 * radix16Eval ds

/-- Extract low and high 4-bit unsigned nibbles from each byte. -/
@[expose] def bytesToNibbles : List (BitVec 8) → List (BitVec 8)
  | [] => []
  | b :: bs => (b &&& 0x0f#8) :: (b >>> 4) :: bytesToNibbles bs

/-- Recentered digit `cur - ((cur + 8) & 0xf0)` stored by `Scalar::as_radix_16`. -/
@[expose] def recenterStepOut (cur : BitVec 8) : BitVec 8 := cur - ((cur + 8#8) &&& 0xf0#8)

/-- Recentering carry `(cur + 8) >> 4` propagated to the next radix-16 digit. -/
@[expose] def recenterStepCarry (cur : BitVec 8) : BitVec 8 := (cur + 8#8) >>> 4

/-- Sequential carry-propagation pass across the remaining radix-16 nibbles. -/
@[expose] def recenterLoop (cur : BitVec 8) : List (BitVec 8) → List (BitVec 8)
  | [] => [cur]
  | nxt :: rest => recenterStepOut cur :: recenterLoop (nxt + recenterStepCarry cur) rest

/-- Pure model of `curve25519_dalek::scalar::Scalar::as_radix_16` on 32-byte little-endian input. -/
@[expose] def scalarAsRadix16 (bs : List (BitVec 8)) : List (BitVec 8) :=
  match bytesToNibbles (bs.take 32) with
  | [] => List.replicate 64 0#8
  | d0 :: rest => recenterLoop d0 rest

private theorem list_len32_expand {α : Type _} {l : List α} (h : l.length = 32) :
    ∃ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
      x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31,
      l = [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
           x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31] := by
  rcases l with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7,
    _ | ⟨x8, _ | ⟨x9, _ | ⟨x10, _ | ⟨x11, _ | ⟨x12, _ | ⟨x13, _ | ⟨x14, _ | ⟨x15,
    _ | ⟨x16, _ | ⟨x17, _ | ⟨x18, _ | ⟨x19, _ | ⟨x20, _ | ⟨x21, _ | ⟨x22, _ | ⟨x23,
    _ | ⟨x24, _ | ⟨x25, _ | ⟨x26, _ | ⟨x27, _ | ⟨x28, _ | ⟨x29, _ | ⟨x30, _ | ⟨x31, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp at h
  exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, rfl⟩

private theorem bv8_forall_256 (P : BitVec 8 → Prop) [DecidablePred P]
    (h : ∀ (hi : Fin 16) (lo : Fin 16), P (BitVec.ofNat 8 (hi.val * 16 + lo.val))) (b : BitVec 8) : P b := by
  have hb : b.toNat < 256 := b.isLt
  have heq : BitVec.ofNat 8 ((b.toNat / 16) * 16 + (b.toNat % 16)) = b := by
    rw [show (b.toNat / 16) * 16 + (b.toNat % 16) = b.toNat by omega]; simp
  rw [← heq]; exact h ⟨b.toNat / 16, by omega⟩ ⟨b.toNat % 16, by omega⟩

private theorem bv8_cases_le16 (P : BitVec 8 → Prop) [DecidablePred P]
    (h : ∀ k : Fin 17, P (BitVec.ofNat 8 k.val)) {cur : BitVec 8} (hcur : cur.toNat ≤ 16) : P cur := by
  have heq : BitVec.ofNat 8 cur.toNat = cur := by simp
  rw [← heq]; exact h ⟨cur.toNat, by omega⟩

private theorem toInt_eq_toNat_of_lt128 (x : BitVec 8) (h : x.toNat < 128) : x.toInt = (x.toNat : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]; simp [show 2 * x.toNat < 256 by omega]

private theorem nibble_lo_toNat (b : BitVec 8) : (b &&& 0x0f#8).toNat = b.toNat % 16 :=
  bv8_forall_256 (fun b => (b &&& 0x0f#8).toNat = b.toNat % 16) (by decide) b

private theorem nibble_hi_toNat (b : BitVec 8) : (b >>> 4).toNat = b.toNat / 16 :=
  bv8_forall_256 (fun b => (b >>> 4).toNat = b.toNat / 16) (by decide) b

private theorem bytesToNibbles_lt16 {bs : List (BitVec 8)} : ∀ x ∈ bytesToNibbles bs, x.toNat < 16 := by
  induction bs with
  | nil => intro x hx; cases hx
  | cons b bs ih =>
    intro x hx; have hb : b.toNat < 256 := b.isLt
    simp only [bytesToNibbles, List.mem_cons] at hx
    rcases hx with rfl | rfl | hmem
    · rw [nibble_lo_toNat]; omega
    · rw [nibble_hi_toNat]; omega
    · exact ih x hmem

private theorem radix16Eval_bytesToNibbles (bs : List (BitVec 8)) :
    radix16Eval (bytesToNibbles bs) = (leBytesToNat bs : Int) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hb : b.toNat < 256 := b.isLt
    have hlo : (b &&& 0x0f#8).toNat < 128 := by rw [nibble_lo_toNat]; omega
    have hhi : (b >>> 4).toNat < 128 := by rw [nibble_hi_toNat]; omega
    simp only [bytesToNibbles, radix16Eval, ih, leBytesToNat_cons,
      toInt_eq_toNat_of_lt128 (b &&& 0x0f#8) hlo, toInt_eq_toNat_of_lt128 (b >>> 4) hhi,
      nibble_lo_toNat, nibble_hi_toNat]; omega

private theorem recenterStep_props {cur : BitVec 8} (hcur : cur.toNat ≤ 16) :
    (recenterStepCarry cur).toNat ≤ 1 ∧ -8 ≤ (recenterStepOut cur).toInt ∧
    (recenterStepOut cur).toInt ≤ 7 ∧
    (recenterStepOut cur).toInt + 16 * ((recenterStepCarry cur).toNat : Int) = (cur.toNat : Int) :=
  bv8_cases_le16
    (fun c => (recenterStepCarry c).toNat ≤ 1 ∧ -8 ≤ (recenterStepOut c).toInt ∧
      (recenterStepOut c).toInt ≤ 7 ∧
      (recenterStepOut c).toInt + 16 * ((recenterStepCarry c).toNat : Int) = (c.toNat : Int))
    (by decide) hcur

private theorem recenterLoop_length (cur : BitVec 8) (rest : List (BitVec 8)) :
    (recenterLoop cur rest).length = rest.length + 1 := by
  induction rest generalizing cur with | nil => rfl | cons _ _ ih => simp [recenterLoop, ih]

private theorem recenterLoop_eval {cur : BitVec 8} {rest : List (BitVec 8)}
    (hcur : cur.toNat ≤ 16) (hrest : ∀ x ∈ rest, x.toNat < 16) :
    radix16Eval (recenterLoop cur rest) = (cur.toNat : Int) + 16 * radix16Eval rest := by
  induction rest generalizing cur with
  | nil => simp [recenterLoop, radix16Eval, toInt_eq_toNat_of_lt128 cur (by omega)]
  | cons nxt rs ih =>
    have hnxt : nxt.toNat < 16 := hrest nxt (List.mem_cons_self ..)
    have hrs : ∀ x ∈ rs, x.toNat < 16 := fun x hx => hrest x (List.mem_cons_of_mem _ hx)
    obtain ⟨hc_le, _, _, heval_step⟩ := recenterStep_props hcur
    have hnext_nat : (nxt + recenterStepCarry cur).toNat = nxt.toNat + (recenterStepCarry cur).toNat := by
      rw [BitVec.toNat_add]; omega
    have hnext_le : (nxt + recenterStepCarry cur).toNat ≤ 16 := by omega
    simp only [recenterLoop, radix16Eval, ih hnext_le hrs, hnext_nat,
      toInt_eq_toNat_of_lt128 nxt (by omega)]; omega

private theorem recenterLoop_bounds {cur : BitVec 8} {init : List (BitVec 8)} {last : BitVec 8}
    (hcur : cur.toNat ≤ 16) (hinit : ∀ x ∈ init, x.toNat < 16) (hlast : last.toNat < 8) :
    ∀ d ∈ recenterLoop cur (init ++ [last]), -8 ≤ d.toInt ∧ d.toInt ≤ 8 := by
  induction init generalizing cur with
  | nil =>
    obtain ⟨hc_le, hlo, hhi, _⟩ := recenterStep_props hcur
    have hfin_nat : (last + recenterStepCarry cur).toNat = last.toNat + (recenterStepCarry cur).toNat := by
      rw [BitVec.toNat_add]; omega
    intro d hd; simp only [List.nil_append, recenterLoop, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact ⟨hlo, by omega⟩
    · rw [toInt_eq_toNat_of_lt128 (last + recenterStepCarry cur) (by omega)]; omega
  | cons nxt rs ih =>
    have hnxt : nxt.toNat < 16 := hinit nxt (List.mem_cons_self ..)
    have hrs : ∀ x ∈ rs, x.toNat < 16 := fun x hx => hinit x (List.mem_cons_of_mem _ hx)
    obtain ⟨hc_le, hlo, hhi, _⟩ := recenterStep_props hcur
    have hnext_le : (nxt + recenterStepCarry cur).toNat ≤ 16 := by rw [BitVec.toNat_add]; omega
    intro d hd; simp only [List.cons_append, recenterLoop, List.mem_cons] at hd
    rcases hd with rfl | hmem
    · exact ⟨hlo, by omega⟩
    · exact ih hnext_le hrs d hmem

private theorem getElem_leBytesToNat_eq (bs : List (BitVec 8)) (i : Nat) (hi : i < bs.length) :
    (bs[i]'hi).toNat = (leBytesToNat bs / 256 ^ i) % 256 := by
  induction bs generalizing i with
  | nil => contradiction
  | cons b bs ih =>
    cases i with
    | zero =>
      have hb : b.toNat < 256 := b.isLt
      simp only [List.getElem_cons_zero, Nat.pow_zero, Nat.div_one, leBytesToNat_cons]; omega
    | succ j =>
      have hj : j < bs.length := Nat.lt_of_succ_lt_succ hi
      have hb : b.toNat < 256 := b.isLt
      simp only [List.getElem_cons_succ, ih j hj, leBytesToNat_cons, Nat.pow_succ']
      rw [← Nat.div_div_eq_div_mul, show (leBytesToNat bs * 256 + b.toNat) / 256 = leBytesToNat bs by omega]

/-- When `bs.length = 32` and `leBytesToNat bs < 2 ^ 255`, the top byte is `< 128`. -/
theorem byte31_lt_128_of_leBytesToNat_lt_two_pow_255 {bs : List (BitVec 8)}
    (hlen : bs.length = 32) (hlt : leBytesToNat bs < 2 ^ 255) :
    (bs.getD 31 0#8).toNat < 128 := by
  have hget : bs.getD 31 0#8 = bs[31]'(by omega) := by
    simp [List.getD, List.getElem?_eq_getElem (by omega : 31 < bs.length)]
  rw [hget, getElem_leBytesToNat_eq bs 31 (by omega)]
  have h256 : (256 ^ 31 : Nat) = 2 ^ 248 := by rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]
  have hdiv : leBytesToNat bs / 2 ^ 248 < 128 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 248)]
    simpa [show (128 : Nat) = 2 ^ 7 from rfl, ← Nat.pow_add] using hlt
  rw [h256, Nat.mod_eq_of_lt (by omega)]; exact hdiv

/-- Main correctness theorem for `scalarAsRadix16`: produces 64 signed digits in `[-8, 8]`
    whose base-16 evaluation equals `leBytesToNat bs`. -/
theorem scalarAsRadix16_props {bs : List (BitVec 8)}
    (hlen : bs.length = 32) (hb31 : (bs.getD 31 0#8).toNat < 128) :
    (scalarAsRadix16 bs).length = 64 ∧
    (∀ i < 64, -8 ≤ ((scalarAsRadix16 bs).getD i 0#8).toInt ∧
      ((scalarAsRadix16 bs).getD i 0#8).toInt ≤ 8) ∧
    radix16Eval (scalarAsRadix16 bs) = (leBytesToNat bs : Int) := by
  rcases list_len32_expand hlen with
    ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
     b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, rfl⟩
  have hb31' : b31.toNat < 128 := by simpa [List.getD] using hb31
  let bsFull : List (BitVec 8) :=
    [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
     b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]
  let d0 : BitVec 8 := b0 &&& 0x0f#8
  let init : List (BitVec 8) :=
    (b0 >>> 4) :: bytesToNibbles
      [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
       b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30] ++ [b31 &&& 0x0f#8]
  let last : BitVec 8 := b31 >>> 4
  have hsr : scalarAsRadix16 bsFull = recenterLoop d0 (init ++ [last]) := rfl
  have hd0_le : d0.toNat ≤ 16 := by
    change (b0 &&& 0x0f#8).toNat ≤ 16; rw [nibble_lo_toNat]; have := b0.isLt; omega
  have hrest_lt : ∀ x ∈ init ++ [last], x.toNat < 16 := by
    have hnib : d0 :: (init ++ [last]) = bytesToNibbles bsFull := rfl
    exact fun x hx => bytesToNibbles_lt16 x (by rw [← hnib]; exact List.mem_cons_of_mem _ hx)
  have hinit_lt : ∀ x ∈ init, x.toNat < 16 := fun x hx => hrest_lt x (List.mem_append_left _ hx)
  have hlast_lt : last.toNat < 8 := by change (b31 >>> 4).toNat < 8; rw [nibble_hi_toNat]; omega
  have hlen_out : (scalarAsRadix16 bsFull).length = 64 := by rw [hsr, recenterLoop_length]; rfl
  have heval_out : radix16Eval (scalarAsRadix16 bsFull) = (leBytesToNat bsFull : Int) := by
    have hnib : bytesToNibbles bsFull = d0 :: (init ++ [last]) := rfl
    rw [hsr, recenterLoop_eval hd0_le hrest_lt, ← radix16Eval_bytesToNibbles bsFull, hnib,
      radix16Eval, toInt_eq_toNat_of_lt128 d0 (by omega)]
  have hall : ∀ d ∈ scalarAsRadix16 bsFull, -8 ≤ d.toInt ∧ d.toInt ≤ 8 := by
    rw [hsr]; exact recenterLoop_bounds hd0_le hinit_lt hlast_lt
  refine ⟨hlen_out, fun i hi => ?_, heval_out⟩
  have hgetD : (scalarAsRadix16 bsFull).getD i 0#8 = (scalarAsRadix16 bsFull)[i]'(by omega) := by
    simp [List.getD, List.getElem?_eq_getElem (by omega : i < (scalarAsRadix16 bsFull).length)]
  change -8 ≤ ((scalarAsRadix16 bsFull).getD i 0#8).toInt ∧ ((scalarAsRadix16 bsFull).getD i 0#8).toInt ≤ 8
  rw [hgetD]; exact hall _ (List.getElem_mem _)

/-! ## 2. `Scalar::as_radix_16` Machine Contract (`scalar_as_radix_16_atom_ok`) -/

/-- AAPCS64 contract for `curve25519_dalek::scalar::Scalar::as_radix_16(out_x0, in_x1)`. -/
@[expose] def scalarAsRadix16Spec (outPtr inPtr : BitVec 64) (dqIn : Dfrac)
    (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = inPtr ∧ bs.length = 32 ∧
      outPtr.toNat + 64 ≤ 2 ^ 64 ∧ inPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 64 ∗ ptsTo inPtr dqIn bs
  post := fun _ _ => ptsTo outPtr .full (scalarAsRadix16 bs) ∗ ptsTo inPtr dqIn bs

private theorem vdecNibLo (b : BitVec 8) : (b.zeroExtend 32 &&& 15#32).truncate 8 = b &&& 0x0f#8 := by bv_bits
private theorem vdecNibHi (b : BitVec 8) : (b.zeroExtend 32 >>> 4).truncate 8 = b >>> 4 := by bv_bits
private theorem vdecNibHi64 (b : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (b.zeroExtend 32 >>> 4)) = b >>> 4 := by bv_bits
private theorem trunc8_zext32 (b : BitVec 8) : (b.zeroExtend 32).truncate 8 = b := by bv_bits
private theorem trunc32_zext64_8 (b : BitVec 8) : (b.zeroExtend 64).truncate 32 = b.zeroExtend 32 := by bv_bits
private theorem zext64_zext32 (b : BitVec 8) : (b.zeroExtend 32).zeroExtend 64 = b.zeroExtend 64 := by bv_bits
private theorem trunc32_zext64_32 (x : BitVec 32) : (x.zeroExtend 64).truncate 32 = x := by bv_bits

private theorem bv64_add_1 (p : BitVec 64) (n : Nat) :
    (p + BitVec.ofNat 64 n) + 1#64 = p + BitVec.ofNat 64 (n + 1) := by rw [BitVec.add_assoc, BitVec.ofNat_add]

private theorem bv64_add_m1 (p : BitVec 64) (n : Nat) :
    (p + BitVec.ofNat 64 (n + 1)) + 18446744073709551615#64 = p + BitVec.ofNat 64 n := by
  rw [BitVec.add_assoc, BitVec.ofNat_add, BitVec.add_assoc,
      show BitVec.ofNat 64 1 + 18446744073709551615#64 = 0#64 from rfl, BitVec.add_zero]

private theorem vdecLoopOut_eq {cur : BitVec 8} (hcur : cur.toNat ≤ 16) :
    ((cur.zeroExtend 64).truncate 32 - (((cur.zeroExtend 64).truncate 32 + 8#32) &&& 240#32)).truncate 8 =
      recenterStepOut cur :=
  bv8_cases_le16 (fun c =>
    ((c.zeroExtend 64).truncate 32 - (((c.zeroExtend 64).truncate 32 + 8#32) &&& 240#32)).truncate 8 =
      recenterStepOut c) (by decide) hcur

private theorem vdecSbfm_eq {cur : BitVec 8} (hcur : cur.toNat ≤ 16) :
    ((Arm64.evalBitfield .W32 .SBFM 0#64
      (((cur.zeroExtend 64).truncate 32 + 8#32).zeroExtend 64) 0 7).truncate 32).sshiftRight 4 =
      (recenterStepCarry cur).zeroExtend 32 :=
  bv8_cases_le16 (fun c =>
    ((Arm64.evalBitfield .W32 .SBFM 0#64
      (((c.zeroExtend 64).truncate 32 + 8#32).zeroExtend 64) 0 7).truncate 32).sshiftRight 4 =
      (recenterStepCarry c).zeroExtend 32) (by decide) hcur

private theorem vdecLoopNext_eq {cur nxt : BitVec 8} (hcur : cur.toNat ≤ 16) (hnxt : nxt.toNat < 16) :
    (nxt.zeroExtend 32 +
      ((Arm64.evalBitfield .W32 .SBFM 0#64
        (((cur.zeroExtend 64).truncate 32 + 8#32).zeroExtend 64) 0 7).truncate 32).sshiftRight 4) =
      (nxt + recenterStepCarry cur).zeroExtend 32 := by
  rw [vdecSbfm_eq hcur]
  have hc := (recenterStep_props hcur).1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (show nxt.toNat < 2 ^ 32 by omega),
      Nat.mod_eq_of_lt (show (recenterStepCarry cur).toNat < 2 ^ 32 by omega),
      Nat.mod_eq_of_lt (show nxt.toNat + (recenterStepCarry cur).toNat < 2 ^ 8 by omega),
      Nat.mod_eq_of_lt (show nxt.toNat + (recenterStepCarry cur).toNat < 2 ^ 32 by omega)]

private theorem scalarAsRadix16_cons (b0 : BitVec 8) (rest : List (BitVec 8)) (h : rest.length = 31) :
    scalarAsRadix16 (b0 :: rest) = recenterLoop (b0 &&& 0x0f#8) ((b0 >>> 4) :: bytesToNibbles rest) := by
  have htake : (b0 :: rest).take 32 = b0 :: rest := List.take_of_length_le (by simp [h])
  simp only [scalarAsRadix16, htake, bytesToNibbles]

private theorem ptsTo_in32_chunks (p : BitVec 64) (dq : Dfrac)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
     b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8) :
    ptsTo p dq
      [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
       b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] =
    (ptsTo p dq [b0, b1, b2, b3, b4, b5, b6, b7] ∗
     ptsTo (p + 8#64) dq [b8, b9, b10, b11, b12, b13] ∗
     ptsTo (p + 14#64) dq [b14, b15, b16, b17, b18, b19] ∗
     ptsTo (p + 20#64) dq [b20, b21, b22, b23, b24, b25] ∗
     ptsTo (p + 26#64) dq [b26, b27, b28, b29, b30, b31]) := by
  change ptsTo p dq
      ([b0, b1, b2, b3, b4, b5, b6, b7] ++ ([b8, b9, b10, b11, b12, b13] ++
        ([b14, b15, b16, b17, b18, b19] ++ ([b20, b21, b22, b23, b24, b25] ++
          [b26, b27, b28, b29, b30, b31])))) = _
  iterate 4 (rw [AtomSep.ptsTo_append (by simp)])
  simp only [List.length_cons, List.length_nil, Nat.zero_add, BitVec.add_assoc]; rfl

private theorem ptsToUninit64_chunks (p : BitVec 64) :
    ptsToUninit p 64 ⊢
      ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) 1 ∗ ptsToUninit (p + 2#64) 11 ∗
      ptsToUninit (p + 13#64) 12 ∗ ptsToUninit (p + 25#64) 12 ∗
      ptsToUninit (p + 37#64) 12 ∗ ptsToUninit (p + 49#64) 12 ∗
      ptsToUninit (p + 61#64) 3 := by
  refine AtomSep.Entails.of_eq ?_
  conv => lhs; rw [show (64 : Nat) = 1 + (1 + (11 + (12 + (12 + (12 + (12 + 3)))))) from rfl]
  iterate 7 (rw [AtomSep.ptsToUninit_add (by decide)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem ptsTo_split8 (p : BitVec 64) (dq : Dfrac) (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    ptsTo p dq [b0, b1, b2, b3, b4, b5, b6, b7] =
      (ptsTo p dq [b0] ∗ ptsTo (p + 1#64) dq [b1] ∗ ptsTo (p + 2#64) dq [b2] ∗
       ptsTo (p + 3#64) dq [b3] ∗ ptsTo (p + 4#64) dq [b4] ∗ ptsTo (p + 5#64) dq [b5] ∗
       ptsTo (p + 6#64) dq [b6] ∗ ptsTo (p + 7#64) dq [b7]) := by
  change ptsTo p dq ([b0] ++ ([b1] ++ ([b2] ++ ([b3] ++ ([b4] ++ ([b5] ++ ([b6] ++ [b7]))))))) = _
  iterate 7 (rw [AtomSep.ptsTo_append (by simp)])
  simp only [List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd]

private theorem ptsTo_split6 (p : BitVec 64) (dq : Dfrac) (b0 b1 b2 b3 b4 b5 : BitVec 8) :
    ptsTo p dq [b0, b1, b2, b3, b4, b5] =
      (ptsTo p dq [b0] ∗ ptsTo (p + 1#64) dq [b1] ∗ ptsTo (p + 2#64) dq [b2] ∗
       ptsTo (p + 3#64) dq [b3] ∗ ptsTo (p + 4#64) dq [b4] ∗ ptsTo (p + 5#64) dq [b5]) := by
  change ptsTo p dq ([b0] ++ ([b1] ++ ([b2] ++ ([b3] ++ ([b4] ++ [b5]))))) = _
  iterate 5 (rw [AtomSep.ptsTo_append (by simp)])
  simp only [List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd]

private theorem ptsToUninit_split11 (p : BitVec 64) :
    ptsToUninit p 11 ⊢
      ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) 1 ∗ ptsToUninit (p + 2#64) 1 ∗
      ptsToUninit (p + 3#64) 1 ∗ ptsToUninit (p + 4#64) 1 ∗ ptsToUninit (p + 5#64) 1 ∗
      ptsToUninit (p + 6#64) 1 ∗ ptsToUninit (p + 7#64) 1 ∗ ptsToUninit (p + 8#64) 1 ∗
      ptsToUninit (p + 9#64) 1 ∗ ptsToUninit (p + 10#64) 1 := by
  refine AtomSep.Entails.of_eq ?_
  conv => lhs; rw [show (11 : Nat) = 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1))))))))) from rfl]
  iterate 10 (rw [AtomSep.ptsToUninit_add (by decide)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem ptsToUninit_split12 (p : BitVec 64) :
    ptsToUninit p 12 ⊢
      ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) 1 ∗ ptsToUninit (p + 2#64) 1 ∗
      ptsToUninit (p + 3#64) 1 ∗ ptsToUninit (p + 4#64) 1 ∗ ptsToUninit (p + 5#64) 1 ∗
      ptsToUninit (p + 6#64) 1 ∗ ptsToUninit (p + 7#64) 1 ∗ ptsToUninit (p + 8#64) 1 ∗
      ptsToUninit (p + 9#64) 1 ∗ ptsToUninit (p + 10#64) 1 ∗ ptsToUninit (p + 11#64) 1 := by
  refine AtomSep.Entails.of_eq ?_
  conv => lhs; rw [show (12 : Nat) = 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1)))))))))) from rfl]
  iterate 11 (rw [AtomSep.ptsToUninit_add (by decide)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem ptsToUninit_split3 (p : BitVec 64) :
    ptsToUninit p 3 ⊢
      ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) 1 ∗ ptsToUninit (p + 2#64) 1 := by
  refine AtomSep.Entails.of_eq ?_
  conv => lhs; rw [show (3 : Nat) = 1 + (1 + 1) from rfl]
  iterate 2 (rw [AtomSep.ptsToUninit_add (by decide)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem ptsTo_join11 (p : BitVec 64)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : BitVec 8) :
    ptsTo p .full [b0] ∗ ptsTo (p + 1#64) .full [b1] ∗ ptsTo (p + 2#64) .full [b2] ∗
    ptsTo (p + 3#64) .full [b3] ∗ ptsTo (p + 4#64) .full [b4] ∗ ptsTo (p + 5#64) .full [b5] ∗
    ptsTo (p + 6#64) .full [b6] ∗ ptsTo (p + 7#64) .full [b7] ∗ ptsTo (p + 8#64) .full [b8] ∗
    ptsTo (p + 9#64) .full [b9] ∗ ptsTo (p + 10#64) .full [b10] ⊢
      ptsTo p .full [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10] := by
  refine AtomSep.Entails.of_eq ?_
  change _ = ptsTo p .full ([b0] ++ ([b1] ++ ([b2] ++ ([b3] ++ ([b4] ++ ([b5] ++ ([b6] ++ ([b7] ++ ([b8] ++ ([b9] ++ [b10]))))))))))
  iterate 10 (rw [AtomSep.ptsTo_append (by simp)])
  simp only [List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd]

private theorem ptsTo_join12 (p : BitVec 64)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 : BitVec 8) :
    ptsTo p .full [b0] ∗ ptsTo (p + 1#64) .full [b1] ∗ ptsTo (p + 2#64) .full [b2] ∗
    ptsTo (p + 3#64) .full [b3] ∗ ptsTo (p + 4#64) .full [b4] ∗ ptsTo (p + 5#64) .full [b5] ∗
    ptsTo (p + 6#64) .full [b6] ∗ ptsTo (p + 7#64) .full [b7] ∗ ptsTo (p + 8#64) .full [b8] ∗
    ptsTo (p + 9#64) .full [b9] ∗ ptsTo (p + 10#64) .full [b10] ∗ ptsTo (p + 11#64) .full [b11] ⊢
      ptsTo p .full [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11] := by
  refine AtomSep.Entails.of_eq ?_
  change _ = ptsTo p .full ([b0] ++ ([b1] ++ ([b2] ++ ([b3] ++ ([b4] ++ ([b5] ++ ([b6] ++ ([b7] ++ ([b8] ++ ([b9] ++ ([b10] ++ [b11])))))))))))
  iterate 11 (rw [AtomSep.ptsTo_append (by simp)])
  simp only [List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd]

private theorem ptsTo_join3 (p : BitVec 64) (b0 b1 b2 : BitVec 8) :
    ptsTo p .full [b0] ∗ ptsTo (p + 1#64) .full [b1] ∗ ptsTo (p + 2#64) .full [b2] ⊢
      ptsTo p .full [b0, b1, b2] := by
  refine AtomSep.Entails.of_eq ?_
  change _ = ptsTo p .full ([b0] ++ ([b1] ++ [b2]))
  iterate 2 (rw [AtomSep.ptsTo_append (by simp)])
  simp only [List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd]

private theorem ptsTo_out64_join (p : BitVec 64) (c0 c1 : BitVec 8)
    (c2 c3 c4 c5 c6 c7 : List (BitVec 8))
    (h2 : c2.length = 11) (h3 : c3.length = 12) (h4 : c4.length = 12)
    (h5 : c5.length = 12) (h6 : c6.length = 12) (h7 : c7.length = 3) :
    ptsTo p .full [c0] ∗ ptsTo (p + 1#64) .full [c1] ∗ ptsTo (p + 2#64) .full c2 ∗
    ptsTo (p + 13#64) .full c3 ∗ ptsTo (p + 25#64) .full c4 ∗ ptsTo (p + 37#64) .full c5 ∗
    ptsTo (p + 49#64) .full c6 ∗ ptsTo (p + 61#64) .full c7 ⊢
      ptsTo p .full ([c0] ++ [c1] ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7) := by
  refine AtomSep.Entails.of_eq ?_
  have hassoc : [c0] ++ [c1] ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 =
      [c0] ++ ([c1] ++ (c2 ++ (c3 ++ (c4 ++ (c5 ++ (c6 ++ c7)))))) := by simp [List.append_assoc]
  rw [hassoc]
  iterate 7 (rw [AtomSep.ptsTo_append (by simp [h2, h3, h4, h5, h6, h7])])
  simp only [List.length_singleton, h2, h3, h4, h5, h6, BitVec.add_assoc]; rfl

private theorem ptsTo_split_pair (a0 : BitVec 64) (pref : List (BitVec 8)) (x y : BitVec 8)
    (hlen : pref.length + 2 = 64) :
    ptsTo a0 .full (pref ++ [x, y]) =
      (ptsTo a0 .full pref ∗ ptsTo (a0 + BitVec.ofNat 64 pref.length) .full [x] ∗
       ptsTo (a0 + BitVec.ofNat 64 (pref.length + 1)) .full [y]) := by
  rw [ptsTo_split_prefix a0 .full pref [x, y] (by simp; omega),
      CurveV2Defs.ptsTo_cons_byte _ .full x [y] (by simp), bv64_add_1]

private theorem ptsTo_split_triple (a0 : BitVec 64) (pref rest : List (BitVec 8)) (x y : BitVec 8)
    (hlen : pref.length + rest.length + 2 = 64) :
    ptsTo a0 .full (pref ++ x :: y :: rest) =
      (ptsTo a0 .full pref ∗ ptsTo (a0 + BitVec.ofNat 64 pref.length) .full [x] ∗
       ptsTo (a0 + BitVec.ofNat 64 (pref.length + 1)) .full [y] ∗
       ptsTo (a0 + BitVec.ofNat 64 (pref.length + 2)) .full rest) := by
  rw [ptsTo_split_prefix a0 .full pref (x :: y :: rest) (by simp; omega),
      CurveV2Defs.ptsTo_cons_byte _ .full x (y :: rest) (by simp; omega), bv64_add_1,
      CurveV2Defs.ptsTo_cons_byte _ .full y rest (by simp; omega), bv64_add_1]

private def scalarAsRadix16CallSpec (outPtr inPtr : BitVec 64) (dqIn : Dfrac)
    (bs : List (BitVec 8)) : CallSpec :=
  CallSpec.fn2_void (stackNeed := 0)
    (pre := fun x0 x1 =>
      ⌜x0 = outPtr ∧ x1 = inPtr ∧ bs.length = 32⌝ ∗
      ptsToUninit outPtr 64 ∗ ptsTo inPtr dqIn bs)
    (post := fun _ _ => ptsTo outPtr .full (scalarAsRadix16 bs) ∗ ptsTo inPtr dqIn bs)

private abbrev radix16Cfg (pl : LinkPlacement) :=
  VDec.V2.CallCfg.ofFn pl scalarAsRadix16MachCFG scalarAsRadix16Hints 0 .sysv

private theorem scalarAsRadix16_chkSpec :
    VDec.V2.checkFnCallSpec scalarAsRadix16MachCFG scalarAsRadix16Hints
      scalarAsRadix16IR (CallSig.c 2 0 0 .sysv) = true := by
  decide

private theorem scalarAsRadix16_loop (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (allocaBase : VDec.IR.AllocaId → BitVec 64) (a0 : BitVec 64) (R : SepProp) :
    ∀ (tail pref : List (BitVec 8)) (prev cur nxt : BitVec 8),
      pref.length + tail.length + 2 = 64 → cur.toNat ≤ 16 → nxt.toNat < 16 → (∀ d ∈ tail, d.toNat < 16) →
      (ptsTo a0 .full (pref ++ prev :: nxt :: tail) ∗ R) ⊢
        VDec.V2.wpBlock onExit (radix16Cfg pl) scalarAsRadix16IR allocaBase
          (fun _ => (ptsTo a0 .full (pref ++ recenterLoop cur (nxt :: tail)) ∗ R) ∗ AtomSep.emp)
          6 [.i64 (cur.zeroExtend 64), .i64 (a0 + BitVec.ofNat 64 (pref.length + 1)),
             .i64 (BitVec.ofNat 64 (tail.length + 1))]
          (fun _ => ptsTo a0 .full (pref ++ recenterLoop cur (nxt :: tail)) ∗ R) := by
  intro tail; induction tail with
  | nil =>
    intro pref prev cur nxt hlen' hcur hnxt _
    iStart as [hOut hR]
    iDestruct (AtomSep.Entails.of_eq (ptsTo_split_pair a0 pref prev nxt (by simp at hlen' ⊢; omega)))
      with [hOut] as [hPref [hPrev hNxt]]
    wp_steps_dag; rw [bv64_add_m1 a0 pref.length]; wp_steps_dag
    dsimp only [scalarAsRadix16_ir_6]; wp_branch hne
    · rw [AtomSep.conditionHolds_NE_subPState] at hne; simp at hne
    · wp_steps_dag; wp_ret; dsimp only [recenterLoop]; subst d0 d1 d2
      rw [ptsTo_split_pair a0 pref _ _ (by simp at hlen' ⊢; omega),
          show (4 % 32 : Nat) = 4 from rfl, vdecLoopOut_eq hcur, vdecLoopNext_eq hcur hnxt, trunc8_zext32]
      iFrame
  | cons nxt2 rest ih =>
    intro pref prev cur nxt hlen' hcur hnxt htail
    iStart as [hOut hR]
    iDestruct (AtomSep.Entails.of_eq
      (ptsTo_split_triple a0 pref (nxt2 :: rest) prev nxt (by simp at hlen' ⊢; omega)))
      with [hOut] as [hPref [hPrev [hNxt hRest]]]
    wp_steps_dag; rw [bv64_add_m1 a0 pref.length]; wp_steps_dag
    dsimp only [scalarAsRadix16_ir_6]; wp_branch hne
    · have hsub : BitVec.ofNat 64 ((nxt2 :: rest).length + 1) - 1#64 = BitVec.ofNat 64 (rest.length + 1) := by
        rw [show (nxt2 :: rest).length + 1 = (rest.length + 1) + 1 from rfl, BitVec.ofNat_add, BitVec.add_sub_cancel]
      have hcur' : (nxt + recenterStepCarry cur).toNat ≤ 16 := by
        have := (recenterStep_props hcur).1; rw [BitVec.toNat_add]; omega
      have hstep := ih (pref ++ [recenterStepOut cur]) (nxt + recenterStepCarry cur)
        (nxt + recenterStepCarry cur) nxt2 (by simp at hlen' ⊢; omega) hcur'
        (htail nxt2 (List.mem_cons_self ..)) (fun d hd => htail d (List.mem_cons_of_mem _ hd))
      have hlist : (pref ++ [recenterStepOut cur]) ++ recenterLoop (nxt + recenterStepCarry cur) (nxt2 :: rest) =
          pref ++ recenterStepOut cur :: recenterLoop (nxt + recenterStepCarry cur) (nxt2 :: rest) := by
        simp [List.append_assoc]
      simp only [List.length_append, List.length_singleton] at hstep
      rw [hlist] at hstep
      rw [recenterLoop.eq_2]; subst d0 d1 d2
      rw [show (4 % 32 : Nat) = 4 from rfl, vdecLoopOut_eq hcur, vdecLoopNext_eq hcur hnxt,
          trunc8_zext32, zext64_zext32, hsub]
      iApply (hstep)
      rw [List.append_assoc, List.singleton_append,
        ptsTo_split_triple a0 pref (nxt2 :: rest) _ _ (by simp at hlen' ⊢; omega)]
      iFrame
    · exfalso; rw [AtomSep.conditionHolds_NE_subPState, bne_eq_false_iff_eq] at hne
      have ht := congrArg BitVec.toNat hne
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by simp at hlen' ⊢; omega), Nat.mod_eq_of_lt (by decide)] at ht
      simp at ht

private theorem ptsTo_split6_off (p : BitVec 64) (off : Nat) (dq : Dfrac)
    (b0 b1 b2 b3 b4 b5 : BitVec 8) :
    ptsTo (p + BitVec.ofNat 64 off) dq [b0, b1, b2, b3, b4, b5] =
      (ptsTo (p + BitVec.ofNat 64 off) dq [b0] ∗ ptsTo (p + BitVec.ofNat 64 (off + 1)) dq [b1] ∗
       ptsTo (p + BitVec.ofNat 64 (off + 2)) dq [b2] ∗ ptsTo (p + BitVec.ofNat 64 (off + 3)) dq [b3] ∗
       ptsTo (p + BitVec.ofNat 64 (off + 4)) dq [b4] ∗ ptsTo (p + BitVec.ofNat 64 (off + 5)) dq [b5]) := by
  simpa only [BitVec.add_assoc, ← BitVec.ofNat_add] using
    ptsTo_split6 (p + BitVec.ofNat 64 off) dq b0 b1 b2 b3 b4 b5

private theorem ptsToUninit_split12_off (p : BitVec 64) (off : Nat) :
    ptsToUninit (p + BitVec.ofNat 64 off) 12 ⊢
      ptsToUninit (p + BitVec.ofNat 64 off) 1 ∗ ptsToUninit (p + BitVec.ofNat 64 (off + 1)) 1 ∗
      ptsToUninit (p + BitVec.ofNat 64 (off + 2)) 1 ∗ ptsToUninit (p + BitVec.ofNat 64 (off + 3)) 1 ∗
      ptsToUninit (p + BitVec.ofNat 64 (off + 4)) 1 ∗ ptsToUninit (p + BitVec.ofNat 64 (off + 5)) 1 ∗
      ptsToUninit (p + BitVec.ofNat 64 (off + 6)) 1 ∗ ptsToUninit (p + BitVec.ofNat 64 (off + 7)) 1 ∗
      ptsToUninit (p + BitVec.ofNat 64 (off + 8)) 1 ∗ ptsToUninit (p + BitVec.ofNat 64 (off + 9)) 1 ∗
      ptsToUninit (p + BitVec.ofNat 64 (off + 10)) 1 ∗ ptsToUninit (p + BitVec.ofNat 64 (off + 11)) 1 := by
  simpa only [BitVec.add_assoc, ← BitVec.ofNat_add] using ptsToUninit_split12 (p + BitVec.ofNat 64 off)

private theorem ptsTo_join12_off (p : BitVec 64) (off : Nat)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 : BitVec 8) :
    ptsTo (p + BitVec.ofNat 64 off) .full [b0] ∗ ptsTo (p + BitVec.ofNat 64 (off + 1)) .full [b1] ∗
    ptsTo (p + BitVec.ofNat 64 (off + 2)) .full [b2] ∗ ptsTo (p + BitVec.ofNat 64 (off + 3)) .full [b3] ∗
    ptsTo (p + BitVec.ofNat 64 (off + 4)) .full [b4] ∗ ptsTo (p + BitVec.ofNat 64 (off + 5)) .full [b5] ∗
    ptsTo (p + BitVec.ofNat 64 (off + 6)) .full [b6] ∗ ptsTo (p + BitVec.ofNat 64 (off + 7)) .full [b7] ∗
    ptsTo (p + BitVec.ofNat 64 (off + 8)) .full [b8] ∗ ptsTo (p + BitVec.ofNat 64 (off + 9)) .full [b9] ∗
    ptsTo (p + BitVec.ofNat 64 (off + 10)) .full [b10] ∗ ptsTo (p + BitVec.ofNat 64 (off + 11)) .full [b11] ⊢
      ptsTo (p + BitVec.ofNat 64 off) .full [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11] := by
  simpa only [BitVec.add_assoc, ← BitVec.ofNat_add] using
    ptsTo_join12 (p + BitVec.ofNat 64 off) b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11

local macro "radix16_blk6 " a0:ident a1:ident dqIn:ident inOff:num outOff:num
    hiC:ipmWithHyp hu:ipmWithHyp hiCOut:ipat hc:ipat
    irBlk:Lean.Parser.Tactic.simpLemma : tactic =>
  `(tactic| (
    iDestruct (AtomSep.Entails.of_eq (ptsTo_split6_off $a1 $inOff $dqIn _ _ _ _ _ _))
      with [$hiC] as [hi0 [hi1 [hi2 [hi3 [hi4 hi5]]]]]
    iDestruct (ptsToUninit_split12_off $a0 $outOff)
      with [$hu] as [hw0 [hw1 [hw2 [hw3 [hw4 [hw5 [hw6 [hw7 [hw8 [hw9 [hw10 hw11]]]]]]]]]]]
    simp only [Nat.reduceAdd]
    wp_steps_dag
    dsimp only [$irBlk]
    wp_jump
    iDestruct (AtomSep.Entails.of_eq (ptsTo_split6_off $a1 $inOff $dqIn _ _ _ _ _ _).symm)
      with [hi0 hi1 hi2 hi3 hi4 hi5] as $hiCOut
    iDestruct (ptsTo_join12_off $a0 $outOff _ _ _ _ _ _ _ _ _ _ _ _)
      with [hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7 hw8 hw9 hw10 hw11] as $hc
  ))

private theorem scalarAsRadix16_from3 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (allocaBase : VDec.IR.AllocaId → BitVec 64)
    (a0 a1 : BitVec 64) (dqIn : Dfrac) (R : SepProp)
    (post tailPost : List VDec.IR.Val → SepProp)
    (b0 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8)
    (hcont :
      (ptsTo a0 .full [b0 &&& 0x0f#8] ∗ ptsTo (a0 + 1#64) .full [b0 >>> 4] ∗
       ptsTo (a0 + 37#64) .full
         [b18 >>> 4, b19 &&& 0x0f#8, b19 >>> 4, b20 &&& 0x0f#8, b20 >>> 4, b21 &&& 0x0f#8,
          b21 >>> 4, b22 &&& 0x0f#8, b22 >>> 4, b23 &&& 0x0f#8, b23 >>> 4, b24 &&& 0x0f#8] ∗
       ptsTo (a0 + 49#64) .full
         [b24 >>> 4, b25 &&& 0x0f#8, b25 >>> 4, b26 &&& 0x0f#8, b26 >>> 4, b27 &&& 0x0f#8,
          b27 >>> 4, b28 &&& 0x0f#8, b28 >>> 4, b29 &&& 0x0f#8, b29 >>> 4, b30 &&& 0x0f#8] ∗
       ptsTo (a0 + 61#64) .full [b30 >>> 4, b31 &&& 0x0f#8, b31 >>> 4] ∗
       ptsTo (a1 + 20#64) dqIn [b20, b21, b22, b23, b24, b25] ∗
       ptsTo (a1 + 26#64) dqIn [b26, b27, b28, b29, b30, b31] ∗ R) ⊢
      VDec.V2.wpBlock onExit (radix16Cfg pl) scalarAsRadix16IR allocaBase post
        6 [.i64 ((b0 &&& 0x0f#8).zeroExtend 64), .i64 (a0 + 1#64), .i64 63#64] tailPost) :
    (ptsTo a0 .full [b0 &&& 0x0f#8] ∗ ptsToUninit (a0 + 1#64) 1 ∗
     ptsToUninit (a0 + 37#64) 12 ∗ ptsToUninit (a0 + 49#64) 12 ∗ ptsToUninit (a0 + 61#64) 3 ∗
     ptsTo (a1 + 20#64) dqIn [b20, b21, b22, b23, b24, b25] ∗
     ptsTo (a1 + 26#64) dqIn [b26, b27, b28, b29, b30, b31] ∗ R) ⊢
      VDec.V2.wpBlock onExit (radix16Cfg pl) scalarAsRadix16IR allocaBase post
        3 [.i64 (b19.zeroExtend 64), .i64 a0,
           .i64 ((b18.zeroExtend 32 >>> 4).zeroExtend 64), .i64 a1,
           .i64 (b0.zeroExtend 64), .i64 63#64] tailPost := by
  iStart as [ho0 [ho1 [hu3 [hu4 [hu5 [hiC3 [hiC4 hR]]]]]]]
  radix16_blk6 a0 a1 dqIn 20 37 hiC3 hu3 hiC3 hc3 scalarAsRadix16_ir_3
  radix16_blk6 a0 a1 dqIn 26 49 hiC4 hu4 hiC4 hc4 scalarAsRadix16_ir_4
  iDestruct (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using ptsToUninit_split3 (a0 + 61#64))
    with [hu5] as [hw0 [hw1 hw2]]
  wp_steps_dag; dsimp only [scalarAsRadix16_ir_5]; wp_jump
  iDestruct (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using ptsTo_join3 (a0 + 61#64) ..)
    with [hw0 hw1 hw2] as hc5
  set_option linter.unusedSimpArgs false in
  simp only [trunc32_zext64_8, trunc32_zext64_32, vdecNibLo, vdecNibHi, vdecNibHi64, trunc8_zext32,
    zext64_zext32, show (4 % 32 : Nat) = 4 from rfl,
    show (63#32 : BitVec 32).zeroExtend 64 = 63#64 from rfl]
  iApply (hcont); iFrame

private theorem scalar_as_radix_16_v2_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (bs : List (BitVec 8)) :
    CodeAtomLoaded rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16Atom pl ⊢
      FnSpecAt onExit
        (pl.atomAddr rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16Atom.id)
        (scalarAsRadix16CallSpec outPtr inPtr dqIn bs) := by
  refine VDec.V2.liftFn_sound_decompiled_noRelocs
    rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16Atom
    scalarAsRadix16MachCFG scalarAsRadix16Hints scalarAsRadix16IR
    (scalarAsRadix16CallSpec outPtr inPtr dqIn bs) AtomSep.Entails.rfl
    scalarAsRadix16_decompiled ?_ (hchkSpec := scalarAsRadix16_chkSpec)
  dsimp only [scalarAsRadix16CallSpec]
  v2_start as [#hctx [%hp [hout hin]]]
  rcases hp with ⟨rfl, rfl, hlen⟩
  rcases list_len32_expand hlen with
    ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
     b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, rfl⟩
  iDestruct (AtomSep.Entails.of_eq (ptsTo_in32_chunks a1 dqIn ..)) with [hin] as [hiC0 [hiC1 [hiC2 [hiC3 hiC4]]]]
  iDestruct (ptsToUninit64_chunks a0) with [hout] as [ho0 [ho1 [hu0 [hu1 [hu2 [hu3 [hu4 hu5]]]]]]]
  iDestruct (AtomSep.Entails.of_eq (ptsTo_split8 a1 dqIn ..)) with [hiC0] as [hi0 [hi1 [hi2 [hi3 [hi4 [hi5 [hi6 hi7]]]]]]]
  iDestruct (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using ptsToUninit_split11 (a0 + 2#64))
    with [hu0] as [hw0 [hw1 [hw2 [hw3 [hw4 [hw5 [hw6 [hw7 [hw8 [hw9 hw10]]]]]]]]]]
  wp_steps_dag; dsimp only [scalarAsRadix16_ir_0]; wp_jump
  iDestruct (AtomSep.Entails.of_eq (ptsTo_split8 a1 dqIn ..).symm) with [hi0 hi1 hi2 hi3 hi4 hi5 hi6 hi7] as hiC0
  iDestruct (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using ptsTo_join11 (a0 + 2#64) ..)
    with [hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7 hw8 hw9 hw10] as hc0
  radix16_blk6 a0 a1 dqIn 8 13 hiC1 hu1 hiC1 hc1 scalarAsRadix16_ir_1
  radix16_blk6 a0 a1 dqIn 14 25 hiC2 hu2 hiC2 hc2 scalarAsRadix16_ir_2
  set_option linter.unusedSimpArgs false in
  simp only [trunc32_zext64_8, trunc32_zext64_32, vdecNibLo, vdecNibHi, vdecNibHi64, trunc8_zext32,
    zext64_zext32, show (4 % 32 : Nat) = 4 from rfl,
    show (63#32 : BitVec 32).zeroExtend 64 = 63#64 from rfl]
  iApply (scalarAsRadix16_from3 onExit pl allocaBase a0 a1 dqIn
    (ptsTo a1 dqIn [b0, b1, b2, b3, b4, b5, b6, b7] ∗
     ptsTo (a1 + 8#64) dqIn [b8, b9, b10, b11, b12, b13] ∗
     ptsTo (a1 + 14#64) dqIn [b14, b15, b16, b17, b18, b19] ∗
     ptsTo (a0 + 2#64) .full [b1 &&& 0x0f#8, b1 >>> 4, b2 &&& 0x0f#8, b2 >>> 4,
       b3 &&& 0x0f#8, b3 >>> 4, b4 &&& 0x0f#8, b4 >>> 4, b5 &&& 0x0f#8, b5 >>> 4, b6 &&& 0x0f#8] ∗
     ptsTo (a0 + 13#64) .full [b6 >>> 4, b7 &&& 0x0f#8, b7 >>> 4, b8 &&& 0x0f#8, b8 >>> 4, b9 &&& 0x0f#8,
       b9 >>> 4, b10 &&& 0x0f#8, b10 >>> 4, b11 &&& 0x0f#8, b11 >>> 4, b12 &&& 0x0f#8] ∗
     ptsTo (a0 + 25#64) .full [b12 >>> 4, b13 &&& 0x0f#8, b13 >>> 4, b14 &&& 0x0f#8, b14 >>> 4, b15 &&& 0x0f#8,
       b15 >>> 4, b16 &&& 0x0f#8, b16 >>> 4, b17 &&& 0x0f#8, b17 >>> 4, b18 &&& 0x0f#8])
    _ _ b0 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 ?_)
  · iFrame
  · iStart as [ho0 [ho1 [hc3 [hc4 [hc5 [hiC3 [hiC4 [hiC0 [hiC1 [hiC2 [hc0 [hc1 hc2]]]]]]]]]]]]
    iDestruct (AtomSep.Entails.of_eq (ptsTo_in32_chunks a1 dqIn ..).symm) with [hiC0 hiC1 hiC2 hiC3 hiC4] as hin
    iDestruct (ptsTo_out64_join a0 _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl) with [ho0 ho1 hc0 hc1 hc2 hc3 hc4 hc5] as hOut
    simp only [List.cons_append, List.nil_append]
    let bsRest := [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
      b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]
    rw [scalarAsRadix16_cons b0 bsRest rfl]
    have hinit := scalarAsRadix16_loop onExit pl allocaBase a0 (ptsTo a1 dqIn (b0 :: bsRest))
      (bytesToNibbles bsRest) [] (b0 &&& 0x0f#8) (b0 &&& 0x0f#8) (b0 >>> 4) rfl
      (by rw [nibble_lo_toNat]; have := b0.isLt; omega)
      (by rw [nibble_hi_toNat]; have := b0.isLt; omega) bytesToNibbles_lt16
    simp only [List.nil_append, List.length_nil, Nat.zero_add,
      show (bytesToNibbles bsRest).length = 62 from rfl,
      show BitVec.ofNat 64 1 = 1#64 from rfl,
      show BitVec.ofNat 64 (62 + 1) = 63#64 from rfl] at hinit
    iApply (hinit)
    iSplitR [hin]; · dsimp only [bsRest, bytesToNibbles, List.append]; iExact hOut
    iExact hin

theorem scalar_as_radix_16_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (bs : List (BitVec 8)) :
    AbiCallOk onExit
      (pl.atomAddr rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16Atom.id)
      (CodeAtomLoaded rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16Atom pl)
      (scalarAsRadix16Spec outPtr inPtr dqIn bs) := by
  refine abiCallOk_of_fnSpecAt_conseq (Nat.le_refl _) (fun rb => ?_) (fun _ _ _ => AtomSep.Entails.rfl)
    (scalar_as_radix_16_v2_ok onExit pl outPtr inPtr dqIn bs)
  dsimp only [scalarAsRadix16Spec, scalarAsRadix16CallSpec, CallSpec.fn2_void]
  rw [c2_readArgs]
  dsimp only [CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
  iStart as [%hp [hout hin]]
  rcases hp with ⟨hx0, hx1, hlen, _, _⟩
  iSplitL []; · iPureIntro; exact ⟨hx0, hx1, hlen⟩
  iFrame

#derive_fn_specs sym "_RNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16"
  from scalar_as_radix_16_atom_ok as scalar_as_radix_16_sym_ok

/-! ## 3. `Rev<Map<Range<usize>, Scalar::bits_le>>::nth` Machine Contract -/

private abbrev revNthAtom :=
  rNvXs_NtNtNtCs2kXltWtc1W_4core4iter8adapters3revINtB4_3RevINtNtB6_3map3MapINtNtNtBa_3ops5range5RangejENCNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB1K_6Scalar7bits_le0EENtNtNtB8_6traits8iterator8Iterator3nthB1MAtom

/-- AAPCS64 contract for `<Rev<Map<Range<usize>, Scalar::bits_le>> as Iterator>::nth(iter_x0, n_x1)`
    when `1 ≤ n ∧ startIdx + n < endIdx ∧ endIdx ≤ 256`. -/
@[expose] def scalarBitsLeRevNthSpec (iterPtr scalarPtr : BitVec 64) (dq0 dqBs : Dfrac)
    (startIdx endIdx n : Nat) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = iterPtr ∧ rb.x1 = BitVec.ofNat 64 n ∧ 1 ≤ n ∧ startIdx + n < endIdx ∧
      endIdx ≤ 256 ∧ bs.length = 32 ∧ iterPtr.toNat + 24 ≤ 2 ^ 64 ∧ scalarPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsToU64 iterPtr dq0 scalarPtr ∗ ptsToU64 (iterPtr + 8#64) .full (BitVec.ofNat 64 startIdx) ∗
    ptsToU64 (iterPtr + 16#64) .full (BitVec.ofNat 64 endIdx) ∗ ptsTo scalarPtr dqBs bs
  post := fun _ rb' =>
    ⌜rb'.x0 = BitVec.ofNat 64 ((leBytesToNat bs / 2 ^ (endIdx - (n + 1))) % 2)⌝ ∗
    ptsToU64 iterPtr dq0 scalarPtr ∗ ptsToU64 (iterPtr + 8#64) .full (BitVec.ofNat 64 startIdx) ∗
    ptsToU64 (iterPtr + 16#64) .full (BitVec.ofNat 64 (endIdx - (n + 1))) ∗ ptsTo scalarPtr dqBs bs

#derive_abi_frames scalarBitsLeRevNthSpec

private theorem reaches_bind_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B : SepProp} {rb1 : MachineRegs} {post : BitVec 64 → SepProp}
    (h : ∀ rbMid : MachineRegs, rbMid = rb1 → Reaches onExit pc (A ∗ regsOwn rbMid ∗ B) post) :
    Reaches onExit pc (A ∗ regsOwn rb1 ∗ B) post := h rb1 rfl

private theorem ptsTo_split_at_idx (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (i : Nat) (hi : i < bs.length) (hbnd : bs.length ≤ 64) :
    ptsTo p dq bs =
      (ptsTo p dq (bs.take i) ∗ ptsTo (p + BitVec.ofNat 64 i) dq [bs[i]'hi] ∗
       ptsTo (p + BitVec.ofNat 64 (i + 1)) dq (bs.drop (i + 1))) := by
  have hbs : bs = bs.take i ++ ([bs[i]'hi] ++ bs.drop (i + 1)) := by
    change bs = bs.take i ++ (bs[i]'hi :: bs.drop (i + 1))
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  conv => lhs; rw [hbs]
  rw [AtomSep.ptsTo_append (by simp; omega), AtomSep.ptsTo_append (by simp; omega)]
  have hlen_take : (bs.take i).length = i := by simp [Nat.le_of_lt hi]
  simp only [hlen_take, List.length_singleton, bv64_add_1, ← AtomSep.sepConj_assoc]

private theorem bit_of_byte_eq_leBytesToNat {bs : List (BitVec 8)} {k : Nat}
    (hlen : bs.length = 32) (hk : k < 256) :
    ((bs[k / 8]'(by omega)).toNat / 2 ^ (k % 8)) % 2 = (leBytesToNat bs / 2 ^ k) % 2 := by
  rw [getElem_leBytesToNat_eq bs (k / 8) (by omega)]
  have hp8 : 256 ^ (k / 8) = 2 ^ (8 * (k / 8)) := by
    rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]
  have hmod_div : ∀ (m r : Nat), r < 8 → ((m % 256) / 2 ^ r) % 2 = (m / 2 ^ r) % 2 := by
    intro m r hr
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  rw [hp8, hmod_div _ (k % 8) (by omega), Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.div_add_mod k 8]

private theorem hwBitExtract_eq (b : BitVec 8) {r : Nat} (hr : r < 8) :
    BitVec.setWidth 64 b >>> r &&& 1#64 = BitVec.ofNat 64 ((b.toNat / 2 ^ r) % 2) :=
  bv8_forall_256
    (fun x => ∀ j : Fin 8, BitVec.setWidth 64 x >>> j.val &&& 1#64 = BitVec.ofNat 64 ((x.toNat / 2 ^ j.val) % 2))
    (by decide) b ⟨r, hr⟩

private theorem bv64_sub1_ofNat {x : Nat} (hx1 : 1 ≤ x) (hx2 : x ≤ 256) :
    BitVec.ofNat 64 x - 1#64 = BitVec.ofNat 64 (x - 1) := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  change (2 ^ 64 - 1 + x % 2 ^ 64) % 2 ^ 64 = (x - 1) % 2 ^ 64; omega

private theorem rev_nth_from_14_reaches {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m curEnd : Nat) (iterPtr scalarPtr : BitVec 64) (dq0 dqBs : Dfrac)
    (startIdx : Nat) (bs : List (BitVec 8)) (rbOrig rbMid : MachineRegs)
    (hlt : startIdx + (m + 1) < curEnd) (hend : curEnd ≤ 256) (hlen : bs.length = 32)
    (_hsp_align : rbOrig.sp.toNat % 16 = 0) (hsp_bnd : 16 ≤ rbOrig.sp.toNat)
    (hx0 : rbMid.x0 = iterPtr) (hx1 : rbMid.x1 = BitVec.ofNat 64 (m + 1))
    (hx8 : rbMid.x8 = BitVec.ofNat 64 startIdx) (hx9 : rbMid.x9 = BitVec.ofNat 64 startIdx)
    (hx11 : rbMid.x11 = BitVec.ofNat 64 curEnd) (hsp : rbMid.sp = rbOrig.sp - 16#64)
    (hcsp : rbMid.x19 = rbOrig.x19 ∧ rbMid.x20 = rbOrig.x20 ∧ rbMid.x21 = rbOrig.x21 ∧
      rbMid.x22 = rbOrig.x22 ∧ rbMid.x23 = rbOrig.x23 ∧ rbMid.x24 = rbOrig.x24 ∧
      rbMid.x25 = rbOrig.x25 ∧ rbMid.x26 = rbOrig.x26 ∧ rbMid.x27 = rbOrig.x27 ∧
      rbMid.x28 = rbOrig.x28 ∧ rbMid.simd = rbOrig.simd) :
    Reaches onExit (pl.atomAddr revNthAtom.id + 20#64)
      (CodeAtomLoaded revNthAtom pl ∗ regsOwn rbMid ∗ ptsToU64 iterPtr dq0 scalarPtr ∗
        ptsToU64 (iterPtr + 8#64) .full (BitVec.ofNat 64 startIdx) ∗
        ptsToU64 (iterPtr + 16#64) .full (BitVec.ofNat 64 curEnd) ∗ ptsTo scalarPtr dqBs bs ∗
        ptsTo (rbOrig.sp - 16#64) .full (Arm64.leBytes64 rbOrig.x29 ++ Arm64.leBytes64 rbOrig.x30) ∗
        StackBelow (rbOrig.sp - 16#64) 0)
      (fun pc' => ⌜pc' = rbOrig.x30⌝ ∗ AtomSep.sepExists fun rb' =>
        ⌜AtomSep.CalleeSavedPreserved rbOrig rb'⌝ ∗ regsOwn rb' ∗ StackBelow rbOrig.sp 16 ∗
        ⌜rb'.x0 = BitVec.ofNat 64 ((leBytesToNat bs / 2 ^ (curEnd - (m + 2))) % 2)⌝ ∗
        ptsToU64 iterPtr dq0 scalarPtr ∗ ptsToU64 (iterPtr + 8#64) .full (BitVec.ofNat 64 startIdx) ∗
        ptsToU64 (iterPtr + 16#64) .full (BitVec.ofNat 64 (curEnd - (m + 2))) ∗ ptsTo scalarPtr dqBs bs) := by
  induction m generalizing curEnd rbMid with
  | zero =>
    rw [Nat.zero_add]
    rcases hcsp with ⟨hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hsimd⟩
    have hmid : rbMid = { rbMid with
        x0 := iterPtr, x1 := 1#64, x8 := BitVec.ofNat 64 startIdx, x9 := BitVec.ofNat 64 startIdx,
        x11 := BitVec.ofNat 64 curEnd, x19 := rbOrig.x19, x20 := rbOrig.x20, x21 := rbOrig.x21,
        x22 := rbOrig.x22, x23 := rbOrig.x23, x24 := rbOrig.x24, x25 := rbOrig.x25,
        x26 := rbOrig.x26, x27 := rbOrig.x27, x28 := rbOrig.x28,
        sp := rbOrig.sp - 16#64, simd := rbOrig.simd } := by
      cases rbMid; dsimp only at *
      subst hx0 hx1 hx8 hx9 hx11 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hsp hsimd; rfl
    rw [hmid]; sym_block; sym_branch h18
    · exfalso; have ht := congrArg BitVec.toNat (beq_iff_eq.mp h18); simp only [BitVec.toNat_ofNat] at ht; omega
    · sym_block; sym_branch h28
      · exfalso; simp only [BitVec.le_def, BitVec.toNat_ofNat, decide_eq_true_eq] at h28; omega
      · rw [bv64_sub1_ofNat (by omega) hend]; sym_block; sym_branch h3c
        · exfalso; simp only [BitVec.le_def, BitVec.toNat_ofNat, decide_eq_true_eq] at h3c; omega
        · sym_block; sym_branch h50
          · exfalso; simp only [BitVec.le_def, BitVec.toNat_ofNat, decide_eq_true_eq] at h50; omega
          · rw [bv64_sub1_ofNat (by omega) (by omega), show curEnd - 1 - 1 = curEnd - 2 by omega]
            have hk_lt : curEnd - 2 < 256 := by omega
            have hlsr8 : BitVec.ofNat 64 (curEnd - 2) >>> 3 = BitVec.ofNat 64 ((curEnd - 2) / 8) := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
              change ((curEnd - 2) % 2 ^ 64) / 8 = ((curEnd - 2) / 8) % 2 ^ 64; omega
            rw [hlsr8, ptsTo_split_at_idx scalarPtr dqBs bs ((curEnd - 2) / 8) (by omega) (by omega)]
            sym_block; sym_stack_free
            have hshift : (((curEnd - 2) % 4294967296 &&& 7) % 32) = (curEnd - 2) % 8 := by
              rw [Nat.mod_eq_of_lt (by omega : curEnd - 2 < 4294967296),
                  show (7 : Nat) = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
            sym_ret
            rw [hshift, hwBitExtract_eq _ (by omega), bit_of_byte_eq_leBytesToNat hlen hk_lt]
  | succ m' ih =>
    have hmid : rbMid = { rbMid with
        x0 := iterPtr, x1 := BitVec.ofNat 64 (m' + 2), x8 := BitVec.ofNat 64 startIdx,
        x9 := BitVec.ofNat 64 startIdx, x11 := BitVec.ofNat 64 curEnd, sp := rbOrig.sp - 16#64 } := by
      cases rbMid; dsimp only at hx0 hx1 hx8 hx9 hx11 hsp; subst hx0 hx1 hx8 hx9 hx11 hsp; rfl
    rw [hmid]; sym_block; sym_branch h18
    · exfalso; have ht := congrArg BitVec.toNat (beq_iff_eq.mp h18); simp only [BitVec.toNat_ofNat] at ht; omega
    · sym_block; sym_branch h28
      · exfalso; simp only [BitVec.le_def, BitVec.toNat_ofNat, decide_eq_true_eq] at h28; omega
      · sym_block; sym_branch h34
        · rw [bv64_sub1_ofNat (by omega) hend, bv64_sub1_ofNat (by omega) (by omega)]
          apply reaches_bind_regs; intro rbNext hnext
          rw [← show curEnd - 1 - (m' + 2) = curEnd - (m' + 3) by omega]
          refine Reaches.conseq (by sep_perm) (fun _ => by sep_perm)
            (ih (curEnd - 1) rbNext (by omega) (by omega)
              (by rw [hnext]) (by rw [hnext]; rfl) (by rw [hnext]) (by rw [hnext])
              (by rw [hnext]) (by rw [hnext]) ?_)
          rw [hnext]; dsimp only
          rcases hcsp with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
          refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ?_⟩
          cases hsimd : rbMid.simd; simpa [hsimd] using h11
        · exfalso; have ht := congrArg BitVec.toNat (bne_eq_false_iff_eq.mp h34)
          simp only [BitVec.toNat_ofNat] at ht; omega

theorem scalar_bits_le_rev_nth_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (iterPtr scalarPtr : BitVec 64) (dq0 dqBs : Dfrac) (startIdx endIdx n : Nat) (bs : List (BitVec 8)) :
    AbiCallOk onExit
      (pl.atomAddr rNvXs_NtNtNtCs2kXltWtc1W_4core4iter8adapters3revINtB4_3RevINtNtB6_3map3MapINtNtNtBa_3ops5range5RangejENCNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB1K_6Scalar7bits_le0EENtNtNtB8_6traits8iterator8Iterator3nthB1MAtom.id)
      (CodeAtomLoaded rNvXs_NtNtNtCs2kXltWtc1W_4core4iter8adapters3revINtB4_3RevINtNtB6_3map3MapINtNtNtBa_3ops5range5RangejENCNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB1K_6Scalar7bits_le0EENtNtNtB8_6traits8iterator8Iterator3nthB1MAtom pl)
      (scalarBitsLeRevNthSpec iterPtr scalarPtr dq0 dqBs startIdx endIdx n bs) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [scalarBitsLeRevNthSpec]
  sym_open_inv as ⟨hx0, hx1, hn, hlt, hend, hlen, _hiter_bnd, _hsc_bnd⟩
  have hrb : rb = { rb with x0 := iterPtr, x1 := BitVec.ofNat 64 n } := by
    cases rb; dsimp only at hx0 hx1; subst hx0 hx1; rfl
  rw [hrb]; sym_stack_alloc 16; sym_block to 0x14
  have hcsel : (if decide (BitVec.ofNat 64 startIdx < BitVec.ofNat 64 endIdx) = true then
      BitVec.ofNat 64 startIdx else BitVec.ofNat 64 endIdx) = BitVec.ofNat 64 startIdx := by
    simp [show BitVec.ofNat 64 startIdx < BitVec.ofNat 64 endIdx by
      rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega]
  rw [hcsel]; apply reaches_bind_regs; intro rbMid hmid
  have hn_eq : n = (n - 1) + 1 := by omega
  rw [show endIdx - (n + 1) = endIdx - ((n - 1) + 2) by omega]
  refine Reaches.conseq (by sep_perm) (fun _ => by sep_perm)
    (rev_nth_from_14_reaches (n - 1) endIdx iterPtr scalarPtr dq0 dqBs startIdx bs
      { rb with x0 := iterPtr, x1 := BitVec.ofNat 64 n } rbMid (by omega) hend hlen hsp hsp_bound
      (by rw [hmid]) (by rw [hmid]; dsimp only; rw [← hn_eq]) (by rw [hmid])
      (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) ?_)
  rw [hmid]; dsimp only; refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  cases rb.simd; rfl

#derive_fn_specs sym "_RNvXs_NtNtNtCs2kXltWtc1W_4core4iter8adapters3revINtB4_3RevINtNtB6_3map3MapINtNtNtBa_3ops5range5RangejENCNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB1K_6Scalar7bits_le0EENtNtNtB8_6traits8iterator8Iterator3nthB1M_"
  from scalar_bits_le_rev_nth_atom_ok as scalar_bits_le_rev_nth_sym_ok

end LibsignalBinary.Proofs.Crypto.Curve25519.ScalarRecode

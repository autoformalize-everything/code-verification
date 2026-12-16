/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.VDec
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.Curve25519
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards

/-!
# Shared Pure NAF, Straus Group-Law, & Layout Helpers (`EdwardsMulNafBase`)

Pure bit-window extraction, width-5 / width-8 signed NAF digit invariants, Straus double-scalar
group-law lemmas, `BitVec 8` dispatch lemmas, and `ptsTo` layout helpers for the VDec proof of
`EdwardsPoint::vartime_double_scalar_mul_basepoint` (`EdwardsMulVartime`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulNafBase

open AtomSep (
  SepProp Dfrac Entails ptsTo ptsToUninit ptsToU64 ptsToU128 sepConj_assoc
)
open AtomSep.ObjLink (LinkPlacement RODataAtomLoaded)
open VerifiedLibraries.Common (
  EdPoint edBasepoint edOnCurve edAdd edSub edNeg edSmul leBytesToNat
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  fe51One fe51Bytes word64OfBytesLE_testBit_of_lt64
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  ProjNiels51 AffineNiels51 length_projNiels51Bytes length_affineNiels51Bytes
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  ProjNielsNafTable8 AffineNielsNafTable64 projNielsTableBytes affineNielsTableBytes
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath (
  edZSmul nafEval edOnCurve_edZSmul edZSmul_double edZSmul_add edZSmul_neg edZSmul_eq_edSmul
  bv128_extract_lo bv128_extract_hi list_len32_expand length_flatMap_const lanon_0Atom_bytes_eq bv8_forall_256
)
open LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards (
  edOnCurve_edBasepoint edOnCurve_edAdd edAdd_comm edAdd_assoc
)
open LibsignalBinary.Generated.Crypto (
  lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom
  lanon_77ec82538d828664b8f09b792e1c0ea0_36Atom
)

/-! ## 1. Pure NAF Digit Predicates, `nafEval` Lemmas, & Finite Exhaustion -/

/-- Valid signed NAF digit of width `w`: either `0` or an odd integer with `1 ≤ |d| < halfBound`. -/
@[expose] def ValidNafDigit (halfBound : Nat) (d : BitVec 8) : Prop :=
  d = 0#8 ∨ (d.toInt.natAbs % 2 = 1 ∧ 1 ≤ d.toInt.natAbs ∧ d.toInt.natAbs < halfBound)

instance instDecidableValidNafDigit (hb : Nat) (d : BitVec 8) : Decidable (ValidNafDigit hb d) := by
  unfold ValidNafDigit; infer_instance

theorem nat_forall_bound (B : Nat) (P : Nat → Prop) [∀ n, Decidable (P n)]
    (h : B ≤ 272 ∧ ∀ (hi : Fin 17) (lo : Fin 16), hi.val * 16 + lo.val < B → P (hi.val * 16 + lo.val)) :
    ∀ n, n < B → P n := fun n hn => by
  have h1 := h.2 ⟨n / 16, by omega⟩ ⟨n % 16, Nat.mod_lt _ (by decide)⟩ (by dsimp; omega)
  rwa [show n / 16 * 16 + n % 16 = n by omega] at h1

theorem getD_replicate_zero (n k : Nat) : (List.replicate n 0#8).getD k 0#8 = 0#8 := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => cases k with | zero => rfl | succ k' => exact ih k'

theorem nafEval_set_of_getD_zero (ds : List (BitVec 8)) (pos : Nat) (d : BitVec 8)
    (hpos : pos < ds.length) (hz : ds.getD pos 0#8 = 0#8) :
    nafEval (ds.set pos d) = nafEval ds + d.toInt * (2 ^ pos : Int) := by
  induction ds generalizing pos with
  | nil => simp at hpos
  | cons a tl ih =>
    cases pos with
    | zero =>
      have ha : a = 0#8 := by simpa [List.getD] using hz
      subst ha; simp [nafEval, Int.add_comm]
    | succ p =>
      have hzt : tl.getD p 0#8 = 0#8 := by simpa [List.getD] using hz
      simp only [List.set_cons_succ, nafEval, ih p (by simpa using hpos) hzt]
      rw [Int.pow_succ]; grind

theorem nafEval_drop_step (ds : List (BitVec 8)) (idx : Nat) (h : idx < ds.length) :
    nafEval (ds.drop idx) = (ds.getD idx 0#8).toInt + 2 * nafEval (ds.drop (idx + 1)) := by
  have hgd : ds.getD idx 0#8 = ds[idx] := by simp [List.getD, List.getElem?_eq_getElem h]
  rw [List.drop_eq_getElem_cons h, hgd]; rfl

theorem naf_set_props {hb pos : Nat} {ds : List (BitVec 8)} {d : BitVec 8}
    (hlen : ds.length = 256) (hpos : pos < 256) (hd : ValidNafDigit hb d)
    (hval : ∀ j < 256, ValidNafDigit hb (ds.getD j 0#8))
    (hzero : ∀ j, pos ≤ j → j < 256 → ds.getD j 0#8 = 0#8) :
    (ds.set pos d).length = 256 ∧
    (∀ j < 256, ValidNafDigit hb ((ds.set pos d).getD j 0#8)) ∧
    (∀ j, pos + 1 ≤ j → j < 256 → (ds.set pos d).getD j 0#8 = 0#8) := by
  refine ⟨by simp [hlen], fun j hj => ?_, fun j hge hj => ?_⟩
  · by_cases heq : j = pos
    · subst heq; simpa [List.getD, List.getElem?_set_self (by omega : j < ds.length)] using hd
    · simp only [List.getD, List.getElem?_set_ne (Ne.symm heq)]; exact hval j hj
  · simp only [List.getD, List.getElem?_set_ne (show pos ≠ j by omega)]
    exact hzero j (by omega) hj

theorem naf_odd_exit_eval {N pos w carry carry' : Nat} {ds : List (BitVec 8)}
    (hN : N < 2 ^ 255) (hge : 256 - w ≤ pos) (hw : 1 ≤ w) (hw8 : w ≤ 8) (hc : carry ≤ 1)
    (hinv : nafEval ds + ((N / 2 ^ (pos + w) + carry' : Nat) : Int) * (2 ^ (pos + w) : Int) = (N : Int))
    (hc_hi : (N / 2 ^ pos) % 2 ^ w + carry ≤ 2 ^ (w - 1) → carry' = 0) :
    nafEval ds = (N : Int) := by
  have hdiv0 : N / 2 ^ (pos + w) = 0 :=
    Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hN (Nat.pow_le_pow_right (by decide) (by omega)))
  have hq : N / 2 ^ pos < 2 ^ (w - 1) := by
    apply Nat.div_lt_of_lt_mul
    rw [← Nat.pow_add]
    exact Nat.lt_of_lt_of_le hN (Nat.pow_le_pow_right (by decide) (by omega))
  have hlt2w : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  have hmod : (N / 2 ^ pos) % 2 ^ w = N / 2 ^ pos := Nat.mod_eq_of_lt (by omega)
  have hc0 : carry' = 0 := hc_hi (by omega)
  rw [hdiv0, hc0] at hinv; simpa using hinv

theorem naf_byte_eq_zero_of_zext32 {bs : List (BitVec 8)} {idx : Nat}
    (hidx : idx < bs.length) (hz : (bs[idx]'hidx).zeroExtend 32 = 0#32) :
    bs.getD idx 0#8 = 0#8 := by
  have h0 : bs[idx]'hidx = 0#8 := by bv_omega
  simp [List.getD, List.getElem?_eq_getElem hidx, h0]

/-! ## 2. 32-Byte Scalar Word Unpacking & Bit-Window Extraction -/

private theorem leBytes64_pack8 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    Arm64.leBytes64 (Arm64.word64OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0) =
      [b0, b1, b2, b3, b4, b5, b6, b7] := by
  unfold Arm64.leBytes64 Arm64.word64OfBytesLE Arm64.word32OfBytesLE
  dsimp only [Nat.zero_add, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_bits

private theorem leBytes64_word64OfBytesLE {bs : List (BitVec 8)} (off : Nat)
    (hoff : off + 8 ≤ bs.length) :
    Arm64.leBytes64 (Arm64.word64OfBytesLE bs off) = (bs.drop off).take 8 := by
  have hlen : ((bs.drop off).take 8).length = 8 := by simp; omega
  rcases h : (bs.drop off).take 8 with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3,
    _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (rw [h] at hlen; simp at hlen)
  have hg (k : Nat) (hk : k < 8) : bs.getD (off + k) 0#8 = [b0, b1, b2, b3, b4, b5, b6, b7][k] := by
    have hlt : off + k < bs.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    simpa [List.getElem_take, List.getElem_drop] using
      (congrArg (fun l => l[k]?) h) |> fun he => by simpa [List.getElem?_eq_getElem, hlt, hk] using he
  have hw : Arm64.word64OfBytesLE bs off = Arm64.word64OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0 := by
    unfold Arm64.word64OfBytesLE Arm64.word32OfBytesLE
    simp only [Nat.zero_add, show off + 4 + 1 = off + 5 by omega,
      show off + 4 + 2 = off + 6 by omega, show off + 4 + 3 = off + 7 by omega]
    rw [← Nat.add_zero off, hg 0 (by decide), hg 1 (by decide), hg 2 (by decide), hg 3 (by decide),
        hg 4 (by decide), hg 5 (by decide), hg 6 (by decide), hg 7 (by decide)]; rfl
  rw [hw, leBytes64_pack8]

theorem ptsTo_scalar32_u128_pair (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hlen : bs.length = 32) :
    ptsTo ptr dq bs =
      (ptsToU128 ptr dq (Arm64.word64OfBytesLE bs 8 ++ Arm64.word64OfBytesLE bs 0) ∗
       ptsToU128 (ptr + 16#64) dq (Arm64.word64OfBytesLE bs 24 ++ Arm64.word64OfBytesLE bs 16)) := by
  have hbs : bs = (bs.drop 0).take 8 ++ ((bs.drop 8).take 8 ++ ((bs.drop 16).take 8 ++ (bs.drop 24).take 8)) := by
    rcases list_len32_expand hlen with
      ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
       b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, rfl⟩
    rfl
  rw [AtomSep.ptsToU128_split64 ptr, AtomSep.ptsToU128_split64 (ptr + 16#64)]
  simp only [bv128_extract_lo, bv128_extract_hi]
  conv => lhs; rw [hbs, ← leBytes64_word64OfBytesLE 0 (by omega), ← leBytes64_word64OfBytesLE 8 (by omega),
                   ← leBytes64_word64OfBytesLE 16 (by omega), ← leBytes64_word64OfBytesLE 24 (by omega)]
  dsimp only [ptsToU64]
  iterate 3 (rw [AtomSep.ptsTo_append (by simp), AtomSep.length_leBytes64])
  simp only [BitVec.add_assoc, AtomSep.sepConj_assoc]; rfl

private theorem word5_getLsbD {bs : List (BitVec 8)} (hlen : bs.length = 32)
    (hlt : leBytesToNat bs < 2 ^ 255) (q k : Nat) (hq : q ≤ 4) (hk : k < 64) :
    ([Arm64.word64OfBytesLE bs 0, Arm64.word64OfBytesLE bs 8,
      Arm64.word64OfBytesLE bs 16, Arm64.word64OfBytesLE bs 24, 0#64].getD q 0#64).getLsbD k =
      (leBytesToNat bs).testBit (64 * q + k) := by
  have hbit (i : Nat) (hi : i < 4) :
      (Arm64.word64OfBytesLE bs (8 * i)).getLsbD k = (leBytesToNat bs).testBit (64 * i + k) := by
    simpa [BitVec.getLsbD, show 8 * (8 * i) + k = 64 * i + k by omega] using
      word64OfBytesLE_testBit_of_lt64 (bs := bs) (8 * i) k (by omega) hk
  rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4) with rfl | rfl | rfl | rfl | rfl
  · exact hbit 0 (by decide)
  · exact hbit 1 (by decide)
  · exact hbit 2 (by decide)
  · exact hbit 3 (by decide)
  · dsimp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    rw [BitVec.getLsbD_zero]; symm
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem bv64_eq_ofNat_mod_pow {v : BitVec 64} {N pos w : Nat} (_hw : w ≤ 8)
    (hbits : ∀ b < w, v.getLsbD b = (N.testBit (pos + b)))
    (hhi : ∀ b, w ≤ b → b < 64 → v.getLsbD b = false) :
    v = BitVec.ofNat 64 ((N / 2 ^ pos) % 2 ^ w) := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb64
  rw [BitVec.getLsbD_ofNat]; simp only [hb64, decide_true, Bool.true_and, Nat.testBit_mod_two_pow]
  by_cases hbw : b < w
  · simp only [hbw, decide_true, Bool.true_and, Nat.testBit_div_two_pow, Nat.add_comm b pos]; exact hbits b hbw
  · simp only [hbw, decide_false, Bool.false_and]; exact hhi b (by omega) hb64

theorem shift_mod64_of_pos {pos : Nat} (hpos : pos < 256) :
    (BitVec.ofNat 64 pos).toNat % 64 = pos % 64 := by
  revert pos; apply nat_forall_bound 256; decide

theorem neg_shift_mod64_of_pos {pos : Nat} (hpos : pos < 256) (hr : 0 < pos % 64) :
    (0#64 - BitVec.ofNat 64 pos).toNat % 64 = 64 - (pos % 64) := by
  revert pos; apply nat_forall_bound 256; decide

theorem addr_off_word_pos {pos : Nat} (hpos : pos < 256) :
    (BitVec.ofNat 64 pos >>> 6) <<< 3 = BitVec.ofNat 64 ((pos / 64) * 8) := by
  revert pos; apply nat_forall_bound 256; decide

theorem extract_single_word_bits {bs : List (BitVec 8)} (hlen : bs.length = 32)
    (hlt : leBytesToNat bs < 2 ^ 255) (pos w : Nat) (hpos : pos < 256)
    (hfit : pos % 64 + w ≤ 64) (b : Nat) (hb : b < w) :
    (([Arm64.word64OfBytesLE bs 0, Arm64.word64OfBytesLE bs 8,
       Arm64.word64OfBytesLE bs 16, Arm64.word64OfBytesLE bs 24, 0#64].getD (pos / 64) 0#64) >>>
      ((BitVec.ofNat 64 pos).toNat % 64)).getLsbD b =
      (leBytesToNat bs).testBit (pos + b) := by
  rw [shift_mod64_of_pos hpos, BitVec.getLsbD_ushiftRight]
  have hw := word5_getLsbD hlen hlt (pos / 64) (pos % 64 + b) (by omega) (by omega)
  rw [show pos + b = 64 * (pos / 64) + (pos % 64 + b) by omega, ← hw]

theorem extract_seam_word_bits {bs : List (BitVec 8)} (hlen : bs.length = 32)
    (hlt : leBytesToNat bs < 2 ^ 255) (pos : Nat) (hpos : pos < 256)
    (hr : 56 ≤ pos % 64) (b : Nat) (hb : b < 8) :
    ((([Arm64.word64OfBytesLE bs 0, Arm64.word64OfBytesLE bs 8,
        Arm64.word64OfBytesLE bs 16, Arm64.word64OfBytesLE bs 24, 0#64].getD (pos / 64 + 1) 0#64) <<<
       ((0#64 - BitVec.ofNat 64 pos).toNat % 64)) |||
     (([Arm64.word64OfBytesLE bs 0, Arm64.word64OfBytesLE bs 8,
        Arm64.word64OfBytesLE bs 16, Arm64.word64OfBytesLE bs 24, 0#64].getD (pos / 64) 0#64) >>>
       ((BitVec.ofNat 64 pos).toNat % 64))).getLsbD b =
      (leBytesToNat bs).testBit (pos + b) := by
  have hmod64 : pos % 64 < 64 := Nat.mod_lt pos (by decide)
  rw [shift_mod64_of_pos hpos, neg_shift_mod64_of_pos hpos (by omega),
      BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  have hb64 : b < 64 := by omega
  by_cases hlow : b < 64 - pos % 64
  · simp only [hb64, hlow, decide_true, Bool.not_true, Bool.false_and, Bool.true_and, Bool.false_or]
    rw [word5_getLsbD hlen hlt (pos / 64) (pos % 64 + b) (by omega) (by omega)]; congr 1; omega
  · have hhi_false :
        ([Arm64.word64OfBytesLE bs 0, Arm64.word64OfBytesLE bs 8,
          Arm64.word64OfBytesLE bs 16, Arm64.word64OfBytesLE bs 24, 0#64].getD (pos / 64) 0#64).getLsbD
          (pos % 64 + b) = false := by
      simp only [BitVec.getLsbD]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by decide) (by omega)))
    simp only [hb64, hlow, decide_true, decide_false, Bool.not_false, Bool.true_and, hhi_false, Bool.or_false]
    rw [word5_getLsbD hlen hlt (pos / 64 + 1) (b - (64 - pos % 64)) (by omega) (by omega)]; congr 1; omega

theorem mask5_eq_window {v : BitVec 64} {N pos : Nat}
    (hb : ∀ b < 5, v.getLsbD b = (N.testBit (pos + b))) :
    v &&& 0x1f#64 = BitVec.ofNat 64 ((N / 2 ^ pos) % 32) := by
  refine bv64_eq_ofNat_mod_pow (w := 5) (by decide) (fun b hlt5 => ?_) (fun b hge5 hlt64 => ?_)
  · rw [BitVec.getLsbD_and, nat_forall_bound 5 (fun n => (0x1f#64 : BitVec 64).getLsbD n = true)
        (by decide) b hlt5, Bool.and_true]
    exact hb b hlt5
  · rw [BitVec.getLsbD_and, nat_forall_bound 64 (fun n => 5 ≤ n → (0x1f#64 : BitVec 64).getLsbD n = false)
        (by decide) b hlt64 hge5, Bool.and_false]

theorem uxtb8_eq_window {v : BitVec 64} {N pos : Nat}
    (hb : ∀ b < 8, v.getLsbD b = (N.testBit (pos + b))) :
    BitVec.zeroExtend 64 (v.truncate 8) = BitVec.ofNat 64 ((N / 2 ^ pos) % 256) := by
  refine bv64_eq_ofNat_mod_pow (w := 8) (by decide) (fun b hlt8 => ?_) (fun b hge8 hlt64 => ?_)
  · rw [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
    simp [show b < 64 by omega, hlt8]; exact hb b hlt8
  · rw [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
    simp [hlt64, show ¬ (b < 8) by omega]

/-! ## 3. Width-5 & Width-8 NAF Arithmetic & Branch Lemmas -/

theorem even_naf_div_step (N pos carry : Nat) (hc : carry ≤ 1)
    (heven : ((N / 2 ^ pos) + carry) % 2 = 0) :
    ((N / 2 ^ pos + carry : Nat) : Int) * (2 ^ pos : Int) =
      ((N / 2 ^ (pos + 1) + carry : Nat) : Int) * (2 ^ (pos + 1) : Int) := by
  have hdiv : N / 2 ^ (pos + 1) = (N / 2 ^ pos) / 2 := by rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
  rw [hdiv, Int.pow_succ,
      show ((N / 2 ^ pos + carry : Nat) : Int) = 2 * (((N / 2 ^ pos) / 2 + carry : Nat) : Int) by omega]
  grind

theorem odd_naf_div_step (N pos w carry carry' : Nat) (d : BitVec 8)
    (hd : d.toInt + (2 ^ w : Int) * (carry' : Int) = (((N / 2 ^ pos) % 2 ^ w + carry : Nat) : Int)) :
    ((N / 2 ^ pos + carry : Nat) : Int) * (2 ^ pos : Int) =
      d.toInt * (2 ^ pos : Int) +
      ((N / 2 ^ (pos + w) + carry' : Nat) : Int) * (2 ^ (pos + w) : Int) := by
  have hdiv : N / 2 ^ (pos + w) = (N / 2 ^ pos) / 2 ^ w := by rw [Nat.pow_add, ← Nat.div_div_eq_div_mul]
  have hmod : N / 2 ^ pos = 2 ^ w * ((N / 2 ^ pos) / 2 ^ w) + (N / 2 ^ pos) % 2 ^ w :=
    (Nat.div_add_mod (N / 2 ^ pos) (2 ^ w)).symm
  have hlin : ((N / 2 ^ pos + carry : Nat) : Int) =
      d.toInt + (2 ^ w : Int) * ((N / 2 ^ (pos + w) + carry' : Nat) : Int) := by
    rw [hdiv]
    have hnat : (N / 2 ^ pos + carry : Nat) =
        2 ^ w * ((N / 2 ^ pos) / 2 ^ w) + ((N / 2 ^ pos) % 2 ^ w + carry) := by omega
    rw [hnat, Int.natCast_add, Int.natCast_mul, Int.natCast_pow, ← hd]; grind
  rw [hlin, Int.pow_add]; grind

@[expose] def naf5Digit (buf : Nat) : BitVec 8 :=
  ((if 15 < buf then 0xffffffe0#32 else 0#32) + (BitVec.ofNat 64 buf).truncate 32).truncate 8

@[expose] def naf5Carry (buf : Nat) : Nat := if 15 < buf then 1 else 0

@[expose] def naf8Digit (buf : Nat) : BitVec 8 := (BitVec.ofNat 64 buf).truncate 8

@[expose] def naf8Carry (buf : Nat) : Nat := if 127 < buf then 1 else 0

theorem naf5_odd_props {buf : Nat} (hbuf : buf < 33) (hodd : buf % 2 = 1) :
    naf5Carry buf ≤ 1 ∧ ValidNafDigit 16 (naf5Digit buf) ∧
    (naf5Digit buf).toInt + 32 * (naf5Carry buf : Int) = (buf : Int) ∧
    (buf ≤ 16 → naf5Carry buf = 0) := by
  revert buf; apply nat_forall_bound 33; decide

theorem naf8_odd_props {buf : Nat} (hbuf : buf < 257) (hodd : buf % 2 = 1) :
    naf8Carry buf ≤ 1 ∧ ValidNafDigit 128 (naf8Digit buf) ∧
    (naf8Digit buf).toInt + 256 * (naf8Carry buf : Int) = (buf : Int) ∧
    (buf ≤ 128 → naf8Carry buf = 0) := by
  revert buf; apply nat_forall_bound 257; decide

theorem naf5_ir_step {buf : Nat} (hbuf : buf < 33) :
    (Arm64.ConditionHolds .HI (AtomSep.subPState (BitVec.ofNat 64 buf) 0xf#64) = decide (15 < buf)) ∧
    ((if Arm64.ConditionHolds .LS (AtomSep.subPState (BitVec.ofNat 64 buf) 0xf#64) then 0#32 else 0#32 + 1#32).zeroExtend 64 =
      BitVec.ofNat 64 (naf5Carry buf)) ∧
    (((if Arm64.ConditionHolds .HI (AtomSep.subPState (BitVec.ofNat 64 buf) 0xf#64) then
        (BitVec.zeroExtend 64 (0xffffffe0#32 : BitVec 32)).truncate 32 else 0#32) +
      (BitVec.ofNat 64 buf).truncate 32).truncate 8 = naf5Digit buf) := by
  revert buf; apply nat_forall_bound 33; decide

theorem naf8_ir_carry {buf : Nat} (hbuf : buf < 257) :
    (if Arm64.ConditionHolds .LS (AtomSep.subPState (BitVec.ofNat 64 buf) 0x7f#64) then 0#32 else 0#32 + 1#32).zeroExtend 64 =
      BitVec.ofNat 64 (naf8Carry buf) := by
  revert buf; apply nat_forall_bound 257; decide

theorem naf_bit0_iff {buf : Nat} (hbuf : buf < 257) :
    ((BitVec.ofNat 64 buf).getLsbD 0 = true ↔ buf % 2 = 1) ∧
    ((BitVec.ofNat 64 buf).getLsbD 0 = false ↔ buf % 2 = 0) := by
  revert buf; apply nat_forall_bound 257; decide

theorem pos_cc_lt59_iff {pos : Nat} (hpos : pos < 256) :
    (Arm64.ConditionHolds .CC (AtomSep.subPState (BitVec.ofNat 64 pos &&& 0x3f#64) 0x3b#64) = true ↔ pos % 64 < 59) ∧
    (Arm64.ConditionHolds .CC (AtomSep.subPState (BitVec.ofNat 64 pos &&& 0x3f#64) 0x3b#64) = false ↔ 59 ≤ pos % 64) := by
  revert pos; apply nat_forall_bound 256; decide

theorem pos_cc_lt56_iff {pos : Nat} (hpos : pos < 256) :
    (Arm64.ConditionHolds .CC (AtomSep.subPState (BitVec.ofNat 64 pos &&& 0x3f#64) 0x38#64) = true ↔ pos % 64 < 56) ∧
    (Arm64.ConditionHolds .CC (AtomSep.subPState (BitVec.ofNat 64 pos &&& 0x3f#64) 0x38#64) = false ↔ 56 ≤ pos % 64) := by
  revert pos; apply nat_forall_bound 256; decide

theorem pos_ne_256_iff {pos : Nat} (hpos : pos < 256) :
    (Arm64.ConditionHolds .NE (AtomSep.subPState (BitVec.ofNat 64 pos + 1#64) 0x100#64) = true ↔ pos + 1 < 256) ∧
    (Arm64.ConditionHolds .NE (AtomSep.subPState (BitVec.ofNat 64 pos + 1#64) 0x100#64) = false ↔ pos = 255) := by
  revert pos; apply nat_forall_bound 256; decide

theorem pos_cc_lt251_iff {pos : Nat} (hpos : pos < 256) :
    (Arm64.ConditionHolds .CC (AtomSep.subPState (BitVec.ofNat 64 pos) 0xfb#64) = true ↔ pos < 251) ∧
    (Arm64.ConditionHolds .CC (AtomSep.subPState (BitVec.ofNat 64 pos) 0xfb#64) = false ↔ 251 ≤ pos) := by
  revert pos; apply nat_forall_bound 256; decide

theorem pos_cc_lt248_iff {pos : Nat} (hpos : pos < 256) :
    (Arm64.ConditionHolds .CC (AtomSep.subPState (BitVec.ofNat 64 pos) 0xf8#64) = true ↔ pos < 248) ∧
    (Arm64.ConditionHolds .CC (AtomSep.subPState (BitVec.ofNat 64 pos) 0xf8#64) = false ↔ 248 ≤ pos) := by
  revert pos; apply nat_forall_bound 256; decide

/-! ## 4. Straus Group-Law & `BitVec 8` Digit-Dispatch Lemmas -/

theorem length_projNielsNaf8 {ns : List ProjNiels51} {P : EdPoint}
    (h : ProjNielsNafTable8 ns P) : (projNielsTableBytes ns).length = 1280 := by
  unfold projNielsTableBytes
  rw [length_flatMap_const _ _ 160 (fun _ _ => length_projNiels51Bytes _), h.1]

theorem length_affineNielsNaf64 {ns : List AffineNiels51} {P : EdPoint}
    (h : AffineNielsNafTable64 ns P) : (affineNielsTableBytes ns).length = 7680 := by
  unfold affineNielsTableBytes
  rw [length_flatMap_const _ _ 120 (fun _ _ => length_affineNiels51Bytes _), h.1]

theorem straus_double_eq (zA zB : Int) {P : EdPoint} (honP : edOnCurve P = true) :
    edAdd (edAdd (edZSmul zA P) (edZSmul zB edBasepoint))
          (edAdd (edZSmul zA P) (edZSmul zB edBasepoint)) =
    edAdd (edZSmul (2 * zA) P) (edZSmul (2 * zB) edBasepoint) := by
  have hA := edOnCurve_edZSmul zA honP
  have hB := edOnCurve_edZSmul zB edOnCurve_edBasepoint
  rw [edAdd_assoc hA hB (edOnCurve_edAdd hA hB),
      ← edAdd_assoc hB hA hB, edAdd_comm (edZSmul zB edBasepoint) (edZSmul zA P),
      edAdd_assoc hA hB hB, ← edAdd_assoc hA hA (edOnCurve_edAdd hB hB),
      edZSmul_double zA honP, edZSmul_double zB edOnCurve_edBasepoint]

private theorem ed_signed_step {isNeg : Bool} {j : Nat} {d : BitVec 8} {Q R : EdPoint}
    (honR : edOnCurve R = true) (hj : 2 * j + 1 < 2 ^ 256)
    (hd : (if isNeg then -((2 * j + 1 : Nat) : Int) else ((2 * j + 1 : Nat) : Int)) = d.toInt) :
    (if isNeg then edSub else edAdd) Q (edSmul (2 * j + 1) R) = edAdd Q (edZSmul d.toInt R) := by
  cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte] at hd ⊢
  · rw [← edZSmul_eq_edSmul hj honR, hd]
  · change edAdd Q (edNeg (edSmul (2 * j + 1) R)) = _
    rw [← edZSmul_eq_edSmul hj honR, ← edZSmul_neg _ honR, hd]

theorem straus_a_step (isNeg : Bool) (zA zB : Int) (j : Nat) (d : BitVec 8) {P : EdPoint}
    (honP : edOnCurve P = true) (hj : 2 * j + 1 < 2 ^ 256)
    (hd : (if isNeg then -((2 * j + 1 : Nat) : Int) else ((2 * j + 1 : Nat) : Int)) = d.toInt) :
    (if isNeg then edSub else edAdd) (edAdd (edZSmul zA P) (edZSmul zB edBasepoint)) (edSmul (2 * j + 1) P) =
    edAdd (edZSmul (d.toInt + zA) P) (edZSmul zB edBasepoint) := by
  rw [ed_signed_step honP hj hd, edAdd_comm (edZSmul zA P),
      edAdd_assoc (edOnCurve_edZSmul zB edOnCurve_edBasepoint) (edOnCurve_edZSmul zA honP)
        (edOnCurve_edZSmul d.toInt honP),
      ← edZSmul_add zA d.toInt honP, Int.add_comm zA d.toInt, edAdd_comm (edZSmul zB edBasepoint)]

theorem straus_b_step (isNeg : Bool) (zA zB : Int) (j : Nat) (d : BitVec 8) {P : EdPoint}
    (honP : edOnCurve P = true) (hj : 2 * j + 1 < 2 ^ 256)
    (hd : (if isNeg then -((2 * j + 1 : Nat) : Int) else ((2 * j + 1 : Nat) : Int)) = d.toInt) :
    (if isNeg then edSub else edAdd) (edAdd (edZSmul zA P) (edZSmul zB edBasepoint)) (edSmul (2 * j + 1) edBasepoint) =
    edAdd (edZSmul zA P) (edZSmul (d.toInt + zB) edBasepoint) := by
  rw [ed_signed_step edOnCurve_edBasepoint hj hd,
      edAdd_assoc (edOnCurve_edZSmul zA honP) (edOnCurve_edZSmul zB edOnCurve_edBasepoint)
        (edOnCurve_edZSmul d.toInt edOnCurve_edBasepoint),
      ← edZSmul_add zB d.toInt edOnCurve_edBasepoint, Int.add_comm zB d.toInt]

/-- Encodes the compiler's `cmp w, #0; cinc w1, wzr, gt; cinv w2, w1, mi` 3-way sign tag (`0`, `1`, `0xff`). -/
@[expose] def signTag32 (d : BitVec 8) : BitVec 32 :=
  let s := (d.signExtend 64).truncate 32
  let f := AtomSep.subPState s 0#32
  let c1 := if Arm64.ConditionHolds .LE f then 0#32 else 0#32 + 1#32
  if Arm64.ConditionHolds .PL f then c1 else ~~~0#32

theorem signTag32_dispatch (d : BitVec 8) :
    (Arm64.ConditionHolds .EQ (AtomSep.logicalPState (signTag32 d &&& 0xff#32)) = true ↔ d = 0#8) ∧
    (Arm64.ConditionHolds .NE (AtomSep.logicalPState (signTag32 d &&& 0xff#32)) = true ↔ d ≠ 0#8) ∧
    (d ≠ 0#8 →
      (Arm64.ConditionHolds .NE (AtomSep.subPState ((signTag32 d &&& 0xff#32).zeroExtend 64 |>.truncate 32) 1#32) = false ↔ 0 < d.toInt) ∧
      (Arm64.ConditionHolds .NE (AtomSep.subPState ((signTag32 d &&& 0xff#32).zeroExtend 64 |>.truncate 32) 1#32) = true ↔ d.toInt < 0)) := by
  revert d; apply bv8_forall_256; decide

theorem naf5_pos_vdec (d : BitVec 8) (hval : ValidNafDigit 16 d) (hpos : 0 < d.toInt) :
    (d.toInt.natAbs - 1) / 2 < 8 ∧ ((2 * ((d.toInt.natAbs - 1) / 2) + 1 : Nat) : Int) = d.toInt ∧
    Arm64.ConditionHolds .CS (AtomSep.subPState ((d.signExtend 64).truncate 32) 0x10#32) = false ∧
    (d.signExtend 64 >>> 1) * 160#64 = BitVec.ofNat 64 (((d.toInt.natAbs - 1) / 2) * 160) := by
  revert d; apply bv8_forall_256; decide

theorem naf5_neg_vdec (d : BitVec 8) (hval : ValidNafDigit 16 d) (hneg : d.toInt < 0) :
    (d.toInt.natAbs - 1) / 2 < 8 ∧ -((2 * ((d.toInt.natAbs - 1) / 2) + 1 : Nat) : Int) = d.toInt ∧
    Arm64.ConditionHolds .CS (AtomSep.subPState ((0#32 - (d.signExtend 64).truncate 32) &&& 0xff#32) 0x10#32) = false ∧
    (Arm64.evalBitfield .W64 .SBFM 0#64 (BitVec.zeroExtend 64 (0#32 - (d.signExtend 64).truncate 32)) 0 7 >>> 1) * 160#64 =
      BitVec.ofNat 64 (((d.toInt.natAbs - 1) / 2) * 160) := by
  revert d; apply bv8_forall_256; decide

theorem naf8_pos_vdec (d : BitVec 8) (hval : ValidNafDigit 128 d) (hpos : 0 < d.toInt) :
    (d.toInt.natAbs - 1) / 2 < 64 ∧ ((2 * ((d.toInt.natAbs - 1) / 2) + 1 : Nat) : Int) = d.toInt ∧
    (d.signExtend 64).getLsbD 31 = false ∧
    (d.signExtend 64 >>> 1) * 120#64 = BitVec.ofNat 64 (((d.toInt.natAbs - 1) / 2) * 120) := by
  revert d; apply bv8_forall_256; decide

theorem naf8_neg_vdec (d : BitVec 8) (hval : ValidNafDigit 128 d) (hneg : d.toInt < 0) :
    (d.toInt.natAbs - 1) / 2 < 64 ∧ -((2 * ((d.toInt.natAbs - 1) / 2) + 1 : Nat) : Int) = d.toInt ∧
    (BitVec.zeroExtend 64 (0#32 - (d.signExtend 64).truncate 32)).getLsbD 7 = false ∧
    (Arm64.evalBitfield .W64 .SBFM 0#64 (BitVec.zeroExtend 64 (0#32 - (d.signExtend 64).truncate 32)) 0 7 >>> 1) * 120#64 =
      BitVec.ofNat 64 (((d.toInt.natAbs - 1) / 2) * 120) := by
  revert d; apply bv8_forall_256; decide

/-! ## 5. Layout & ROData Helpers -/

theorem ptsTo_zero256_16le128 (p : BitVec 64) :
    (ptsTo p .full (Arm64.leBytes128 0#128) ∗ ptsTo (p + 16#64) .full (Arm64.leBytes128 0#128) ∗
     ptsTo (p + 32#64) .full (Arm64.leBytes128 0#128) ∗ ptsTo (p + 48#64) .full (Arm64.leBytes128 0#128) ∗
     ptsTo (p + 64#64) .full (Arm64.leBytes128 0#128) ∗ ptsTo (p + 80#64) .full (Arm64.leBytes128 0#128) ∗
     ptsTo (p + 96#64) .full (Arm64.leBytes128 0#128) ∗ ptsTo (p + 112#64) .full (Arm64.leBytes128 0#128) ∗
     ptsTo (p + 128#64) .full (Arm64.leBytes128 0#128) ∗ ptsTo (p + 144#64) .full (Arm64.leBytes128 0#128) ∗
     ptsTo (p + 160#64) .full (Arm64.leBytes128 0#128) ∗ ptsTo (p + 176#64) .full (Arm64.leBytes128 0#128) ∗
     ptsTo (p + 192#64) .full (Arm64.leBytes128 0#128) ∗ ptsTo (p + 208#64) .full (Arm64.leBytes128 0#128) ∗
     ptsTo (p + 224#64) .full (Arm64.leBytes128 0#128) ∗ ptsTo (p + 240#64) .full (Arm64.leBytes128 0#128)) =
    ptsTo p .full (List.replicate 256 0#8) := by
  have hz16 : Arm64.leBytes128 0#128 = List.replicate 16 0#8 := by decide
  have hstep (q : BitVec 64) (n : Nat) (hn : n ≤ 240) :
      ptsTo q .full (List.replicate (16 + n) 0#8) =
        (ptsTo q .full (Arm64.leBytes128 0#128) ∗ ptsTo (q + 16#64) .full (List.replicate n 0#8)) := by
    have hrep : ∀ m, List.replicate (m + n) (0#8 : BitVec 8) = List.replicate m 0#8 ++ List.replicate n 0#8 :=
      fun m => by
        induction m with
        | zero => simp
        | succ m ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]
    rw [hrep 16, ← hz16, AtomSep.ptsTo_append (by simp; omega)]; simp
  symm
  rw [show (256 : Nat) = 16 + (16 + (16 + (16 + (16 + (16 + (16 + (16 +
      (16 + (16 + (16 + (16 + (16 + (16 + (16 + 16)))))))))))))) from rfl]
  iterate 15 (rw [hstep _ _ (by omega)])
  rw [hz16]; simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem roData_ent_of_bytes {atom : AtomSep.ObjLink.ObjDataAtom} (pl : LinkPlacement)
    {bs : List (BitVec 8)} (hrel : atom.relocs = []) (hbytes : atom.bytes = bs)
    (hlen : bs.length = atom.size) :
    RODataAtomLoaded atom pl ⊢
      ⌜(pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr atom.id) .discarded bs := by
  have hb := EdwardsMulMath.roDataAtomLoaded_ptsTo_bounds (atom := atom) (pl := pl) hrel (by rw [hbytes, hlen])
  rw [hbytes] at hb
  exact Entails.trans hb (AtomSep.pure_sepConj_elim_left fun ⟨_, h48⟩ =>
    AtomSep.pure_sepConj_intro_left (by omega) Entails.rfl)

theorem roData_fe51One_ent (pl : LinkPlacement) :
    RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom pl ⊢
      ⌜(pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom.id).toNat + 40 ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom.id) .discarded (fe51Bytes fe51One) :=
  roData_ent_of_bytes pl rfl lanon_0Atom_bytes_eq (by decide)

theorem roData_oddTab_ent (pl : LinkPlacement) {oddNs : List AffineNiels51}
    (hbytes : affineNielsTableBytes oddNs = lanon_77ec82538d828664b8f09b792e1c0ea0_36Atom.bytes)
    (hvalid : AffineNielsNafTable64 oddNs edBasepoint) :
    RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_36Atom pl ⊢
      ⌜(pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_36Atom.id).toNat + 7680 ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_36Atom.id) .discarded (affineNielsTableBytes oddNs) :=
  roData_ent_of_bytes pl rfl hbytes.symm (length_affineNielsNaf64 hvalid)

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulNafBase

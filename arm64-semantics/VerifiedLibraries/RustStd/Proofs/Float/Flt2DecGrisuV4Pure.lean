/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.Arm64.V4.Upper
public import ProofLib.Core.V4.Tactics
public import VerifiedLibraries.RustStd.Proofs.Pure.Float.Flt2DecGrisu
import ProofLib.Arm64.V4.Arm64Raw
import VerifiedLibraries.RustStd.Proofs.Float.Flt2DecV4Common

/-!
# Grisu3 V4 Pure Arithmetic, Memory & Erased-Stepping Helpers
(`VerifiedLibraries.RustStd.Proofs.Float.Flt2DecGrisuV4Pure`)

Pure table-bound, bitvector, leading-zero, `CACHED_POW10` decoding, digit-buffer,
and V4 erased-mode stepping lemmas shared across the Grisu3 V4 WP modules.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.FloatV4

open Arm64 Arm64.Process AtomSep ProofLib
open ProofLib.V4 ProofLib.Arm64.V4
open VerifiedLibraries.RustStd.Pure.Float

public section

/-! ## 1. Wire-Image Definitions & `CACHED_POW10` Table Lemmas -/

@[expose] def grisuDecodedBytes (d : Decoded) : List (BitVec 8) :=
  Arm64.leBytes64 (BitVec.ofNat 64 d.mant) ++
  Arm64.leBytes64 (BitVec.ofNat 64 d.minus) ++
  Arm64.leBytes64 (BitVec.ofNat 64 d.plus) ++
  Arm64.leBytes16 (BitVec.ofInt 16 d.exp) ++
  [if d.inclusive then 1#8 else 0#8]

@[simp] theorem grisuDecodedBytes_length (d : Decoded) : (grisuDecodedBytes d).length = 27 := rfl

@[expose] def grisuDecodedOwn (ptr : BitVec 64) (dq : Dfrac) (d : Decoded) : SepProp :=
  ⌜ptr.toNat + 27 ≤ 2 ^ 64⌝ ∗
  ptsTo ptr dq (grisuDecodedBytes d)

@[expose] def grisuOptOutOwn (sretPtr bufPtr : BitVec 64) (bufLen : Nat)
    (sretInit : List (BitVec 8)) : Option (List Nat × Int) → SepProp
  | none =>
    ptsTo sretPtr .full (Arm64.leBytes64 0#64 ++ sretInit.drop 8) ∗
    ptsToUninit bufPtr bufLen
  | some (ds, exp) =>
    ⌜ds.length ≤ bufLen ∧ -32768 ≤ exp ∧ exp < 32768⌝ ∗
    ptsTo sretPtr .full
      (Arm64.leBytes64 bufPtr ++ Arm64.leBytes64 (BitVec.ofNat 64 ds.length) ++
       Arm64.leBytes16 (BitVec.ofInt 16 exp) ++ sretInit.drop 18) ∗
    ptsTo bufPtr .full (digitsToAscii ds) ∗
    ptsToUninit (bufPtr + BitVec.ofNat 64 ds.length) (bufLen - ds.length)

@[expose] def grisuCachedRowBytes (row : Nat × Int × Int) : List (BitVec 8) :=
  Arm64.leBytes64 (BitVec.ofNat 64 row.1) ++
  Arm64.leBytes16 (BitVec.ofInt 16 row.2.1) ++
  Arm64.leBytes16 (BitVec.ofInt 16 row.2.2) ++
  [0#8, 0#8, 0#8, 0#8]

@[expose] def grisuCachedPow10Bytes : List (BitVec 8) :=
  grisuCachedPow10.toList.flatMap grisuCachedRowBytes

theorem grisuCachedRowBytes_length (row : Nat × Int × Int) :
    (grisuCachedRowBytes row).length = 16 := rfl

theorem grisuCachedPow10_size : grisuCachedPow10.size = 81 := rfl

theorem grisuCachedPow10Bytes_len : grisuCachedPow10Bytes.length = 1296 := by
  decide +kernel

end

private def checkCachedRowBounds : Nat → List (Nat × Int × Int) → Bool
  | _, [] => true
  | i, (f, e, k) :: rest =>
    let qLo : Int := (i * 2126 + 79) / 80
    let qHi : Int := ((i + 1) * 2126 - 1) / 80
    decide (9223372036854775808 ≤ f ∧ f ≤ 18408377700990114895 ∧
      -1087 ≤ e ∧ e ≤ 1039 ∧ -308 ≤ k ∧ k ≤ 332 ∧
      -60 ≤ (991 - qHi) + e + 64 ∧ (991 - qLo) + e + 64 ≤ -32) &&
    checkCachedRowBounds (i + 1) rest

private theorem checkCachedRowBounds_all :
    checkCachedRowBounds 0 grisuCachedPow10.toList = true := by
  decide +kernel

private theorem checkCachedRowBounds_mem {xs : List (Nat × Int × Int)} {start idx : Nat}
    (hall : checkCachedRowBounds start xs = true) (hidx : idx < xs.length) :
    let (f, e, k) := xs[idx]'hidx
    let qLo : Int := (((start + idx : Nat) : Int) * 2126 + 79) / 80
    let qHi : Int := ((((start + idx : Nat) : Int) + 1) * 2126 - 1) / 80
    2 ^ 63 ≤ f ∧ f ≤ 0xff77b1fcbebcdc4f ∧ -1087 ≤ e ∧ e ≤ 1039 ∧ -308 ≤ k ∧ k ≤ 332 ∧
    -60 ≤ (991 - qHi) + e + 64 ∧ (991 - qLo) + e + 64 ≤ -32 := by
  induction xs generalizing start idx with
  | nil => simp at hidx
  | cons hd tl ih =>
    rcases hd with ⟨f, e, k⟩
    unfold checkCachedRowBounds at hall
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
    cases idx with
    | zero =>
      dsimp only [List.getElem_cons_zero]
      have h263 : (2 ^ 63 : Nat) = 9223372036854775808 := by decide
      have hff : (0xff77b1fcbebcdc4f : Nat) = 18408377700990114895 := by decide
      simp only [Nat.add_zero]
      omega
    | succ idx' =>
      have hsub := ih hall.2 (by simp at hidx; omega)
      dsimp only [List.getElem_cons_succ] at hsub ⊢
      have h1 : start + 1 + idx' = start + (idx' + 1) := by omega
      rw [h1] at hsub
      exact hsub

private theorem flatMap_cachedRowBytes_slice {xs : List (Nat × Int × Int)} {idx : Nat}
    (hidx : idx < xs.length) :
    (xs.flatMap grisuCachedRowBytes).drop (16 * idx) =
      grisuCachedRowBytes (xs[idx]'hidx) ++ (xs.drop (idx + 1)).flatMap grisuCachedRowBytes := by
  induction xs generalizing idx with
  | nil => simp at hidx
  | cons hd tl ih =>
    cases idx with
    | zero => simp [List.flatMap_cons]
    | succ idx' =>
      simp only [List.flatMap_cons, List.drop_succ_cons, List.getElem_cons_succ]
      rw [List.drop_append, grisuCachedRowBytes_length]
      have hdrop0 : List.drop (16 * (idx' + 1)) (grisuCachedRowBytes hd) = [] :=
        List.drop_eq_nil_of_le (by rw [grisuCachedRowBytes_length]; omega)
      rw [hdrop0, List.nil_append]
      have h16 : 16 * (idx' + 1) - 16 = 16 * idx' := by omega
      rw [h16]
      exact ih (by simp at hidx; omega)

public section

theorem cachedPow10_row_ok {idx : Nat} (hidx : idx < 81) :
    let (f, e, k) := grisuCachedPow10[idx]!
    let qLo : Int := ((idx : Int) * 2126 + 79) / 80
    let qHi : Int := (((idx : Int) + 1) * 2126 - 1) / 80
    AtomSep.Pure.readSlice grisuCachedPow10Bytes (16 * idx) 8 =
      Arm64.leBytes64 (BitVec.ofNat 64 f) ∧
    AtomSep.Pure.readSlice grisuCachedPow10Bytes (16 * idx + 8) 2 =
      Arm64.leBytes16 (BitVec.ofInt 16 e) ∧
    AtomSep.Pure.readSlice grisuCachedPow10Bytes (16 * idx + 10) 2 =
      Arm64.leBytes16 (BitVec.ofInt 16 k) ∧
    2 ^ 63 ≤ f ∧ f ≤ 0xff77b1fcbebcdc4f ∧ -1087 ≤ e ∧ e ≤ 1039 ∧ -308 ≤ k ∧ k ≤ 332 ∧
    -60 ≤ (991 - qHi) + e + 64 ∧ (991 - qLo) + e + 64 ≤ -32 := by
  have hlen : idx < grisuCachedPow10.toList.length := by
    rw [Array.length_toList, grisuCachedPow10_size]; exact hidx
  have hget : grisuCachedPow10[idx]! = grisuCachedPow10.toList[idx]'hlen := by
    have hidx' : idx < grisuCachedPow10.size := by rw [grisuCachedPow10_size]; exact hidx
    rw [Array.getElem!_eq_getD, Array.getD, dite_eq_left hidx']
    rfl
  rw [hget]
  have hbnd := checkCachedRowBounds_mem checkCachedRowBounds_all hlen
  have hdrop := flatMap_cachedRowBytes_slice hlen
  unfold grisuCachedPow10Bytes
  generalize grisuCachedPow10.toList[idx]'hlen = row at hbnd hdrop ⊢
  rcases row with ⟨f, e, k⟩
  dsimp only at hbnd hdrop ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold AtomSep.Pure.readSlice
    rw [hdrop, grisuCachedRowBytes]
    simp only [List.append_assoc, List.take_append_of_le_length (by simp : 8 ≤ (Arm64.leBytes64 _).length),
      List.take_of_length_le (by simp : (Arm64.leBytes64 _).length ≤ 8)]
  · unfold AtomSep.Pure.readSlice
    rw [← List.drop_drop, hdrop, grisuCachedRowBytes]
    simp only [List.append_assoc]
    rw [List.drop_append]
    have hl8 : (Arm64.leBytes64 (BitVec.ofNat 64 f)).length = 8 := by simp
    rw [hl8]
    have hdrop0 : List.drop 8 (Arm64.leBytes64 (BitVec.ofNat 64 f)) = [] :=
      List.drop_eq_nil_of_le (by simp)
    rw [hdrop0, List.nil_append, Nat.sub_self, List.drop_zero,
      List.take_append_of_le_length (by simp : 2 ≤ (Arm64.leBytes16 _).length),
      List.take_of_length_le (by simp : (Arm64.leBytes16 _).length ≤ 2)]
  · unfold AtomSep.Pure.readSlice
    rw [← List.drop_drop, hdrop, grisuCachedRowBytes]
    simp only [List.append_assoc]
    rw [List.drop_append]
    have hl8 : (Arm64.leBytes64 (BitVec.ofNat 64 f)).length = 8 := by simp
    have hl2 : (Arm64.leBytes16 (BitVec.ofInt 16 e)).length = 2 := by simp
    rw [hl8]
    have hdrop0 : List.drop 10 (Arm64.leBytes64 (BitVec.ofNat 64 f)) = [] :=
      List.drop_eq_nil_of_le (by simp)
    rw [hdrop0, List.nil_append, List.drop_append, hl2]
    have hdrop1 : List.drop (10 - 8) (Arm64.leBytes16 (BitVec.ofInt 16 e)) = [] :=
      List.drop_eq_nil_of_le (by simp)
    rw [hdrop1, List.nil_append]
    simp only [Nat.reduceSub, List.drop_zero,
      List.take_append_of_le_length (by simp : 2 ≤ (Arm64.leBytes16 _).length),
      List.take_of_length_le (by simp : (Arm64.leBytes16 _).length ≤ 2)]
  · simpa [Nat.zero_add] using hbnd

theorem cachedPower_range {pe : Int} (hlo : -1138 ≤ pe) (hhi : pe ≤ 961) :
    let gamma : Int := -96 - pe
    let idx : Nat := ((gamma + 1087) * 80 / 2126).toNat
    let (_, ce, _) := grisuCachedPow10[idx]!
    1 ≤ idx ∧ idx ≤ 80 ∧ 32 ≤ -(pe + ce + 64) ∧ -(pe + ce + 64) ≤ 60 := by
  dsimp only
  have hnum_lo : 2400 ≤ (-96 - pe + 1087) * 80 := by omega
  have hnum_hi : (-96 - pe + 1087) * 80 ≤ 170320 := by omega
  generalize hidx_def : ((-96 - pe + 1087) * 80 / 2126).toNat = idx
  have hidx_lo : 1 ≤ idx := by omega
  have hidx_hi : idx ≤ 80 := by omega
  have hdiv_lo : (idx : Int) * 2126 ≤ (991 - pe) * 80 := by omega
  have hdiv_hi : (991 - pe) * 80 ≤ ((idx : Int) + 1) * 2126 - 1 := by omega
  have hq_lo : ((idx : Int) * 2126 + 79) / 80 ≤ 991 - pe := by omega
  have hq_hi : 991 - pe ≤ (((idx : Int) + 1) * 2126 - 1) / 80 := by omega
  have hrow := cachedPow10_row_ok (idx := idx) (by omega)
  dsimp only at hrow ⊢
  rcases hrow with ⟨_, _, _, _, _, _, _, _, _, hge, hle⟩
  exact ⟨hidx_lo, hidx_hi, by omega, by omega⟩

end

/-! ## 2. Leading Zeros, Magic Divisions, & 64-Bit Multiply Helpers -/

private theorem leadingZeros64_go_eq_bvClz (n : Nat) (_hn : n < 2 ^ 64) (k acc : Nat)
    (hk : k ≤ 64) (hacc : acc + k = 64) (hlt : n < 2 ^ k) :
    leadingZeros64.go n k acc =
      bvClz.go (BitVec.ofNat 64 n) k := by
  induction k generalizing acc with
  | zero =>
    unfold leadingZeros64.go bvClz.go
    omega
  | succ k ih =>
    unfold leadingZeros64.go bvClz.go
    have hbit : (BitVec.ofNat 64 n).getLsbD k = decide (n ≥ 2 ^ k) := by
      rw [BitVec.getLsbD_ofNat]
      have hk64 : k < 64 := by omega
      have hdiv : n / 2 ^ k < 2 := Nat.div_lt_of_lt_mul (by
        have hpow : 2 ^ k * 2 = 2 ^ (k + 1) := (Nat.pow_succ 2 k).symm
        omega)
      have htest : n.testBit k = decide (n ≥ 2 ^ k) := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        by_cases hge : n ≥ 2 ^ k
        · have : n / 2 ^ k = 1 := by
            have h1 : 1 ≤ n / 2 ^ k := Nat.div_pos hge (Nat.pow_pos (by omega))
            omega
          simp [this, hge]
        · have : n / 2 ^ k = 0 := Nat.div_eq_of_lt (by omega)
          simp [this, hge]
      simp [hk64, htest]
    rw [hbit]
    by_cases hge : n ≥ 2 ^ k
    · simp only [hge, decide_true, ↓reduceIte]; omega
    · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ih (acc + 1) (by omega) (by omega) (by omega)

private theorem leadingZeros64_go_bounds {n k acc : Nat}
    (hpos : 0 < n) (hlt : n < 2 ^ k) :
    let r := leadingZeros64.go n k acc
    acc ≤ r ∧ r < acc + k ∧ 2 ^ (acc + k - 1 - r) ≤ n ∧ n < 2 ^ (acc + k - r) := by
  induction k generalizing acc with
  | zero => simp at hlt; omega
  | succ k ih =>
    unfold leadingZeros64.go
    by_cases hge : n ≥ 2 ^ k
    · simp only [hge, ↓reduceIte]
      refine ⟨Nat.le_refl _, by omega, ?_, ?_⟩
      · have : acc + (k + 1) - 1 - acc = k := by omega
        rw [this]; exact hge
      · have : acc + (k + 1) - acc = k + 1 := by omega
        rw [this]; exact hlt
    · simp only [hge, ↓reduceIte]
      have hsub := ih (acc := acc + 1) (by omega)
      dsimp only at hsub ⊢
      have h1 : acc + 1 + k - 1 - leadingZeros64.go n k (acc + 1) =
          acc + (k + 1) - 1 - leadingZeros64.go n k (acc + 1) := by omega
      have h2 : acc + 1 + k - leadingZeros64.go n k (acc + 1) =
          acc + (k + 1) - leadingZeros64.go n k (acc + 1) := by omega
      rw [h1, h2] at hsub
      exact ⟨by omega, by omega, hsub.2.2.1, hsub.2.2.2⟩

public section

theorem bvClz_eq_leadingZeros64 {n : Nat} (hn : n < 2 ^ 64) :
    bvClz (BitVec.ofNat 64 n) = leadingZeros64 n := by
  unfold bvClz leadingZeros64
  exact (leadingZeros64_go_eq_bvClz n hn 64 0 (Nat.le_refl 64) rfl hn).symm

theorem leadingZeros64_spec_local {n : Nat} (hpos : 0 < n) (hlt : n < 2 ^ 64) :
    let lz := leadingZeros64 n
    lz < 64 ∧ 2 ^ 63 ≤ n * 2 ^ lz ∧ n * 2 ^ lz < 2 ^ 64 := by
  have h := leadingZeros64_go_bounds (n := n) (k := 64) (acc := 0) hpos hlt
  change (0 ≤ leadingZeros64 n ∧ leadingZeros64 n < 0 + 64 ∧
      2 ^ (0 + 64 - 1 - leadingZeros64 n) ≤ n ∧ n < 2 ^ (0 + 64 - leadingZeros64 n)) at h
  dsimp only
  generalize leadingZeros64 n = lz at h ⊢
  rcases h with ⟨_, hlt64, hlo, hhi⟩
  refine ⟨by omega, ?_, ?_⟩
  · have hpow : 2 ^ 63 = 2 ^ (0 + 64 - 1 - lz) * 2 ^ lz := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hpow]; exact Nat.mul_le_mul_right _ hlo
  · have hpow : 2 ^ 64 = 2 ^ (0 + 64 - lz) * 2 ^ lz := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hpow]; exact Nat.mul_lt_mul_of_pos_right hhi (Nat.pow_pos (by omega))

theorem leadingZeros64_ge_9_local {n : Nat} (hge : 2 ≤ n) (hle : n ≤ 2 ^ 54 + 2) :
    9 ≤ leadingZeros64 n ∧ leadingZeros64 n ≤ 62 := by
  have h := leadingZeros64_spec_local (n := n) (by omega) (by omega)
  dsimp only at h
  generalize leadingZeros64 n = lz at h ⊢
  refine ⟨?_, ?_⟩
  · exact Classical.byContradiction fun hlt9 => by
      have hle8 : lz ≤ 8 := by omega
      have hpow : 2 ^ lz ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) hle8
      have hmul : n * 2 ^ lz ≤ (2 ^ 54 + 2) * 2 ^ 8 := Nat.mul_le_mul hle hpow
      have hsmall : (2 ^ 54 + 2) * 2 ^ 8 < 2 ^ 63 := by decide
      exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_trans h.2.1 hmul) hsmall)
  · exact Classical.byContradiction fun hgt62 => by
      have heq63 : lz = 63 := by omega
      rw [heq63] at h
      have h1 : 2 * 2 ^ 63 ≤ n * 2 ^ 63 := Nat.mul_le_mul_right _ hge
      have h2 : 2 ^ 64 ≤ n * 2 ^ 63 := by
        rw [show (2 ^ 64 : Nat) = 2 * 2 ^ 63 by decide]; exact h1
      exact Nat.not_lt_of_ge h2 h.2.2

theorem magic_div_2126 {x : Nat} (hx : x ≤ 170320) :
    let v20 : BitVec 32 := BitVec.ofNat 32 x
    let v27 : BitVec 64 := v20.signExtend 64 * (0x7b4dc993#32).signExtend 64
    let v30 : BitVec 64 := BitVec.sshiftRight v27 42 + (v27 >>> 63)
    v30 = BitVec.ofNat 64 (x / 2126) ∧ v30.truncate 32 = BitVec.ofNat 32 (x / 2126) := by
  dsimp only
  have hv20_se : (BitVec.ofNat 32 x).signExtend 64 = BitVec.ofNat 64 x := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_signExtend_of_le (by decide)]
    simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : x < 2 ^ 32), Nat.mod_eq_of_lt (by omega : x < 2 ^ 64)]
    simp [show 2 * x < 2 ^ 32 by omega, show 2 * x < 2 ^ 64 by omega]
  have hc_se : (0x7b4dc993#32).signExtend 64 = BitVec.ofNat 64 2068695443 := by decide
  rw [hv20_se, hc_se]
  have hprod_lt : x * 2068695443 < 2 ^ 63 := by omega
  have hv27 : BitVec.ofNat 64 x * BitVec.ofNat 64 2068695443 = BitVec.ofNat 64 (x * 2068695443) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : x < 2 ^ 64),
        Nat.mod_eq_of_lt (by decide : 2068695443 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : x * 2068695443 < 2 ^ 64)]
  rw [hv27]
  have hlsr63 : BitVec.ofNat 64 (x * 2068695443) >>> 63 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : x * 2068695443 < 2 ^ 64), Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt hprod_lt
  have hssh : BitVec.sshiftRight (BitVec.ofNat 64 (x * 2068695443)) 42 =
      BitVec.ofNat 64 (x * 2068695443 / 2 ^ 42) := by
    apply BitVec.eq_of_toInt_eq
    have hdiv_lt : x * 2068695443 / 2 ^ 42 < 2 ^ 63 := Nat.div_lt_of_lt_mul (by omega)
    rw [BitVec.toInt_sshiftRight]
    simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : x * 2068695443 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : x * 2068695443 / 2 ^ 42 < 2 ^ 64)]
    simp only [show 2 * (x * 2068695443) < 2 ^ 64 by omega,
               show 2 * (x * 2068695443 / 2 ^ 42) < 2 ^ 64 by omega, ↓reduceIte]
    change Int.ofNat (x * 2068695443) >>> 42 = Int.ofNat (x * 2068695443 / 2 ^ 42)
    rw [Int.shiftRight_eq_div_pow]
    exact (Int.natCast_ediv (x * 2068695443) (2 ^ 42)).symm
  rw [hlsr63, hssh, BitVec.add_zero]
  have hdiv_eq : x * 2068695443 / 2 ^ 42 = x / 2126 := by
    have hq := Nat.div_add_mod x 2126
    have hr := Nat.mod_lt x (by decide : 0 < 2126)
    generalize x / 2126 = q at hq ⊢
    generalize x % 2126 = r at hq hr
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [hdiv_eq]
  refine ⟨rfl, ?_⟩
  apply BitVec.eq_of_toNat_eq
  have hq_lt : x / 2126 < 2 ^ 32 := Nat.div_lt_of_lt_mul (by omega)
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hq_lt, Nat.mod_eq_of_lt (by omega : x / 2126 < 2 ^ 64)]

theorem magic_div_10_pow {k : Nat} (hk : k < 9) :
    ((((BitVec.ofNat 64 (10 ^ (k + 1))).truncate 32).zeroExtend 64 *
      (0xcccccccd#32).zeroExtend 64) >>> 35).truncate 32 =
    BitVec.ofNat 32 (10 ^ k) := by
  have hm : 10 ^ k ≤ 10 ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
  have hm10 : 10 ^ (k + 1) = 10 * 10 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [hm10]
  have hc : (0xcccccccd#32).zeroExtend 64 = BitVec.ofNat 64 3435973837 := by decide
  rw [hc]
  generalize 10 ^ k = m at hm ⊢
  have h1 : ((BitVec.ofNat 64 (10 * m)).truncate 32).zeroExtend 64 = BitVec.ofNat 64 (10 * m) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : 10 * m < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 10 * m < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : 10 * m < 2 ^ 64)]
  rw [h1]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 10 * m < 2 ^ 64),
      Nat.mod_eq_of_lt (by decide : 3435973837 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 10 * m * 3435973837 < 2 ^ 64),
      Nat.shiftRight_eq_div_pow]
  have hdiv : 10 * m * 3435973837 / 2 ^ 35 = m :=
    Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [hdiv]

theorem fp_mul_bv64 {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (hres : a * b / 2 ^ 64 + a * b % 2 ^ 64 / 2 ^ 63 < 2 ^ 64) :
    let va := BitVec.ofNat 64 a
    let vb := BitVec.ofNat 64 b
    let lo := vb * va
    let hi := ((vb.zeroExtend 128 * va.zeroExtend 128) >>> 64).truncate 64
    hi + (lo >>> 63) = BitVec.ofNat 64 (a * b / 2 ^ 64 + a * b % 2 ^ 64 / 2 ^ 63) ∧
    hi - BitVec.sshiftRight lo 63 = BitVec.ofNat 64 (a * b / 2 ^ 64 + a * b % 2 ^ 64 / 2 ^ 63) := by
  dsimp only
  have hlo : (BitVec.ofNat 64 b * BitVec.ofNat 64 a).toNat = (a * b) % 2 ^ 64 := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mul_comm]
  have hhi : (((BitVec.ofNat 64 b).zeroExtend 128 * (BitVec.ofNat 64 a).zeroExtend 128) >>> 64).truncate 64 =
      BitVec.ofNat 64 (a * b / 2 ^ 64) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
        BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul,
        BitVec.toNat_setWidth, BitVec.toNat_setWidth,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
        Nat.mod_eq_of_lt (by omega : b < 2 ^ 128), Nat.mod_eq_of_lt (by omega : a < 2 ^ 128)]
    have hprod128 : b * a < 2 ^ 128 := by
      have : b * a < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hb ha
      simpa using this
    rw [Nat.mod_eq_of_lt hprod128, Nat.shiftRight_eq_div_pow, Nat.mul_comm b a]
  have hbit : (BitVec.ofNat 64 b * BitVec.ofNat 64 a) >>> 63 =
      BitVec.ofNat 64 ((a * b) % 2 ^ 64 / 2 ^ 63) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, hlo, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    have hlt64 : a * b % 2 ^ 64 / 2 ^ 63 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt64]
  have hasr : ∀ v : BitVec 64, BitVec.sshiftRight v 63 = 0#64 - (v >>> 63) := fun v => by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_sshiftRight]
    cases hmsb : v.msb
    · have hv0 : v >>> 63 = 0#64 := by
        apply BitVec.eq_of_getLsbD_eq; intro j hj
        rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero]
        by_cases hj0 : j = 0
        · subst hj0; simpa [BitVec.msb_eq_getLsbD_last] using hmsb
        · exact BitVec.getLsbD_of_ge v (63 + j) (by omega)
      rw [hv0, BitVec.sub_zero, BitVec.getLsbD_zero]
      by_cases hi0 : i = 0
      · subst hi0; simpa [BitVec.msb_eq_getLsbD_last] using hmsb
      · simp [show ¬ (63 + i < 64) by omega]
    · have hv1 : v >>> 63 = 1#64 := by
        apply BitVec.eq_of_getLsbD_eq; intro j hj
        rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_one]
        by_cases hj0 : j = 0
        · subst hj0; simpa [BitVec.msb_eq_getLsbD_last] using hmsb
        · simp [hj0, BitVec.getLsbD_of_ge v (63 + j) (by omega)]
      rw [hv1]
      have hall : (0#64 - 1#64 : BitVec 64).getLsbD i = true := by
        rw [show (0#64 - 1#64 : BitVec 64) = BitVec.allOnes 64 by decide, BitVec.getLsbD_allOnes]
        exact decide_eq_true hi
      rw [hall]
      by_cases hi0 : i = 0
      · subst hi0; simpa [BitVec.msb_eq_getLsbD_last] using hmsb
      · simp [show ¬ (63 + i < 64) by omega, hi]
  rw [hasr, hhi, hbit]
  constructor
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a * b / 2 ^ 64 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a * b % 2 ^ 64 / 2 ^ 63 < 2 ^ 64),
      Nat.mod_eq_of_lt hres]
  · have hsub : ∀ u v : BitVec 64, u - (0#64 - v) = u + v := fun u v => by bv_omega
    rw [hsub]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a * b / 2 ^ 64 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a * b % 2 ^ 64 / 2 ^ 63 < 2 ^ 64),
      Nat.mod_eq_of_lt hres]

theorem fp_mul_sshift63 {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (hres : a * b / 2 ^ 64 + a * b % 2 ^ 64 / 2 ^ 63 < 2 ^ 64) :
    let v1 := BitVec.ofNat 64 a
    let v2 := BitVec.ofNat 64 b
    let lo := v2 * v1
    let hi := ((v2.zeroExtend 128 * v1.zeroExtend 128) >>> 64).truncate 64
    let r := BitVec.sshiftRight lo 63
    r - hi = -BitVec.ofNat 64 ((a * b) / 2 ^ 64 + ((a * b) % 2 ^ 64) / 2 ^ 63) := by
  dsimp only
  have hmul := (fp_mul_bv64 ha hb hres).2
  rw [← hmul]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  ac_rfl

theorem maxPow10_lt10000 {x : Nat} (hx : x < 10000) :
    let v16 : BitVec 32 := (BitVec.ofNat 64 x).truncate 32
    let v24 : BitVec 32 := if v16 ≤ 0x9#32 then 0x0#32 else 0x1#32
    let v26 : BitVec 32 := if 0x9#32 < v16 then 0xa#32 else 0x1#32
    let v33 : BitVec 32 := if v16 < 0x3e8#32 then 0x64#32 else 0x3e8#32
    let v34 : BitVec 32 := if v16 < 0x3e8#32 then 0x2#32 else 0x3#32
    let v39 : BitVec 32 := if v16 < 0x64#32 then v26 else v33
    let v40 : BitVec 32 := if v16 < 0x64#32 then v24 else v34
    v40.zeroExtend 64 = BitVec.ofNat 64 (maxPow10NoMoreThan x).1 ∧
    v39.zeroExtend 64 = BitVec.ofNat 64 (maxPow10NoMoreThan x).2 := by
  dsimp only [maxPow10NoMoreThan]
  have hv16 : (BitVec.ofNat 64 x).truncate 32 = BitVec.ofNat 32 x := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : x < 2 ^ 32), Nat.mod_eq_of_lt (by omega : x < 2 ^ 64)]
  rw [hv16]
  have hlt10k : x < 10000 := hx
  simp only [hlt10k, ↓reduceIte]
  by_cases h100 : x < 100
  · have hb100 : BitVec.ofNat 32 x < 0x64#32 := by
      rw [BitVec.lt_def]; simp [Nat.mod_eq_of_lt (by omega : x < 2 ^ 32)]; omega
    simp only [h100, hb100, ↓reduceIte]
    by_cases h10 : x < 10
    · have hb1 : BitVec.ofNat 32 x ≤ 0x9#32 := by
        rw [BitVec.le_def]; simp [Nat.mod_eq_of_lt (by omega : x < 2 ^ 32)]; omega
      have hb2 : ¬ (0x9#32 < BitVec.ofNat 32 x) := by
        rw [BitVec.lt_def]; simp [Nat.mod_eq_of_lt (by omega : x < 2 ^ 32)]; omega
      simp [h10, hb1, hb2]
    · have hb1 : ¬ (BitVec.ofNat 32 x ≤ 0x9#32) := by
        rw [BitVec.le_def]; simp [Nat.mod_eq_of_lt (by omega : x < 2 ^ 32)]; omega
      have hb2 : 0x9#32 < BitVec.ofNat 32 x := by
        rw [BitVec.lt_def]; simp [Nat.mod_eq_of_lt (by omega : x < 2 ^ 32)]; omega
      simp [h10, hb1, hb2]
  · have hb100 : ¬ (BitVec.ofNat 32 x < 0x64#32) := by
      rw [BitVec.lt_def]; simp [Nat.mod_eq_of_lt (by omega : x < 2 ^ 32)]; omega
    simp only [h100, hb100, ↓reduceIte]
    by_cases h1000 : x < 1000
    · have hb : BitVec.ofNat 32 x < 0x3e8#32 := by
        rw [BitVec.lt_def]; simp [Nat.mod_eq_of_lt (by omega : x < 2 ^ 32)]; omega
      simp [h1000, hb]
    · have hb : ¬ (BitVec.ofNat 32 x < 0x3e8#32) := by
        rw [BitVec.lt_def]; simp [Nat.mod_eq_of_lt (by omega : x < 2 ^ 32)]; omega
      simp [h1000, hb]

theorem maxPow10_ge10000 {x : Nat} (hge : 10000 ≤ x) (hlt : x < 2 ^ 32) :
    let v16 : BitVec 32 := (BitVec.ofNat 64 x).truncate 32
    let v17 : BitVec 32 := v16 >>> 5
    let v34 : BitVec 32 := if v17 < 0xc35#32 then 0x2710#32 else 0x186a0#32
    let v35 : BitVec 32 := if v17 < 0xc35#32 then 0x4#32 else 0x5#32
    let v54 : BitVec 32 := if v16 < 0x989680#32 then 0xf4240#32 else 0x989680#32
    let v55 : BitVec 32 := if v16 < 0x989680#32 then 0x6#32 else 0x7#32
    let v60 : BitVec 32 := if v16 < 0x3b9aca00#32 then 0x5f5e100#32 else 0x3b9aca00#32
    let v61 : BitVec 32 := if v16 < 0x3b9aca00#32 then 0x8#32 else 0x9#32
    let v65 : BitVec 32 := if v16 < 0x5f5e100#32 then v54 else v60
    let v66 : BitVec 32 := if v16 < 0x5f5e100#32 then v55 else v61
    let v70 : BitVec 32 := if v16 < 0xf4240#32 then v34 else v65
    let v71 : BitVec 32 := if v16 < 0xf4240#32 then v35 else v66
    v71.zeroExtend 64 = BitVec.ofNat 64 (maxPow10NoMoreThan x).1 ∧
    v70.zeroExtend 64 = BitVec.ofNat 64 (maxPow10NoMoreThan x).2 := by
  dsimp only [maxPow10NoMoreThan]
  have hv16 : (BitVec.ofNat 64 x).truncate 32 = BitVec.ofNat 32 x := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : x < 2 ^ 64)]
  rw [hv16]
  have hn10k : ¬ (x < 10000) := by omega
  simp only [hn10k, ↓reduceIte]
  have hv17_toNat : (BitVec.ofNat 32 x >>> 5).toNat = x / 32 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.shiftRight_eq_div_pow]
  by_cases h1m : x < 1000000
  · have hb1m : BitVec.ofNat 32 x < 0xf4240#32 := by rw [BitVec.lt_def]; simp [Nat.mod_eq_of_lt hlt]; omega
    simp only [h1m, hb1m, ↓reduceIte]
    by_cases h100k : x < 100000
    · have hb : BitVec.ofNat 32 x >>> 5 < 0xc35#32 := by rw [BitVec.lt_def, hv17_toNat]; change x / 32 < 3125; omega
      simp [h100k, hb]
    · have hb : ¬ (BitVec.ofNat 32 x >>> 5 < 0xc35#32) := by rw [BitVec.lt_def, hv17_toNat]; change ¬ (x / 32 < 3125); omega
      simp [h100k, hb]
  · have hb1m : ¬ (BitVec.ofNat 32 x < 0xf4240#32) := by rw [BitVec.lt_def]; simp [Nat.mod_eq_of_lt hlt]; omega
    simp only [h1m, hb1m, ↓reduceIte]
    by_cases h100m : x < 100000000
    · have hb100m : BitVec.ofNat 32 x < 0x5f5e100#32 := by rw [BitVec.lt_def]; simp [Nat.mod_eq_of_lt hlt]; omega
      simp only [h100m, hb100m, ↓reduceIte]
      by_cases h10m : x < 10000000
      · have hb : BitVec.ofNat 32 x < 0x989680#32 := by rw [BitVec.lt_def]; simp [Nat.mod_eq_of_lt hlt]; omega
        simp [h10m, hb]
      · have hb : ¬ (BitVec.ofNat 32 x < 0x989680#32) := by rw [BitVec.lt_def]; simp [Nat.mod_eq_of_lt hlt]; omega
        simp [h10m, hb]
    · have hb100m : ¬ (BitVec.ofNat 32 x < 0x5f5e100#32) := by rw [BitVec.lt_def]; simp [Nat.mod_eq_of_lt hlt]; omega
      simp only [h100m, hb100m, ↓reduceIte]
      by_cases h1b : x < 1000000000
      · have hb : BitVec.ofNat 32 x < 0x3b9aca00#32 := by rw [BitVec.lt_def]; simp [Nat.mod_eq_of_lt hlt]; omega
        simp [h1b, hb]
      · have hb : ¬ (BitVec.ofNat 32 x < 0x3b9aca00#32) := by rw [BitVec.lt_def]; simp [Nat.mod_eq_of_lt hlt]; omega
        simp [h1b, hb]

theorem maxPow10_bounds (x : Nat) (hlt : x < 2 ^ 32) :
    let (k, tk) := maxPow10NoMoreThan x
    k ≤ 9 ∧ tk = 10 ^ k ∧ tk ≤ 10 ^ 9 ∧ (1 ≤ x → tk ≤ x) ∧ x < 10 * tk := by
  unfold maxPow10NoMoreThan
  by_cases h1 : x < 10000
  · simp only [h1, ↓reduceIte]
    by_cases h2 : x < 100
    · simp only [h2, ↓reduceIte]
      by_cases h3 : x < 10 <;> simp [h3] <;> omega
    · simp only [h2, ↓reduceIte]
      by_cases h3 : x < 1000 <;> simp [h3] <;> omega
  · simp only [h1, ↓reduceIte]
    by_cases h2 : x < 1000000
    · simp only [h2, ↓reduceIte]
      by_cases h3 : x < 100000 <;> simp [h3] <;> omega
    · simp only [h2, ↓reduceIte]
      by_cases h3 : x < 100000000
      · simp only [h3, ↓reduceIte]
        by_cases h4 : x < 10000000 <;> simp [h4] <;> omega
      · simp only [h3, ↓reduceIte]
        by_cases h4 : x < 1000000000 <;> simp [h4] <;> omega

/-! ## 3. BitVec, Digit-Buffer, & Decoded-Field Lemmas -/

theorem bv64_add_ofNat {a b : Nat} (_h : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  (BitVec.ofNat_add a b).symm

theorem bv64_sub_ofNat {a b : Nat} (h : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a - b < 2 ^ 64)]
  omega

theorem bv64_lt_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a < BitVec.ofNat 64 b) ↔ a < b := by
  rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem bv64_le_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a ≤ BitVec.ofNat 64 b) ↔ a ≤ b := by
  rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem bv64_mul_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem bv64_shl_ofNat {a e : Nat} (ha : a < 2 ^ 64) (_he : e < 64) :
    BitVec.ofNat 64 a <<< e = BitVec.ofNat 64 (a * 2 ^ e) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha, Nat.shiftLeft_eq]

theorem bv64_shr_ofNat {a e : Nat} (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a >>> e = BitVec.ofNat 64 (a / 2 ^ e) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha, Nat.shiftRight_eq_div_pow]
  have hlt : a / 2 ^ e < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self a _) ha
  rw [Nat.mod_eq_of_lt hlt]

theorem bv64_and_pow2_sub_one {a e : Nat} (ha : a < 2 ^ 64) (he : e < 64) :
    BitVec.ofNat 64 a &&& BitVec.ofNat 64 (2 ^ e - 1) = BitVec.ofNat 64 (a % 2 ^ e) := by
  have h2e : 2 ^ e < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) he
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : 2 ^ e - 1 < 2 ^ 64),
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt a (Nat.pow_pos (by omega))) h2e)]
  exact Nat.and_two_pow_sub_one_eq_mod a e

theorem bv64_trunc32_sub1_zext64 {n : Nat} (hpos : 1 ≤ n) (hlt : n < 2 ^ 32) :
    ((BitVec.ofNat 64 n).truncate 32 - 0x1#32).zeroExtend 64 = BitVec.ofNat 64 (n - 1) ∧
    ((BitVec.ofNat 64 n).truncate 32 - 0x1#32).truncate 8 = BitVec.ofNat 8 (n - 1) := by
  have h32 : (BitVec.ofNat 64 n).truncate 32 - 0x1#32 = BitVec.ofNat 32 (n - 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
      Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : n - 1 < 2 ^ 32)]
    omega
  rw [h32]
  constructor
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : n - 1 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : n - 1 < 2 ^ 64)]
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : n - 1 < 2 ^ 32)]

theorem digitsToAscii_cons (d : Nat) (ds : List Nat) :
    digitsToAscii (d :: ds) = BitVec.ofNat 8 (d + 48) :: digitsToAscii ds := by
  unfold digitsToAscii; simp [Nat.add_comm]

theorem digitsToAscii_append (a b : List Nat) :
    digitsToAscii (a ++ b) = digitsToAscii a ++ digitsToAscii b := by
  unfold digitsToAscii; exact List.map_append

theorem digitsToAscii_length (ds : List Nat) :
    (digitsToAscii ds).length = ds.length := by
  unfold digitsToAscii; exact List.length_map _

theorem ptsTo_digits_append {bufPtr : BitVec 64} {rev : List Nat} {d : Nat}
    (h64 : rev.length + 1 ≤ 2 ^ 64) :
    ptsTo bufPtr .full (digitsToAscii rev.reverse) ∗
      ptsTo (bufPtr + BitVec.ofNat 64 rev.length) .full [BitVec.ofNat 8 (d + 48)] ⊢
    ptsTo bufPtr .full (digitsToAscii (d :: rev).reverse) := by
  rw [List.reverse_cons, digitsToAscii_append, digitsToAscii_cons]
  have hlen : (digitsToAscii rev.reverse).length = rev.length := by
    rw [digitsToAscii_length, List.length_reverse]
  have happ := ptsTo_append (addr := bufPtr) (dq := .full)
    (bs1 := digitsToAscii rev.reverse) (bs2 := [BitVec.ofNat 8 (d + 48)]) (by simp [hlen]; omega)
  rw [hlen] at happ; exact Entails.of_eq happ.symm

theorem ptsTo_digits_uninit_reclaim {bufPtr : BitVec 64} {bufLen : Nat}
    {rev : List Nat} {last : Nat} (hle : rev.length + 1 ≤ bufLen) (h64 : bufLen ≤ 2 ^ 64) :
    ptsTo bufPtr .full (digitsToAscii rev.reverse) ∗
      ptsTo (bufPtr + BitVec.ofNat 64 rev.length) .full [BitVec.ofNat 8 (last + 48)] ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (rev.length + 1)) (bufLen - (rev.length + 1)) ⊢
    |==> ptsToUninit bufPtr bufLen := by
  refine Entails.trans (by sep_perm :
      ptsTo bufPtr .full (digitsToAscii rev.reverse) ∗
        ptsTo (bufPtr + BitVec.ofNat 64 rev.length) .full [BitVec.ofNat 8 (last + 48)] ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (rev.length + 1)) (bufLen - (rev.length + 1)) ⊢
      (ptsTo bufPtr .full (digitsToAscii rev.reverse) ∗
        ptsTo (bufPtr + BitVec.ofNat 64 rev.length) .full [BitVec.ofNat 8 (last + 48)]) ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (rev.length + 1)) (bufLen - (rev.length + 1))) ?_
  refine Entails.trans (sepConj_mono_left _ (ptsTo_digits_append (by omega))) ?_
  have hlen : (digitsToAscii (last :: rev).reverse).length = rev.length + 1 := by
    rw [digitsToAscii_length, List.length_reverse, List.length_cons]
  refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full bufPtr _)) ?_
  rw [hlen]
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
  have hadd := ptsToUninit_add (addr := bufPtr) (m := rev.length + 1) (n := bufLen - (rev.length + 1)) (by omega)
  rw [show rev.length + 1 + (bufLen - (rev.length + 1)) = bufLen by omega] at hadd
  exact Entails.of_eq hadd.symm

theorem grisu_read_decoded_slices (d : Decoded) :
    AtomSep.Pure.readSlice (grisuDecodedBytes d) 0 8 = Arm64.leBytes64 (BitVec.ofNat 64 d.mant) ∧
    AtomSep.Pure.readSlice (grisuDecodedBytes d) 8 8 = Arm64.leBytes64 (BitVec.ofNat 64 d.minus) ∧
    AtomSep.Pure.readSlice (grisuDecodedBytes d) 16 8 = Arm64.leBytes64 (BitVec.ofNat 64 d.plus) ∧
    AtomSep.Pure.readSlice (grisuDecodedBytes d) 24 2 = Arm64.leBytes16 (BitVec.ofInt 16 d.exp) := by
  have hl8 : ∀ v : BitVec 64, (Arm64.leBytes64 v).length = 8 := fun _ => rfl
  have hl2 : ∀ v : BitVec 16, (Arm64.leBytes16 v).length = 2 := fun _ => rfl
  have htake_eq : ∀ (a b : List (BitVec 8)) (n : Nat), a.length = n → (a ++ b).take n = a := fun a b n h => by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hdrop_eq : ∀ (a b : List (BitVec 8)) (n : Nat), a.length = n → (a ++ b).drop n = b := fun a b n h => by
    rw [List.drop_append, h, Nat.sub_self, List.drop_zero, List.drop_eq_nil_of_le (by omega), List.nil_append]
  have hdrop16 : ∀ xs : List (BitVec 8), xs.drop 16 = (xs.drop 8).drop 8 := fun xs => by rw [List.drop_drop]
  have hdrop24 : ∀ xs : List (BitVec 8), xs.drop 24 = ((xs.drop 8).drop 8).drop 8 := fun xs => by
    rw [List.drop_drop, List.drop_drop]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold grisuDecodedBytes AtomSep.Pure.readSlice
    simp only [List.drop_zero, List.append_assoc]
    exact htake_eq _ _ 8 (hl8 _)
  · unfold grisuDecodedBytes AtomSep.Pure.readSlice
    simp only [List.append_assoc]
    rw [hdrop_eq _ _ 8 (hl8 _)]
    exact htake_eq _ _ 8 (hl8 _)
  · unfold grisuDecodedBytes AtomSep.Pure.readSlice
    simp only [List.append_assoc]
    rw [hdrop16, hdrop_eq _ _ 8 (hl8 _), hdrop_eq _ _ 8 (hl8 _)]
    exact htake_eq _ _ 8 (hl8 _)
  · unfold grisuDecodedBytes AtomSep.Pure.readSlice
    simp only [List.append_assoc]
    rw [hdrop24, hdrop_eq _ _ 8 (hl8 _), hdrop_eq _ _ 8 (hl8 _), hdrop_eq _ _ 8 (hl8 _)]
    exact htake_eq _ _ 2 (hl2 _)

theorem decodedValid_grisu_bounds {d : Decoded} (hv : DecodedValid d) :
    let lz := leadingZeros64 (d.mant + d.plus)
    let gamma : Int := -32 - (d.exp - (lz : Int)) - 64
    let idx := ((gamma - (-1087)) * 80 / 2126).toNat
    let (cf, ce, ck) := grisuCachedPow10[idx]!
    let e := (-(d.exp - (lz : Int) + ce + 64)).toNat
    let plusF := ((d.mant + d.plus) * 2 ^ lz * cf) / 2 ^ 64 + (((d.mant + d.plus) * 2 ^ lz * cf) % 2 ^ 64) / 2 ^ 63
    let minusF := ((d.mant - d.minus) * 2 ^ lz * cf) / 2 ^ 64 + (((d.mant - d.minus) * 2 ^ lz * cf) % 2 ^ 64) / 2 ^ 63
    let vF := (d.mant * 2 ^ lz * cf) / 2 ^ 64 + ((d.mant * 2 ^ lz * cf) % 2 ^ 64) / 2 ^ 63
    let plus1 := plusF + 1
    let minus1 := minusF - 1
    let delta1 := plus1 - minus1
    let plus1int := plus1 / 2 ^ e
    let (maxKappa, tenMax) := maxPow10NoMoreThan plus1int
    (9 ≤ lz ∧ lz ≤ 62) ∧
    (2 ^ 63 ≤ (d.mant + d.plus) * 2 ^ lz ∧ (d.mant + d.plus) * 2 ^ lz < 2 ^ 64) ∧
    (idx < 81 ∧ -1057 ≤ gamma ∧ gamma ≤ 1042) ∧
    (32 ≤ e ∧ e ≤ 60 ∧ d.exp - (lz : Int) + ce + 64 = -(e : Int)) ∧
    (-308 ≤ ck ∧ ck ≤ 332 ∧ -1087 ≤ ce ∧ ce ≤ 1039) ∧
    (2 ^ 62 ≤ plusF ∧ plus1 < 2 ^ 64 ∧ 2 ^ 60 ≤ minusF ∧ minusF ≤ vF ∧ vF + 1 < plus1) ∧
    (4 ≤ delta1 ∧ delta1 < plus1 ∧ plus1 - vF ≤ delta1 ∧ plus1 < delta1 * 10 ^ 16) ∧
    (0 < plus1int ∧ plus1int < 2 ^ 32) ∧
    (maxKappa ≤ 9 ∧ tenMax = 10 ^ maxKappa ∧ 10 ^ maxKappa ≤ plus1int ∧ plus1int < 10 ^ (maxKappa + 1)) := by
  dsimp only
  let lz := leadingZeros64 (d.mant + d.plus)
  have hlz_b := leadingZeros64_ge_9_local (by have := hv.hmant_ge; have := hv.hplus_bounds; omega) hv.hhi_lt
  have hlz_s := leadingZeros64_spec_local (n := d.mant + d.plus)
    (by have := hv.hmant_ge; have := hv.hplus_bounds; omega) (by have := hv.hhi_lt; omega)
  dsimp only at hlz_s
  change lz < 64 ∧ 2 ^ 63 ≤ (d.mant + d.plus) * 2 ^ lz ∧ (d.mant + d.plus) * 2 ^ lz < 2 ^ 64 at hlz_s
  let gamma : Int := -32 - (d.exp - (lz : Int)) - 64
  have hplusE_lo : -1138 ≤ d.exp - (lz : Int) := by have := hv.hexp_lo; omega
  have hplusE_hi : d.exp - (lz : Int) ≤ 961 := by have := hv.hexp_hi; omega
  have hcr := cachedPower_range hplusE_lo hplusE_hi
  dsimp only at hcr
  let idx := ((gamma - (-1087)) * 80 / 2126).toNat
  have hidx_eq : idx = ((-96 - (d.exp - (lz : Int)) + 1087) * 80 / 2126).toNat := by
    dsimp only [idx, gamma]; congr 1; omega
  have hidx_lt : idx < 81 := by have := hcr.2.1; omega
  have hcb := cachedPow10_row_ok hidx_lt
  rw [← hidx_eq] at hcr
  generalize hent : grisuCachedPow10[idx]! = row at hcr hcb ⊢
  rcases row with ⟨cf, ce, ck⟩
  dsimp only at hcr hcb ⊢
  rcases hcb with ⟨_, _, _, hcf_lo, hcf_hi, hce_lo, hce_hi, hck_lo, hck_hi, _, _⟩
  let e := (-(d.exp - (lz : Int) + ce + 64)).toNat
  have he_lo : 32 ≤ e := by omega
  have he_hi : e ≤ 60 := by omega
  have hsum : d.exp - (lz : Int) + ce + 64 = -(e : Int) := by omega
  have he_pos : 0 < 2 ^ e := Nat.pow_pos (by omega)
  let plusF := ((d.mant + d.plus) * 2 ^ lz * cf) / 2 ^ 64 + (((d.mant + d.plus) * 2 ^ lz * cf) % 2 ^ 64) / 2 ^ 63
  let minusF := ((d.mant - d.minus) * 2 ^ lz * cf) / 2 ^ 64 + (((d.mant - d.minus) * 2 ^ lz * cf) % 2 ^ 64) / 2 ^ 63
  let vF := (d.mant * 2 ^ lz * cf) / 2 ^ 64 + ((d.mant * 2 ^ lz * cf) % 2 ^ 64) / 2 ^ 63
  let plus1 := plusF + 1
  let minus1 := minusF - 1
  let delta1 := plus1 - minus1
  let plus1int := plus1 / 2 ^ e
  have hplusF_ge : 2 ^ 62 ≤ plusF := by
    have h1 : 2 ^ 63 * 2 ^ 63 ≤ (d.mant + d.plus) * 2 ^ lz * cf := Nat.mul_le_mul hlz_s.2.1 hcf_lo
    have h2 : 2 ^ 62 * 2 ^ 64 = 2 ^ 63 * 2 ^ 63 := by decide
    have h3 : 2 ^ 62 ≤ ((d.mant + d.plus) * 2 ^ lz * cf) / 2 ^ 64 :=
      (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
    dsimp [plusF]; omega
  have hplus1_lt : plus1 < 2 ^ 64 := by
    have hcf_bnd : (0xff77b1fcbebcdc4f : Nat) ≤ 2 ^ 64 - 2 ^ 55 := by decide
    have hhlz2 := hlz_s.2.2
    have h1 : (d.mant + d.plus) * 2 ^ lz * cf ≤ (2 ^ 64 - 1) * (2 ^ 64 - 2 ^ 55) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : ((d.mant + d.plus) * 2 ^ lz * cf) / 2 ^ 64 ≤ 2 ^ 64 - 2 ^ 55 := by
      have : (2 ^ 64 - 1) * (2 ^ 64 - 2 ^ 55) < (2 ^ 64 - 2 ^ 55 + 1) * 2 ^ 64 := by
        have := Nat.mul_lt_mul_of_pos_right (show 2 ^ 64 - 1 < 2 ^ 64 by omega)
          (show 0 < 2 ^ 64 - 2 ^ 55 by omega); omega
      have := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega); omega
    have h3 : (((d.mant + d.plus) * 2 ^ lz * cf) % 2 ^ 64) / 2 ^ 63 ≤ 1 := by
      have := Nat.mod_lt ((d.mant + d.plus) * 2 ^ lz * cf) (show 0 < 2 ^ 64 by decide); omega
    dsimp [plus1, plusF]; omega
  have hminusF_ge : 2 ^ 60 ≤ minusF := by
    have h1 : 2 ^ 63 ≤ 3 * ((d.mant - d.minus) * 2 ^ lz) := by
      have hhlz1 := hlz_s.2.1
      have := Nat.mul_le_mul_right (2 ^ lz) hv.h3x; rw [Nat.mul_assoc] at this; omega
    have h2 : 2 ^ 61 ≤ (d.mant - d.minus) * 2 ^ lz := by omega
    have h3 : 2 ^ 61 * 2 ^ 63 ≤ (d.mant - d.minus) * 2 ^ lz * cf := Nat.mul_le_mul h2 hcf_lo
    have h4 : 2 ^ 60 * 2 ^ 64 = 2 ^ 61 * 2 ^ 63 := by decide
    have h5 : 2 ^ 60 ≤ ((d.mant - d.minus) * 2 ^ lz * cf) / 2 ^ 64 :=
      (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
    dsimp [minusF]; omega
  have hround_mono : ∀ x y : Nat, x ≤ y →
      x / 2 ^ 64 + (x % 2 ^ 64) / 2 ^ 63 ≤ y / 2 ^ 64 + (y % 2 ^ 64) / 2 ^ 63 := by
    intro x y hxy
    have hx := Nat.div_add_mod x (2 ^ 64); have hxm := Nat.mod_lt x (show 0 < 2 ^ 64 by decide)
    have hy := Nat.div_add_mod y (2 ^ 64); have hym := Nat.mod_lt y (show 0 < 2 ^ 64 by decide)
    have hx2 : (x % 2 ^ 64) / 2 ^ 63 = 0 ∨ (x % 2 ^ 64) / 2 ^ 63 = 1 := by omega
    have hy2 : (y % 2 ^ 64) / 2 ^ 63 = 0 ∨ (y % 2 ^ 64) / 2 ^ 63 = 1 := by omega
    rcases hx2 with hx0 | hx1 <;> rcases hy2 with hy0 | hy1 <;> omega
  have hmv : minusF ≤ vF :=
    hround_mono _ _ (Nat.mul_le_mul_right cf (Nat.mul_le_mul_right (2 ^ lz) (by omega)))
  have hvp : vF + 1 < plus1 := by
    have hvp_gap : d.mant * 2 ^ lz * cf + 2 ^ 9 * 2 ^ 63 ≤ (d.mant + d.plus) * 2 ^ lz * cf := by
      have h1 : 2 ^ 9 ≤ 2 ^ lz := Nat.pow_le_pow_right (by omega) hlz_b.1
      have h2 : 2 ^ 9 * 2 ^ 63 ≤ d.plus * 2 ^ lz * cf := by
        have hp : 1 ≤ d.plus := by have := hv.hplus_bounds; omega
        calc 2 ^ 9 * 2 ^ 63 = 1 * 2 ^ 9 * 2 ^ 63 := by omega
          _ ≤ d.plus * 2 ^ lz * cf := Nat.mul_le_mul (Nat.mul_le_mul hp h1) hcf_lo
      rw [Nat.add_mul, Nat.add_mul]; omega
    have hdivP := Nat.div_add_mod ((d.mant + d.plus) * 2 ^ lz * cf) (2 ^ 64)
    have hmodP := Nat.mod_lt ((d.mant + d.plus) * 2 ^ lz * cf) (show 0 < 2 ^ 64 by decide)
    have hdivV := Nat.div_add_mod (d.mant * 2 ^ lz * cf) (2 ^ 64)
    have hmodV := Nat.mod_lt (d.mant * 2 ^ lz * cf) (show 0 < 2 ^ 64 by decide)
    have h256 : 2 ^ 9 * 2 ^ 63 = 256 * 2 ^ 64 := by decide
    dsimp [plus1, plusF, vF]; omega
  have hdiff_ge : (d.plus + d.minus) * 2 ^ lz * cf + 2 ^ 64 ≤ delta1 * 2 ^ 64 := by
    have hdivP := Nat.div_add_mod ((d.mant + d.plus) * 2 ^ lz * cf) (2 ^ 64)
    have hmodP := Nat.mod_lt ((d.mant + d.plus) * 2 ^ lz * cf) (show 0 < 2 ^ 64 by decide)
    have hdivM := Nat.div_add_mod ((d.mant - d.minus) * 2 ^ lz * cf) (2 ^ 64)
    have hmodM := Nat.mod_lt ((d.mant - d.minus) * 2 ^ lz * cf) (show 0 < 2 ^ 64 by decide)
    have hp_ge : (d.mant + d.plus) * 2 ^ lz * cf ≤ plusF * 2 ^ 64 + 2 ^ 63 := by
      have : (((d.mant + d.plus) * 2 ^ lz * cf) % 2 ^ 64) / 2 ^ 63 = 0 ∨
          (((d.mant + d.plus) * 2 ^ lz * cf) % 2 ^ 64) / 2 ^ 63 = 1 := by omega
      rcases this with h0 | h1 <;> dsimp [plusF] <;> omega
    have hm_le : minusF * 2 ^ 64 ≤ (d.mant - d.minus) * 2 ^ lz * cf + 2 ^ 63 := by
      have : (((d.mant - d.minus) * 2 ^ lz * cf) % 2 ^ 64) / 2 ^ 63 = 0 ∨
          (((d.mant - d.minus) * 2 ^ lz * cf) % 2 ^ 64) / 2 ^ 63 = 1 := by omega
      rcases this with h0 | h1 <;> dsimp [minusF] <;> omega
    have hsub_eq : (d.mant + d.plus) * 2 ^ lz * cf =
        (d.mant - d.minus) * 2 ^ lz * cf + (d.plus + d.minus) * 2 ^ lz * cf := by
      have : d.mant + d.plus = (d.mant - d.minus) + (d.plus + d.minus) := by
        have := hv.hmant_ge; have := hv.hminus_eq; omega
      rw [this, Nat.add_mul, Nat.add_mul]
    have hpm : minusF ≤ plusF := by omega
    have hdelta_eq : delta1 = plusF - minusF + 2 := by dsimp [delta1, plus1, minus1]; omega
    rw [hdelta_eq]
    have h264 : 2 ^ 64 = 2 * 2 ^ 63 := by decide
    have hmul_sub : (plusF - minusF + 2) * 2 ^ 64 + minusF * 2 ^ 64 = plusF * 2 ^ 64 + 2 * 2 ^ 64 := by
      rw [Nat.add_mul, Nat.add_right_comm, ← Nat.add_mul, Nat.sub_add_cancel hpm]
    omega
  have hdelta4 : 4 ≤ delta1 := by
    have h1 : 2 ^ 9 ≤ 2 ^ lz := Nat.pow_le_pow_right (by omega) hlz_b.1
    have h2 : 2 * 2 ^ 9 * 2 ^ 63 ≤ (d.plus + d.minus) * 2 ^ lz * cf := by
      have hpm : 2 ≤ d.plus + d.minus := by have := hv.hminus_eq; have := hv.hplus_bounds; omega
      exact Nat.mul_le_mul (Nat.mul_le_mul hpm h1) hcf_lo
    have h3 : 4 * 2 ^ 64 ≤ 2 * 2 ^ 9 * 2 ^ 63 + 2 ^ 64 := by decide
    have h4 : 4 * 2 ^ 64 ≤ delta1 * 2 ^ 64 :=
      Nat.le_trans h3 (Nat.le_trans (Nat.add_le_add_right h2 _) hdiff_ge)
    exact Nat.le_of_mul_le_mul_right h4 (by decide)
  have hdelta_lt_p1 : delta1 < plus1 := by dsimp [delta1, plus1, minus1]; omega
  have hratio : plus1 < delta1 * 10 ^ 16 := by
    have hpow53_lt : 2 ^ 53 < 10 ^ 16 := by decide
    suffices hlt53 : plus1 < delta1 * 2 ^ 53 by
      exact Nat.lt_trans hlt53 (Nat.mul_lt_mul_of_pos_left hpow53_lt (by omega))
    have hdivP := Nat.div_add_mod ((d.mant + d.plus) * 2 ^ lz * cf) (2 ^ 64)
    have hmodP := Nat.mod_lt ((d.mant + d.plus) * 2 ^ lz * cf) (show 0 < 2 ^ 64 by decide)
    have hp_le : plusF * 2 ^ 64 ≤ (d.mant + d.plus) * 2 ^ lz * cf + 2 ^ 63 := by
      have : (((d.mant + d.plus) * 2 ^ lz * cf) % 2 ^ 64) / 2 ^ 63 = 0 ∨
          (((d.mant + d.plus) * 2 ^ lz * cf) % 2 ^ 64) / 2 ^ 63 = 1 := by omega
      rcases this with h0 | h1 <;> dsimp [plusF] <;> omega
    have hrat := Nat.mul_le_mul_right (2 ^ lz * cf) hv.hratio
    have hrat' : (d.mant + d.plus) * 2 ^ lz * cf + 2 ^ lz * cf ≤
        (d.plus + d.minus) * 2 ^ lz * cf * 2 ^ 53 := by
      calc (d.mant + d.plus) * 2 ^ lz * cf + 2 ^ lz * cf
          = (d.mant + d.plus) * (2 ^ lz * cf) + 1 * (2 ^ lz * cf) := by rw [Nat.one_mul, Nat.mul_assoc]
        _ = (d.mant + d.plus + 1) * (2 ^ lz * cf) := (Nat.add_mul _ _ _).symm
        _ ≤ (d.plus + d.minus) * 2 ^ 53 * (2 ^ lz * cf) := hrat
        _ = (d.plus + d.minus) * 2 ^ lz * cf * 2 ^ 53 := by ac_rfl
    have hslack : 2 * 2 ^ 64 ≤ 2 ^ lz * cf := by
      have h1 : 2 ^ 9 ≤ 2 ^ lz := Nat.pow_le_pow_right (by omega) hlz_b.1
      have h2 : 2 ^ 9 * 2 ^ 63 ≤ 2 ^ lz * cf := Nat.mul_le_mul h1 hcf_lo
      have h3 : 2 * 2 ^ 64 ≤ 2 ^ 9 * 2 ^ 63 := by decide
      exact Nat.le_trans h3 h2
    have h53 : ((d.plus + d.minus) * 2 ^ lz * cf + 2 ^ 64) * 2 ^ 53 ≤ delta1 * 2 ^ 64 * 2 ^ 53 :=
      Nat.mul_le_mul_right _ hdiff_ge
    rw [Nat.add_mul] at h53
    have h1 : plus1 * 2 ^ 64 = plusF * 2 ^ 64 + 2 ^ 64 := by dsimp [plus1]; rw [Nat.add_mul, Nat.one_mul]
    have h2 : delta1 * 2 ^ 53 * 2 ^ 64 = delta1 * 2 ^ 64 * 2 ^ 53 := by
      rw [Nat.mul_assoc, Nat.mul_comm (2 ^ 53), ← Nat.mul_assoc]
    have hlt64 : plus1 * 2 ^ 64 < delta1 * 2 ^ 53 * 2 ^ 64 := by omega
    exact Nat.lt_of_mul_lt_mul_right hlt64
  have hplus1int_pos : 0 < plus1int := by
    have h1 : 2 ^ e ≤ 2 ^ 60 := Nat.pow_le_pow_right (by omega) he_hi
    exact Nat.div_pos (by dsimp [plus1]; omega) he_pos
  have hplus1int_lt : plus1int < 2 ^ 32 := by
    have h1 : 2 ^ 32 ≤ 2 ^ e := Nat.pow_le_pow_right (by omega) he_lo
    have h2 : 2 ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
    have h3 : plus1 < 2 ^ 32 * 2 ^ e := by have := Nat.mul_le_mul_left (2 ^ 32) h1; omega
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h3)
  have hmp := maxPow10_bounds plus1int hplus1int_lt
  rcases hmp_eq : maxPow10NoMoreThan plus1int with ⟨mk, tm⟩
  rw [hmp_eq] at hmp
  dsimp only at hmp
  rcases hmp with ⟨hmk9, htm_eq, _, htm_le, hlt_10tm⟩
  have hpv_le : plus1 - vF ≤ delta1 := by dsimp [delta1, plus1, minus1]; omega
  have hgam_lo : -1057 ≤ gamma := by dsimp [gamma]; omega
  have hgam_hi : gamma ≤ 1042 := by dsimp [gamma]; omega
  exact ⟨hlz_b, ⟨hlz_s.2.1, hlz_s.2.2⟩, ⟨hidx_lt, hgam_lo, hgam_hi⟩,
    ⟨he_lo, he_hi, hsum⟩, ⟨hck_lo, hck_hi, hce_lo, hce_hi⟩,
    ⟨hplusF_ge, hplus1_lt, hminusF_ge, hmv, hvp⟩,
    ⟨hdelta4, hdelta_lt_p1, hpv_le, hratio⟩,
    ⟨hplus1int_pos, hplus1int_lt⟩,
    ⟨hmk9, htm_eq, by dsimp only; rw [← htm_eq]; exact htm_le (by omega),
      by dsimp only; rw [Nat.pow_succ 10 mk, Nat.mul_comm (10 ^ mk), ← htm_eq]; exact hlt_10tm⟩⟩

theorem grisu_bv_ofInt_sub {w : Nat} (a b : Int) :
    BitVec.ofInt w a - BitVec.ofInt w b = BitVec.ofInt w (a - b) := by
  rw [BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add, Int.sub_eq_add_neg]

theorem bv32_shl16_ashr16_eq_sext16 (x : BitVec 32) :
    BitVec.sshiftRight (x <<< (16 : Nat)) 16 = (x.truncate 16).signExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend, BitVec.truncate_eq_setWidth]
  simp only [hi, decide_true, Bool.true_and]
  by_cases h16 : i < 16
  · have hlt32 : 16 + i < 32 := by omega
    simp only [h16, hlt32, ↓reduceIte, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    simp [show ¬ (32 ≤ i) by omega, show ¬ (16 + i < 16) by omega, show 16 + i - 16 = i by omega]
  · have hge32 : ¬ (16 + i < 32) := by omega
    simp only [h16, hge32, ↓reduceIte, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth]
    simp [show ¬ (32 ≤ i) by omega]

theorem bv64_shl32_ashr32_eq_sext32 (x : BitVec 64) :
    BitVec.sshiftRight (x <<< (32 : Nat)) 32 = (x.truncate 32).signExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend, BitVec.truncate_eq_setWidth]
  simp only [hi, decide_true, Bool.true_and]
  by_cases h32 : i < 32
  · have hlt64 : 32 + i < 64 := by omega
    simp only [h32, hlt64, ↓reduceIte, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    simp [show ¬ (64 ≤ i) by omega, show ¬ (32 + i < 32) by omega, show 32 + i - 32 = i by omega]
  · have hge64 : ¬ (32 + i < 64) := by omega
    simp only [h32, hge64, ↓reduceIte, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth]
    simp [show ¬ (64 ≤ i) by omega]

theorem grisu_gamma_ashr16_eq {exp gamma : Int} {lz : Nat}
    (hgam : gamma = -32 - (exp - (lz : Int)) - 64)
    (hgam_lo : -1057 ≤ gamma) (hgam_hi : gamma ≤ 1042) :
    BitVec.sshiftRight
      ((0xffffffa0#32 - (((BitVec.ofInt 16 exp).zeroExtend 64).truncate 32 -
        (BitVec.ofNat 64 lz).truncate 32)) <<< (16 : Nat)) 16 =
      BitVec.ofInt 32 gamma := by
  rw [bv32_shl16_ashr16_eq_sext16]
  have h16 : (0xffffffa0#32 - (((BitVec.ofInt 16 exp).zeroExtend 64).truncate 32 -
      (BitVec.ofNat 64 lz).truncate 32)).truncate 16 = BitVec.ofInt 16 gamma := by
    have htr16_sub : ∀ x y : BitVec 32, (x - y).truncate 16 = x.truncate 16 - y.truncate 16 := fun x y => by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_sub]
      omega
    rw [htr16_sub, htr16_sub]
    have h1 : (0xffffffa0#32).truncate 16 = BitVec.ofInt 16 (-96) := by decide
    have h2 : (((BitVec.ofInt 16 exp).zeroExtend 64).truncate 32).truncate 16 = BitVec.ofInt 16 exp := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate_eq_setWidth]
    have h3 : ((BitVec.ofNat 64 lz).truncate 32).truncate 16 = BitVec.ofNat 16 lz := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate_eq_setWidth]
    rw [h1, h2, h3]
    rw [show BitVec.ofNat 16 lz = BitVec.ofInt 16 (lz : Int) from rfl,
        grisu_bv_ofInt_sub, grisu_bv_ofInt_sub]
    congr 1; omega
  rw [h16]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_ofInt, BitVec.toInt_ofInt]
  have h1 : gamma.bmod (2 ^ 16) = gamma := Int.bmod_eq_of_le (by omega) (by omega)
  have h2 : gamma.bmod (2 ^ 32) = gamma := Int.bmod_eq_of_le (by omega) (by omega)
  rw [h1, h2]

theorem grisu_x80_bv_eq {gamma : Int} {x80 : Nat}
    (hgam_lo : -1057 ≤ gamma)
    (hx80 : x80 = ((gamma - (-1087)) * 80).toNat) :
    0x153b0#32 + BitVec.ofInt 32 gamma * 0x50#32 = BitVec.ofNat 32 x80 := by
  rw [show (0x153b0#32 : BitVec 32) = BitVec.ofInt 32 86960 by decide,
      show (0x50#32 : BitVec 32) = BitVec.ofInt 32 80 by decide,
      ← BitVec.ofInt_mul, ← BitVec.ofInt_add,
      show BitVec.ofNat 32 x80 = BitVec.ofInt 32 (x80 : Int) from rfl]
  congr 1; omega

theorem grisu_idx_signExtend_eq {idx : Nat} (hidx : idx < 81) :
    (BitVec.ofNat 32 idx).signExtend 64 = BitVec.ofNat 64 idx := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide)]
  have h32 : (BitVec.ofNat 32 idx).toInt = (idx : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32)]
    simp [show 2 * idx < 2 ^ 32 by omega]
  have h64 : (BitVec.ofNat 64 idx).toInt = (idx : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)]
    simp [show 2 * idx < 2 ^ 64 by omega]
  rw [h32, h64]

theorem grisu_e_mod64_eq {exp ce : Int} {lz e : Nat}
    (he_hi : e ≤ 60)
    (hsum : exp - (lz : Int) + ce + 64 = -(e : Int)) :
    (0x0#32 - (((((BitVec.ofInt 16 exp).zeroExtend 64).truncate 32 -
      (BitVec.ofNat 64 lz).truncate 32).zeroExtend 64).truncate 32) -
      ((BitVec.ofInt 16 ce).zeroExtend 64).truncate 32).toNat % 64 = e := by
  have htr6_sub : ∀ a b : BitVec 32, (a - b).truncate 6 = a.truncate 6 - b.truncate 6 := fun a b => by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_sub]; omega
  have htr32_z : ∀ x : BitVec 32, (x.zeroExtend 64).truncate 32 = x := fun x => by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate_eq_setWidth]
  have htr6_z16 : ∀ k : Int, ((BitVec.ofInt 16 k).zeroExtend 64 |>.truncate 32).truncate 6 = BitVec.ofInt 6 k := fun k => by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofInt]
    omega
  have htr6_lz : ((BitVec.ofNat 64 lz).truncate 32).truncate 6 = BitVec.ofInt 6 (lz : Int) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
    omega
  have hgoal : (0x0#32 - (((((BitVec.ofInt 16 exp).zeroExtend 64).truncate 32 -
      (BitVec.ofNat 64 lz).truncate 32).zeroExtend 64).truncate 32) -
      ((BitVec.ofInt 16 ce).zeroExtend 64).truncate 32).truncate 6 = BitVec.ofInt 6 (e : Int) := by
    rw [htr32_z, htr6_sub, htr6_sub, htr6_sub, htr6_z16, htr6_z16, htr6_lz,
        show (0x0#32 : BitVec 32).truncate 6 = BitVec.ofInt 6 0 by decide,
        grisu_bv_ofInt_sub, grisu_bv_ofInt_sub, grisu_bv_ofInt_sub]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofInt]
    have hsum' : (0 - (exp - (lz : Int)) - ce) % 64 = (e : Int) % 64 := by omega
    exact congrArg Int.toNat hsum'
  have h := congrArg BitVec.toNat hgoal
  rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofInt] at h
  have he64 : ((e : Int) % ((2 ^ 6 : Nat) : Int)).toNat = e := by omega
  rw [he64] at h
  exact h

theorem grisu_exp_trunc16_eq {maxKappa : Nat} {ck expVal : Int}
    (hexp : expVal = (maxKappa : Int) - ck + 1) :
    ((((BitVec.ofNat 64 maxKappa).truncate 32 -
      ((BitVec.ofInt 16 ck).zeroExtend 64).truncate 32 + 0x1#32).zeroExtend 64).truncate 32).truncate 16 =
      BitVec.ofInt 16 expVal := by
  have htr32_z : ∀ x : BitVec 32, (x.zeroExtend 64).truncate 32 = x := fun x => by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate_eq_setWidth]
  have htr16_sub : ∀ x y : BitVec 32, (x - y + 0x1#32).truncate 16 =
      x.truncate 16 - y.truncate 16 + 0x1#16 := fun x y => by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [htr32_z, htr16_sub]
  have h1 : ((BitVec.ofNat 64 maxKappa).truncate 32).truncate 16 = BitVec.ofInt 16 (maxKappa : Int) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
    omega
  have h2 : (((BitVec.ofInt 16 ck).zeroExtend 64).truncate 32).truncate 16 = BitVec.ofInt 16 ck := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate_eq_setWidth]
  rw [h1, h2, show (0x1#16 : BitVec 16) = BitVec.ofInt 16 1 by decide,
      grisu_bv_ofInt_sub, ← BitVec.ofInt_add]
  congr 1; omega

theorem grisu_ge10000_iff {n : Nat} (hn : n < 2 ^ 32) :
    (0x271#32 ≤ ((BitVec.ofNat 64 n).truncate 32 >>> 4)) ↔ 10000 ≤ n := by
  rw [BitVec.le_def, BitVec.toNat_ushiftRight, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

theorem grisu_got_addr_eq (a : BitVec 64) :
    (a &&& 0xfffffffffffff000#64) + (a &&& 0x0000000000000fff#64) = a := by
  have hhi : a &&& 0xfffffffffffff000#64 = (a >>> 12) <<< 12 := by
    rw [show (0xfffffffffffff000#64 : BitVec 64) = ~~~0xfff#64 by decide]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    have hlo : (0xfff#64 : BitVec 64).getLsbD i = decide (i < 12) := by
      by_cases h12 : i < 12
      · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
               i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      · rw [BitVec.getLsbD_ofNat]
        simp only [hi, decide_true, Bool.true_and, h12, decide_false, Nat.testBit_eq_decide_div_mod_eq]
        have hpow : 4096 ≤ 2 ^ i := by
          calc 4096 = 2 ^ 12 := by decide
            _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
        have hdiv0 : (0xfff : Nat) / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
        simp [hdiv0]
    rw [hlo]
    by_cases h12 : i < 12
    · simp [h12]
    · simp [h12, hi, show 12 + (i - 12) = i by omega]
  rw [hhi]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
      BitVec.toNat_and, BitVec.toNat_ofNat]
  have hlo : a.toNat &&& (4095 % 2 ^ 64) = a.toNat % 2 ^ 12 := by
    rw [show (4095 % 2 ^ 64 : Nat) = 2 ^ 12 - 1 by decide]
    exact Nat.and_two_pow_sub_one_eq_mod a.toNat 12
  rw [hlo, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have ha : a.toNat < 2 ^ 64 := a.isLt
  have hdm := Nat.div_add_mod a.toNat (2 ^ 12)
  have hmul : a.toNat / 2 ^ 12 * 2 ^ 12 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hmul]
  omega

/-! ## 4. V4 Erased Stepping Helpers for Grisu3 -/

theorem wpOps_cons_umulh_erased
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (v1 v2 : VarId) (rest : List Op) (env : List Val) (k : List Val → SepProp) (P : SepProp)
    (vn vm : BitVec 64)
    (hIns : envGetList env [v1, v2] = [.int .w64 vn, .int .w64 vm])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.int .w64 (((vn.zeroExtend 128 * vm.zeroExtend 128) >>> 64).truncate 64) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.isaRaw 10 [v1, v2] :: rest) env k :=
  ProofLib.Arm64.V4.Bridges.wpOps_cons_umulh_erased hIns hRest

theorem grisu_scratch32_reclaim (base : BitVec 64) (v8 v16_2 : BitVec 64) (v16 : BitVec 16) :
    ptsToUninit base 8 ∗
    ptsTo (base + 8#64) .full (Arm64.leBytes64 v8) ∗
    ptsTo (base + 16#64) .full (Arm64.leBytes16 v16) ∗
    ptsToUninit (base + 18#64) 6 ∗
    ptsTo (base + 24#64) .full (Arm64.leBytes64 v16_2) ⊢
    |==> ptsToUninit base 32 := by
  have h1 : ptsTo (base + 8#64) .full (Arm64.leBytes64 v8) ⊢ |==> ptsToUninit (base + 8#64) 8 :=
    ptsTo_uninit_of_full _ _
  have h2 : ptsTo (base + 16#64) .full (Arm64.leBytes16 v16) ⊢ |==> ptsToUninit (base + 16#64) 2 :=
    ptsTo_uninit_of_full _ _
  have h3 : ptsTo (base + 24#64) .full (Arm64.leBytes64 v16_2) ⊢ |==> ptsToUninit (base + 24#64) 8 :=
    ptsTo_uninit_of_full _ _
  have hmerge :
      ptsToUninit base 8 ∗ ptsToUninit (base + 8#64) 8 ∗
      ptsToUninit (base + 16#64) 2 ∗ ptsToUninit (base + 18#64) 6 ∗
      ptsToUninit (base + 24#64) 8 ⊢ ptsToUninit base 32 := by
    have h01 : ptsToUninit base 8 ∗ ptsToUninit (base + 8#64) 8 = ptsToUninit base 16 :=
      (ptsToUninit_add (addr := base) (m := 8) (n := 8) (by decide)).symm
    have h23 : ptsToUninit (base + 16#64) 2 ∗ ptsToUninit (base + 18#64) 6 =
        ptsToUninit (base + 16#64) 8 := by
      have := (ptsToUninit_add (addr := base + 16#64) (m := 2) (n := 6) (by decide)).symm
      rw [show base + 16#64 + BitVec.ofNat 64 2 = base + 18#64 by bv_omega] at this
      exact this
    have h234 : ptsToUninit (base + 16#64) 8 ∗ ptsToUninit (base + 24#64) 8 =
        ptsToUninit (base + 16#64) 16 := by
      have := (ptsToUninit_add (addr := base + 16#64) (m := 8) (n := 8) (by decide)).symm
      rw [show base + 16#64 + BitVec.ofNat 64 8 = base + 24#64 by bv_omega] at this
      exact this
    have hall : ptsToUninit base 16 ∗ ptsToUninit (base + 16#64) 16 = ptsToUninit base 32 :=
      (ptsToUninit_add (addr := base) (m := 16) (n := 16) (by decide)).symm
    refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToUninit base 8 ∗ ptsToUninit (base + 8#64) 8) ∗
            ((ptsToUninit (base + 16#64) 2 ∗ ptsToUninit (base + 18#64) 6) ∗
             ptsToUninit (base + 24#64) 8)) ?_
    rw [h01, h23, h234, hall]
    exact Entails.rfl
  refine goal_bupd_trans _ (ptsToUninit base 8 ∗ ptsToUninit (base + 8#64) 8 ∗
      ptsTo (base + 16#64) .full (Arm64.leBytes16 v16) ∗ ptsToUninit (base + 18#64) 6 ∗
      ptsTo (base + 24#64) .full (Arm64.leBytes64 v16_2)) _ ?_ ?_
  · refine Entails.trans (by sep_perm :
        _ ⊢ ptsTo (base + 8#64) .full (Arm64.leBytes64 v8) ∗
            (ptsToUninit base 8 ∗ ptsTo (base + 16#64) .full (Arm64.leBytes16 v16) ∗
             ptsToUninit (base + 18#64) 6 ∗ ptsTo (base + 24#64) .full (Arm64.leBytes64 v16_2))) ?_
    refine Entails.trans (sepConj_mono_left _ h1) (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm)))
  · refine goal_bupd_trans _ (ptsToUninit base 8 ∗ ptsToUninit (base + 8#64) 8 ∗
        ptsToUninit (base + 16#64) 2 ∗ ptsToUninit (base + 18#64) 6 ∗
        ptsTo (base + 24#64) .full (Arm64.leBytes64 v16_2)) _ ?_ ?_
    · refine Entails.trans (by sep_perm :
          _ ⊢ ptsTo (base + 16#64) .full (Arm64.leBytes16 v16) ∗
              (ptsToUninit base 8 ∗ ptsToUninit (base + 8#64) 8 ∗
               ptsToUninit (base + 18#64) 6 ∗ ptsTo (base + 24#64) .full (Arm64.leBytes64 v16_2))) ?_
      refine Entails.trans (sepConj_mono_left _ h2) (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm)))
    · refine Entails.trans (by sep_perm :
          _ ⊢ ptsTo (base + 24#64) .full (Arm64.leBytes64 v16_2) ∗
              (ptsToUninit base 8 ∗ ptsToUninit (base + 8#64) 8 ∗
               ptsToUninit (base + 16#64) 2 ∗ ptsToUninit (base + 18#64) 6)) ?_
      refine Entails.trans (sepConj_mono_left _ h3) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
      exact Entails.trans (by sep_perm) hmerge

theorem grisu_scratch32_split (base : BitVec 64) :
    ptsToUninit base 32 ⊢
    ptsToUninit base 8 ∗
    ptsToUninit (base + 8#64) 8 ∗
    ptsToUninit (base + 16#64) 2 ∗
    ptsToUninit (base + 18#64) 6 ∗
    ptsToUninit (base + 24#64) 8 := by
  have h1 : ptsToUninit base 32 = ptsToUninit base 8 ∗ ptsToUninit (base + 8#64) 24 :=
    ptsToUninit_add (addr := base) (m := 8) (n := 24) (by decide)
  have h2 : ptsToUninit (base + 8#64) 24 = ptsToUninit (base + 8#64) 8 ∗ ptsToUninit (base + 16#64) 16 := by
    have := ptsToUninit_add (addr := base + 8#64) (m := 8) (n := 16) (by decide)
    rw [show base + 8#64 + BitVec.ofNat 64 8 = base + 16#64 by bv_omega] at this
    exact this
  have h3 : ptsToUninit (base + 16#64) 16 = ptsToUninit (base + 16#64) 2 ∗ ptsToUninit (base + 18#64) 14 := by
    have := ptsToUninit_add (addr := base + 16#64) (m := 2) (n := 14) (by decide)
    rw [show base + 16#64 + BitVec.ofNat 64 2 = base + 18#64 by bv_omega] at this
    exact this
  have h4 : ptsToUninit (base + 18#64) 14 = ptsToUninit (base + 18#64) 6 ∗ ptsToUninit (base + 24#64) 8 := by
    have := ptsToUninit_add (addr := base + 18#64) (m := 6) (n := 8) (by decide)
    rw [show base + 18#64 + BitVec.ofNat 64 6 = base + 24#64 by bv_omega] at this
    exact this
  rw [h1, h2, h3, h4]
  sep_perm

end

end VerifiedLibraries.RustStd.FloatV4

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.MathSpec.MlKem
public import Mathlib.FieldTheory.Finite.Basic
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemEncaps2Fips -- proof-setup: allow-public-import
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.NormNum.Prime
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt

/-!
# Algebraic Equivalence Proofs for ML-KEM / Kyber (`SpecLemmas.MathSpec.MlKem`)

Proves exact equational equivalences between the bit-exact FIPS 203 ML-KEM / Kyber specifications
(`LibsignalBinary/Specifications/CryptoGames/KEM/MlKem.lean`) and the declarative Mathlib
cyclotomic/CRT algebra (`LibsignalBinary/Specifications/MathSpec/MlKem.lean`):
1. `Fact (Nat.Prime 3329)` (`Field Fq`);
2. Homomorphic agreement of `zeroPoly`, `polyAdd`, `polySub`, `polyNttMul`, and `vecDotNtt` with
   `Rq`, `Tq`, and `vecDotTq`;
3. Full Cooley–Tukey / Gentleman–Sande NTT equivalence:
   * `toTq_polyNtt`: `toTq (polyNtt f) = ntt (toRq f)` for every 256-lane `f : Poly`;
   * `polyInvNtt_polyNtt_coeff` & `polyNtt_polyInvNtt_coeff`: exact pointwise inversion mod `3329`;
   * `ntt_bijective` & `nttEquiv : Rq ≃+* Tq`: full CRT ring isomorphism;
   * `toRq_polyInvNtt`: `toRq (polyInvNtt g) = invNtt (toTq g)`;
4. Isolated `libcrux` NEON `i16` quirk theorem:
   * `mlkem768Encaps2List_eq_math_of_valid`: on every `ValidEncaps1State`, `mlkem768Encaps2List`
     agrees bit-for-bit with textbook `mlkem768Encaps2Math`;
   * `validEncaps1State_of_encaps1`: every `mlkem768Incremental.encaps1` output satisfies
     `ValidEncaps1State`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.SpecLemmas.MathSpec.MlKem

open Polynomial (X C)
open CryptoGames.MLKEM (
  mlkemQ Poly zeroPoly bitRev7 fipsZetas polyAdd polySub nttStage polyNtt invNttStage polyInvNtt
  polyNttMul vecDotNtt mlkem768Encaps2List mlkem768Incremental
)
open CryptoVerification.MathSpec.MlKem (
  Fq zeta ringModPoly Rq nttExp nttFactorPoly Tq ntt invNtt VecTq vecDotTq
  toRq toTq toVecTq PolyBounded16Spec ValidEncaps1State poly16ToModQ mlkem768Encaps2Math
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt (
  foldl_range_stepK butterflyStage butterflyStage_size butterflyStage_getD
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt (
  PolyCanonical
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemEncaps2Fips (
  EsWellFormed mlkem768Encaps2Fips esWellFormed_of_encaps1
  mlkem768Encaps2List_eq_fips_of_esWellFormed
)

/-! ## 1. Prime Field $\mathbb{F}_{3329}$ & Basic Cast Helpers -/

theorem natPrime_3329 : Nat.Prime mlkemQ := by
  unfold mlkemQ
  norm_num

instance instFactPrimeMlkemQ : Fact (Nat.Prime mlkemQ) :=
  ⟨natPrime_3329⟩

private theorem natCast_mod_q (n : Nat) : ((n % mlkemQ : Nat) : Fq) = (n : Fq) :=
  ZMod.natCast_mod n mlkemQ

private theorem getD_ofFn {α : Type} {n : Nat} (f : Fin n → α) (i : Nat) (d : α) (hi : i < n) :
    (Array.ofFn f).getD i d = f ⟨i, hi⟩ := by
  simp [Array.getD, hi]

private theorem fipsZetas_getD (k : Nat) (hk : k < 128) :
    fipsZetas.getD k 0 = (17 ^ bitRev7 k) % mlkemQ := by
  unfold fipsZetas
  rw [getD_ofFn _ _ _ hk]

private theorem fipsZetas_cast (k : Nat) (hk : k < 128) :
    ((fipsZetas.getD k 0 : Nat) : Fq) = zeta ^ bitRev7 k := by
  rw [fipsZetas_getD k hk, natCast_mod_q]
  simp [zeta]

private theorem zeta_pow_128 : zeta ^ 128 = (-1 : Fq) := by decide

private theorem zeta_pow_256 : zeta ^ 256 = (1 : Fq) := by decide

private theorem zeta_pow_mod_256 (e : Nat) : zeta ^ (e % 256) = zeta ^ e := by
  conv => rhs; rw [← Nat.div_add_mod e 256, pow_add, pow_mul, zeta_pow_256, one_pow, one_mul]

private theorem nttRoot_sq (i : Fin 128) :
    AdjoinRoot.root (nttFactorPoly i) ^ 2 =
      AdjoinRoot.of (nttFactorPoly i) (zeta ^ nttExp i) := by
  have h0 : Polynomial.eval₂ (AdjoinRoot.of (nttFactorPoly i))
      (AdjoinRoot.root (nttFactorPoly i)) (nttFactorPoly i) = 0 :=
    AdjoinRoot.eval₂_root (nttFactorPoly i)
  unfold nttFactorPoly at h0
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_C] at h0
  exact sub_eq_zero.mp h0

/-! ## 2. Exact Ring-Operation Bridges (`zeroPoly`, `polyAdd`, `polySub`, `polyNttMul`, `vecDotNtt`) -/

theorem toRq_zeroPoly : toRq zeroPoly = 0 := by
  unfold toRq zeroPoly
  have hsum : (∑ j : Fin 256, C (((Array.replicate 256 0).getD j.val 0 : Nat) : Fq) * X ^ j.val) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [Array.getD, j.isLt]
  rw [hsum, map_zero]

theorem toTq_zeroPoly : toTq zeroPoly = 0 := by
  funext i
  unfold toTq zeroPoly
  have h0 : (Array.replicate 256 0).getD (2 * i.val) 0 = 0 := by simp [Array.getD, show 2 * i.val < 256 by omega]
  have h1 : (Array.replicate 256 0).getD (2 * i.val + 1) 0 = 0 := by
    simp [Array.getD, show 2 * i.val + 1 < 256 by omega]
  rw [h0, h1]
  simp

theorem toRq_polyAdd (a b : Poly) : toRq (polyAdd a b) = toRq a + toRq b := by
  unfold toRq polyAdd
  rw [← map_add, ← Finset.sum_add_distrib]
  apply congrArg (AdjoinRoot.mk ringModPoly)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [getD_ofFn _ _ _ j.isLt, natCast_mod_q, Nat.cast_add, map_add, add_mul]

theorem toRq_polySub (a b : Poly) : toRq (polySub a b) = toRq a - toRq b := by
  unfold toRq polySub
  rw [← map_sub, ← Finset.sum_sub_distrib]
  apply congrArg (AdjoinRoot.mk ringModPoly)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [getD_ofFn _ _ _ j.isLt, natCast_mod_q]
  have hle : b.getD j.val 0 % mlkemQ ≤ a.getD j.val 0 + mlkemQ := by
    have := Nat.mod_lt (b.getD j.val 0) (by decide : 0 < mlkemQ)
    omega
  rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero, natCast_mod_q, map_sub, sub_mul]

theorem toTq_polyAdd (a b : Poly) : toTq (polyAdd a b) = toTq a + toTq b := by
  funext i
  unfold toTq polyAdd
  change AdjoinRoot.mk (nttFactorPoly i) _ =
    AdjoinRoot.mk (nttFactorPoly i) _ + AdjoinRoot.mk (nttFactorPoly i) _
  rw [← map_add]
  congr 1
  rw [getD_ofFn _ _ _ (by omega), getD_ofFn _ _ _ (by omega),
    natCast_mod_q, natCast_mod_q, Nat.cast_add, Nat.cast_add, map_add, map_add]
  ring

theorem toTq_polySub (a b : Poly) : toTq (polySub a b) = toTq a - toTq b := by
  funext i
  unfold toTq polySub
  change AdjoinRoot.mk (nttFactorPoly i) _ =
    AdjoinRoot.mk (nttFactorPoly i) _ - AdjoinRoot.mk (nttFactorPoly i) _
  rw [← map_sub]
  congr 1
  rw [getD_ofFn _ _ _ (by omega), getD_ofFn _ _ _ (by omega), natCast_mod_q, natCast_mod_q]
  have hle0 : b.getD (2 * i.val) 0 % mlkemQ ≤ a.getD (2 * i.val) 0 + mlkemQ := by
    have := Nat.mod_lt (b.getD (2 * i.val) 0) (by decide : 0 < mlkemQ); omega
  have hle1 : b.getD (2 * i.val + 1) 0 % mlkemQ ≤ a.getD (2 * i.val + 1) 0 + mlkemQ := by
    have := Nat.mod_lt (b.getD (2 * i.val + 1) 0) (by decide : 0 < mlkemQ); omega
  rw [Nat.cast_sub hle0, Nat.cast_sub hle1, Nat.cast_add, Nat.cast_add,
    ZMod.natCast_self, add_zero, add_zero, natCast_mod_q, natCast_mod_q, map_sub, map_sub]
  ring

private theorem nttMul_gamma_exp (i : Fin 128) :
    nttExp i % 256 = (bitRev7 (64 + i.val / 2) + 128 * (i.val % 2)) % 256 := by
  revert i; decide

private theorem nttMul_gamma_cast (i : Fin 128) :
    let baseZeta := fipsZetas.getD (64 + i.val / 2) 0
    let gamma := if i.val % 2 == 0 then baseZeta else (mlkemQ - baseZeta) % mlkemQ
    ((gamma : Nat) : Fq) = zeta ^ nttExp i := by
  dsimp only
  have hk : 64 + i.val / 2 < 128 := by omega
  have hbase_lt : fipsZetas.getD (64 + i.val / 2) 0 < mlkemQ := by
    rw [fipsZetas_getD _ hk]; exact Nat.mod_lt _ (by decide)
  rw [← zeta_pow_mod_256 (nttExp i), nttMul_gamma_exp i, zeta_pow_mod_256]
  by_cases heven : i.val % 2 = 0
  · simp only [heven, beq_self_eq_true, ↓reduceIte, mul_zero, add_zero]
    exact fipsZetas_cast (64 + i.val / 2) hk
  · have hodd : i.val % 2 = 1 := by omega
    simp only [hodd, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, mul_one]
    rw [natCast_mod_q, Nat.cast_sub (le_of_lt hbase_lt), ZMod.natCast_self, zero_sub,
      fipsZetas_cast _ hk, pow_add, zeta_pow_128, mul_neg, mul_one]

/-- Exact equivalence between FIPS 203 Algorithm 11 (`polyNttMul`) and ring multiplication in $T_q$. -/
theorem toTq_polyNttMul (f g : Poly) : toTq (polyNttMul f g) = toTq f * toTq g := by
  funext i
  unfold toTq polyNttMul
  change AdjoinRoot.mk (nttFactorPoly i) _ =
    AdjoinRoot.mk (nttFactorPoly i) _ * AdjoinRoot.mk (nttFactorPoly i) _
  rw [getD_ofFn _ _ _ (by omega), getD_ofFn _ _ _ (by omega)]
  have hdiv0 : 2 * i.val / 2 = i.val := by omega
  have hdiv1 : (2 * i.val + 1) / 2 = i.val := by omega
  have hmod0 : 2 * i.val % 2 = 0 := by omega
  have hmod1 : (2 * i.val + 1) % 2 = 1 := by omega
  simp only [hdiv0, hdiv1, hmod0, hmod1, beq_self_eq_true, ↓reduceIte,
    show (1 == 0) = false from rfl, Bool.false_eq_true]
  set a0 : Fq := ((f.getD (2 * i.val) 0 : Nat) : Fq)
  set a1 : Fq := ((f.getD (2 * i.val + 1) 0 : Nat) : Fq)
  set b0 : Fq := ((g.getD (2 * i.val) 0 : Nat) : Fq)
  set b1 : Fq := ((g.getD (2 * i.val + 1) 0 : Nat) : Fq)
  have hcast0 :
      ((((f.getD (2 * i.val) 0 * g.getD (2 * i.val) 0 +
          f.getD (2 * i.val + 1) 0 * g.getD (2 * i.val + 1) 0 % mlkemQ *
            (if i.val % 2 == 0 then fipsZetas.getD (64 + i.val / 2) 0
             else (mlkemQ - fipsZetas.getD (64 + i.val / 2) 0) % mlkemQ)) % mlkemQ : Nat) : Fq)) =
        a0 * b0 + a1 * b1 * zeta ^ nttExp i := by
    rw [natCast_mod_q, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, natCast_mod_q,
      Nat.cast_mul, nttMul_gamma_cast i]
  have hcast1 :
      ((((f.getD (2 * i.val) 0 * g.getD (2 * i.val + 1) 0 +
          f.getD (2 * i.val + 1) 0 * g.getD (2 * i.val) 0) % mlkemQ : Nat) : Fq)) =
        a0 * b1 + a1 * b0 := by
    rw [natCast_mod_q, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
  rw [hcast0, hcast1]
  simp only [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
  rw [← nttRoot_sq i]
  ring

/-- Exact equivalence between `vecDotNtt` and `vecDotTq` for any module rank `k` (`k = 3, 4`). -/
theorem toTq_vecDotNtt (k : Nat) (a b : Array Poly) :
    toTq (vecDotNtt k a b) = vecDotTq (toVecTq k a) (toVecTq k b) := by
  unfold vecDotNtt vecDotTq toVecTq
  rw [Fin.sum_univ_eq_sum_range (fun j => toTq (a.getD j zeroPoly) * toTq (b.getD j zeroPoly)) k]
  induction k with
  | zero =>
    simp [toTq_zeroPoly]
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      toTq_polyAdd, toTq_polyNttMul, ih, Finset.sum_range_succ]

/-! ## 3. Forward NTT Equivalence (`toTq (polyNtt f) = ntt (toRq f)`) -/

private def nttPair (kInit blk a b : Nat) : Nat × Nat :=
  let zeta := fipsZetas.getD (kInit + blk) 0
  let t := (zeta * b) % mlkemQ
  ((a + t) % mlkemQ, (a + mlkemQ - t) % mlkemQ)

private theorem nttStage_eq_butterfly (len kInit : Nat) (f : Poly) :
    nttStage len kInit f =
      (butterflyStage len (nttPair kInit) 0 f, kInit + 256 / (2 * len)) := by
  unfold nttStage butterflyStage
  have h := foldl_range_stepK (256 / (2 * len))
    (fun cur k blk =>
      let start := blk * 2 * len
      let zeta := fipsZetas.getD k 0
      (List.range len).foldl
        (fun arr off =>
          let j := start + off
          let fj := arr.getD j 0
          let fjl := arr.getD (j + len) 0
          let t := (zeta * fjl) % mlkemQ
          let a' := (fj + t) % mlkemQ
          let b' := (fj + mlkemQ - t) % mlkemQ
          (arr.set! j a').set! (j + len) b')
        cur)
    (fun k => k + 1) (fun b => kInit + b) kInit (by simp) (fun b => by omega) f
  exact h

private theorem nttStage_snd (len kInit : Nat) (f : Poly) :
    (nttStage len kInit f).2 = kInit + 256 / (2 * len) := by
  rw [nttStage_eq_butterfly]

private theorem nttStage_size {len kInit : Nat} {f : Poly}
    (hsz : f.size = 256) (hlen : 0 < len) (hdiv : 2 * len ∣ 256) :
    (nttStage len kInit f).1.size = 256 := by
  rw [nttStage_eq_butterfly]
  exact butterflyStage_size (nttPair kInit) 0 hsz hlen hdiv

/-- Evaluate block `blk` of width `width` of `arr` at `r` inside `AdjoinRoot (nttFactorPoly i)`. -/
private noncomputable def evalBlock (i : Fin 128) (width blk : Nat) (arr : Poly) :
    AdjoinRoot (nttFactorPoly i) :=
  ∑ off ∈ Finset.range width,
    AdjoinRoot.of (nttFactorPoly i) ((arr.getD (blk * width + off) 0 : Nat) : Fq) *
      AdjoinRoot.root (nttFactorPoly i) ^ off

private theorem nttStage_evalBlock (i : Fin 128) (len kInit blk : Nat) (hiHalf : Bool)
    (f : Poly) (hsz : f.size = 256) (hlen : 0 < len) (hdiv : 2 * len ∣ 256)
    (hblk : blk < 256 / (2 * len))
    (hr : AdjoinRoot.root (nttFactorPoly i) ^ len =
      AdjoinRoot.of (nttFactorPoly i)
        (if hiHalf then -((fipsZetas.getD (kInit + blk) 0 : Nat) : Fq)
         else ((fipsZetas.getD (kInit + blk) 0 : Nat) : Fq))) :
    evalBlock i len (2 * blk + if hiHalf then 1 else 0) (nttStage len kInit f).1 =
      evalBlock i (2 * len) blk f := by
  have hblk_mul : 2 * len * (256 / (2 * len)) = 256 := Nat.mul_div_cancel' hdiv
  have h2len_sum :
      evalBlock i (2 * len) blk f =
        ∑ off ∈ Finset.range len,
          (AdjoinRoot.of (nttFactorPoly i) ((f.getD (blk * (2 * len) + off) 0 : Nat) : Fq) +
           AdjoinRoot.of (nttFactorPoly i) ((f.getD (blk * (2 * len) + len + off) 0 : Nat) : Fq) *
             AdjoinRoot.root (nttFactorPoly i) ^ len) *
            AdjoinRoot.root (nttFactorPoly i) ^ off := by
    unfold evalBlock
    conv_lhs => rw [show 2 * len = len + len by omega, Finset.sum_range_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun off _ => ?_
    have hidx : blk * (len + len) + (len + off) = blk * (2 * len) + len + off := by ring
    have hidx0 : blk * (len + len) + off = blk * (2 * len) + off := by ring
    rw [hidx, hidx0, pow_add, add_mul, mul_assoc]
  rw [h2len_sum]
  unfold evalBlock
  refine Finset.sum_congr rfl fun off hoff => ?_
  have hoff_lt : off < len := Finset.mem_range.mp hoff
  rw [nttStage_eq_butterfly]
  dsimp only
  have hblk_end : blk * (2 * len) + 2 * len ≤ 256 := by
    have hsucc : blk * (2 * len) + 2 * len = (blk + 1) * (2 * len) := by ring
    rw [hsucc]
    calc (blk + 1) * (2 * len) ≤ (256 / (2 * len)) * (2 * len) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = 256 := by rw [Nat.mul_comm]; exact hblk_mul
  cases hiHalf
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hr ⊢
    have hidx_eq : 2 * blk * len + off = blk * (2 * len) + off := by ring
    have hidx_lt : 2 * blk * len + off < 256 := by omega
    rw [butterflyStage_getD (nttPair kInit) 0 hsz hlen hdiv hidx_lt]
    have hdiv_blk : (2 * blk * len + off) / (2 * len) = blk := by
      rw [hidx_eq, Nat.mul_comm blk (2 * len), Nat.mul_add_div (by omega),
        Nat.div_eq_of_lt (by omega), add_zero]
    have hmod_off : (2 * blk * len + off) % (2 * len) = off := by
      rw [hidx_eq, Nat.mul_comm blk (2 * len), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    simp only [hdiv_blk, hmod_off, hoff_lt, ↓reduceIte, nttPair]
    rw [natCast_mod_q, Nat.cast_add, natCast_mod_q, Nat.cast_mul, hidx_eq,
      show blk * (2 * len) + off + len = blk * (2 * len) + len + off by omega, hr]
    simp only [map_add, map_mul]
    ring
  · simp only [↓reduceIte] at hr ⊢
    have hidx_eq : (2 * blk + 1) * len + off = blk * (2 * len) + len + off := by ring
    have hidx_lt : (2 * blk + 1) * len + off < 256 := by omega
    rw [butterflyStage_getD (nttPair kInit) 0 hsz hlen hdiv hidx_lt]
    have hdiv_blk : ((2 * blk + 1) * len + off) / (2 * len) = blk := by
      rw [hidx_eq, Nat.add_assoc, Nat.mul_comm blk (2 * len), Nat.mul_add_div (by omega),
        Nat.div_eq_of_lt (by omega), add_zero]
    have hmod_off : ((2 * blk + 1) * len + off) % (2 * len) = len + off := by
      rw [hidx_eq, Nat.add_assoc, Nat.mul_comm blk (2 * len), Nat.mul_add_mod,
        Nat.mod_eq_of_lt (by omega)]
    have hnot_lt : ¬ len + off < len := by omega
    simp only [hdiv_blk, hmod_off, hnot_lt, ↓reduceIte, nttPair]
    have hsub_idx : (2 * blk + 1) * len + off - len = blk * (2 * len) + off := by omega
    rw [hsub_idx, hidx_eq, natCast_mod_q]
    have hle : fipsZetas.getD (kInit + blk) 0 * f.getD (blk * (2 * len) + len + off) 0 % mlkemQ ≤
        f.getD (blk * (2 * len) + off) 0 + mlkemQ := by
      have := Nat.mod_lt (fipsZetas.getD (kInit + blk) 0 * f.getD (blk * (2 * len) + len + off) 0)
        (by decide : 0 < mlkemQ)
      omega
    rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero, natCast_mod_q, Nat.cast_mul, hr]
    simp only [map_sub, map_neg, map_mul]
    ring

private theorem stage_exp_mod_256 (s : Fin 7) (i : Fin 128) :
    (nttExp i * 2 ^ (6 - s.val)) % 256 =
      (bitRev7 (2 ^ s.val + i.val / 2 ^ (7 - s.val)) +
        128 * ((i.val / 2 ^ (6 - s.val)) % 2)) % 256 := by
  revert s i; decide

private theorem nttRoot_pow_stage (s : Fin 7) (i : Fin 128) :
    AdjoinRoot.root (nttFactorPoly i) ^ (2 ^ (7 - s.val)) =
      AdjoinRoot.of (nttFactorPoly i)
        (if decide ((i.val / 2 ^ (6 - s.val)) % 2 = 1) then
          -((fipsZetas.getD (2 ^ s.val + i.val / 2 ^ (7 - s.val)) 0 : Nat) : Fq)
         else
          ((fipsZetas.getD (2 ^ s.val + i.val / 2 ^ (7 - s.val)) 0 : Nat) : Fq)) := by
  have hexp : 2 ^ (7 - s.val) = 2 * 2 ^ (6 - s.val) := by
    have hs : 7 - s.val = (6 - s.val) + 1 := by omega
    rw [hs, pow_succ, Nat.mul_comm]
  have hlhs : AdjoinRoot.root (nttFactorPoly i) ^ (2 ^ (7 - s.val)) =
      AdjoinRoot.of (nttFactorPoly i)
        (zeta ^ (bitRev7 (2 ^ s.val + i.val / 2 ^ (7 - s.val)) +
          128 * ((i.val / 2 ^ (6 - s.val)) % 2))) := by
    calc AdjoinRoot.root (nttFactorPoly i) ^ (2 ^ (7 - s.val))
        = (AdjoinRoot.root (nttFactorPoly i) ^ 2) ^ (2 ^ (6 - s.val)) := by
          rw [hexp, pow_mul]
      _ = AdjoinRoot.of (nttFactorPoly i) (zeta ^ (nttExp i * 2 ^ (6 - s.val))) := by
          rw [nttRoot_sq i, ← map_pow, ← pow_mul]
      _ = AdjoinRoot.of (nttFactorPoly i)
            (zeta ^ (bitRev7 (2 ^ s.val + i.val / 2 ^ (7 - s.val)) +
              128 * ((i.val / 2 ^ (6 - s.val)) % 2))) := by
          rw [← zeta_pow_mod_256 (nttExp i * 2 ^ (6 - s.val)), stage_exp_mod_256 s i,
            zeta_pow_mod_256]
  rw [hlhs]
  have hk_lt : 2 ^ s.val + i.val / 2 ^ (7 - s.val) < 128 := by
    have hpow : 2 ^ (7 - s.val) * 2 ^ s.val = 128 := by
      rw [← pow_add, show 7 - s.val + s.val = 7 by omega]; decide
    have hdiv : i.val / 2 ^ (7 - s.val) < 2 ^ s.val := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, hpow]
      exact i.isLt
    have hpow_le : 2 ^ s.val ≤ 64 :=
      Nat.pow_le_pow_right (by omega) (show s.val ≤ 6 by omega)
    omega
  rw [fipsZetas_cast _ hk_lt]
  by_cases hbit : (i.val / 2 ^ (6 - s.val)) % 2 = 1
  · simp only [hbit, decide_true, ↓reduceIte, mul_one, pow_add, zeta_pow_128, mul_neg]
  · have hbit0 : (i.val / 2 ^ (6 - s.val)) % 2 = 0 := by omega
    rw [hbit0, mul_zero, add_zero]
    rfl

private theorem nttRoot_pow_concrete (s : Fin 7) (len kInit d : Nat)
    (hlen : 2 ^ (7 - s.val) = len) (hk : 2 ^ s.val = kInit) (hd : 2 ^ (6 - s.val) = d)
    (i : Fin 128) :
    AdjoinRoot.root (nttFactorPoly i) ^ len =
      AdjoinRoot.of (nttFactorPoly i)
        (if decide ((i.val / d) % 2 = 1) then
          -((fipsZetas.getD (kInit + i.val / len) 0 : Nat) : Fq)
        else
          ((fipsZetas.getD (kInit + i.val / len) 0 : Nat) : Fq)) := by
  rw [← hlen, ← hk, ← hd]
  exact nttRoot_pow_stage s i

private theorem ntt_toRq_eq_evalBlock (i : Fin 128) (f : Poly) :
    ntt (toRq f) i = evalBlock i 256 0 f := by
  unfold ntt toRq evalBlock
  simp only [RingHom.pi_apply, AdjoinRoot.lift_mk, Polynomial.eval₂_finsetSum,
    Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X]
  rw [Fin.sum_univ_eq_sum_range (fun j =>
    AdjoinRoot.of (nttFactorPoly i) ((f.getD j 0 : Nat) : Fq) *
      AdjoinRoot.root (nttFactorPoly i) ^ j) 256]
  simp

private theorem toTq_eq_evalBlock (i : Fin 128) (f : Poly) :
    toTq f i = evalBlock i 2 i.val f := by
  unfold toTq evalBlock
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one,
    pow_one, add_zero, map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
  rw [Nat.mul_comm i.val 2]

/-- Exact equivalence between FIPS 203 Algorithm 9 (`polyNtt`) and the declarative Mathlib ring
homomorphism `ntt : Rq →+* Tq` for every 256-coefficient polynomial `f`. -/
theorem toTq_polyNtt (f : Poly) (hsz : f.size = 256) :
    toTq (polyNtt f) = ntt (toRq f) := by
  funext i
  rw [toTq_eq_evalBlock, ntt_toRq_eq_evalBlock]
  unfold polyNtt
  have hk1 : (nttStage 128 1 f).2 = 2 := nttStage_snd 128 1 f
  have hsz1 : (nttStage 128 1 f).1.size = 256 := nttStage_size hsz (by omega) (by decide)
  rcases hf1 : nttStage 128 1 f with ⟨f1, k1⟩
  rw [hf1] at hk1 hsz1; dsimp only at hk1 hsz1 ⊢; subst hk1
  have hk2 : (nttStage 64 2 f1).2 = 4 := nttStage_snd 64 2 f1
  have hsz2 : (nttStage 64 2 f1).1.size = 256 := nttStage_size hsz1 (by omega) (by decide)
  rcases hf2 : nttStage 64 2 f1 with ⟨f2, k2⟩
  rw [hf2] at hk2 hsz2; dsimp only at hk2 hsz2 ⊢; subst hk2
  have hk3 : (nttStage 32 4 f2).2 = 8 := nttStage_snd 32 4 f2
  have hsz3 : (nttStage 32 4 f2).1.size = 256 := nttStage_size hsz2 (by omega) (by decide)
  rcases hf3 : nttStage 32 4 f2 with ⟨f3, k3⟩
  rw [hf3] at hk3 hsz3; dsimp only at hk3 hsz3 ⊢; subst hk3
  have hk4 : (nttStage 16 8 f3).2 = 16 := nttStage_snd 16 8 f3
  have hsz4 : (nttStage 16 8 f3).1.size = 256 := nttStage_size hsz3 (by omega) (by decide)
  rcases hf4 : nttStage 16 8 f3 with ⟨f4, k4⟩
  rw [hf4] at hk4 hsz4; dsimp only at hk4 hsz4 ⊢; subst hk4
  have hk5 : (nttStage 8 16 f4).2 = 32 := nttStage_snd 8 16 f4
  have hsz5 : (nttStage 8 16 f4).1.size = 256 := nttStage_size hsz4 (by omega) (by decide)
  rcases hf5 : nttStage 8 16 f4 with ⟨f5, k5⟩
  rw [hf5] at hk5 hsz5; dsimp only at hk5 hsz5 ⊢; subst hk5
  have hk6 : (nttStage 4 32 f5).2 = 64 := nttStage_snd 4 32 f5
  have hsz6 : (nttStage 4 32 f5).1.size = 256 := nttStage_size hsz5 (by omega) (by decide)
  rcases hf6 : nttStage 4 32 f5 with ⟨f6, k6⟩
  rw [hf6] at hk6 hsz6; dsimp only at hk6 hsz6 ⊢; subst hk6
  have hstep7 : evalBlock i 2 i.val (nttStage 2 64 f6).1 = evalBlock i 4 (i.val / 2) f6 := by
    have hidx : i.val = 2 * (i.val / 2) + if decide (i.val % 2 = 1) then 1 else 0 := by
      by_cases h : i.val % 2 = 1 <;> simp [h] <;> omega
    conv_lhs => rw [hidx]
    have hr := nttRoot_pow_concrete ⟨6, by omega⟩ 2 64 1 rfl rfl rfl i
    rw [Nat.div_one] at hr
    exact nttStage_evalBlock i 2 64 (i.val / 2) (decide (i.val % 2 = 1)) f6
      hsz6 (by omega) (by decide) (by omega) hr
  have hstep6 : evalBlock i 4 (i.val / 2) f6 = evalBlock i 8 (i.val / 4) f5 := by
    have hidx : i.val / 2 = 2 * (i.val / 4) + if decide ((i.val / 2) % 2 = 1) then 1 else 0 := by
      by_cases h : (i.val / 2) % 2 = 1 <;> simp [h] <;> omega
    have h6eq : f6 = (nttStage 4 32 f5).1 := by rw [hf6]
    rw [h6eq, hidx]
    exact nttStage_evalBlock i 4 32 (i.val / 4) (decide ((i.val / 2) % 2 = 1)) f5
      hsz5 (by omega) (by decide) (by omega)
      (nttRoot_pow_concrete ⟨5, by omega⟩ 4 32 2 rfl rfl rfl i)
  have hstep5 : evalBlock i 8 (i.val / 4) f5 = evalBlock i 16 (i.val / 8) f4 := by
    have hidx : i.val / 4 = 2 * (i.val / 8) + if decide ((i.val / 4) % 2 = 1) then 1 else 0 := by
      by_cases h : (i.val / 4) % 2 = 1 <;> simp [h] <;> omega
    have h5eq : f5 = (nttStage 8 16 f4).1 := by rw [hf5]
    rw [h5eq, hidx]
    exact nttStage_evalBlock i 8 16 (i.val / 8) (decide ((i.val / 4) % 2 = 1)) f4
      hsz4 (by omega) (by decide) (by omega)
      (nttRoot_pow_concrete ⟨4, by omega⟩ 8 16 4 rfl rfl rfl i)
  have hstep4 : evalBlock i 16 (i.val / 8) f4 = evalBlock i 32 (i.val / 16) f3 := by
    have hidx : i.val / 8 = 2 * (i.val / 16) + if decide ((i.val / 8) % 2 = 1) then 1 else 0 := by
      by_cases h : (i.val / 8) % 2 = 1 <;> simp [h] <;> omega
    have h4eq : f4 = (nttStage 16 8 f3).1 := by rw [hf4]
    rw [h4eq, hidx]
    exact nttStage_evalBlock i 16 8 (i.val / 16) (decide ((i.val / 8) % 2 = 1)) f3
      hsz3 (by omega) (by decide) (by omega)
      (nttRoot_pow_concrete ⟨3, by omega⟩ 16 8 8 rfl rfl rfl i)
  have hstep3 : evalBlock i 32 (i.val / 16) f3 = evalBlock i 64 (i.val / 32) f2 := by
    have hidx : i.val / 16 = 2 * (i.val / 32) + if decide ((i.val / 16) % 2 = 1) then 1 else 0 := by
      by_cases h : (i.val / 16) % 2 = 1 <;> simp [h] <;> omega
    have h3eq : f3 = (nttStage 32 4 f2).1 := by rw [hf3]
    rw [h3eq, hidx]
    exact nttStage_evalBlock i 32 4 (i.val / 32) (decide ((i.val / 16) % 2 = 1)) f2
      hsz2 (by omega) (by decide) (by omega)
      (nttRoot_pow_concrete ⟨2, by omega⟩ 32 4 16 rfl rfl rfl i)
  have hstep2 : evalBlock i 64 (i.val / 32) f2 = evalBlock i 128 (i.val / 64) f1 := by
    have hidx : i.val / 32 = 2 * (i.val / 64) + if decide ((i.val / 32) % 2 = 1) then 1 else 0 := by
      by_cases h : (i.val / 32) % 2 = 1 <;> simp [h] <;> omega
    have h2eq : f2 = (nttStage 64 2 f1).1 := by rw [hf2]
    rw [h2eq, hidx]
    exact nttStage_evalBlock i 64 2 (i.val / 64) (decide ((i.val / 32) % 2 = 1)) f1
      hsz1 (by omega) (by decide) (by omega)
      (nttRoot_pow_concrete ⟨1, by omega⟩ 64 2 32 rfl rfl rfl i)
  have hstep1 : evalBlock i 128 (i.val / 64) f1 = evalBlock i 256 0 f := by
    have hidx : i.val / 64 = 2 * 0 + if decide ((i.val / 64) % 2 = 1) then 1 else 0 := by
      by_cases h : (i.val / 64) % 2 = 1 <;> simp [h] <;> omega
    have h1eq : f1 = (nttStage 128 1 f).1 := by rw [hf1]
    rw [h1eq, hidx]
    have hr := nttRoot_pow_concrete ⟨0, by omega⟩ 128 1 64 rfl rfl rfl i
    rw [Nat.div_eq_of_lt i.isLt] at hr
    exact nttStage_evalBlock i 128 1 0 (decide ((i.val / 64) % 2 = 1)) f
      hsz (by omega) (by decide) (by omega) hr
  exact hstep7.trans (hstep6.trans (hstep5.trans (hstep4.trans (hstep3.trans (hstep2.trans hstep1)))))

/-! ## 4. Exact Inverse NTT Equivalence & CRT Ring Isomorphism $R_q \simeq+* T_q$ -/

private def invNttPair (kInit blk a b : Nat) : Nat × Nat :=
  let zeta := fipsZetas.getD (kInit - blk) 0
  ((a + b) % mlkemQ, (zeta * (b + mlkemQ - a)) % mlkemQ)

private theorem invNttStage_eq_butterfly (len kInit : Nat) (f : Poly) :
    invNttStage len kInit f =
      (butterflyStage len (invNttPair kInit) 0 f, kInit - 256 / (2 * len)) := by
  unfold invNttStage butterflyStage
  exact foldl_range_stepK (256 / (2 * len))
    (fun cur k blk =>
      let start := blk * 2 * len
      let zeta := fipsZetas.getD k 0
      (List.range len).foldl
        (fun arr off =>
          let j := start + off
          let t := arr.getD j 0
          let fjl := arr.getD (j + len) 0
          let a' := (t + fjl) % mlkemQ
          let b' := (zeta * (fjl + mlkemQ - t)) % mlkemQ
          (arr.set! j a').set! (j + len) b')
        cur)
    (fun k => k - 1) (fun b => kInit - b) kInit (by simp) (fun b => by omega) f

private theorem invNttStage_snd (len kInit : Nat) (f : Poly) :
    (invNttStage len kInit f).2 = kInit - 256 / (2 * len) := by
  rw [invNttStage_eq_butterfly]

private theorem invNttStage_size {len kInit : Nat} {f : Poly}
    (hsz : f.size = 256) (hlen : 0 < len) (hdiv : 2 * len ∣ 256) :
    (invNttStage len kInit f).1.size = 256 := by
  rw [invNttStage_eq_butterfly]
  exact butterflyStage_size (invNttPair kInit) 0 hsz hlen hdiv

private theorem zeta_pair_mul_neg_one (s : Fin 7) (blk : Fin 128)
    (hblk : blk.val < 2 ^ s.val) :
    ((fipsZetas.getD (2 ^ s.val + blk.val) 0 : Nat) : Fq) *
      ((fipsZetas.getD (2 * 2 ^ s.val - 1 - blk.val) 0 : Nat) : Fq) = -1 := by
  have hk1 : 2 ^ s.val + blk.val < 128 := by
    have : 2 ^ s.val ≤ 64 := Nat.pow_le_pow_right (by omega) (show s.val ≤ 6 by omega)
    omega
  have hk2 : 2 * 2 ^ s.val - 1 - blk.val < 128 := by
    have : 2 ^ s.val ≤ 64 := Nat.pow_le_pow_right (by omega) (show s.val ≤ 6 by omega)
    omega
  rw [fipsZetas_cast _ hk1, fipsZetas_cast _ hk2, ← pow_add]
  have hsum : (bitRev7 (2 ^ s.val + blk.val) + bitRev7 (2 * 2 ^ s.val - 1 - blk.val)) % 256 = 128 := by
    revert s blk hblk; decide
  rw [← zeta_pow_mod_256, hsum, zeta_pow_128]

private theorem nttStage_out_canonical {len kInit : Nat} {f : Poly}
    (hsz : f.size = 256) (hlen : 0 < len) (hdiv : 2 * len ∣ 256) :
    PolyCanonical (nttStage len kInit f).1 := by
  rw [nttStage_eq_butterfly]
  refine ⟨butterflyStage_size (nttPair kInit) 0 hsz hlen hdiv, fun idx hidx => ?_⟩
  rw [butterflyStage_getD (nttPair kInit) 0 hsz hlen hdiv hidx]
  dsimp only [nttPair]
  split_ifs <;> exact Nat.mod_lt _ (by decide)

private theorem invNttStage_out_canonical {len kInit : Nat} {f : Poly}
    (hsz : f.size = 256) (hlen : 0 < len) (hdiv : 2 * len ∣ 256) :
    PolyCanonical (invNttStage len kInit f).1 := by
  rw [invNttStage_eq_butterfly]
  refine ⟨butterflyStage_size (invNttPair kInit) 0 hsz hlen hdiv, fun idx hidx => ?_⟩
  rw [butterflyStage_getD (invNttPair kInit) 0 hsz hlen hdiv hidx]
  dsimp only [invNttPair]
  split_ifs <;> exact Nat.mod_lt _ (by decide)

/-- Pointwise relation: `invNttStage` applied to `c • nttStage f` scales every lane by `2 * c` in `Fq`. -/
private theorem invNttStage_nttStage_getD (s : Fin 7) (f g : Poly) (c : Fq)
    (hsz_f : f.size = 256) (hcan_g : PolyCanonical g)
    (hfg : ∀ idx < 256, ((g.getD idx 0 : Nat) : Fq) =
      c * (((nttStage (2 ^ (7 - s.val)) (2 ^ s.val) f).1.getD idx 0 : Nat) : Fq)) :
    ∀ idx < 256,
      (((invNttStage (2 ^ (7 - s.val)) (2 * 2 ^ s.val - 1) g).1.getD idx 0 : Nat) : Fq) =
        (2 * c) * ((f.getD idx 0 : Nat) : Fq) := by
  set len := 2 ^ (7 - s.val)
  have hlen : 0 < len := Nat.two_pow_pos _
  have h2len : 2 * len * 2 ^ s.val = 256 := by
    dsimp [len]
    rw [show 2 * 2 ^ (7 - s.val) = 2 ^ (8 - s.val) by
      rw [show 8 - s.val = (7 - s.val) + 1 by omega, pow_succ, Nat.mul_comm]]
    rw [← pow_add, show 8 - s.val + s.val = 8 by omega]
    decide
  have hdiv : 2 * len ∣ 256 := ⟨2 ^ s.val, h2len.symm⟩
  have hnblk : 256 / (2 * len) = 2 ^ s.val := by
    rw [← h2len]
    exact Nat.mul_div_cancel_left (2 ^ s.val) (by omega)
  intro idx hidx
  rw [invNttStage_eq_butterfly len (2 * 2 ^ s.val - 1) g]
  dsimp only
  rw [butterflyStage_getD (invNttPair (2 * 2 ^ s.val - 1)) 0 hcan_g.1 hlen hdiv hidx]
  set blk := idx / (2 * len)
  have hblk_lt : blk < 2 ^ s.val :=
    Nat.div_lt_of_lt_mul (by rw [h2len]; exact hidx)
  have hblk128 : blk < 128 := by
    have : 2 ^ s.val ≤ 64 := Nat.pow_le_pow_right (by omega) (show s.val ≤ 6 by omega)
    omega
  have hblk_end : 2 * len * blk + 2 * len ≤ 256 := by
    have hsucc : 2 * len * blk + 2 * len = (blk + 1) * (2 * len) := by ring
    rw [hsucc]
    calc (blk + 1) * (2 * len) ≤ 2 ^ s.val * (2 * len) := Nat.mul_le_mul_right _ (by omega)
      _ = 256 := by rw [Nat.mul_comm]; exact h2len
  have hzeta_prod := zeta_pair_mul_neg_one s ⟨blk, hblk128⟩ hblk_lt
  have hda : 2 * len * blk + idx % (2 * len) = idx := Nat.div_add_mod idx (2 * len)
  by_cases hrem : idx % (2 * len) < len
  · simp only [hrem, ↓reduceIte, invNttPair]
    rw [natCast_mod_q, Nat.cast_add]
    have hidx_len_lt : idx + len < 256 := by omega
    rw [hfg idx hidx, hfg (idx + len) hidx_len_lt]
    rw [nttStage_eq_butterfly, butterflyStage_getD (nttPair (2 ^ s.val)) 0 hsz_f hlen hdiv hidx,
      butterflyStage_getD (nttPair (2 ^ s.val)) 0 hsz_f hlen hdiv hidx_len_lt]
    have hq : idx + len = 2 * len * blk + (idx % (2 * len) + len) := by omega
    have hrem2_lt : idx % (2 * len) + len < 2 * len := by omega
    have hdiv2 : (idx + len) / (2 * len) = blk := by
      rw [hq, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hrem2_lt, add_zero]
    have hmod2 : ¬ (idx + len) % (2 * len) < len := by
      rw [hq, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem2_lt]; omega
    simp only [hrem, hdiv2, hmod2, ↓reduceIte, nttPair, Nat.add_sub_cancel]
    rw [natCast_mod_q, Nat.cast_add, natCast_mod_q]
    have hle : fipsZetas.getD (2 ^ s.val + blk) 0 * f.getD (idx + len) 0 % mlkemQ ≤
        f.getD idx 0 + mlkemQ := by
      have := Nat.mod_lt (fipsZetas.getD (2 ^ s.val + blk) 0 * f.getD (idx + len) 0)
        (by decide : 0 < mlkemQ)
      omega
    rw [natCast_mod_q, Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero, natCast_mod_q]
    ring
  · simp only [hrem, ↓reduceIte, invNttPair]
    have hge_len : len ≤ idx := by omega
    have hidx_sub_lt : idx - len < 256 := by omega
    have hle_sub : g.getD (idx - len) 0 ≤ g.getD idx 0 + mlkemQ := by
      have := hcan_g.2 (idx - len) hidx_sub_lt; omega
    rw [natCast_mod_q, Nat.cast_mul, Nat.cast_sub hle_sub, Nat.cast_add, ZMod.natCast_self,
      add_zero, hfg idx hidx, hfg (idx - len) hidx_sub_lt]
    rw [nttStage_eq_butterfly, butterflyStage_getD (nttPair (2 ^ s.val)) 0 hsz_f hlen hdiv hidx,
      butterflyStage_getD (nttPair (2 ^ s.val)) 0 hsz_f hlen hdiv hidx_sub_lt]
    have hmod_lt : idx % (2 * len) < 2 * len := Nat.mod_lt idx (by omega)
    have hq : idx - len = 2 * len * blk + (idx % (2 * len) - len) := by omega
    have hrem2_lt : idx % (2 * len) - len < len := by omega
    have hrem2_lt2 : idx % (2 * len) - len < 2 * len := by omega
    have hdiv2 : (idx - len) / (2 * len) = blk := by
      rw [hq, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hrem2_lt2, add_zero]
    have hmod2 : (idx - len) % (2 * len) < len := by
      rw [hq, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem2_lt2]; exact hrem2_lt
    simp only [hrem, hdiv2, hmod2, ↓reduceIte, nttPair, Nat.sub_add_cancel hge_len]
    have hle : fipsZetas.getD (2 ^ s.val + blk) 0 * f.getD idx 0 % mlkemQ ≤
        f.getD (idx - len) 0 + mlkemQ := by
      have := Nat.mod_lt (fipsZetas.getD (2 ^ s.val + blk) 0 * f.getD idx 0)
        (by decide : 0 < mlkemQ)
      omega
    rw [natCast_mod_q, Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero,
      natCast_mod_q, natCast_mod_q, Nat.cast_add, natCast_mod_q, Nat.cast_mul]
    linear_combination -2 * c * ((f.getD idx 0 : Nat) : Fq) * hzeta_prod

/-- Pointwise relation: `nttStage` applied to `c • invNttStage f` scales every lane by `2 * c` in `Fq`. -/
private theorem nttStage_invNttStage_getD (s : Fin 7) (f g : Poly) (c : Fq)
    (hcan_f : PolyCanonical f) (hsz_g : g.size = 256)
    (hfg : ∀ idx < 256, ((g.getD idx 0 : Nat) : Fq) =
      c * (((invNttStage (2 ^ (7 - s.val)) (2 * 2 ^ s.val - 1) f).1.getD idx 0 : Nat) : Fq)) :
    ∀ idx < 256,
      (((nttStage (2 ^ (7 - s.val)) (2 ^ s.val) g).1.getD idx 0 : Nat) : Fq) =
        (2 * c) * ((f.getD idx 0 : Nat) : Fq) := by
  set len := 2 ^ (7 - s.val)
  have hlen : 0 < len := Nat.two_pow_pos _
  have h2len : 2 * len * 2 ^ s.val = 256 := by
    dsimp [len]
    rw [show 2 * 2 ^ (7 - s.val) = 2 ^ (8 - s.val) by
      rw [show 8 - s.val = (7 - s.val) + 1 by omega, pow_succ, Nat.mul_comm]]
    rw [← pow_add, show 8 - s.val + s.val = 8 by omega]
    decide
  have hdiv : 2 * len ∣ 256 := ⟨2 ^ s.val, h2len.symm⟩
  have hnblk : 256 / (2 * len) = 2 ^ s.val := by
    rw [← h2len]
    exact Nat.mul_div_cancel_left (2 ^ s.val) (by omega)
  intro idx hidx
  rw [nttStage_eq_butterfly len (2 ^ s.val) g]
  dsimp only
  rw [butterflyStage_getD (nttPair (2 ^ s.val)) 0 hsz_g hlen hdiv hidx]
  set blk := idx / (2 * len)
  have hblk_lt : blk < 2 ^ s.val :=
    Nat.div_lt_of_lt_mul (by rw [h2len]; exact hidx)
  have hblk128 : blk < 128 := by
    have : 2 ^ s.val ≤ 64 := Nat.pow_le_pow_right (by omega) (show s.val ≤ 6 by omega)
    omega
  have hblk_end : 2 * len * blk + 2 * len ≤ 256 := by
    have hsucc : 2 * len * blk + 2 * len = (blk + 1) * (2 * len) := by ring
    rw [hsucc]
    calc (blk + 1) * (2 * len) ≤ 2 ^ s.val * (2 * len) := Nat.mul_le_mul_right _ (by omega)
      _ = 256 := by rw [Nat.mul_comm]; exact h2len
  have hzeta_prod := zeta_pair_mul_neg_one s ⟨blk, hblk128⟩ hblk_lt
  have hda : 2 * len * blk + idx % (2 * len) = idx := Nat.div_add_mod idx (2 * len)
  by_cases hrem : idx % (2 * len) < len
  · simp only [hrem, ↓reduceIte, nttPair]
    have hidx_len_lt : idx + len < 256 := by omega
    rw [natCast_mod_q, Nat.cast_add, natCast_mod_q, Nat.cast_mul,
      hfg idx hidx, hfg (idx + len) hidx_len_lt]
    rw [invNttStage_eq_butterfly len (2 * 2 ^ s.val - 1) f,
      butterflyStage_getD (invNttPair (2 * 2 ^ s.val - 1)) 0 hcan_f.1 hlen hdiv hidx,
      butterflyStage_getD (invNttPair (2 * 2 ^ s.val - 1)) 0 hcan_f.1 hlen hdiv hidx_len_lt]
    have hq : idx + len = 2 * len * blk + (idx % (2 * len) + len) := by omega
    have hrem2_lt : idx % (2 * len) + len < 2 * len := by omega
    have hdiv2 : (idx + len) / (2 * len) = blk := by
      rw [hq, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hrem2_lt, add_zero]
    have hmod2 : ¬ (idx + len) % (2 * len) < len := by
      rw [hq, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem2_lt]; omega
    simp only [hrem, hdiv2, hmod2, ↓reduceIte, invNttPair, Nat.add_sub_cancel]
    have hle_f : f.getD idx 0 ≤ f.getD (idx + len) 0 + mlkemQ := by
      have := hcan_f.2 idx hidx; omega
    rw [natCast_mod_q, Nat.cast_add, natCast_mod_q, Nat.cast_mul, Nat.cast_sub hle_f,
      Nat.cast_add, ZMod.natCast_self, add_zero]
    linear_combination c * (((f.getD (idx + len) 0 : Nat) : Fq) - ((f.getD idx 0 : Nat) : Fq)) * hzeta_prod
  · simp only [hrem, ↓reduceIte, nttPair]
    have hge_len : len ≤ idx := by omega
    have hidx_sub_lt : idx - len < 256 := by omega
    have hle_t : fipsZetas.getD (2 ^ s.val + blk) 0 * g.getD idx 0 % mlkemQ ≤
        g.getD (idx - len) 0 + mlkemQ := by
      have := Nat.mod_lt (fipsZetas.getD (2 ^ s.val + blk) 0 * g.getD idx 0)
        (by decide : 0 < mlkemQ)
      omega
    rw [natCast_mod_q, Nat.cast_sub hle_t, Nat.cast_add, ZMod.natCast_self, add_zero,
      natCast_mod_q, Nat.cast_mul, hfg idx hidx, hfg (idx - len) hidx_sub_lt]
    rw [invNttStage_eq_butterfly len (2 * 2 ^ s.val - 1) f,
      butterflyStage_getD (invNttPair (2 * 2 ^ s.val - 1)) 0 hcan_f.1 hlen hdiv hidx,
      butterflyStage_getD (invNttPair (2 * 2 ^ s.val - 1)) 0 hcan_f.1 hlen hdiv hidx_sub_lt]
    have hmod_lt : idx % (2 * len) < 2 * len := Nat.mod_lt idx (by omega)
    have hq : idx - len = 2 * len * blk + (idx % (2 * len) - len) := by omega
    have hrem2_lt : idx % (2 * len) - len < len := by omega
    have hrem2_lt2 : idx % (2 * len) - len < 2 * len := by omega
    have hdiv2 : (idx - len) / (2 * len) = blk := by
      rw [hq, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hrem2_lt2, add_zero]
    have hmod2 : (idx - len) % (2 * len) < len := by
      rw [hq, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem2_lt2]; exact hrem2_lt
    simp only [hrem, hdiv2, hmod2, ↓reduceIte, invNttPair, Nat.sub_add_cancel hge_len]
    have hle_f : f.getD (idx - len) 0 ≤ f.getD idx 0 + mlkemQ := by
      have := hcan_f.2 (idx - len) hidx_sub_lt; omega
    rw [natCast_mod_q, Nat.cast_add, natCast_mod_q, Nat.cast_mul, Nat.cast_sub hle_f,
      Nat.cast_add, ZMod.natCast_self, add_zero]
    linear_combination -c * (((f.getD idx 0 : Nat) : Fq) - ((f.getD (idx - len) 0 : Nat) : Fq)) * hzeta_prod

private theorem getD_eq_getElem_zero (a : Poly) (j : Nat) (hj : j < a.size) :
    a.getD j 0 = a[j]'hj := by
  simp only [Array.getD, hj, ↓reduceDIte]
  rfl

private theorem getD_map_scale (a : Poly) (hsz : a.size = 256) (j : Nat) (hj : j < 256) :
    (a.map fun c => (c * 3303) % mlkemQ).getD j 0 = (a.getD j 0 * 3303) % mlkemQ := by
  have hj1 : j < (a.map fun c => (c * 3303) % mlkemQ).size := by rw [Array.size_map, hsz]; exact hj
  have hj2 : j < a.size := by rw [hsz]; exact hj
  rw [getD_eq_getElem_zero _ j hj1, getD_eq_getElem_zero _ j hj2, Array.getElem_map]

private theorem invNttStage_nttStage_step (s : Fin 7) (len kF kI : Nat)
    (hlen : 2 ^ (7 - s.val) = len) (hkF : 2 ^ s.val = kF) (hkI : 2 * 2 ^ s.val - 1 = kI)
    (f g : Poly) (c : Fq) (hsz_f : f.size = 256) (hcan_g : PolyCanonical g)
    (hfg : ∀ idx < 256, ((g.getD idx 0 : Nat) : Fq) =
      c * (((nttStage len kF f).1.getD idx 0 : Nat) : Fq)) :
    ∀ idx < 256,
      (((invNttStage len kI g).1.getD idx 0 : Nat) : Fq) =
        (2 * c) * ((f.getD idx 0 : Nat) : Fq) := by
  subst hlen; subst hkF; subst hkI
  exact invNttStage_nttStage_getD s f g c hsz_f hcan_g hfg

private theorem nttStage_invNttStage_step (s : Fin 7) (len kF kI : Nat)
    (hlen : 2 ^ (7 - s.val) = len) (hkF : 2 ^ s.val = kF) (hkI : 2 * 2 ^ s.val - 1 = kI)
    (f g : Poly) (c : Fq) (hcan_f : PolyCanonical f) (hsz_g : g.size = 256)
    (hfg : ∀ idx < 256, ((g.getD idx 0 : Nat) : Fq) =
      c * (((invNttStage len kI f).1.getD idx 0 : Nat) : Fq)) :
    ∀ idx < 256,
      (((nttStage len kF g).1.getD idx 0 : Nat) : Fq) =
        (2 * c) * ((f.getD idx 0 : Nat) : Fq) := by
  subst hlen; subst hkF; subst hkI
  exact nttStage_invNttStage_getD s f g c hcan_f hsz_g hfg

/-- Exact coefficient-level inversion `polyInvNtt (polyNtt f) ≡ f (mod 3329)` for every 256-lane `f`. -/
theorem polyInvNtt_polyNtt_coeff (f : Poly) (hsz : f.size = 256) (idx : Nat) (hidx : idx < 256) :
    (((polyInvNtt (polyNtt f)).getD idx 0 : Nat) : Fq) = ((f.getD idx 0 : Nat) : Fq) := by
  unfold polyNtt polyInvNtt
  have hk1 : (nttStage 128 1 f).2 = 2 := nttStage_snd 128 1 f
  have hsz1 : (nttStage 128 1 f).1.size = 256 := nttStage_size hsz (by omega) (by decide)
  rcases hf1 : nttStage 128 1 f with ⟨f1, k1⟩
  rw [hf1] at hk1 hsz1; dsimp only at hk1 hsz1 ⊢; subst hk1
  have hk2 : (nttStage 64 2 f1).2 = 4 := nttStage_snd 64 2 f1
  have hsz2 : (nttStage 64 2 f1).1.size = 256 := nttStage_size hsz1 (by omega) (by decide)
  rcases hf2 : nttStage 64 2 f1 with ⟨f2, k2⟩
  rw [hf2] at hk2 hsz2; dsimp only at hk2 hsz2 ⊢; subst hk2
  have hk3 : (nttStage 32 4 f2).2 = 8 := nttStage_snd 32 4 f2
  have hsz3 : (nttStage 32 4 f2).1.size = 256 := nttStage_size hsz2 (by omega) (by decide)
  rcases hf3 : nttStage 32 4 f2 with ⟨f3, k3⟩
  rw [hf3] at hk3 hsz3; dsimp only at hk3 hsz3 ⊢; subst hk3
  have hk4 : (nttStage 16 8 f3).2 = 16 := nttStage_snd 16 8 f3
  have hsz4 : (nttStage 16 8 f3).1.size = 256 := nttStage_size hsz3 (by omega) (by decide)
  rcases hf4 : nttStage 16 8 f3 with ⟨f4, k4⟩
  rw [hf4] at hk4 hsz4; dsimp only at hk4 hsz4 ⊢; subst hk4
  have hk5 : (nttStage 8 16 f4).2 = 32 := nttStage_snd 8 16 f4
  have hsz5 : (nttStage 8 16 f4).1.size = 256 := nttStage_size hsz4 (by omega) (by decide)
  rcases hf5 : nttStage 8 16 f4 with ⟨f5, k5⟩
  rw [hf5] at hk5 hsz5; dsimp only at hk5 hsz5 ⊢; subst hk5
  have hk6 : (nttStage 4 32 f5).2 = 64 := nttStage_snd 4 32 f5
  have hsz6 : (nttStage 4 32 f5).1.size = 256 := nttStage_size hsz5 (by omega) (by decide)
  rcases hf6 : nttStage 4 32 f5 with ⟨f6, k6⟩
  rw [hf6] at hk6 hsz6; dsimp only at hk6 hsz6 ⊢; subst hk6
  have hcan7 : PolyCanonical (nttStage 2 64 f6).1 := nttStage_out_canonical hsz6 (by omega) (by decide)
  rcases hf7 : nttStage 2 64 f6 with ⟨f7, k7⟩
  rw [hf7] at hcan7; dsimp only at hcan7 ⊢
  have hki1 : (invNttStage 2 127 f7).2 = 63 := invNttStage_snd 2 127 f7
  have hcan_g1 : PolyCanonical (invNttStage 2 127 f7).1 := invNttStage_out_canonical hcan7.1 (by omega) (by decide)
  have hg1 : ∀ j < 256, (((invNttStage 2 127 f7).1.getD j 0 : Nat) : Fq) = (2 * 1) * ((f6.getD j 0 : Nat) : Fq) :=
    invNttStage_nttStage_step ⟨6, by omega⟩ 2 64 127 rfl rfl rfl f6 f7 1 hsz6 hcan7
      (fun j _ => by rw [hf7]; simp)
  rcases hrg1 : invNttStage 2 127 f7 with ⟨g1, ki1⟩
  rw [hrg1] at hki1 hcan_g1 hg1; dsimp only at hki1 hcan_g1 hg1 ⊢; subst hki1
  have hki2 : (invNttStage 4 63 g1).2 = 31 := invNttStage_snd 4 63 g1
  have hcan_g2 : PolyCanonical (invNttStage 4 63 g1).1 := invNttStage_out_canonical hcan_g1.1 (by omega) (by decide)
  have hg2 : ∀ j < 256, (((invNttStage 4 63 g1).1.getD j 0 : Nat) : Fq) = (2 * (2 * 1)) * ((f5.getD j 0 : Nat) : Fq) :=
    invNttStage_nttStage_step ⟨5, by omega⟩ 4 32 63 rfl rfl rfl f5 g1 (2 * 1) hsz5 hcan_g1
      (fun j hj => by rw [hf6]; exact hg1 j hj)
  rcases hrg2 : invNttStage 4 63 g1 with ⟨g2, ki2⟩
  rw [hrg2] at hki2 hcan_g2 hg2; dsimp only at hki2 hcan_g2 hg2 ⊢; subst hki2
  have hki3 : (invNttStage 8 31 g2).2 = 15 := invNttStage_snd 8 31 g2
  have hcan_g3 : PolyCanonical (invNttStage 8 31 g2).1 := invNttStage_out_canonical hcan_g2.1 (by omega) (by decide)
  have hg3 : ∀ j < 256, (((invNttStage 8 31 g2).1.getD j 0 : Nat) : Fq) = (2 * (2 * (2 * 1))) * ((f4.getD j 0 : Nat) : Fq) :=
    invNttStage_nttStage_step ⟨4, by omega⟩ 8 16 31 rfl rfl rfl f4 g2 _ hsz4 hcan_g2
      (fun j hj => by rw [hf5]; exact hg2 j hj)
  rcases hrg3 : invNttStage 8 31 g2 with ⟨g3, ki3⟩
  rw [hrg3] at hki3 hcan_g3 hg3; dsimp only at hki3 hcan_g3 hg3 ⊢; subst hki3
  have hki4 : (invNttStage 16 15 g3).2 = 7 := invNttStage_snd 16 15 g3
  have hcan_g4 : PolyCanonical (invNttStage 16 15 g3).1 := invNttStage_out_canonical hcan_g3.1 (by omega) (by decide)
  have hg4 : ∀ j < 256, (((invNttStage 16 15 g3).1.getD j 0 : Nat) : Fq) = (2 * (2 * (2 * (2 * 1)))) * ((f3.getD j 0 : Nat) : Fq) :=
    invNttStage_nttStage_step ⟨3, by omega⟩ 16 8 15 rfl rfl rfl f3 g3 _ hsz3 hcan_g3
      (fun j hj => by rw [hf4]; exact hg3 j hj)
  rcases hrg4 : invNttStage 16 15 g3 with ⟨g4, ki4⟩
  rw [hrg4] at hki4 hcan_g4 hg4; dsimp only at hki4 hcan_g4 hg4 ⊢; subst hki4
  have hki5 : (invNttStage 32 7 g4).2 = 3 := invNttStage_snd 32 7 g4
  have hcan_g5 : PolyCanonical (invNttStage 32 7 g4).1 := invNttStage_out_canonical hcan_g4.1 (by omega) (by decide)
  have hg5 : ∀ j < 256, (((invNttStage 32 7 g4).1.getD j 0 : Nat) : Fq) = (2 * (2 * (2 * (2 * (2 * 1))))) * ((f2.getD j 0 : Nat) : Fq) :=
    invNttStage_nttStage_step ⟨2, by omega⟩ 32 4 7 rfl rfl rfl f2 g4 _ hsz2 hcan_g4
      (fun j hj => by rw [hf3]; exact hg4 j hj)
  rcases hrg5 : invNttStage 32 7 g4 with ⟨g5, ki5⟩
  rw [hrg5] at hki5 hcan_g5 hg5; dsimp only at hki5 hcan_g5 hg5 ⊢; subst hki5
  have hki6 : (invNttStage 64 3 g5).2 = 1 := invNttStage_snd 64 3 g5
  have hcan_g6 : PolyCanonical (invNttStage 64 3 g5).1 := invNttStage_out_canonical hcan_g5.1 (by omega) (by decide)
  have hg6 : ∀ j < 256, (((invNttStage 64 3 g5).1.getD j 0 : Nat) : Fq) = (2 * (2 * (2 * (2 * (2 * (2 * 1)))))) * ((f1.getD j 0 : Nat) : Fq) :=
    invNttStage_nttStage_step ⟨1, by omega⟩ 64 2 3 rfl rfl rfl f1 g5 _ hsz1 hcan_g5
      (fun j hj => by rw [hf2]; exact hg5 j hj)
  rcases hrg6 : invNttStage 64 3 g5 with ⟨g6, ki6⟩
  rw [hrg6] at hki6 hcan_g6 hg6; dsimp only at hki6 hcan_g6 hg6 ⊢; subst hki6
  have hsz_g7 : (invNttStage 128 1 g6).1.size = 256 := invNttStage_size hcan_g6.1 (by omega) (by decide)
  have hg7 : ∀ j < 256, (((invNttStage 128 1 g6).1.getD j 0 : Nat) : Fq) = (2 * (2 * (2 * (2 * (2 * (2 * (2 * 1))))))) * ((f.getD j 0 : Nat) : Fq) :=
    invNttStage_nttStage_step ⟨0, by omega⟩ 128 1 1 rfl rfl rfl f g6 _ hsz hcan_g6
      (fun j hj => by rw [hf1]; exact hg6 j hj)
  rcases hrg7 : invNttStage 128 1 g6 with ⟨g7, ki7⟩
  rw [hrg7] at hsz_g7 hg7; dsimp only at hsz_g7 hg7 ⊢
  rw [getD_map_scale g7 hsz_g7 idx hidx, natCast_mod_q, Nat.cast_mul, hg7 idx hidx]
  have h128 : (2 * (2 * (2 * (2 * (2 * (2 * (2 * 1)))))) * (3303 : Fq)) = 1 := by decide
  calc (2 * (2 * (2 * (2 * (2 * (2 * (2 * 1)))))) : Fq) * ((f.getD idx 0 : Nat) : Fq) * ((3303 : Nat) : Fq)
      = (2 * (2 * (2 * (2 * (2 * (2 * (2 * 1)))))) * (3303 : Fq)) * ((f.getD idx 0 : Nat) : Fq) := by
        rw [Nat.cast_ofNat]; ring
    _ = ((f.getD idx 0 : Nat) : Fq) := by rw [h128, one_mul]

/-- Exact coefficient-level inversion `polyNtt (polyInvNtt g) ≡ g (mod 3329)` for every canonical `g`. -/
theorem polyNtt_polyInvNtt_coeff (g : Poly) (hcan : PolyCanonical g) (idx : Nat) (hidx : idx < 256) :
    (((polyNtt (polyInvNtt g)).getD idx 0 : Nat) : Fq) = ((g.getD idx 0 : Nat) : Fq) := by
  unfold polyInvNtt polyNtt
  have hki1 : (invNttStage 2 127 g).2 = 63 := invNttStage_snd 2 127 g
  have hcan1 : PolyCanonical (invNttStage 2 127 g).1 := invNttStage_out_canonical hcan.1 (by omega) (by decide)
  rcases hrg1 : invNttStage 2 127 g with ⟨g1, ki1⟩
  rw [hrg1] at hki1 hcan1; dsimp only at hki1 hcan1 ⊢; subst hki1
  have hki2 : (invNttStage 4 63 g1).2 = 31 := invNttStage_snd 4 63 g1
  have hcan2 : PolyCanonical (invNttStage 4 63 g1).1 := invNttStage_out_canonical hcan1.1 (by omega) (by decide)
  rcases hrg2 : invNttStage 4 63 g1 with ⟨g2, ki2⟩
  rw [hrg2] at hki2 hcan2; dsimp only at hki2 hcan2 ⊢; subst hki2
  have hki3 : (invNttStage 8 31 g2).2 = 15 := invNttStage_snd 8 31 g2
  have hcan3 : PolyCanonical (invNttStage 8 31 g2).1 := invNttStage_out_canonical hcan2.1 (by omega) (by decide)
  rcases hrg3 : invNttStage 8 31 g2 with ⟨g3, ki3⟩
  rw [hrg3] at hki3 hcan3; dsimp only at hki3 hcan3 ⊢; subst hki3
  have hki4 : (invNttStage 16 15 g3).2 = 7 := invNttStage_snd 16 15 g3
  have hcan4 : PolyCanonical (invNttStage 16 15 g3).1 := invNttStage_out_canonical hcan3.1 (by omega) (by decide)
  rcases hrg4 : invNttStage 16 15 g3 with ⟨g4, ki4⟩
  rw [hrg4] at hki4 hcan4; dsimp only at hki4 hcan4 ⊢; subst hki4
  have hki5 : (invNttStage 32 7 g4).2 = 3 := invNttStage_snd 32 7 g4
  have hcan5 : PolyCanonical (invNttStage 32 7 g4).1 := invNttStage_out_canonical hcan4.1 (by omega) (by decide)
  rcases hrg5 : invNttStage 32 7 g4 with ⟨g5, ki5⟩
  rw [hrg5] at hki5 hcan5; dsimp only at hki5 hcan5 ⊢; subst hki5
  have hki6 : (invNttStage 64 3 g5).2 = 1 := invNttStage_snd 64 3 g5
  have hcan6 : PolyCanonical (invNttStage 64 3 g5).1 := invNttStage_out_canonical hcan5.1 (by omega) (by decide)
  rcases hrg6 : invNttStage 64 3 g5 with ⟨g6, ki6⟩
  rw [hrg6] at hki6 hcan6; dsimp only at hki6 hcan6 ⊢; subst hki6
  have hsz7 : (invNttStage 128 1 g6).1.size = 256 := invNttStage_size hcan6.1 (by omega) (by decide)
  rcases hrg7 : invNttStage 128 1 g6 with ⟨g7, ki7⟩
  rw [hrg7] at hsz7; dsimp only at hsz7 ⊢
  generalize hgsc : (g7.map fun c => (c * 3303) % mlkemQ) = gScaled
  have hsz_sc : gScaled.size = 256 := by rw [← hgsc, Array.size_map, hsz7]
  have hsc : ∀ j < 256, ((gScaled.getD j 0 : Nat) : Fq) = (3303 : Fq) * ((g7.getD j 0 : Nat) : Fq) := by
    intro j hj
    rw [← hgsc, getD_map_scale g7 hsz7 j hj, natCast_mod_q, Nat.cast_mul, Nat.cast_ofNat, mul_comm]
  have hk1 : (nttStage 128 1 gScaled).2 = 2 := nttStage_snd 128 1 gScaled
  have hsz_f1 : (nttStage 128 1 gScaled).1.size = 256 := nttStage_size hsz_sc (by omega) (by decide)
  have hf1 : ∀ j < 256, (((nttStage 128 1 gScaled).1.getD j 0 : Nat) : Fq) = (2 * 3303) * ((g6.getD j 0 : Nat) : Fq) :=
    nttStage_invNttStage_step ⟨0, by omega⟩ 128 1 1 rfl rfl rfl g6 gScaled 3303 hcan6 hsz_sc
      (fun j hj => by rw [hrg7]; exact hsc j hj)
  rcases hrf1 : nttStage 128 1 gScaled with ⟨f1, k1⟩
  rw [hrf1] at hk1 hsz_f1 hf1; dsimp only at hk1 hsz_f1 hf1 ⊢; subst hk1
  have hk2 : (nttStage 64 2 f1).2 = 4 := nttStage_snd 64 2 f1
  have hsz_f2 : (nttStage 64 2 f1).1.size = 256 := nttStage_size hsz_f1 (by omega) (by decide)
  have hf2 : ∀ j < 256, (((nttStage 64 2 f1).1.getD j 0 : Nat) : Fq) = (2 * (2 * 3303)) * ((g5.getD j 0 : Nat) : Fq) :=
    nttStage_invNttStage_step ⟨1, by omega⟩ 64 2 3 rfl rfl rfl g5 f1 _ hcan5 hsz_f1
      (fun j hj => by rw [hrg6]; exact hf1 j hj)
  rcases hrf2 : nttStage 64 2 f1 with ⟨f2, k2⟩
  rw [hrf2] at hk2 hsz_f2 hf2; dsimp only at hk2 hsz_f2 hf2 ⊢; subst hk2
  have hk3 : (nttStage 32 4 f2).2 = 8 := nttStage_snd 32 4 f2
  have hsz_f3 : (nttStage 32 4 f2).1.size = 256 := nttStage_size hsz_f2 (by omega) (by decide)
  have hf3 : ∀ j < 256, (((nttStage 32 4 f2).1.getD j 0 : Nat) : Fq) = (2 * (2 * (2 * 3303))) * ((g4.getD j 0 : Nat) : Fq) :=
    nttStage_invNttStage_step ⟨2, by omega⟩ 32 4 7 rfl rfl rfl g4 f2 _ hcan4 hsz_f2
      (fun j hj => by rw [hrg5]; exact hf2 j hj)
  rcases hrf3 : nttStage 32 4 f2 with ⟨f3, k3⟩
  rw [hrf3] at hk3 hsz_f3 hf3; dsimp only at hk3 hsz_f3 hf3 ⊢; subst hk3
  have hk4 : (nttStage 16 8 f3).2 = 16 := nttStage_snd 16 8 f3
  have hsz_f4 : (nttStage 16 8 f3).1.size = 256 := nttStage_size hsz_f3 (by omega) (by decide)
  have hf4 : ∀ j < 256, (((nttStage 16 8 f3).1.getD j 0 : Nat) : Fq) = (2 * (2 * (2 * (2 * 3303)))) * ((g3.getD j 0 : Nat) : Fq) :=
    nttStage_invNttStage_step ⟨3, by omega⟩ 16 8 15 rfl rfl rfl g3 f3 _ hcan3 hsz_f3
      (fun j hj => by rw [hrg4]; exact hf3 j hj)
  rcases hrf4 : nttStage 16 8 f3 with ⟨f4, k4⟩
  rw [hrf4] at hk4 hsz_f4 hf4; dsimp only at hk4 hsz_f4 hf4 ⊢; subst hk4
  have hk5 : (nttStage 8 16 f4).2 = 32 := nttStage_snd 8 16 f4
  have hsz_f5 : (nttStage 8 16 f4).1.size = 256 := nttStage_size hsz_f4 (by omega) (by decide)
  have hf5 : ∀ j < 256, (((nttStage 8 16 f4).1.getD j 0 : Nat) : Fq) = (2 * (2 * (2 * (2 * (2 * 3303))))) * ((g2.getD j 0 : Nat) : Fq) :=
    nttStage_invNttStage_step ⟨4, by omega⟩ 8 16 31 rfl rfl rfl g2 f4 _ hcan2 hsz_f4
      (fun j hj => by rw [hrg3]; exact hf4 j hj)
  rcases hrf5 : nttStage 8 16 f4 with ⟨f5, k5⟩
  rw [hrf5] at hk5 hsz_f5 hf5; dsimp only at hk5 hsz_f5 hf5 ⊢; subst hk5
  have hk6 : (nttStage 4 32 f5).2 = 64 := nttStage_snd 4 32 f5
  have hsz_f6 : (nttStage 4 32 f5).1.size = 256 := nttStage_size hsz_f5 (by omega) (by decide)
  have hf6 : ∀ j < 256, (((nttStage 4 32 f5).1.getD j 0 : Nat) : Fq) = (2 * (2 * (2 * (2 * (2 * (2 * 3303)))))) * ((g1.getD j 0 : Nat) : Fq) :=
    nttStage_invNttStage_step ⟨5, by omega⟩ 4 32 63 rfl rfl rfl g1 f5 _ hcan1 hsz_f5
      (fun j hj => by rw [hrg2]; exact hf5 j hj)
  rcases hrf6 : nttStage 4 32 f5 with ⟨f6, k6⟩
  rw [hrf6] at hk6 hsz_f6 hf6; dsimp only at hk6 hsz_f6 hf6 ⊢; subst hk6
  have hf7 : ∀ j < 256, (((nttStage 2 64 f6).1.getD j 0 : Nat) : Fq) = (2 * (2 * (2 * (2 * (2 * (2 * (2 * 3303))))))) * ((g.getD j 0 : Nat) : Fq) :=
    nttStage_invNttStage_step ⟨6, by omega⟩ 2 64 127 rfl rfl rfl g f6 _ hcan hsz_f6
      (fun j hj => by rw [hrg1]; exact hf6 j hj)
  have h128 : (2 * (2 * (2 * (2 * (2 * (2 * (2 * (3303 : Fq)))))))) = 1 := by decide
  rw [hf7 idx hidx, h128, one_mul]

/-- Round-trip identity in $R_q$: `toRq (polyInvNtt (polyNtt f)) = toRq f`. -/
theorem toRq_polyInvNtt_polyNtt (f : Poly) (hsz : f.size = 256) :
    toRq (polyInvNtt (polyNtt f)) = toRq f := by
  unfold toRq
  apply congrArg (AdjoinRoot.mk ringModPoly)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [polyInvNtt_polyNtt_coeff f hsz j.val j.isLt]

/-- Round-trip identity in $T_q$: `toTq (polyNtt (polyInvNtt g)) = toTq g`. -/
theorem toTq_polyNtt_polyInvNtt (g : Poly) (hcan : PolyCanonical g) :
    toTq (polyNtt (polyInvNtt g)) = toTq g := by
  funext i
  unfold toTq
  rw [polyNtt_polyInvNtt_coeff g hcan (2 * i.val) (by omega),
    polyNtt_polyInvNtt_coeff g hcan (2 * i.val + 1) (by omega)]

private theorem ringModPoly_monic : ringModPoly.Monic := by
  unfold ringModPoly
  have hdeg : (1 : Polynomial Fq).degree < ((X : Polynomial Fq) ^ 256).degree := by
    rw [Polynomial.degree_X_pow]
    exact lt_of_le_of_lt Polynomial.degree_one_le (WithBot.coe_lt_coe.mpr (by omega))
  exact (Polynomial.monic_X_pow 256).add_of_left hdeg

private theorem ringModPoly_natDegree : ringModPoly.natDegree = 256 := by
  unfold ringModPoly
  have hlt : (1 : Polynomial Fq).natDegree < ((X : Polynomial Fq) ^ 256).natDegree := by simp
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt]
  exact Polynomial.natDegree_X_pow 256

private theorem nttFactorPoly_monic (i : Fin 128) : (nttFactorPoly i).Monic := by
  unfold nttFactorPoly
  have hdeg : (C (zeta ^ nttExp i) : Polynomial Fq).degree < ((X : Polynomial Fq) ^ 2).degree := by
    rw [Polynomial.degree_X_pow]
    exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr (by omega))
  exact (Polynomial.monic_X_pow 2).sub_of_left hdeg

private theorem nttFactorPoly_natDegree (i : Fin 128) : (nttFactorPoly i).natDegree = 2 := by
  unfold nttFactorPoly
  have hlt : (C (zeta ^ nttExp i) : Polynomial Fq).natDegree < ((X : Polynomial Fq) ^ 2).natDegree := by simp
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt]
  exact Polynomial.natDegree_X_pow 2

private theorem toRq_surjective_canonical (x : Rq) :
    ∃ f : Poly, PolyCanonical f ∧ toRq f = x := by
  refine AdjoinRoot.induction_on (f := ringModPoly) x fun p => ?_
  set r := p %ₘ ringModPoly
  have hmod : AdjoinRoot.mk ringModPoly p = AdjoinRoot.mk ringModPoly r := by
    have hdiv := Polynomial.modByMonic_add_div p ringModPoly
    have hmk := congrArg (AdjoinRoot.mk ringModPoly) hdiv
    simp only [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero] at hmk
    exact hmk.symm
  have hdeg : r.degree < 256 := by
    have hlt := Polynomial.degree_modByMonic_lt p ringModPoly_monic
    rwa [Polynomial.degree_eq_natDegree ringModPoly_monic.ne_zero, ringModPoly_natDegree] at hlt
  refine ⟨Array.ofFn (n := 256) fun j => (r.coeff j.val).val,
    ⟨by simp, fun i hi => by rw [getD_ofFn _ _ _ hi]; exact ZMod.val_lt _⟩, ?_⟩
  rw [hmod]
  unfold toRq
  congr 1
  ext k
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : k < 256
  · rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin 256)]
    · rw [getD_ofFn _ _ _ hk, ZMod.natCast_zmod_val]
      simp
    · intro j _ hne
      have hkj : k ≠ j.val := fun h => hne (Fin.ext h.symm)
      simp [hkj]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hle : (256 : WithBot ℕ) ≤ (k : WithBot ℕ) :=
      WithBot.coe_le_coe.mpr (Nat.le_of_not_lt hk)
    rw [Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hdeg hle)]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hkj : k ≠ j.val := by omega
    simp [hkj]

private theorem toTq_surjective_canonical (y : Tq) :
    ∃ g : Poly, PolyCanonical g ∧ toTq g = y := by
  have hex : ∀ i : Fin 128, ∃ p : Polynomial Fq, p.degree < 2 ∧ AdjoinRoot.mk (nttFactorPoly i) p = y i := by
    intro i
    refine AdjoinRoot.induction_on (f := nttFactorPoly i) (y i) fun p => ?_
    refine ⟨p %ₘ nttFactorPoly i, ?_, ?_⟩
    · have hlt := Polynomial.degree_modByMonic_lt p (nttFactorPoly_monic i)
      rwa [Polynomial.degree_eq_natDegree (nttFactorPoly_monic i).ne_zero, nttFactorPoly_natDegree i] at hlt
    · have hdiv := Polynomial.modByMonic_add_div p (nttFactorPoly i)
      have hmk := congrArg (AdjoinRoot.mk (nttFactorPoly i)) hdiv
      simp only [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero] at hmk
      exact hmk
  choose r hdeg hmk using hex
  refine ⟨Array.ofFn (n := 256) fun idx =>
      if idx.val % 2 = 0 then ((r ⟨idx.val / 2, by omega⟩).coeff 0).val
      else ((r ⟨idx.val / 2, by omega⟩).coeff 1).val,
    ⟨by simp, fun idx hidx => by
      rw [getD_ofFn _ _ _ hidx]
      split_ifs <;> exact ZMod.val_lt _⟩, ?_⟩
  funext i
  rw [← hmk i]
  unfold toTq
  congr 1
  ext k
  rw [getD_ofFn _ _ _ (by omega), getD_ofFn _ _ _ (by omega)]
  have hdiv0 : (2 * i.val) / 2 = i.val := by omega
  have hdiv1 : (2 * i.val + 1) / 2 = i.val := by omega
  have hmod0 : (2 * i.val) % 2 = 0 := by omega
  have hmod1 : (2 * i.val + 1) % 2 = 1 := by omega
  have hfin0 : (⟨(2 * i.val) / 2, by omega⟩ : Fin 128) = i := Fin.ext hdiv0
  have hfin1 : (⟨(2 * i.val + 1) / 2, by omega⟩ : Fin 128) = i := Fin.ext hdiv1
  simp only [hmod0, hmod1, ↓reduceIte, Nat.one_ne_zero, hfin0, hfin1,
    ZMod.natCast_zmod_val, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]
  match k with
  | 0 => simp
  | 1 => simp
  | k + 2 =>
    have hle : ((2 : ℕ) : WithBot ℕ) ≤ ((k + 2 : ℕ) : WithBot ℕ) :=
      WithBot.coe_le_coe.mpr (Nat.le_add_left 2 k)
    have hrc : (r i).coeff (k + 2) = 0 :=
      Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (hdeg i) hle)
    rw [hrc]
    simp

private theorem polyInvNtt_size {g : Poly} (hsz : g.size = 256) : (polyInvNtt g).size = 256 := by
  unfold polyInvNtt
  have hki1 : (invNttStage 2 127 g).2 = 63 := invNttStage_snd 2 127 g
  have h1 : (invNttStage 2 127 g).1.size = 256 := invNttStage_size hsz (by omega) (by decide)
  rcases hrg1 : invNttStage 2 127 g with ⟨g1, ki1⟩
  rw [hrg1] at hki1 h1; dsimp only at hki1 h1 ⊢; subst hki1
  have hki2 : (invNttStage 4 63 g1).2 = 31 := invNttStage_snd 4 63 g1
  have h2 : (invNttStage 4 63 g1).1.size = 256 := invNttStage_size h1 (by omega) (by decide)
  rcases hrg2 : invNttStage 4 63 g1 with ⟨g2, ki2⟩
  rw [hrg2] at hki2 h2; dsimp only at hki2 h2 ⊢; subst hki2
  have hki3 : (invNttStage 8 31 g2).2 = 15 := invNttStage_snd 8 31 g2
  have h3 : (invNttStage 8 31 g2).1.size = 256 := invNttStage_size h2 (by omega) (by decide)
  rcases hrg3 : invNttStage 8 31 g2 with ⟨g3, ki3⟩
  rw [hrg3] at hki3 h3; dsimp only at hki3 h3 ⊢; subst hki3
  have hki4 : (invNttStage 16 15 g3).2 = 7 := invNttStage_snd 16 15 g3
  have h4 : (invNttStage 16 15 g3).1.size = 256 := invNttStage_size h3 (by omega) (by decide)
  rcases hrg4 : invNttStage 16 15 g3 with ⟨g4, ki4⟩
  rw [hrg4] at hki4 h4; dsimp only at hki4 h4 ⊢; subst hki4
  have hki5 : (invNttStage 32 7 g4).2 = 3 := invNttStage_snd 32 7 g4
  have h5 : (invNttStage 32 7 g4).1.size = 256 := invNttStage_size h4 (by omega) (by decide)
  rcases hrg5 : invNttStage 32 7 g4 with ⟨g5, ki5⟩
  rw [hrg5] at hki5 h5; dsimp only at hki5 h5 ⊢; subst hki5
  have hki6 : (invNttStage 64 3 g5).2 = 1 := invNttStage_snd 64 3 g5
  have h6 : (invNttStage 64 3 g5).1.size = 256 := invNttStage_size h5 (by omega) (by decide)
  rcases hrg6 : invNttStage 64 3 g5 with ⟨g6, ki6⟩
  rw [hrg6] at hki6 h6; dsimp only at hki6 h6 ⊢; subst hki6
  rw [Array.size_map]
  exact invNttStage_size h6 (by omega) (by decide)

/-- `ntt : Rq →+* Tq` is bijective (CRT isomorphism $R_q \cong T_q$). -/
theorem ntt_bijective : Function.Bijective ntt := by
  have hsurj : Function.Surjective ntt := by
    intro y
    obtain ⟨g, hcan, rfl⟩ := toTq_surjective_canonical y
    refine ⟨toRq (polyInvNtt g), ?_⟩
    rw [← toTq_polyNtt (polyInvNtt g) (polyInvNtt_size hcan.1), toTq_polyNtt_polyInvNtt g hcan]
  have hinj : Function.Injective ntt := by
    intro x₁ x₂ h
    obtain ⟨f₁, hcan₁, rfl⟩ := toRq_surjective_canonical x₁
    obtain ⟨f₂, hcan₂, rfl⟩ := toRq_surjective_canonical x₂
    rw [← toTq_polyNtt f₁ hcan₁.1, ← toTq_polyNtt f₂ hcan₂.1] at h
    have hcoeff : ∀ j < 256, ((polyNtt f₁).getD j 0 : Fq) = ((polyNtt f₂).getD j 0 : Fq) := by
      -- Two canonical arrays with identical `toTq` are identical in `Fq`
      intro j hj
      have hi := congrFun h ⟨j / 2, by omega⟩
      unfold toTq at hi
      have hsub : AdjoinRoot.mk (nttFactorPoly ⟨j / 2, by omega⟩)
          ((C (((polyNtt f₁).getD (2 * (j / 2)) 0 : Nat) : Fq) -
            C (((polyNtt f₂).getD (2 * (j / 2)) 0 : Nat) : Fq)) +
           (C (((polyNtt f₁).getD (2 * (j / 2) + 1) 0 : Nat) : Fq) -
            C (((polyNtt f₂).getD (2 * (j / 2) + 1) 0 : Nat) : Fq)) * X) = 0 := by
        rw [show (C (((polyNtt f₁).getD (2 * (j / 2)) 0 : Nat) : Fq) -
              C (((polyNtt f₂).getD (2 * (j / 2)) 0 : Nat) : Fq)) +
             (C (((polyNtt f₁).getD (2 * (j / 2) + 1) 0 : Nat) : Fq) -
              C (((polyNtt f₂).getD (2 * (j / 2) + 1) 0 : Nat) : Fq)) * X =
            (C (((polyNtt f₁).getD (2 * (j / 2)) 0 : Nat) : Fq) +
             C (((polyNtt f₁).getD (2 * (j / 2) + 1) 0 : Nat) : Fq) * X) -
            (C (((polyNtt f₂).getD (2 * (j / 2)) 0 : Nat) : Fq) +
             C (((polyNtt f₂).getD (2 * (j / 2) + 1) 0 : Nat) : Fq) * X) by ring,
          map_sub, sub_eq_zero]
        exact hi
      have hdvd : nttFactorPoly ⟨j / 2, by omega⟩ ∣
          ((C (((polyNtt f₁).getD (2 * (j / 2)) 0 : Nat) : Fq) -
            C (((polyNtt f₂).getD (2 * (j / 2)) 0 : Nat) : Fq)) +
           (C (((polyNtt f₁).getD (2 * (j / 2) + 1) 0 : Nat) : Fq) -
            C (((polyNtt f₂).getD (2 * (j / 2) + 1) 0 : Nat) : Fq)) * X) :=
        AdjoinRoot.mk_eq_zero.mp hsub
      set d0 : Fq := ((polyNtt f₁).getD (2 * (j / 2)) 0 : Nat) - ((polyNtt f₂).getD (2 * (j / 2)) 0 : Nat)
      set d1 : Fq := ((polyNtt f₁).getD (2 * (j / 2) + 1) 0 : Nat) - ((polyNtt f₂).getD (2 * (j / 2) + 1) 0 : Nat)
      have hpoly0 : C d0 + C d1 * X = 0 := by
        have hdvd' : nttFactorPoly ⟨j / 2, by omega⟩ ∣ C d0 + C d1 * X := by
          simpa only [d0, d1, map_sub] using hdvd
        by_contra hne
        have hle := Polynomial.natDegree_le_of_dvd hdvd' hne
        rw [nttFactorPoly_natDegree] at hle
        have hlt : (C d0 + C d1 * X).natDegree ≤ 1 := by
          refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
          · simp
          · exact le_trans (Polynomial.natDegree_mul_le) (by simp)
        omega
      have hc0 : d0 = 0 := by
        have := congrArg (fun p : Polynomial Fq => p.coeff 0) hpoly0
        simpa using this
      have hc1 : d1 = 0 := by
        have := congrArg (fun p : Polynomial Fq => p.coeff 1) hpoly0
        simpa using this
      by_cases heven : j % 2 = 0
      · have hj0 : 2 * (j / 2) = j := by omega
        rw [← hj0]; exact sub_eq_zero.mp hc0
      · have hj1 : 2 * (j / 2) + 1 = j := by omega
        rw [← hj1]; exact sub_eq_zero.mp hc1
    have hpoly_eq : polyNtt f₁ = polyNtt f₂ := by
      have hc1 := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt.polyNtt_canonical hcan₁
      have hc2 := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt.polyNtt_canonical hcan₂
      generalize polyNtt f₁ = p1 at hc1 hcoeff ⊢
      generalize polyNtt f₂ = p2 at hc2 hcoeff ⊢
      apply Array.ext
      · rw [hc1.1, hc2.1]
      · intro j hj1 hj2
        have hj : j < 256 := by rw [← hc1.1]; exact hj1
        rw [← getD_eq_getElem_zero p1 j hj1, ← getD_eq_getElem_zero p2 j hj2]
        have hval := congrArg ZMod.val (hcoeff j hj)
        rw [ZMod.val_natCast, ZMod.val_natCast,
          Nat.mod_eq_of_lt (hc1.2 j hj), Nat.mod_eq_of_lt (hc2.2 j hj)] at hval
        exact hval
    rw [← toRq_polyInvNtt_polyNtt f₁ hcan₁.1, ← toRq_polyInvNtt_polyNtt f₂ hcan₂.1, hpoly_eq]
  exact ⟨hinj, hsurj⟩

/-- Full CRT ring isomorphism `Rq ≃+* Tq` induced by `ntt`. -/
noncomputable def nttEquiv : Rq ≃+* Tq :=
  RingEquiv.ofBijective ntt ntt_bijective

/-- Exact equivalence between FIPS 203 Algorithm 10 (`polyInvNtt`) and `invNtt : Tq → Rq`. -/
theorem toRq_polyInvNtt (g : Poly) (hcan : PolyCanonical g) :
    toRq (polyInvNtt g) = invNtt (toTq g) := by
  apply ntt_bijective.1
  rw [← toTq_polyNtt (polyInvNtt g) (polyInvNtt_size hcan.1), toTq_polyNtt_polyInvNtt g hcan]
  exact (Function.rightInverse_invFun ntt_bijective.2 (toTq g)).symm

/-! ## 5. Isolated `libcrux` NEON `i16` Quirk Bridge (`ValidEncaps1State`) -/

theorem validEncaps1State_iff_esWellFormed (es : List (BitVec 8)) :
    ValidEncaps1State es ↔ EsWellFormed es :=
  Iff.rfl

/-- On every valid `encapsulate1` state (`ValidEncaps1State es`), the bit-exact `libcrux` NEON
implementation `mlkem768Encaps2List` agrees bit-for-bit with pure textbook FIPS 203
`mlkem768Encaps2Math` over $\mathbb{Z}_{3329}$. -/
theorem mlkem768Encaps2List_eq_math_of_valid {es : List (BitVec 8)}
    (hes : ValidEncaps1State es) (ek : List (BitVec 8)) :
    mlkem768Encaps2List es ek = mlkem768Encaps2Math es ek :=
  mlkem768Encaps2List_eq_fips_of_esWellFormed hes ek

/-- Every `EncapsState` produced by `mlkem768Incremental.encaps1` satisfies `ValidEncaps1State`. -/
theorem validEncaps1State_of_encaps1 {hdr : List (BitVec 8)}
    {rand : List.Vector (BitVec 8) 32}
    {ct1 : List.Vector (BitVec 8) 960}
    {es : List.Vector (BitVec 8) 2080}
    {ss : List.Vector (BitVec 8) 32}
    (h1 : mlkem768Incremental.encaps1 hdr rand = some (ct1, es, ss)) :
    ValidEncaps1State es.toList :=
  esWellFormed_of_encaps1 h1

end LibsignalBinary.Proofs.SpecLemmas.MathSpec.MlKem

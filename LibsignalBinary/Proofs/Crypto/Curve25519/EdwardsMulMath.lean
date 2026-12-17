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
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
public import LibsignalBinary.Proofs.Crypto.Curve25519.ScalarRecode -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.PointCodec

/-!
# Shared Algebra, Point Conversions, & Table Split Lemmas (`EdwardsMulMath`)

Provides `0-sorry` mathematical and separation-logic foundations for the Edwards scalar
multiplication proofs (`LibsignalBinary`): `iterEdDouble` / `edZSmul`, radix-16 & NAF sums,
coordinate conversions, SIMD/field `ptsTo` views, table splits, clamping, and `.rodata` helpers.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac MachineRegs Reaches Entails emp CalleeSavedPreserved regsOwn
  ptsTo ptsToU64 ptsToU128 ptsToUninit ptsTo_uninit_of_full
  sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_elim pure_sepConj_intro_left pure_sepConj_elim_left pers_dup
)
open AtomSep.ObjLink (
  LinkPlacement ObjDataAtom RODataAtomLoaded
  roDataAtomLoaded_noRelocs dataAtomRealizesSlice_bounds
)
open VerifiedLibraries.Common (
  p25519 fpMul fpSq EdPoint edZero edOnCurve edNeg edAdd edSub edSmul edOrderL
  leBytesToNat clampScalarBytes clampScalar
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 Fe51Tight fe51Bytes fe51PtsTo ptsTo_fe51Bytes_eq fe51ToFp fe51ToFp_lt fe51Zero fe51One
  fe51Zero_tight fe51One_tight fe51ToFp_zero fe51ToFp_one
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Ed51Point ed51Bytes Ed51Valid fe51EdZero
  Proj51Point proj51Bytes Proj51Valid Completed51Point completed51Bytes Completed51Valid
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  iterFpSq edSignedSmul iterEdDouble
)
open LibsignalBinary.Proofs.Crypto.Curve25519.ScalarRecode (radix16Eval)
open LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards (
  Fp edOnCurve_edZero edOnCurve_edNeg edOnCurve_edAdd
  edAdd_comm edAdd_edZero edAdd_edNeg_self edNeg_edZero edNeg_edNeg edNeg_edAdd edAdd_assoc
  edNatSmul edNatSmul_succ edOnCurve_edNatSmul edNatSmul_edZero edNatSmul_one
  edNatSmul_add edNatSmul_two edNatSmul_mul edNatSmul_edAdd edSmul_eq_edNatSmul
)
open LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.PointCodec (
  leBytesToNat_nil leBytesToNat_cons leBytesToNat_lt
)
open LibsignalBinary.Generated.Crypto (cst32Atom lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom)

/-! ## 1. `iterEdDouble` & $\mathbb{Z}$-Linear Group Homomorphism (`edZSmul`) -/

/-- Iterated point doubling equals Peano scalar multiplication by `2 ^ k`. -/
theorem iterEdDouble_eq_edNatSmul (k : Nat) {P : EdPoint} (hP : edOnCurve P = true) :
    iterEdDouble k P = edNatSmul (2 ^ k) P := by
  induction k generalizing P with
  | zero => exact (edNatSmul_one hP).symm
  | succ k ih =>
    rw [iterEdDouble, ih (edOnCurve_edAdd hP hP), ← edNatSmul_two hP,
        ← edNatSmul_mul (2 ^ k) 2 hP, Nat.pow_succ]

/-- Iterated point doubling equals `edSmul (2 ^ k) P` whenever `2 ^ k < 2 ^ 256`. -/
theorem iterEdDouble_eq_edSmul {k : Nat} {P : EdPoint}
    (hk : 2 ^ k < 2 ^ 256) (hP : edOnCurve P = true) :
    iterEdDouble k P = edSmul (2 ^ k) P := by
  rw [iterEdDouble_eq_edNatSmul k hP, edSmul_eq_edNatSmul hk hP]

/-- Unbounded $\mathbb{Z}$-linear scalar multiplication on `EdPoint`. -/
@[expose] def edZSmul (z : Int) (P : EdPoint) : EdPoint :=
  if z < 0 then edNeg (edNatSmul z.natAbs P) else edNatSmul z.natAbs P

theorem edOnCurve_edZSmul (z : Int) {P : EdPoint} (hP : edOnCurve P = true) :
    edOnCurve (edZSmul z P) = true := by
  unfold edZSmul; split
  · exact edOnCurve_edNeg (edOnCurve_edNatSmul z.natAbs hP)
  · exact edOnCurve_edNatSmul z.natAbs hP

theorem edSignedSmul_eq_edZSmul {z : Int} {P : EdPoint}
    (hz : z.natAbs < 2 ^ 256) (hP : edOnCurve P = true) :
    edSignedSmul z P = edZSmul z P := by
  unfold edSignedSmul edZSmul; rw [edSmul_eq_edNatSmul hz hP]

@[simp] theorem edZSmul_zero (P : EdPoint) : edZSmul 0 P = edZero := by simp [edZSmul]

theorem edZSmul_natCast (n : Nat) (P : EdPoint) : edZSmul (n : Int) P = edNatSmul n P := by
  simp [edZSmul, show ¬ ((n : Int) < 0) by omega]

theorem edZSmul_eq_edSmul {n : Nat} {P : EdPoint}
    (hn : n < 2 ^ 256) (hP : edOnCurve P = true) :
    edZSmul (n : Int) P = edSmul n P := by
  rw [edZSmul_natCast, edSmul_eq_edNatSmul hn hP]

@[simp] theorem edZSmul_edZero (z : Int) : edZSmul z edZero = edZero := by
  unfold edZSmul; split <;> simp [edNatSmul_edZero, edNeg_edZero]

theorem edZSmul_neg (z : Int) {P : EdPoint} (hP : edOnCurve P = true) :
    edZSmul (-z) P = edNeg (edZSmul z P) := by
  unfold edZSmul
  by_cases hz : z < 0
  · simp only [hz, show ¬ (-z < 0) by omega, ↓reduceIte, Int.natAbs_neg]
    exact (edNeg_edNeg (edOnCurve_edNatSmul z.natAbs hP)).symm
  · by_cases hz0 : z = 0
    · subst hz0; simp [edNeg_edZero]
    · simp only [hz, show -z < 0 by omega, ↓reduceIte, Int.natAbs_neg]

theorem edNatSmul_edNeg (n : Nat) {P : EdPoint} (_hP : edOnCurve P = true) :
    edNatSmul n (edNeg P) = edNeg (edNatSmul n P) := by
  induction n with
  | zero => simp [edNeg_edZero]
  | succ k ih => rw [edNatSmul_succ, edNatSmul_succ, ih, edNeg_edAdd]

private theorem edNatSmul_sub_ge {a b : Nat} {P : EdPoint}
    (hP : edOnCurve P = true) (hba : b ≤ a) :
    edAdd (edNatSmul a P) (edNeg (edNatSmul b P)) = edNatSmul (a - b) P := by
  conv => lhs; lhs; rw [show a = (a - b) + b by omega, edNatSmul_add (a - b) b hP]
  have h1 := edOnCurve_edNatSmul (a - b) hP; have h2 := edOnCurve_edNatSmul b hP
  rw [edAdd_assoc h1 h2 (edOnCurve_edNeg h2), edAdd_edNeg_self h2, edAdd_edZero h1]

private theorem edZSmul_add_nonneg_neg {a b : Int} {P : EdPoint} (hP : edOnCurve P = true)
    (ha : ¬ a < 0) (hb : b < 0) :
    edZSmul (a + b) P = edAdd (edZSmul a P) (edZSmul b P) := by
  unfold edZSmul; simp only [ha, hb, ↓reduceIte]
  by_cases hab : a + b < 0
  · simp only [hab, ↓reduceIte]
    have h := congrArg edNeg (edNatSmul_sub_ge hP (show a.natAbs ≤ b.natAbs by omega))
    rw [edNeg_edAdd, edNeg_edNeg (edOnCurve_edNatSmul a.natAbs hP), edAdd_comm] at h
    rw [show (a + b).natAbs = b.natAbs - a.natAbs by omega, ← h]
  · simp only [hab, ↓reduceIte]
    rw [show (a + b).natAbs = a.natAbs - b.natAbs by omega, ← edNatSmul_sub_ge hP (by omega)]

theorem edZSmul_add (a b : Int) {P : EdPoint} (hP : edOnCurve P = true) :
    edZSmul (a + b) P = edAdd (edZSmul a P) (edZSmul b P) := by
  by_cases ha : a < 0 <;> by_cases hb : b < 0
  · unfold edZSmul; simp only [ha, hb, show a + b < 0 by omega, ↓reduceIte]
    rw [show (a + b).natAbs = a.natAbs + b.natAbs by omega, edNatSmul_add _ _ hP, edNeg_edAdd]
  · rw [Int.add_comm, edAdd_comm]; exact edZSmul_add_nonneg_neg hP hb ha
  · exact edZSmul_add_nonneg_neg hP ha hb
  · unfold edZSmul; simp only [ha, hb, show ¬ (a + b < 0) by omega, ↓reduceIte]
    rw [show (a + b).natAbs = a.natAbs + b.natAbs by omega, edNatSmul_add _ _ hP]

theorem edZSmul_mul (a b : Int) {P : EdPoint} (hP : edOnCurve P = true) :
    edZSmul (a * b) P = edZSmul a (edZSmul b P) := by
  have hnn : ∀ (x y : Int), ¬ x < 0 → ¬ y < 0 → edZSmul (x * y) P = edZSmul x (edZSmul y P) :=
    fun x y hx hy => by
      have hxy : ¬ (x * y < 0) := by
        have := Int.mul_nonneg (Int.not_lt.mp hx) (Int.not_lt.mp hy); omega
      unfold edZSmul; simp only [hx, hy, hxy, ↓reduceIte, Int.natAbs_mul]; rw [edNatSmul_mul _ _ hP]
  have hnegL : ∀ x y, edZSmul ((-x) * y) P = edZSmul (-x) (edZSmul y P) →
      edZSmul (x * y) P = edZSmul x (edZSmul y P) := fun x y h => by
    rw [Int.neg_mul, edZSmul_neg _ hP, edZSmul_neg x (edOnCurve_edZSmul y hP)] at h
    have h2 := congrArg edNeg h
    rwa [edNeg_edNeg (edOnCurve_edZSmul _ hP),
         edNeg_edNeg (edOnCurve_edZSmul _ (edOnCurve_edZSmul _ hP))] at h2
  have hnegR : ∀ (x y : Int), ¬ x < 0 → edZSmul (x * y) P = edZSmul x (edZSmul y P) := by
    intro x y hx
    by_cases hy : y < 0
    · have h := hnn x (-y) hx (by omega)
      rw [Int.mul_neg, edZSmul_neg _ hP, edZSmul_neg y hP] at h
      have h1 : edZSmul x (edNeg (edZSmul y P)) = edNeg (edZSmul x (edZSmul y P)) := by
        unfold edZSmul; simp only [hx, ↓reduceIte]
        exact edNatSmul_edNeg x.natAbs (edOnCurve_edZSmul y hP)
      rw [h1] at h; have h2 := congrArg edNeg h
      rwa [edNeg_edNeg (edOnCurve_edZSmul _ hP),
           edNeg_edNeg (edOnCurve_edZSmul _ (edOnCurve_edZSmul _ hP))] at h2
    · exact hnn x y hx hy
  by_cases ha : a < 0
  · exact hnegL a b (hnegR (-a) b (by omega))
  · exact hnegR a b ha

theorem edZSmul_double (z : Int) {P : EdPoint} (hP : edOnCurve P = true) :
    edAdd (edZSmul z P) (edZSmul z P) = edZSmul (2 * z) P := by
  rw [← edZSmul_add z z hP, show z + z = 2 * z by omega]

theorem iterEdDouble_edZSmul (k : Nat) (z : Int) {P : EdPoint} (hP : edOnCurve P = true) :
    iterEdDouble k (edZSmul z P) = edZSmul ((2 ^ k : Nat) * z) P := by
  rw [iterEdDouble_eq_edNatSmul k (edOnCurve_edZSmul z hP), ← edZSmul_natCast, ← edZSmul_mul _ _ hP]

/-! ## 2. Radix-16 Odd/Even Sums & Binary NAF Evaluation -/

/-- Partial odd-index sum $\sum_{i < m} d_{2i+1} \cdot 256^i$ for `EdwardsBasepointTable::mul_base`. -/
@[expose] def oddRadix16Sum (ds : List (BitVec 8)) : Nat → Int
  | 0 => 0
  | m + 1 => oddRadix16Sum ds m + (ds.getD (2 * m + 1) 0#8).toInt * (256 ^ m : Int)

/-- Partial even-index sum $\sum_{i < m} d_{2i} \cdot 256^i$ for `EdwardsBasepointTable::mul_base`. -/
@[expose] def evenRadix16Sum (ds : List (BitVec 8)) : Nat → Int
  | 0 => 0
  | m + 1 => evenRadix16Sum ds m + (ds.getD (2 * m) 0#8).toInt * (256 ^ m : Int)

private theorem radix16Eval_append (xs ys : List (BitVec 8)) :
    radix16Eval (xs ++ ys) = radix16Eval xs + (16 ^ xs.length : Int) * radix16Eval ys := by
  induction xs with
  | nil => simp [radix16Eval]
  | cons d xs ih =>
    simp only [List.cons_append, List.length_cons, radix16Eval, ih, Int.pow_succ]
    rw [Int.mul_add, Int.mul_comm (16 ^ xs.length) 16, Int.mul_assoc]; omega

theorem radix16Eval_odd_even_split (ds : List (BitVec 8)) (hlen : ds.length = 64) :
    16 * oddRadix16Sum ds 32 + evenRadix16Sum ds 32 = radix16Eval ds := by
  have htake : ∀ m, 2 * m ≤ ds.length →
      16 * oddRadix16Sum ds m + evenRadix16Sum ds m = radix16Eval (ds.take (2 * m)) := by
    intro m; induction m with
    | zero => intro _; simp [oddRadix16Sum, evenRadix16Sum, radix16Eval]
    | succ m ih =>
      intro hm
      have h0 : 2 * m < ds.length := by omega
      have h1 : 2 * m + 1 < ds.length := by omega
      have ht : ds.take (2 * (m + 1)) =
          ds.take (2 * m) ++ [ds.getD (2 * m) 0#8, ds.getD (2 * m + 1) 0#8] := by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, List.take_add_one, List.take_add_one,
            List.getElem?_eq_getElem h0, List.getElem?_eq_getElem h1, List.append_assoc]
        simp [List.getD, List.getElem?_eq_getElem h0, List.getElem?_eq_getElem h1]
      have hpow : ((16 : Int) ^ (2 * m)) = (256 : Int) ^ m := by
        rw [Int.pow_mul]; rfl
      rw [ht, radix16Eval_append, List.length_take_of_le (by omega), hpow,
          oddRadix16Sum, evenRadix16Sum, ← ih (by omega)]
      simp only [radix16Eval]; grind
  have h := htake 32 (by omega)
  rwa [show 2 * 32 = ds.length by omega, List.take_length] at h

/-- Evaluate a little-endian list of signed 8-bit NAF digits in base 2. -/
@[expose] def nafEval : List (BitVec 8) → Int
  | [] => 0
  | d :: ds => d.toInt + 2 * nafEval ds

theorem nafEval_replicate_zero (n : Nat) : nafEval (List.replicate n 0#8) = 0 := by
  induction n with | zero => rfl | succ k ih => simp [List.replicate_succ, nafEval, ih]

theorem nafEval_drop_all_zero (ds : List (BitVec 8)) (k : Nat)
    (hz : ∀ j, k ≤ j → j < ds.length → ds.getD j 0#8 = 0#8) :
    nafEval (ds.drop k) = 0 := by
  induction ds generalizing k with
  | nil => simp [nafEval]
  | cons d rest ih =>
    cases k with
    | zero =>
      have hd0 : d = 0#8 := by simpa [List.getD] using hz 0 (by omega) (by simp)
      have h0 := ih 0 (fun j _ hj => by simpa [List.getD] using hz (j + 1) (by omega) (by simp; omega))
      simp only [List.drop_zero] at h0 ⊢; simp [nafEval, hd0, h0]
    | succ k' =>
      exact ih k' (fun j hkj hj => by simpa [List.getD] using hz (j + 1) (by omega) (by simp; omega))

/-! ## 3. Coordinate Conversions (`Completed51Point` / `Proj51Point` / `Ed51Point`) -/

/-- Identity `Proj51Point` `(0, 1, 1)`. -/
@[expose] def fe51ProjZero : Proj51Point := ⟨fe51Zero, fe51One, fe51One⟩

theorem fe51ProjZero_valid : Proj51Valid fe51ProjZero edZero := by
  refine ⟨⟨fe51Zero_tight, fe51One_tight, fe51One_tight⟩, edOnCurve_edZero, ?_, ?_, ?_⟩ <;>
    simp [fe51ProjZero, fe51ToFp_zero, fe51ToFp_one, edZero, fpMul, p25519]

theorem ed51Valid_to_proj51Valid {pt : Ed51Point} {P : EdPoint} (h : Ed51Valid pt P) :
    Proj51Valid ⟨pt.X, pt.Y, pt.Z⟩ P :=
  ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1⟩, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

private theorem fpMul_ne_zero {a b : Nat} (ha : a < p25519) (hb : b < p25519)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) : fpMul a b ≠ 0 := fun h0 =>
  Fp.mul_ne_zero (a := ⟨a, ha⟩) (b := ⟨b, hb⟩)
    (fun h => ha0 (congrArg Fp.val h)) (fun h => hb0 (congrArg Fp.val h)) (Fp.ext h0)

private theorem fpMul_assoc (a b c : Nat) : fpMul (fpMul a b) c = fpMul a (fpMul b c) := by
  have h1 : fpMul (fpMul a b) c < p25519 := Nat.mod_lt _ (by decide)
  have h2 : fpMul a (fpMul b c) < p25519 := Nat.mod_lt _ (by decide)
  apply Fp.eq_of_ofNat_eq h1 h2
  rw [Fp.ofNat_fpMul, Fp.ofNat_fpMul, Fp.ofNat_fpMul, Fp.ofNat_fpMul]; grind

private theorem fpMul_comm (a b : Nat) : fpMul a b = fpMul b a := by
  unfold fpMul; rw [Nat.mul_comm]

theorem completed51_as_proj51_valid {c : Completed51Point} {Q : EdPoint} {X' Y' Z' : Fe51}
    (hc : Completed51Valid c Q)
    (hXt : Fe51Tight X') (hX : fe51ToFp X' = fpMul (fe51ToFp c.X) (fe51ToFp c.T))
    (hYt : Fe51Tight Y') (hY : fe51ToFp Y' = fpMul (fe51ToFp c.Y) (fe51ToFp c.Z))
    (hZt : Fe51Tight Z') (hZ : fe51ToFp Z' = fpMul (fe51ToFp c.Z) (fe51ToFp c.T)) :
    Proj51Valid ⟨X', Y', Z'⟩ Q := by
  obtain ⟨_, hon, hZ0, hT0, hxZ, hyT⟩ := hc
  refine ⟨⟨hXt, hYt, hZt⟩, hon,
    by rw [hZ]; exact fpMul_ne_zero (fe51ToFp_lt c.Z) (fe51ToFp_lt c.T) hZ0 hT0,
    by dsimp only; rw [hZ, hX, ← fpMul_assoc, hxZ],
    by dsimp only; rw [hZ, hY, fpMul_comm (fe51ToFp c.Z) (fe51ToFp c.T), ← fpMul_assoc, hyT, fpMul_comm]⟩

theorem completed51_as_ed51_valid {c : Completed51Point} {Q : EdPoint} {X' Y' Z' T' : Fe51}
    (hc : Completed51Valid c Q)
    (hXt : Fe51Tight X') (hX : fe51ToFp X' = fpMul (fe51ToFp c.X) (fe51ToFp c.T))
    (hYt : Fe51Tight Y') (hY : fe51ToFp Y' = fpMul (fe51ToFp c.Y) (fe51ToFp c.Z))
    (hZt : Fe51Tight Z') (hZ : fe51ToFp Z' = fpMul (fe51ToFp c.Z) (fe51ToFp c.T))
    (hTt : Fe51Tight T') (hT : fe51ToFp T' = fpMul (fe51ToFp c.X) (fe51ToFp c.Y)) :
    Ed51Valid ⟨X', Y', Z', T'⟩ Q := by
  have hp := completed51_as_proj51_valid hc hXt hX hYt hY hZt hZ
  obtain ⟨_, _, _, _, hxZ, hyT⟩ := hc
  refine ⟨⟨hXt, hYt, hZt, hTt⟩, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2, ?_⟩
  dsimp only
  rw [hZ, hT, ← hxZ, ← hyT, fpMul_assoc Q.x Q.y _, ← fpMul_assoc Q.y (fe51ToFp c.Z) (fe51ToFp c.T),
      fpMul_comm Q.y (fe51ToFp c.Z), fpMul_assoc (fe51ToFp c.Z) Q.y (fe51ToFp c.T),
      ← fpMul_assoc Q.x (fe51ToFp c.Z) _]

theorem proj51_as_ed51_valid {p : Proj51Point} {Q : EdPoint} {X' Y' Z' T' : Fe51}
    (hp : Proj51Valid p Q)
    (hXt : Fe51Tight X') (hX : fe51ToFp X' = fpMul (fe51ToFp p.X) (fe51ToFp p.Z))
    (hYt : Fe51Tight Y') (hY : fe51ToFp Y' = fpMul (fe51ToFp p.Y) (fe51ToFp p.Z))
    (hZt : Fe51Tight Z') (hZ : fe51ToFp Z' = iterFpSq 1 (fe51ToFp p.Z))
    (hTt : Fe51Tight T') (hT : fe51ToFp T' = fpMul (fe51ToFp p.X) (fe51ToFp p.Y)) :
    Ed51Valid ⟨X', Y', Z', T'⟩ Q := by
  obtain ⟨_, hon, hZ0, hxZ, hyZ⟩ := hp
  have hZsq : fe51ToFp Z' = fpMul (fe51ToFp p.Z) (fe51ToFp p.Z) := by
    rw [hZ]; simp [iterFpSq, fpSq, fpMul]
  refine ⟨⟨hXt, hYt, hZt, hTt⟩, hon,
    by rw [hZsq]; exact fpMul_ne_zero (fe51ToFp_lt p.Z) (fe51ToFp_lt p.Z) hZ0 hZ0,
    by dsimp only; rw [hZsq, hX, ← fpMul_assoc, hxZ],
    by dsimp only; rw [hZsq, hY, ← fpMul_assoc, hyZ], ?_⟩
  dsimp only
  rw [hZsq, hT, ← hxZ, ← hyZ, fpMul_assoc Q.x Q.y _, ← fpMul_assoc Q.y (fe51ToFp p.Z) (fe51ToFp p.Z),
      fpMul_comm Q.y (fe51ToFp p.Z), fpMul_assoc (fe51ToFp p.Z) Q.y (fe51ToFp p.Z),
      ← fpMul_assoc Q.x (fe51ToFp p.Z) _, fpMul_comm (fe51ToFp p.Z) Q.y]

/-! ## 4. Fixed-Stride `ptsTo` Field/Table Splits, Bounds, Clamping, & `.rodata` Helpers -/

theorem ptsTo_4x40 (ptr : BitVec 64) (dq : Dfrac) (f0 f1 f2 f3 : Fe51) :
    ptsTo ptr dq (fe51Bytes f0 ++ fe51Bytes f1 ++ fe51Bytes f2 ++ fe51Bytes f3) =
      (ptsTo ptr dq (fe51Bytes f0) ∗ ptsTo (ptr + 40#64) dq (fe51Bytes f1) ∗
       ptsTo (ptr + 80#64) dq (fe51Bytes f2) ∗ ptsTo (ptr + 120#64) dq (fe51Bytes f3)) := by
  simp only [List.append_assoc]
  iterate 3 (rw [AtomSep.ptsTo_append (by simp)])
  simp only [Field51Base.length_fe51Bytes, BitVec.add_assoc]; rfl

theorem ptsTo_proj51_fields (ptr : BitVec 64) (dq : Dfrac) (p : Proj51Point) :
    ptsTo ptr dq (proj51Bytes p) =
      (ptsTo ptr dq (fe51Bytes p.X) ∗ ptsTo (ptr + 40#64) dq (fe51Bytes p.Y) ∗
       ptsTo (ptr + 80#64) dq (fe51Bytes p.Z)) := by
  simp only [proj51Bytes, List.append_assoc]
  rw [AtomSep.ptsTo_append (by simp), AtomSep.ptsTo_append (by simp)]
  simp only [Field51Base.length_fe51Bytes, BitVec.add_assoc]; rfl

theorem ptsTo_ed51_fields (ptr : BitVec 64) (dq : Dfrac) (p : Ed51Point) :
    ptsTo ptr dq (ed51Bytes p) =
      (ptsTo ptr dq (fe51Bytes p.X) ∗ ptsTo (ptr + 40#64) dq (fe51Bytes p.Y) ∗
       ptsTo (ptr + 80#64) dq (fe51Bytes p.Z) ∗ ptsTo (ptr + 120#64) dq (fe51Bytes p.T)) :=
  ptsTo_4x40 ptr dq p.X p.Y p.Z p.T

theorem ptsTo_completed51_fields (ptr : BitVec 64) (dq : Dfrac) (p : Completed51Point) :
    ptsTo ptr dq (completed51Bytes p) =
      (ptsTo ptr dq (fe51Bytes p.X) ∗ ptsTo (ptr + 40#64) dq (fe51Bytes p.Y) ∗
       ptsTo (ptr + 80#64) dq (fe51Bytes p.Z) ∗ ptsTo (ptr + 120#64) dq (fe51Bytes p.T)) :=
  ptsTo_4x40 ptr dq p.X p.Y p.Z p.T

theorem bv128_extract_lo (hi lo : BitVec 64) : (hi ++ lo : BitVec 128).extractLsb' 0 64 = lo := by bv_bits
theorem bv128_extract_hi (hi lo : BitVec 64) : (hi ++ lo : BitVec 128).extractLsb' 64 64 = hi := by bv_bits

theorem fe51Bytes_ptsToU128_eq (ptr : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo ptr dq (fe51Bytes fe) =
      (ptsToU128 ptr dq (fe.l1 ++ fe.l0) ∗ ptsToU128 (ptr + 16#64) dq (fe.l3 ++ fe.l2) ∗
       ptsToU64 (ptr + 32#64) dq fe.l4) := by
  rw [ptsTo_fe51Bytes_eq, AtomSep.ptsToU128_split64 ptr, AtomSep.ptsToU128_split64 (ptr + 16#64)]
  dsimp only [fe51PtsTo]; simp only [bv128_extract_lo, bv128_extract_hi, BitVec.add_assoc]; sep_perm

theorem fe51Bytes_ptsTo16_eq (p : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo p dq (fe51Bytes fe) =
      (ptsTo p dq (Arm64.leBytes128 (fe.l1 ++ fe.l0)) ∗
       ptsTo (p + 16#64) dq (Arm64.leBytes128 (fe.l3 ++ fe.l2)) ∗
       ptsToU64 (p + 32#64) dq fe.l4) :=
  fe51Bytes_ptsToU128_eq p dq fe

theorem proj51Bytes_ptsToSimd_eq (ptr : BitVec 64) (dq : Dfrac) (p : Proj51Point) :
    ptsTo ptr dq (proj51Bytes p) =
      (ptsToU128 ptr dq (p.X.l1 ++ p.X.l0) ∗ ptsToU128 (ptr + 16#64) dq (p.X.l3 ++ p.X.l2) ∗
       ptsToU128 (ptr + 32#64) dq (p.Y.l0 ++ p.X.l4) ∗ ptsToU128 (ptr + 48#64) dq (p.Y.l2 ++ p.Y.l1) ∗
       ptsToU128 (ptr + 64#64) dq (p.Y.l4 ++ p.Y.l3) ∗ ptsToU128 (ptr + 80#64) dq (p.Z.l1 ++ p.Z.l0) ∗
       ptsToU128 (ptr + 96#64) dq (p.Z.l3 ++ p.Z.l2) ∗ ptsToU64 (ptr + 112#64) dq p.Z.l4) := by
  rw [ptsTo_proj51_fields, ptsTo_fe51Bytes_eq, ptsTo_fe51Bytes_eq, ptsTo_fe51Bytes_eq]
  iterate 7 (rw [AtomSep.ptsToU128_split64])
  dsimp only [fe51PtsTo]; simp only [bv128_extract_lo, bv128_extract_hi, BitVec.add_assoc]; sep_perm

theorem proj51Bytes_ptsTo16_eq (p : BitVec 64) (dq : Dfrac) (pt : Proj51Point) :
    ptsTo p dq (proj51Bytes pt) =
      (ptsTo p dq (Arm64.leBytes128 (pt.X.l1 ++ pt.X.l0)) ∗
       ptsTo (p + 16#64) dq (Arm64.leBytes128 (pt.X.l3 ++ pt.X.l2)) ∗
       ptsTo (p + 32#64) dq (Arm64.leBytes128 (pt.Y.l0 ++ pt.X.l4)) ∗
       ptsTo (p + 48#64) dq (Arm64.leBytes128 (pt.Y.l2 ++ pt.Y.l1)) ∗
       ptsTo (p + 64#64) dq (Arm64.leBytes128 (pt.Y.l4 ++ pt.Y.l3)) ∗
       ptsTo (p + 80#64) dq (Arm64.leBytes128 (pt.Z.l1 ++ pt.Z.l0)) ∗
       ptsTo (p + 96#64) dq (Arm64.leBytes128 (pt.Z.l3 ++ pt.Z.l2)) ∗
       ptsToU64 (p + 112#64) dq pt.Z.l4) :=
  proj51Bytes_ptsToSimd_eq p dq pt

theorem ed51Bytes_ptsToSimd_eq (ptr : BitVec 64) (dq : Dfrac) (p : Ed51Point) :
    ptsTo ptr dq (ed51Bytes p) =
      (ptsToU128 ptr dq (p.X.l1 ++ p.X.l0) ∗ ptsToU128 (ptr + 16#64) dq (p.X.l3 ++ p.X.l2) ∗
       ptsToU128 (ptr + 32#64) dq (p.Y.l0 ++ p.X.l4) ∗ ptsToU128 (ptr + 48#64) dq (p.Y.l2 ++ p.Y.l1) ∗
       ptsToU128 (ptr + 64#64) dq (p.Y.l4 ++ p.Y.l3) ∗ ptsToU128 (ptr + 80#64) dq (p.Z.l1 ++ p.Z.l0) ∗
       ptsToU128 (ptr + 96#64) dq (p.Z.l3 ++ p.Z.l2) ∗ ptsToU128 (ptr + 112#64) dq (p.T.l0 ++ p.Z.l4) ∗
       ptsToU128 (ptr + 128#64) dq (p.T.l2 ++ p.T.l1) ∗ ptsToU128 (ptr + 144#64) dq (p.T.l4 ++ p.T.l3)) := by
  rw [ptsTo_ed51_fields, ptsTo_fe51Bytes_eq, ptsTo_fe51Bytes_eq, ptsTo_fe51Bytes_eq, ptsTo_fe51Bytes_eq]
  iterate 10 (rw [AtomSep.ptsToU128_split64])
  dsimp only [fe51PtsTo]; simp only [bv128_extract_lo, bv128_extract_hi, BitVec.add_assoc]; sep_perm

theorem ed51Bytes_ptsTo16_eq (p : BitVec 64) (dq : Dfrac) (pt : Ed51Point) :
    ptsTo p dq (ed51Bytes pt) =
      (ptsTo p dq (Arm64.leBytes128 (pt.X.l1 ++ pt.X.l0)) ∗
       ptsTo (p + 16#64) dq (Arm64.leBytes128 (pt.X.l3 ++ pt.X.l2)) ∗
       ptsTo (p + 32#64) dq (Arm64.leBytes128 (pt.Y.l0 ++ pt.X.l4)) ∗
       ptsTo (p + 48#64) dq (Arm64.leBytes128 (pt.Y.l2 ++ pt.Y.l1)) ∗
       ptsTo (p + 64#64) dq (Arm64.leBytes128 (pt.Y.l4 ++ pt.Y.l3)) ∗
       ptsTo (p + 80#64) dq (Arm64.leBytes128 (pt.Z.l1 ++ pt.Z.l0)) ∗
       ptsTo (p + 96#64) dq (Arm64.leBytes128 (pt.Z.l3 ++ pt.Z.l2)) ∗
       ptsTo (p + 112#64) dq (Arm64.leBytes128 (pt.T.l0 ++ pt.Z.l4)) ∗
       ptsTo (p + 128#64) dq (Arm64.leBytes128 (pt.T.l2 ++ pt.T.l1)) ∗
       ptsTo (p + 144#64) dq (Arm64.leBytes128 (pt.T.l4 ++ pt.T.l3))) :=
  ed51Bytes_ptsToSimd_eq p dq pt

theorem ptsTo_ed51_fe51EdZero (ptr : BitVec 64) (dq : Dfrac) :
    (ptsToU128 ptr dq 0#128 ∗ ptsToU128 (ptr + 16#64) dq 0#128 ∗ ptsToU64 (ptr + 32#64) dq 0#64 ∗
     ptsToU128 (ptr + 40#64) dq (fe51One.l1 ++ fe51One.l0) ∗
     ptsToU128 (ptr + 56#64) dq (fe51One.l3 ++ fe51One.l2) ∗ ptsToU64 (ptr + 72#64) dq 0#64 ∗
     ptsToU128 (ptr + 80#64) dq (fe51One.l1 ++ fe51One.l0) ∗
     ptsToU128 (ptr + 96#64) dq (fe51One.l3 ++ fe51One.l2) ∗ ptsToU64 (ptr + 112#64) dq 0#64 ∗
     ptsToU128 (ptr + 120#64) dq 0#128 ∗ ptsToU128 (ptr + 136#64) dq 0#128 ∗
     ptsToU64 (ptr + 152#64) dq 0#64) =
    ptsTo ptr dq (ed51Bytes fe51EdZero) := by
  rw [ptsTo_ed51_fields ptr dq fe51EdZero]; dsimp only [fe51EdZero]
  rw [fe51Bytes_ptsToU128_eq ptr, fe51Bytes_ptsToU128_eq (ptr + 40#64),
      fe51Bytes_ptsToU128_eq (ptr + 80#64), fe51Bytes_ptsToU128_eq (ptr + 120#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, fe51Zero, fe51One, sepConj_assoc]; rfl

theorem ptsTo_ed51_fe51EdZero_16 (ptr : BitVec 64) (dq : Dfrac) :
    (ptsTo ptr dq (Arm64.leBytes128 0#128) ∗ ptsTo (ptr + 16#64) dq (Arm64.leBytes128 0#128) ∗
     ptsToU64 (ptr + 32#64) dq 0#64 ∗
     ptsTo (ptr + 40#64) dq (Arm64.leBytes128 (fe51One.l1 ++ fe51One.l0)) ∗
     ptsTo (ptr + 56#64) dq (Arm64.leBytes128 (fe51One.l3 ++ fe51One.l2)) ∗
     ptsToU64 (ptr + 72#64) dq 0#64 ∗
     ptsTo (ptr + 80#64) dq (Arm64.leBytes128 (fe51One.l1 ++ fe51One.l0)) ∗
     ptsTo (ptr + 96#64) dq (Arm64.leBytes128 (fe51One.l3 ++ fe51One.l2)) ∗
     ptsToU64 (ptr + 112#64) dq 0#64 ∗
     ptsTo (ptr + 120#64) dq (Arm64.leBytes128 0#128) ∗
     ptsTo (ptr + 136#64) dq (Arm64.leBytes128 0#128) ∗
     ptsToU64 (ptr + 152#64) dq 0#64) =
    ptsTo ptr dq (ed51Bytes fe51EdZero) :=
  ptsTo_ed51_fe51EdZero ptr dq

theorem slot_bnd_of_userVa {base : BitVec 64} {total : Nat}
    (hab : base.toNat + total ≤ Arm64.USER_VA_LIMIT)
    {off sz : Nat} (hle : off + sz ≤ total := by decide) :
    (base + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  have hU : Arm64.USER_VA_LIMIT < 2 ^ 64 := by decide
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega

theorem slot_bnd_of_le {base : BitVec 64} {total : Nat}
    (hb : base.toNat + total ≤ 2 ^ 64)
    {off sz : Nat} (hle : off + sz ≤ total := by decide) (hsz : 0 < sz := by decide) :
    (base + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  have hlt := base.isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega

theorem bupd_uninit (p : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (hlen : bs.length = n) :
    ptsTo p .full bs ⊢ |==> ptsToUninit p n := by
  simpa [hlen] using ptsTo_uninit_of_full p bs

theorem csp_simd_iff (a b : MachineRegs) :
    CalleeSavedPreserved a b ↔
      (b.x19 = a.x19 ∧ b.x20 = a.x20 ∧ b.x21 = a.x21 ∧ b.x22 = a.x22 ∧
       b.x23 = a.x23 ∧ b.x24 = a.x24 ∧ b.x25 = a.x25 ∧ b.x26 = a.x26 ∧
       b.x27 = a.x27 ∧ b.x28 = a.x28 ∧ b.x29 = a.x29 ∧ b.sp = a.sp ∧
       b.simd.v8.truncate 64 = a.simd.v8.truncate 64 ∧
       b.simd.v9.truncate 64 = a.simd.v9.truncate 64 ∧
       b.simd.v10.truncate 64 = a.simd.v10.truncate 64 ∧
       b.simd.v11.truncate 64 = a.simd.v11.truncate 64 ∧
       b.simd.v12.truncate 64 = a.simd.v12.truncate 64 ∧
       b.simd.v13.truncate 64 = a.simd.v13.truncate 64 ∧
       b.simd.v14.truncate 64 = a.simd.v14.truncate 64 ∧
       b.simd.v15.truncate 64 = a.simd.v15.truncate 64) := by
  constructor <;>
    rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩ <;>
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩

theorem reaches_bind_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C R : SepProp} {rbExp : MachineRegs} {post : BitVec 64 → SepProp}
    (h : ∀ rbMid : MachineRegs, rbMid = rbExp → Reaches onExit pc (C ∗ regsOwn rbMid ∗ R) post) :
    Reaches onExit pc (C ∗ regsOwn rbExp ∗ R) post :=
  h rbExp rfl

theorem length_flatMap_const {α β : Type} (xs : List α) (f : α → List β) (sz : Nat)
    (hsz : ∀ x ∈ xs, (f x).length = sz) :
    (xs.flatMap f).length = xs.length * sz := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      hsz x (List.mem_cons_self ..), ih (fun y hy => hsz y (List.mem_cons_of_mem _ hy)),
      Nat.succ_mul, Nat.add_comm]

/-- Split a fixed-stride `flatMap` buffer at index `i < xs.length` into prefix, entry `i`, and suffix. -/
theorem ptsTo_flatMap_split_at {α : Type} (base : BitVec 64) (dq : Dfrac)
    (xs : List α) (f : α → List (BitVec 8)) (dflt : α) (sz i : Nat)
    (hsz : ∀ x ∈ xs, (f x).length = sz) (hi : i < xs.length)
    (hbnd : base.toNat + xs.length * sz ≤ 2 ^ 64) :
    ptsTo base dq (xs.flatMap f) =
      (ptsTo base dq ((xs.take i).flatMap f) ∗
       ptsTo (base + BitVec.ofNat 64 (i * sz)) dq (f (xs.getD i dflt)) ∗
       ptsTo (base + BitVec.ofNat 64 ((i + 1) * sz)) dq ((xs.drop (i + 1)).flatMap f)) := by
  have hgd : xs.getD i dflt = xs[i]'hi := by simp [List.getD, List.getElem?_eq_getElem hi]
  have hflat : xs.flatMap f =
      (xs.take i).flatMap f ++ (f (xs.getD i dflt) ++ (xs.drop (i + 1)).flatMap f) := by
    have h1 := (List.take_append_drop i xs).symm
    rw [List.drop_eq_getElem_cons hi, ← hgd] at h1
    conv => lhs; rw [h1]
    simp [List.flatMap_append]
  have ht : ((xs.take i).flatMap f).length = i * sz := by
    rw [length_flatMap_const _ _ sz (fun x hx => hsz x (List.mem_of_mem_take hx)),
        List.length_take_of_le (by omega)]
  have hi_len : (f (xs.getD i dflt)).length = sz := by rw [hgd]; exact hsz _ (List.getElem_mem hi)
  have hd : ((xs.drop (i + 1)).flatMap f).length = (xs.length - (i + 1)) * sz := by
    rw [length_flatMap_const _ _ sz (fun x hx => hsz x (List.mem_of_mem_drop hx)), List.length_drop]
  have htot : i * sz + (sz + (xs.length - (i + 1)) * sz) = xs.length * sz := by
    rw [← Nat.add_assoc, ← Nat.succ_mul, ← Nat.add_mul, show i + 1 + (xs.length - (i + 1)) = xs.length by omega]
  rw [hflat, AtomSep.ptsTo_append (by rw [ht, List.length_append, hi_len, hd]; omega),
      AtomSep.ptsTo_append (by rw [ht, hi_len, hd] at *; omega), ht, hi_len,
      show base + BitVec.ofNat 64 (i * sz) + BitVec.ofNat 64 sz = base + BitVec.ofNat 64 ((i + 1) * sz) by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; rw [Nat.succ_mul]; omega]

/-- Split a byte buffer `bs` at index `i < bs.length` to isolate `[bs.getD i 0#8]`. -/
theorem ptsTo_bytes_split_at (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (i : Nat)
    (hi : i < bs.length) (hbnd : base.toNat + bs.length ≤ 2 ^ 64) :
    ptsTo base dq bs =
      (ptsTo base dq (bs.take i) ∗
       ptsTo (base + BitVec.ofNat 64 i) dq [bs.getD i 0#8] ∗
       ptsTo (base + BitVec.ofNat 64 (i + 1)) dq (bs.drop (i + 1))) := by
  have hid : ∀ l : List (BitVec 8), l.flatMap (fun b => [b]) = l := by
    intro l; induction l with | nil => rfl | cons x xs ih => simp [ih]
  simpa [hid, Nat.mul_one] using
    ptsTo_flatMap_split_at base dq bs (fun b => [b]) 0#8 1 i (fun _ _ => rfl) hi (by simpa using hbnd)

theorem roDataAtomLoaded_ptsTo_bounds {atom : ObjDataAtom} {pl : LinkPlacement}
    (hnorel : atom.relocs = [] := by rfl) (hlen : atom.bytes.length = atom.size := by decide) :
    RODataAtomLoaded atom pl ⊢
      ⌜(pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0 ∧
        (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48⌝ ∗
      ptsTo (pl.atomAddr atom.id) .discarded atom.bytes := by
  refine Entails.trans (Entails.of_eq (pers_dup (RODataAtomLoaded atom pl)))
    (sepConj_mono ?_ (roDataAtomLoaded_noRelocs (hnorel := hnorel) (hlen := hlen)))
  unfold RODataAtomLoaded; apply sepExists_elim; intro slice; apply pure_sepConj_elim_left; intro hreal
  exact Entails.trans (by sep_cancel : ptsTo (pl.atomAddr atom.id) .discarded slice ⊢ emp)
    (by simpa using pure_sepConj_intro_left (dataAtomRealizesSlice_bounds hreal).2 (Entails.rfl (P := emp)))

theorem with_roData_ptsTo {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {pc : BitVec 64}
    (atom : ObjDataAtom) {post : BitVec 64 → SepProp}
    (hro : ctx ⊢ RODataAtomLoaded atom pl)
    (hnorel : atom.relocs = [] := by rfl) (hlen : atom.bytes.length = atom.size := by decide)
    (hk : (pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0 →
      (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48 →
      Reaches onExit pc (ctx ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes ∗ R) post) :
    Reaches onExit pc (ctx ∗ R) post := by
  have hdup : (ctx ∗ R) ⊢ (ctx ∗ RODataAtomLoaded atom pl ∗ R) :=
    Entails.trans (sepConj_mono_left R (Entails.of_eq (pers_dup ctx)))
      (by rw [sepConj_assoc]; exact sepConj_mono_right ctx (sepConj_mono_left R hro))
  refine Reaches.mono_pre (Entails.trans hdup (sepConj_mono_right ctx (sepConj_mono_left R
    (roDataAtomLoaded_ptsTo_bounds (atom := atom) (pl := pl) hnorel hlen)))) ?_
  refine Reaches.mono_pre (by sep_perm)
    (Reaches.pure_left (fun (⟨hal, hbnd⟩ :
      (pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0 ∧
      (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48) => hk hal hbnd))

theorem lanon_0Atom_bytes_eq :
    lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom.bytes = fe51Bytes fe51One := by decide

theorem cst32Atom_props :
    cst32Atom.bytes.length = 32 ∧ leBytesToNat cst32Atom.bytes = edOrderL ∧
    edOrderL < 2 ^ 255 := by decide

theorem bv8_forall_256 (P : BitVec 8 → Prop) [DecidablePred P]
    (h : ∀ (hi : Fin 16) (lo : Fin 16), P (BitVec.ofNat 8 (hi.val * 16 + lo.val)))
    (b : BitVec 8) : P b := by
  have hb := b.isLt
  have heq : BitVec.ofNat 8 ((b.toNat / 16) * 16 + (b.toNat % 16)) = b := by
    rw [show (b.toNat / 16) * 16 + (b.toNat % 16) = b.toNat by omega]; simp
  rw [← heq]; exact h ⟨b.toNat / 16, by omega⟩ ⟨b.toNat % 16, by omega⟩

theorem list_len32_expand {α : Type} {bs : List α} (h : bs.length = 32) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
      b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31,
      bs = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
            b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15,
    _ | ⟨b16, _ | ⟨b17, _ | ⟨b18, _ | ⟨b19, _ | ⟨b20, _ | ⟨b21, _ | ⟨b22, _ | ⟨b23,
    _ | ⟨b24, _ | ⟨b25, _ | ⟨b26, _ | ⟨b27, _ | ⟨b28, _ | ⟨b29, _ | ⟨b30, _ | ⟨b31, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp at h
  exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
    b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, rfl⟩

private theorem leBytesToNat_append (xs ys : List (BitVec 8)) :
    leBytesToNat (xs ++ ys) = leBytesToNat xs + leBytesToNat ys * 256 ^ xs.length := by
  induction xs with
  | nil => simp [leBytesToNat_nil]
  | cons b xs ih =>
    simp only [List.cons_append, List.length_cons, leBytesToNat_cons, ih, Nat.pow_succ]
    rw [Nat.add_mul, Nat.mul_assoc]; omega

theorem clampScalarBytes_props {bs : List (BitVec 8)} (hlen : bs.length = 32) :
    (clampScalarBytes bs).length = 32 ∧
    clampScalar bs = leBytesToNat (clampScalarBytes bs) ∧
    leBytesToNat (clampScalarBytes bs) < 2 ^ 255 := by
  refine ⟨by unfold clampScalarBytes; simp [hlen],
    by simp [clampScalar, List.take_of_length_le (by omega : bs.length ≤ 32)], ?_⟩
  unfold clampScalarBytes
  let pref := [bs.getD 0 0#8 &&& 0xf8#8] ++ (bs.drop 1).take 30
  let b31 := ((bs.getD 31 0#8) &&& 0x7f#8) ||| 0x40#8
  have hplen : pref.length = 31 := by simp [pref, hlen]
  change leBytesToNat (pref ++ [b31]) < 2 ^ 255
  rw [leBytesToNat_append pref [b31], hplen, leBytesToNat_cons, leBytesToNat_nil]
  have hplt : leBytesToNat pref < 256 ^ 31 := by rw [← hplen]; exact leBytesToNat_lt pref
  have hb31 : b31.toNat < 128 :=
    bv8_forall_256 (fun b => ((b &&& 0x7f#8) ||| 0x40#8).toNat < 128) (by decide) (bs.getD 31 0#8)
  have hmul : (b31.toNat + 1) * 256 ^ 31 ≤ 128 * 256 ^ 31 := Nat.mul_le_mul_right _ (by omega)
  have hpow : 128 * (256 : Nat) ^ 31 = 2 ^ 255 := by decide
  rw [Nat.add_mul, Nat.one_mul, hpow] at hmul; omega

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath

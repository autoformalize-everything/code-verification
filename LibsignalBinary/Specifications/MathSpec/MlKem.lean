/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem

/-!
# Declarative Algebraic Specification of ML-KEM / Kyber Ring & NTT (`MathSpec.MlKem`)

**Checked by Lean.** Opt-in Mathlib algebraic companion specification for
`LibsignalBinary/Specifications/CryptoGames/KEM/MlKem.lean`; not imported by promoted headlines.

Expresses FIPS 203 ML-KEM-768 ($k = 3$) and Kyber-1024 ($k = 4$) polynomial ring algebra
declaratively over $\mathbb{F}_q = \mathrm{ZMod}\,3329$:
* Cyclotomic ring $R_q = \mathbb{F}_q[X] / (X^{256} + 1)$ (`Rq`);
* CRT / NTT product ring $T_q = \prod_{i=0}^{127} \mathbb{F}_q[X] / (X^2 - \zeta^{2 \mathrm{BitRev}_7(i) + 1})$
  with $\zeta = 17 \in \mathbb{F}_q$ (`Tq`);
* Canonical ring homomorphism `ntt : Rq →+* Tq` via `Pi.ringHom` and `AdjoinRoot.liftHom`, and
  its inverse `invNtt : Tq → Rq`;
* Module/matrix algebra (`VecTq`, `MatTq`, `vecDotTq`, `matVecMulTq`, `vecAddTq`) over `Tq`;
* Isolated specification of the `libcrux` NEON signed `i16` `encapsulate2` quirk
  (`ValidEncaps1State`, `mlkem768Encaps2Math`), separating textbook FIPS 203 $\mathbb{Z}_{3329}$
  semantics from ARM64 `SQDMULH` / `err2 = 0x7fff` lane overflow behavior.

Machine-checked equivalence proofs against the bit-exact `CryptoGames.MLKEM` definitions
(`polyAdd`, `polySub`, `polyNttMul`, `vecDotNtt`, `polyNtt`, `polyInvNtt`, and
`mlkem768Encaps2List`) live in `LibsignalBinary/Proofs/SpecLemmas/MathSpec/MlKem.lean`.
-/

set_option autoImplicit false

@[expose] public section

namespace CryptoVerification.MathSpec.MlKem

open Polynomial
open CryptoGames.MLKEM (
  mlkemQ Poly Poly16 bitRev7 byteDecodeMod bytesToPoly16 decodeAndDecompress
  compressAndEncode polyAdd polyInvNtt vecDotNtt
)

/-- Prime field $\mathbb{F}_{3329} = \mathrm{ZMod}\,3329$. -/
abbrev Fq : Type :=
  ZMod mlkemQ

/-- Primitive 256th root of unity $\zeta = 17 \in \mathbb{F}_{3329}$ ($\zeta^{128} = -1$). -/
def zeta : Fq :=
  17

/-- Cyclotomic modulus $X^{256} + 1 \in \mathbb{F}_{3329}[X]$. -/
noncomputable def ringModPoly : Polynomial Fq :=
  X ^ 256 + 1

/-- ML-KEM polynomial ring $R_q = \mathbb{F}_{3329}[X] / (X^{256} + 1)$. -/
abbrev Rq : Type :=
  AdjoinRoot ringModPoly

/-- Exponent $2 \cdot \mathrm{BitRev}_7(i) + 1$ for the $i$-th quadratic NTT factor. -/
def nttExp (i : Fin 128) : Nat :=
  2 * bitRev7 i.val + 1

/-- Quadratic NTT factor $X^2 - \zeta^{2 \mathrm{BitRev}_7(i) + 1} \in \mathbb{F}_{3329}[X]$. -/
noncomputable def nttFactorPoly (i : Fin 128) : Polynomial Fq :=
  X ^ 2 - C (zeta ^ nttExp i)

/-- NTT product ring $T_q = \prod_{i=0}^{127} \mathbb{F}_{3329}[X] / (X^2 - \zeta^{2\mathrm{BitRev}_7(i)+1})$. -/
abbrev Tq : Type :=
  (i : Fin 128) → AdjoinRoot (nttFactorPoly i)

/-- Declarative FIPS 203 forward NTT as a canonical ring homomorphism $R_q \to T_q$. -/
noncomputable def ntt : Rq →+* Tq :=
  RingHom.pi fun i =>
    AdjoinRoot.lift (AdjoinRoot.of (nttFactorPoly i))
      (AdjoinRoot.root (nttFactorPoly i)) (by
        have hzeta : zeta ^ 128 = (-1 : Fq) := by decide
        have hsq : AdjoinRoot.root (nttFactorPoly i) ^ 2 =
            AdjoinRoot.of (nttFactorPoly i) (zeta ^ nttExp i) := by
          have h0 : Polynomial.eval₂ (AdjoinRoot.of (nttFactorPoly i))
              (AdjoinRoot.root (nttFactorPoly i)) (nttFactorPoly i) = 0 :=
            AdjoinRoot.eval₂_root (nttFactorPoly i)
          unfold nttFactorPoly at h0
          simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
            Polynomial.eval₂_C] at h0
          exact sub_eq_zero.mp h0
        unfold ringModPoly
        simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
          Polynomial.eval₂_one]
        rw [show (256 : Nat) = 2 * 128 from rfl, pow_mul, hsq, ← map_pow, ← pow_mul,
          Nat.mul_comm (nttExp i) 128, pow_mul, hzeta]
        unfold nttExp
        rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, map_neg, map_one,
          neg_add_cancel])

/-- Declarative inverse NTT $T_q \to R_q$ (proved two-sided inverse to `ntt` in `SpecLemmas`). -/
noncomputable def invNtt : Tq → Rq :=
  Function.invFun ntt

/-! ## Module and Matrix Operations over $T_q$ ($k = 3$ ML-KEM-768, $k = 4$ Kyber-1024) -/

/-- Length-$k$ NTT-domain vector over $T_q$. -/
abbrev VecTq (k : Nat) : Type :=
  Fin k → Tq

/-- $k \times k$ NTT-domain matrix over $T_q$. -/
abbrev MatTq (k : Nat) : Type :=
  Matrix (Fin k) (Fin k) Tq

/-- Inner product $\sum_{j=0}^{k-1} u_j \cdot v_j \in T_q$. -/
noncomputable def vecDotTq {k : Nat} (u v : VecTq k) : Tq :=
  ∑ j : Fin k, u j * v j

/-- Matrix-vector product $A \cdot v \in T_q^k$. -/
noncomputable def matVecMulTq {k : Nat} (A : MatTq k) (v : VecTq k) : VecTq k :=
  fun i => vecDotTq (A i) v

/-- Pointwise vector addition in $T_q^k$. -/
noncomputable def vecAddTq {k : Nat} (u v : VecTq k) : VecTq k :=
  fun i => u i + v i

/-! ## Canonical Embeddings from Bit-Exact `CryptoGames.MLKEM.Poly` -/

/-- Embed a 256-coefficient array into $R_q = \mathbb{F}_{3329}[X]/(X^{256}+1)$. -/
noncomputable def toRq (f : Poly) : Rq :=
  AdjoinRoot.mk ringModPoly
    (∑ j : Fin 256, C ((f.getD j.val 0 : Nat) : Fq) * X ^ j.val)

/-- Embed a 256-coefficient NTT array into $T_q = \prod_{i=0}^{127} \mathbb{F}_{3329}[X]/(X^2 - \gamma_i)$. -/
noncomputable def toTq (f : Poly) : Tq :=
  fun i =>
    AdjoinRoot.mk (nttFactorPoly i)
      (C ((f.getD (2 * i.val) 0 : Nat) : Fq) + C ((f.getD (2 * i.val + 1) 0 : Nat) : Fq) * X)

/-- Embed a length-$k$ array of NTT polynomials into `VecTq k`. -/
noncomputable def toVecTq (k : Nat) (v : Array Poly) : VecTq k :=
  fun j => toTq (v.getD j.val CryptoGames.MLKEM.zeroPoly)

/-! ## Isolated `libcrux` NEON Signed-`i16` Quirk Predicate (`encapsulate2`)

In `libcrux-ml-kem`'s AArch64 NEON `encapsulate2`, `err2` lanes are added as wrapping 16-bit signed
integers before Barrett reduction, so an adversarial raw `EncapsState` with `err2 = 0x7fff` can
overflow `i16` and diverge from textbook FIPS 203 $\mathbb{Z}_{3329}$ arithmetic. On every valid
`encapsulate1` state (`ValidEncaps1State es`: `|rHat| ≤ 1664`, `|err2| ≤ 2`), the NEON
implementation agrees bit-for-bit with textbook `mlkem768Encaps2Math` (proved in
`LibsignalBinary/Proofs/SpecLemmas/MathSpec/MlKem.lean`).
-/

/-- Uniform signed `i16` magnitude bound `|p[i]| ≤ B` on all 256 lanes of `p : Poly16`. -/
def PolyBounded16Spec (B : Int) (p : Poly16) : Prop :=
  p.size = 256 ∧ ∀ i < 256, -B ≤ (p.getD i 0#16).toInt ∧ (p.getD i 0#16).toInt ≤ B

/-- Validity predicate isolating `encapsulate1`-produced `EncapsState` blobs free of `libcrux` NEON
`i16` `err2 = 0x7fff` wraparound (`|rHat[0..2]| ≤ 1664` and `|err2| ≤ 2`). -/
def ValidEncaps1State (es : List (BitVec 8)) : Prop :=
  (∀ j < 3, PolyBounded16Spec 1664 (bytesToPoly16 ((es.drop (512 * j)).take 512))) ∧
  PolyBounded16Spec 2 (bytesToPoly16 ((es.drop 1536).take 512))

/-- Reduce signed `i16` lanes modulo $q = 3329$ to canonical $[0, 3328]$ representatives. -/
def poly16ToModQ (p : Poly16) : Poly :=
  p.map fun x => (x.toInt % (mlkemQ : Int)).toNat

/-- Pure textbook FIPS 203 ML-KEM-768 `encapsulate2` over $\mathbb{Z}_{3329}$ (free of NEON
`SQDMULH` / Montgomery / `i16` wraparound mechanics). -/
def mlkem768Encaps2Math (es ek : List (BitVec 8)) : List (BitVec 8) :=
  let tHat : Array Poly := Array.ofFn (n := 3) fun ⟨i, _⟩ =>
    byteDecodeMod 12 ((ek.drop (384 * i)).take 384)
  let rHat : Array Poly := Array.ofFn (n := 3) fun ⟨i, _⟩ =>
    poly16ToModQ (bytesToPoly16 ((es.drop (512 * i)).take 512))
  let err2 : Poly := poly16ToModQ (bytesToPoly16 ((es.drop 1536).take 512))
  let msgPoly : Poly := decodeAndDecompress 1 ((es.drop 2048).take 32)
  compressAndEncode 4 (polyAdd (polyAdd (polyInvNtt (vecDotNtt 3 tHat rHat)) err2) msgPoly)

end CryptoVerification.MathSpec.MlKem

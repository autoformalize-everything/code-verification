/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.XeddsaRom.Statements -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.XeddsaRom.Roundtrip
import VCVio.OracleComp.Constructions.SampleableType.Measure
import VCVio.EvalDist.MeasureTVDist.Basic
import VCVio.EvalDist.MeasureTVDist.Bind
import VCVio.EvalDist.MeasureTVDist.Event
import VCVio.ProgramLogic.Relational.SimulateQ.UntilBad
import VCVio.ProgramLogic.Relational.SimulateQ.StateDependent
import ProofLib.Solvers

/-!
# HVZK simulation and SHA-512 random-oracle programming for XEdDSA

**Checked by Lean.** Proves the three-hop HVZK signing simulation bound (`xeddsaSimLoss`) in the
SHA-512 random-oracle model for `GapDhWithSignRo` and `GapSigEufCmaRo`: hedged-nonce `H_1`
decoupling, wide modular reduction (`deltaWide`) via conditional 64-byte preimage lifting
(`liftChalTo64`), and Schnorr HVZK random-oracle programming.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 4096
set_option exponentiation.threshold 512

namespace Computational.Proofs.SignalPqxdh.XeddsaRom.HvzkSim

open scoped MeasureTheory ENNReal OracleSpec.PrimitiveQuery
open MeasureTheory (
  Measure IsProbabilityMeasure measure_univ
  lintegral_add_right lintegral_congr lintegral_const lintegral_indicator_one lintegral_mono
)
open OracleComp OracleSpec
open _root_.SignalPqxdh (
  Bytes Primitives PrimQuery primSpec PrimBaseSpec
  DdhQuery gapDhOracleSpec SigQuery sigOracleSpec sigAndDdhSpec
  WellFormedPrimitivesδ clampScalar25519 fitBytesRef fitBytesRef_length
  word256ToBytes sampleBytes32 sampleScalar32 sampleRandom64
)
open Computational.Proofs.SignalPqxdh.XeddsaRom.PrimeL25519 (
  l25519 l25519_pos l25519_lt_two_pow_253 natOfBytesLE bytesOfNatLE
  bytesOfNatLE_length natOfBytesLE_append natOfBytesLE_bytesOfNatLE bytesOfNatLE_natOfBytesLE
  encodeScalarBytes decodeScalarBytes encodeScalarBytes_length decodeScalarBytes_encodeScalarBytes
  encodeScalarBytes_byte31_lt_32 xeddsaHashPrefix xeddsaHashPrefix_length clearSignBit32
  scalarIsInRange_clearSignBit32_xeddsaHashPrefix append_ne_xeddsaHashPrefix_append
  clampScalar25519_length clampedScalarZMod
)
open Computational.Proofs.SignalPqxdh.XeddsaRom.Statements (
  edDummy edBaseMul sha512RoSpec sha512RoBaseImpl Sha512RoComp sha512RoImpl
  xeddsaSignRo xeddsaVerifyRo primRoStep primRoImpl primBaseRoImpl
  XeddsaRomOracleSpec isRomPrimQuery isRomPrimVerifyQuery isRomPrimSigSignQuery
  isRomDirectRoQuery isRomSigChalQuery isRomDdhChalQuery
  GapDhWithSignRoAdv GapDhWithSignRo gapDhWithSignRoExp
  GapSigEufCmaRoAdv GapSigEufCmaRo gapSigEufCmaRoExp
  XeddsaCurveWitness wideRem deltaWide xeddsaChalBudget xeddsaSimLoss
)
open Computational.Proofs.SignalPqxdh.XeddsaRom.Roundtrip (
  compress_edBaseMul xeddsaSignFromDigests
)

attribute [local supp_simp]
  mem_support_pure_iff mem_support_bind_iff support_map Set.mem_image
  StateT.run_mk StateT.run_monadLift monadLift_self QueryImpl.ofLift_apply

/-! ## Simulated-signing oracle and ROM game variants -/

/-- Simulated XEdDSA signing in `Sha512RoComp` given public key `pk` and candidate Edwards sign bit
    `bSim` without the secret scalar, programming uncached challenge entries into the random-oracle
    cache. -/
@[expose] def xeddsaSimSign (P : Primitives) (pk : Bytes) (bSim : UInt8) (m : Bytes) :
    Sha512RoComp Bytes := do
  let edPk := (P.montToEd pk bSim).getD (edDummy P)
  let capA := P.compress edPk
  let minusCapA := P.edNeg edPk
  let sVal ← liftM (m := ProbComp) ($ᵗ (ZMod l25519))
  let hDigest ← liftM (m := ProbComp) sampleRandom64
  let h := P.scalarFromWide hDigest
  let s := encodeScalarBytes sVal
  let capR := P.compress (P.doubleScalarMulBasepoint h minusCapA s)
  let signBitByte : UInt8 := (bSim &&& 1) <<< 7
  modify fun cache =>
    match cache (capR ++ capA ++ m) with
    | some _ => cache
    | none   => cache.cacheQuery (capR ++ capA ++ m) hDigest
  return (capR ++ s.take 31 ++ [(s.getD 31 0 &&& 0x7F) ||| signBitByte])

/-- Simulated candidate-output computation of `A` on public keys `(U, V)` and candidate sign bit
    `bSim` without `u` or `v`. -/
@[expose] def gapDhWithSignSimRun (P : Primitives)
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool)
    (U V : Bytes) (bSim : UInt8) (A : GapDhWithSignRoAdv) : ProbComp Bytes :=
  let sigImpl : QueryImpl sigOracleSpec Sha512RoComp := fun (.sign m) => xeddsaSimSign P U bSim m
  let ddhImpl : QueryImpl gapDhOracleSpec Sha512RoComp := fun (X, Y, Z) => pure (isValidDhTriple X Y Z)
  (simulateQ (primBaseRoImpl P + (sigImpl + ddhImpl)) (A.run U V)).run' ∅

@[expose] def gapDhWithSignSimExpAt (P : Primitives)
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool) (pow8 : Bytes → Bytes)
    (u v : Bytes) (bSim : UInt8) (A : GapDhWithSignRoAdv) : ProbComp Bool := do
  let Z ← gapDhWithSignSimRun P isValidDhTriple (P.x25519Base u) (P.x25519Base v) bSim A
  return (pow8 Z == pow8 (P.x25519 u (P.x25519Base v)))

/-- Simulated `GapDhWithSignRo` experiment using the Edwards sign bit `C.edSign (clampedScalarZMod u)`. -/
@[expose] def gapDhWithSignSimExp (P : Primitives) (C : XeddsaCurveWitness P)
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool) (pow8 : Bytes → Bytes)
    (A : GapDhWithSignRoAdv) : ProbComp Bool := do
  let u ← sampleScalar32
  let v ← sampleScalar32
  gapDhWithSignSimExpAt P isValidDhTriple pow8 u v (C.edSign (clampedScalarZMod u)) A

/-- Simulated EUF-CMA ROM experiment parameterized by public key `pk` and candidate sign bit `bSim`
    without `sk`. -/
@[expose] def gapSigEufCmaSimExpOnPk (P : Primitives)
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool)
    (pk : Bytes) (bSim : UInt8) (A : GapSigEufCmaRoAdv) : ProbComp Bool := do
  let sigImpl : QueryImpl sigOracleSpec (StateT (List Bytes) Sha512RoComp) := fun (.sign m) => do
    let sig ← liftM (m := Sha512RoComp) (xeddsaSimSign P pk bSim m)
    modify (m :: ·)
    return sig
  let ddhImpl : QueryImpl gapDhOracleSpec (StateT (List Bytes) Sha512RoComp) :=
    fun (X, Y, Z) => pure (isValidDhTriple X Y Z)
  let fullImpl := (primBaseRoImpl P).liftTarget (StateT (List Bytes) Sha512RoComp) + (sigImpl + ddhImpl)
  let checkInRo : Sha512RoComp Bool := do
    let ((mStar, sigStar), signedMsgs) ← (simulateQ fullImpl (A.run pk)).run []
    let ok ← simulateQ sha512RoImpl (xeddsaVerifyRo P pk mStar sigStar)
    return (ok && decide (mStar ∉ signedMsgs))
  checkInRo.run' ∅

abbrev gapSigEufCmaSimExpAt (P : Primitives) (isValidDhTriple : Bytes → Bytes → Bytes → Bool)
    (sk : Bytes) (bSim : UInt8) (A : GapSigEufCmaRoAdv) : ProbComp Bool :=
  gapSigEufCmaSimExpOnPk P isValidDhTriple (P.x25519Base sk) bSim A

/-- Simulated EUF-CMA ROM experiment using the Edwards sign bit `C.edSign (clampedScalarZMod sk)`. -/
@[expose] def gapSigEufCmaSimExp (P : Primitives) (C : XeddsaCurveWitness P)
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool) (A : GapSigEufCmaRoAdv) : ProbComp Bool := do
  let sk ← sampleScalar32
  gapSigEufCmaSimExpAt P isValidDhTriple sk (C.edSign (clampedScalarZMod sk)) A

/-! ## Uniform `sampleRandom64`, conditional preimage lift `liftChalTo64`, and `deltaWide` TV bound -/

theorem two56_pow_64_eq : (256 : ℕ) ^ 64 = 2 ^ 512 := by
  rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_mul]

theorem word256ToBytes_eq_bytesOfNatLE (w : BitVec 256) :
    word256ToBytes w = bytesOfNatLE 32 w.toNat := by
  refine List.ext_getElem (by simp [word256ToBytes]) fun i _ hi2 => UInt8.toNat_inj.mp ?_
  have hL : (word256ToBytes w)[i].toNat = (w.toNat / 256 ^ i) % 256 := by
    simp only [word256ToBytes, List.getElem_ofFn, Nat.shiftRight_eq_div_pow]
    rw [show 2 ^ (8 * i) = 256 ^ i by rw [Nat.pow_mul], UInt8.toNat_ofNat_of_lt' (Nat.mod_lt _ (by decide))]
  have hgetD : (bytesOfNatLE 32 w.toNat)[i] = (bytesOfNatLE 32 w.toNat).getD i 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]; rfl
  have h256 : (256 : ℕ) ^ 32 = 2 ^ 256 := by conv_lhs => rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_mul]
  refine hL.trans (Eq.symm ?_)
  rw [hgetD, PrimeL25519.getD_toNat_eq_div_mod, natOfBytesLE_bytesOfNatLE,
    Nat.mod_eq_of_lt (a := w.toNat) (b := 256 ^ 32) (h256 ▸ w.isLt)]

private def bitVecPairEquivFin512 : (BitVec 256 × BitVec 256) ≃ Fin (2 ^ 512) where
  toFun p := ⟨p.1.toNat + 2 ^ 256 * p.2.toNat, by
    have h1 := p.1.isLt
    have hmul := Nat.mul_le_mul_left (2 ^ 256) (show p.2.toNat + 1 ≤ 2 ^ 256 from p.2.isLt)
    have hpow : 2 ^ 256 * 2 ^ 256 = 2 ^ 512 := by rw [← pow_add]
    linarith⟩
  invFun k := (BitVec.ofNat 256 (k.val % 2 ^ 256), BitVec.ofNat 256 (k.val / 2 ^ 256))
  left_inv := fun ⟨w1, w2⟩ => by
    have h1 := w1.isLt; have h2 := w2.isLt
    refine Prod.ext (BitVec.eq_of_toNat_eq ?_) (BitVec.eq_of_toNat_eq ?_) <;>
      simp only [BitVec.toNat_ofNat] <;> nat_divmod
  right_inv k := by
    ext
    have hlt : k.val / 2 ^ 256 < 2 ^ 256 := (Nat.div_lt_iff_lt_mul (by positivity)).2 (by rw [← pow_add]; exact k.isLt)
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity : 0 < 2 ^ 256)),
      Nat.mod_eq_of_lt hlt, Nat.mod_add_div]

theorem sampleRandom64_length {bs : Bytes} (h : bs ∈ support sampleRandom64) : bs.length = 64 := by
  unfold sampleRandom64 sampleBytes32 at h
  supp_solve [word256ToBytes]

theorem sampleRandom64_evalDistEq_fin :
    sampleRandom64 =ᵈ ((fun k : Fin (2 ^ 512) => bytesOfNatLE 64 k.val) <$> ($ᵗ Fin (2 ^ 512))) := by
  have hbytes (w1 w2 : BitVec 256) :
      word256ToBytes w1 ++ word256ToBytes w2 = bytesOfNatLE 64 (bitVecPairEquivFin512 (w1, w2)).val := by
    have hlen : (word256ToBytes w1 ++ word256ToBytes w2).length = 64 := by simp [word256ToBytes]
    have h256 : (256 : ℕ) ^ 32 = 2 ^ 256 := by conv_lhs => rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_mul]
    conv_lhs => rw [← bytesOfNatLE_natOfBytesLE (word256ToBytes w1 ++ word256ToBytes w2), hlen]
    rw [natOfBytesLE_append, show (word256ToBytes w1).length = 32 by simp [word256ToBytes],
      word256ToBytes_eq_bytesOfNatLE w1, word256ToBytes_eq_bytesOfNatLE w2,
      natOfBytesLE_bytesOfNatLE, natOfBytesLE_bytesOfNatLE, h256,
      Nat.mod_eq_of_lt w1.isLt, Nat.mod_eq_of_lt w2.isLt]; rfl
  have hBind : sampleRandom64 = (($ᵗ BitVec 256) >>= fun w1 => ($ᵗ BitVec 256) >>= fun w2 =>
      pure (bytesOfNatLE 64 (bitVecPairEquivFin512 (w1, w2)).val)) := by
    unfold sampleRandom64 sampleBytes32
    rw [bind_map_left]
    refine congrArg _ (funext fun w1 => ?_)
    rw [bind_map_left]
    exact congrArg _ (funext fun w2 => by rw [hbytes])
  refine evalDistEq_iff_evalDist_eq.mpr (letI : MeasurableSpace Bytes := ⊤; Measure.ext fun A _ => ?_)
  change 𝒟[sampleRandom64] {x | x ∈ A} = 𝒟[_] {x | x ∈ A}
  rw [← prEvent_eq_evalDist_of_discrete, ← prEvent_eq_evalDist_of_discrete, prEvent_map,
    ← SampleableType.prEvent_uniformSample_pair_of_bijective (g := fun w1 w2 =>
      bitVecPairEquivFin512 (w1, w2)) bitVecPairEquivFin512.bijective
      (fun k : Fin (2 ^ 512) => bytesOfNatLE 64 k.val ∈ A), hBind]
  simp only [prEvent_norm]

private theorem prEvent_sampleRandom64_inj_eq_le {α : Type} {f : Bytes → α}
    (hf : ∀ r1 r2 : Bytes, r1.length = 64 → r2.length = 64 → f r1 = f r2 → r1 = r2) (y : α) :
    Pr{let r ← sampleRandom64}[f r = y] ≤ ((2 ^ 512 : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  rw [sampleRandom64_evalDistEq_fin.prEvent_eq, prEvent_map, SampleableType.prEvent_uniformSample, Fintype.card_fin]
  have hcard : (Finset.univ.filter (fun k : Fin (2 ^ 512) => f (bytesOfNatLE 64 k.val) = y)).card ≤ 1 :=
    Finset.card_le_one.mpr fun a ha b hb => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      have hnat := congrArg natOfBytesLE (hf _ _ (bytesOfNatLE_length 64 a.val) (bytesOfNatLE_length 64 b.val)
        (ha.trans hb.symm))
      rw [natOfBytesLE_bytesOfNatLE, natOfBytesLE_bytesOfNatLE, two56_pow_64_eq,
        Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at hnat
      exact Fin.ext hnat
  calc _ ≤ (1 : ℝ≥0∞) / ((2 ^ 512 : ℕ) : ℝ≥0∞) := by gcongr; exact_mod_cast hcard
    _ = _ := one_div _

def wideQuot : ℕ := 2 ^ 512 / l25519

private theorem wideQuot_pos : 0 < wideQuot :=
  Nat.div_pos (le_of_lt (lt_trans l25519_lt_two_pow_253 (Nat.pow_lt_pow_right (by decide) (by decide)))) l25519_pos
private theorem wideRem_lt_l25519 : wideRem < l25519 := Nat.mod_lt _ l25519_pos
private theorem two_pow_512_eq : l25519 * wideQuot + wideRem = 2 ^ 512 := Nat.div_add_mod (2 ^ 512) l25519

instance instNeZeroWideQuot : NeZero wideQuot := ⟨Nat.ne_of_gt wideQuot_pos⟩
instance instNeZeroTwoPow512 : NeZero (2 ^ 512) := ⟨Nat.ne_of_gt (Nat.pow_pos (by decide))⟩

@[expose] def liftChalFin (h : ZMod l25519) : ProbComp (Fin (2 ^ 512)) :=
  if hlt : h.val < wideRem then
    (fun q : Fin (wideQuot + 1) => ⟨h.val + l25519 * q.val, by
      have := Nat.mul_le_mul_left l25519 (Nat.lt_succ_iff.mp q.isLt); have := two_pow_512_eq; omega⟩) <$>
      ($ᵗ (Fin (wideQuot + 1)))
  else
    (fun q : Fin wideQuot => ⟨h.val + l25519 * q.val, by
      have := Nat.mul_le_mul_left l25519 (show q.val + 1 ≤ wideQuot from q.isLt)
      have := Nat.mul_add_one l25519 q.val
      have := h.val_lt; have := two_pow_512_eq; omega⟩) <$> ($ᵗ (Fin wideQuot))

/-- Conditional uniform 64-byte little-endian preimage sampler lifting `h : ZMod l25519` into `Bytes`. -/
@[expose] def liftChalTo64 (h : ZMod l25519) : ProbComp Bytes :=
  (fun k : Fin (2 ^ 512) => bytesOfNatLE 64 k.val) <$> liftChalFin h

theorem liftChalFin_mod_eq {h : ZMod l25519} {k : Fin (2 ^ 512)} (hk : k ∈ support (liftChalFin h)) :
    (k.val : ZMod l25519) = h := by
  unfold liftChalFin at hk; split_ifs at hk <;> (supp_norm; simp)

theorem liftChalTo64_length {h : ZMod l25519} {w : Bytes} (hw : w ∈ support (liftChalTo64 h)) :
    w.length = 64 := by
  unfold liftChalTo64 at hw; supp_solve [bytesOfNatLE_length]

theorem decodeScalarBytes_fit64_liftChalTo64 {h : ZMod l25519} {w : Bytes}
    (hw : w ∈ support (liftChalTo64 h)) : decodeScalarBytes (fitBytesRef 64 w) = h := by
  rw [show fitBytesRef 64 w = w by simp [fitBytesRef, liftChalTo64_length hw]]
  unfold liftChalTo64 at hw; supp_norm
  rename_i k hk
  unfold decodeScalarBytes
  rw [natOfBytesLE_bytesOfNatLE, two56_pow_64_eq, Nat.mod_eq_of_lt k.isLt]
  exact liftChalFin_mod_eq hk

theorem measureETVDist_sampleRandom64_liftChalTo64 :
    letI : MeasurableSpace Bytes := ⊤
    measureETVDist sampleRandom64 (do let h ← $ᵗ (ZMod l25519); liftChalTo64 h) ≤ ENNReal.ofReal deltaWide := by
  classical
  let _ : MeasurableSpace Bytes := ⊤
  let _ : MeasurableSpace (Fin (2 ^ 512)) := ⊤
  let liftSample : ProbComp (Fin (2 ^ 512)) := do let h ← $ᵗ (ZMod l25519); liftChalFin h
  have hdiv1 (k : Fin (2 ^ 512)) : k.val / l25519 < wideQuot + 1 := by
    have := wideRem_lt_l25519; have := two_pow_512_eq; have := k.isLt
    exact (Nat.div_lt_iff_lt_mul l25519_pos).2 (by nlinarith)
  have hdiv0 (k : Fin (2 ^ 512)) (hge : ¬ k.val % l25519 < wideRem) : k.val / l25519 < wideQuot := by
    by_contra hnot; push Not at hnot
    have := Nat.mul_le_mul_left l25519 hnot; have := Nat.div_add_mod k.val l25519
    have := two_pow_512_eq; have := k.isLt; omega
  have haff {m : ℕ} [NeZero m] (k : Fin (2 ^ 512)) (f : Fin m → Fin (2 ^ 512))
      (hf : ∀ q, (f q).val = k.val % l25519 + l25519 * q.val) (hq0 : k.val / l25519 < m) :
      Pr{let x ← f <$> ($ᵗ (Fin m))}[x = k] = (m : ℝ≥0∞)⁻¹ := by
    rw [prEvent_map]
    have hdiv := Nat.div_add_mod k.val l25519; have hpos := l25519_pos
    have heq : (fun q : Fin m => f q = k) = (· = ⟨k.val / l25519, hq0⟩) := by
      ext q; simp only [Fin.ext_iff, hf]; constructor <;> intro h <;> nlinarith
    rw [heq, SampleableType.prEvent_uniformSample_eq_singleton, Fintype.card_fin]
  have hsing (k : Fin (2 ^ 512)) : 𝒟[liftSample] {k} =
      if k.val % l25519 < wideRem then (l25519 : ℝ≥0∞)⁻¹ * ((wideQuot + 1 : ℕ) : ℝ≥0∞)⁻¹
      else (l25519 : ℝ≥0∞)⁻¹ * (wideQuot : ℝ≥0∞)⁻¹ := by
    rw [← prEvent_eq_evalDist_singleton]
    dsimp only [liftSample]
    rw [OracleComp.prEvent_bind_eq_mul_of_unique ($ᵗ (ZMod l25519)) liftChalFin (k.val : ZMod l25519) k
      (fun _ _ hk' => (liftChalFin_mod_eq hk').symm), SampleableType.prEvent_uniformSample_eq_singleton, ZMod.card]
    have hval : ((k.val : ZMod l25519)).val = k.val % l25519 := ZMod.val_natCast l25519 k.val
    unfold liftChalFin
    by_cases hlt : k.val % l25519 < wideRem
    · simp only [show ((k.val : ZMod l25519)).val < wideRem by rwa [hval], ↓reduceDIte, hlt, ↓reduceIte]
      exact congrArg _ (haff k _ (fun _ => by simp [hval]) (hdiv1 k))
    · simp only [show ¬ ((k.val : ZMod l25519)).val < wideRem by rwa [hval], ↓reduceDIte, hlt, ↓reduceIte]
      exact congrArg _ (haff k _ (fun _ => by simp [hval]) (hdiv0 k hlt))
  rw [show (do let h ← $ᵗ (ZMod l25519); liftChalTo64 h) =
        (fun k : Fin (2 ^ 512) => bytesOfNatLE 64 k.val) <$> liftSample by
      simp only [liftChalTo64, liftSample, map_eq_bind_pure_comp, bind_assoc]]
  rw [show measureETVDist sampleRandom64 ((fun k : Fin (2 ^ 512) => bytesOfNatLE 64 k.val) <$> liftSample) =
        measureETVDist ((fun k : Fin (2 ^ 512) => bytesOfNatLE 64 k.val) <$> ($ᵗ (Fin (2 ^ 512))))
          ((fun k : Fin (2 ^ 512) => bytesOfNatLE 64 k.val) <$> liftSample) by
      simp only [measureETVDist, sampleRandom64_evalDistEq_fin.evalDist_eq]]
  refine (measureETVDist_map_le _ _ _ Measurable.of_discrete).trans (iSup_le fun s => ?_)
  let S : Finset (Fin (2 ^ 512)) := Finset.univ.filter (· ∈ s.1)
  have hs_eq : s.1 = (↑S : Set (Fin (2 ^ 512))) := by ext k; simp [S]
  let p : Fin (2 ^ 512) → Prop := fun k => k.val % l25519 < wideRem
  set a0 := (S.filter p).card; set a1 := (S.filter (fun k => ¬ p k)).card
  have hcard_le {α β : Type} [Fintype α] [Fintype β] (T : Finset (Fin (2 ^ 512)))
      (f : {k // k ∈ T} → α × β) (hf : Function.Injective f) : T.card ≤ Fintype.card α * Fintype.card β :=
    calc T.card = (T.attach.image f).card := by rw [Finset.card_image_of_injective _ hf, T.card_attach]
      _ ≤ Fintype.card (α × β) := Finset.card_le_univ _
      _ = Fintype.card α * Fintype.card β := Fintype.card_prod _ _
  have ha0 : a0 ≤ wideRem * (wideQuot + 1) := by
    simpa only [Fintype.card_fin] using hcard_le (S.filter p)
      (fun x => ((⟨x.1.val % l25519, (Finset.mem_filter.mp x.2).2⟩ : Fin wideRem),
        (⟨x.1.val / l25519, hdiv1 x.1⟩ : Fin (wideQuot + 1))))
      fun x1 x2 h => by
        simp only [Prod.mk.injEq, Fin.ext_iff] at h
        exact Subtype.ext (Fin.ext (by rw [← Nat.div_add_mod x1.1.val l25519, ← Nat.div_add_mod x2.1.val l25519, h.1, h.2]))
  have ha1 : a1 ≤ (l25519 - wideRem) * wideQuot := by
    simpa only [Fintype.card_fin] using hcard_le (S.filter (fun k => ¬ p k))
      (fun x => ((⟨x.1.val % l25519 - wideRem,
          Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp (Finset.mem_filter.mp x.2).2)
            (by rw [Nat.add_sub_of_le wideRem_lt_l25519.le]; exact Nat.mod_lt x.1.val l25519_pos)⟩ : Fin (l25519 - wideRem)),
        (⟨x.1.val / l25519, hdiv0 x.1 (Finset.mem_filter.mp x.2).2⟩ : Fin wideQuot)))
      fun x1 x2 h => by
        have := Nat.not_lt.mp (Finset.mem_filter.mp x1.2).2; have := Nat.not_lt.mp (Finset.mem_filter.mp x2.2).2
        simp only [Prod.mk.injEq, Fin.ext_iff] at h
        exact Subtype.ext (Fin.ext (by
          rw [← Nat.div_add_mod x1.1.val l25519, ← Nat.div_add_mod x2.1.val l25519, h.2,
            show x1.1.val % l25519 = x2.1.val % l25519 by omega]))
  set L : ℝ := (l25519 : ℝ); set Q : ℝ := (wideQuot : ℝ); set R : ℝ := (wideRem : ℝ)
  set D : ℝ := ((l25519 - wideRem : ℕ) : ℝ); set P512 : ℝ := (2 : ℝ) ^ 512
  have hL_pos : 0 < L := Nat.cast_pos.mpr l25519_pos
  have hQ_pos : 0 < Q := Nat.cast_pos.mpr wideQuot_pos
  have hQ1_pos : 0 < ((wideQuot + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hP_pos : 0 < P512 := pow_pos zero_lt_two 512
  have hmu : 𝒟[($ᵗ (Fin (2 ^ 512)) : ProbComp (Fin (2 ^ 512)))] s.1 =
      ENNReal.ofReal ((a0 : ℝ) * P512⁻¹ + (a1 : ℝ) * P512⁻¹) := by
    rw [hs_eq, ← MeasureTheory.sum_measure_singleton, ← Finset.sum_filter_add_sum_filter_not S p]
    simp only [SampleableType.evalDist_uniformSample_singleton, Fintype.card_fin, Finset.sum_const, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat]
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
      ENNReal.ofReal_inv_of_pos hP_pos, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  have hnu : 𝒟[liftSample] s.1 =
      ENNReal.ofReal ((a0 : ℝ) * (L⁻¹ * ((wideQuot + 1 : ℕ) : ℝ)⁻¹) + (a1 : ℝ) * (L⁻¹ * Q⁻¹)) := by
    have h1 : ∑ x ∈ S.filter p, 𝒟[liftSample] {x} =
        ∑ _x ∈ S.filter p, ((l25519 : ℝ≥0∞)⁻¹ * ((wideQuot + 1 : ℕ) : ℝ≥0∞)⁻¹) :=
      Finset.sum_congr rfl fun x hx => by
        have hpx : x.val % l25519 < wideRem := (Finset.mem_filter.mp hx).2
        simp only [hsing, hpx, ↓reduceIte]
    have h2 : ∑ x ∈ S.filter (fun x => ¬ p x), 𝒟[liftSample] {x} =
        ∑ _x ∈ S.filter (fun x => ¬ p x), ((l25519 : ℝ≥0∞)⁻¹ * (wideQuot : ℝ≥0∞)⁻¹) :=
      Finset.sum_congr rfl fun x hx => by
        have hpx : ¬ x.val % l25519 < wideRem := (Finset.mem_filter.mp hx).2
        simp only [hsing, hpx, ↓reduceIte]
    rw [hs_eq, ← MeasureTheory.sum_measure_singleton, ← Finset.sum_filter_add_sum_filter_not S p, h1, h2,
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_inv_of_pos hL_pos, ENNReal.ofReal_inv_of_pos hQ1_pos, ENNReal.ofReal_inv_of_pos hQ_pos]
    simp only [L, Q, ENNReal.ofReal_natCast]; rfl
  rw [hmu, hnu]
  have hP_eq : L * Q + R = P512 := by dsimp only [L, Q, R, P512]; exact_mod_cast two_pow_512_eq
  have hD_eq : D = L - R := Nat.cast_sub wideRem_lt_l25519.le
  have ha0_r : (a0 : ℝ) ≤ R * (Q + 1) := by dsimp only [R, Q]; exact_mod_cast ha0
  have ha1_r : (a1 : ℝ) ≤ D * Q := by dsimp only [D, Q]; exact_mod_cast ha1
  have hdiff : ((a0 : ℝ) * P512⁻¹ + (a1 : ℝ) * P512⁻¹) -
      ((a0 : ℝ) * (L⁻¹ * ((wideQuot + 1 : ℕ) : ℝ)⁻¹) + (a1 : ℝ) * (L⁻¹ * Q⁻¹)) =
      (a0 : ℝ) * D / (P512 * L * (Q + 1)) - (a1 : ℝ) * R / (P512 * L * Q) := by
    rw [show ((wideQuot + 1 : ℕ) : ℝ) = Q + 1 by push_cast; rfl]; field_simp; rw [← hP_eq, hD_eq]; ring
  have ht1 : (a0 : ℝ) * D / (P512 * L * (Q + 1)) ≤ deltaWide :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ha0_r (Nat.cast_nonneg _))
      (by positivity)).trans_eq (by show (R * (Q + 1)) * D / (P512 * L * (Q + 1)) = R * D / (L * P512); field_simp)
  have ht2 : (a1 : ℝ) * R / (P512 * L * Q) ≤ deltaWide :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ha1_r (Nat.cast_nonneg _))
      (by positivity)).trans_eq (by show (D * Q) * R / (P512 * L * Q) = R * D / (L * P512); field_simp)
  have hdn : 0 ≤ deltaWide := div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (mul_pos hL_pos hP_pos).le
  have ht1_nn : 0 ≤ (a0 : ℝ) * D / (P512 * L * (Q + 1)) := by positivity
  have ht2_nn : 0 ≤ (a1 : ℝ) * R / (P512 * L * Q) := by positivity
  refine ENNReal.absDiff_le_iff.mpr ⟨?_, ?_⟩ <;>
    (rw [← ENNReal.ofReal_add (by positivity) hdn]; exact ENNReal.ofReal_le_ofReal (by linarith))

private theorem measureETVDist_decode_sampleRandom64_zmod :
    letI : MeasurableSpace (ZMod l25519) := ⊤
    measureETVDist (decodeScalarBytes <$> sampleRandom64) ($ᵗ (ZMod l25519)) ≤ ENNReal.ofReal deltaWide := by
  let _ : MeasurableSpace Bytes := ⊤
  let _ : MeasurableSpace (ZMod l25519) := ⊤
  have hpush : 𝒟[decodeScalarBytes <$> (do let h ← $ᵗ (ZMod l25519); liftChalTo64 h)] = 𝒟[$ᵗ (ZMod l25519)] := by
    refine Measure.ext fun A _ => ?_
    change 𝒟[_] {z | z ∈ A} = 𝒟[_] {z | z ∈ A}
    rw [← prEvent_eq_evalDist_of_discrete, ← prEvent_eq_evalDist_of_discrete, prEvent_map, map_bind]
    refine (OracleComp.prEvent_bind_congr_of_support ($ᵗ (ZMod l25519)) _ (fun h => pure (h ∈ A)) fun h _ => ?_).trans ?_
    · refine (prEvent_congr_of_support _ _ (fun _ => h ∈ A) fun w hw => by
        have hd := decodeScalarBytes_fit64_liftChalTo64 hw
        rw [show fitBytesRef 64 w = w by simp [fitBytesRef, liftChalTo64_length hw]] at hd; rw [hd]).trans ?_
      by_cases hA : h ∈ A
      · rw [prEvent_const_of_lossless _ (by rw [prEvent_true_eq_evalDist_apply_univ, evalDist_apply_univ_eq_one]) hA]
        simp [hA]
      · simp [hA]
    · simp only [prEvent_norm]
  exact (show measureETVDist _ _ = measureETVDist (decodeScalarBytes <$> sampleRandom64)
      (decodeScalarBytes <$> (do let h ← $ᵗ (ZMod l25519); liftChalTo64 h)) by
    dsimp only [measureETVDist]; rw [hpush]).trans_le
    ((measureETVDist_map_le _ _ decodeScalarBytes Measurable.of_discrete).trans measureETVDist_sampleRandom64_liftChalTo64)

/-! ## Query-budget combinators and non-`H_1` cache projection -/

theorem fitBytesRef_of_length_eq {n : ℕ} {bs : Bytes} (h : bs.length = n) : fitBytesRef n bs = bs := by
  simp [fitBytesRef, h]

theorem isQueryBoundP_or_of_disjoint {ι α : Type} {spec : OracleSpec ι}
    {oa : OracleComp spec α} {p₁ p₂ : ι → Prop} [DecidablePred p₁] [DecidablePred p₂]
    (hdisj : ∀ t, ¬ (p₁ t ∧ p₂ t)) {n₁ n₂ : ℕ}
    (h₁ : oa.IsQueryBoundP p₁ n₁) (h₂ : oa.IsQueryBoundP p₂ n₂) :
    oa.IsQueryBoundP (fun t => p₁ t ∨ p₂ t) (n₁ + n₂) :=
  OracleComp.IsQueryBoundP.proj (fun b : ℕ × ℕ => b.1 + b.2)
    (fun t b hcan hp => by
      rcases hp with h | h
      · have := hcan.1.resolve_left (not_not.mpr h); omega
      · have := hcan.2.resolve_left (not_not.mpr h); omega)
    (fun t b hcan => by
      by_cases hp1 : p₁ t
      · have hp2 : ¬ p₂ t := fun h => hdisj t ⟨hp1, h⟩
        have := hcan.1.resolve_left (not_not.mpr hp1)
        simp only [hp1, hp2, or_false, ↓reduceIte]; omega
      · by_cases hp2 : p₂ t
        · have := hcan.2.resolve_left (not_not.mpr hp2)
          simp only [hp1, hp2, false_or, ↓reduceIte]; omega
        · simp [hp1, hp2])
    (h₁.and_isQueryBound_pair h₂)

@[expose] def isRomGrowthQuery : (((ℕ ⊕ PrimQuery) ⊕ Bytes) ⊕ (SigQuery ⊕ DdhQuery)) → Bool :=
  fun q => isRomDirectRoQuery q || isRomPrimVerifyQuery q || isRomPrimSigSignQuery q

theorem isQueryBoundP_growth_of_bounds {α : Type}
    {oa : OracleComp XeddsaRomOracleSpec α} {q_ro q_verify q_prim_sigSign : ℕ}
    (h_ro : oa.IsQueryBoundP (fun q => isRomDirectRoQuery q = true) q_ro)
    (h_ver : oa.IsQueryBoundP (fun q => isRomPrimVerifyQuery q = true) q_verify)
    (h_psig : oa.IsQueryBoundP (fun q => isRomPrimSigSignQuery q = true) q_prim_sigSign) :
    oa.IsQueryBoundP (fun q => isRomGrowthQuery q = true) (xeddsaChalBudget q_ro q_verify q_prim_sigSign) := by
  have h12 := isQueryBoundP_or_of_disjoint (fun q ⟨h1, h2⟩ => by
    rcases q with (((_ | _) | _) | (_ | _)) <;> simp [isRomDirectRoQuery, isRomPrimVerifyQuery] at h1 h2) h_ro h_ver
  have h123 := isQueryBoundP_or_of_disjoint (fun q ⟨h1, h2⟩ => by
    rcases q with (((_ | pq) | _) | (_ | _))
    · simp [isRomPrimSigSignQuery] at h2
    · cases pq <;> simp [isRomDirectRoQuery, isRomPrimVerifyQuery, isRomPrimSigSignQuery] at h1 h2
    · simp [isRomPrimSigSignQuery] at h2
    · simp [isRomPrimSigSignQuery] at h2
    · simp [isRomPrimSigSignQuery] at h2) h12 h_psig
  exact (OracleComp.isQueryBoundP_congr_pred fun q => by simp [isRomGrowthQuery, Bool.or_eq_true]).mpr h123

@[expose] def isH1 (t : Bytes) : Bool := t.take 32 == xeddsaHashPrefix

theorem isH1_xeddsaHashPrefix_append (rest : Bytes) : isH1 (xeddsaHashPrefix ++ rest) = true := by
  unfold isH1
  have : (xeddsaHashPrefix ++ rest).take 32 = xeddsaHashPrefix := by
    have := xeddsaHashPrefix_length; list_solve
  rw [this]; exact beq_self_eq_true _

theorem isH1_eq_false_of_inRange {capR rest : Bytes}
    (hlen : capR.length = 32) (hrange : _root_.SignalPqxdh.scalarIsInRange (clearSignBit32 capR) = true) :
    isH1 (capR ++ rest) = false := by
  unfold isH1
  have : (capR ++ rest).take 32 = capR := by list_solve
  rw [this]
  exact beq_false_of_ne fun heq => by rw [heq, scalarIsInRange_clearSignBit32_xeddsaHashPrefix] at hrange; cases hrange

private def projNonH1 (c : sha512RoSpec.QueryCache) : sha512RoSpec.QueryCache :=
  QueryCache.ofFn fun t => if isH1 t then none else c t

@[simp] private theorem projNonH1_apply (c : sha512RoSpec.QueryCache) (t : Bytes) :
    projNonH1 c t = if isH1 t then none else c t := rfl
@[simp] private theorem projNonH1_empty : projNonH1 ∅ = ∅ := by ext t; simp [projNonH1_apply]

private theorem projNonH1_cacheQuery (c : sha512RoSpec.QueryCache) (t u : Bytes) :
    projNonH1 (c.cacheQuery t u) = if isH1 t then projNonH1 c else (projNonH1 c).cacheQuery t u := by
  ext s; by_cases hst : s = t
  · subst hst; cases ht : isH1 s <;> simp [projNonH1_apply, ht]
  · cases ht : isH1 t <;> simp [projNonH1_apply, QueryCache.cacheQuery_of_ne _ _ hst]

private def logSigQuery :
    QueryImpl XeddsaRomOracleSpec (StateT (List Bytes) (OracleComp XeddsaRomOracleSpec))
  | .inr (.inl (.sign m)) => StateT.mk fun s =>
      (·, m :: s) <$> (liftM (XeddsaRomOracleSpec.query (.inr (.inl (.sign m)))) : OracleComp XeddsaRomOracleSpec Bytes)
  | q => StateT.mk fun s =>
      (·, s) <$> (liftM (XeddsaRomOracleSpec.query q) : OracleComp XeddsaRomOracleSpec (XeddsaRomOracleSpec.Range q))

private theorem isQueryBoundP_logSigQuery {α : Type} {p : XeddsaRomOracleSpec.Domain → Prop} [DecidablePred p]
    {oa : OracleComp XeddsaRomOracleSpec α} {n : ℕ} (h : oa.IsQueryBoundP p n) (msgs : List Bytes) :
    ((simulateQ logSigQuery oa).run msgs).IsQueryBoundP p n :=
  h.simulateQ_run_StateT_of_step (fun q s => by
    rcases q with (((_ | _) | _) | (⟨_⟩ | _)) <;>
      (dsimp only [logSigQuery]; rw [StateT.run_mk, isQueryBoundP_map_iff, isQueryBoundP_query_iff]; intro hp; simp [hp])) msgs

private theorem simulateQ_stateSig_eq_logSigQuery {α : Type}
    (P : Primitives) (isValidDhTriple : Bytes → Bytes → Bytes → Bool)
    (sigHandler : QueryImpl sigOracleSpec Sha512RoComp) (oa : OracleComp XeddsaRomOracleSpec α) (msgs : List Bytes) :
    let sigImplState : QueryImpl sigOracleSpec (StateT (List Bytes) Sha512RoComp) :=
      fun (.sign m) => do let sig ← liftM (m := Sha512RoComp) (sigHandler (.sign m)); modify (m :: ·); return sig
    let ddhImplState : QueryImpl gapDhOracleSpec (StateT (List Bytes) Sha512RoComp) :=
      fun (X, Y, Z) => pure (isValidDhTriple X Y Z)
    let ddhImplBase : QueryImpl gapDhOracleSpec Sha512RoComp := fun (X, Y, Z) => pure (isValidDhTriple X Y Z)
    (simulateQ ((primBaseRoImpl P).liftTarget (StateT (List Bytes) Sha512RoComp) +
        (sigImplState + ddhImplState)) oa).run msgs =
      simulateQ (primBaseRoImpl P + (sigHandler + ddhImplBase)) ((simulateQ logSigQuery oa).run msgs) := by
  dsimp only
  induction oa using OracleComp.inductionOn generalizing msgs with
  | pure _ => simp [simulateQ_pure]
  | query_bind q _ ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map, StateT.run_bind]
    rcases q with (((_ | _) | _) | (sq | ⟨X, Y, Z⟩)) <;>
      simp only [logSigQuery, StateT.run_mk, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr, QueryImpl.liftTarget_apply,
        StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_modify, StateT.run_pure, bind_assoc, pure_bind,
        simulateQ_map, bind_map_left, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
    · exact congrArg _ (funext fun u => ih u msgs)
    · exact congrArg _ (funext fun u => ih u msgs)
    · exact congrArg _ (funext fun u => ih u msgs)
    · let .sign m := sq; exact congrArg _ (funext fun sig => ih sig (m :: msgs))
    · exact ih (isValidDhTriple X Y Z) msgs

/-! ## Hedged-nonce `H_1` decoupling -/

private def h1Input (sk m r : Bytes) : Bytes := xeddsaHashPrefix ++ clampScalar25519 sk ++ m ++ fitBytesRef 64 r

private theorem h1Input_isH1 (sk m r : Bytes) : isH1 (h1Input sk m r) = true := by
  simpa only [h1Input, List.append_assoc] using isH1_xeddsaHashPrefix_append (clampScalar25519 sk ++ m ++ fitBytesRef 64 r)

private theorem h1Input_inj_on_64 (sk m : Bytes) :
    ∀ r1 r2 : Bytes, r1.length = 64 → r2.length = 64 → h1Input sk m r1 = h1Input sk m r2 → r1 = r2 := fun r1 r2 h1 h2 heq => by
  have := List.append_cancel_left (show xeddsaHashPrefix ++ clampScalar25519 sk ++ m ++ fitBytesRef 64 r1 = _ from heq)
  rwa [fitBytesRef_of_length_eq h1, fitBytesRef_of_length_eq h2] at this

private def ddhStateImpl (σ : Type) (isValidDhTriple : Bytes → Bytes → Bytes → Bool) :
    QueryImpl gapDhOracleSpec (StateT σ ProbComp) := fun (X, Y, Z) => pure (isValidDhTriple X Y Z)

private def mkRomImpl {σ : Type} (P : Primitives) (isValidDhTriple : Bytes → Bytes → Bytes → Bool)
    (ro : QueryImpl sha512RoSpec (StateT σ ProbComp)) (sig : QueryImpl sigOracleSpec (StateT σ ProbComp)) :
    QueryImpl XeddsaRomOracleSpec (StateT σ ProbComp) :=
  ((QueryImpl.ofLift unifSpec (StateT σ ProbComp) + (fun q => simulateQ ro (primRoStep P q))) + ro) +
    (sig + ddhStateImpl σ isValidDhTriple)

@[simp] private theorem mkRomImpl_unif {σ : Type} (P ddh ro sig) (n : ℕ) :
    mkRomImpl (σ := σ) P ddh ro sig (.inl (.inl (.inl n))) = QueryImpl.ofLift unifSpec (StateT σ ProbComp) n := rfl
@[simp] private theorem mkRomImpl_prim {σ : Type} (P ddh ro sig) (pq : PrimQuery) :
    mkRomImpl (σ := σ) P ddh ro sig (.inl (.inl (.inr pq))) = simulateQ ro (primRoStep P pq) := rfl
@[simp] private theorem mkRomImpl_ro {σ : Type} (P ddh ro sig) (bs : Bytes) :
    mkRomImpl (σ := σ) P ddh ro sig (.inl (.inr bs)) = ro bs := rfl
@[simp] private theorem mkRomImpl_sig {σ : Type} (P ddh ro sig) (sq : SigQuery) :
    mkRomImpl (σ := σ) P ddh ro sig (.inr (.inl sq)) = sig sq := rfl
@[simp] private theorem mkRomImpl_ddh {σ : Type} (P ddh ro sig) (dq : DdhQuery) :
    mkRomImpl (σ := σ) P ddh ro sig (.inr (.inr dq)) = ddhStateImpl σ ddh dq := rfl

private theorem mkRomImpl_step_preserves {σ : Type} (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool)
    (ro : QueryImpl sha512RoSpec (StateT σ ProbComp)) (sig : QueryImpl sigOracleSpec (StateT σ ProbComp))
    (Inv : σ → Prop)
    (hro : ∀ t st, Inv st → ∀ z ∈ support ((ro t).run st), Inv z.2)
    (hsig : ∀ m st, Inv st → ∀ z ∈ support ((sig (.sign m)).run st), Inv z.2) :
    ∀ q st, Inv st → ∀ z ∈ support ((mkRomImpl P ddh ro sig q).run st), Inv z.2 := by
  intro q st hst z hz
  rcases q with (((n | pq) | bs) | (sq | ⟨X, Y, Z⟩))
  · supp_solve [mkRomImpl_unif]
  · exact OracleComp.ProgramLogic.Relational.forall_mem_support_simulateQ_run_of_bad ro Inv hro (primRoStep P pq) hst z hz
  · exact hro bs st hst z hz
  · let .sign m := sq; exact hsig m st hst z hz
  · supp_solve [mkRomImpl_ddh, ddhStateImpl]

private theorem sha512RoImpl_run_some {t : Bytes} {c : sha512RoSpec.QueryCache} {v : Bytes} (h : c t = some v) :
    (sha512RoImpl t).run c = pure (v, c) := QueryImpl.withCaching_run_some sha512RoBaseImpl h

private theorem sha512RoImpl_run_none {t : Bytes} {c : sha512RoSpec.QueryCache} (h : c t = none) :
    (sha512RoImpl t).run c = (fun v => (v, c.cacheQuery t v)) <$> sampleRandom64 :=
  QueryImpl.withCaching_run_none sha512RoBaseImpl h

private def sigRoImpl₀ (P : Primitives) (sk : Bytes) : QueryImpl sigOracleSpec Sha512RoComp :=
  fun (.sign m) => do let r ← liftM (m := ProbComp) sampleRandom64; simulateQ sha512RoImpl (xeddsaSignRo P sk m r)

private def sigRoImpl₁ (P : Primitives) (sk : Bytes) : QueryImpl sigOracleSpec Sha512RoComp :=
  fun (.sign m) => StateT.mk fun advC =>
    sampleRandom64 >>= fun h1Digest =>
      let capA := P.compress (edBaseMul P (P.scalarFromBytesModOrder (clampScalar25519 sk)))
      let capR := P.compress (edBaseMul P (P.scalarFromWide h1Digest))
      (sha512RoImpl (capR ++ capA ++ m)).run advC >>= fun p2 =>
        pure (xeddsaSignFromDigests P sk h1Digest p2.1, p2.2)

private def sigRoImpl₃ (P : Primitives) (pk : Bytes) (bSim : UInt8) : QueryImpl sigOracleSpec Sha512RoComp :=
  fun (.sign m) => xeddsaSimSign P pk bSim m

private abbrev impl₀ (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool) (sk : Bytes) :=
  mkRomImpl P ddh sha512RoImpl (sigRoImpl₀ P sk)
private abbrev impl₁ (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool) (sk : Bytes) :=
  mkRomImpl P ddh sha512RoImpl (sigRoImpl₁ P sk)
private abbrev impl₃ (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool) (pk : Bytes) (bSim : UInt8) :=
  mkRomImpl P ddh sha512RoImpl (sigRoImpl₃ P pk bSim)

private abbrev Hop1State : Type := (sha512RoSpec.QueryCache × sha512RoSpec.QueryCache) × Bool

private def unionCache (advC sigC : sha512RoSpec.QueryCache) : sha512RoSpec.QueryCache :=
  QueryCache.ofFn fun k => match sigC k with | some v => some v | none => advC k

private theorem unionCache_cacheQuery_adv {advC sigC : sha512RoSpec.QueryCache} {t : Bytes} (hsig : sigC t = none) (v : Bytes) :
    unionCache (advC.cacheQuery t v) sigC = (unionCache advC sigC).cacheQuery t v := by
  ext k; by_cases hkt : k = t
  · subst hkt; simp [unionCache, hsig]
  · simp [unionCache, QueryCache.cacheQuery_of_ne _ _ hkt]

private theorem unionCache_cacheQuery_sig (advC sigC : sha512RoSpec.QueryCache) (t v : Bytes) :
    unionCache advC (sigC.cacheQuery t v) = (unionCache advC sigC).cacheQuery t v := by
  ext k; by_cases hkt : k = t
  · subst hkt; simp [unionCache]
  · simp [unionCache, QueryCache.cacheQuery_of_ne _ _ hkt]

private theorem projNonH1_unionCache {advC sigC : sha512RoSpec.QueryCache}
    (hinv : ∀ k, (sigC k).isSome = true → isH1 k = true) :
    projNonH1 (unionCache advC sigC) = projNonH1 advC := by
  ext k; by_cases hk : isH1 k = true
  · simp [projNonH1_apply, hk]
  · simp only [projNonH1_apply, hk, unionCache, QueryCache.ofFn_apply]
    cases hs : sigC k with | none => rfl | some _ => exact absurd (hinv k (by simp [hs])) hk

private def roStep₀ : QueryImpl sha512RoSpec (StateT Hop1State ProbComp) :=
  fun t => StateT.mk fun ((advC, sigC), bad) =>
    match sigC t with
    | some v => pure (v, ((advC, sigC), true))
    | none => match advC t with
      | some v => pure (v, ((advC, sigC), bad))
      | none => (fun v => (v, ((advC.cacheQuery t v, sigC), bad))) <$> sampleRandom64

private def roStep₁ : QueryImpl sha512RoSpec (StateT Hop1State ProbComp) :=
  fun t => StateT.mk fun ((advC, sigC), bad) =>
    (fun p : Bytes × sha512RoSpec.QueryCache =>
      (p.1, ((p.2, sigC), bad || (sigC t).isSome))) <$> (sha512RoImpl t).run advC

private def sigH1Step₀ (t₁ : Bytes) : StateT Hop1State ProbComp Bytes :=
  StateT.mk fun ((advC, sigC), bad) =>
    match unionCache advC sigC t₁ with
    | some v => pure (v, ((advC, sigC), true))
    | none => (fun v => (v, ((advC, sigC.cacheQuery t₁ v), bad))) <$> sampleRandom64

private def sigTrk₀ (P : Primitives) (sk : Bytes) : QueryImpl sigOracleSpec (StateT Hop1State ProbComp) :=
  fun (.sign m) => StateT.mk fun s =>
    sampleRandom64 >>= fun r => (sigH1Step₀ (h1Input sk m r)).run s >>= fun p1 =>
      let capA := P.compress (edBaseMul P (P.scalarFromBytesModOrder (clampScalar25519 sk)))
      let capR := P.compress (edBaseMul P (P.scalarFromWide p1.1))
      (roStep₀ (capR ++ capA ++ m)).run p1.2 >>= fun p2 => pure (xeddsaSignFromDigests P sk p1.1 p2.1, p2.2)

private def sigTrk₁ (P : Primitives) (sk : Bytes) : QueryImpl sigOracleSpec (StateT Hop1State ProbComp) :=
  fun (.sign m) => StateT.mk fun ((advC, sigC), bad) =>
    sampleRandom64 >>= fun r => sampleRandom64 >>= fun h1Digest =>
      let s₁ : Hop1State := match unionCache advC sigC (h1Input sk m r) with
        | some _ => ((advC, sigC), true)
        | none => ((advC, sigC.cacheQuery (h1Input sk m r) h1Digest), bad)
      let capA := P.compress (edBaseMul P (P.scalarFromBytesModOrder (clampScalar25519 sk)))
      let capR := P.compress (edBaseMul P (P.scalarFromWide h1Digest))
      (roStep₁ (capR ++ capA ++ m)).run s₁ >>= fun p2 => pure (xeddsaSignFromDigests P sk h1Digest p2.1, p2.2)

private abbrev impl₀_trk (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool) (sk : Bytes) :=
  mkRomImpl P ddh roStep₀ (sigTrk₀ P sk)
private abbrev impl₁_trk (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool) (sk : Bytes) :=
  mkRomImpl P ddh roStep₁ (sigTrk₁ P sk)

private theorem simulateQ_sha512RoImpl_xeddsaSignRo_run (P : Primitives) (sk m r : Bytes) (c : sha512RoSpec.QueryCache) :
    (simulateQ sha512RoImpl (xeddsaSignRo P sk m r)).run c =
      ((sha512RoImpl (h1Input sk m r)).run c >>= fun p1 =>
        let capA := P.compress (edBaseMul P (P.scalarFromBytesModOrder (clampScalar25519 sk)))
        let capR := P.compress (edBaseMul P (P.scalarFromWide p1.1))
        (sha512RoImpl (capR ++ capA ++ m)).run p1.2 >>= fun p2 =>
          pure (xeddsaSignFromDigests P sk p1.1 p2.1, p2.2)) := by
  unfold xeddsaSignRo h1Input xeddsaSignFromDigests
  simp [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map, StateT.run_bind]

private theorem roStep₀_proj_union (t : Bytes) (s : Hop1State) :
    Prod.map id (fun s' : Hop1State => unionCache s'.1.1 s'.1.2) <$> (roStep₀ t).run s =
      (sha512RoImpl t).run (unionCache s.1.1 s.1.2) := by
  rcases s with ⟨⟨advC, sigC⟩, bad⟩
  dsimp only [roStep₀, StateT.run_mk]
  cases hs : sigC t with
  | some v => rw [sha512RoImpl_run_some (v := v) (by simp [unionCache, hs])]; rfl
  | none => cases ha : advC t with
    | some v => rw [sha512RoImpl_run_some (v := v) (by simp [unionCache, hs, ha])]; rfl
    | none =>
      rw [sha512RoImpl_run_none (by simp [unionCache, hs, ha]), Functor.map_map]
      exact congrArg (· <$> sampleRandom64) (funext fun v => Prod.ext rfl (unionCache_cacheQuery_adv hs v))

private theorem sigH1Step₀_proj_union (t₁ : Bytes) (s : Hop1State) :
    Prod.map id (fun s' : Hop1State => unionCache s'.1.1 s'.1.2) <$> (sigH1Step₀ t₁).run s =
      (sha512RoImpl t₁).run (unionCache s.1.1 s.1.2) := by
  rcases s with ⟨⟨advC, sigC⟩, bad⟩
  dsimp only [sigH1Step₀, StateT.run_mk]
  cases hu : unionCache advC sigC t₁ with
  | some _ => rw [sha512RoImpl_run_some hu]; rfl
  | none =>
    rw [sha512RoImpl_run_none hu, Functor.map_map]
    exact congrArg (· <$> sampleRandom64) (funext fun v => Prod.ext rfl (unionCache_cacheQuery_sig advC sigC t₁ v))

private theorem evalDistEq_proj_impl₀_trk {α : Type} (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool) (sk : Bytes)
    (oa : OracleComp XeddsaRomOracleSpec α) :
    (fun z : α × Hop1State => (z.1, projNonH1 z.2.1.1)) <$> (simulateQ (impl₀_trk P ddh sk) oa).run ((∅, ∅), false) =ᵈ
      Prod.map id projNonH1 <$> (simulateQ (impl₀ P ddh sk) oa).run ∅ := by
  have hproj_step : ∀ q (s' : Hop1State),
      Prod.map id (fun s : Hop1State => unionCache s.1.1 s.1.2) <$> (impl₀_trk P ddh sk q).run s' =
        (impl₀ P ddh sk q).run (unionCache s'.1.1 s'.1.2) := by
    intro q s'
    rcases q with (((k | pq) | bs) | (sq | ⟨X, Y, Z⟩))
    · simp only [mkRomImpl_unif, QueryImpl.ofLift_apply, StateT.run_monadLift, map_bind, map_pure, Prod.map, id_eq]
    · exact OracleComp.map_run_simulateQ_eq_of_query_map_eq roStep₀ sha512RoImpl _ roStep₀_proj_union (primRoStep P pq) s'
    · exact roStep₀_proj_union bs s'
    · let .sign m := sq
      simp only [mkRomImpl_sig, sigTrk₀, sigRoImpl₀, StateT.run_mk, StateT.run_bind, StateT.run_monadLift,
        monadLift_self, bind_assoc, pure_bind]
      rw [map_bind]
      refine congrArg _ (funext fun r => ?_)
      rw [simulateQ_sha512RoImpl_xeddsaSignRo_run, map_bind, ← sigH1Step₀_proj_union (h1Input sk m r) s', bind_map_left]
      refine congrArg _ (funext fun p1 => ?_)
      dsimp only [Prod.map, id_eq]; rw [map_bind, ← roStep₀_proj_union _ p1.2, bind_map_left]; congr 1
    · simp [mkRomImpl_ddh, ddhStateImpl]
  have hro1 : ∀ t (st : Hop1State), (∀ k, (st.1.2 k).isSome = true → isH1 k = true) →
      ∀ z ∈ support ((roStep₀ t).run st), ∀ k, (z.2.1.2 k).isSome = true → isH1 k = true := by
    intro t ⟨⟨advC, sigC⟩, bad⟩ hst z hz
    dsimp only [roStep₀, StateT.run_mk] at hz
    cases h1 : sigC t <;> rw [h1] at hz
    · cases h2 : advC t <;> rw [h2] at hz <;> supp_solve
    · supp_solve
  have hinv : ∀ z ∈ support ((simulateQ (impl₀_trk P ddh sk) oa).run ((∅, ∅), false)),
      ∀ k, (z.2.1.2 k).isSome = true → isH1 k = true :=
    OracleComp.ProgramLogic.Relational.forall_mem_support_simulateQ_run_of_bad (impl₀_trk P ddh sk)
      (fun st => ∀ k, (st.1.2 k).isSome = true → isH1 k = true)
      (mkRomImpl_step_preserves P ddh roStep₀ (sigTrk₀ P sk) _ hro1 fun m ⟨⟨advC, sigC⟩, bad⟩ hst z hz => by
        dsimp only [sigTrk₀, StateT.run_mk] at hz
        rw [mem_support_bind_iff] at hz; obtain ⟨r, _, hz⟩ := hz
        rw [mem_support_bind_iff] at hz; obtain ⟨p1, hp1, hz⟩ := hz
        rw [mem_support_bind_iff] at hz; obtain ⟨p2, hp2, hz⟩ := hz
        rw [mem_support_pure_iff] at hz; subst hz
        refine hro1 _ p1.2 (fun k hk => ?_) p2 hp2
        dsimp only [sigH1Step₀, StateT.run_mk] at hp1
        cases hu : unionCache advC sigC (h1Input sk m r) <;> rw [hu] at hp1
        · supp_norm
          by_cases hkt : k = h1Input sk m r
          · subst hkt; exact h1Input_isH1 sk m r
          · rw [QueryCache.cacheQuery_of_ne _ _ hkt] at hk; exact hst k hk
        · rw [mem_support_pure_iff] at hp1; subst hp1; exact hst k hk) oa (fun _ h => by cases h)
  refine EvalDistEq.of_forall_prEvent_eq fun p => ?_
  have hproj := OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ (fun s' : Hop1State => unionCache s'.1.1 s'.1.2)
    hproj_step oa ((∅, ∅), false)
  rw [show unionCache ∅ ∅ = ∅ by ext; rfl] at hproj
  rw [← hproj, Functor.map_map, prEvent_map, prEvent_map]
  exact prEvent_congr_of_support _ _ _ fun z hz => iff_of_eq (congrArg p (Prod.ext rfl (projNonH1_unionCache (hinv z hz)).symm))

private theorem roStep₁_proj_adv (t : Bytes) (s : Hop1State) :
    Prod.map id (fun s' : Hop1State => s'.1.1) <$> (roStep₁ t).run s = (sha512RoImpl t).run s.1.1 := by
  rcases s with ⟨⟨advC, sigC⟩, bad⟩; dsimp only [roStep₁, StateT.run_mk]; rw [Functor.map_map]; exact id_map _

private theorem evalDistEq_proj_impl₁_trk {α : Type} (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool) (sk : Bytes)
    (oa : OracleComp XeddsaRomOracleSpec α) (s : Hop1State) :
    Prod.map id (fun s' : Hop1State => s'.1.1) <$> (simulateQ (impl₁_trk P ddh sk) oa).run s =ᵈ
      (simulateQ (impl₁ P ddh sk) oa).run s.1.1 := by
  have hstep (q : XeddsaRomOracleSpec.Domain) (st : Hop1State) :
      Prod.map id (fun s' : Hop1State => s'.1.1) <$> (impl₁_trk P ddh sk q).run st =ᵈ (impl₁ P ddh sk q).run st.1.1 := by
    rcases q with (((n | pq) | bs) | (sq | ⟨X, Y, Z⟩))
    · simp only [mkRomImpl_unif, QueryImpl.ofLift_apply, StateT.run_monadLift, map_bind, map_pure, Prod.map, id_eq]; rfl
    · simp only [mkRomImpl_prim, OracleComp.map_run_simulateQ_eq_of_query_map_eq roStep₁ sha512RoImpl _ roStep₁_proj_adv
        (primRoStep P pq) st]; rfl
    · simp only [mkRomImpl_ro]; rw [roStep₁_proj_adv]
    · let .sign m := sq
      rcases st with ⟨⟨advC, sigC⟩, bad⟩
      simp only [mkRomImpl_sig, sigTrk₁, sigRoImpl₁, StateT.run_mk]
      rw [map_bind]
      have hconst (r : Bytes) :
          Prod.map id (fun s' : Hop1State => s'.1.1) <$> (sampleRandom64 >>= fun h1Digest =>
            let s₁ : Hop1State := match unionCache advC sigC (h1Input sk m r) with
              | some _ => ((advC, sigC), true) | none => ((advC, sigC.cacheQuery (h1Input sk m r) h1Digest), bad)
            (roStep₁ (P.compress (edBaseMul P (P.scalarFromWide h1Digest)) ++
              P.compress (edBaseMul P (P.scalarFromBytesModOrder (clampScalar25519 sk))) ++ m)).run s₁ >>= fun p2 =>
              pure (xeddsaSignFromDigests P sk h1Digest p2.1, p2.2)) =
          (sampleRandom64 >>= fun h1Digest =>
            (sha512RoImpl (P.compress (edBaseMul P (P.scalarFromWide h1Digest)) ++
              P.compress (edBaseMul P (P.scalarFromBytesModOrder (clampScalar25519 sk))) ++ m)).run advC >>= fun p2 =>
              pure (xeddsaSignFromDigests P sk h1Digest p2.1, p2.2)) := by
        rw [map_bind]
        refine congrArg _ (funext fun h1Digest => ?_)
        dsimp only
        set s₁ : Hop1State := match unionCache advC sigC (h1Input sk m r) with
          | some _ => ((advC, sigC), true) | none => ((advC, sigC.cacheQuery (h1Input sk m r) h1Digest), bad)
        have hs1 : s₁.1.1 = advC := by dsimp only [s₁]; cases unionCache advC sigC (h1Input sk m r) <;> rfl
        conv_rhs => rw [← hs1, ← roStep₁_proj_adv _ s₁]
        rw [bind_map_left, map_bind]; congr 1
      simp_rw [hconst]
      let : MeasurableSpace (XeddsaRomOracleSpec.Range (.inr (.inl (.sign m))) × sha512RoSpec.QueryCache) := ⊤
      exact EvalDistEq.of_evalDist_eq (OracleComp.evalDist_bind_const sampleRandom64 _)
    · rfl
  induction oa using OracleComp.inductionOn generalizing s with
  | pure _ => simp only [simulateQ_pure, StateT.run_pure, map_pure]; rfl
  | query_bind q cont ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind, map_bind]
    refine (EvalDistEq.bind EvalDistEq.rfl fun us : XeddsaRomOracleSpec.Range q × Hop1State => ih us.1 us.2).trans ?_
    rw [show ((impl₁_trk P ddh sk q).run s >>= fun us => (simulateQ (impl₁ P ddh sk) (cont us.1)).run us.2.1.1) =
      ((Prod.map id (fun s' : Hop1State => s'.1.1) <$> (impl₁_trk P ddh sk q).run s) >>= fun uc =>
        (simulateQ (impl₁ P ddh sk) (cont uc.1)).run uc.2) by rw [bind_map_left]; rfl]
    exact EvalDistEq.bind (hstep q s) fun _ => EvalDistEq.rfl

private theorem roStep₀_mono : ∀ t (s : Hop1State), s.2 = true → ∀ z ∈ support ((roStep₀ t).run s), z.2.2 = true := by
  rintro t ⟨⟨advC, sigC⟩, _⟩ rfl z hz
  dsimp only [roStep₀, StateT.run_mk] at hz
  cases h1 : sigC t <;> rw [h1] at hz
  · cases h2 : advC t <;> rw [h2] at hz <;> supp_solve
  · supp_solve

private theorem roStep₁_mono : ∀ t (s : Hop1State), s.2 = true → ∀ z ∈ support ((roStep₁ t).run s), z.2.2 = true := by
  rintro t ⟨⟨advC, sigC⟩, _⟩ rfl z hz; supp_solve [roStep₁]

private theorem roStep_agree : ∀ t (s : Hop1State), ¬ s.2 = true → ∀ q : Bytes × Hop1State → Prop,
    Pr{let z ← (roStep₀ t).run s}[q z ∧ ¬ z.2.2 = true] = Pr{let z ← (roStep₁ t).run s}[q z ∧ ¬ z.2.2 = true] := by
  intro t ⟨⟨advC, sigC⟩, bad⟩ hb q
  have hb0 := Bool.eq_false_iff.mpr hb; subst hb0
  dsimp only [roStep₀, roStep₁, StateT.run_mk]
  cases hs : sigC t with
  | some _ =>
    rw [prEvent_eq_zero_of_forall_mem_support _ _ (fun _ hz h => by supp_solve),
      prEvent_eq_zero_of_forall_mem_support _ _ (fun _ hz h => by supp_solve)]
  | none =>
    simp only [Option.isSome_none, Bool.or_false]
    cases ha : advC t with
    | some _ => rw [sha512RoImpl_run_some ha]; rfl
    | none => rw [sha512RoImpl_run_none ha, Functor.map_map]; rfl

private theorem impl₀_trk_mono (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool) (sk : Bytes) :
    ∀ q (s : Hop1State), s.2 = true → ∀ z ∈ support ((impl₀_trk P ddh sk q).run s), z.2.2 = true :=
  mkRomImpl_step_preserves P ddh roStep₀ (sigTrk₀ P sk) (·.2 = true) roStep₀_mono fun m ⟨⟨advC, sigC⟩, _⟩ hb z hz => by
    dsimp only at hb; subst hb
    dsimp only [sigTrk₀, StateT.run_mk] at hz
    rw [mem_support_bind_iff] at hz; obtain ⟨r, _, hz⟩ := hz
    rw [mem_support_bind_iff] at hz; obtain ⟨p1, hp1, hz⟩ := hz
    rw [mem_support_bind_iff] at hz; obtain ⟨p2, hp2, hz⟩ := hz
    rw [mem_support_pure_iff] at hz; subst hz
    refine roStep₀_mono _ p1.2 ?_ p2 hp2
    dsimp only [sigH1Step₀, StateT.run_mk] at hp1
    cases hu : unionCache advC sigC (h1Input sk m r) <;> rw [hu] at hp1 <;> supp_solve

private theorem impl₁_trk_mono (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool) (sk : Bytes) :
    ∀ q (s : Hop1State), s.2 = true → ∀ z ∈ support ((impl₁_trk P ddh sk q).run s), z.2.2 = true :=
  mkRomImpl_step_preserves P ddh roStep₁ (sigTrk₁ P sk) (·.2 = true) roStep₁_mono fun m ⟨⟨advC, sigC⟩, _⟩ hb z hz => by
    dsimp only at hb; subst hb
    dsimp only [sigTrk₁, StateT.run_mk] at hz
    rw [mem_support_bind_iff] at hz; obtain ⟨r, _, hz⟩ := hz
    rw [mem_support_bind_iff] at hz; obtain ⟨h1, _, hz⟩ := hz
    rw [mem_support_bind_iff] at hz; obtain ⟨p2, hp2, hz⟩ := hz
    rw [mem_support_pure_iff] at hz; subst hz
    exact roStep₁_mono _ _ (by cases unionCache advC sigC (h1Input sk m r) <;> rfl) p2 hp2

private theorem impl_trk_agree (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool) (sk : Bytes) :
    ∀ q (s : Hop1State), ¬ s.2 = true → ∀ ev : XeddsaRomOracleSpec.Range q × Hop1State → Prop,
      Pr{let z ← (impl₀_trk P ddh sk q).run s}[ev z ∧ ¬ z.2.2 = true] =
        Pr{let z ← (impl₁_trk P ddh sk q).run s}[ev z ∧ ¬ z.2.2 = true] := by
  intro q s hbad ev
  rcases q with (((n | pq) | bs) | (sq | ⟨X, Y, Z⟩))
  · rfl
  · exact OracleComp.ProgramLogic.Relational.prEvent_simulateQ_run_and_not_bad_eq roStep₀ roStep₁ (·.2 = true)
      roStep_agree roStep₀_mono roStep₁_mono (primRoStep P pq) s ev
  · exact roStep_agree bs s hbad ev
  · let .sign m := sq
    rcases s with ⟨⟨advC, sigC⟩, bad⟩
    have hb0 := Bool.eq_false_iff.mpr hbad; subst hb0
    simp only [mkRomImpl_sig, sigTrk₀, sigTrk₁, StateT.run_mk]
    rw [map_bind, map_bind]
    refine OracleComp.prEvent_bind_congr_of_support sampleRandom64 _ _ fun r _ => ?_
    dsimp only [sigH1Step₀, StateT.run_mk]
    cases hu : unionCache advC sigC (h1Input sk m r) with
    | some _ =>
      dsimp only
      rw [pure_bind,
        prEvent_eq_zero_of_forall_mem_support _ _ (fun _ hz h => by supp_norm; exact Bool.false_ne_true (h.2.symm.trans (roStep₀_mono _ _ rfl _ ‹_›))),
        prEvent_eq_zero_of_forall_mem_support _ _ (fun _ hz h => by supp_norm; exact Bool.false_ne_true (h.2.symm.trans (roStep₁_mono _ _ rfl _ ‹_›)))]
    | none =>
      dsimp only; rw [bind_map_left, map_bind, map_bind]
      refine OracleComp.prEvent_bind_congr_of_support sampleRandom64 _ _ fun h1Digest _ => by
        simpa only [prEvent_norm] using roStep_agree _ ((advC, sigC.cacheQuery (h1Input sk m r) h1Digest), false)
          Bool.false_ne_true (fun p2 => ev (xeddsaSignFromDigests P sk h1Digest p2.1, p2.2))
  · rfl

private abbrev LogState : Type := sha512RoSpec.QueryCache × Finset Bytes × List Bytes

private def roLog : QueryImpl sha512RoSpec (StateT LogState ProbComp) :=
  fun t => StateT.mk fun (advC, dom, msgs) =>
    (fun p : Bytes × sha512RoSpec.QueryCache => (p.1, (p.2, Insert.insert t dom, msgs))) <$> (sha512RoImpl t).run advC

private def sigLog (P : Primitives) (sk : Bytes) : QueryImpl sigOracleSpec (StateT LogState ProbComp) :=
  fun (.sign m) => StateT.mk fun (advC, dom, msgs) =>
    sampleRandom64 >>= fun h1Digest =>
      let t₂ := P.compress (edBaseMul P (P.scalarFromWide h1Digest)) ++
        P.compress (edBaseMul P (P.scalarFromBytesModOrder (clampScalar25519 sk))) ++ m
      (sha512RoImpl t₂).run advC >>= fun p2 =>
        pure (xeddsaSignFromDigests P sk h1Digest p2.1, (p2.2, Insert.insert t₂ dom, msgs ++ [m]))

private abbrev impl₁_log (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool) (sk : Bytes) :=
  mkRomImpl P ddh roLog (sigLog P sk)

private theorem sha512RoImpl_dom_step {t : Bytes} {advC : sha512RoSpec.QueryCache} {dom : Finset Bytes}
    (hdom : ∀ k, (advC k).isSome = true → k ∈ dom) {p : Bytes × sha512RoSpec.QueryCache}
    (hp : p ∈ support ((sha512RoImpl t).run advC)) :
    ∀ k, (p.2 k).isSome = true → k ∈ Insert.insert t dom := by
  intro k hk
  cases hc : advC t with
  | some _ => rw [sha512RoImpl_run_some hc] at hp; supp_norm; exact Finset.mem_insert_of_mem (hdom k hk)
  | none =>
    rw [sha512RoImpl_run_none hc] at hp; supp_norm
    by_cases hkt : k = t
    · subst hkt; exact Finset.mem_insert_self _ _
    · rw [QueryCache.cacheQuery_of_ne _ _ hkt] at hk; exact Finset.mem_insert_of_mem (hdom k hk)

private theorem roLog_msgs {β : Type} (sub : OracleComp sha512RoSpec β) (advC : sha512RoSpec.QueryCache)
    (dom : Finset Bytes) (msgs₀ : List Bytes) :
    (simulateQ roLog sub).run (advC, dom, msgs₀) =
      (fun p : β × LogState => (p.1, (p.2.1, p.2.2.1, msgs₀ ++ p.2.2.2))) <$> (simulateQ roLog sub).run (advC, dom, []) := by
  induction sub using OracleComp.inductionOn generalizing advC dom with
  | pure _ => simp [simulateQ_pure]
  | query_bind t _ ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind, map_bind, roLog, StateT.run_mk, bind_map_left]
    exact congrArg _ (funext fun p => ih p.1 p.2 (Insert.insert t dom))

private theorem run_impl₁_log_msgs {α : Type} (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool) (sk : Bytes)
    (oa : OracleComp XeddsaRomOracleSpec α) (advC : sha512RoSpec.QueryCache) (dom : Finset Bytes) (msgs₀ : List Bytes) :
    (simulateQ (impl₁_log P ddh sk) oa).run (advC, dom, msgs₀) =
      (fun p : α × LogState => (p.1, (p.2.1, p.2.2.1, msgs₀ ++ p.2.2.2))) <$>
        (simulateQ (impl₁_log P ddh sk) oa).run (advC, dom, []) := by
  induction oa using OracleComp.inductionOn generalizing advC dom msgs₀ with
  | pure _ => simp [simulateQ_pure]
  | query_bind q _ ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind, map_bind]
    rcases q with (((n | pq) | bs) | (sq | ⟨X, Y, Z⟩))
    · simp only [mkRomImpl_unif, QueryImpl.ofLift_apply, StateT.run_monadLift, bind_assoc, pure_bind]
      exact congrArg _ (funext fun u => ih u advC dom msgs₀)
    · simp only [mkRomImpl_prim]; rw [roLog_msgs (primRoStep P pq) advC dom msgs₀, bind_map_left]
      refine congrArg _ (funext fun ⟨u, advC', dom', msgs'⟩ => ?_)
      dsimp only; rw [ih u advC' dom' (msgs₀ ++ msgs'), ih u advC' dom' msgs', Functor.map_map]
      exact congrArg (· <$> _) (funext fun _ => by simp [List.append_assoc])
    · simp only [mkRomImpl_ro, roLog, StateT.run_mk, bind_map_left]
      exact congrArg _ (funext fun p => ih p.1 p.2 (Insert.insert bs dom) msgs₀)
    · let .sign m := sq
      simp only [mkRomImpl_sig, sigLog, StateT.run_mk, bind_assoc, pure_bind, List.nil_append]
      refine congrArg _ (funext fun _ => congrArg _ (funext fun p => ?_))
      rw [ih _ p.2 _ (msgs₀ ++ [m]), ih _ p.2 _ [m], Functor.map_map]
      exact congrArg (· <$> _) (funext fun _ => by simp [List.append_assoc])
    · simp only [mkRomImpl_ddh, ddhStateImpl, StateT.run_pure, pure_bind]
      exact ih (ddh X Y Z) advC dom msgs₀

private theorem impl₁_log_dom_subset {α : Type} (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool) (sk : Bytes)
    (oa : OracleComp XeddsaRomOracleSpec α) (s : LogState) (hs : ∀ k, (s.1 k).isSome = true → k ∈ s.2.1) :
    ∀ z ∈ support ((simulateQ (impl₁_log P ddh sk) oa).run s),
      s.2.1 ⊆ z.2.2.1 ∧ (∀ k, (z.2.1 k).isSome = true → k ∈ z.2.2.1) := by
  have hro1 : ∀ t (st : LogState), (∀ k, (st.1 k).isSome = true → k ∈ st.2.1) →
      ∀ z ∈ support ((roLog t).run st), st.2.1 ⊆ z.2.2.1 ∧ (∀ k, (z.2.1 k).isSome = true → k ∈ z.2.2.1) := by
    intro t ⟨advC, dom, msgs⟩ hst z hz
    supp_norm [roLog]; exact ⟨Finset.subset_insert t dom, sha512RoImpl_dom_step hst ‹_›⟩
  have hro : ∀ {β : Type} (sub : OracleComp sha512RoSpec β) (st : LogState),
      (∀ k, (st.1 k).isSome = true → k ∈ st.2.1) →
      ∀ z ∈ support ((simulateQ roLog sub).run st), st.2.1 ⊆ z.2.2.1 ∧ (∀ k, (z.2.1 k).isSome = true → k ∈ z.2.2.1) := by
    intro β sub
    induction sub using OracleComp.inductionOn with
    | pure _ => intro st hst z hz; supp_norm [simulateQ_pure]; exact ⟨Finset.Subset.refl _, hst⟩
    | query_bind t _ ih =>
      intro st hst z hz; supp_norm [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
      obtain ⟨h1, h2⟩ := hro1 t st hst _ ‹_›
      obtain ⟨h3, h4⟩ := ih _ _ h2 z ‹_›
      exact ⟨h1.trans h3, h4⟩
  induction oa using OracleComp.inductionOn generalizing s with
  | pure _ => intro z hz; supp_norm [simulateQ_pure]; exact ⟨Finset.Subset.refl _, hs⟩
  | query_bind q _ ih =>
    intro z hz; supp_norm [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
    rename_i u st₁ hus hz'
    have hstep : s.2.1 ⊆ st₁.2.1 ∧ (∀ k, (st₁.1 k).isSome = true → k ∈ st₁.2.1) := by
      rcases q with (((n | pq) | bs) | (sq | ⟨X, Y, Z⟩))
      · supp_norm [mkRomImpl_unif]; exact ⟨Finset.Subset.refl _, hs⟩
      · exact hro (primRoStep P pq) s hs (u, st₁) hus
      · exact hro1 bs s hs (u, st₁) hus
      · rcases s with ⟨advC, dom, msgs⟩
        supp_norm [mkRomImpl_sig, sigLog]; exact ⟨Finset.subset_insert _ dom, sha512RoImpl_dom_step hs ‹_›⟩
      · supp_norm [mkRomImpl_ddh, ddhStateImpl]; exact ⟨Finset.Subset.refl _, hs⟩
    obtain ⟨h3, h4⟩ := ih u st₁ hstep.2 z hz'
    exact ⟨hstep.1.trans h3, h4⟩

private theorem impl₁_log_card_bounds {α : Type} (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool) (sk : Bytes)
    (oa : OracleComp XeddsaRomOracleSpec α) {qS qH : ℕ}
    (hqS : oa.IsQueryBoundP (fun q => isRomSigChalQuery q = true) qS)
    (hqH : oa.IsQueryBoundP (fun q => isRomGrowthQuery q = true) qH) (s : LogState) :
    ∀ z ∈ support ((simulateQ (impl₁_log P ddh sk) oa).run s),
      z.2.2.1.card ≤ s.2.1.card + 2 * qH + qS ∧ z.2.2.2.length ≤ s.2.2.length + qS := by
  have hro1 (t : Bytes) (st : LogState) (z : Bytes × LogState) (hz : z ∈ support ((roLog t).run st)) :
      z.2.2.1.card ≤ st.2.1.card + 1 ∧ z.2.2.2.length = st.2.2.length := by
    rcases st with ⟨_, dom, _⟩; supp_norm [roLog]; exact Finset.card_insert_le t dom
  induction oa using OracleComp.inductionOn generalizing qS qH s with
  | pure _ => intro z hz; supp_norm [simulateQ_pure]; omega
  | query_bind q _ ih =>
    rw [isQueryBoundP_query_bind_iff] at hqS hqH
    intro z hz; supp_norm [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
    rename_i u st₁ hus hz'
    have htail := ih u (hqS.2 u) (hqH.2 u) st₁ z hz'
    rcases q with (((n | pq) | bs) | (sq | ⟨X, Y, Z⟩))
    · supp_norm [mkRomImpl_unif]
      simpa [isRomSigChalQuery, isRomGrowthQuery, isRomDirectRoQuery, isRomPrimVerifyQuery, isRomPrimSigSignQuery] using htail
    · cases pq with
      | sigSign sk' m' r' =>
        have hposH := hqH.1.resolve_left (by simp [isRomGrowthQuery, isRomPrimSigSignQuery])
        simp only [isRomSigChalQuery, isRomGrowthQuery, isRomPrimSigSignQuery, Bool.or_true, ↓reduceIte, Bool.false_eq_true] at htail
        change (u, st₁) ∈ support ((simulateQ roLog (xeddsaSignRo P sk' m' r')).run s) at hus
        unfold xeddsaSignRo at hus
        simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
          simulateQ_pure, StateT.run_bind, StateT.run_pure, mem_support_bind_iff, mem_support_pure_iff] at hus
        obtain ⟨p1, hp1, p2, hp2, hlast⟩ := hus
        have hs1 := hro1 _ s p1 hp1; have hs2 := hro1 _ p1.2 p2 hp2
        have : st₁ = p2.2 := (Prod.mk.inj hlast).2; subst this; omega
      | sigVerify pk' m' sg' =>
        have hposH := hqH.1.resolve_left (by simp [isRomGrowthQuery, isRomPrimVerifyQuery])
        simp only [isRomSigChalQuery, isRomGrowthQuery, isRomPrimVerifyQuery, Bool.or_true, Bool.true_or, ↓reduceIte, Bool.false_eq_true] at htail
        change (u, st₁) ∈ support ((simulateQ roLog (xeddsaVerifyRo P pk' m' sg')).run s) at hus
        unfold xeddsaVerifyRo at hus
        split at hus
        · dsimp only at hus; cases hmont : P.montToEd pk' ((sg'.getD 63 0 &&& 128) >>> 7) <;> rw [hmont] at hus
          · supp_norm [simulateQ_pure]; omega
          · supp_norm [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map, simulateQ_pure]
            have := hro1 _ s _ ‹_›; dsimp only at this; omega
        · supp_norm [simulateQ_pure]; omega
      | _ =>
        supp_norm [mkRomImpl_prim, primRoStep, simulateQ_pure]
        simpa [isRomSigChalQuery, isRomGrowthQuery, isRomDirectRoQuery, isRomPrimVerifyQuery, isRomPrimSigSignQuery] using htail
    · have hposH := hqH.1.resolve_left (by simp [isRomGrowthQuery, isRomDirectRoQuery])
      simp only [isRomSigChalQuery, isRomGrowthQuery, isRomDirectRoQuery, Bool.true_or, ↓reduceIte, Bool.false_eq_true] at htail
      have := hro1 bs s (u, st₁) hus; dsimp only at this; omega
    · let .sign m := sq
      have hposS := hqS.1.resolve_left (by simp [isRomSigChalQuery])
      simp only [isRomSigChalQuery, isRomGrowthQuery, isRomDirectRoQuery, isRomPrimVerifyQuery,
        isRomPrimSigSignQuery, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at htail
      rcases s with ⟨advC, dom, msgs⟩
      supp_norm [mkRomImpl_sig, sigLog]
      have hle := htail.1.trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ dom) _) _)
      simp only [List.length_append, List.length_singleton] at htail ⊢; exact ⟨by omega, by omega⟩
    · supp_norm [mkRomImpl_ddh, ddhStateImpl]
      simpa [isRomSigChalQuery, isRomGrowthQuery, isRomDirectRoQuery, isRomPrimVerifyQuery, isRomPrimSigSignQuery] using htail

private def evalNoncesDom (sk : Bytes) (dom : Finset Bytes) : List Bytes → List Bytes → ProbComp Bool
  | _, [] => pure false
  | seen, m :: ms => do
    let r ← sampleRandom64
    let t₁ := h1Input sk m r
    let restBad ← evalNoncesDom sk dom (t₁ :: seen) ms
    return (decide (t₁ ∈ dom) || decide (t₁ ∈ seen) || restBad)

private theorem prEvent_sampleRandom64_mem_finset_le (sk m : Bytes) (F : Finset Bytes) :
    Pr{let r ← sampleRandom64}[h1Input sk m r ∈ F] ≤ (F.card : ℝ≥0∞) * ((2 ^ 512 : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert y F' hy ih =>
    have hle : Pr{let r ← sampleRandom64}[h1Input sk m r ∈ Insert.insert y F'] ≤
        Pr{let r ← sampleRandom64}[h1Input sk m r = y] + Pr{let r ← sampleRandom64}[h1Input sk m r ∈ F'] :=
      (prEvent_congr_of_support _ _ _ fun _ _ => by simp [Finset.mem_insert]).trans_le (prEvent_or_le _ _ _)
    calc _ ≤ ((2 ^ 512 : ℕ) : ℝ≥0∞)⁻¹ + (F'.card : ℝ≥0∞) * ((2 ^ 512 : ℕ) : ℝ≥0∞)⁻¹ :=
          hle.trans (add_le_add (prEvent_sampleRandom64_inj_eq_le (h1Input_inj_on_64 sk m) y) ih)
      _ = _ := by rw [Finset.card_insert_of_notMem hy]; push_cast; ring

private theorem prEvent_evalNoncesDom_le (sk : Bytes) (dom : Finset Bytes) :
    ∀ (seen ms : List Bytes),
      Pr{let e ← evalNoncesDom sk dom seen ms}[e = true] ≤
        (ms.length : ℝ≥0∞) * (((dom.card + seen.length + ms.length : ℕ) : ℝ≥0∞) * ((2 ^ 512 : ℕ) : ℝ≥0∞)⁻¹) := by
  classical
  intro seen ms
  induction ms generalizing seen with
  | nil => simp [evalNoncesDom]
  | cons m ms ih =>
    unfold evalNoncesDom
    set forb := dom ∪ seen.toFinset
    have hforb_card : forb.card ≤ dom.card + seen.length :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left (List.toFinset_card_le seen) _)
    let : MeasurableSpace Bytes := ⊤
    have : IsProbabilityMeasure 𝒟[sampleRandom64] := ⟨evalDist_apply_univ_eq_one _⟩
    rw [prEvent_bind_eq_lintegral_of_discrete]
    calc _ ≤ ∫⁻ r, ((if h1Input sk m r ∈ forb then (1 : ℝ≥0∞) else 0) +
            (ms.length : ℝ≥0∞) * (((dom.card + (seen.length + 1) + ms.length : ℕ) : ℝ≥0∞) *
              ((2 ^ 512 : ℕ) : ℝ≥0∞)⁻¹)) ∂𝒟[sampleRandom64] :=
          lintegral_mono fun r => by
            simp only [prEvent_norm]
            split_ifs with hmem
            · exact (prEvent_le_one _).trans le_self_add
            · rw [zero_add]
              have h1 : decide (h1Input sk m r ∈ dom) = false := decide_eq_false (fun h => hmem (Finset.mem_union_left _ h))
              have h2 : decide (h1Input sk m r ∈ seen) = false :=
                decide_eq_false (fun h => hmem (Finset.mem_union_right _ (List.mem_toFinset.mpr h)))
              simpa only [h1, h2, Bool.or_self, Bool.false_or, List.length_cons] using ih (h1Input sk m r :: seen)
      _ = Pr{let r ← sampleRandom64}[h1Input sk m r ∈ forb] +
            (ms.length : ℝ≥0∞) * (((dom.card + (seen.length + 1) + ms.length : ℕ) : ℝ≥0∞) * ((2 ^ 512 : ℕ) : ℝ≥0∞)⁻¹) := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
            prEvent_eq_evalDist_of_discrete, ← lintegral_indicator_one MeasurableSet.of_discrete]
          exact congrArg (· + _) (lintegral_congr fun r => by by_cases hr : h1Input sk m r ∈ forb <;> simp [hr])
      _ ≤ (forb.card : ℝ≥0∞) * ((2 ^ 512 : ℕ) : ℝ≥0∞)⁻¹ + _ :=
          add_le_add (prEvent_sampleRandom64_mem_finset_le sk m forb) le_rfl
      _ ≤ ((dom.card + seen.length + (ms.length + 1) : ℕ) : ℝ≥0∞) * ((2 ^ 512 : ℕ) : ℝ≥0∞)⁻¹ +
            (ms.length : ℝ≥0∞) * (((dom.card + seen.length + (ms.length + 1) : ℕ) : ℝ≥0∞) * ((2 ^ 512 : ℕ) : ℝ≥0∞)⁻¹) := by
          rw [show dom.card + (seen.length + 1) + ms.length = dom.card + seen.length + (ms.length + 1) by omega]
          gcongr; omega
      _ = _ := by simp only [List.length_cons]; push_cast; ring

private theorem roLog_dom {β : Type} (sub : OracleComp sha512RoSpec β) (advC : sha512RoSpec.QueryCache)
    (dom₀ : Finset Bytes) :
    (simulateQ roLog sub).run (advC, dom₀, []) =
      (fun p : β × LogState => (p.1, (p.2.1, dom₀ ∪ p.2.2.1, p.2.2.2))) <$> (simulateQ roLog sub).run (advC, ∅, []) := by
  induction sub using OracleComp.inductionOn generalizing advC dom₀ with
  | pure _ => simp [simulateQ_pure]
  | query_bind t _ ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind, map_bind, roLog, StateT.run_mk, bind_map_left]
    refine congrArg _ (funext fun p => ?_)
    rw [ih p.1 p.2 (Insert.insert t dom₀), ih p.1 p.2 (Insert.insert t ∅), Functor.map_map]
    refine congrArg (· <$> _) (funext fun _ => Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl)))
    ext x; simp only [Finset.mem_insert, Finset.mem_union]; tauto

private theorem roStep₁_eq_map_roLog {β : Type} (sub : OracleComp sha512RoSpec β)
    (advC sigC : sha512RoSpec.QueryCache) (bad : Bool) :
    (simulateQ roStep₁ sub).run ((advC, sigC), bad) =
      (fun p : β × LogState => (p.1, ((p.2.1, sigC), bad || decide (∃ k ∈ p.2.2.1, (sigC k).isSome = true)))) <$>
        (simulateQ roLog sub).run (advC, ∅, []) := by
  induction sub using OracleComp.inductionOn generalizing advC bad with
  | pure _ => simp [simulateQ_pure]
  | query_bind t _ ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind, map_bind, roStep₁, roLog, StateT.run_mk, bind_map_left]
    refine congrArg _ (funext fun p => ?_)
    rw [ih p.1 p.2 (bad || (sigC t).isSome), roLog_dom _ p.2 (Insert.insert t ∅), Functor.map_map]
    refine congrArg (· <$> _) (funext fun z => Prod.ext rfl (Prod.ext rfl ?_))
    dsimp only
    cases hb : bad <;> cases hst : (sigC t).isSome <;>
      by_cases hex : ∃ k ∈ z.2.2.1, (sigC k).isSome = true <;> simp_all [Finset.mem_insert]

private theorem prEvent_bad_le_evalNonces {α : Type} (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool) (sk : Bytes)
    (oa : OracleComp XeddsaRomOracleSpec α) :
    ∀ (advC sigC : sha512RoSpec.QueryCache) (bad : Bool) (dom : Finset Bytes) (seen : List Bytes),
      (∀ k, (advC k).isSome = true → k ∈ dom) → (∀ k, (sigC k).isSome = true → k ∈ seen) →
      Pr{let z ← (simulateQ (impl₁_trk P ddh sk) oa).run ((advC, sigC), bad)}[z.2.2 = true] ≤
        Pr{let p ← (simulateQ (impl₁_log P ddh sk) oa).run (advC, dom, []);
           let e ← evalNoncesDom sk p.2.2.1 seen p.2.2.2}[bad = true ∨ (∃ k ∈ seen, k ∈ p.2.2.1) ∨ e = true] := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _ bad _ _ _ _; simp only [simulateQ_pure, StateT.run_pure, evalNoncesDom, prEvent_norm]; cases bad <;> simp
  | query_bind q cont ih =>
    intro advC sigC bad dom seen hdom hseen
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map, StateT.run_bind]
    rcases q with (((n | pq) | bs) | (sq | ⟨X, Y, Z⟩))
    · simp only [mkRomImpl_unif, QueryImpl.ofLift_apply, StateT.run_monadLift, prEvent_norm, bind_assoc]
      exact OracleComp.prEvent_bind_mono_of_support _ _ _ fun u _ => by
        simpa only [prEvent_norm, bind_assoc, pure_bind] using ih u advC sigC bad dom seen hdom hseen
    · simp only [mkRomImpl_prim, prEvent_norm, bind_assoc]
      rw [roStep₁_eq_map_roLog, roLog_dom (dom₀ := dom), bind_map_left, bind_map_left]
      refine OracleComp.prEvent_bind_mono_of_support _ _ _ fun w hw => ?_
      have hw_dom := impl₁_log_dom_subset P ddh sk (liftM (XeddsaRomOracleSpec.query (.inl (.inl (.inr pq)))))
        (advC, dom, []) hdom (w.1, (w.2.1, dom ∪ w.2.2.1, w.2.2.2)) (by
          simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map, mkRomImpl_prim]
          rw [roLog_dom (dom₀ := dom), support_map]; exact ⟨w, hw, rfl⟩)
      have hmsgs0 : w.2.2.2 = [] := List.eq_nil_of_length_eq_zero (by
        have hb := impl₁_log_card_bounds P ddh sk (liftM (XeddsaRomOracleSpec.query (.inl (.inl (.inr pq)))))
          (qS := 0) (qH := 1) (by rw [isQueryBoundP_query_iff]; simp [isRomSigChalQuery])
          (by rw [isQueryBoundP_query_iff]; intro _; omega) (advC, ∅, []) w
          (by simpa [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map] using hw)
        simpa using hb.2)
      rw [hmsgs0]
      refine (ih w.1 w.2.1 sigC (bad || decide (∃ k ∈ w.2.2.1, (sigC k).isSome = true)) (dom ∪ w.2.2.1) seen
        hw_dom.2 hseen).trans (OracleComp.prEvent_bind_mono_of_support _ _ _ fun p hp => prEvent_mono _ _ _ fun _ he => ?_)
      have hp_sub := (impl₁_log_dom_subset P ddh sk (cont w.1) (w.2.1, dom ∪ w.2.2.1, []) hw_dom.2 p hp).1
      rcases he with hbad' | hhit | he_true
      · rcases Bool.or_eq_true_iff.mp hbad' with hb | hany
        · exact Or.inl hb
        · obtain ⟨k, hkm, hks⟩ := of_decide_eq_true hany
          exact Or.inr (Or.inl ⟨k, hseen k hks, hp_sub (Finset.mem_union_right _ hkm)⟩)
      · exact Or.inr (Or.inl hhit)
      · exact Or.inr (Or.inr he_true)
    · simp only [mkRomImpl_ro, roStep₁, roLog, StateT.run_mk, prEvent_norm, bind_assoc, bind_map_left]
      refine OracleComp.prEvent_bind_mono_of_support ((sha512RoImpl bs).run advC) _ _ fun w hw => ?_
      have hw_dom := sha512RoImpl_dom_step hdom hw
      refine (ih w.1 w.2 sigC (bad || (sigC bs).isSome) (Insert.insert bs dom) seen hw_dom hseen).trans
        (OracleComp.prEvent_bind_mono_of_support _ _ _ fun p hp => prEvent_mono _ _ _ fun _ he => ?_)
      have hp_sub := (impl₁_log_dom_subset P ddh sk (cont w.1) (w.2, Insert.insert bs dom, []) hw_dom p hp).1
      rcases he with hbad' | hhit | he_true
      · rcases Bool.or_eq_true_iff.mp hbad' with hb | hsig
        · exact Or.inl hb
        · exact Or.inr (Or.inl ⟨bs, hseen bs hsig, hp_sub (Finset.mem_insert_self bs dom)⟩)
      · exact Or.inr (Or.inl hhit)
      · exact Or.inr (Or.inr he_true)
    · let .sign m := sq
      simp only [mkRomImpl_sig, sigTrk₁, sigLog, StateT.run_mk, prEvent_norm, List.nil_append]
      rw [OracleComp.prEvent_bind_bind_swap_of_uniform sampleRandom64 sampleRandom64]
      refine OracleComp.prEvent_bind_mono_of_support sampleRandom64 _ _ fun h1Digest _ => ?_
      set t₂ := P.compress (edBaseMul P (P.scalarFromWide h1Digest)) ++
        P.compress (edBaseMul P (P.scalarFromBytesModOrder (clampScalar25519 sk))) ++ m
      have hro1_unfold (r : Bytes) :
          (let s₁ : Hop1State := match unionCache advC sigC (h1Input sk m r) with
             | some _ => ((advC, sigC), true) | none => ((advC, sigC.cacheQuery (h1Input sk m r) h1Digest), bad)
           (roStep₁ t₂).run s₁ >>= fun p2 =>
             (fun z : α × Hop1State => z.2.2 = true) <$>
               (simulateQ (impl₁_trk P ddh sk) (cont (xeddsaSignFromDigests P sk h1Digest p2.1))).run p2.2) =
          ((sha512RoImpl t₂).run advC >>= fun p2 =>
            let sigC₁ := match unionCache advC sigC (h1Input sk m r) with | some _ => sigC | none => sigC.cacheQuery (h1Input sk m r) h1Digest
            let bad₁ := match unionCache advC sigC (h1Input sk m r) with | some _ => true | none => bad
            (fun z : α × Hop1State => z.2.2 = true) <$>
              (simulateQ (impl₁_trk P ddh sk) (cont (xeddsaSignFromDigests P sk h1Digest p2.1))).run ((p2.2, sigC₁), bad₁ || (sigC₁ t₂).isSome)) := by
        dsimp only; cases unionCache advC sigC (h1Input sk m r) <;> (dsimp only [roStep₁, StateT.run_mk]; rw [bind_map_left])
      simp_rw [hro1_unfold]
      rw [OracleComp.prEvent_bind_bind_swap_of_uniform sampleRandom64 ((sha512RoImpl t₂).run advC)]
      refine OracleComp.prEvent_bind_mono_of_support ((sha512RoImpl t₂).run advC) _ _ fun p2 hp2 => ?_
      set u := xeddsaSignFromDigests P sk h1Digest p2.1
      set dom' := Insert.insert t₂ dom
      have hp2_dom := sha512RoImpl_dom_step hdom hp2
      rw [run_impl₁_log_msgs P ddh sk (cont u) p2.2 dom' [m], bind_map_left]
      calc _ ≤ prEvent (sampleRandom64 >>= fun r =>
              (simulateQ (impl₁_log P ddh sk) (cont u)).run (p2.2, dom', []) >>= fun p =>
                (fun e : Bool => bad = true ∨ (∃ k ∈ seen, k ∈ p.2.2.1) ∨
                  (decide (h1Input sk m r ∈ p.2.2.1) || decide (h1Input sk m r ∈ seen) || e) = true) <$>
                  evalNoncesDom sk p.2.2.1 (h1Input sk m r :: seen) p.2.2.2) := by
            refine OracleComp.prEvent_bind_mono_of_support sampleRandom64 _ _ fun r _ => ?_
            set t₁ := h1Input sk m r
            cases hu : unionCache advC sigC t₁ with
            | some _ =>
              dsimp only; simp only [Bool.true_or]
              have hih := ih u p2.2 sigC true dom' (t₁ :: seen) hp2_dom (fun k hk => List.mem_cons_of_mem _ (hseen k hk))
              simp only [prEvent_norm] at hih
              refine hih.trans (OracleComp.prEvent_bind_mono_of_support _ _ _ fun p hp => prEvent_mono _ _ _ fun _ _ => ?_)
              have hp_sub := (impl₁_log_dom_subset P ddh sk (cont u) (p2.2, dom', []) hp2_dom p hp).1
              simp only [unionCache, QueryCache.ofFn_apply] at hu
              cases hs : sigC t₁ with
              | some _ => exact Or.inr (Or.inr (by simp [hseen t₁ (by simp [hs])]))
              | none => rw [hs] at hu; exact Or.inr (Or.inr (by simp [hp_sub (Finset.mem_insert_of_mem (hdom t₁ (by simp [hu])))]))
            | none =>
              dsimp only
              set sigC₁ := sigC.cacheQuery t₁ h1Digest
              have hseen₁ : ∀ k, (sigC₁ k).isSome = true → k ∈ t₁ :: seen := fun k hk => by
                by_cases hkt : k = t₁
                · subst hkt; exact List.mem_cons_self
                · rw [QueryCache.cacheQuery_of_ne _ _ hkt] at hk; exact List.mem_cons_of_mem _ (hseen k hk)
              refine (ih u p2.2 sigC₁ (bad || (sigC₁ t₂).isSome) dom' (t₁ :: seen) hp2_dom hseen₁).trans
                (OracleComp.prEvent_bind_mono_of_support _ _ _ fun p hp => prEvent_mono _ _ _ fun _ he => ?_)
              have hp_sub := (impl₁_log_dom_subset P ddh sk (cont u) (p2.2, dom', []) hp2_dom p hp).1
              rcases he with hbad2 | ⟨k, hkc, hkd⟩ | he_true
              · rcases Bool.or_eq_true_iff.mp hbad2 with hb | hs2
                · exact Or.inl hb
                · rcases List.mem_cons.mp (hseen₁ t₂ hs2) with heq | hms
                  · exact Or.inr (Or.inr (by simp [heq ▸ hp_sub (Finset.mem_insert_self t₂ dom)]))
                  · exact Or.inr (Or.inl ⟨t₂, hms, hp_sub (Finset.mem_insert_self t₂ dom)⟩)
              · rcases List.mem_cons.mp hkc with rfl | hks
                · exact Or.inr (Or.inr (by simp [hkd]))
                · exact Or.inr (Or.inl ⟨k, hks, hkd⟩)
              · exact Or.inr (Or.inr (by simp [he_true]))
        _ = _ := by
            rw [OracleComp.prEvent_bind_bind_swap_of_uniform sampleRandom64 _]
            exact OracleComp.prEvent_bind_congr_of_support _ _ _ fun _ _ => by
              simp only [List.singleton_append, evalNoncesDom, prEvent_norm]
    · simp only [mkRomImpl_ddh, ddhStateImpl, StateT.run_pure, pure_bind]
      exact ih (ddh X Y Z) advC sigC bad dom seen hdom hseen

private theorem measureETVDist_hop1_le {α : Type} (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool) (sk : Bytes)
    (oa : OracleComp XeddsaRomOracleSpec α) {qS qH : ℕ}
    (hqS : oa.IsQueryBoundP (fun q => isRomSigChalQuery q = true) qS)
    (hqH : oa.IsQueryBoundP (fun q => isRomGrowthQuery q = true) qH) :
    letI : MeasurableSpace (α × sha512RoSpec.QueryCache) := ⊤
    measureETVDist (Prod.map id projNonH1 <$> (simulateQ (impl₀ P ddh sk) oa).run ∅)
      (Prod.map id projNonH1 <$> (simulateQ (impl₁ P ddh sk) oa).run ∅) ≤
      ENNReal.ofReal ((qS : ℝ) * (2 * (qH : ℝ) + 3 * (qS : ℝ)) / (2 : ℝ) ^ 512) := by
  let : MeasurableSpace (α × sha512RoSpec.QueryCache) := ⊤
  let : MeasurableSpace (α × Hop1State) := ⊤
  let fProj : α × Hop1State → α × sha512RoSpec.QueryCache := fun z => (z.1, projNonH1 z.2.1.1)
  have hL := (evalDistEq_proj_impl₀_trk P ddh sk oa).symm.evalDist_eq
  have hR : 𝒟[Prod.map id projNonH1 <$> (simulateQ (impl₁ P ddh sk) oa).run ∅] =
      𝒟[fProj <$> (simulateQ (impl₁_trk P ddh sk) oa).run ((∅, ∅), false)] := by
    have h1 := (evalDistEq_proj_impl₁_trk P ddh sk oa ((∅, ∅), false)).symm.map (Prod.map id projNonH1)
    rw [Functor.map_map] at h1; exact h1.evalDist_eq
  have htv_trk : measureETVDist ((simulateQ (impl₀_trk P ddh sk) oa).run ((∅, ∅), false))
      ((simulateQ (impl₁_trk P ddh sk) oa).run ((∅, ∅), false)) ≤
      Pr{let z ← (simulateQ (impl₁_trk P ddh sk) oa).run ((∅, ∅), false)}[z.2.2 = true] := by
    rw [← OracleComp.ProgramLogic.Relational.prEvent_simulateQ_run_bad_eq (impl₀_trk P ddh sk) (impl₁_trk P ddh sk)
      (·.2 = true) (impl_trk_agree P ddh sk) (impl₀_trk_mono P ddh sk) (impl₁_trk_mono P ddh sk) oa ((∅, ∅), false)]
    exact OracleComp.ProgramLogic.Relational.measureETVDist_simulateQ_run_le_prEvent_bad (impl₀_trk P ddh sk)
      (impl₁_trk P ddh sk) (·.2 = true) (impl_trk_agree P ddh sk) (impl₀_trk_mono P ddh sk) (impl₁_trk_mono P ddh sk)
      oa ((∅, ∅), false)
  have hbad : Pr{let z ← (simulateQ (impl₁_trk P ddh sk) oa).run ((∅, ∅), false)}[z.2.2 = true] ≤
      ENNReal.ofReal ((qS : ℝ) * (2 * (qH : ℝ) + 3 * (qS : ℝ)) / (2 : ℝ) ^ 512) := by
    refine (prEvent_bad_le_evalNonces P ddh sk oa ∅ ∅ false ∅ [] (fun _ h => by simp at h) (fun _ h => by simp at h)).trans ?_
    simpa only [prEvent_norm, id_eq] using prEvent_bind_le_of_forall_le_of_support
      ((simulateQ (impl₁_log P ddh sk) oa).run (∅, ∅, []))
      (fun p => (fun e : Bool => false = true ∨ (∃ k ∈ ([] : List Bytes), k ∈ p.2.2.1) ∨ e = true) <$>
        evalNoncesDom sk p.2.2.1 [] p.2.2.2) id (fun p hp => by
      obtain ⟨hd, hl⟩ := impl₁_log_card_bounds P ddh sk oa hqS hqH (∅, ∅, []) p hp
      simp only [Finset.card_empty, Nat.zero_add, List.length_nil] at hd hl
      rw [show Pr{let y ← (fun e : Bool => false = true ∨ (∃ k ∈ ([] : List Bytes), k ∈ p.2.2.1) ∨ e = true) <$>
          evalNoncesDom sk p.2.2.1 [] p.2.2.2}[id y] = Pr{let e ← evalNoncesDom sk p.2.2.1 [] p.2.2.2}[e = true] by
        simp only [prEvent_norm, id_eq]; exact prEvent_congr_of_support _ _ _ fun _ _ => by simp]
      refine (prEvent_evalNoncesDom_le sk p.2.2.1 [] p.2.2.2).trans ?_
      simp only [List.length_nil, Nat.add_zero]
      have hsum : p.2.2.1.card + p.2.2.2.length ≤ 2 * qH + 3 * qS := by bound_solve
      calc _ ≤ (qS : ℝ≥0∞) * (((2 * qH + 3 * qS : ℕ) : ℝ≥0∞) * ((2 ^ 512 : ℕ) : ℝ≥0∞)⁻¹) := by gcongr
        _ = ENNReal.ofReal ((qS : ℝ) * (2 * (qH : ℝ) + 3 * (qS : ℝ)) / (2 : ℝ) ^ 512) := by
          rw [ENNReal.ofReal_div_of_pos (by positivity), div_eq_mul_inv, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            mul_assoc, ENNReal.ofReal_natCast]
          congr 2
          · rw [← show ((2 * qH + 3 * qS : ℕ) : ℝ) = 2 * (qH : ℝ) + 3 * (qS : ℝ) by push_cast; ring, ENNReal.ofReal_natCast]
          · congr 1; rw [← show ((2 ^ 512 : ℕ) : ℝ) = (2 : ℝ) ^ 512 by rw [Nat.cast_pow, Nat.cast_ofNat], ENNReal.ofReal_natCast])
  exact (show measureETVDist _ _ = measureETVDist (fProj <$> _) (fProj <$> _) by
    dsimp only [measureETVDist]; rw [hL, hR]).trans_le
    ((measureETVDist_map_le _ _ fProj Measurable.of_discrete).trans (htv_trk.trans hbad))

/-! ## Wide modular reduction and Schnorr HVZK random-oracle programming -/

theorem uint8_shift_signBit_bool (b : UInt8) : ((b &&& 0x80) >>> 7) = 0 ∨ ((b &&& 0x80) >>> 7) = 1 := by
  have hof : UInt8.ofNat b.toNat = b := UInt8.toNat_inj.mp (UInt8.toNat_ofNat_of_lt' b.toBitVec.isLt)
  simpa [hof] using (by decide : ∀ i : Fin 256,
    ((UInt8.ofNat i.val &&& 0x80) >>> 7) = 0 ∨ ((UInt8.ofNat i.val &&& 0x80) >>> 7) = 1) ⟨b.toNat, b.toBitVec.isLt⟩

private theorem measureETVDist_sig_hop23_step (P : Primitives) (C : XeddsaCurveWitness P) (sk m : Bytes)
    (c : sha512RoSpec.QueryCache) :
    letI : MeasurableSpace (Bytes × sha512RoSpec.QueryCache) := ⊤
    measureETVDist ((sigRoImpl₁ P sk (.sign m)).run c)
      ((xeddsaSimSign P (P.x25519Base sk) (C.edSign (clampedScalarZMod sk)) m).run c) ≤
      ENNReal.ofReal deltaWide + (projNonH1 c).enncard * (l25519 : ℝ≥0∞)⁻¹ := by
  let : MeasurableSpace (Bytes × sha512RoSpec.QueryCache) := ⊤
  let : MeasurableSpace (ZMod l25519) := ⊤
  set aScalar := clampedScalarZMod sk; set bSim := C.edSign aScalar
  set capA := C.compressEd aScalar; set signBitByte : UInt8 := (bSim &&& 1) <<< 7
  have ha_eq : P.scalarFromBytesModOrder (clampScalar25519 sk) = encodeScalarBytes aScalar := by
    rw [C.scalarMod_eq, fitBytesRef_of_length_eq (clampScalar25519_length sk)]; rfl
  have hcapA_honest : P.compress (edBaseMul P (P.scalarFromBytesModOrder (clampScalar25519 sk))) = capA := by
    rw [ha_eq, compress_edBaseMul C]
  have hsignBitByte_honest : (capA.getD 31 0 &&& 0x80) = signBitByte := by
    dsimp only [signBitByte, bSim, capA]; rw [← C.compressEd_signBit aScalar]
    set b := (C.compressEd aScalar).getD 31 0
    have hof : UInt8.ofNat b.toNat = b := UInt8.toNat_inj.mp (UInt8.toNat_ofNat_of_lt' b.toBitVec.isLt)
    simpa [hof] using (by decide : ∀ i : Fin 256,
      (UInt8.ofNat i.val &&& (0x80 : UInt8)) = (((UInt8.ofNat i.val &&& (0x80 : UInt8)) >>> 7) &&& 1) <<< 7) ⟨b.toNat, b.toBitVec.isLt⟩
  let rStep : ZMod l25519 → ProbComp (Bytes × sha512RoSpec.QueryCache) := fun rVal =>
    (sha512RoImpl (C.compressEd rVal ++ capA ++ m)).run c >>= fun p2 =>
      let s := P.scalarAdd (P.scalarMul (P.scalarFromWide p2.1) (encodeScalarBytes aScalar)) (encodeScalarBytes rVal)
      pure (C.compressEd rVal ++ s.take 31 ++ [(s.getD 31 0 &&& 0x7F) ||| signBitByte], p2.2)
  let rStepSim : ZMod l25519 → ProbComp (Bytes × sha512RoSpec.QueryCache) := fun rVal =>
    sampleRandom64 >>= fun hDigest =>
      let c' := match c (C.compressEd rVal ++ capA ++ m) with | some _ => c | none => c.cacheQuery (C.compressEd rVal ++ capA ++ m) hDigest
      let s := P.scalarAdd (P.scalarMul (P.scalarFromWide hDigest) (encodeScalarBytes aScalar)) (encodeScalarBytes rVal)
      pure (C.compressEd rVal ++ s.take 31 ++ [(s.getD 31 0 &&& 0x7F) ||| signBitByte], c')
  have hL_eq : (sigRoImpl₁ P sk (.sign m)).run c =ᵈ ((decodeScalarBytes <$> sampleRandom64) >>= rStep) := by
    dsimp only [sigRoImpl₁, StateT.run_mk]; rw [bind_map_left]
    refine EvalDistEq.of_forall_prEvent_eq fun _ => ?_
    rw [map_bind, map_bind]
    refine OracleComp.prEvent_bind_congr_of_support sampleRandom64 _ _ fun h1Digest hh1 => ?_
    have hr_eq : P.scalarFromWide h1Digest = encodeScalarBytes (decodeScalarBytes h1Digest) := by
      rw [C.scalarWide_eq, fitBytesRef_of_length_eq (sampleRandom64_length hh1)]
    rw [hcapA_honest, hr_eq, compress_edBaseMul C]
    refine congrArg _ (congrArg _ (congrArg (Bind.bind _) (funext fun p2 => ?_)))
    dsimp only [rStep, xeddsaSignFromDigests]
    rw [ha_eq, hr_eq, compress_edBaseMul C, compress_edBaseMul C, hsignBitByte_honest]
  obtain ⟨edPk, hmont, hrep_raw⟩ := C.montToEd_base sk bSim (C.edSign_bool aScalar)
  have hrep_edPk : C.RepresentsEd aScalar edPk := by simpa only [bSim, aScalar, beq_self_eq_true, ↓reduceIte] using hrep_raw
  have hrep_neg := C.edNeg_represents hrep_edPk
  have hR_eq : (xeddsaSimSign P (P.x25519Base sk) bSim m).run c =ᵈ (($ᵗ (ZMod l25519)) >>= rStepSim) := by
    have hrun : (xeddsaSimSign P (P.x25519Base sk) bSim m).run c =
        (($ᵗ (ZMod l25519)) >>= fun sVal => sampleRandom64 >>= fun hDigest =>
          let capR := P.compress (P.doubleScalarMulBasepoint (P.scalarFromWide hDigest) (P.edNeg edPk) (encodeScalarBytes sVal))
          let s := encodeScalarBytes sVal
          pure (capR ++ s.take 31 ++ [(s.getD 31 0 &&& 0x7F) ||| signBitByte],
            match c (capR ++ capA ++ m) with | some _ => c | none => c.cacheQuery (capR ++ capA ++ m) hDigest)) := by
      unfold xeddsaSimSign; dsimp only; rw [hmont]; dsimp only [Option.getD_some]; rw [C.compress_of_represents hrep_edPk]
      simp [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_modify, bind_pure_comp, map_pure, signBitByte, capA]
    rw [hrun]
    refine (EvalDistEq.of_evalDist_eq (OracleComp.evalDist_bind_bind_swap_of_uniform ($ᵗ (ZMod l25519)) sampleRandom64 _)).trans
      ((EvalDistEq.of_forall_prEvent_eq fun ev => ?_).trans
        (EvalDistEq.of_evalDist_eq (OracleComp.evalDist_bind_bind_swap_of_uniform sampleRandom64 ($ᵗ (ZMod l25519)) _)))
    rw [map_bind, map_bind]
    refine OracleComp.prEvent_bind_congr_of_support sampleRandom64 _ _ fun hDigest hh => ?_
    set hS := decodeScalarBytes hDigest
    have hh_eq : P.scalarFromWide hDigest = encodeScalarBytes hS := by
      rw [C.scalarWide_eq, fitBytesRef_of_length_eq (sampleRandom64_length hh)]
    refine ((EvalDistEq.bind
      (SampleableType.map_uniformSample_evalDistEq_of_bijective (Equiv.addLeft (hS * aScalar)).bijective).symm
      fun _ => EvalDistEq.rfl).prEvent_eq ev).trans ?_
    rw [bind_map_left, map_bind, map_bind]
    refine OracleComp.prEvent_bind_congr_of_support ($ᵗ (ZMod l25519)) _ _ fun rVal _ => ?_
    have hdsmb : P.compress (P.doubleScalarMulBasepoint (P.scalarFromWide hDigest) (P.edNeg edPk)
        (encodeScalarBytes (hS * aScalar + rVal))) = C.compressEd rVal := by
      rw [hh_eq, C.compress_of_represents (C.dsmb_represents hS _ hrep_neg)]; congr 1; ring
    have hs_eq : encodeScalarBytes (hS * aScalar + rVal) =
        P.scalarAdd (P.scalarMul (P.scalarFromWide hDigest) (encodeScalarBytes aScalar)) (encodeScalarBytes rVal) := by
      rw [hh_eq, C.scalarMul_eq, C.scalarAdd_eq]
    have hadd : (Equiv.addLeft (hS * aScalar)) rVal = hS * aScalar + rVal := rfl
    rw [hadd, hdsmb, hs_eq]; dsimp only; cases c.toFn (C.compressEd rVal ++ capA ++ m) <;> rfl
  have hhop2 := (measureETVDist_bind_le (decodeScalarBytes <$> sampleRandom64) ($ᵗ (ZMod l25519)) rStep
    Measurable.of_discrete).trans measureETVDist_decode_sampleRandom64_zmod
  have hhop3 : measureETVDist (($ᵗ (ZMod l25519)) >>= rStep) (($ᵗ (ZMod l25519)) >>= rStepSim) ≤
      (projNonH1 c).enncard * (l25519 : ℝ≥0∞)⁻¹ := by
    have hbad_le := measureETVDist_bind_bind_le_of_bad ($ᵗ (ZMod l25519)) rStep rStepSim Measurable.of_discrete
      Measurable.of_discrete (bad := {rVal | (projNonH1 c (C.compressEd rVal ++ capA ++ m)).isSome = true})
      MeasurableSet.of_discrete 0 (Filter.Eventually.of_forall fun rVal hnb => by
        have hisH1 : isH1 (C.compressEd rVal ++ capA ++ m) = false := by
          rw [List.append_assoc]; exact isH1_eq_false_of_inRange (C.compressEd_len rVal) (C.compressEd_inRange rVal)
        have hc_none : c (C.compressEd rVal ++ capA ++ m) = none := by
          change ¬ (projNonH1 c _).isSome = true at hnb
          rw [projNonH1_apply] at hnb; simp only [hisH1, Bool.false_eq_true, ↓reduceIte] at hnb
          cases hct : c _ with | none => rfl | some _ => exact absurd (by simp [hct]) hnb
        dsimp only [rStep, rStepSim]
        rw [sha512RoImpl_run_none hc_none, bind_map_left, hc_none, measureETVDist_self])
    rw [zero_mul, add_zero] at hbad_le
    refine hbad_le.trans ?_
    classical
    rw [← prEvent_eq_evalDist_of_discrete, SampleableType.prEvent_uniformSample, ZMod.card, div_eq_mul_inv]
    set F := Finset.univ.filter (fun rVal : ZMod l25519 => (projNonH1 c (C.compressEd rVal ++ capA ++ m)).isSome = true)
    have hencard : (F.card : ℕ∞) ≤ (projNonH1 c).toSet.encard := by
      rw [← Set.encard_coe_eq_coe_finsetCard F]
      refine Set.encard_le_encard_of_injOn (f := fun rVal => ⟨C.compressEd rVal ++ capA ++ m,
          (projNonH1 c (C.compressEd rVal ++ capA ++ m)).getD []⟩)
        (fun rVal hr => by
          simp only [F, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hr
          simp only [QueryCache.mem_toSet]; rw [hv]; rfl)
        (fun _ _ _ _ h => C.compressEd_inj (List.append_cancel_right (List.append_cancel_right (congrArg Sigma.fst h))))
    exact mul_le_mul_of_nonneg_right (by unfold QueryCache.enncard; exact_mod_cast hencard) zero_le
  exact (show measureETVDist _ _ = measureETVDist ((decodeScalarBytes <$> sampleRandom64) >>= rStep) (($ᵗ (ZMod l25519)) >>= rStepSim) by
    dsimp only [measureETVDist]; rw [hL_eq.evalDist_eq, hR_eq.evalDist_eq]).trans_le
    ((measureETVDist_triangle _ _ _).trans (add_le_add hhop2 hhop3))

private def liftNoBad (impl : QueryImpl XeddsaRomOracleSpec Sha512RoComp) :
    QueryImpl XeddsaRomOracleSpec (StateT (sha512RoSpec.QueryCache × Bool) ProbComp) :=
  fun q => StateT.mk fun (c, b) =>
    (fun z : XeddsaRomOracleSpec.Range q × sha512RoSpec.QueryCache => (z.1, (z.2, b))) <$> (impl q).run c

private theorem sha512RoImpl_projNonH1_enncard_le (t : Bytes) (c : sha512RoSpec.QueryCache)
    {w : Bytes × sha512RoSpec.QueryCache} (hw : w ∈ support ((sha512RoImpl t).run c)) :
    (projNonH1 w.2).enncard ≤ (projNonH1 c).enncard + 1 := by
  cases hct : c t with
  | some _ => rw [sha512RoImpl_run_some hct] at hw; supp_norm; exact le_self_add
  | none =>
    rw [sha512RoImpl_run_none hct] at hw; supp_norm
    rw [projNonH1_cacheQuery]; split_ifs
    · exact le_self_add
    · exact QueryCache.enncard_cacheQuery_le _ _ _

private theorem sha512RoImpl_projNonH1_enncard_eq_of_isH1 {t : Bytes} (ht : isH1 t = true) (c : sha512RoSpec.QueryCache)
    {w : Bytes × sha512RoSpec.QueryCache} (hw : w ∈ support ((sha512RoImpl t).run c)) :
    (projNonH1 w.2).enncard = (projNonH1 c).enncard := by
  cases hct : c t with
  | some _ => rw [sha512RoImpl_run_some hct] at hw; supp_solve
  | none => rw [sha512RoImpl_run_none hct] at hw; supp_norm; rw [projNonH1_cacheQuery, ht]; rfl

private theorem isRomGrowthQuery_prim_cases (pq : PrimQuery)
    (h : isRomGrowthQuery (.inl (.inl (.inr pq))) = true) :
    (∃ sk' m' r', pq = .sigSign sk' m' r') ∨ (∃ pk' m' sg', pq = .sigVerify pk' m' sg') := by
  cases pq <;> simp [isRomGrowthQuery, isRomDirectRoQuery, isRomPrimVerifyQuery, isRomPrimSigSignQuery] at h ⊢

private theorem primRoStep_eq_pure_of_not_growth (P : Primitives) (pq : PrimQuery)
    (h : ¬ isRomGrowthQuery (.inl (.inl (.inr pq))) = true) :
    ∃ v, primRoStep P pq = pure v := by
  cases pq with
  | sigSign _ _ _ => exact absurd (by simp [isRomGrowthQuery, isRomPrimSigSignQuery]) h
  | sigVerify _ _ _ => exact absurd (by simp [isRomGrowthQuery, isRomPrimVerifyQuery]) h
  | _ => exact ⟨_, rfl⟩

private theorem hop23_projNonH1_growth (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool) (sk : Bytes) :
    ∀ t (p : sha512RoSpec.QueryCache × Bool), p.2 = false →
      (isRomSigChalQuery t = true ∨ isRomGrowthQuery t = true) →
      ∀ z ∈ support ((liftNoBad (impl₁ P ddh sk) t).run p), (projNonH1 z.2.1).enncard ≤ (projNonH1 p.1).enncard + 1 := by
  rintro t ⟨c, _⟩ rfl hpred z hz
  dsimp only [liftNoBad, StateT.run_mk] at hz
  rcases t with (((_ | pq) | bs) | (sq | ⟨_, _, _⟩))
  · simp [isRomSigChalQuery, isRomGrowthQuery, isRomDirectRoQuery, isRomPrimVerifyQuery, isRomPrimSigSignQuery] at hpred
  · rcases isRomGrowthQuery_prim_cases pq (hpred.resolve_left (by simp [isRomSigChalQuery])) with
      ⟨sk', m', r', rfl⟩ | ⟨pk', m', sg', rfl⟩
    · supp_norm [impl₁, mkRomImpl_prim, primRoStep]
      rename_i u c' hw
      rw [simulateQ_sha512RoImpl_xeddsaSignRo_run] at hw
      simp only [mem_support_bind_iff, mem_support_pure_iff] at hw
      obtain ⟨p1, hp1, p2, hp2, hlast⟩ := hw
      have : c' = p2.2 := (Prod.mk.inj hlast).2; subst this
      exact sha512RoImpl_projNonH1_enncard_eq_of_isH1 (h1Input_isH1 sk' m' r') c hp1 ▸
        sha512RoImpl_projNonH1_enncard_le _ p1.2 hp2
    · supp_norm [impl₁, mkRomImpl_prim, primRoStep]
      rename_i u c' hw
      unfold xeddsaVerifyRo at hw
      split_ifs at hw
      · dsimp only at hw; cases hmont : P.montToEd pk' ((sg'.getD 63 0 &&& 0x80) >>> 7) <;> rw [hmont] at hw
        · supp_norm [simulateQ_pure]; exact le_self_add
        · supp_norm [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map, simulateQ_pure]
          exact sha512RoImpl_projNonH1_enncard_le _ c ‹_›
      · supp_norm [simulateQ_pure]; exact le_self_add
  · rw [support_map] at hz; obtain ⟨w, hw, rfl⟩ := hz
    simp only [impl₁, mkRomImpl_ro] at hw; exact sha512RoImpl_projNonH1_enncard_le bs c hw
  · cases sq with | sign m =>
    rw [support_map] at hz; obtain ⟨w, hw, rfl⟩ := hz
    simp only [impl₁, mkRomImpl_sig, sigRoImpl₁, StateT.run_mk, mem_support_bind_iff, mem_support_pure_iff] at hw
    obtain ⟨_, _, p2, hp2, rfl⟩ := hw
    exact sha512RoImpl_projNonH1_enncard_le _ c hp2
  · simp [isRomSigChalQuery, isRomGrowthQuery, isRomDirectRoQuery, isRomPrimVerifyQuery, isRomPrimSigSignQuery] at hpred

private theorem hop23_projNonH1_free (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool) (sk : Bytes) :
    ∀ t (p : sha512RoSpec.QueryCache × Bool), p.2 = false →
      ¬ isRomSigChalQuery t = true → ¬ isRomGrowthQuery t = true →
      ∀ z ∈ support ((liftNoBad (impl₁ P ddh sk) t).run p), (projNonH1 z.2.1).enncard ≤ (projNonH1 p.1).enncard := by
  rintro t ⟨c, _⟩ rfl hnotS hnotG z hz
  dsimp only [liftNoBad, StateT.run_mk] at hz
  rcases t with (((_ | pq) | _) | (_ | ⟨_, _, _⟩))
  · supp_solve [impl₁, mkRomImpl_unif]
  · obtain ⟨v, hv⟩ := primRoStep_eq_pure_of_not_growth P pq hnotG
    supp_solve [impl₁, mkRomImpl_prim, hv, simulateQ_pure]
  · exact absurd (by simp [isRomGrowthQuery, isRomDirectRoQuery]) hnotG
  · exact absurd (by simp [isRomSigChalQuery]) hnotS
  · supp_solve [impl₁, mkRomImpl_ddh, ddhStateImpl]

private theorem measureETVDist_hop23_le {α : Type} (P : Primitives) (C : XeddsaCurveWitness P)
    (ddh : Bytes → Bytes → Bytes → Bool) (sk : Bytes) (oa : OracleComp XeddsaRomOracleSpec α) {qS qH : ℕ}
    (hqS : oa.IsQueryBoundP (fun q => isRomSigChalQuery q = true) qS)
    (hqH : oa.IsQueryBoundP (fun q => isRomGrowthQuery q = true) qH) :
    letI : MeasurableSpace (α × sha512RoSpec.QueryCache) := ⊤
    measureETVDist ((simulateQ (impl₁ P ddh sk) oa).run ∅)
      ((simulateQ (impl₃ P ddh (P.x25519Base sk) (C.edSign (clampedScalarZMod sk))) oa).run ∅) ≤
      ENNReal.ofReal ((qS : ℝ) * deltaWide + (qS : ℝ) * ((qS : ℝ) + (qH : ℝ)) / (l25519 : ℝ)) := by
  let : MeasurableSpace (α × sha512RoSpec.QueryCache) := ⊤
  let : MeasurableSpace (α × sha512RoSpec.QueryCache × Bool) := ⊤
  have hproj (impl : QueryImpl XeddsaRomOracleSpec Sha512RoComp) :
      Prod.map id Prod.fst <$> (simulateQ (liftNoBad impl) oa).run (∅, false) = (simulateQ impl oa).run ∅ :=
    OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ Prod.fst (fun _ ⟨_, _⟩ => by
      dsimp only [liftNoBad, StateT.run_mk]; rw [Functor.map_map]; exact id_map _) oa (∅, false)
  have hflag (impl : QueryImpl XeddsaRomOracleSpec Sha512RoComp) (b0 : Bool) :
      ∀ t (p : sha512RoSpec.QueryCache × Bool), p.2 = b0 → ∀ z ∈ support ((liftNoBad impl t).run p), z.2.2 = b0 := by
    rintro t ⟨_, _⟩ rfl z hz; supp_solve [liftNoBad]
  have hbad0 : Pr{let z ← (simulateQ (liftNoBad (impl₁ P ddh sk)) oa).run (∅, false)}[z.2.2 = true] = 0 :=
    prEvent_eq_zero_of_forall_mem_support _ _ fun z hz ht => Bool.false_ne_true
      ((OracleComp.ProgramLogic.Relational.forall_mem_support_simulateQ_run_of_bad (liftNoBad (impl₁ P ddh sk))
        (·.2 = false) (hflag _ false) oa rfl z hz).symm.trans ht)
  have hsd := OracleComp.ProgramLogic.Relational.measureETVDist_simulateQ_run_le_expectedQuerySlack_add_prEvent_bad
    (liftNoBad (impl₁ P ddh sk)) (liftNoBad (impl₃ P ddh (P.x25519Base sk) (C.edSign (clampedScalarZMod sk))))
    (fun q => isRomSigChalQuery q = true) (fun s => ENNReal.ofReal deltaWide + (projNonH1 s).enncard * (l25519 : ℝ≥0∞)⁻¹)
    (fun t ht s => by
      rcases t with (((_ | _) | _) | (sq | _)) <;> try (simp [isRomSigChalQuery] at ht)
      let .sign m := sq
      let : MeasurableSpace (XeddsaRomOracleSpec.Range (.inr (.inl (.sign m))) × sha512RoSpec.QueryCache) := ⊤
      let : MeasurableSpace (XeddsaRomOracleSpec.Range (.inr (.inl (.sign m))) × sha512RoSpec.QueryCache × Bool) := ⊤
      exact (measureETVDist_map_le _ _ _ Measurable.of_discrete).trans (measureETVDist_sig_hop23_step P C sk m s))
    (fun t ht s => by rcases t with (((_ | _) | _) | (_ | ⟨_, _, _⟩)) <;> first | rfl | exact absurd (by simp [isRomSigChalQuery]) ht)
    (hflag _ true) oa hqS (∅, false)
  rw [hbad0, add_zero] at hsd
  have hslack := OracleComp.ProgramLogic.Relational.expectedQuerySlack_resource_le (liftNoBad (impl₁ P ddh sk))
    (fun q => isRomSigChalQuery q = true) (fun q => isRomGrowthQuery q = true) (fun s => (projNonH1 s).enncard)
    (ENNReal.ofReal deltaWide) (l25519 : ℝ≥0∞)⁻¹ (hop23_projNonH1_growth P ddh sk) (hop23_projNonH1_free P ddh sk) oa hqS hqH ∅
  simp only [projNonH1_empty, QueryCache.enncard_empty, zero_add] at hslack
  have hl_pos : (0 : ℝ) < (l25519 : ℝ) := by exact_mod_cast l25519_pos
  have hdelta_nonneg : 0 ≤ deltaWide := by unfold deltaWide; positivity
  rw [← hproj (impl₁ P ddh sk), ← hproj (impl₃ P ddh (P.x25519Base sk) (C.edSign (clampedScalarZMod sk)))]
  refine (measureETVDist_map_le _ _ _ Measurable.of_discrete).trans ((hsd.trans hslack).trans_eq ?_)
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    ENNReal.ofReal_div_of_pos hl_pos, div_eq_mul_inv, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_add (Nat.cast_nonneg _) (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_natCast l25519]

/-! ## Combined HVZK simulation bounds -/

private theorem measureETVDist_projNonH1_impl₀_impl₃_le {α : Type} (P : Primitives) (C : XeddsaCurveWitness P)
    (ddh : Bytes → Bytes → Bytes → Bool) (sk : Bytes) (oa : OracleComp XeddsaRomOracleSpec α) {qS qH : ℕ}
    (hqS : oa.IsQueryBoundP (fun q => isRomSigChalQuery q = true) qS)
    (hqH : oa.IsQueryBoundP (fun q => isRomGrowthQuery q = true) qH) :
    letI : MeasurableSpace (α × sha512RoSpec.QueryCache) := ⊤
    measureETVDist (Prod.map id projNonH1 <$> (simulateQ (impl₀ P ddh sk) oa).run ∅)
      (Prod.map id projNonH1 <$> (simulateQ (impl₃ P ddh (P.x25519Base sk) (C.edSign (clampedScalarZMod sk))) oa).run ∅) ≤
      ENNReal.ofReal (xeddsaSimLoss qS qH) := by
  let : MeasurableSpace (α × sha512RoSpec.QueryCache) := ⊤
  have hl_pos : (0 : ℝ) < (l25519 : ℝ) := by exact_mod_cast l25519_pos
  have hdelta_nonneg : 0 ≤ deltaWide := by unfold deltaWide; positivity
  refine (measureETVDist_triangle _ (Prod.map id projNonH1 <$> (simulateQ (impl₁ P ddh sk) oa).run ∅) _).trans ?_
  refine (add_le_add (measureETVDist_hop1_le P ddh sk oa hqS hqH)
    ((measureETVDist_map_le _ _ _ Measurable.of_discrete).trans (measureETVDist_hop23_le P C ddh sk oa hqS hqH))).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; unfold xeddsaSimLoss; rw [← add_assoc]

private theorem evalDistEq_xeddsaVerifyRo_projNonH1 (P : Primitives) (C : XeddsaCurveWitness P)
    (sk m sig : Bytes) (c : sha512RoSpec.QueryCache) :
    (simulateQ sha512RoImpl (xeddsaVerifyRo P (P.x25519Base sk) m sig)).run' c =ᵈ
      (simulateQ sha512RoImpl (xeddsaVerifyRo P (P.x25519Base sk) m sig)).run' (projNonH1 c) := by
  unfold xeddsaVerifyRo
  split_ifs with hguard
  · dsimp only
    obtain ⟨edPk, hmont, hrep_raw⟩ := C.montToEd_base sk ((sig.getD 63 0 &&& 0x80) >>> 7)
      (uint8_shift_signBit_bool (sig.getD 63 0))
    rw [hmont]; dsimp only
    set capA := P.compress edPk; set minusCapA := P.edNeg edPk; set capR := sig.take 32
    set sClamped := (sig.drop 32).take 31 ++ [(sig.drop 32).getD 31 0 &&& 0x7F]
    let checkFn : Bytes → Bool := fun hDigest =>
      P.compress (P.doubleScalarMulBasepoint (P.scalarFromWide hDigest) minusCapA (P.scalarFromBytesModOrder sClamped)) == capR
    have hrun' (c' : sha512RoSpec.QueryCache) :
        (simulateQ sha512RoImpl (liftM (OracleSpec.query (spec := sha512RoSpec) (capR ++ capA ++ m)) >>= fun h =>
          pure (checkFn h))).run' c' = checkFn <$> (sha512RoImpl (capR ++ capA ++ m)).run' c' := by
      simp [StateT.run'_eq, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
        Functor.map_map, bind_pure_comp]
    change (simulateQ sha512RoImpl _).run' c =ᵈ (simulateQ sha512RoImpl _).run' (projNonH1 c)
    rw [hrun' c, hrun' (projNonH1 c)]
    cases ht : isH1 (capR ++ capA ++ m) with
    | false =>
      have happ : c (capR ++ capA ++ m) = projNonH1 c (capR ++ capA ++ m) := by rw [projNonH1_apply, ht]; rfl
      rw [show (sha512RoImpl (capR ++ capA ++ m)).run' c = (sha512RoImpl (capR ++ capA ++ m)).run' (projNonH1 c) by
        rw [StateT.run'_eq, StateT.run'_eq]
        cases hc1 : c _ with
        | some _ => rw [sha512RoImpl_run_some hc1, sha512RoImpl_run_some (happ.symm.trans hc1), map_pure, map_pure]
        | none => rw [sha512RoImpl_run_none hc1, sha512RoImpl_run_none (happ.symm.trans hc1), Functor.map_map, Functor.map_map]]
    | true =>
      have hsig_len : sig.length = 64 := by cond_solve
      have hcapR_len : capR.length = 32 := by simp [capR, hsig_len]
      have hcapR_eq : capR = xeddsaHashPrefix := by
        unfold isH1 at ht
        have htk : (capR ++ capA ++ m).take 32 = capR := by list_solve
        rw [htk] at ht; exact eq_of_beq ht
      have hcf : checkFn = fun _ => false := funext fun hDigest => by
        dsimp only [checkFn]
        rw [C.scalarWide_eq hDigest, C.scalarMod_eq sClamped,
          C.compress_of_represents (C.dsmb_represents _ _ (C.edNeg_represents hrep_raw)), hcapR_eq]
        set z : ZMod l25519 := _
        exact beq_false_of_ne fun heq => by
          have := C.compressEd_inRange z; rw [heq, scalarIsInRange_clearSignBit32_xeddsaHashPrefix] at this; cases this
      rw [hcf]
      have hconst (mx : ProbComp Bytes) : (fun _ => false) <$> mx =ᵈ (pure false : ProbComp Bool) :=
        EvalDistEq.of_forall_prEvent_eq fun p => by
          let : MeasurableSpace Bytes := ⊤; rw [prEvent_map]
          by_cases hpf : p false
          · rw [prEvent_const_of_lossless mx (by rw [prEvent_true_eq_evalDist_apply_univ, evalDist_apply_univ_eq_one]) hpf]; simp [hpf]
          · simp [hpf]
      exact (hconst _).trans (hconst _).symm
  · rfl

private theorem toReal_le_add_of_measureETVDist_le (mx my : ProbComp Bool) {δ : ℝ} (hδ : 0 ≤ δ)
    (htv : letI : MeasurableSpace Bool := ⊤; measureETVDist mx my ≤ ENNReal.ofReal δ) :
    (𝒟[mx] {true}).toReal ≤ (𝒟[my] {true}).toReal + δ := by
  let : MeasurableSpace Bool := ⊤
  have habs := (measure_absDiff_apply_le_measureETVDist mx my (s := {true}) MeasurableSet.of_discrete).trans htv
  set p := 𝒟[mx] {true}; set q := 𝒟[my] {true}
  have hp_top : p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (evalDist_apply_le_one mx _)
  have hq_top : q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (evalDist_apply_le_one my _)
  rcases le_total p q with hpq | hqp
  · linarith [ENNReal.toReal_mono hq_top hpq]
  · simp only [ENNReal.absDiff, tsub_eq_zero_of_le hqp, add_zero] at habs
    have hdiff : p.toReal - q.toReal ≤ δ := by
      rw [← ENNReal.toReal_sub_of_le hqp hp_top, ← ENNReal.toReal_ofReal hδ]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top habs
    linarith

private theorem measureETVDist_bind_probComp_le {α β : Type} [MeasurableSpace β]
    (mx : ProbComp α) (f g : α → ProbComp β) {ε : ℝ≥0∞} (hfg : ∀ a, measureETVDist (f a) (g a) ≤ ε) :
    measureETVDist (mx >>= f) (mx >>= g) ≤ ε := by
  let : MeasurableSpace α := ⊤
  have : IsProbabilityMeasure 𝒟[mx] := ⟨evalDist_apply_univ_eq_one mx⟩
  refine (measureETVDist_bind_bind_le_lintegral mx f g Measurable.of_discrete Measurable.of_discrete (fun _ => ε)
    (Filter.Eventually.of_forall hfg)).trans_eq ?_
  rw [lintegral_const, measure_univ, mul_one]

private theorem xeddsaSimLoss_nonneg (qS qH : ℕ) : 0 ≤ xeddsaSimLoss qS qH := by
  unfold xeddsaSimLoss deltaWide
  have : (0 : ℝ) < (l25519 : ℝ) := by exact_mod_cast l25519_pos
  positivity

/-- HVZK signing-simulation bound for `GapDhWithSignRo`. -/
theorem gapDhWithSignRo_le_sim (P : Primitives) (hWF : WellFormedPrimitivesδ P)
    (C : XeddsaCurveWitness P) (A : GapDhWithSignRoAdv) (hA : A.Bounded) :
    GapDhWithSignRo P P.isValidDhTriple P.pow8 A ≤
      (𝒟[gapDhWithSignSimExp P C P.isValidDhTriple P.pow8 A] {true}).toReal +
        xeddsaSimLoss A.q_sig (xeddsaChalBudget A.q_ro A.q_verify A.q_prim_sigSign) := by
  let _ := hWF
  let : MeasurableSpace Bool := ⊤
  let : MeasurableSpace (Bytes × sha512RoSpec.QueryCache) := ⊤
  obtain ⟨_, hq_sig, _, hq_ro, hq_ver, hq_psig⟩ := hA
  refine toReal_le_add_of_measureETVDist_le _ _ (xeddsaSimLoss_nonneg _ _)
    (measureETVDist_bind_probComp_le sampleScalar32 _ _ fun u =>
      measureETVDist_bind_probComp_le sampleScalar32 _ _ fun v => ?_)
  set U := P.x25519Base u; set V := P.x25519Base v
  let winFn : Bytes × sha512RoSpec.QueryCache → Bool := fun z => P.pow8 z.1 == P.pow8 (P.x25519 u V)
  have hL : (let sigImpl : QueryImpl sigOracleSpec Sha512RoComp := fun (.sign m) => do
        let r ← liftM (m := ProbComp) sampleRandom64; simulateQ sha512RoImpl (xeddsaSignRo P u m r)
      let ddhImpl : QueryImpl gapDhOracleSpec Sha512RoComp := fun (X, Y, Z) => pure (P.isValidDhTriple X Y Z)
      do let Z ← (simulateQ (primBaseRoImpl P + (sigImpl + ddhImpl)) (A.run U V)).run' ∅
         return (P.pow8 Z == P.pow8 (P.x25519 u V))) =
      winFn <$> (Prod.map id projNonH1 <$> (simulateQ (impl₀ P P.isValidDhTriple u) (A.run U V)).run ∅) := by
    simp [mkRomImpl, primBaseRoImpl, StateT.run'_eq, Functor.map_map, bind_pure_comp, winFn, U, V]; rfl
  have hR : gapDhWithSignSimExpAt P P.isValidDhTriple P.pow8 u v (C.edSign (clampedScalarZMod u)) A =
      winFn <$> (Prod.map id projNonH1 <$> (simulateQ (impl₃ P P.isValidDhTriple U (C.edSign (clampedScalarZMod u))) (A.run U V)).run ∅) := by
    unfold gapDhWithSignSimExpAt gapDhWithSignSimRun; simp [mkRomImpl, primBaseRoImpl, StateT.run'_eq, Functor.map_map, bind_pure_comp, winFn, U, V]; rfl
  change measureETVDist _ (gapDhWithSignSimExpAt P P.isValidDhTriple P.pow8 u v (C.edSign (clampedScalarZMod u)) A) ≤ _
  rw [hL, hR]
  exact (measureETVDist_map_le _ _ winFn Measurable.of_discrete).trans
    (measureETVDist_projNonH1_impl₀_impl₃_le P C P.isValidDhTriple u (A.run U V) (hq_sig U V)
      (isQueryBoundP_growth_of_bounds (hq_ro U V) (hq_ver U V) (hq_psig U V)))

/-- HVZK signing-simulation bound for `GapSigEufCmaRo`. -/
theorem gapSigEufCmaRo_le_sim (P : Primitives) (hWF : WellFormedPrimitivesδ P)
    (C : XeddsaCurveWitness P) (A : GapSigEufCmaRoAdv) (hA : A.Bounded) :
    GapSigEufCmaRo P P.isValidDhTriple A ≤
      (𝒟[gapSigEufCmaSimExp P C P.isValidDhTriple A] {true}).toReal +
        xeddsaSimLoss A.q_sig (xeddsaChalBudget A.q_ro A.q_verify A.q_prim_sigSign) := by
  let : MeasurableSpace Bool := ⊤
  let : MeasurableSpace (((Bytes × Bytes) × List Bytes) × sha512RoSpec.QueryCache) := ⊤
  obtain ⟨hq_sig, _, _, hq_ro, hq_ver, hq_psig⟩ := hA
  refine toReal_le_add_of_measureETVDist_le _ _ (xeddsaSimLoss_nonneg _ _)
    (measureETVDist_bind_probComp_le sampleScalar32 _ _ fun sk => ?_)
  set pk := P.x25519Base sk
  set oa := (simulateQ logSigQuery (A.run pk)).run ([] : List Bytes)
  let post : ((Bytes × Bytes) × List Bytes) × sha512RoSpec.QueryCache → ProbComp Bool := fun z =>
    (fun ok : Bool => ok && decide (z.1.1.1 ∉ z.1.2)) <$>
      (simulateQ sha512RoImpl (xeddsaVerifyRo P pk z.1.1.1 z.1.1.2)).run' z.2
  have hRewrite (sigH : QueryImpl sigOracleSpec Sha512RoComp) :
      (let sigImpl : QueryImpl sigOracleSpec (StateT (List Bytes) Sha512RoComp) :=
         fun (.sign m) => do let sig ← liftM (m := Sha512RoComp) (sigH (.sign m)); modify (m :: ·); return sig
       let ddhImpl : QueryImpl gapDhOracleSpec (StateT (List Bytes) Sha512RoComp) :=
         fun (X, Y, Z) => pure (P.isValidDhTriple X Y Z)
       let fullImpl := (primBaseRoImpl P).liftTarget (StateT (List Bytes) Sha512RoComp) + (sigImpl + ddhImpl)
       (do let ((mStar, sigStar), signedMsgs) ← (simulateQ fullImpl (A.run pk)).run []
           let ok ← simulateQ sha512RoImpl (xeddsaVerifyRo P pk mStar sigStar)
           return (ok && decide (mStar ∉ signedMsgs))).run' ∅) =ᵈ
      ((Prod.map id projNonH1 <$> (simulateQ (mkRomImpl P P.isValidDhTriple sha512RoImpl sigH) oa).run ∅) >>= post) := by
    dsimp only
    rw [simulateQ_stateSig_eq_logSigQuery P P.isValidDhTriple sigH (A.run pk) []]
    have hunf : (((simulateQ (mkRomImpl P P.isValidDhTriple sha512RoImpl sigH) oa) >>= fun out =>
        (simulateQ sha512RoImpl (xeddsaVerifyRo P pk out.1.1 out.1.2)) >>= fun ok =>
          pure (ok && decide (out.1.1 ∉ out.2))).run' ∅) =
        ((simulateQ (mkRomImpl P P.isValidDhTriple sha512RoImpl sigH) oa).run ∅ >>= post) := by
      simp [StateT.run'_eq, StateT.run_bind, map_bind, Functor.map_map, bind_pure_comp, post]
    let ddhB : QueryImpl gapDhOracleSpec Sha512RoComp := fun (X, Y, Z) => pure (P.isValidDhTriple X Y Z)
    have hEqImpl : primBaseRoImpl P + (sigH + ddhB) = mkRomImpl P P.isValidDhTriple sha512RoImpl sigH := rfl
    rw [show (fun x : DdhQuery => match x with | (X, Y, Z) => (pure (P.isValidDhTriple X Y Z) : Sha512RoComp Bool)) =
      ddhB from rfl, hEqImpl]
    change _ =ᵈ _
    rw [hunf, bind_map_left]
    exact EvalDistEq.bind EvalDistEq.rfl fun z => (evalDistEq_xeddsaVerifyRo_projNonH1 P C sk z.1.1.1 z.1.1.2 z.2).map _
  have hL : (let pk' := P.sigPkGen sk
      let sigImpl : QueryImpl sigOracleSpec (StateT (List Bytes) Sha512RoComp) := fun (.sign m) => do
        let r ← liftM (m := ProbComp) sampleRandom64
        let sig ← liftM (m := Sha512RoComp) (simulateQ sha512RoImpl (xeddsaSignRo P sk m r))
        modify (m :: ·); return sig
      let ddhImpl : QueryImpl gapDhOracleSpec (StateT (List Bytes) Sha512RoComp) :=
        fun (X, Y, Z) => pure (P.isValidDhTriple X Y Z)
      let fullImpl := (primBaseRoImpl P).liftTarget (StateT (List Bytes) Sha512RoComp) + (sigImpl + ddhImpl)
      (do let ((mStar, sigStar), signedMsgs) ← (simulateQ fullImpl (A.run pk')).run []
          let ok ← simulateQ sha512RoImpl (xeddsaVerifyRo P pk' mStar sigStar)
          return (ok && decide (mStar ∉ signedMsgs))).run' ∅) =ᵈ
      ((Prod.map id projNonH1 <$> (simulateQ (impl₀ P P.isValidDhTriple sk) oa).run ∅) >>= post) := by
    dsimp only; rw [hWF.sigPkGen_eq_x25519Base]
    let sigA : QueryImpl sigOracleSpec (StateT (List Bytes) Sha512RoComp) := fun (.sign m) => do
      let r ← liftM (m := ProbComp) sampleRandom64
      let sig ← liftM (m := Sha512RoComp) (simulateQ sha512RoImpl (xeddsaSignRo P sk m r))
      modify (m :: ·); return sig
    let sigB : QueryImpl sigOracleSpec (StateT (List Bytes) Sha512RoComp) := fun (.sign m) => do
      let sig ← liftM (m := Sha512RoComp) (sigRoImpl₀ P sk (.sign m))
      modify (m :: ·); return sig
    let ddhImpl : QueryImpl gapDhOracleSpec (StateT (List Bytes) Sha512RoComp) :=
      fun (X, Y, Z) => pure (P.isValidDhTriple X Y Z)
    have hsig : sigA = sigB := by funext ⟨m⟩; simp only [sigA, sigB, sigRoImpl₀, monadLift_bind, bind_assoc]; rfl
    change (let fullImpl := (primBaseRoImpl P).liftTarget (StateT (List Bytes) Sha512RoComp) + (sigA + ddhImpl); _) =ᵈ _
    rw [hsig]; exact hRewrite (sigRoImpl₀ P sk)
  have hR : gapSigEufCmaSimExpAt P P.isValidDhTriple sk (C.edSign (clampedScalarZMod sk)) A =ᵈ
      ((Prod.map id projNonH1 <$> (simulateQ (impl₃ P P.isValidDhTriple pk (C.edSign (clampedScalarZMod sk))) oa).run ∅) >>= post) :=
    hRewrite (sigRoImpl₃ P pk (C.edSign (clampedScalarZMod sk)))
  change measureETVDist _ (gapSigEufCmaSimExpAt P P.isValidDhTriple sk (C.edSign (clampedScalarZMod sk)) A) ≤ _
  exact (show measureETVDist _ _ = measureETVDist _ _ by
    dsimp only [measureETVDist]; rw [hL.evalDist_eq, hR.evalDist_eq]).trans_le
    ((measureETVDist_bind_le _ _ post Measurable.of_discrete).trans
      (measureETVDist_projNonH1_impl₀_impl₃_le P C P.isValidDhTriple sk oa
        (isQueryBoundP_logSigQuery (hq_sig pk) [])
        (isQueryBoundP_logSigQuery (isQueryBoundP_growth_of_bounds (hq_ro pk) (hq_ver pk) (hq_psig pk)) [])))

end Computational.Proofs.SignalPqxdh.XeddsaRom.HvzkSim

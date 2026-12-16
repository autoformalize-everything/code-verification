/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.XeddsaRom.Statements -- proof-setup: allow-public-import
import VCVio.OracleComp.EvalDist.Measure
import ProofLib.Solvers

/-!
# Concrete and SHA-512 ROM XEdDSA sign-then-verify roundtrip

**Checked by Lean.** Discharges `XeddsaSignRoundtrip` under `XeddsaCurveLaws`: deterministic
roundtrip correctness of `xeddsaSignRef`, preservation of `WellFormedPrimitivesδ`, and probability-1
roundtrip correctness of `xeddsaSignRo` and `xeddsaVerifyRo` in the shared SHA-512 random-oracle
cache.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Computational.Proofs.SignalPqxdh.XeddsaRom.Roundtrip

open OracleComp OracleSpec
open scoped OracleSpec.PrimitiveQuery
open _root_.SignalPqxdh (
  Bytes Primitives WellFormedPrimitivesδ
  clampScalar25519 fitBytesRef xeddsaVerifyRef
)
open Computational.Proofs.SignalPqxdh.XeddsaRom.PrimeL25519 (
  l25519 encodeScalarBytes decodeScalarBytes xeddsaHashPrefix clampedScalarZMod
  encodeScalarBytes_length encodeScalarBytes_zero decodeScalarBytes_encodeScalarBytes
  encodeScalarBytes_byte31_lt_32 clampScalar25519_length
)
open Computational.Proofs.SignalPqxdh.XeddsaRom.Statements (
  zeroScalar32 edDummy edBaseMul xeddsaSignRef
  sha512RoSpec sha512RoBaseImpl sha512RoImpl xeddsaSignRo xeddsaVerifyRo
  XeddsaCurveWitness XeddsaCurveLaws XeddsaSignRoundtrip
)

private theorem packedByte63_props {bS bSign : UInt8} (hbS : bS.toNat < 32) :
    (((bS &&& 0x7F) ||| (bSign &&& 0x80)) &&& 0x60) = 0 ∧
    ((((bS &&& 0x7F) ||| (bSign &&& 0x80)) &&& 0x80) >>> 7) = ((bSign &&& 0x80) >>> 7) ∧
    (((bS &&& 0x7F) ||| (bSign &&& 0x80)) &&& 0x7F) = bS := by
  have hof (b : UInt8) : UInt8.ofNat b.toNat = b := UInt8.toNat_inj.mp (UInt8.toNat_ofNat_of_lt' b.toBitVec.isLt)
  have hdich : (bSign &&& 0x80) = 0 ∨ (bSign &&& 0x80) = 0x80 := by
    simpa [hof bSign] using
      (by decide : ∀ i : Fin 256, (UInt8.ofNat i.val &&& 0x80) = 0 ∨ (UInt8.ofNat i.val &&& 0x80) = 0x80)
        ⟨bSign.toNat, bSign.toBitVec.isLt⟩
  have hchk : ∀ (i : Fin 32) (s : Bool),
      let b := UInt8.ofNat i.val
      let hi : UInt8 := if s then 0x80 else 0
      (((b &&& 0x7F) ||| hi) &&& 0x60) = 0 ∧
      ((((b &&& 0x7F) ||| hi) &&& 0x80) >>> 7) = (hi >>> 7) ∧
      (((b &&& 0x7F) ||| hi) &&& 0x7F) = b := by decide
  rcases hdich with h | h <;> rw [h]
  · simpa [hof bS] using hchk ⟨bS.toNat, hbS⟩ false
  · simpa [hof bS] using hchk ⟨bS.toNat, hbS⟩ true

theorem edDummy_represents {P : Primitives} (C : XeddsaCurveWitness P) :
    ∃ y₀ : ZMod l25519, C.RepresentsEd y₀ (edDummy P) := by
  obtain ⟨pt, hmont, hrep⟩ := C.montToEd_base zeroScalar32 0 (Or.inl rfl)
  exact ⟨_, by unfold edDummy; rw [hmont]; exact hrep⟩

theorem edBaseMul_represents {P : Primitives} (C : XeddsaCurveWitness P) (x : ZMod l25519) :
    C.RepresentsEd x (edBaseMul P (encodeScalarBytes x)) := by
  obtain ⟨_, hy₀⟩ := edDummy_represents C
  unfold edBaseMul
  rw [show zeroScalar32 = encodeScalarBytes 0 from encodeScalarBytes_zero.symm]
  simpa using C.dsmb_represents 0 x hy₀

theorem compress_edBaseMul {P : Primitives} (C : XeddsaCurveWitness P) (x : ZMod l25519) :
    P.compress (edBaseMul P (encodeScalarBytes x)) = C.compressEd x :=
  C.compress_of_represents (edBaseMul_represents C x)

/-- Pure signature assembly from 64-byte nonce and challenge digests, shared by `xeddsaSignRef` and
`xeddsaSignRo`. -/
@[expose] def xeddsaSignFromDigests (P : Primitives) (sk h1Digest hDigest : Bytes) : Bytes :=
  let keyData := clampScalar25519 sk
  let a := P.scalarFromBytesModOrder keyData
  let edPk := edBaseMul P a
  let capA := P.compress edPk
  let signBitByte : UInt8 := capA.getD 31 0 &&& 0x80
  let r := P.scalarFromWide h1Digest
  let capR := P.compress (edBaseMul P r)
  let h := P.scalarFromWide hDigest
  let s := P.scalarAdd (P.scalarMul h a) r
  capR ++ s.take 31 ++ [(s.getD 31 0 &&& 0x7F) ||| signBitByte]

private theorem xeddsaSignFromDigests_verify_parts {P : Primitives} (C : XeddsaCurveWitness P)
    (sk h1Digest hDigest : Bytes) :
    let keyData := clampScalar25519 sk
    let a := P.scalarFromBytesModOrder keyData
    let capA := P.compress (edBaseMul P a)
    let capR := P.compress (edBaseMul P (P.scalarFromWide h1Digest))
    let sig := xeddsaSignFromDigests P sk h1Digest hDigest
    let pk := P.x25519Base sk
    (pk.length == 32 && sig.length == 64 && ((sig.getD 63 0 &&& 0x60) == 0)) = true ∧
      ∃ edPk : VerifiedLibraries.Common.EdPoint,
        P.montToEd pk ((sig.getD 63 0 &&& 0x80) >>> 7) = some edPk ∧
        P.compress edPk = capA ∧ sig.take 32 = capR ∧
        (let minusCapA := P.edNeg edPk
         let sRaw := sig.drop 32
         let sClamped := sRaw.take 31 ++ [sRaw.getD 31 0 &&& 0x7F]
         let h := P.scalarFromWide hDigest
         let sScalar := P.scalarFromBytesModOrder sClamped
         (P.compress (P.doubleScalarMulBasepoint h minusCapA sScalar) == sig.take 32) = true) := by
  dsimp only
  set aScalar : ZMod l25519 := clampedScalarZMod sk
  have ha_eq : P.scalarFromBytesModOrder (clampScalar25519 sk) = encodeScalarBytes aScalar := by
    rw [C.scalarMod_eq, show fitBytesRef 32 (clampScalar25519 sk) = clampScalar25519 sk by simp [fitBytesRef]]; rfl
  set capA := P.compress (edBaseMul P (P.scalarFromBytesModOrder (clampScalar25519 sk)))
  have hcapA_eq : capA = C.compressEd aScalar := by dsimp only [capA]; rw [ha_eq, compress_edBaseMul C]
  set rScalar : ZMod l25519 := decodeScalarBytes (fitBytesRef 64 h1Digest)
  have hr_eq : P.scalarFromWide h1Digest = encodeScalarBytes rScalar := C.scalarWide_eq h1Digest
  set capR := P.compress (edBaseMul P (P.scalarFromWide h1Digest))
  have hcapR_eq : capR = C.compressEd rScalar := by dsimp only [capR]; rw [hr_eq, compress_edBaseMul C]
  have hcapR_len : capR.length = 32 := hcapR_eq ▸ C.compressEd_len rScalar
  set hScalar : ZMod l25519 := decodeScalarBytes (fitBytesRef 64 hDigest)
  have hh_eq : P.scalarFromWide hDigest = encodeScalarBytes hScalar := C.scalarWide_eq hDigest
  set sVal : ZMod l25519 := hScalar * aScalar + rScalar
  set sBytes := P.scalarAdd (P.scalarMul (P.scalarFromWide hDigest)
    (P.scalarFromBytesModOrder (clampScalar25519 sk))) (P.scalarFromWide h1Digest)
  have hsBytes_eq : sBytes = encodeScalarBytes sVal := by
    dsimp only [sBytes, sVal]; rw [hh_eq, ha_eq, hr_eq, C.scalarMul_eq, C.scalarAdd_eq]
  have hsBytes_len : sBytes.length = 32 := hsBytes_eq ▸ encodeScalarBytes_length sVal
  obtain ⟨hb63_60, hb63_sign, hb63_7f⟩ :=
    packedByte63_props (bSign := capA.getD 31 0) (hsBytes_eq ▸ encodeScalarBytes_byte31_lt_32 sVal)
  set b63 : UInt8 := (sBytes.getD 31 0 &&& 0x7F) ||| (capA.getD 31 0 &&& 0x80)
  set sig := xeddsaSignFromDigests P sk h1Digest hDigest
  have hsig_def : sig = capR ++ sBytes.take 31 ++ [b63] := rfl
  have hsig_len : sig.length = 64 := by rw [hsig_def]; list_solve
  have hsig_getD63 : sig.getD 63 0 = b63 := by rw [hsig_def]; list_solve
  have hsignBit_eq : ((sig.getD 63 0 &&& 0x80) >>> 7) = C.edSign aScalar := by
    rw [hsig_getD63, hb63_sign, hcapA_eq, C.compressEd_signBit]
  obtain ⟨edPk, hmont, hrep_raw⟩ := C.montToEd_base sk (C.edSign aScalar) (C.edSign_bool aScalar)
  have hrep_edPk : C.RepresentsEd aScalar edPk := by
    simpa only [aScalar, beq_self_eq_true, ↓reduceIte] using hrep_raw
  have hsig_take32 : sig.take 32 = capR := by rw [hsig_def]; list_solve
  have hsig_drop32 : sig.drop 32 = sBytes.take 31 ++ [b63] := by rw [hsig_def]; list_solve
  refine ⟨by rw [C.x25519Base_len sk, hsig_len, hsig_getD63, hb63_60]; rfl,
    edPk, hsignBit_eq ▸ hmont, (C.compress_of_represents hrep_edPk).trans hcapA_eq.symm, hsig_take32, ?_⟩
  have hsClamped_eq : (sig.drop 32).take 31 ++ [(sig.drop 32).getD 31 0 &&& 0x7F] = sBytes := by
    have hget : (sig.drop 32).getD 31 0 = b63 := by rw [hsig_drop32]; list_solve
    have htk : (sig.drop 32).take 31 = sBytes.take 31 := by rw [hsig_drop32]; list_solve
    rw [hget, htk, hb63_7f]
    have : ∀ l : Bytes, l.length = 32 → l.take 31 ++ [l.getD 31 0] = l := fun l hl => by list_solve
    exact this sBytes hsBytes_len
  rw [hsClamped_eq, hsBytes_eq, C.scalarMod_eq,
    show fitBytesRef 32 (encodeScalarBytes sVal) = encodeScalarBytes sVal by simp [fitBytesRef],
    decodeScalarBytes_encodeScalarBytes, hh_eq, hsig_take32, hcapR_eq]
  have hdsmb := C.dsmb_represents hScalar sVal (C.edNeg_represents hrep_edPk)
  rw [show hScalar * (-aScalar) + sVal = rScalar by dsimp only [sVal]; ring] at hdsmb
  rw [C.compress_of_represents hdsmb]
  exact beq_self_eq_true _

/-- Honest signing `xeddsaSignRef P` passes `xeddsaVerifyRef P (P.x25519Base sk)` under
`XeddsaCurveLaws P`. -/
theorem xeddsaSignRef_correct {P : Primitives} (hCurve : XeddsaCurveLaws P) (sk m rand : Bytes) :
    xeddsaVerifyRef P (P.x25519Base sk) m (xeddsaSignRef P sk m rand) = true := by
  obtain ⟨C⟩ := hCurve
  set h1Digest := P.sha512 (xeddsaHashPrefix ++ clampScalar25519 sk ++ m ++ fitBytesRef 64 rand)
  set capA := P.compress (edBaseMul P (P.scalarFromBytesModOrder (clampScalar25519 sk)))
  set hDigest := P.sha512 (P.compress (edBaseMul P (P.scalarFromWide h1Digest)) ++ capA ++ m)
  obtain ⟨hguard, edPk, hmont, hcompA, htakeR, hcheck⟩ := xeddsaSignFromDigests_verify_parts C sk h1Digest hDigest
  change xeddsaVerifyRef P (P.x25519Base sk) m (xeddsaSignFromDigests P sk h1Digest hDigest) = true
  unfold xeddsaVerifyRef
  rw [hguard]; simp only [↓reduceIte]; rw [hmont]; dsimp only; rw [hcompA]
  rw [show P.sha512 ((xeddsaSignFromDigests P sk h1Digest hDigest).take 32 ++ capA ++ m) = hDigest by rw [htakeR]]
  exact hcheck

/-- Overriding `sigSign` with `xeddsaSignRef P` preserves `WellFormedPrimitivesδ` under
`XeddsaCurveLaws P`. -/
theorem wellFormedPrimitivesδ_with_xeddsaSignRef {P : Primitives}
    (hwf : WellFormedPrimitivesδ P) (hCurve : XeddsaCurveLaws P) :
    WellFormedPrimitivesδ { P with sigSign := xeddsaSignRef P } := by
  have hsig : ∀ sk msg r, P.sigVerify (P.sigPkGen sk) msg (xeddsaSignRef P sk msg r) = true := fun sk msg r => by
    rw [hwf.sigVerify_eq_xeddsaVerifyRef, hwf.sigPkGen_eq_x25519Base]
    exact xeddsaSignRef_correct hCurve sk msg r
  rcases hwf with ⟨h1, h2, h3, h4, h5, h6⟩
  exact ⟨by cases h1; constructor <;> assumption, by cases h2; constructor <;> assumption,
    by cases h3; constructor <;> assumption, by cases h4; constructor <;> assumption,
    by cases h5; constructor <;> assumption, by cases h6; constructor <;> assumption⟩

/-- In the SHA-512 ROM, `xeddsaSignRo` followed by `xeddsaVerifyRo` in the shared cache accepts
with probability `1`. -/
theorem xeddsaSignRo_verifyRo_prob_one {P : Primitives} (hCurve : XeddsaCurveLaws P)
    (sk m rand : Bytes) (cache : sha512RoSpec.QueryCache) :
    𝒟[(simulateQ sha512RoImpl (do
        let sig ← xeddsaSignRo P sk m rand
        xeddsaVerifyRo P (P.x25519Base sk) m sig)).run' cache] {true} = 1 := by
  obtain ⟨C⟩ := hCurve
  show 𝒟[_] {b : Bool | b = true} = 1
  rw [evalDist_apply_setOf_eq_one_iff_forall_mem_support]
  intro b hb
  have hqrun {α : Type} (t : Bytes) (mx : Bytes → OracleComp sha512RoSpec α) (s : sha512RoSpec.QueryCache) :
      (simulateQ sha512RoImpl (liftM (OracleSpec.query (spec := sha512RoSpec) t) >>= mx)).run s =
        (sha512RoBaseImpl.withCaching t).run s >>= fun p : Bytes × sha512RoSpec.QueryCache =>
          (simulateQ sha512RoImpl (mx p.1)).run p.2 := by rw [simulateQ_query_bind, StateT.run_bind]; rfl
  rw [StateT.run'_eq, support_map] at hb
  obtain ⟨⟨bOut, cacheFinal⟩, hmem, rfl⟩ := hb
  unfold xeddsaSignRo at hmem
  simp only [bind_assoc, hqrun, mem_support_bind_iff, pure_bind] at hmem
  obtain ⟨⟨h1Val, cache1⟩, _, ⟨hVal, cache2⟩, hh2, hmem3⟩ := hmem
  have hcached := QueryImpl.withCaching_run_caches sha512RoBaseImpl _ cache1 (hVal, cache2) hh2
  obtain ⟨hguard, edPk, hmont, hcompA, htakeR, hcheck⟩ := xeddsaSignFromDigests_verify_parts C sk h1Val hVal
  change (bOut, cacheFinal) ∈ support ((simulateQ sha512RoImpl
    (xeddsaVerifyRo P (P.x25519Base sk) m (xeddsaSignFromDigests P sk h1Val hVal))).run cache2) at hmem3
  unfold xeddsaVerifyRo at hmem3
  rw [hguard] at hmem3; simp only [↓reduceIte] at hmem3; rw [hmont] at hmem3; dsimp only at hmem3
  rw [hqrun, hcompA, htakeR, QueryImpl.withCaching_run_some sha512RoBaseImpl hcached, pure_bind] at hmem3
  supp_solve [simulateQ_pure, StateT.run_pure, mem_support_pure_iff, htakeR, hcheck]

theorem xeddsaSignRoundtrip_holds : XeddsaSignRoundtrip :=
  ⟨fun _ hCurve sk m rand => xeddsaSignRef_correct hCurve sk m rand,
   fun _ hwf hCurve => wellFormedPrimitivesδ_with_xeddsaSignRef hwf hCurve,
   fun _ hCurve sk m rand cache => xeddsaSignRo_verifyRo_prob_one hCurve sk m rand cache⟩

end Computational.Proofs.SignalPqxdh.XeddsaRom.Roundtrip

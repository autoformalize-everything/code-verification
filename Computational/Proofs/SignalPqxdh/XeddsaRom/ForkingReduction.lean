/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.XeddsaRom.Statements -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.XeddsaRom.HvzkSim -- proof-setup: allow-public-import
public import VCVio.CryptoFoundations.ReplayForkCost
public import VCVio.CryptoFoundations.FiatShamir.Sigma.Fork
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.ProgramLogic.Relational.SimulateQ.UntilBad
import Mathlib.Algebra.Field.ZMod
import ProofLib.Solvers

/-!
# Forking-lemma reduction from `GapSigEufCmaRo` to standalone `GapDH`

**Checked by Lean.** Reduces XEdDSA EUF-CMA unforgeability in the SHA-512 random-oracle model with
an X25519 decisional Diffie-Hellman oracle (`GapSigEufCmaRo`) to standalone `GapDH` via conditional
challenge-digest lifting (`xeddsaModLoss`), 2-special soundness with clamped `±a` scalar recovery,
and a replay-forking reduction (`GapSigEufCmaRoBoundQuad` and `GapSigEufCmaRoBound`).
-/

public section

set_option autoImplicit false
set_option maxRecDepth 4096
set_option exponentiation.threshold 512

namespace Computational.Proofs.SignalPqxdh.XeddsaRom.ForkingReduction

open OracleComp OracleSpec
open scoped MeasureTheory ENNReal OracleSpec.PrimitiveQuery
open MeasureTheory (
  Measure lintegral_mono lintegral_add_right lintegral_const lintegral_const_mul measure_ne_top
)
open _root_.SignalPqxdh (
  Bytes Primitives PrimQuery primSpec PrimBaseSpec primImpl primBaseImpl isPrimQuery
  DdhQuery gapDhOracleSpec SigQuery sigOracleSpec sigAndDdhSpec
  GapDhAdv gapDhExp GapDH WellFormedPrimitivesδ onCurveKey
  clampScalar25519 fitBytesRef fitBytesRef_length scalarIsInRange
  word256ToBytes sampleBytes32 sampleScalar32 sampleRandom64
)
open Computational.Proofs.SignalPqxdh.XeddsaRom.PrimeL25519 (
  l25519 l25519_pos l25519_lt_two_pow_253
  encodeScalarBytes decodeScalarBytes xeddsaHashPrefix xeddsaHashPrefix_length
  clearSignBit32 scalarIsInRange_clearSignBit32_xeddsaHashPrefix
  clampedScalarZMod recoverClampedScalar recoverClampedScalar_length recoverClampedScalar_spec
)
open Computational.Proofs.SignalPqxdh.XeddsaRom.Statements (
  edDummy sha512RoSpec sha512RoBaseImpl Sha512RoComp sha512RoImpl
  xeddsaSignRo xeddsaVerifyRo primRoStep primRoImpl primBaseRoImpl
  XeddsaRomOracleSpec isRomPrimQuery isRomPrimVerifyQuery isRomPrimSigSignQuery
  isRomDirectRoQuery isRomSigChalQuery isRomDdhChalQuery
  GapSigEufCmaRoAdv gapSigEufCmaRoExp GapSigEufCmaRo
  XeddsaCurveWitness XeddsaCurveLaws
  wideRem deltaWide xeddsaChalBudget xeddsaSimLoss xeddsaModLoss
  GapSigEufCmaRoBoundQuad GapSigEufCmaRoBound
)
open Computational.Proofs.SignalPqxdh.XeddsaRom.HvzkSim (
  xeddsaSimSign gapSigEufCmaSimExpOnPk gapSigEufCmaSimExpAt gapSigEufCmaSimExp
  gapSigEufCmaRo_le_sim
  liftChalTo64 liftChalTo64_length decodeScalarBytes_fit64_liftChalTo64
  measureETVDist_sampleRandom64_liftChalTo64 fitBytesRef_of_length_eq
  isRomGrowthQuery isQueryBoundP_growth_of_bounds
  isH1 isH1_xeddsaHashPrefix_append isH1_eq_false_of_inRange uint8_shift_signBit_bool
)

attribute [local supp_simp]
  mem_support_pure_iff mem_support_bind_iff support_map Set.mem_image
  StateT.run_mk StateT.run_pure StateT.run_bind StateT.run_get StateT.run_set
  StateT.run_monadLift monadLift_self QueryImpl.ofLift_apply
  WriterT.run_pure' WriterT.run_bind' WriterT.run_map'

/-! ## Shared `unifSpec` lift and real-algebra helpers -/

private theorem simulateQ_comp_ofLift_unif {ι α : Type} {spec : OracleSpec ι}
    [MonadLiftT (OracleQuery unifSpec) (OracleComp spec)] (impl : QueryImpl spec ProbComp)
    (h : ∀ n, simulateQ impl (QueryImpl.ofLift unifSpec (OracleComp spec) n) = liftM (unifSpec.query n))
    (oa : ProbComp α) :
    simulateQ impl (simulateQ (QueryImpl.ofLift unifSpec (OracleComp spec)) oa) = oa := by
  rw [← QueryImpl.simulateQ_compose]
  have hid : impl ∘ₛ QueryImpl.ofLift unifSpec (OracleComp spec) = QueryImpl.id' unifSpec :=
    funext fun n => by rw [QueryImpl.apply_compose]; exact h n
  rw [hid, simulateQ_id']

private theorem isQueryBoundP_ofLift_unif {ι α : Type} {spec : OracleSpec ι}
    [MonadLiftT (OracleQuery unifSpec) (OracleComp spec)] (oa : ProbComp α) (pred : ι → Prop) [DecidablePred pred]
    (hpred : ∀ n, OracleComp.IsQueryBoundP (QueryImpl.ofLift unifSpec (OracleComp spec) n) pred 0) :
    OracleComp.IsQueryBoundP (simulateQ (QueryImpl.ofLift unifSpec (OracleComp spec)) oa) pred 0 := by
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind n _ ih =>
    rw [simulateQ_query_bind]
    exact (OracleComp.isQueryBoundP_bind (n := 0) (m := 0) (hpred n) fun u _ => ih u).mono (by bound_solve)

private theorem quad_le_of_le_of_nonneg_rhs {x y Q c B : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hQ : 0 < Q) (hB : 0 ≤ B)
    (hy : y * (y / Q - c) ≤ B) : x * (x / Q - c) ≤ B := by
  by_cases hneg : x / Q - c ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos hx hneg).trans hB
  · push Not at hneg
    have hdiv := div_le_div_of_nonneg_right hxy hQ.le
    exact (mul_le_mul hxy (by linarith) hneg.le (hx.trans hxy)).trans hy

private theorem quad_to_sqrt_bound {eps' Q L G : ℝ}
    (_heps : 0 ≤ eps') (hQ : 0 < Q) (hL : 0 < L) (hG : 0 ≤ G)
    (hquad : eps' * (eps' / Q - 1 / L) ≤ 2 * G) :
    eps' ≤ Real.sqrt (2 * Q * G) + Q / L := by
  have h1 := mul_le_mul_of_nonneg_left hquad hQ.le
  have h2 : Q * (eps' * (eps' / Q - 1 / L)) = eps' * (eps' - Q / L) := by
    calc Q * (eps' * (eps' / Q - 1 / L)) = eps' * (Q * (eps' / Q) - Q * (1 / L)) := by ring
      _ = eps' * (eps' - Q / L) := by rw [mul_div_cancel₀ eps' (ne_of_gt hQ), mul_one_div]
  have hR_sq : Real.sqrt (2 * Q * G) ^ 2 = 2 * Q * G := Real.sq_sqrt (by positivity)
  by_contra hlt; push Not at hlt
  have : 0 ≤ Real.sqrt (2 * Q * G) := Real.sqrt_nonneg _
  have : 0 ≤ Q / L := div_nonneg hQ.le hL.le
  nlinarith

/-- Derives the closed-form square-root bound `GapSigEufCmaRoBound` from `GapSigEufCmaRoBoundQuad`. -/
theorem gapSigEufCmaRoBound_of_quad (hQuad : GapSigEufCmaRoBoundQuad) : GapSigEufCmaRoBound := by
  intro P hWF hCurve A hA
  obtain ⟨B₂, hB₂_bound, hB₂_ddh, hB₂_prim, hB₂_quad⟩ := hQuad P hWF hCurve A hA
  refine ⟨B₂, hB₂_bound, hB₂_ddh, hB₂_prim, ?_⟩
  set q_H := xeddsaChalBudget A.q_ro A.q_verify A.q_prim_sigSign
  have hsqrt := quad_to_sqrt_bound (le_max_left _ _) (by positivity) (Nat.cast_pos.mpr l25519_pos)
    ENNReal.toReal_nonneg hB₂_quad
  change _ ≤ Real.sqrt (2 * ((q_H : ℝ) + 1) * GapDH P P.isValidDhTriple P.pow8 B₂) +
      ((q_H : ℝ) + 1) / (l25519 : ℝ) at hsqrt
  have := le_max_right (0 : ℝ) (GapSigEufCmaRo P P.isValidDhTriple A - xeddsaSimLoss A.q_sig q_H - xeddsaModLoss q_H)
  linarith

/-! ## 2-special soundness and clamped `±a` scalar recovery -/

private def sigRespBytes (sig : Bytes) : Bytes :=
  let sRaw := sig.drop 32; sRaw.take 31 ++ [sRaw.getD 31 0 &&& 0x7F]
private def sigRespScalar (sig : Bytes) : ZMod l25519 := decodeScalarBytes (fitBytesRef 32 (sigRespBytes sig))

private def xeddsaVerifyChalInput? (P : Primitives) (pk m sig : Bytes) : Option Bytes :=
  if pk.length == 32 && sig.length == 64 && ((sig.getD 63 0 &&& 0x60) == 0) then
    match P.montToEd pk ((sig.getD 63 0 &&& 0x80) >>> 7) with
    | none => none
    | some edPk => some (sig.take 32 ++ P.compress edPk ++ m)
  else none

private def xeddsaVerifyWithDigest (P : Primitives) (pk _m sig hDigest : Bytes) : Bool :=
  if pk.length == 32 && sig.length == 64 && ((sig.getD 63 0 &&& 0x60) == 0) then
    match P.montToEd pk ((sig.getD 63 0 &&& 0x80) >>> 7) with
    | none => false
    | some edPk =>
      let capR := sig.take 32
      let h := P.scalarFromWide hDigest
      let sScalar := P.scalarFromBytesModOrder (sigRespBytes sig)
      P.compress (P.doubleScalarMulBasepoint h (P.edNeg edPk) sScalar) == capR
  else false

private theorem xeddsaVerifyRo_eq (P : Primitives) (pk m sig : Bytes) :
    xeddsaVerifyRo P pk m sig =
      match xeddsaVerifyChalInput? P pk m sig with
      | none => pure false
      | some chalIn => do
          let hDigest ← liftM (OracleSpec.query (spec := sha512RoSpec) chalIn)
          return xeddsaVerifyWithDigest P pk m sig hDigest := by
  unfold xeddsaVerifyRo xeddsaVerifyChalInput? xeddsaVerifyWithDigest sigRespBytes
  split_ifs
  · dsimp only; cases P.montToEd pk ((sig.getD 63 0 &&& 0x80) >>> 7) <;> simp
  · simp

private theorem xeddsaVerifyWithDigest_spec {P : Primitives} (C : XeddsaCurveWitness P)
    {sk m sig hDigest : Bytes} (hacc : xeddsaVerifyWithDigest P (P.x25519Base sk) m sig hDigest = true) :
    sig.length = 64 ∧ ∃ y : ZMod l25519,
      (y = clampedScalarZMod sk ∨ y = -clampedScalarZMod sk) ∧
      xeddsaVerifyChalInput? P (P.x25519Base sk) m sig = some (sig.take 32 ++ C.compressEd y ++ m) ∧
      sig.take 32 = C.compressEd (decodeScalarBytes (fitBytesRef 64 hDigest) * (-y) + sigRespScalar sig) ∧
      isH1 (sig.take 32 ++ C.compressEd y ++ m) = false ∧
      (sig.take 32 ++ C.compressEd y ++ m).drop 64 = m := by
  unfold xeddsaVerifyWithDigest at hacc
  split_ifs at hacc with hg
  have hsig_len : sig.length = 64 := by simp only [Bool.and_eq_true, beq_iff_eq] at hg; exact hg.1.2
  obtain ⟨edPk, hmont, hrep⟩ := C.montToEd_base sk _ (uint8_shift_signBit_bool (sig.getD 63 0))
  set y : ZMod l25519 := if ((sig.getD 63 0 &&& 0x80) >>> 7) == C.edSign (clampedScalarZMod sk)
    then clampedScalarZMod sk else -clampedScalarZMod sk
  rw [hmont] at hacc; dsimp only at hacc; rw [beq_iff_eq] at hacc
  have hdsmb := C.dsmb_represents (decodeScalarBytes (fitBytesRef 64 hDigest)) (sigRespScalar sig)
    (C.edNeg_represents hrep)
  have hsm : encodeScalarBytes (sigRespScalar sig) = P.scalarFromBytesModOrder (sigRespBytes sig) :=
    (C.scalarMod_eq (sigRespBytes sig)).symm
  rw [← C.scalarWide_eq hDigest, hsm] at hdsmb
  have hcapR_eq : sig.take 32 =
      C.compressEd (decodeScalarBytes (fitBytesRef 64 hDigest) * (-y) + sigRespScalar sig) := by
    rw [← hacc, C.compress_of_represents hdsmb]
  have hcapR_len : (sig.take 32).length = 32 := hcapR_eq ▸ C.compressEd_len _
  have hAy_len := C.compressEd_len y
  refine ⟨hsig_len, y, by dsimp only [y]; split_ifs <;> simp,
    by unfold xeddsaVerifyChalInput?; rw [ite_eq_left hg, hmont]; dsimp only; rw [C.compress_of_represents hrep],
    hcapR_eq, by rw [List.append_assoc]; exact isH1_eq_false_of_inRange hcapR_len (hcapR_eq ▸ C.compressEd_inRange _),
    by list_solve⟩

/-- Recovers a 32-byte clamped X25519 scalar from two signatures `(sig₁, sig₂)` and distinct
    challenges `(h₁, h₂)` in `ZMod l25519`. -/
private def extractClampedKey (sig₁ sig₂ : Bytes) (h₁ h₂ : ZMod l25519) : Bytes :=
  recoverClampedScalar ((sigRespScalar sig₁ - sigRespScalar sig₂) * (h₁ - h₂)⁻¹)

private theorem x25519_extractClampedKey_eq {P : Primitives}
    (hWF : WellFormedPrimitivesδ P) (C : XeddsaCurveWitness P)
    {sk v m₁ sig₁ w₁ m₂ sig₂ w₂ : Bytes} {h₁ h₂ : ZMod l25519}
    (hsk_len : sk.length = 32)
    (hacc₁ : xeddsaVerifyWithDigest P (P.x25519Base sk) m₁ sig₁ w₁ = true)
    (hacc₂ : xeddsaVerifyWithDigest P (P.x25519Base sk) m₂ sig₂ w₂ = true)
    (hchal : xeddsaVerifyChalInput? P (P.x25519Base sk) m₁ sig₁ =
      xeddsaVerifyChalInput? P (P.x25519Base sk) m₂ sig₂)
    (hh₁ : decodeScalarBytes (fitBytesRef 64 w₁) = h₁)
    (hh₂ : decodeScalarBytes (fitBytesRef 64 w₂) = h₂) (hne : h₁ ≠ h₂) :
    P.x25519 (extractClampedKey sig₁ sig₂ h₁ h₂) (P.x25519Base v) = P.x25519 sk (P.x25519Base v) := by
  have hpm_ext : let aExt := (sigRespScalar sig₁ - sigRespScalar sig₂) * (h₁ - h₂)⁻¹
      aExt = clampedScalarZMod sk ∨ aExt = -clampedScalarZMod sk := by
    obtain ⟨hsig₁, y₁, hy₁_pm, hchal₁, hcapR₁, _, _⟩ := xeddsaVerifyWithDigest_spec C hacc₁
    obtain ⟨hsig₂, y₂, _, hchal₂, hcapR₂, _, _⟩ := xeddsaVerifyWithDigest_spec C hacc₂
    rw [hh₁] at hcapR₁; rw [hh₂] at hcapR₂
    have hconcat : sig₁.take 32 ++ (C.compressEd y₁ ++ m₁) = sig₂.take 32 ++ (C.compressEd y₂ ++ m₂) := by
      rw [hchal₁, hchal₂] at hchal; simpa [List.append_assoc] using Option.some.inj hchal
    have hlenR₁ : (sig₁.take 32).length = 32 := by list_solve
    have hlenR₂ : (sig₂.take 32).length = 32 := by list_solve
    have hR_eq : sig₁.take 32 = sig₂.take 32 := by cursor_solve
    have hrest : C.compressEd y₁ ++ m₁ = C.compressEd y₂ ++ m₂ :=
      List.append_cancel_left (hR_eq ▸ hconcat)
    have hlenA₁ := C.compressEd_len y₁; have hlenA₂ := C.compressEd_len y₂
    have hA_eq : C.compressEd y₁ = C.compressEd y₂ := by cursor_solve
    obtain rfl : y₁ = y₂ := C.compressEd_inj hA_eq
    have hlin : h₁ * (-y₁) + sigRespScalar sig₁ = h₂ * (-y₁) + sigRespScalar sig₂ :=
      C.compressEd_inj (by rw [← hcapR₁, ← hcapR₂, hR_eq])
    have hsub : sigRespScalar sig₁ - sigRespScalar sig₂ = (h₁ - h₂) * y₁ := by
      calc sigRespScalar sig₁ - sigRespScalar sig₂
          = (h₁ * (-y₁) + sigRespScalar sig₁) - (h₂ * (-y₁) + sigRespScalar sig₂) + (h₁ - h₂) * y₁ := by ring
        _ = (h₁ - h₂) * y₁ := by rw [hlin, sub_self, zero_add]
    dsimp only
    rwa [hsub, mul_right_comm, mul_inv_cancel₀ (sub_ne_zero.mpr hne), one_mul]
  obtain ⟨_, hpm⟩ := recoverClampedScalar_spec hpm_ext
  exact hWF.x25519_congr_of_base_eq _ sk (P.x25519Base v) (recoverClampedScalar_length _) hsk_len
    (Or.inl (hWF.canon_base v)) (C.x25519Base_eq_of_clamped_pm _ _ hpm)

/-! ## Challenge-oracle spec and deterministic side-oracle commutation -/

private abbrev ChalZModSpec : OracleSpec (ℕ ⊕ Unit) := unifSpec + (Unit →ₒ ZMod l25519)

noncomputable local instance : OracleSpec.UniformAnswerMeasure (Unit →ₒ ZMod l25519) :=
  OracleSpec.UniformAnswerMeasure.ofFiniteNonempty (Unit →ₒ ZMod l25519)

private noncomputable def evalChalZMod : QueryImpl ChalZModSpec ProbComp :=
  QueryImpl.ofLift unifSpec ProbComp + uniformSampleImpl (spec := (Unit →ₒ ZMod l25519))

private theorem evalChalZMod_evalDistEq {α : Type} (oa : OracleComp ChalZModSpec α) :
    simulateQ evalChalZMod oa =ᵈ oa := by
  let _ : MeasurableSpace α := ⊤
  refine EvalDistEq.of_evalDist_eq (evalDist_simulateQ_eq_of_forall _ (fun t => ?_) oa)
  rw [OracleSpec.AnswerMeasure.toMeasure_eq_uniformOn]
  rcases t with n | u
  · simp only [evalChalZMod, QueryImpl.add_apply_inl, QueryImpl.ofLift_eq_id', QueryImpl.id'_apply]
    exact evalDist_liftM_query_uniform (spec := unifSpec) n
  · let _ : MeasurableSpace (ZMod l25519) := ⊤
    let _ : MeasurableSpace (ChalZModSpec.Range (Sum.inr u)) := ⊤
    simp only [evalChalZMod, QueryImpl.add_apply_inr, uniformSampleImpl_apply]
    exact SampleableType.evalDist_uniformSample

abbrev ForkSpec : OracleSpec (((ℕ ⊕ PrimQuery) ⊕ DdhQuery) ⊕ Unit) :=
  (PrimBaseSpec + gapDhOracleSpec) + (Unit →ₒ ZMod l25519)

private def primEval (P : Primitives) : (q : PrimQuery) → primSpec.Range q
  | .x25519 sk pk          => P.x25519 sk pk
  | .x25519Base sk         => P.x25519Base sk
  | .isCanonical pk        => P.isCanonical pk
  | .pow8 pk               => P.pow8 pk
  | .sigPkGen sk           => P.sigPkGen sk
  | .sigSign sk m r        => P.sigSign sk m r
  | .sigVerify pk m sg     => P.sigVerify pk m sg
  | .kemKeyGen seed        => P.kemKeyGen seed
  | .kemEncaps pk r        => P.kemEncaps pk r
  | .kemDecaps sk ct       => P.kemDecaps sk ct
  | .hkdfDerive96 ikm      => P.hkdfDerive96 ikm
  | .rootCreateChain rk dh => P.rootCreateChain rk dh
  | .chainKdfSeed ck       => P.chainKdfSeed ck
  | .chainKdfNext ck       => P.chainKdfNext ck
  | .spqrInitSend q r      => P.spqrInitSend q r
  | .spqrInitRecv q m      => P.spqrInitRecv q m
  | .deriveMsgKeys m s     => P.deriveMsgKeys m s
  | .aeadEnc mk ad pt      => P.aeadEnc mk ad pt
  | .aeadDec mk ad ct      => P.aeadDec mk ad ct

private def sideImpl (P : Primitives) (isValidDhTriple : Bytes → Bytes → Bytes → Bool) :
    QueryImpl ForkSpec (OracleComp ChalZModSpec)
  | .inl (.inl (.inl n))  => PFunctor.FreeM.lift (P := ChalZModSpec.toPFunctor) (Sum.inl n)
  | .inl (.inl (.inr p))  => pure (primEval P p)
  | .inl (.inr (X, Y, Z)) => pure (isValidDhTriple X Y Z)
  | .inr ()               => PFunctor.FreeM.lift (P := ChalZModSpec.toPFunctor) (Sum.inr ())

@[implicit_reducible]
private def elimSide (P : Primitives) (isValidDhTriple : Bytes → Bytes → Bytes → Bool) {α : Type} :
    OracleComp ForkSpec α → OracleComp ChalZModSpec α
  | .pure x => .pure x
  | .liftBind (.inl (.inl (.inl n))) next =>
      .liftBind (.inl n) (fun ans => elimSide P isValidDhTriple (next ans))
  | .liftBind (.inl (.inl (.inr p))) next => elimSide P isValidDhTriple (next (primEval P p))
  | .liftBind (.inl (.inr (X, Y, Z))) next => elimSide P isValidDhTriple (next (isValidDhTriple X Y Z))
  | .liftBind (.inr ()) next => .liftBind (.inr ()) (fun ans => elimSide P isValidDhTriple (next ans))

private theorem simulateQ_sideImpl_eq_elimSide (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool)
    {α : Type} (m : OracleComp ForkSpec α) :
    simulateQ (sideImpl P ddh) m = elimSide P ddh m := by
  change PFunctor.FreeM.liftM (sideImpl P ddh) m = elimSide P ddh m
  induction m using PFunctor.FreeM.rec with
  | pure _ => rfl
  | liftBind a _ ih =>
    rcases a with (((n | p) | ⟨X, Y, Z⟩) | ⟨⟩)
    · exact congrArg (PFunctor.FreeM.liftBind (P := ChalZModSpec.toPFunctor) (Sum.inl n)) (funext ih)
    · exact ih (primEval P p)
    · exact ih (ddh X Y Z)
    · exact congrArg (PFunctor.FreeM.liftBind (P := ChalZModSpec.toPFunctor) (Sum.inr ())) (funext ih)

private def answerChalOnBase : QueryImpl ForkSpec (OracleComp (PrimBaseSpec + gapDhOracleSpec))
  | .inl q  => liftM ((PrimBaseSpec + gapDhOracleSpec).query q)
  | .inr () => simulateQ (QueryImpl.ofLift unifSpec (OracleComp (PrimBaseSpec + gapDhOracleSpec))) ($ᵗ (ZMod l25519))

private theorem evalSide_comp_answerChalOnBase (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool) :
    let ddhImpl : QueryImpl gapDhOracleSpec ProbComp := fun (X, Y, Z) => pure (ddh X Y Z)
    (primBaseImpl P + ddhImpl) ∘ₛ answerChalOnBase = evalChalZMod ∘ₛ sideImpl P ddh := by
  intro ddhImpl; funext t
  rcases t with (((n | p) | ⟨X, Y, Z⟩) | ⟨⟩)
  · rw [QueryImpl.apply_compose, QueryImpl.apply_compose, answerChalOnBase, simulateQ_spec_query]; rfl
  · rw [QueryImpl.apply_compose, QueryImpl.apply_compose, answerChalOnBase, sideImpl, simulateQ_spec_query,
      simulateQ_pure]
    change primImpl P p = pure (primEval P p); cases p <;> rfl
  · rw [QueryImpl.apply_compose, QueryImpl.apply_compose, answerChalOnBase, sideImpl, simulateQ_spec_query,
      simulateQ_pure]; rfl
  · rw [QueryImpl.apply_compose, QueryImpl.apply_compose, answerChalOnBase, sideImpl,
      simulateQ_comp_ofLift_unif (primBaseImpl P + ddhImpl)
        (fun n => by
          change simulateQ (primBaseImpl P + ddhImpl)
            (liftM ((PrimBaseSpec + gapDhOracleSpec).query (Sum.inl (Sum.inl n)))) = _
          rw [simulateQ_spec_query]; rfl)]
    change ($ᵗ (ZMod l25519)) = simulateQ evalChalZMod (liftM (ChalZModSpec.query (Sum.inr ())))
    rw [simulateQ_spec_query]
    exact (uniformSampleImpl_apply (spec := (Unit →ₒ ZMod l25519)) ()).symm

section SideElim

attribute [local implicit_reducible] PFunctor.FreeM.bind PFunctor.FreeM.lift PFunctor.FreeM.map

private theorem contextFork_eq_bind_withPath {ι α : Type} {spec : OracleSpec ι}
    [DecidableEq ι] [∀ t, DecidableEq (spec.Range t)]
    (main : OracleComp spec α) (qb : ι → ℕ) (i : ι) (cf : α → Option (Fin (qb i + 1))) :
    OracleComp.contextFork main qb i cf =
      PFunctor.FreeM.bind (PFunctor.FreeM.withPath main) fun path =>
        match cf (PFunctor.FreeM.output main path) with
        | none => pure none
        | some s =>
            match PFunctor.FreeM.Cursor.locateAt? (P := spec.toPFunctor) i main path s.val with
            | none => pure none
            | some located => PFunctor.FreeM.map (OracleComp.classifyForkView main qb i cf s) located.fork := by
  unfold OracleComp.contextFork OracleComp.contextForkWitness
  rw [PFunctor.FreeM.Cursor.filterMapLocateAndForkSelected_eq_filterMapLocateAndForkBy]
  unfold PFunctor.FreeM.Cursor.filterMapLocateAndForkBy
  rw [← PFunctor.FreeM.comp_map, PFunctor.FreeM.Cursor.map_locateAndForkBy]
  refine congrArg (PFunctor.FreeM.bind (PFunctor.FreeM.withPath main)) (funext fun path => ?_)
  rcases cf (PFunctor.FreeM.output main path) with _ | s
  · rfl
  · rcases hloc : PFunctor.FreeM.Cursor.locateAt? (P := spec.toPFunctor) i main path s.val with _ | located
    · simp [hloc]
    · simp only [hloc]
      refine congrArg (fun f => PFunctor.FreeM.map f located.fork) (funext fun view => ?_)
      simp only [Function.comp_apply, Option.join, Option.map]
      unfold OracleComp.acceptContextForkWitness OracleComp.classifyForkView
      split <;> split <;> simp_all; grind

@[implicit_reducible]
private def embedPath (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool) {α : Type} :
    (m : OracleComp ForkSpec α) → PFunctor.FreeM.Path (elimSide P ddh m) → PFunctor.FreeM.Path m
  | .pure _, _ => ⟨⟩
  | .liftBind (.inl (.inl (.inl _))) next, ⟨ans, suffix⟩ => ⟨ans, embedPath P ddh (next ans) suffix⟩
  | .liftBind (.inl (.inl (.inr p))) next, path => ⟨primEval P p, embedPath P ddh (next (primEval P p)) path⟩
  | .liftBind (.inl (.inr (X, Y, Z))) next, path => ⟨ddh X Y Z, embedPath P ddh (next (ddh X Y Z)) path⟩
  | .liftBind (.inr ()) next, ⟨ans, suffix⟩ => ⟨ans, embedPath P ddh (next ans) suffix⟩

private theorem elimSide_map (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool)
    {α β : Type} (f : α → β) (m : OracleComp ForkSpec α) :
    elimSide P ddh (PFunctor.FreeM.map f m) = PFunctor.FreeM.map f (elimSide P ddh m) := by
  rw [← simulateQ_sideImpl_eq_elimSide, ← simulateQ_sideImpl_eq_elimSide]
  exact simulateQ_map (sideImpl P ddh) m f

private theorem elimSide_bind (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool)
    {α β : Type} (m : OracleComp ForkSpec α) (f : α → OracleComp ForkSpec β) :
    elimSide P ddh (m >>= f) = (elimSide P ddh m >>= fun a => elimSide P ddh (f a)) := by
  rw [← simulateQ_sideImpl_eq_elimSide, simulateQ_bind]
  simp only [simulateQ_sideImpl_eq_elimSide]

private theorem elimSide_withPath (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool) {α : Type}
    (m : OracleComp ForkSpec α) :
    elimSide P ddh (PFunctor.FreeM.withPath m) =
      PFunctor.FreeM.map (embedPath P ddh m) (PFunctor.FreeM.withPath (elimSide P ddh m)) := by
  induction m using PFunctor.FreeM.rec with
  | pure _ => rfl
  | liftBind a _ ih =>
    rcases a with (((n | p) | ⟨X, Y, Z⟩) | ⟨⟩) <;>
      dsimp only [PFunctor.FreeM.withPath, elimSide]
    · simp only [elimSide_map, PFunctor.FreeM.map]
      exact congrArg _ (funext fun ans => by rw [ih ans, ← PFunctor.FreeM.comp_map, ← PFunctor.FreeM.comp_map]; rfl)
    · rw [elimSide_map, ih (primEval P p), ← PFunctor.FreeM.comp_map]; rfl
    · rw [elimSide_map, ih (ddh X Y Z), ← PFunctor.FreeM.comp_map]; rfl
    · simp only [elimSide_map, PFunctor.FreeM.map]
      exact congrArg _ (funext fun ans => by rw [ih ans, ← PFunctor.FreeM.comp_map, ← PFunctor.FreeM.comp_map]; rfl)

private theorem output_embedPath (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool) {α : Type} :
    (m : OracleComp ForkSpec α) → (path : PFunctor.FreeM.Path (elimSide P ddh m)) →
      PFunctor.FreeM.output m (embedPath P ddh m path) = PFunctor.FreeM.output (elimSide P ddh m) path
  | .pure _, _ => rfl
  | .liftBind (.inl (.inl (.inl _))) next, ⟨ans, suffix⟩ => output_embedPath P ddh (next ans) suffix
  | .liftBind (.inl (.inl (.inr p))) next, path => output_embedPath P ddh (next (primEval P p)) path
  | .liftBind (.inl (.inr (X, Y, Z))) next, path => output_embedPath P ddh (next (ddh X Y Z)) path
  | .liftBind (.inr ()) next, ⟨ans, suffix⟩ => output_embedPath P ddh (next ans) suffix

private abbrev forkQbFork (q_H : ℕ) : ForkSpec.Domain → ℕ | .inr () => q_H | _ => 0
private abbrev forkQbChal (q_H : ℕ) : ChalZModSpec.Domain → ℕ | .inr () => q_H | _ => 0

private def classifyForkViewAt {ι α : Type} {spec : OracleSpec ι} [∀ t, DecidableEq (spec.Range t)]
    (main : OracleComp spec α) (q_H : ℕ) (i : ι) (cf : α → Option (Fin (q_H + 1))) (s : Fin (q_H + 1)) (k : Nat)
    (view : PFunctor.FreeM.Cursor.ForkView (P := spec.toPFunctor) i main k) : Option (α × α) :=
  let x₁ := PFunctor.FreeM.output main view.firstPath
  let x₂ := PFunctor.FreeM.output main view.secondPath
  if view.firstAnswer = view.secondAnswer then none
  else if cf x₁ = some s ∧ cf x₂ = some s then some (x₁, x₂) else none

private theorem classifyForkViewAt_comp_prependOther {ι α : Type} {spec : OracleSpec ι}
    [∀ t, DecidableEq (spec.Range t)] {i a : ι} {next : spec.Range a → OracleComp spec α}
    (hne : a ≠ i) (ans : spec.Range a) (q_H : ℕ) (cf : α → Option (Fin (q_H + 1))) (s : Fin (q_H + 1)) (k : Nat) :
    classifyForkViewAt (PFunctor.FreeM.liftBind (P := spec.toPFunctor) a next) q_H i cf s k ∘
      PFunctor.FreeM.Cursor.ForkView.prependOther hne ans = classifyForkViewAt (next ans) q_H i cf s k := rfl

private theorem classifyForkViewAt_comp_prependSame {ι α : Type} {spec : OracleSpec ι}
    [∀ t, DecidableEq (spec.Range t)] {i : ι} {next : spec.Range i → OracleComp spec α}
    (ans : spec.Range i) (q_H : ℕ) (cf : α → Option (Fin (q_H + 1))) (s : Fin (q_H + 1)) (k : Nat) :
    classifyForkViewAt (PFunctor.FreeM.liftBind (P := spec.toPFunctor) i next) q_H i cf s (k + 1) ∘
      PFunctor.FreeM.Cursor.ForkView.prependSame ans = classifyForkViewAt (next ans) q_H i cf s k := rfl

private theorem located_fork_here {ι α : Type} {spec : OracleSpec ι} [∀ t, DecidableEq (spec.Range t)]
    {target : ι} (next : spec.Range target → OracleComp spec α) (ans : spec.Range target)
    (suffix : PFunctor.FreeM.Path (next ans)) (q_H : ℕ) (cf : α → Option (Fin (q_H + 1))) (s : Fin (q_H + 1)) :
    PFunctor.FreeM.map (P := spec.toPFunctor)
        (classifyForkViewAt (PFunctor.FreeM.liftBind (P := spec.toPFunctor) target next) q_H target cf s 0)
        (PFunctor.FreeM.Cursor.Located.here (P := spec.toPFunctor) (target := target) next ans suffix).fork =
      PFunctor.FreeM.liftBind (P := spec.toPFunctor) target (fun secondAnswer =>
        PFunctor.FreeM.map (fun secondSuffix =>
          let x₁ := PFunctor.FreeM.output (next ans) suffix
          let x₂ := PFunctor.FreeM.output (next secondAnswer) secondSuffix
          if ans = secondAnswer then none else if cf x₁ = some s ∧ cf x₂ = some s then some (x₁, x₂) else none)
          (PFunctor.FreeM.withPath (next secondAnswer))) := by
  dsimp only [PFunctor.FreeM.Cursor.Located.fork, PFunctor.FreeM.Cursor.Located.here,
    PFunctor.FreeM.Cursor.Occurrence.resume, PFunctor.FreeM.map]
  exact congrArg _ (funext fun _ => by rw [← PFunctor.FreeM.comp_map]; rfl)

private def forkOrNoneChal {α : Type} {m : OracleComp ChalZModSpec α} {path : PFunctor.FreeM.Path m} {k : Nat}
    (f : PFunctor.FreeM.Cursor.ForkView (P := ChalZModSpec.toPFunctor) (Sum.inr ()) m k → Option (α × α)) :
    Option (PFunctor.FreeM.Cursor.Located (P := ChalZModSpec.toPFunctor) (Sum.inr ()) m path k) →
      OracleComp ChalZModSpec (Option (α × α))
  | none => pure none
  | some loc => PFunctor.FreeM.map f loc.fork

private theorem elimSide_locateAndClassify (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool)
    {α : Type} [DecidableEq ForkSpec.Domain] [∀ t, DecidableEq (ForkSpec.Range t)]
    (q_H : ℕ) (cf : α → Option (Fin (q_H + 1))) (s : Fin (q_H + 1))
    (m : OracleComp ForkSpec α) (path : PFunctor.FreeM.Path (elimSide P ddh m)) (k : Nat) :
    (match PFunctor.FreeM.Cursor.locateAt? (P := ForkSpec.toPFunctor) (Sum.inr ()) m (embedPath P ddh m path) k with
      | none => pure none
      | some loc => elimSide P ddh (PFunctor.FreeM.map (classifyForkViewAt m q_H (Sum.inr ()) cf s k) loc.fork)) =
      forkOrNoneChal (classifyForkViewAt (elimSide P ddh m) q_H (Sum.inr ()) cf s k)
        (PFunctor.FreeM.Cursor.locateAt? (P := ChalZModSpec.toPFunctor) (Sum.inr ()) (elimSide P ddh m) path k) := by
  induction m using PFunctor.FreeM.rec generalizing k with
  | pure _ => rfl
  | liftBind a next ih =>
    rcases a with (((n | p) | ⟨X, Y, Z⟩) | ⟨⟩)
    · rcases path with ⟨ans, suffix⟩
      dsimp only [embedPath]
      change _ = forkOrNoneChal (classifyForkViewAt (PFunctor.FreeM.liftBind (P := ChalZModSpec.toPFunctor)
          (Sum.inl n) (fun b => elimSide P ddh (next b))) q_H (Sum.inr ()) cf s k)
        (PFunctor.FreeM.Cursor.locateAt? (P := ChalZModSpec.toPFunctor) (Sum.inr ())
          (PFunctor.FreeM.liftBind (P := ChalZModSpec.toPFunctor) (Sum.inl n) (fun b => elimSide P ddh (next b)))
          ⟨ans, suffix⟩ k)
      rw [PFunctor.FreeM.Cursor.locateAt?_liftBind_other (by simp),
        PFunctor.FreeM.Cursor.locateAt?_liftBind_other (by simp)]
      have ih' := ih ans suffix k
      rcases h1 : PFunctor.FreeM.Cursor.locateAt? (P := ForkSpec.toPFunctor) (Sum.inr ()) (next ans)
          (embedPath P ddh (next ans) suffix) k with _ | _ <;>
        rcases h2 : PFunctor.FreeM.Cursor.locateAt? (P := ChalZModSpec.toPFunctor) (Sum.inr ())
          (elimSide P ddh (next ans)) suffix k with _ | _
      · rfl
      all_goals
        rw [h1, h2] at ih'
        dsimp only [Option.map, forkOrNoneChal] at ih' ⊢
        simp only [PFunctor.FreeM.Cursor.Located.fork_prependOther, ← PFunctor.FreeM.comp_map,
          classifyForkViewAt_comp_prependOther]
        exact ih'
    · dsimp only [embedPath]
      change _ = forkOrNoneChal (classifyForkViewAt (elimSide P ddh (next (primEval P p))) q_H (Sum.inr ()) cf s k)
        (PFunctor.FreeM.Cursor.locateAt? (P := ChalZModSpec.toPFunctor) (Sum.inr ())
          (elimSide P ddh (next (primEval P p))) path k)
      rw [PFunctor.FreeM.Cursor.locateAt?_liftBind_other (by simp)]
      have ih' := ih (primEval P p) path k
      rcases h1 : PFunctor.FreeM.Cursor.locateAt? (P := ForkSpec.toPFunctor) (Sum.inr ()) (next (primEval P p))
          (embedPath P ddh (next (primEval P p)) path) k with _ | _
      · rwa [h1] at ih'
      · rw [h1] at ih'; dsimp only [Option.map]
        rwa [PFunctor.FreeM.Cursor.Located.fork_prependOther, ← PFunctor.FreeM.comp_map,
          classifyForkViewAt_comp_prependOther]
    · dsimp only [embedPath]
      change _ = forkOrNoneChal (classifyForkViewAt (elimSide P ddh (next (ddh X Y Z))) q_H (Sum.inr ()) cf s k)
        (PFunctor.FreeM.Cursor.locateAt? (P := ChalZModSpec.toPFunctor) (Sum.inr ())
          (elimSide P ddh (next (ddh X Y Z))) path k)
      rw [PFunctor.FreeM.Cursor.locateAt?_liftBind_other (by simp)]
      have ih' := ih (ddh X Y Z) path k
      rcases h1 : PFunctor.FreeM.Cursor.locateAt? (P := ForkSpec.toPFunctor) (Sum.inr ()) (next (ddh X Y Z))
          (embedPath P ddh (next (ddh X Y Z)) path) k with _ | _
      · rwa [h1] at ih'
      · rw [h1] at ih'; dsimp only [Option.map]
        rwa [PFunctor.FreeM.Cursor.Located.fork_prependOther, ← PFunctor.FreeM.comp_map,
          classifyForkViewAt_comp_prependOther]
    · rcases path with ⟨ans, suffix⟩
      dsimp only [embedPath]
      change _ = forkOrNoneChal (classifyForkViewAt (PFunctor.FreeM.liftBind (P := ChalZModSpec.toPFunctor)
          (Sum.inr ()) (fun b => elimSide P ddh (next b))) q_H (Sum.inr ()) cf s k)
        (PFunctor.FreeM.Cursor.locateAt? (P := ChalZModSpec.toPFunctor) (Sum.inr ())
          (PFunctor.FreeM.liftBind (P := ChalZModSpec.toPFunctor) (Sum.inr ()) (fun b => elimSide P ddh (next b)))
          ⟨ans, suffix⟩ k)
      cases k with
      | zero =>
        rw [PFunctor.FreeM.Cursor.locateAt?_liftBind_same_zero, PFunctor.FreeM.Cursor.locateAt?_liftBind_same_zero]
        dsimp only [forkOrNoneChal]
        rw [located_fork_here, located_fork_here]
        dsimp only [elimSide]
        refine congrArg _ (funext fun secondAnswer => ?_)
        rw [elimSide_map, elimSide_withPath, ← PFunctor.FreeM.comp_map]
        refine congrArg (fun f =>
            PFunctor.FreeM.map f (PFunctor.FreeM.withPath (elimSide P ddh (next secondAnswer)))) (funext fun _ => ?_)
        dsimp only [Function.comp_apply]; by_cases hEq : ans = secondAnswer <;> simp [hEq, output_embedPath]
      | succ k =>
        rw [PFunctor.FreeM.Cursor.locateAt?_liftBind_same_succ, PFunctor.FreeM.Cursor.locateAt?_liftBind_same_succ]
        have ih' := ih ans suffix k
        rcases h1 : PFunctor.FreeM.Cursor.locateAt? (P := ForkSpec.toPFunctor) (Sum.inr ()) (next ans)
            (embedPath P ddh (next ans) suffix) k with _ | _ <;>
          rcases h2 : PFunctor.FreeM.Cursor.locateAt? (P := ChalZModSpec.toPFunctor) (Sum.inr ())
            (elimSide P ddh (next ans)) suffix k with _ | _
        · rfl
        all_goals
          rw [h1, h2] at ih'
          dsimp only [Option.map, forkOrNoneChal] at ih' ⊢
          simp only [PFunctor.FreeM.Cursor.Located.fork_prependSame, ← PFunctor.FreeM.comp_map,
            classifyForkViewAt_comp_prependSame]
          exact ih'

private theorem elimSide_contextFork_eq (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool)
    {α : Type} [DecidableEq ForkSpec.Domain] [∀ t, DecidableEq (ForkSpec.Range t)]
    (main : OracleComp ForkSpec α) (q_H : ℕ) (cf : α → Option (Fin (q_H + 1))) :
    simulateQ (sideImpl P ddh) (OracleComp.contextFork main (forkQbFork q_H) (Sum.inr ()) cf) =
      OracleComp.contextFork (elimSide P ddh main) (forkQbChal q_H) (Sum.inr ()) cf := by
  have hbind : ∀ {β γ : Type} (m : OracleComp ForkSpec β) (f : β → OracleComp ForkSpec γ),
      elimSide P ddh (PFunctor.FreeM.bind m f) = PFunctor.FreeM.bind (elimSide P ddh m) (fun a => elimSide P ddh (f a)) :=
    elimSide_bind P ddh
  rw [simulateQ_sideImpl_eq_elimSide, contextFork_eq_bind_withPath, contextFork_eq_bind_withPath,
    hbind, elimSide_withPath, ← PFunctor.FreeM.bind_pure_comp, PFunctor.FreeM.bind_assoc]
  refine congrArg _ (funext fun path => ?_)
  simp only [Function.comp_apply, PFunctor.FreeM.pure_bind, output_embedPath]
  rcases cf (PFunctor.FreeM.output (elimSide P ddh main) path) with _ | s
  · rfl
  · dsimp only
    have hcfv₁ : OracleComp.classifyForkView main (forkQbFork q_H) (Sum.inr ()) cf s =
        classifyForkViewAt main q_H (Sum.inr ()) cf s s.val :=
      funext fun _ => by simp [OracleComp.classifyForkView, classifyForkViewAt]
    have hcfv₂ : OracleComp.classifyForkView (elimSide P ddh main) (forkQbChal q_H) (Sum.inr ()) cf s =
        classifyForkViewAt (elimSide P ddh main) q_H (Sum.inr ()) cf s s.val :=
      funext fun _ => by simp [OracleComp.classifyForkView, classifyForkViewAt]
    have h := elimSide_locateAndClassify P ddh q_H cf s main path s.val
    rcases h1 : PFunctor.FreeM.Cursor.locateAt? (P := ForkSpec.toPFunctor) (Sum.inr ()) main
        (embedPath P ddh main path) s.val with _ | _ <;>
      rcases h2 : PFunctor.FreeM.Cursor.locateAt? (P := ChalZModSpec.toPFunctor) (Sum.inr ())
        (elimSide P ddh main) path s.val with _ | _
    · rfl
    · rw [h1, h2] at h; dsimp only [forkOrNoneChal] at h ⊢; rw [hcfv₂]; exact h
    · rw [h1, h2] at h; dsimp only [forkOrNoneChal] at h ⊢; rw [hcfv₁]; exact h
    · rw [h1, h2] at h; dsimp only [forkOrNoneChal] at h ⊢; rw [hcfv₁, hcfv₂]; exact h

end SideElim

/-! ## Trace packaging, `InnerSpec` lifting, and direct `deltaWide` TV hop -/

private structure Trace where
  mStar     : Bytes
  sigStar   : Bytes
  wStar     : Bytes
  targetKey : Bytes
  accepted  : Bool
  queryLog  : List Bytes
  deriving DecidableEq

private def Trace.hUsed (tr : Trace) : ZMod l25519 := decodeScalarBytes (fitBytesRef 64 tr.wStar)

private def forkPoint (q_H : ℕ) (tr : Trace) : Option (Fin (q_H + 1)) :=
  if tr.accepted then
    if tr.targetKey ∈ tr.queryLog then
      let idx := tr.queryLog.findIdx (· == tr.targetKey)
      if hidx : idx < q_H + 1 then some ⟨idx, hidx⟩ else none
    else none
  else none

private theorem accepted_of_forkPoint_eq_some {q_H : ℕ} {tr : Trace} {s : Fin (q_H + 1)}
    (hs : forkPoint q_H tr = some s) : tr.accepted = true := by simp_all [forkPoint]

private theorem forkPoint_getElem?_eq_some_target {q_H : ℕ} {tr : Trace} {s : Fin (q_H + 1)}
    (hs : forkPoint q_H tr = some s) : tr.queryLog[s.val]? = some tr.targetKey := by grind [forkPoint]

private abbrev SimState3 : Type := List Bytes × sha512RoSpec.QueryCache × List Bytes
private abbrev ProgSignQuery : Type := ZMod l25519 × Bytes × Bytes
private abbrev ProgSignSpec : OracleSpec ProgSignQuery := ProgSignQuery →ₒ Bytes
private abbrev InnerSpec : OracleSpec ((ℕ ⊕ ProgSignQuery) ⊕ Bytes) := (unifSpec + ProgSignSpec) + sha512RoSpec

private def progSignStep (P : Primitives) (pk : Bytes) (bSim : UInt8) (q : ProgSignQuery) (st : SimState3) :
    Bytes × SimState3 :=
  let (sVal, m, hDigest) := q
  let (msgs, cache, qlog) := st
  let edPk := (P.montToEd pk bSim).getD (edDummy P)
  let capA := P.compress edPk
  let h := P.scalarFromWide hDigest
  let s := encodeScalarBytes sVal
  let capR := P.compress (P.doubleScalarMulBasepoint h (P.edNeg edPk) s)
  let signBitByte : UInt8 := (bSim &&& 1) <<< 7
  let sig := capR ++ s.take 31 ++ [(s.getD 31 0 &&& 0x7F) ||| signBitByte]
  let cache' := match cache (capR ++ capA ++ m) with
    | some _ => cache | none => cache.cacheQuery (capR ++ capA ++ m) hDigest
  (sig, (m :: msgs, cache', qlog))

private theorem progSignStep_invariants {P : Primitives} (C : XeddsaCurveWitness P)
    (sk : Bytes) {bSim : UInt8} (hbSim : bSim = 0 ∨ bSim = 1) (q : ProgSignQuery) (st : SimState3) :
    let st' := (progSignStep P (P.x25519Base sk) bSim q st).2
    st'.2.2 = st.2.2 ∧ st.2.1 ≤ st'.2.1 ∧ (∀ msg ∈ st.1, msg ∈ st'.1) ∧
      (∀ bs w, st'.2.1 bs = some w → st.2.1 bs = some w ∨ bs.drop 64 ∈ st'.1) := by
  rcases q with ⟨sVal, m, hDigest⟩; rcases st with ⟨msgs, cache, qlog⟩
  dsimp only [progSignStep]
  obtain ⟨edPk, hmont, hrep⟩ := C.montToEd_base sk bSim hbSim
  have hed : (P.montToEd (P.x25519Base sk) bSim).getD (edDummy P) = edPk := by simp [hmont]
  have hcapA_len : (P.compress edPk).length = 32 := by rw [C.compress_of_represents hrep]; exact C.compressEd_len _
  have hcapR_len :
      (P.compress (P.doubleScalarMulBasepoint (P.scalarFromWide hDigest) (P.edNeg edPk)
        (encodeScalarBytes sVal))).length = 32 := by
    rw [C.scalarWide_eq hDigest, C.compress_of_represents (C.dsmb_represents _ sVal (C.edNeg_represents hrep))]
    exact C.compressEd_len _
  rw [hed]
  set k := P.compress (P.doubleScalarMulBasepoint (P.scalarFromWide hDigest) (P.edNeg edPk)
    (encodeScalarBytes sVal)) ++ P.compress edPk ++ m
  have hdrop64 : k.drop 64 = m := by dsimp only [k]; list_solve
  refine ⟨rfl, fun bs w hw => ?_, fun _ hm => List.mem_cons_of_mem m hm, fun bs w hw => ?_⟩
  · cases hc : cache k with
    | some _ => simpa [hc] using hw
    | none =>
      dsimp only; by_cases heq : bs = k
      · subst heq; rw [hc] at hw; cases hw
      · simpa [QueryCache.cacheQuery_of_ne cache hDigest heq] using hw
  · cases hc : cache k with
    | some _ => exact Or.inl (by simpa [hc] using hw)
    | none =>
      simp only [hc] at hw; by_cases heq : bs = k
      · subst heq; exact Or.inr (hdrop64 ▸ List.mem_cons_self)
      · rw [QueryCache.cacheQuery_of_ne cache hDigest heq] at hw; exact Or.inl hw

private noncomputable def liftUnifChal {α : Type} (oa : ProbComp α) : OracleComp ChalZModSpec α :=
  simulateQ (QueryImpl.ofLift unifSpec (OracleComp ChalZModSpec)) oa

private def liftUnifFork {α : Type} (oa : ProbComp α) : OracleComp ForkSpec α :=
  simulateQ (QueryImpl.ofLift unifSpec (OracleComp ForkSpec)) oa

private theorem elimSide_liftUnifFork (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool)
    {α : Type} (oa : ProbComp α) : elimSide P ddh (liftUnifFork oa) = liftUnifChal oa := by
  rw [← simulateQ_sideImpl_eq_elimSide]; unfold liftUnifFork liftUnifChal
  rw [← QueryImpl.simulateQ_compose]; congr 1

private theorem evalChalZMod_liftUnifChal {α : Type} (oa : ProbComp α) :
    simulateQ evalChalZMod (liftUnifChal oa) = oa :=
  simulateQ_comp_ofLift_unif evalChalZMod
    (fun n => by change simulateQ evalChalZMod (liftM (ChalZModSpec.query (.inl n))) = _; rw [simulateQ_spec_query]; rfl) oa

private def mkTrackedRoImpl {ι : Type} {spec : OracleSpec ι}
    (liftUnif : ∀ {α : Type}, ProbComp α → OracleComp spec α) (chalQ : OracleComp spec (ZMod l25519)) :
    QueryImpl sha512RoSpec (StateT SimState3 (OracleComp spec)) :=
  fun bs => do
    let (msgs, cache, qlog) ← get
    match cache bs with
    | some w => pure w
    | none =>
      if isH1 bs then
        let w ← liftM (m := OracleComp spec) (liftUnif sampleRandom64)
        set (msgs, cache.cacheQuery bs w, qlog); pure w
      else
        let h ← liftM (m := OracleComp spec) chalQ
        let w ← liftM (m := OracleComp spec) (liftUnif (liftChalTo64 h))
        set (msgs, cache.cacheQuery bs w, qlog ++ [bs]); pure w

private noncomputable def trackedRoImpl3 : QueryImpl sha512RoSpec (StateT SimState3 (OracleComp ChalZModSpec)) :=
  mkTrackedRoImpl liftUnifChal (liftM (ChalZModSpec.query (Sum.inr ())))

private noncomputable def trackedInnerImpl (P : Primitives) (pk : Bytes) (bSim : UInt8) :
    QueryImpl InnerSpec (StateT SimState3 (OracleComp ChalZModSpec)) :=
  ((QueryImpl.ofLift unifSpec (OracleComp ChalZModSpec)).liftTarget (StateT SimState3 (OracleComp ChalZModSpec)) +
    (fun q => StateT.mk fun st => pure (progSignStep P pk bSim q st) :
      QueryImpl ProgSignSpec (StateT SimState3 (OracleComp ChalZModSpec)))) + trackedRoImpl3

private noncomputable def advToInnerImpl (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool) :
    QueryImpl XeddsaRomOracleSpec (OracleComp InnerSpec)
  | .inl (.inl (.inl n)) => liftM (InnerSpec.query (Sum.inl (Sum.inl n)))
  | .inl (.inl (.inr p)) => simulateQ (fun bs => liftM (InnerSpec.query (Sum.inr bs))) (primRoStep P p)
  | .inl (.inr bs) => liftM (InnerSpec.query (Sum.inr bs))
  | .inr (.inl (.sign m)) => do
      let sVal ← simulateQ (fun n => liftM (InnerSpec.query (Sum.inl (Sum.inl n)))) ($ᵗ (ZMod l25519))
      let hDigest ← simulateQ (fun n => liftM (InnerSpec.query (Sum.inl (Sum.inl n)))) sampleRandom64
      liftM (InnerSpec.query (Sum.inl (Sum.inr (sVal, m, hDigest))))
  | .inr (.inr (X, Y, Z)) => pure (ddh X Y Z)

private noncomputable def innerFull (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool)
    (pk : Bytes) (A : GapSigEufCmaRoAdv) : OracleComp InnerSpec (Bytes × Bytes × Option Bytes) := do
  let (mStar, sigStar) ← simulateQ (advToInnerImpl P ddh) (A.run pk)
  match xeddsaVerifyChalInput? P pk mStar sigStar with
  | none => pure (mStar, sigStar, none)
  | some chalIn => do
      let wStar ← liftM (InnerSpec.query (Sum.inr chalIn))
      pure (mStar, sigStar, some wStar)

private def buildTrace (P : Primitives) (pk : Bytes) : (Bytes × Bytes × Option Bytes) × SimState3 → Trace
  | ((mStar, sigStar, none), (_, _, qlog)) =>
      { mStar, sigStar, wStar := [], targetKey := [], accepted := false, queryLog := qlog }
  | ((mStar, sigStar, some wStar), (msgs, _, qlog)) =>
      let chalIn := (xeddsaVerifyChalInput? P pk mStar sigStar).getD []
      let ok := xeddsaVerifyWithDigest P pk mStar sigStar wStar
      { mStar, sigStar, wStar, targetKey := chalIn, accepted := (ok && decide (mStar ∉ msgs)), queryLog := qlog }

private noncomputable def wrappedTrace (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool)
    (pk : Bytes) (bSim : UInt8) (A : GapSigEufCmaRoAdv) : OracleComp ChalZModSpec Trace :=
  buildTrace P pk <$> (simulateQ (trackedInnerImpl P pk bSim) (innerFull P ddh pk A)).run ([], ∅, [])

private def rawRoImpl3 : QueryImpl sha512RoSpec (StateT SimState3 (OracleComp ForkSpec)) :=
  mkTrackedRoImpl liftUnifFork (liftM (ForkSpec.query (Sum.inr ())))

private def rawPrimImpl3 (P : Primitives) : QueryImpl primSpec (StateT SimState3 (OracleComp ForkSpec))
  | .sigSign sk m rand  => simulateQ rawRoImpl3 (xeddsaSignRo P sk m rand)
  | .sigVerify pk m sig => simulateQ rawRoImpl3 (xeddsaVerifyRo P pk m sig)
  | q                   => liftM (m := OracleComp ForkSpec) (ForkSpec.query (Sum.inl (Sum.inl (Sum.inr q))))

private def rawAdvImpl (P : Primitives) (pk : Bytes) (bSim : UInt8) :
    QueryImpl XeddsaRomOracleSpec (StateT SimState3 (OracleComp ForkSpec))
  | .inl (.inl (.inl n)) => liftM (m := OracleComp ForkSpec) (ForkSpec.query (Sum.inl (Sum.inl (Sum.inl n))))
  | .inl (.inl (.inr p)) => rawPrimImpl3 P p
  | .inl (.inr bs) => rawRoImpl3 bs
  | .inr (.inl (.sign m)) => do
      let sVal ← liftM (m := OracleComp ForkSpec) (liftUnifFork ($ᵗ (ZMod l25519)))
      let hDigest ← liftM (m := OracleComp ForkSpec) (liftUnifFork sampleRandom64)
      StateT.mk fun st => pure (progSignStep P pk bSim (sVal, m, hDigest) st)
  | .inr (.inr (X, Y, Z)) => liftM (m := OracleComp ForkSpec) (ForkSpec.query (Sum.inl (Sum.inr (X, Y, Z))))

private def rawTrace (P : Primitives) (pk : Bytes) (bSim : UInt8) (A : GapSigEufCmaRoAdv) : OracleComp ForkSpec Trace :=
  buildTrace P pk <$> (do
    let out ← simulateQ (rawAdvImpl P pk bSim) (A.run pk)
    match xeddsaVerifyChalInput? P pk out.1 out.2 with
    | none => pure (out.1, out.2, none)
    | some chalIn => do let wStar ← rawRoImpl3 chalIn; pure (out.1, out.2, some wStar)).run ([], ∅, [])

private theorem elimSide_rawRoImpl3_run (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool)
    (bs : Bytes) (st : SimState3) : elimSide P ddh ((rawRoImpl3 bs).run st) = (trackedRoImpl3 bs).run st := by
  rcases st with ⟨msgs, cache, qlog⟩
  unfold rawRoImpl3 trackedRoImpl3 mkTrackedRoImpl
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases cache bs with
  | some _ => rfl
  | none =>
    dsimp only; split_ifs <;>
      simp only [StateT.run_bind, OracleComp.liftM_run_StateT, StateT.run_set, StateT.run_pure,
        bind_assoc, pure_bind, elimSide_bind, elimSide_liftUnifFork]
    · rfl
    · rw [show elimSide P ddh (liftM (ForkSpec.query (Sum.inr ()))) = liftM (ChalZModSpec.query (Sum.inr ())) by
        rw [← simulateQ_sideImpl_eq_elimSide]; exact simulateQ_spec_query (sideImpl P ddh) _]; rfl

private theorem simulateQ_trackedInnerImpl_liftRo {α : Type} (P : Primitives) (pk : Bytes) (bSim : UInt8)
    (oa : OracleComp sha512RoSpec α) (st : SimState3) :
    (simulateQ (trackedInnerImpl P pk bSim) (simulateQ (fun bs => liftM (InnerSpec.query (Sum.inr bs))) oa)).run st =
      (simulateQ trackedRoImpl3 oa).run st := by
  rw [← QueryImpl.simulateQ_compose]; congr 2; funext bs; rw [QueryImpl.apply_compose, simulateQ_spec_query]; rfl

private theorem elimSide_rawTrace_eq (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool)
    (pk : Bytes) (bSim : UInt8) (A : GapSigEufCmaRoAdv) :
    elimSide P ddh (rawTrace P pk bSim A) = wrappedTrace P ddh pk bSim A := by
  have hro : ∀ {α : Type} (oa : OracleComp sha512RoSpec α) st,
      elimSide P ddh ((simulateQ rawRoImpl3 oa).run st) = (simulateQ trackedRoImpl3 oa).run st := by
    intro α oa; induction oa using OracleComp.inductionOn with
    | pure _ => intros; rfl
    | query_bind bs _ ih =>
      intro st; rw [OracleComp.run_simulateQ_query_bind, OracleComp.run_simulateQ_query_bind,
        elimSide_bind, elimSide_rawRoImpl3_run]; exact bind_congr fun z => ih z.1 z.2
  have hstep : ∀ t st, elimSide P ddh (((rawAdvImpl P pk bSim) t).run st) =
      (simulateQ (trackedInnerImpl P pk bSim) (advToInnerImpl P ddh t)).run st := by
    intro t st; rcases t with (((n | p) | bs) | (sq | ⟨X, Y, Z⟩))
    · simp only [rawAdvImpl, advToInnerImpl, OracleComp.liftM_run_StateT, simulateQ_spec_query, trackedInnerImpl,
        QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply, elimSide_bind]; rfl
    · cases p <;> first
        | (simp only [rawAdvImpl, rawPrimImpl3, advToInnerImpl, primRoStep, simulateQ_trackedInnerImpl_liftRo, hro]; done)
        | (simp only [rawAdvImpl, rawPrimImpl3, advToInnerImpl, primRoStep, OracleComp.liftM_run_StateT,
            simulateQ_pure, StateT.run_pure, elimSide_bind]; rfl)
    · simp only [rawAdvImpl, advToInnerImpl, simulateQ_spec_query, trackedInnerImpl, QueryImpl.add_apply_inr]
      exact elimSide_rawRoImpl3_run P ddh bs st
    · cases sq with | sign m =>
      simp only [rawAdvImpl, advToInnerImpl, StateT.run_bind, OracleComp.liftM_run_StateT, StateT.run_mk,
        simulateQ_bind, bind_assoc, pure_bind, simulateQ_spec_query,
        elimSide_bind, elimSide_liftUnifFork, trackedInnerImpl, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]; rfl
    · simp only [rawAdvImpl, advToInnerImpl, OracleComp.liftM_run_StateT, simulateQ_pure, StateT.run_pure,
        elimSide_bind]; rfl
  have hrun : ∀ {α : Type} (oa : OracleComp XeddsaRomOracleSpec α) st,
      elimSide P ddh ((simulateQ (rawAdvImpl P pk bSim) oa).run st) =
        (simulateQ (trackedInnerImpl P pk bSim) (simulateQ (advToInnerImpl P ddh) oa)).run st := by
    intro α oa; induction oa using OracleComp.inductionOn with
    | pure _ => intros; rfl
    | query_bind t _ ih =>
      intro st; rw [OracleComp.run_simulateQ_query_bind, simulateQ_query_bind, simulateQ_bind, StateT.run_bind,
        elimSide_bind, hstep t st]; exact bind_congr fun z => ih z.1 z.2
  unfold rawTrace wrappedTrace innerFull
  simp only [map_eq_bind_pure_comp, Function.comp_def, elimSide_bind, simulateQ_bind, StateT.run_bind, bind_assoc]
  rw [hrun (A.run pk) ([], ∅, [])]
  refine bind_congr fun ⟨⟨mStar, sigStar⟩, st₁⟩ => ?_
  dsimp only
  cases xeddsaVerifyChalInput? P pk mStar sigStar with
  | none => rfl
  | some chalIn =>
    simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_pure, trackedInnerImpl, QueryImpl.add_apply_inr,
      StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind, elimSide_bind, elimSide_rawRoImpl3_run]; rfl

/-! ## Direct `InnerSpec` non-`H_1` query bound and `deltaWide` TV hop -/

private def isNonH1Inner : InnerSpec.Domain → Bool
  | .inr bs => !isH1 bs
  | _ => false

private theorem isQueryBoundP_innerFull (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool)
    (pk : Bytes) {A : GapSigEufCmaRoAdv} (hA : A.Bounded) :
    OracleComp.IsQueryBoundP (innerFull P ddh pk A) (fun q => isNonH1Inner q = true)
      (xeddsaChalBudget A.q_ro A.q_verify A.q_prim_sigSign + 1) := by
  have hliftU : ∀ {α : Type} (oa : ProbComp α),
      OracleComp.IsQueryBoundP (simulateQ (fun n => liftM (InnerSpec.query (.inl (.inl n)))) oa)
        (fun q => isNonH1Inner q = true) 0 := fun oa => by
    induction oa using OracleComp.inductionOn with
    | pure _ => simp [simulateQ_pure]
    | query_bind n _ ih =>
      rw [simulateQ_bind, simulateQ_spec_query]
      exact (OracleComp.isQueryBoundP_bind (n := 0) (m := 0)
        (by rw [OracleComp.isQueryBoundP_query_iff]; simp [isNonH1Inner]) fun u _ => ih u).mono (by bound_solve)
  have hroQ (bs : Bytes) (k : ℕ) (hk : isH1 bs = false → 0 < k) :
      OracleComp.IsQueryBoundP (liftM (InnerSpec.query (.inr bs)) : OracleComp InnerSpec Bytes)
        (fun q => isNonH1Inner q = true) k := by
    rw [OracleComp.isQueryBoundP_query_iff]; intro h; exact hk (by simpa [isNonH1Inner] using h)
  have hstep : ∀ q, OracleComp.IsQueryBoundP (advToInnerImpl P ddh q) (fun q => isNonH1Inner q = true)
      (if isRomGrowthQuery q = true then 1 else 0) := fun q => by
    rcases q with (((n | pq) | bs) | (sq | ⟨X, Y, Z⟩))
    · rw [advToInnerImpl, OracleComp.isQueryBoundP_query_iff]; simp [isNonH1Inner]
    · cases pq with
      | sigSign sk' m' r' =>
        simp only [advToInnerImpl, primRoStep, isRomGrowthQuery, isRomPrimSigSignQuery, Bool.or_true, ↓reduceIte]
        unfold xeddsaSignRo; simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_pure]
        exact (OracleComp.isQueryBoundP_bind (n := 0) (m := 1)
          (hroQ _ 0 (by simp [List.append_assoc, isH1_xeddsaHashPrefix_append])) fun _ _ =>
          (OracleComp.isQueryBoundP_bind (n := 1) (m := 0) (hroQ _ 1 (fun _ => Nat.zero_lt_one))
            fun _ _ => by simp).mono (by bound_solve)).mono (by bound_solve)
      | sigVerify pk' m' sg' =>
        simp only [advToInnerImpl, primRoStep, isRomGrowthQuery, isRomPrimVerifyQuery, Bool.or_true, Bool.true_or, ↓reduceIte]
        unfold xeddsaVerifyRo; split_ifs
        · dsimp only; cases P.montToEd pk' ((sg'.getD 63 0 &&& 0x80) >>> 7)
          · simp [simulateQ_pure]
          · simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_pure]
            exact (OracleComp.isQueryBoundP_bind (n := 1) (m := 0) (hroQ _ 1 (fun _ => Nat.zero_lt_one))
              fun _ _ => by simp).mono (by bound_solve)
        · simp [simulateQ_pure]
      | _ => simp [advToInnerImpl, primRoStep, simulateQ_pure]
    · simp only [advToInnerImpl, isRomGrowthQuery, isRomDirectRoQuery, Bool.true_or, ↓reduceIte]
      exact hroQ bs 1 (fun _ => Nat.zero_lt_one)
    · cases sq with | sign m =>
      simp only [advToInnerImpl, isRomGrowthQuery, isRomDirectRoQuery, isRomPrimVerifyQuery,
        isRomPrimSigSignQuery, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      exact (OracleComp.isQueryBoundP_bind (n := 0) (m := 0) (hliftU _) fun _ _ =>
        (OracleComp.isQueryBoundP_bind (n := 0) (m := 0) (hliftU _) fun _ _ =>
          by rw [OracleComp.isQueryBoundP_query_iff]; simp [isNonH1Inner]).mono (by bound_solve)).mono (by bound_solve)
    · simp [advToInnerImpl]
  have hrun : ∀ {α : Type} {oa : OracleComp XeddsaRomOracleSpec α} {n : ℕ},
      oa.IsQueryBoundP (fun q => isRomGrowthQuery q = true) n →
      (simulateQ (advToInnerImpl P ddh) oa).IsQueryBoundP (fun q => isNonH1Inner q = true) n := by
    intro α oa; induction oa using OracleComp.inductionOn with
    | pure _ => intro _ _; simp [simulateQ_pure]
    | query_bind q _ ih =>
      intro n hn; rw [OracleComp.isQueryBoundP_query_bind_iff] at hn; rw [simulateQ_query_bind]
      refine (OracleComp.isQueryBoundP_bind (hstep q) fun u _ => ih u (hn.2 u)).mono ?_
      by_cases hq : isRomGrowthQuery q = true
      · have := hn.1.resolve_left (by simp [hq]); simp only [hq, ↓reduceIte]; omega
      · simp [hq]
  obtain ⟨_, _, _, hro, hver, hsig⟩ := hA
  unfold innerFull
  refine OracleComp.isQueryBoundP_bind (hrun (isQueryBoundP_growth_of_bounds (hro pk) (hver pk) (hsig pk)))
    fun ⟨mStar, sigStar⟩ _ => ?_
  dsimp only
  cases xeddsaVerifyChalInput? P pk mStar sigStar with
  | none => simp
  | some chalIn =>
    exact (OracleComp.isQueryBoundP_bind (n := 1) (m := 0) (hroQ chalIn 1 (fun _ => Nat.zero_lt_one))
      fun _ _ => by simp).mono (by bound_solve)

private theorem wrappedTrace_isQueryBoundP (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool)
    (pk : Bytes) (bSim : UInt8) {A : GapSigEufCmaRoAdv} (hA : A.Bounded) :
    OracleComp.IsQueryBoundP (wrappedTrace P ddh pk bSim A) (· = Sum.inr ())
      (xeddsaChalBudget A.q_ro A.q_verify A.q_prim_sigSign + 1) := by
  have hliftU : ∀ {α : Type} (oa : ProbComp α), (liftUnifChal oa).IsQueryBoundP (· = Sum.inr ()) 0 := fun oa =>
    isQueryBoundP_ofLift_unif oa _ fun k => by
      change OracleComp.IsQueryBoundP (liftM (ChalZModSpec.query (.inl k))) _ 0
      simp [OracleComp.isQueryBoundP_query_iff]
  unfold wrappedTrace
  rw [OracleComp.isQueryBoundP_map_iff]
  refine (isQueryBoundP_innerFull P ddh pk hA).simulateQ_run_StateT_of_step (fun t st => ?_) ([], ∅, [])
  rcases t with ((n | q) | bs)
  · simp only [isNonH1Inner, Bool.false_eq_true, ↓reduceIte, trackedInnerImpl, QueryImpl.add_apply_inl,
      QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply, OracleComp.liftM_run_StateT]
    change OracleComp.IsQueryBoundP (liftM (ChalZModSpec.query (.inl n)) >>= fun u => pure (u, st)) _ 0
    rw [OracleComp.isQueryBoundP_query_bind_iff]; exact ⟨Or.inl (by simp), fun _ => trivial⟩
  · simp [trackedInnerImpl, isNonH1Inner]
  · rcases st with ⟨msgs, cache, qlog⟩
    simp only [trackedInnerImpl, QueryImpl.add_apply_inr, trackedRoImpl3, mkTrackedRoImpl, StateT.run_bind,
      StateT.run_get, pure_bind]
    cases cache bs with
    | some _ => simp
    | none =>
      dsimp only; cases hh : isH1 bs
      · simp only [isNonH1Inner, hh, Bool.not_false, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
          OracleComp.liftM_run_StateT, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
        change OracleComp.IsQueryBoundP (liftM (ChalZModSpec.query (.inr ())) >>= _) _ 1
        rw [OracleComp.isQueryBoundP_query_bind_iff]
        refine ⟨Or.inr Nat.zero_lt_one, fun h => by
          simp only [↓reduceIte]
          exact (OracleComp.isQueryBoundP_bind (n := 0) (m := 0) (hliftU (liftChalTo64 h)) fun _ _ =>
            by simp).mono (by bound_solve)⟩
      · simp only [isNonH1Inner, hh, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
          OracleComp.liftM_run_StateT, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
        exact (OracleComp.isQueryBoundP_bind (n := 0) (m := 0) (hliftU sampleRandom64) fun _ _ =>
          by simp).mono (by bound_solve)

private def roStateImpl (sampleChal : ProbComp Bytes) : QueryImpl sha512RoSpec (StateT SimState3 ProbComp) :=
  fun bs => do
    let (msgs, cache, qlog) ← get
    match cache bs with
    | some w => pure w
    | none =>
      if isH1 bs then
        let w ← liftM (m := ProbComp) sampleRandom64
        set (msgs, cache.cacheQuery bs w, qlog); pure w
      else
        let w ← liftM (m := ProbComp) sampleChal
        set (msgs, cache.cacheQuery bs w, qlog ++ [bs]); pure w

private def innerStateImpl (P : Primitives) (pk : Bytes) (bSim : UInt8) (sampleChal : ProbComp Bytes) :
    QueryImpl InnerSpec (StateT SimState3 ProbComp) :=
  ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT SimState3 ProbComp) +
    (fun q => StateT.mk fun st => pure (progSignStep P pk bSim q st) :
      QueryImpl ProgSignSpec (StateT SimState3 ProbComp))) + roStateImpl sampleChal

private theorem evalChalZMod_wrappedTrace_eq (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool)
    (pk : Bytes) (bSim : UInt8) (A : GapSigEufCmaRoAdv) :
    simulateQ evalChalZMod (wrappedTrace P ddh pk bSim A) =
      buildTrace P pk <$>
        (simulateQ (innerStateImpl P pk bSim (do let h ← $ᵗ (ZMod l25519); liftChalTo64 h))
          (innerFull P ddh pk A)).run ([], ∅, []) := by
  have hmap : evalChalZMod.mapStateTBase (trackedInnerImpl P pk bSim) =
      innerStateImpl P pk bSim (do let h ← $ᵗ (ZMod l25519); liftChalTo64 h) := by
    funext t; apply StateT.ext; intro ⟨msgs, cache, qlog⟩
    simp only [QueryImpl.mapStateTBase, StateT.run_mk]
    rcases t with ((n | q) | bs)
    · simp only [trackedInnerImpl, innerStateImpl, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply,
        QueryImpl.ofLift_apply, OracleComp.liftM_run_StateT, simulateQ_bind, simulateQ_pure]
      change (simulateQ evalChalZMod (liftM (ChalZModSpec.query (.inl n))) >>= _) = _
      rw [simulateQ_spec_query]; rfl
    · simp [trackedInnerImpl, innerStateImpl, simulateQ_pure]
    · simp only [trackedInnerImpl, innerStateImpl, QueryImpl.add_apply_inr, trackedRoImpl3, mkTrackedRoImpl,
        roStateImpl, StateT.run_bind, StateT.run_get, pure_bind]
      cases cache bs with
      | some _ => simp [simulateQ_pure]
      | none =>
        dsimp only; split_ifs
        · simp only [StateT.run_bind, OracleComp.liftM_run_StateT, StateT.run_set, StateT.run_pure, bind_assoc,
            pure_bind, simulateQ_bind, simulateQ_pure, evalChalZMod_liftUnifChal]
        · simp only [StateT.run_bind, OracleComp.liftM_run_StateT, StateT.run_set, StateT.run_pure, bind_assoc,
            pure_bind, simulateQ_bind, simulateQ_pure, evalChalZMod_liftUnifChal]
          change (simulateQ evalChalZMod (liftM (ChalZModSpec.query (.inr ()))) >>= _) = _
          rw [simulateQ_spec_query]; exact congrArg _ (funext fun _ => rfl)
  unfold wrappedTrace
  rw [simulateQ_map, QueryImpl.simulateQ_mapStateTBase_run, hmap]

private theorem innerStateImpl_real_eq_simExp (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool)
    (pk : Bytes) (bSim : UInt8) (A : GapSigEufCmaRoAdv) :
    (Trace.accepted ∘ buildTrace P pk) <$>
      (simulateQ (innerStateImpl P pk bSim sampleRandom64) (innerFull P ddh pk A)).run ([], ∅, []) =
      gapSigEufCmaSimExpOnPk P ddh pk bSim A := by
  have hro_proj (bs : Bytes) (st : SimState3) :
      (fun z : Bytes × SimState3 => (z.1, z.2.2.1)) <$> (roStateImpl sampleRandom64 bs).run st =
        (sha512RoImpl bs).run st.2.1 := by
    rcases st with ⟨msgs, cache, qlog⟩
    simp only [roStateImpl, sha512RoImpl, QueryImpl.withCaching_apply, StateT.run_bind, StateT.run_get, pure_bind]
    cases cache bs with
    | some _ => simp
    | none =>
      dsimp only; split_ifs <;>
        simp [StateT.run_bind, StateT.run_set, StateT.run_modifyGet, sha512RoBaseImpl]
  have hro_msgs {bs : Bytes} {st : SimState3} {z : Bytes × SimState3}
      (hz : z ∈ support ((roStateImpl sampleRandom64 bs).run st)) : z.2.1 = st.1 := by
    rcases st with ⟨m₀, c₀, l₀⟩
    unfold roStateImpl at hz; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
    cases hc : c₀ bs <;> rw [hc] at hz
    · dsimp only at hz; split_ifs at hz <;> supp_solve
    · supp_solve
  have hro_sim_proj : ∀ {α : Type} (oa : OracleComp sha512RoSpec α) (st : SimState3),
      (fun z : α × SimState3 => (z.1, z.2.2.1)) <$> (simulateQ (roStateImpl sampleRandom64) oa).run st =
        (simulateQ sha512RoImpl oa).run st.2.1 := by
    intro α oa; induction oa using OracleComp.inductionOn with
    | pure _ => intros; simp [simulateQ_pure]
    | query_bind bs _ ih =>
      intro st; rw [OracleComp.run_simulateQ_query_bind, OracleComp.run_simulateQ_query_bind,
        map_bind, ← hro_proj bs st, bind_map_left]; exact bind_congr fun z => ih z.1 z.2
  have hro_sim_msgs : ∀ {α : Type} {oa : OracleComp sha512RoSpec α} {st : SimState3} {z : α × SimState3},
      z ∈ support ((simulateQ (roStateImpl sampleRandom64) oa).run st) → z.2.1 = st.1 := by
    intro α oa; induction oa using OracleComp.inductionOn with
    | pure _ => intro _ _ hz; supp_solve [simulateQ_pure]
    | query_bind bs _ ih =>
      intro st z hz; rw [OracleComp.run_simulateQ_query_bind, mem_support_bind_iff] at hz
      obtain ⟨z₁, hz₁, hz₂⟩ := hz; exact (ih z₁.1 hz₂).trans (hro_msgs hz₁)
  have hmap_sup : ∀ {α β : Type} {oa : ProbComp α} {f g : α → β},
      (∀ a ∈ support oa, f a = g a) → f <$> oa = g <$> oa := by
    intro α β oa; induction oa using OracleComp.inductionOn with
    | pure x => intro _ _ h; simp [h x (by simp)]
    | query_bind _ _ ih =>
      intro _ _ h; rw [map_bind, map_bind]
      exact bind_congr fun u => ih u fun a ha => h a (by rw [mem_support_bind_iff]; exact ⟨u, by simp, ha⟩)
  have hliftRo : ∀ {α : Type} (oa : OracleComp sha512RoSpec α) (st : SimState3),
      (simulateQ (innerStateImpl P pk bSim sampleRandom64)
          (simulateQ (fun bs => liftM (InnerSpec.query (.inr bs))) oa)).run st =
        (simulateQ (roStateImpl sampleRandom64) oa).run st := fun oa st => by
    rw [← QueryImpl.simulateQ_compose]; congr 2; funext bs; rw [QueryImpl.apply_compose, simulateQ_spec_query]; rfl
  have hliftU : ∀ {α : Type} (oa : ProbComp α) (st : SimState3),
      (simulateQ (innerStateImpl P pk bSim sampleRandom64)
          (simulateQ (fun n => liftM (InnerSpec.query (.inl (.inl n)))) oa)).run st =
        (do let u ← oa; pure (u, st)) := by
    intro α oa; induction oa using OracleComp.inductionOn with
    | pure _ => intro st; simp [simulateQ_pure]
    | query_bind n _ ih =>
      intro st; simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      change (((innerStateImpl P pk bSim sampleRandom64) (.inl (.inl n))).run st >>= _) = _
      simp only [innerStateImpl, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply,
        OracleComp.liftM_run_StateT, bind_assoc, pure_bind]
      exact bind_congr fun u => ih u st
  let proj {α : Type} : α × SimState3 → (α × List Bytes) × sha512RoSpec.QueryCache := fun z => ((z.1, z.2.1), z.2.2.1)
  let sigImplR : QueryImpl sigOracleSpec (StateT (List Bytes) Sha512RoComp) :=
    fun (.sign m) => do let sig ← liftM (m := Sha512RoComp) (xeddsaSimSign P pk bSim m); modify (m :: ·); return sig
  let ddhImplR : QueryImpl gapDhOracleSpec (StateT (List Bytes) Sha512RoComp) := fun (X, Y, Z) => pure (ddh X Y Z)
  let fullImplR := (primBaseRoImpl P).liftTarget (StateT (List Bytes) Sha512RoComp) + (sigImplR + ddhImplR)
  have hstep : ∀ t st,
      proj <$> ((simulateQ (innerStateImpl P pk bSim sampleRandom64) (advToInnerImpl P ddh t)).run st) =
        ((fullImplR t).run st.1).run st.2.1 := by
    intro t ⟨msgs, cache, qlog⟩; rcases t with (((n | p) | bs) | (sq | ⟨X, Y, Z⟩))
    · simp only [advToInnerImpl, simulateQ_spec_query, innerStateImpl, QueryImpl.add_apply_inl,
        QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply, OracleComp.liftM_run_StateT, fullImplR,
        primBaseRoImpl, StateT.run_bind, StateT.run_pure, proj]; rfl
    · simp only [advToInnerImpl, hliftRo, fullImplR, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply,
        primBaseRoImpl, QueryImpl.add_apply_inr, OracleComp.liftM_run_StateT, StateT.run_bind, StateT.run_pure, primRoImpl]
      rw [bind_pure_comp, ← hro_sim_proj (primRoStep P p) (msgs, cache, qlog), Functor.map_map]
      exact hmap_sup fun z hz => by simp [proj, hro_sim_msgs hz]
    · simp only [advToInnerImpl, simulateQ_spec_query, innerStateImpl, QueryImpl.add_apply_inr, fullImplR,
        QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, primBaseRoImpl, OracleComp.liftM_run_StateT,
        StateT.run_bind, StateT.run_pure]
      rw [bind_pure_comp, ← hro_proj bs (msgs, cache, qlog), Functor.map_map]
      exact hmap_sup fun z hz => by simp [proj, hro_msgs hz]
    · cases sq with | sign m =>
      simp only [advToInnerImpl, simulateQ_bind, StateT.run_bind, hliftU, bind_assoc, pure_bind,
        simulateQ_spec_query, map_bind]
      simp only [fullImplR, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, sigImplR, xeddsaSimSign,
        StateT.run_bind, OracleComp.liftM_run_StateT, StateT.run_modify, StateT.run_pure,
        innerStateImpl, StateT.run_mk, bind_assoc, pure_bind, map_pure, proj, progSignStep]; rfl
    · simp [advToInnerImpl, fullImplR, ddhImplR, simulateQ_pure, proj]
  have hrun : ∀ {α : Type} (oa : OracleComp XeddsaRomOracleSpec α) st,
      proj <$> ((simulateQ (innerStateImpl P pk bSim sampleRandom64) (simulateQ (advToInnerImpl P ddh) oa)).run st) =
        ((simulateQ fullImplR oa).run st.1).run st.2.1 := by
    intro α oa; induction oa using OracleComp.inductionOn with
    | pure _ => intros; simp [simulateQ_pure, proj]
    | query_bind t _ ih =>
      intro st; rw [simulateQ_query_bind, simulateQ_bind, StateT.run_bind, OracleComp.run_simulateQ_query_bind,
        StateT.run_bind, map_bind, ← hstep t st, bind_map_left]; exact bind_congr fun z => ih z.1 z.2
  unfold innerFull gapSigEufCmaSimExpOnPk
  simp only [StateT.run'_eq, StateT.run_bind, StateT.run_pure, simulateQ_bind, map_bind]
  change (_ >>= _) = (((simulateQ fullImplR (A.run pk)).run []).run ∅ >>= _)
  rw [← hrun (A.run pk) ([], ∅, []), bind_map_left]
  refine bind_congr fun ⟨⟨mStar, sigStar⟩, ⟨msgs, cache, qlog⟩⟩ => ?_
  dsimp only [proj]; rw [xeddsaVerifyRo_eq]
  cases hchal : xeddsaVerifyChalInput? P pk mStar sigStar with
  | none => simp [buildTrace, simulateQ_pure]
  | some chalIn =>
    simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_pure, innerStateImpl, QueryImpl.add_apply_inr,
      StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind, map_bind, map_pure, Function.comp_apply]
    rw [bind_pure_comp, bind_pure_comp, ← hro_proj chalIn (msgs, cache, qlog), Functor.map_map]
    exact hmap_sup fun z hz => by simp [buildTrace, hchal, hro_msgs hz]

private theorem prEvent_gapSigEufCmaSimExpOnPk_le_wrappedTrace_add
    (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool)
    (pk : Bytes) (bSim : UInt8) {A : GapSigEufCmaRoAdv} (hA : A.Bounded) :
    let q_H := xeddsaChalBudget A.q_ro A.q_verify A.q_prim_sigSign
    Pr{let ok ← gapSigEufCmaSimExpOnPk P ddh pk bSim A}[ok = true] ≤
      Pr{let tr ← wrappedTrace P ddh pk bSim A}[tr.accepted = true] +
        ((q_H + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal deltaWide := by
  intro q_H
  let _ : MeasurableSpace Bool := ⊤
  let _ : MeasurableSpace ((Bytes × Bytes × Option Bytes) × SimState3) := ⊤
  rw [← innerStateImpl_real_eq_simExp, ← (evalChalZMod_evalDistEq (wrappedTrace P ddh pk bSim A)).prEvent_eq,
    evalChalZMod_wrappedTrace_eq, prEvent_map, prEvent_map]
  refine (prEvent_le_prEvent_add_measureETVDist _ _ (fun x => (buildTrace P pk x).accepted = true)
    Measurable.of_discrete).trans (add_le_add le_rfl ?_)
  refine OracleComp.ProgramLogic.Relational.measureETVDist_simulateQ_run_le_queryBoundP_mul
    (innerStateImpl P pk bSim sampleRandom64)
    (innerStateImpl P pk bSim (do let h ← $ᵗ (ZMod l25519); liftChalTo64 h))
    (fun q => isNonH1Inner q = true) ?_ ?_ (innerFull P ddh pk A) (isQueryBoundP_innerFull P ddh pk hA) ([], ∅, [])
  · rintro ((_ | _) | bs) hS ⟨msgs, cache, qlog⟩
    · cases hS
    · cases hS
    · have hh : isH1 bs = false := by simpa [isNonH1Inner] using hS
      let : MeasurableSpace Bytes := ⊤
      let : MeasurableSpace (InnerSpec.Range (.inr bs) × SimState3) := ⊤
      simp only [innerStateImpl, QueryImpl.add_apply_inr, roStateImpl, StateT.run_bind, StateT.run_get, pure_bind]
      cases cache bs with
      | some _ => exact (measureETVDist_self _).trans_le zero_le
      | none =>
        dsimp only
        simp only [hh, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, OracleComp.liftM_run_StateT,
          StateT.run_set, StateT.run_pure, pure_bind]
        let f : Bytes → InnerSpec.Range (.inr bs) × SimState3 := fun w => (w, (msgs, cache.cacheQuery bs w, qlog ++ [bs]))
        have hre (mx : ProbComp Bytes) :
            ((mx >>= fun a => pure (a, (msgs, cache, qlog))) >>= fun p => pure (f p.1)) = f <$> mx := by
          rw [bind_assoc]; simp only [pure_bind]; rw [bind_pure_comp]
        rw [hre sampleRandom64, hre (do let h ← $ᵗ (ZMod l25519); liftChalTo64 h)]
        exact (measureETVDist_map_le _ _ f Measurable.of_discrete).trans measureETVDist_sampleRandom64_liftChalTo64
  · rintro ((_ | _) | bs) hS ⟨msgs, cache, qlog⟩
    · rfl
    · rfl
    · have hh : isH1 bs = true := by simpa [isNonH1Inner] using hS
      simp only [innerStateImpl, QueryImpl.add_apply_inr, roStateImpl, StateT.run_bind, StateT.run_get, pure_bind]
      cases cache bs with | some _ => rfl | none => simp [hh]

/-! ## Query bounds for `rawTrace` -/

private def isForkDdhQuery : ForkSpec.Domain → Bool | .inl (.inr _) => true | _ => false
private def isForkPrimQuery : ForkSpec.Domain → Bool | .inl (.inl (.inr _)) => true | _ => false

private theorem rawTrace_isQueryBoundP_gen (P : Primitives) (pk : Bytes) (bSim : UInt8)
    (A : GapSigEufCmaRoAdv) {pIn : XeddsaRomOracleSpec.Domain → Prop} [DecidablePred pIn]
    {pOut : ForkSpec.Domain → Prop} [DecidablePred pOut] {n : ℕ}
    (hA : OracleComp.IsQueryBoundP (A.run pk) pIn n)
    (hunif : ∀ k, ¬ pOut (.inl (.inl (.inl k)))) (hchal : ¬ pOut (.inr ()))
    (hprim : ∀ pq, pOut (.inl (.inl (.inr pq))) → pIn (.inl (.inl (.inr pq))))
    (hddh : ∀ dq, pOut (.inl (.inr dq)) → pIn (.inr (.inr dq))) :
    OracleComp.IsQueryBoundP (rawTrace P pk bSim A) pOut n := by
  have hliftU : ∀ {α : Type} (oa : ProbComp α), OracleComp.IsQueryBoundP (liftUnifFork oa) pOut 0 := fun oa =>
    isQueryBoundP_ofLift_unif oa pOut fun k => by
      change OracleComp.IsQueryBoundP (liftM (ForkSpec.query (.inl (.inl (.inl k))))) pOut 0
      simp [OracleComp.isQueryBoundP_query_iff, hunif k]
  have hro : ∀ bs st, OracleComp.IsQueryBoundP ((rawRoImpl3 bs).run st) pOut 0 := fun bs ⟨msgs, cache, qlog⟩ => by
    unfold rawRoImpl3 mkTrackedRoImpl; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases cache bs with
    | some _ => simp
    | none =>
      dsimp only; split_ifs
      · simp only [StateT.run_bind, OracleComp.liftM_run_StateT, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
        exact (OracleComp.isQueryBoundP_bind (n := 0) (m := 0) (hliftU sampleRandom64) fun _ _ =>
          by simp).mono (by bound_solve)
      · simp only [StateT.run_bind, OracleComp.liftM_run_StateT, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
        change OracleComp.IsQueryBoundP (liftM (ForkSpec.query (.inr ())) >>= _) pOut 0
        rw [OracleComp.isQueryBoundP_query_bind_iff]
        exact ⟨Or.inl hchal, fun h => by
          simp only [hchal, ↓reduceIte]
          exact (OracleComp.isQueryBoundP_bind (n := 0) (m := 0) (hliftU (liftChalTo64 h)) fun _ _ =>
            by simp).mono (by bound_solve)⟩
  have hroSim : ∀ {α : Type} (oa : OracleComp sha512RoSpec α) st,
      OracleComp.IsQueryBoundP ((simulateQ rawRoImpl3 oa).run st) pOut 0 := by
    intro α oa; induction oa using OracleComp.inductionOn with
    | pure _ => intros; simp [simulateQ_pure]
    | query_bind bs _ ih =>
      intro st; rw [OracleComp.run_simulateQ_query_bind]
      exact (OracleComp.isQueryBoundP_bind (n := 0) (m := 0) (hro bs st) fun z _ => ih z.1 z.2).mono (by bound_solve)
  have hstep : ∀ t st, ((rawAdvImpl P pk bSim t).run st).IsQueryBoundP pOut (if pIn t then 1 else 0) := fun t st => by
    rcases t with (((k | pq) | bs) | (sq | ⟨X, Y, Z⟩))
    · simp only [rawAdvImpl, OracleComp.liftM_run_StateT]
      rw [OracleComp.isQueryBoundP_query_bind_iff]; exact ⟨Or.inl (hunif k), fun _ => trivial⟩
    · have hP (pq' : PrimQuery) :
          ((liftM (ForkSpec.query (.inl (.inl (.inr pq')))) : OracleComp ForkSpec _) >>= fun r =>
            pure (r, st)).IsQueryBoundP pOut (if pIn (.inl (.inl (.inr pq'))) then 1 else 0) := by
        rw [OracleComp.isQueryBoundP_query_bind_iff]; refine ⟨?_, fun _ => trivial⟩
        by_cases hp : pOut (.inl (.inl (.inr pq')))
        · exact Or.inr (by simp [hprim _ hp])
        · exact Or.inl hp
      cases pq <;> simp only [rawAdvImpl, rawPrimImpl3, OracleComp.liftM_run_StateT] <;>
        first | exact (hroSim _ st).mono (Nat.zero_le _) | exact hP _
    · exact (hro bs st).mono (Nat.zero_le _)
    · cases sq with | sign m =>
      simp only [rawAdvImpl, StateT.run_bind, OracleComp.liftM_run_StateT, StateT.run_mk, bind_assoc, pure_bind]
      exact (OracleComp.isQueryBoundP_bind (n := 0) (m := 0) (hliftU _) fun _ _ =>
        (OracleComp.isQueryBoundP_bind (n := 0) (m := 0) (hliftU _) fun _ _ =>
          by simp).mono (by bound_solve)).mono (by bound_solve)
    · simp only [rawAdvImpl, OracleComp.liftM_run_StateT]
      rw [OracleComp.isQueryBoundP_query_bind_iff]; refine ⟨?_, fun _ => trivial⟩
      by_cases hd : pOut (.inl (.inr (X, Y, Z)))
      · exact Or.inr (by simp [hddh _ hd])
      · exact Or.inl hd
  unfold rawTrace
  rw [OracleComp.isQueryBoundP_map_iff, StateT.run_bind]
  refine (OracleComp.isQueryBoundP_bind (n := n) (m := 0) (hA.simulateQ_run_StateT_of_step hstep ([], ∅, []))
    fun ⟨⟨mStar, sigStar⟩, st₁⟩ _ => ?_).mono (by bound_solve)
  dsimp only
  cases xeddsaVerifyChalInput? P pk mStar sigStar with
  | none => simp
  | some chalIn =>
    rw [StateT.run_bind]
    exact (OracleComp.isQueryBoundP_bind (n := 0) (m := 0) (hro chalIn st₁) fun _ _ => by simp).mono (by bound_solve)

private theorem rawTrace_isQueryBoundP_ddh (P : Primitives) (pk : Bytes) (bSim : UInt8)
    {A : GapSigEufCmaRoAdv} (hA : A.Bounded) :
    OracleComp.IsQueryBoundP (rawTrace P pk bSim A) (fun q => isForkDdhQuery q = true) A.q_ddh :=
  rawTrace_isQueryBoundP_gen P pk bSim A (hA.2.1 pk) (by simp [isForkDdhQuery]) (by simp [isForkDdhQuery])
    (by simp [isForkDdhQuery]) (by simp [isRomDdhChalQuery])

private theorem rawTrace_isQueryBoundP_prim (P : Primitives) (pk : Bytes) (bSim : UInt8)
    {A : GapSigEufCmaRoAdv} (hA : A.Bounded) :
    OracleComp.IsQueryBoundP (rawTrace P pk bSim A) (fun q => isForkPrimQuery q = true) A.q_prim :=
  rawTrace_isQueryBoundP_gen P pk bSim A (hA.2.2.1 pk) (by simp [isForkPrimQuery]) (by simp [isForkPrimQuery])
    (by simp [isRomPrimQuery]) (by simp [isForkPrimQuery])

/-! ## Logging-oracle coupling invariants and contextual-fork soundness -/

section Coupling

private theorem log_countQ_le_of_isQueryBoundP {α : Type} {oa : OracleComp ChalZModSpec α} {n : ℕ}
    (h : OracleComp.IsQueryBoundP oa (· = Sum.inr ()) n) {x : α} {log : QueryLog ChalZModSpec}
    (hx : (x, log) ∈ support (simulateQ ChalZModSpec.loggingOracle oa).run) :
    log.countQ (· = Sum.inr ()) ≤ n := by
  induction oa using OracleComp.inductionOn generalizing n x log with
  | pure _ => supp_norm [simulateQ_pure]; simp [QueryLog.countQ]
  | query_bind t _ ih =>
    rw [OracleComp.isQueryBoundP_query_bind_iff] at h
    rw [OracleComp.run_simulateQ_loggingOracle_query_bind] at hx
    supp_norm; rename_i u _ _ log' hlog'
    rcases t with (k | ⟨⟩)
    · simpa [QueryLog.countQ, QueryLog.getQ_cons] using ih u (by simpa using h.2 u) hlog'
    · have hpos : 0 < n := h.1.resolve_left (by simp)
      have hih := ih u (by simpa using h.2 u) hlog'
      rw [show QueryLog.countQ (spec := ChalZModSpec) (⟨Sum.inr (), u⟩ :: log') (· = Sum.inr ()) =
        log'.countQ (· = Sum.inr ()) + 1 by simp [QueryLog.countQ, QueryLog.getQ_cons]]; bound_solve

private theorem exists_log_of_mem_support {α : Type} {oa : OracleComp ChalZModSpec α} {x : α} (hx : x ∈ support oa) :
    ∃ log, (x, log) ∈ support (simulateQ ChalZModSpec.loggingOracle oa).run := by
  induction oa using OracleComp.inductionOn generalizing x with
  | pure _ => supp_norm; exact ⟨[], by simp⟩
  | query_bind t _ ih =>
    rw [mem_support_bind_iff] at hx
    obtain ⟨u, _, hxu⟩ := hx
    obtain ⟨log', hlog'⟩ := ih u hxu
    refine ⟨⟨t, u⟩ :: log', ?_⟩
    rw [OracleComp.run_simulateQ_loggingOracle_query_bind]
    simp only [mem_support_bind_iff, support_map, Set.mem_image]
    exact ⟨u, by simp, (x, log'), hlog', rfl⟩

private theorem countQ_eq_zero_of_forall_ne {l : QueryLog ChalZModSpec} (hl : ∀ e ∈ l, e.1 ≠ Sum.inr ()) :
    l.countQ (· = Sum.inr ()) = 0 := by
  induction l with
  | nil => simp [QueryLog.countQ]
  | cons hd tl ih =>
    simpa [QueryLog.countQ, QueryLog.getQ_cons, hl hd List.mem_cons_self] using ih fun e he =>
      hl e (List.mem_cons_of_mem hd he)

private theorem getQueryValue?_append_of_eq_some {w sfx : QueryLog ChalZModSpec} {i : ℕ} {v : ZMod l25519}
    (h : QueryLog.getQueryValue? w (Sum.inr ()) i = some v) :
    QueryLog.getQueryValue? (w ++ sfx) (Sum.inr ()) i = some v := by
  induction w generalizing i with
  | nil => simp [QueryLog.getQueryValue?] at h
  | cons entry w' ih =>
    rcases entry with ⟨k | ⟨⟩, u⟩
    · rw [QueryLog.getQueryValue?_cons_of_ne _ _ _ _ (by simp)] at h
      rw [List.cons_append, QueryLog.getQueryValue?_cons_of_ne _ _ _ _ (by simp)]; exact ih h
    · cases i with
      | zero => rw [QueryLog.getQueryValue?_cons_self_zero] at h; rwa [List.cons_append, QueryLog.getQueryValue?_cons_self_zero]
      | succ _ =>
        rw [QueryLog.getQueryValue?_cons_self_succ] at h
        rw [List.cons_append, QueryLog.getQueryValue?_cons_self_succ]; exact ih h

private theorem liftUnifChal_query_bind {α : Type} (k : ℕ) (mx : Fin (k + 1) → ProbComp α) :
    liftUnifChal (liftM (unifSpec.query k) >>= mx) =
      (liftM (ChalZModSpec.query (Sum.inl k)) >>= fun u => liftUnifChal (mx u)) := by
  unfold liftUnifChal; simp only [simulateQ_bind, simulateQ_spec_query, QueryImpl.ofLift]; rfl

private theorem liftUnifChal_log_spec {α : Type} {oa : ProbComp α} {x : α} {l : QueryLog ChalZModSpec}
    (h : (x, l) ∈ support (simulateQ ChalZModSpec.loggingOracle (liftUnifChal oa)).run) :
    x ∈ support oa ∧ ∀ e ∈ l, e.1 ≠ Sum.inr () := by
  induction oa using OracleComp.inductionOn generalizing x l with
  | pure _ => supp_norm [liftUnifChal, simulateQ_pure]; intro _ hm; cases hm
  | query_bind _ _ ih =>
    rw [liftUnifChal_query_bind, OracleComp.run_simulateQ_loggingOracle_query_bind] at h
    simp only [mem_support_bind_iff, support_map, Set.mem_image] at h
    obtain ⟨u, _, ⟨x', l'⟩, hl', hpair⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    obtain ⟨hx', hne'⟩ := ih u hl'
    exact ⟨by rw [mem_support_bind_iff]; exact ⟨u, by simp, hx'⟩,
      fun e he => (List.mem_cons.mp he).elim (fun h => by rw [h]; simp) (hne' e)⟩

private theorem liftUnifChal_log_prefix_det {α : Type} {oa : ProbComp α}
    {x₁ x₂ : α} {l₁ l₂ s₁ s₂ : QueryLog ChalZModSpec}
    (h₁ : (x₁, l₁) ∈ support (simulateQ ChalZModSpec.loggingOracle (liftUnifChal oa)).run)
    (h₂ : (x₂, l₂) ∈ support (simulateQ ChalZModSpec.loggingOracle (liftUnifChal oa)).run)
    (heq : l₁ ++ s₁ = l₂ ++ s₂) : x₁ = x₂ ∧ l₁ = l₂ ∧ s₁ = s₂ := by
  induction oa using OracleComp.inductionOn generalizing x₁ x₂ l₁ l₂ s₁ s₂ with
  | pure _ => supp_norm [liftUnifChal, simulateQ_pure]; simpa using heq
  | query_bind _ _ ih =>
    rw [liftUnifChal_query_bind, OracleComp.run_simulateQ_loggingOracle_query_bind] at h₁ h₂
    simp only [mem_support_bind_iff, support_map, Set.mem_image] at h₁ h₂
    obtain ⟨u₁, _, ⟨_, _⟩, hl₁', hp₁⟩ := h₁; obtain ⟨u₂, _, ⟨_, _⟩, hl₂', hp₂⟩ := h₂
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp₁; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp₂
    simp only [List.cons_append, List.cons.injEq] at heq
    obtain rfl : u₁ = u₂ := eq_of_heq (Sigma.mk.inj heq.1).2
    obtain ⟨rfl, rfl, rfl⟩ := ih u₁ hl₁' hl₂' heq.2
    exact ⟨rfl, rfl, rfl⟩

private theorem all_inl_append_eq_append_inr {uLog tail p rest : QueryLog ChalZModSpec} {v : ZMod l25519}
    (hl : ∀ e ∈ uLog, e.1 ≠ Sum.inr ()) (heq : uLog ++ tail = p ++ (⟨Sum.inr (), v⟩ :: rest)) :
    ∃ p', p = uLog ++ p' ∧ tail = p' ++ (⟨Sum.inr (), v⟩ :: rest) := by
  induction uLog generalizing p with
  | nil => exact ⟨p, rfl, by simpa using heq⟩
  | cons hd tl ih =>
    cases p with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
      exact absurd (congrArg Sigma.fst heq.1) (hl hd List.mem_cons_self)
    | cons _ _ =>
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, htail⟩ := heq
      obtain ⟨p', rfl, htail'⟩ := ih (fun e he => hl e (List.mem_cons_of_mem hd he)) htail
      exact ⟨p', rfl, htail'⟩

private theorem support_step_unif (P : Primitives) (pk : Bytes) (bSim : UInt8) (n : ℕ) (st : SimState3)
    {z : (Fin (n + 1) × SimState3) × QueryLog ChalZModSpec}
    (hz : z ∈ support (simulateQ ChalZModSpec.loggingOracle
        (((trackedInnerImpl P pk bSim) (Sum.inl (Sum.inl n))).run st)).run) :
    ∃ u : Fin (n + 1), z = ((u, st), [⟨Sum.inl n, u⟩]) := by
  have hrun : ((trackedInnerImpl P pk bSim) (Sum.inl (Sum.inl n))).run st =
      (liftM (ChalZModSpec.query (Sum.inl n)) >>= fun u => pure (u, st)) := by
    simp only [trackedInnerImpl, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply,
      OracleComp.liftM_run_StateT]; rfl
  rw [hrun, OracleComp.run_simulateQ_loggingOracle_query_bind] at hz
  supp_solve [simulateQ_pure]

private theorem support_step_progSign (P : Primitives) (pk : Bytes) (bSim : UInt8) (q : ProgSignQuery) (st : SimState3)
    {z : (Bytes × SimState3) × QueryLog ChalZModSpec}
    (hz : z ∈ support (simulateQ ChalZModSpec.loggingOracle
        (((trackedInnerImpl P pk bSim) (Sum.inl (Sum.inr q))).run st)).run) :
    z = (progSignStep P pk bSim q st, []) := by
  rw [show ((trackedInnerImpl P pk bSim) (Sum.inl (Sum.inr q))).run st =
      pure (progSignStep P pk bSim q st) by simp [trackedInnerImpl]] at hz
  supp_solve [simulateQ_pure]

private theorem support_step_ro (bs : Bytes) (st : SimState3) {z : (Bytes × SimState3) × QueryLog ChalZModSpec}
    (hz : z ∈ support (simulateQ ChalZModSpec.loggingOracle ((trackedRoImpl3 bs).run st)).run) :
    (∃ w, st.2.1 bs = some w ∧ z = ((w, st), [])) ∨
    (st.2.1 bs = none ∧ isH1 bs = true ∧ ∃ w uLog,
      (w, uLog) ∈ support (simulateQ ChalZModSpec.loggingOracle (liftUnifChal sampleRandom64)).run ∧
      z = ((w, (st.1, st.2.1.cacheQuery bs w, st.2.2)), uLog)) ∨
    (st.2.1 bs = none ∧ isH1 bs = false ∧ ∃ h w uLog,
      (w, uLog) ∈ support (simulateQ ChalZModSpec.loggingOracle (liftUnifChal (liftChalTo64 h))).run ∧
      z = ((w, (st.1, st.2.1.cacheQuery bs w, st.2.2 ++ [bs])), ⟨Sum.inr (), h⟩ :: uLog)) := by
  rcases st with ⟨msgs, cache, qlog⟩
  have hempty : (∅ : QueryLog ChalZModSpec) = [] := rfl
  unfold trackedRoImpl3 mkTrackedRoImpl at hz
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
  cases hc : cache bs with
  | some w =>
    simp only [hc, StateT.run_pure, simulateQ_pure, WriterT.run_pure', mem_support_pure_iff] at hz
    exact Or.inl ⟨w, rfl, hz⟩
  | none =>
    simp only [hc] at hz
    by_cases hh1 : isH1 bs = true
    · simp only [hh1, ↓reduceIte, StateT.run_bind, OracleComp.liftM_run_StateT, StateT.run_set, StateT.run_pure,
        bind_assoc, pure_bind, simulateQ_bind, WriterT.run_bind', mem_support_bind_iff, support_map,
        Set.mem_image, simulateQ_pure, WriterT.run_pure', mem_support_pure_iff] at hz
      obtain ⟨⟨w, uLog⟩, hw, _, rfl, hzeq⟩ := hz
      dsimp only [Prod.map, id] at hzeq; simp only [hempty, List.append_nil] at hzeq
      exact Or.inr (Or.inl ⟨rfl, hh1, w, uLog, hw, hzeq.symm⟩)
    · have hh1_f : isH1 bs = false := Bool.eq_false_iff.mpr hh1
      simp only [hh1_f, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, OracleComp.liftM_run_StateT,
        StateT.run_set, StateT.run_pure, bind_assoc, pure_bind] at hz
      change z ∈ support (simulateQ ChalZModSpec.loggingOracle
        (liftM (ChalZModSpec.query (Sum.inr ())) >>= fun h => liftUnifChal (liftChalTo64 h) >>= fun w =>
          pure (w, (msgs, cache.cacheQuery bs w, qlog ++ [bs])))).run at hz
      rw [OracleComp.run_simulateQ_loggingOracle_query_bind] at hz
      simp only [mem_support_bind_iff, support_map, Set.mem_image, simulateQ_bind, WriterT.run_bind',
        simulateQ_pure, WriterT.run_pure', mem_support_pure_iff] at hz
      obtain ⟨h, _, pw, ⟨⟨w, uLog⟩, hw, _, rfl, hpw⟩, hzeq⟩ := hz
      dsimp only [Prod.map, id] at hpw hzeq; simp only [hempty, List.append_nil] at hpw; subst hpw
      exact Or.inr (Or.inr ⟨rfl, hh1_f, h, w, uLog, hw, hzeq.symm⟩)

private theorem preservesInv_inner {γ : Type} (P : Primitives) (pk : Bytes) (bSim : UInt8)
    (Inv : SimState3 → QueryLog ChalZModSpec → Prop)
    (hstep : ∀ t s w, Inv s w →
      ∀ z ∈ support (simulateQ ChalZModSpec.loggingOracle (((trackedInnerImpl P pk bSim) t).run s)).run,
        Inv z.1.2 (w ++ z.2))
    (Y : OracleComp InnerSpec γ) (s₀ : SimState3) (w₀ : QueryLog ChalZModSpec) (hinit : Inv s₀ w₀)
    {z : (γ × SimState3) × QueryLog ChalZModSpec}
    (hz : z ∈ support (simulateQ ChalZModSpec.loggingOracle
        ((simulateQ (trackedInnerImpl P pk bSim) Y).run s₀)).run) :
    Inv z.1.2 (w₀ ++ z.2) := by
  induction Y using OracleComp.inductionOn generalizing s₀ w₀ z with
  | pure _ => supp_norm [simulateQ_pure]; simpa using hinit
  | query_bind t _ ih =>
    rw [OracleComp.run_simulateQ_query_bind, simulateQ_bind, WriterT.run_bind'] at hz
    simp only [mem_support_bind_iff, support_map, Set.mem_image] at hz
    obtain ⟨us_w, hus_w, pw, hpw, rfl⟩ := hz
    simp only [Prod.map_fst, Prod.map_snd, id_eq, ← List.append_assoc]
    exact ih us_w.1.1 (s₀ := us_w.1.2) (w₀ := w₀ ++ us_w.2) (hstep t s₀ w₀ hinit us_w hus_w) hpw

private theorem inner_queryLog_shape {γ : Type} (P : Primitives) (pk : Bytes) (bSim : UInt8)
    (Y : OracleComp InnerSpec γ) (s₀ : SimState3) {z : γ × SimState3} {outerLog : QueryLog ChalZModSpec}
    (hz : (z, outerLog) ∈ support (simulateQ ChalZModSpec.loggingOracle
        ((simulateQ (trackedInnerImpl P pk bSim) Y).run s₀)).run) :
    z.2.2.2.length = s₀.2.2.length + outerLog.countQ (· = Sum.inr ()) ∧ z.2.2.2.take s₀.2.2.length = s₀.2.2 := by
  have h := preservesInv_inner P pk bSim
    (fun s w => s.2.2.length = s₀.2.2.length + w.countQ (· = Sum.inr ()) ∧ ∃ sfx, s.2.2 = s₀.2.2 ++ sfx)
    (fun t s w ⟨hI, sfx, hsfx⟩ z' hz' => by
      rcases t with ((n | q) | bs)
      · obtain ⟨_, rfl⟩ := support_step_unif P pk bSim n s hz'
        exact ⟨by simpa [QueryLog.countQ_append, QueryLog.countQ, QueryLog.getQ_cons] using hI, sfx, hsfx⟩
      · obtain rfl := support_step_progSign P pk bSim q s hz'
        exact ⟨by simpa [show (progSignStep P pk bSim q s).2.2.2 = s.2.2 from rfl] using hI, sfx, hsfx⟩
      · simp only [trackedInnerImpl, QueryImpl.add_apply_inr] at hz'
        rcases support_step_ro bs s hz' with ⟨_, _, rfl⟩ | ⟨_, _, _, _, huLog, rfl⟩ | ⟨_, _, h_new, _, uLog, huLog, rfl⟩
        · exact ⟨by simpa using hI, sfx, hsfx⟩
        · exact ⟨by simpa [QueryLog.countQ_append, countQ_eq_zero_of_forall_ne (liftUnifChal_log_spec huLog).2] using hI,
            sfx, hsfx⟩
        · have hzero := countQ_eq_zero_of_forall_ne (liftUnifChal_log_spec huLog).2
          have h1 : QueryLog.countQ (spec := ChalZModSpec) (⟨Sum.inr (), h_new⟩ :: uLog) (· = Sum.inr ()) = 1 := by
            simp [QueryLog.countQ, QueryLog.getQ_cons] at hzero ⊢; exact hzero
          refine ⟨?_, sfx ++ [bs], by rw [hsfx, List.append_assoc]⟩
          simp only [List.length_append, List.length_singleton, QueryLog.countQ_append, h1, hI]; omega)
    Y s₀ [] ⟨by simp [QueryLog.countQ], [], by simp⟩ hz
  rcases h with ⟨hlen, sfx, hsfx⟩
  exact ⟨by simpa using hlen, by rw [hsfx]; exact List.take_left⟩

private theorem wrappedTrace_forkPoint_cfReachable (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool)
    (pk : Bytes) (bSim : UInt8) (A : GapSigEufCmaRoAdv) (q_H : ℕ) :
    OracleComp.CfReachable (wrappedTrace P ddh pk bSim A) (forkQbChal q_H) (Sum.inr ()) (forkPoint q_H) := by
  intro tr log htr s hs
  unfold OracleComp.replayFirstRun OracleComp.withQueryLog wrappedTrace at htr
  simp only [simulateQ_map, WriterT.run_map', support_map, Set.mem_image] at htr
  obtain ⟨⟨⟨out, st⟩, log'⟩, hmem, heq⟩ := htr
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  have hlen : (buildTrace P pk (out, st)).queryLog.length = log'.countQ (· = Sum.inr ()) := by
    rw [show (buildTrace P pk (out, st)).queryLog = st.2.2 by rcases out with ⟨_, _, _ | _⟩ <;> rfl]
    simpa using (inner_queryLog_shape P pk bSim (innerFull P ddh pk A) ([], ∅, []) hmem).1
  exact QueryLog.getQueryValue?_isSome_of_lt log' (Sum.inr ()) s.val (by
    change s.val < log'.countQ (· = Sum.inr ())
    rw [← hlen]
    exact (List.getElem?_eq_some_iff.mp (forkPoint_getElem?_eq_some_target hs)).1)

private theorem inner_honest_invariant {γ : Type} {P : Primitives}
    (C : XeddsaCurveWitness P) (sk : Bytes) {bSim : UInt8} (hbSim : bSim = 0 ∨ bSim = 1)
    (Y : OracleComp InnerSpec γ) {z : γ × SimState3} {outerLog : QueryLog ChalZModSpec}
    (hz : (z, outerLog) ∈ support (simulateQ ChalZModSpec.loggingOracle
      ((simulateQ (trackedInnerImpl P (P.x25519Base sk) bSim) Y).run ([], ∅, []))).run) :
    let st := z.2
    st.2.2.length = outerLog.countQ (· = Sum.inr ()) ∧
    (∀ i (hi : i < st.2.2.length), ∃ d h,
      st.2.1 (st.2.2[i]'hi) = some d ∧ decodeScalarBytes (fitBytesRef 64 d) = h ∧
      QueryLog.getQueryValue? outerLog (Sum.inr ()) i = some h) ∧
    (∀ bs d, st.2.1 bs = some d → bs ∈ st.2.2 ∨ isH1 bs = true ∨ bs.drop 64 ∈ st.1) := by
  let pk := P.x25519Base sk
  let Inv : SimState3 → QueryLog ChalZModSpec → Prop := fun st w =>
    st.2.2.length = w.countQ (· = Sum.inr ()) ∧
    (∀ i (hi : i < st.2.2.length), ∃ d h,
      st.2.1 (st.2.2[i]'hi) = some d ∧ decodeScalarBytes (fitBytesRef 64 d) = h ∧
      QueryLog.getQueryValue? w (Sum.inr ()) i = some h) ∧
    (∀ bs d, st.2.1 bs = some d → bs ∈ st.2.2 ∨ isH1 bs = true ∨ bs.drop 64 ∈ st.1)
  simpa [Inv, List.nil_append] using preservesInv_inner P pk bSim Inv (fun t s w ⟨hlen, hlock, hprov⟩ z' hz' => by
    rcases t with ((n | q) | bs)
    · obtain ⟨_, rfl⟩ := support_step_unif P pk bSim n s hz'
      refine ⟨by simpa [QueryLog.countQ_append, QueryLog.countQ, QueryLog.getQ_cons] using hlen, fun i hi => ?_, hprov⟩
      obtain ⟨d, h, hc, hdec, hqv⟩ := hlock i hi
      exact ⟨d, h, hc, hdec, getQueryValue?_append_of_eq_some hqv⟩
    · obtain rfl := support_step_progSign P pk bSim q s hz'
      obtain ⟨hqlog_eq, hcache_le, hmsgs_sub, hnew⟩ := progSignStep_invariants C sk hbSim q s
      simp only [List.append_nil]
      refine ⟨(congrArg List.length hqlog_eq).trans hlen, fun i hi => ?_, fun bs d hd => ?_⟩
      · obtain ⟨d, h, hc, hdec, hqv⟩ := hlock i (hqlog_eq ▸ hi)
        exact ⟨d, h, by rw [List.getElem_of_eq hqlog_eq _]; exact hcache_le hc, hdec, hqv⟩
      · rcases hnew bs d hd with hd_old | hdrop
        · rcases hprov bs d hd_old with hmem | hh1 | hm_old
          · exact Or.inl (hqlog_eq.symm ▸ hmem)
          · exact Or.inr (Or.inl hh1)
          · exact Or.inr (Or.inr (hmsgs_sub _ hm_old))
        · exact Or.inr (Or.inr hdrop)
    · simp only [trackedInnerImpl, QueryImpl.add_apply_inr] at hz'
      rcases support_step_ro bs s hz' with ⟨_, _, rfl⟩ | ⟨hnone, hh1, w_new, uLog, huLog, rfl⟩ | ⟨hnone, _, h_new,
          w_new, uLog, huLog, rfl⟩
      · simpa [Inv] using And.intro hlen (And.intro hlock hprov)
      · have hzero := countQ_eq_zero_of_forall_ne (liftUnifChal_log_spec huLog).2
        refine ⟨by simpa [QueryLog.countQ_append, hzero] using hlen, fun i hi => ?_, fun bs' d hd => ?_⟩
        · obtain ⟨d, h, hc, hdec, hqv⟩ := hlock i hi
          have hne : s.2.2[i]'hi ≠ bs := fun heq => by rw [heq, hnone] at hc; cases hc
          exact ⟨d, h, by rwa [QueryCache.cacheQuery_of_ne _ _ hne], hdec, getQueryValue?_append_of_eq_some hqv⟩
        · by_cases heq : bs' = bs
          · subst heq; exact Or.inr (Or.inl hh1)
          · rw [QueryCache.cacheQuery_of_ne _ _ heq] at hd; exact hprov bs' d hd
      · obtain ⟨hw_mem, huLog_ne⟩ := liftUnifChal_log_spec huLog
        have hzero := countQ_eq_zero_of_forall_ne huLog_ne
        have h1 : QueryLog.countQ (spec := ChalZModSpec) (⟨Sum.inr (), h_new⟩ :: uLog) (· = Sum.inr ()) = 1 := by
          simp [QueryLog.countQ, QueryLog.getQ_cons] at hzero ⊢; exact hzero
        refine ⟨by simp only [List.length_append, List.length_singleton, QueryLog.countQ_append, h1, hlen],
          fun i hi => ?_, fun bs' d hd => ?_⟩
        · by_cases hlt : i < s.2.2.length
          · obtain ⟨d, h, hc, hdec, hqv⟩ := hlock i hlt
            have hne : s.2.2[i]'hlt ≠ bs := fun heq => by rw [heq, hnone] at hc; cases hc
            exact ⟨d, h, by rw [List.getElem_append_left hlt, QueryCache.cacheQuery_of_ne _ _ hne]; exact hc,
              hdec, getQueryValue?_append_of_eq_some hqv⟩
          · have hi_eq : i = s.2.2.length := by simp only [List.length_append, List.length_singleton] at hi; omega
            subst hi_eq
            refine ⟨w_new, h_new, ?_, decodeScalarBytes_fit64_liftChalTo64 hw_mem,
              hlen ▸ QueryLog.getQueryValue?_append_self_at_countQ w uLog (Sum.inr ()) h_new⟩
            rw [List.getElem_concat_length]; exact QueryCache.cacheQuery_self _ _ _; rfl
        · by_cases heq : bs' = bs
          · subst heq; exact Or.inl (List.mem_append_right _ (List.mem_singleton_self bs'))
          · rw [QueryCache.cacheQuery_of_ne _ _ heq] at hd
            rcases hprov bs' d hd with hmem | hh1' | hm
            · exact Or.inl (List.mem_append_left _ hmem)
            · exact Or.inr (Or.inl hh1')
            · exact Or.inr (Or.inr hm))
    Y ([], ∅, []) [] ⟨by simp [QueryLog.countQ], fun _ hi => by simp at hi, fun _ _ hd => by simp at hd⟩ hz

private theorem innerFull_final_cache {P : Primitives} {ddh : Bytes → Bytes → Bytes → Bool}
    {pk : Bytes} {bSim : UInt8} {A : GapSigEufCmaRoAdv}
    {mStar sigStar wStar : Bytes} {st : SimState3} {outerLog : QueryLog ChalZModSpec}
    (hz : (((mStar, sigStar, some wStar), st), outerLog) ∈ support
      (simulateQ ChalZModSpec.loggingOracle
        ((simulateQ (trackedInnerImpl P pk bSim) (innerFull P ddh pk A)).run ([], ∅, []))).run) :
    ∃ chalIn, xeddsaVerifyChalInput? P pk mStar sigStar = some chalIn ∧ st.2.1 chalIn = some wStar := by
  unfold innerFull at hz
  rw [simulateQ_bind, StateT.run_bind, simulateQ_bind, WriterT.run_bind'] at hz
  simp only [mem_support_bind_iff, support_map, Set.mem_image] at hz
  obtain ⟨⟨⟨⟨m₁, s₁⟩, st₁⟩, _⟩, _, pw, hpw, hpair⟩ := hz
  have hpw1 : pw.1 = ((mStar, sigStar, some wStar), st) := congrArg Prod.fst hpair
  dsimp only at hpw
  rcases hchal : xeddsaVerifyChalInput? P pk m₁ s₁ with _ | chalIn
  · rw [hchal] at hpw; supp_solve [simulateQ_pure]
  · rw [hchal] at hpw
    simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_pure, trackedInnerImpl, QueryImpl.add_apply_inr,
      StateT.run_bind, StateT.run_pure, WriterT.run_bind', mem_support_bind_iff, support_map, Set.mem_image,
      WriterT.run_pure', mem_support_pure_iff] at hpw
    obtain ⟨ro_w, hro_w, _, rfl, hpw_eq⟩ := hpw
    have hpw_fst : ((m₁, s₁, some ro_w.1.1), ro_w.1.2) = pw.1 := congrArg Prod.fst hpw_eq
    rw [← hpw_fst] at hpw1
    simp only [Prod.mk.injEq, Option.some.injEq] at hpw1
    rcases hpw1 with ⟨⟨rfl, rfl, rfl⟩, rfl⟩
    refine ⟨chalIn, hchal, ?_⟩
    rcases support_step_ro chalIn st₁ hro_w with ⟨_, hc, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩
    · exact hc
    · exact QueryCache.cacheQuery_self _ _ _
    · exact QueryCache.cacheQuery_self _ _ _

private theorem wrappedTrace_replayFirstRun_props {P : Primitives}
    (C : XeddsaCurveWitness P) (ddh : Bytes → Bytes → Bytes → Bool)
    (sk : Bytes) {bSim : UInt8} (hbSim : bSim = 0 ∨ bSim = 1) (A : GapSigEufCmaRoAdv) (q_H : ℕ)
    {tr : Trace} {outerLog : QueryLog ChalZModSpec}
    (htr : (tr, outerLog) ∈ support (OracleComp.replayFirstRun
      (wrappedTrace P ddh (P.x25519Base sk) bSim A)))
    (hacc : tr.accepted = true) :
    tr.queryLog.length = outerLog.countQ (· = Sum.inr ()) ∧ tr.targetKey ∈ tr.queryLog ∧
    xeddsaVerifyChalInput? P (P.x25519Base sk) tr.mStar tr.sigStar = some tr.targetKey ∧
    xeddsaVerifyWithDigest P (P.x25519Base sk) tr.mStar tr.sigStar tr.wStar = true ∧
    (∀ s : Fin (q_H + 1), forkPoint q_H tr = some s → QueryLog.getQueryValue? outerLog (Sum.inr ()) s.val =
      some tr.hUsed) := by
  let pk := P.x25519Base sk
  unfold OracleComp.replayFirstRun OracleComp.withQueryLog wrappedTrace at htr
  simp only [simulateQ_map, WriterT.run_map', support_map, Set.mem_image] at htr
  obtain ⟨⟨⟨⟨mStar, sigStar, wStar?⟩, st⟩, log⟩, hmem, heq⟩ := htr
  obtain ⟨htr_eq, rfl⟩ := Prod.mk.inj heq
  cases wStar? with
  | none => rw [← htr_eq] at hacc; simp [buildTrace] at hacc
  | some wStar =>
    obtain ⟨chalIn, hchal, hcache_star⟩ := innerFull_final_cache hmem
    obtain ⟨hlen, hlock, hprov⟩ := inner_honest_invariant C sk hbSim (innerFull P ddh pk A) hmem
    rw [← htr_eq] at hacc ⊢; dsimp only [buildTrace] at hacc ⊢; rw [hchal]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hacc
    obtain ⟨hver, hfresh⟩ := hacc
    obtain ⟨_, y, _, hchal_y, _, hnoH1, hdrop64⟩ := xeddsaVerifyWithDigest_spec C hver
    have hchal_eq : chalIn = sigStar.take 32 ++ C.compressEd y ++ mStar := Option.some.inj (hchal.symm.trans hchal_y)
    have hmem_qlog : chalIn ∈ st.2.2 := by
      rcases hprov chalIn wStar hcache_star with hq | hh1 | hmsg
      · exact hq
      · rw [hchal_eq, hnoH1] at hh1; cases hh1
      · rw [hchal_eq, hdrop64] at hmsg; exact absurd hmsg hfresh
    refine ⟨hlen, hmem_qlog, rfl, hver, fun s hs => ?_⟩
    obtain ⟨hslt, hs_elem⟩ :=
      List.getElem?_eq_some_iff.mp (by simpa [buildTrace, hchal] using forkPoint_getElem?_eq_some_target hs)
    obtain ⟨d, h, hd_cache, hd_dec, hqv⟩ := hlock s.val hslt
    rw [hs_elem, hcache_star] at hd_cache; obtain rfl := Option.some.inj hd_cache
    simpa [Trace.hUsed, buildTrace, hd_dec] using hqv

private theorem wrappedTrace_forkPoint_isSome_eq_accepted {P : Primitives}
    (C : XeddsaCurveWitness P) (ddh : Bytes → Bytes → Bytes → Bool)
    (sk : Bytes) {bSim : UInt8} (hbSim : bSim = 0 ∨ bSim = 1)
    {A : GapSigEufCmaRoAdv} (hA : A.Bounded) {tr : Trace}
    (htr : tr ∈ support (wrappedTrace P ddh (P.x25519Base sk) bSim A)) :
    (forkPoint (xeddsaChalBudget A.q_ro A.q_verify A.q_prim_sigSign) tr).isSome = tr.accepted := by
  let q_H := xeddsaChalBudget A.q_ro A.q_verify A.q_prim_sigSign
  cases hacc : tr.accepted with
  | false => simp [forkPoint, hacc]
  | true =>
    obtain ⟨outerLog, hlog⟩ := exists_log_of_mem_support htr
    have hcount_le := log_countQ_le_of_isQueryBoundP (wrappedTrace_isQueryBoundP P ddh (P.x25519Base sk) bSim hA) hlog
    obtain ⟨hlen, hmem_qlog, _, _, _⟩ := wrappedTrace_replayFirstRun_props C ddh sk hbSim A q_H hlog hacc
    have hidx_lt : tr.queryLog.findIdx (· == tr.targetKey) < q_H + 1 :=
      Nat.lt_of_lt_of_le (List.findIdx_lt_length_of_exists ⟨tr.targetKey, hmem_qlog, beq_self_eq_true _⟩)
        (hlen ▸ hcount_le)
    simp only [forkPoint, hacc, ↓reduceIte, hmem_qlog,
      show tr.queryLog.findIdx (· == tr.targetKey) < xeddsaChalBudget A.q_ro A.q_verify A.q_prim_sigSign + 1 from
        hidx_lt, ↓reduceDIte, Option.isSome_some]

private theorem inner_prefix_det_one_more_inr {γ : Type} (P : Primitives) (pk : Bytes) (bSim : UInt8)
    (Y : OracleComp InnerSpec γ) (st : SimState3) {z₁ z₂ : γ × SimState3} {outerLog₁ outerLog₂ : QueryLog ChalZModSpec}
    (h₁ : (z₁, outerLog₁) ∈ support (simulateQ ChalZModSpec.loggingOracle
      ((simulateQ (trackedInnerImpl P pk bSim) Y).run st)).run)
    (h₂ : (z₂, outerLog₂) ∈ support (simulateQ ChalZModSpec.loggingOracle
      ((simulateQ (trackedInnerImpl P pk bSim) Y).run st)).run)
    (p : QueryLog ChalZModSpec) {v₁ v₂ : ZMod l25519} {rest₁ rest₂ : QueryLog ChalZModSpec}
    (hlog₁ : outerLog₁ = p ++ (⟨Sum.inr (), v₁⟩ :: rest₁))
    (hlog₂ : outerLog₂ = p ++ (⟨Sum.inr (), v₂⟩ :: rest₂)) :
    z₁.2.2.2.take (st.2.2.length + p.countQ (· = Sum.inr ()) + 1) =
      z₂.2.2.2.take (st.2.2.length + p.countQ (· = Sum.inr ()) + 1) := by
  induction Y using OracleComp.inductionOn generalizing st z₁ z₂ outerLog₁ outerLog₂ p v₁ v₂ rest₁ rest₂ with
  | pure _ => supp_solve [simulateQ_pure]
  | query_bind t oa ih =>
    rw [OracleComp.run_simulateQ_query_bind, simulateQ_bind, WriterT.run_bind', support_bind] at h₁ h₂
    simp only [Set.mem_iUnion, support_map, Set.mem_image] at h₁ h₂
    obtain ⟨us_w₁, hus_w₁, pw₁, hpw₁, hz_eq₁⟩ := h₁
    obtain ⟨us_w₂, hus_w₂, pw₂, hpw₂, hz_eq₂⟩ := h₂
    dsimp only [Prod.map, id] at hz_eq₁ hz_eq₂
    obtain ⟨rfl, hz2₁⟩ := Prod.mk.inj hz_eq₁; obtain ⟨rfl, hz2₂⟩ := Prod.mk.inj hz_eq₂
    have ho₁ := hz2₁.trans hlog₁; have ho₂ := hz2₂.trans hlog₂
    rcases t with ((n | q) | bs)
    · obtain ⟨u₁, rfl⟩ := support_step_unif P pk bSim n st hus_w₁
      obtain ⟨u₂, rfl⟩ := support_step_unif P pk bSim n st hus_w₂
      cases p with
      | nil =>
        simp only [List.singleton_append, List.nil_append, List.cons.injEq] at ho₁
        exact absurd (congrArg Sigma.fst ho₁.1) (by simp)
      | cons ph pt =>
        simp only [List.cons_append, List.cons.injEq] at ho₁ ho₂
        obtain rfl : u₁ = u₂ := eq_of_heq (Sigma.mk.inj (ho₁.1.trans ho₂.1.symm)).2
        have hph_ne : ph.1 ≠ Sum.inr () := by rw [← ho₁.1]; simp
        rw [show QueryLog.countQ (spec := ChalZModSpec) (ph :: pt) (· = Sum.inr ()) =
            QueryLog.countQ (spec := ChalZModSpec) pt (· = Sum.inr ()) by
          simp [QueryLog.countQ, QueryLog.getQ_cons, hph_ne]]
        exact ih u₁ st hpw₁ hpw₂ pt ho₁.2 ho₂.2
    · obtain rfl := support_step_progSign P pk bSim q st hus_w₁
      obtain rfl := support_step_progSign P pk bSim q st hus_w₂
      simp only [List.nil_append] at ho₁ ho₂
      exact ih _ (progSignStep P pk bSim q st).2 hpw₁ hpw₂ p ho₁ ho₂
    · simp only [trackedInnerImpl, QueryImpl.add_apply_inr] at hus_w₁ hus_w₂
      rcases support_step_ro bs st hus_w₁ with ⟨w₁, hc₁, rfl⟩ | ⟨hn₁, ht₁, w₁, uLog₁, hu₁, rfl⟩ | ⟨hn₁, hf₁, hchal₁,
          w₁, uLog₁, hu₁, rfl⟩ <;>
        rcases support_step_ro bs st hus_w₂ with ⟨w₂, hc₂, rfl⟩ | ⟨hn₂, ht₂, w₂, uLog₂, hu₂, rfl⟩ | ⟨hn₂, hf₂,
          hchal₂, w₂, uLog₂, hu₂, rfl⟩
      · obtain rfl := Option.some.inj (hc₁.symm.trans hc₂)
        simp only [List.nil_append] at ho₁ ho₂
        exact ih w₁ st hpw₁ hpw₂ p ho₁ ho₂
      · rw [hc₁] at hn₂; cases hn₂
      · rw [hc₁] at hn₂; cases hn₂
      · rw [hn₁] at hc₂; cases hc₂
      · obtain ⟨_, hne₁⟩ := liftUnifChal_log_spec hu₁; obtain ⟨_, hne₂⟩ := liftUnifChal_log_spec hu₂
        obtain ⟨p₁', hp₁', htail₁⟩ := all_inl_append_eq_append_inr hne₁ ho₁
        obtain ⟨p₂', hp₂', htail₂⟩ := all_inl_append_eq_append_inr hne₂ ho₂
        obtain ⟨rfl, rfl, rfl⟩ := liftUnifChal_log_prefix_det hu₁ hu₂ (hp₁'.symm.trans hp₂')
        rw [hp₁', QueryLog.countQ_append, countQ_eq_zero_of_forall_ne hne₁, zero_add]
        exact ih w₁ (st.1, st.2.1.cacheQuery bs w₁, st.2.2) hpw₁ hpw₂ p₁' htail₁ htail₂
      · rw [ht₁] at hf₂; cases hf₂
      · rw [hn₁] at hc₂; cases hc₂
      · rw [hf₁] at ht₂; cases ht₂
      · cases p with
        | nil =>
          simp only [QueryLog.countQ, QueryLog.getQ_nil, List.length_nil, add_zero]
          have h₁' := (inner_queryLog_shape P pk bSim (oa w₁) (st.1, st.2.1.cacheQuery bs w₁, st.2.2 ++ [bs]) hpw₁).2
          have h₂' := (inner_queryLog_shape P pk bSim (oa w₂) (st.1, st.2.1.cacheQuery bs w₂, st.2.2 ++ [bs]) hpw₂).2
          dsimp only at h₁' h₂'
          rw [show st.2.2.length + 1 = (st.2.2 ++ [bs]).length by list_solve, h₁', h₂']
        | cons ph pt =>
          simp only [List.cons_append, List.cons.injEq] at ho₁ ho₂
          obtain rfl : hchal₁ = hchal₂ := eq_of_heq (Sigma.mk.inj (ho₁.1.trans ho₂.1.symm)).2
          obtain ⟨_, hne₁⟩ := liftUnifChal_log_spec hu₁; obtain ⟨_, hne₂⟩ := liftUnifChal_log_spec hu₂
          obtain ⟨p₁', hp₁', htail₁⟩ := all_inl_append_eq_append_inr hne₁ ho₁.2
          obtain ⟨p₂', hp₂', htail₂⟩ := all_inl_append_eq_append_inr hne₂ ho₂.2
          obtain ⟨rfl, rfl, rfl⟩ := liftUnifChal_log_prefix_det hu₁ hu₂ (hp₁'.symm.trans hp₂')
          have hph_fst : ph.1 = Sum.inr () := by simpa using congrArg Sigma.fst ho₁.1.symm
          have hcnt : QueryLog.countQ (spec := ChalZModSpec) (ph :: pt) (· = Sum.inr ()) =
              p₁'.countQ (· = Sum.inr ()) + 1 := by
            rw [show QueryLog.countQ (spec := ChalZModSpec) (ph :: pt) (· = Sum.inr ()) =
                QueryLog.countQ (spec := ChalZModSpec) pt (· = Sum.inr ()) + 1 by
              simp [QueryLog.countQ, QueryLog.getQ_cons, hph_fst], hp₁', QueryLog.countQ_append,
              countQ_eq_zero_of_forall_ne hne₁, zero_add]
          rw [hcnt, show st.2.2.length + (p₁'.countQ (· = Sum.inr ()) + 1) + 1 =
              (st.2.2 ++ [bs]).length + p₁'.countQ (· = Sum.inr ()) + 1 by list_solve]
          exact ih w₁ (st.1, st.2.1.cacheQuery bs w₁, st.2.2 ++ [bs]) hpw₁ hpw₂ p₁' htail₁ htail₂

private theorem wrappedTrace_contextFork_sound {P : Primitives}
    (C : XeddsaCurveWitness P) (ddh : Bytes → Bytes → Bytes → Bool)
    (sk : Bytes) {bSim : UInt8} (hbSim : bSim = 0 ∨ bSim = 1) (A : GapSigEufCmaRoAdv) (q_H : ℕ)
    {tr₁ tr₂ : Trace}
    (hsup : some (tr₁, tr₂) ∈ support
      (OracleComp.contextFork (wrappedTrace P ddh (P.x25519Base sk) bSim A) (forkQbChal q_H) (Sum.inr ())
        (forkPoint q_H))) :
    xeddsaVerifyWithDigest P (P.x25519Base sk) tr₁.mStar tr₁.sigStar tr₁.wStar = true ∧
      xeddsaVerifyWithDigest P (P.x25519Base sk) tr₂.mStar tr₂.sigStar tr₂.wStar = true ∧
      xeddsaVerifyChalInput? P (P.x25519Base sk) tr₁.mStar tr₁.sigStar =
        xeddsaVerifyChalInput? P (P.x25519Base sk) tr₂.mStar tr₂.sigStar ∧
      tr₁.hUsed ≠ tr₂.hUsed := by
  let pk := P.x25519Base sk
  let main := wrappedTrace P ddh pk bSim A
  let P_out : Trace → QueryLog ChalZModSpec → Prop := fun tr log =>
    tr.accepted = true → xeddsaVerifyChalInput? P pk tr.mStar tr.sigStar = some tr.targetKey ∧
      xeddsaVerifyWithDigest P pk tr.mStar tr.sigStar tr.wStar = true ∧
      (∀ s : Fin (q_H + 1), forkPoint q_H tr = some s → QueryLog.getQueryValue? log (Sum.inr ()) s.val = some tr.hUsed)
  obtain ⟨_, _, s, hcf₁, hcf₂, hP₁, hP₂, hneq⟩ :=
    OracleComp.contextFork_propertyTransfer main (forkQbChal q_H) (Sum.inr ()) (forkPoint q_H) P_out
      (fun hmem hacc => let ⟨_, _, a, b, c⟩ := wrappedTrace_replayFirstRun_props C ddh sk hbSim A q_H hmem hacc; ⟨a, b, c⟩)
      hsup
  obtain ⟨hchal₁, hver₁, hqv₁⟩ := hP₁ (accepted_of_forkPoint_eq_some hcf₁)
  obtain ⟨hchal₂, hver₂, hqv₂⟩ := hP₂ (accepted_of_forkPoint_eq_some hcf₂)
  have hh_ne : tr₁.hUsed ≠ tr₂.hUsed := fun heq => hneq (by rw [hqv₁ s hcf₁, hqv₂ s hcf₂, heq])
  obtain ⟨path, s', located, second, hpath, hcf_path, _, _, _, htr₁, htr₂⟩ :=
    OracleComp.contextFork_success main (forkQbChal q_H) (Sum.inr ()) (forkPoint q_H) hsup
  obtain rfl : s = s' := Option.some.inj ((htr₁ ▸ hcf₁).symm.trans hcf_path)
  let commonLog : QueryLog ChalZModSpec := located.occurrence.before.toList
  have htrlog₁ : (tr₁, (OracleComp.replayPathResult main path).2) ∈ support (OracleComp.replayFirstRun main) := by
    simpa [OracleComp.replayPathResult, OracleComp.pathLogResult, htr₁] using
      OracleComp.replayPathResult_mem_support_replayFirstRun main path hpath
  have htrlog₂ : (tr₂, (OracleComp.replayPathResult main second.path).2) ∈ support (OracleComp.replayFirstRun main) := by
    simpa [OracleComp.replayPathResult, OracleComp.pathLogResult, htr₂] using
      OracleComp.replayPathResult_mem_support_replayFirstRun main second.path
        (OracleComp.mem_support_replayFirstPath main second.path)
  have hlog₁ : (OracleComp.replayPathResult main path).2 = commonLog ++ (⟨Sum.inr (), located.completion.answer⟩ ::
      (OracleComp.replayPathResult (located.occurrence.resume located.completion.answer)
        located.completion.suffix).2) := by
    have htr := congrArg (fun p : PFunctor.FreeM.Path main =>
      (PFunctor.FreeM.Path.trace main p).toList) located.path_eq
    exact htr.symm.trans (congrArg FreeMonoid.toList
      (PFunctor.FreeM.Cursor.Occurrence.trace_plug located.occurrence located.completion.answer
        located.completion.suffix))
  have hlog₂ : (OracleComp.replayPathResult main second.path).2 = commonLog ++ (⟨Sum.inr (), second.answer⟩ ::
      (OracleComp.replayPathResult (located.occurrence.resume second.answer) second.suffix).2) :=
    congrArg FreeMonoid.toList
      (PFunctor.FreeM.Cursor.Occurrence.trace_plug located.occurrence second.answer second.suffix)
  unfold OracleComp.replayFirstRun OracleComp.withQueryLog main wrappedTrace at htrlog₁ htrlog₂
  simp only [simulateQ_map, WriterT.run_map', support_map, Set.mem_image] at htrlog₁ htrlog₂
  obtain ⟨⟨⟨out₁, st₁⟩, _⟩, hmem₁, heq₁⟩ := htrlog₁
  obtain ⟨⟨⟨out₂, st₂⟩, _⟩, hmem₂, heq₂⟩ := htrlog₂
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq₁; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq₂
  have htakeEq : (buildTrace P pk (out₁, st₁)).queryLog.take ((s : ℕ) + 1) =
      (buildTrace P pk (out₂, st₂)).queryLog.take ((s : ℕ) + 1) := by
    have hcnt : commonLog.countQ (· = Sum.inr ()) = s.val :=
      (QueryLog.countQ_eq_occurrences commonLog (Sum.inr ())).trans (by simp [commonLog])
    rw [show (buildTrace P pk (out₁, st₁)).queryLog = st₁.2.2 by rcases out₁ with ⟨_, _, _ | _⟩ <;> rfl,
      show (buildTrace P pk (out₂, st₂)).queryLog = st₂.2.2 by rcases out₂ with ⟨_, _, _ | _⟩ <;> rfl, ← hcnt]
    simpa using inner_prefix_det_one_more_inr P pk bSim (innerFull P ddh pk A) ([], ∅, []) hmem₁ hmem₂ commonLog hlog₁ hlog₂
  have htgt_eq : (buildTrace P pk (out₁, st₁)).targetKey = (buildTrace P pk (out₂, st₂)).targetKey := by
    have h1 := (List.getElem?_take_of_lt (l := (buildTrace P pk (out₁, st₁)).queryLog) (Nat.lt_succ_self (s : ℕ))).symm
    have h2 := (List.getElem?_take_of_lt (l := (buildTrace P pk (out₂, st₂)).queryLog) (Nat.lt_succ_self (s : ℕ))).symm
    exact Option.some.inj (by rw [← forkPoint_getElem?_eq_some_target hcf₁,
      ← forkPoint_getElem?_eq_some_target hcf₂, h1, h2, htakeEq])
  exact ⟨hver₁, hver₂, by rw [hchal₁, hchal₂, htgt_eq], hh_ne⟩

end Coupling

/-! ## Replay-forking `GapDH` adversary and main EUF-CMA bounds -/

section MainReduction

abbrev PrimQueryKey := Nat × List Bytes × Option Bytes × Option SignalPqxdh.MessageKeys

def primQueryToKey : PrimQuery → PrimQueryKey
  | .x25519 sk pk          => (0, [sk, pk], none, none)
  | .x25519Base sk         => (1, [sk], none, none)
  | .isCanonical pk        => (2, [pk], none, none)
  | .pow8 pk               => (3, [pk], none, none)
  | .sigPkGen sk           => (4, [sk], none, none)
  | .sigSign sk m r        => (5, [sk, m, r], none, none)
  | .sigVerify pk m sg     => (6, [pk, m, sg], none, none)
  | .kemKeyGen seed        => (7, [seed], none, none)
  | .kemEncaps pk r        => (8, [pk, r], none, none)
  | .kemDecaps sk ct       => (9, [sk, ct], none, none)
  | .hkdfDerive96 ikm      => (10, [ikm], none, none)
  | .rootCreateChain rk dh => (11, [rk, dh], none, none)
  | .chainKdfSeed ck       => (12, [ck], none, none)
  | .chainKdfNext ck       => (13, [ck], none, none)
  | .spqrInitSend q r      => (14, [q, r], none, none)
  | .spqrInitRecv q m      => (15, [q, m], none, none)
  | .deriveMsgKeys m s     => (16, [m], s, none)
  | .aeadEnc mk ad pt      => (17, [ad, pt], none, some mk)
  | .aeadDec mk ad ct      => (18, [ad, ct], none, some mk)

def primQueryOfKey : PrimQueryKey → PrimQuery
  | (0, [sk, pk], _, _)        => .x25519 sk pk
  | (1, [sk], _, _)            => .x25519Base sk
  | (2, [pk], _, _)            => .isCanonical pk
  | (3, [pk], _, _)            => .pow8 pk
  | (4, [sk], _, _)            => .sigPkGen sk
  | (5, [sk, m, r], _, _)      => .sigSign sk m r
  | (6, [pk, m, sg], _, _)     => .sigVerify pk m sg
  | (7, [seed], _, _)          => .kemKeyGen seed
  | (8, [pk, r], _, _)         => .kemEncaps pk r
  | (9, [sk, ct], _, _)        => .kemDecaps sk ct
  | (10, [ikm], _, _)          => .hkdfDerive96 ikm
  | (11, [rk, dh], _, _)       => .rootCreateChain rk dh
  | (12, [ck], _, _)           => .chainKdfSeed ck
  | (13, [ck], _, _)           => .chainKdfNext ck
  | (14, [q, r], _, _)         => .spqrInitSend q r
  | (15, [q, m], _, _)         => .spqrInitRecv q m
  | (16, [m], s, _)            => .deriveMsgKeys m s
  | (17, [ad, pt], _, some mk) => .aeadEnc mk ad pt
  | (18, [ad, ct], _, some mk) => .aeadDec mk ad ct
  | _                          => .isCanonical []

theorem primQueryOfKey_toKey (q : PrimQuery) : primQueryOfKey (primQueryToKey q) = q := by cases q <;> rfl

local instance : DecidableEq PrimQuery := fun a b =>
  decidable_of_iff (primQueryToKey a = primQueryToKey b)
    ⟨fun h => by rw [← primQueryOfKey_toKey a, ← primQueryOfKey_toKey b, h], congrArg primQueryToKey⟩

local instance : DecidableEq ForkSpec.Domain := inferInstance

def decEqPrimRange : (q : PrimQuery) → DecidableEq (primSpec.Range q)
  | .x25519 _ _ | .x25519Base _ | .pow8 _ | .sigPkGen _ | .sigSign _ _ _
  | .chainKdfSeed _ | .chainKdfNext _ | .aeadEnc _ _ _ => inferInstanceAs (DecidableEq Bytes)
  | .isCanonical _ | .sigVerify _ _ _ => inferInstanceAs (DecidableEq Bool)
  | .kemKeyGen _ | .rootCreateChain _ _ => inferInstanceAs (DecidableEq (Bytes × Bytes))
  | .kemEncaps _ _ => inferInstanceAs (DecidableEq (Option (Bytes × Bytes)))
  | .kemDecaps _ _ | .aeadDec _ _ _ => inferInstanceAs (DecidableEq (Option Bytes))
  | .hkdfDerive96 _ => inferInstanceAs (DecidableEq SignalPqxdh.DRKey)
  | .spqrInitSend _ _ => inferInstanceAs (DecidableEq (Option (Bytes × Option Bytes × Bytes)))
  | .spqrInitRecv _ _ => inferInstanceAs (DecidableEq (Option (Bytes × Option Bytes)))
  | .deriveMsgKeys _ _ => inferInstanceAs (DecidableEq SignalPqxdh.MessageKeys)

local instance : (t : ForkSpec.Domain) → DecidableEq (ForkSpec.Range t)
  | .inl (.inl (.inl n)) => inferInstanceAs (DecidableEq (Fin (n + 1)))
  | .inl (.inl (.inr q)) => decEqPrimRange q
  | .inl (.inr _)        => inferInstanceAs (DecidableEq Bool)
  | .inr ()              => inferInstanceAs (DecidableEq (ZMod l25519))

private def liftUnifBase {α : Type} (oa : ProbComp α) : OracleComp (PrimBaseSpec + gapDhOracleSpec) α :=
  simulateQ (QueryImpl.ofLift unifSpec (OracleComp (PrimBaseSpec + gapDhOracleSpec))) oa

private def forkRunAt (P : Primitives) (A : GapSigEufCmaRoAdv) (bSim : UInt8) (U V : Bytes) :
    OracleComp (PrimBaseSpec + gapDhOracleSpec) Bytes := do
  let q_H := xeddsaChalBudget A.q_ro A.q_verify A.q_prim_sigSign
  let res? ← simulateQ answerChalOnBase
    (OracleComp.contextFork (rawTrace P U bSim A) (forkQbFork q_H) (Sum.inr ()) (forkPoint q_H))
  match res? with
  | none => pure (List.replicate 32 0)
  | some (tr₁, tr₂) =>
      let skExt := extractClampedKey tr₁.sigStar tr₂.sigStar tr₁.hUsed tr₂.hUsed
      liftM ((PrimBaseSpec + gapDhOracleSpec).query (Sum.inl (Sum.inr (.x25519 skExt V))))

private def forkGapDhAdv (P : Primitives) (A : GapSigEufCmaRoAdv) : GapDhAdv where
  run U V := do
    let bBool ← liftUnifBase ($ᵗ Bool)
    forkRunAt P A (if bBool then 1 else 0) U V
  q_ddh := 2 * A.q_ddh
  q_prim := 2 * A.q_prim + 1

private theorem isQueryBoundP_answerChalOnBase_gen {α : Type} {oa : OracleComp ForkSpec α} {N : ℕ}
    {pF : ForkSpec.Domain → Prop} [DecidablePred pF]
    {pB : (PrimBaseSpec + gapDhOracleSpec).Domain → Prop} [DecidablePred pB]
    (hInl : ∀ q, pF (.inl q) ↔ pB q) (hInr : ¬ pF (.inr ())) (hUnif : ∀ n, ¬ pB (.inl (.inl n)))
    (h : OracleComp.IsQueryBoundP oa pF N) :
    OracleComp.IsQueryBoundP (simulateQ answerChalOnBase oa) pB N := by
  induction oa using OracleComp.inductionOn generalizing N with
  | pure _ => simp [simulateQ_pure]
  | query_bind t _ ih =>
    rw [OracleComp.isQueryBoundP_query_bind_iff] at h
    rcases t with (q | ⟨⟩)
    · simp only [simulateQ_bind, simulateQ_spec_query, answerChalOnBase]
      change OracleComp.IsQueryBoundP (liftM ((PrimBaseSpec + gapDhOracleSpec).query q) >>= fun u =>
        simulateQ answerChalOnBase _) pB N
      rw [OracleComp.isQueryBoundP_query_bind_iff]
      exact ⟨h.1.imp_left (not_congr (hInl q)).1, fun u => ih u (by simpa [hInl q] using h.2 u)⟩
    · simp only [simulateQ_bind, simulateQ_spec_query, answerChalOnBase]
      exact (OracleComp.isQueryBoundP_bind (n := 0) (m := N)
        (isQueryBoundP_ofLift_unif ($ᵗ (ZMod l25519)) pB fun k => by
          change OracleComp.IsQueryBoundP (liftM ((PrimBaseSpec + gapDhOracleSpec).query (.inl (.inl k)))) pB 0
          simp [OracleComp.isQueryBoundP_query_iff, hUnif k])
        fun u _ => ih u (by simpa [hInr] using h.2 u)).mono (by bound_solve)

private theorem forkGapDhAdv_bounded (P : Primitives) {A : GapSigEufCmaRoAdv} (hA : A.Bounded) :
    (forkGapDhAdv P A).Bounded := by
  have hgo (pF : ForkSpec.Domain → Prop) [DecidablePred pF]
      (pB : (PrimBaseSpec + gapDhOracleSpec).Domain → Prop) [DecidablePred pB]
      (n k : ℕ) (hInl : ∀ q, pF (.inl q) ↔ pB q) (hInr : ¬ pF (.inr ())) (hUnif : ∀ m, ¬ pB (.inl (.inl m)))
      (hTr : ∀ U b, OracleComp.IsQueryBoundP (rawTrace P U b A) pF n)
      (hX : ∀ sk V, pB (.inl (.inr (.x25519 sk V))) → 0 < k) (U V : Bytes) :
      OracleComp.IsQueryBoundP ((forkGapDhAdv P A).run U V) pB (2 * n + k) := by
    dsimp only [forkGapDhAdv, forkRunAt]
    refine (OracleComp.isQueryBoundP_bind (n := 0) (m := 2 * n + k)
      (isQueryBoundP_ofLift_unif ($ᵗ Bool) pB fun m => by
        change OracleComp.IsQueryBoundP (liftM ((PrimBaseSpec + gapDhOracleSpec).query (.inl (.inl m)))) pB 0
        simp [OracleComp.isQueryBoundP_query_iff, hUnif m]) fun bBool _ =>
      (OracleComp.isQueryBoundP_bind (n := n + n) (m := k) (isQueryBoundP_answerChalOnBase_gen hInl hInr hUnif
          (OracleComp.isQueryBoundP_contextFork _ _ _ _ _ n (hTr U (if bBool then 1 else 0))))
        fun res? _ => by
          rcases res? with _ | ⟨tr₁, tr₂⟩
          · simp
          · dsimp only; exact (OracleComp.isQueryBoundP_query_iff ..).2 (hX _ V)).mono (by bound_solve)).mono (by bound_solve)
  exact ⟨hgo _ _ A.q_ddh 0 (fun q => by rcases q with (_ | _) <;> simp [isForkDdhQuery]) (by simp [isForkDdhQuery])
      (by simp) (fun U b => rawTrace_isQueryBoundP_ddh P U b hA) (fun _ _ h => by simp at h),
    hgo _ _ A.q_prim 1 (fun q => by rcases q with ((_ | _) | _) <;> simp [isForkPrimQuery, isPrimQuery])
      (by simp [isForkPrimQuery]) (by simp [isPrimQuery])
      (fun U b => rawTrace_isQueryBoundP_prim P U b hA) (fun _ _ _ => Nat.zero_lt_one)⟩

private noncomputable def forkFinish (P : Primitives) (V : Bytes) : Option (Trace × Trace) → Bytes
  | none => List.replicate 32 0
  | some (tr₁, tr₂) => P.x25519 (extractClampedKey tr₁.sigStar tr₂.sigStar tr₁.hUsed tr₂.hUsed) V

private theorem forkGapDhAdv_pointwise_ennreal {P : Primitives}
    (hWF : WellFormedPrimitivesδ P) (C : XeddsaCurveWitness P) {A : GapSigEufCmaRoAdv} (hA : A.Bounded)
    {u : Bytes} (hu_len : u.length = 32) (v : Bytes) :
    let q_H := xeddsaChalBudget A.q_ro A.q_verify A.q_prim_sigSign
    let ddhImpl : QueryImpl gapDhOracleSpec ProbComp := fun (X, Y, Z) => pure (P.isValidDhTriple X Y Z)
    let accU := Pr{let tr ← wrappedTrace P P.isValidDhTriple (P.x25519Base u) (C.edSign (clampedScalarZMod u)) A}[tr.accepted = true]
    let runComp := simulateQ (primBaseImpl P + ddhImpl) ((forkGapDhAdv P A).run (P.x25519Base u) (P.x25519Base v))
    (2 : ℝ≥0∞)⁻¹ * (accU * (accU / ((q_H + 1 : ℕ) : ℝ≥0∞) - (l25519 : ℝ≥0∞)⁻¹)) ≤
      Pr{let Z ← runComp}[(P.pow8 Z == P.pow8 (P.x25519 u (P.x25519Base v))) = true] := by
  intro q_H ddhImpl accU runComp
  let _ : MeasurableSpace Bool := ⊤
  let _ : MeasurableSpace (Option (Trace × Trace)) := ⊤
  let U := P.x25519Base u; let V := P.x25519Base v
  let bTrue := C.edSign (clampedScalarZMod u)
  have hbTrue_bool : bTrue = 0 ∨ bTrue = 1 := C.edSign_bool (clampedScalarZMod u)
  let cfComp := OracleComp.contextFork (wrappedTrace P P.isValidDhTriple U bTrue A) (forkQbChal q_H) (Sum.inr ())
    (forkPoint q_H)
  have haccE_eq : (∑ s : Fin (q_H + 1),
      Pr{let tr ← wrappedTrace P P.isValidDhTriple U bTrue A}[forkPoint q_H tr = some s]) = accU := by
    rw [← _root_.prEvent_isSome_eq_sum]
    exact prEvent_congr_of_support _ _ _ fun tr htr => by
      rw [wrappedTrace_forkPoint_isSome_eq_accepted C P.isValidDhTriple u hbTrue_bool hA htr]
  have hcf_le : accU * (accU / ((q_H + 1 : ℕ) : ℝ≥0∞) - (l25519 : ℝ≥0∞)⁻¹) ≤ Pr{let r ← cfComp}[r.isSome = true] := by
    have hraw := OracleComp.le_prEvent_isSome_contextFork (wrappedTrace P P.isValidDhTriple U bTrue A) (forkQbChal q_H)
      (Sum.inr ()) (forkPoint q_H)
      (OracleComp.CfReachable.toPathCfReachable (wrappedTrace_forkPoint_cfReachable P P.isValidDhTriple U bTrue A q_H))
    have hcard : Fintype.card (ChalZModSpec.Range (Sum.inr ())) = l25519 := ZMod.card l25519
    simpa only [haccE_eq, forkQbChal, hcard] using hraw
  have hforkAt : simulateQ (primBaseImpl P + ddhImpl) (forkRunAt P A bTrue U V) =
      forkFinish P V <$> simulateQ evalChalZMod cfComp := by
    unfold forkRunAt
    rw [simulateQ_bind, ← QueryImpl.simulateQ_compose, evalSide_comp_answerChalOnBase,
      QueryImpl.simulateQ_compose, elimSide_contextFork_eq, elimSide_rawTrace_eq, map_eq_bind_pure_comp]
    refine bind_congr fun res? => ?_
    rcases res? with _ | ⟨_, _⟩
    · simp [forkFinish, simulateQ_pure]
    · simp only [Function.comp_apply, forkFinish]; rw [simulateQ_spec_query]; rfl
  have hwin_bTrue : Pr{let r ← cfComp}[r.isSome = true] ≤
      Pr{let Z ← simulateQ (primBaseImpl P + ddhImpl) (forkRunAt P A bTrue U V)}[(P.pow8 Z == P.pow8 (P.x25519 u V)) = true] := by
    rw [prEvent_eq_evalDist_of_discrete, ← (evalChalZMod_evalDistEq cfComp).evalDist_eq,
      ← prEvent_eq_evalDist_of_discrete, hforkAt, prEvent_map]
    refine prEvent_mono_of_support _ _ _ fun r hr hisSome => ?_
    rcases r with _ | ⟨tr₁, tr₂⟩
    · simp at hisSome
    have hr_cf : some (tr₁, tr₂) ∈ support cfComp := by
      rwa [OracleComp.mem_support_iff_evalDist_singleton_pos, (evalChalZMod_evalDistEq cfComp).evalDist_eq,
        ← OracleComp.mem_support_iff_evalDist_singleton_pos] at hr
    obtain ⟨hver₁, hver₂, hchal_eq, hh_ne⟩ :=
      wrappedTrace_contextFork_sound C P.isValidDhTriple u hbTrue_bool A q_H hr_cf
    have hdh := x25519_extractClampedKey_eq hWF C (v := v) hu_len hver₁ hver₂ hchal_eq rfl rfl hh_ne
    dsimp only [forkFinish, Trace.hUsed, V]; rw [hdh]; exact beq_self_eq_true _
  have hcoin : (2 : ℝ≥0∞)⁻¹ *
      Pr{let Z ← simulateQ (primBaseImpl P + ddhImpl) (forkRunAt P A bTrue U V)}[(P.pow8 Z == P.pow8 (P.x25519 u V)) = true] ≤
      Pr{let Z ← runComp}[(P.pow8 Z == P.pow8 (P.x25519 u V)) = true] := by
    have hrun : runComp = (($ᵗ Bool) >>= fun bBool =>
        simulateQ (primBaseImpl P + ddhImpl) (forkRunAt P A (if bBool then 1 else 0) U V)) := by
      dsimp only [runComp, forkGapDhAdv, liftUnifBase]
      rw [simulateQ_bind, simulateQ_comp_ofLift_unif (primBaseImpl P + ddhImpl)
        (fun n => by
          change simulateQ (primBaseImpl P + ddhImpl)
            (liftM ((PrimBaseSpec + gapDhOracleSpec).query (.inl (.inl n)))) = _
          rw [simulateQ_spec_query]; rfl)]
    rw [hrun, prEvent_bind_eq_sum_fintype]
    let bGoal : Bool := (bTrue == 1)
    have hs := Finset.single_le_sum (f := fun bBool : Bool => Pr{let z ← $ᵗ Bool}[z = bBool] *
      Pr{let Z ← simulateQ (primBaseImpl P + ddhImpl) (forkRunAt P A (if bBool then 1 else 0) U V)}[(P.pow8 Z == P.pow8 (P.x25519 u V)) = true]) (fun _ _ => zero_le) (Finset.mem_univ bGoal)
    rw [SampleableType.prEvent_uniformSample_eq_singleton, Fintype.card_bool,
      show (if bGoal then (1 : UInt8) else 0) = bTrue by rcases hbTrue_bool with h | h <;> simp [bGoal, h]] at hs
    exact hs
  exact (mul_le_mul_of_nonneg_left (hcf_le.trans hwin_bTrue) zero_le).trans hcoin

private theorem gapSigEufCmaSim_forking_quad (P : Primitives) (hWF : WellFormedPrimitivesδ P) (C : XeddsaCurveWitness P)
    {A : GapSigEufCmaRoAdv} (hA : A.Bounded) :
    let q_H := xeddsaChalBudget A.q_ro A.q_verify A.q_prim_sigSign
    let epsSim := max 0 ((𝒟[gapSigEufCmaSimExp P C P.isValidDhTriple A] {true}).toReal - xeddsaModLoss q_H)
    (forkGapDhAdv P A).Bounded ∧ (forkGapDhAdv P A).q_ddh ≤ 2 * A.q_ddh ∧ (forkGapDhAdv P A).q_prim ≤ 2 * A.q_prim + 1 ∧
    epsSim * (epsSim / ((q_H : ℝ) + 1) - 1 / (l25519 : ℝ)) ≤ 2 * GapDH P P.isValidDhTriple P.pow8 (forkGapDhAdv P A) := by
  refine ⟨forkGapDhAdv_bounded P hA, le_rfl, le_rfl, ?_⟩
  let _ : MeasurableSpace Bytes := ⊤
  let _ : MeasurableSpace Bool := ⊤
  let q_H := xeddsaChalBudget A.q_ro A.q_verify A.q_prim_sigSign
  let ddhImpl : QueryImpl gapDhOracleSpec ProbComp := fun (X, Y, Z) => pure (P.isValidDhTriple X Y Z)
  let acc (u : Bytes) : ℝ≥0∞ :=
    Pr{let tr ← wrappedTrace P P.isValidDhTriple (P.x25519Base u) (C.edSign (clampedScalarZMod u)) A}[tr.accepted = true]
  let gapUV (u v : Bytes) : ProbComp Bool := do
    let Z ← simulateQ (primBaseImpl P + ddhImpl) ((forkGapDhAdv P A).run (P.x25519Base u) (P.x25519Base v))
    pure (P.pow8 Z == P.pow8 (P.x25519 u (P.x25519Base v)))
  let gapU (u : Bytes) : ProbComp Bool := sampleScalar32 >>= gapUV u
  let ELiftE : ℝ≥0∞ := ∫⁻ u, acc u ∂𝒟[sampleScalar32]
  have hELiftE_ne_top : ELiftE ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    ((lintegral_mono fun _ => prEvent_le_one _).trans_eq (by
      rw [lintegral_const, ← prEvent_true_eq_evalDist_apply_univ, OracleComp.prEvent_true_eq_one, one_mul]))
  have hSimE_le : 𝒟[gapSigEufCmaSimExp P C P.isValidDhTriple A] {true} ≤ ELiftE + ((q_H + 1 : ℕ) : ℝ≥0∞) *
      ENNReal.ofReal deltaWide := by
    rw [← prEvent_eq_evalDist_singleton]; unfold gapSigEufCmaSimExp; rw [prEvent_bind_eq_lintegral_of_discrete]
    calc ∫⁻ u, Pr{let ok ← gapSigEufCmaSimExpAt P P.isValidDhTriple u (C.edSign (clampedScalarZMod u)) A}[ok = true]
          ∂𝒟[sampleScalar32]
        ≤ ∫⁻ u, acc u + ((q_H + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal deltaWide ∂𝒟[sampleScalar32] :=
          lintegral_mono fun u => prEvent_gapSigEufCmaSimExpOnPk_le_wrappedTrace_add P P.isValidDhTriple _ _ hA
      _ = ELiftE + ((q_H + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal deltaWide := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, ← prEvent_true_eq_evalDist_apply_univ,
            OracleComp.prEvent_true_eq_one, mul_one]
  have hSim_le : (𝒟[gapSigEufCmaSimExp P C P.isValidDhTriple A] {true}).toReal ≤ ELiftE.toReal + xeddsaModLoss q_H := by
    have hdelta_nn : 0 ≤ deltaWide := div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (mul_pos (Nat.cast_pos.mpr l25519_pos) (pow_pos zero_lt_two 512)).le
    have hfin2 : ((q_H + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal deltaWide ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top (q_H + 1)) ENNReal.ofReal_ne_top
    have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hELiftE_ne_top, hfin2⟩) hSimE_le
    rw [ENNReal.toReal_add hELiftE_ne_top hfin2, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal hdelta_nn] at htr
    simpa [xeddsaModLoss, Nat.cast_add, Nat.cast_one] using htr
  have hper_u : ∀ᵐ u ∂𝒟[sampleScalar32],
      acc u * (acc u / ((q_H + 1 : ℕ) : ℝ≥0∞) - (l25519 : ℝ≥0∞)⁻¹) ≤ 2 * Pr{let ok ← gapU u}[ok = true] :=
    (OracleComp.evalDist_ae_mem_support sampleScalar32).mono fun u hu => by
      have hu_len : u.length = 32 := by unfold sampleScalar32 sampleBytes32 at hu; supp_solve [word256ToBytes]
      have hv := le_prEvent_bind_of_forall_le sampleScalar32 (OracleComp.prEvent_true_eq_one _) (gapUV u) (· = true) fun v => by
        dsimp only [gapUV]; rw [bind_pure_comp, prEvent_map]; exact forkGapDhAdv_pointwise_ennreal hWF C hA hu_len v
      have hm := mul_le_mul_of_nonneg_left hv (zero_le : (0 : ℝ≥0∞) ≤ 2)
      rwa [← mul_assoc, ENNReal.mul_inv_cancel (two_ne_zero : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top, one_mul] at hm
  have hENN_quad : ELiftE * (ELiftE / ((q_H + 1 : ℕ) : ℝ≥0∞) - (l25519 : ℝ≥0∞)⁻¹) ≤
      2 * 𝒟[gapDhExp P P.isValidDhTriple P.pow8 (forkGapDhAdv P A)] {true} :=
    (ENNReal.lintegral_mul_div_sub_le (μ := 𝒟[sampleScalar32]) Measurable.of_discrete.aemeasurable
      ((q_H + 1 : ℕ) : ℝ≥0∞) (l25519 : ℝ≥0∞)⁻¹ (Filter.Eventually.of_forall fun _ => prEvent_le_one _) hper_u).trans_eq (by
      rw [lintegral_const_mul (2 : ℝ≥0∞) Measurable.of_discrete,
        ← prEvent_bind_eq_lintegral_of_discrete sampleScalar32 gapU (· = true), prEvent_eq_evalDist_singleton]; rfl)
  set ELift : ℝ := ELiftE.toReal
  have hQ_pos : 0 < (q_H : ℝ) + 1 := by positivity
  have hELift_quad : ELift * (ELift / ((q_H : ℝ) + 1) - 1 / (l25519 : ℝ)) ≤
      2 * GapDH P P.isValidDhTriple P.pow8 (forkGapDhAdv P A) := by
    by_cases hneg : ELift / ((q_H : ℝ) + 1) - 1 / (l25519 : ℝ) ≤ 0
    · exact (mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg hneg).trans
        (mul_nonneg (by positivity) ENNReal.toReal_nonneg)
    · push Not at hneg
      have hL_pos : 0 < (l25519 : ℝ) := Nat.cast_pos.mpr l25519_pos
      have hofR : ENNReal.ofReal (ELift * (ELift / ((q_H : ℝ) + 1) - 1 / (l25519 : ℝ))) =
          ELiftE * (ELiftE / ((q_H + 1 : ℕ) : ℝ≥0∞) - (l25519 : ℝ≥0∞)⁻¹) := by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hELiftE_ne_top,
          ENNReal.ofReal_sub _ (div_nonneg zero_le_one hL_pos.le), ENNReal.ofReal_div_of_pos hQ_pos,
          ENNReal.ofReal_toReal hELiftE_ne_top,
          show ENNReal.ofReal ((q_H : ℝ) + 1) = ((q_H + 1 : ℕ) : ℝ≥0∞) by
            rw [← Nat.cast_one, ← Nat.cast_add, ENNReal.ofReal_natCast],
          one_div, ENNReal.ofReal_inv_of_pos hL_pos, ENNReal.ofReal_natCast]
      rw [← hofR] at hENN_quad
      have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (measure_ne_top _ _)) hENN_quad
      rwa [ENNReal.toReal_ofReal (mul_nonneg ENNReal.toReal_nonneg hneg.le), ENNReal.toReal_mul,
        ENNReal.toReal_ofNat] at htr
  exact quad_le_of_le_of_nonneg_rhs (le_max_left _ _) (max_le ENNReal.toReal_nonneg (by linarith)) hQ_pos
    (mul_nonneg (by positivity) ENNReal.toReal_nonneg) hELift_quad

/-- Quadratic forking-lemma bound reducing `GapSigEufCmaRo` to standalone `GapDH`. -/
theorem gapSigEufCmaRoBoundQuad_holds : GapSigEufCmaRoBoundQuad := fun P hWF ⟨C⟩ A hA => by
  obtain ⟨hB_bound, hB_ddh, hB_prim, hSimQuad⟩ := gapSigEufCmaSim_forking_quad P hWF C hA
  have hSim := gapSigEufCmaRo_le_sim P hWF C A hA
  refine ⟨forkGapDhAdv P A, hB_bound, hB_ddh, hB_prim, ?_⟩
  set q_H := xeddsaChalBudget A.q_ro A.q_verify A.q_prim_sigSign
  exact quad_le_of_le_of_nonneg_rhs (le_max_left _ _)
    (max_le (le_max_left _ _)
      ((by linarith : _ ≤ (𝒟[gapSigEufCmaSimExp P C P.isValidDhTriple A] {true}).toReal - xeddsaModLoss q_H).trans
        (le_max_right _ _)))
    (by positivity) (mul_nonneg (by positivity) ENNReal.toReal_nonneg) hSimQuad

/-- Closed-form square-root forking-lemma bound reducing `GapSigEufCmaRo` to standalone `GapDH`. -/
theorem gapSigEufCmaRoBound_holds : GapSigEufCmaRoBound :=
  gapSigEufCmaRoBound_of_quad gapSigEufCmaRoBoundQuad_holds

end MainReduction

end Computational.Proofs.SignalPqxdh.XeddsaRom.ForkingReduction

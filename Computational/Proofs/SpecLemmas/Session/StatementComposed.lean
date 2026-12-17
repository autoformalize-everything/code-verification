/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.FsSpkIoFacts -- proof-setup: allow-public-import
public import Computational.Proofs.LegacySpec.Session.StatementComposed
public import Computational.Proofs.LegacySpec.Pqxdh.Security.HeadlineDelta
public import LibsignalBinary.Specifications.LibsignalE2E.PqxdhModelLink
import Computational.Proofs.ReductionDsl.SizeBudgetBridge
import Computational.Proofs.ReductionDsl.GRedBoundedOfBounds
import ProofLib.Solvers

public section

set_option autoImplicit false

/-!
# Composed PQXDH and Double-Ratchet V1 mirror helpers and budget monotonicity

**Checked by Lean.**

Defines transcript-mirror helpers for the composed PQXDH + Double-Ratchet V1 experiment and proves
monotonicity of ratchet, FS-AEAD, SPK, and session-mixture bounds in query and epoch budgets.
Covers composed-model deviations `DEV-C5`, `DEV-C8`–`DEV-C14`, and inherited deviations.
-/

open OracleComp OracleSpec MeasureTheory ENNReal

namespace CryptoVerification.E2E

open CryptoGames CryptoGames.LibsignalSM Ratchet LibsignalInst LibsignalSession
  HMAC HKDF CBC LibsignalAead SM SM.Construction CKA AEADScheme MACScheme WireAEAD FSAEAD
  CryptoGames.Ratchet.LibsignalSim CryptoGames.FSAEAD.Thm5
  CryptoVerification.LibsignalProtoCodec CryptoVerification.LibsignalSession
  CryptoVerification.LibsignalSpqrV1

@[expose] def bytesWord (bs : List UInt8) : BitVec 256 := bytesToKey32 (ofU8 bs)

@[expose] def keySOf (dk : SignalPqxdh.DRKey) (aliceCoins : BitVec 256) : SampledSessionKey :=
  ((bytesWord dk.rootKey, bytesWord dk.chainKey), aliceCoins, bytesWord dk.pqrKey)

abbrev sessionSchemeSpkWithSpqr {PQ PQC : Type} [Inhabited PQ] (P : Params PQ PQC) (ℓ : ℕ)
    (s : BitVec 256) : SMSchemeR SampledSessionKey (GhostState PQ) (Plain ℓ) PQC (BitVec 256) Bytes :=
  sessionSchemeFixedSpk P ℓ s

abbrev smSpecWithSpqr (ℓ : ℕ) (PQC : Type) := SM.spec (GhostState Bytes) (Plain ℓ) PQC Bytes

/-- Promoted Double-Ratchet instance state in the composed driver (`gs = none` marks the externally
forwarded instance). -/
structure DrvInst (S : SignalPqxdh.Setup) (ℓ : ℕ) where
  sid : SignalPqxdh.SessionId S
  hdr : SignalPqxdh.HandshakeHdr
  idA : IdentityKey
  idB : IdentityKey
  spkCoins : BitVec 256
  gs : Option (SM.GameState (GhostState Bytes) (Plain ℓ) Bytes)

/-- Transcript-derived driver mirror of `KeyInd` answers and promoted Double-Ratchet instances. -/
structure DrvState (S : SignalPqxdh.Setup) (ℓ : ℕ) where
  insts : List (DrvInst S ℓ) := []
  prins : List (Fin S.N_id × SignalPqxdh.Bytes) := []
  bundles : List ((Fin S.N_id × Fin S.N_recv) × SignalPqxdh.Bytes) := []
  sends : List (SignalPqxdh.SessionId S × SignalPqxdh.PreKeyBundleInput ×
    SignalPqxdh.HandshakeHdr) := []

@[expose] def drvMirror {S : SignalPqxdh.Setup} {ℓ : ℕ} (ds : DrvState S ℓ) :
    SignalPqxdh.KeyIndQuery S → SignalPqxdh.KeyIndResponse → DrvState S ℓ
  | .initPrin u, .initPrinResp ikAPk _ => { ds with prins := (u, ikAPk) :: ds.prins }
  | .genSPK u j, .bundleResp bnd => { ds with bundles := ((u, j), bnd.spkB) :: ds.bundles }
  | .initiateOPK u i bnd, .hdrResp hdr => { ds with sends := (.sendOPK u i, bnd, hdr) :: ds.sends }
  | .initiateNoOPK u i bnd, .hdrResp hdr =>
    { ds with sends := (.sendNoOPK u i, bnd, hdr) :: ds.sends }
  | _, _ => ds

/-- Composed end-of-game freshness predicate matching `KeyInd`'s `allTestedClean`. -/
@[expose] def composedClean {S : SignalPqxdh.Setup} (P : SignalPqxdh.Primitives)
    (st : SignalPqxdh.KeyIndState S) : Bool :=
  st.sessions.all (fun s =>
      !s.tested ||
        SignalPqxdh.isKeyIndInitStillFresh P true st.principals st.spkBundles st.respSessions s) &&
    st.respSessions.all (fun r =>
      !r.tested ||
        SignalPqxdh.isKeyIndRespStillFresh P true st.principals st.spkBundles st.sessions r)

namespace Prefix
end Prefix

end CryptoVerification.E2E

namespace Computational.Proofs.SpecLemmas.Session.StatementComposed

open _root_.CryptoGames CryptoGames.LibsignalSM Ratchet LibsignalInst LibsignalSession
  HMAC HKDF CBC LibsignalAead SM SM.Construction CKA AEADScheme MACScheme WireAEAD FSAEAD
  CryptoGames.Ratchet.LibsignalSim CryptoGames.FSAEAD.Thm5
  CryptoVerification.LibsignalProtoCodec CryptoVerification.LibsignalSession
  CryptoVerification.E2E Computational.Proofs.ReductionDsl

/-! ## Admissible leak-guess set -/

theorem admissibleLastLeakGuesses_mono (Δ : ℕ) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    admissibleLastLeakGuesses Δ t₁ ⊆ admissibleLastLeakGuesses Δ t₂ := by
  intro x hx
  simp only [admissibleLastLeakGuesses, Finset.mem_insert, Finset.mem_image,
    Finset.mem_range] at hx ⊢
  rcases hx with rfl | ⟨k, hk, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨k, by omega, rfl⟩

/-! ## Ratchet and FS-AEAD cost and size budgets -/

theorem ratchetCostBudget_mono {q₁ q₂ qep₁ qep₂ : ℕ} (hq : q₁ ≤ q₂) (hqep : qep₁ ≤ qep₂) :
    ratchetCostBudget q₁ qep₁ ≤ ratchetCostBudget q₂ qep₂ := by
  have := SizeBudgetBridge.bits_mono hqep
  unfold ratchetCostBudget; refine Nat.mul_le_mul ?_ ?_ <;> bound_solve

theorem ratchetCostBudget_mono_qep {q qep₁ qep₂ : ℕ} (hqep : qep₁ ≤ qep₂) :
    ratchetCostBudget q qep₁ ≤ ratchetCostBudget q qep₂ :=
  ratchetCostBudget_mono le_rfl hqep

theorem two_pow_24_mul_le_ratchetCostBudget (q qep : ℕ) :
    2 ^ 24 * (q + 1) ≤ ratchetCostBudget q qep := by
  have := SizeBudgetBridge.bits_pos qep
  have : q + 1 ≤ (q + 1) ^ 2 := Nat.le_self_pow (by decide) _
  unfold ratchetCostBudget; rw [Nat.mul_right_comm]
  refine Nat.mul_le_mul ?_ ?_ <;> bound_solve [maxForwardJumps]

theorem q_add_eleven_le_ratchetCostBudget (q qep : ℕ) :
    q + 11 ≤ ratchetCostBudget q qep := by
  have := two_pow_24_mul_le_ratchetCostBudget q qep; bound_solve

theorem ratchetCostBudget_pos (q qep : ℕ) :
    0 < ratchetCostBudget q qep := by
  have := two_pow_24_mul_le_ratchetCostBudget q qep; bound_solve

theorem ratchetFsAdapterBudget_mono {qR₁ qR₂ qep₁ qep₂ : ℕ}
    (hqR : qR₁ ≤ qR₂) (hqep : qep₁ ≤ qep₂) :
    ratchetFsAdapterBudget qR₁ qep₁ ≤ ratchetFsAdapterBudget qR₂ qep₂ := by
  have := SizeBudgetBridge.bits_mono hqep
  unfold ratchetFsAdapterBudget
  refine Nat.add_le_add (Nat.add_le_add ?_ ?_) (Nat.mul_le_mul ?_ ?_) <;> bound_solve

theorem fsRatchetCostBudget_mono {q₁ q₂ qep₁ qep₂ : ℕ}
    (hq : q₁ ≤ q₂) (hqep : qep₁ ≤ qep₂) :
    fsRatchetCostBudget q₁ qep₁ ≤ fsRatchetCostBudget q₂ qep₂ := by
  have := SizeBudgetBridge.bits_mono hqep
  unfold fsRatchetCostBudget
  refine min_le_min (ratchetCostBudget_mono hq hqep)
    (Nat.add_le_add ?_ (Nat.mul_le_mul ?_ ?_)) <;> bound_solve

theorem fsRatchetCostBudget_le_ratchetCostBudget (q qep : ℕ) :
    fsRatchetCostBudget q qep ≤ ratchetCostBudget q qep :=
  min_le_left _ _

theorem reductionSizeBudget_add_bits_mono {B₁ B₂ : ℕ} (hB : B₁ ≤ B₂) :
    ReductionDsl.reductionSizeBudget + 2 ^ 12 * ReductionDsl.bits B₁ ≤
      ReductionDsl.reductionSizeBudget + 2 ^ 12 * ReductionDsl.bits B₂ := by
  have := SizeBudgetBridge.bits_mono hB; bound_solve

/-! ## `GRedBounded` and `GTwoStageBounded` monotonicity -/

theorem gRedBounded_mono_budget {S : ReductionDsl.Sig}
    {O : ReductionDsl.Ops S} {ι κ : Type}
    {T : OracleSpec ι} {I : ReductionDsl.Iface S T} {G : OracleSpec κ}
    {C : ReductionDsl.GameCodec S G} {rIn aIn aOut out : ReductionDsl.Ty S}
    {R : ReductionDsl.CostedReduction O I G C rIn aIn aOut out}
    {wTag : I.Tag → ℕ} {wSamp : I.smp.Samp → ℕ}
    {q qOut B₁ B₂ : ℕ} (hB : B₁ ≤ B₂) (hIo : ReductionDsl.IoHonest O I C)
    (h : GRedBounded R wTag wSamp q qOut B₁) :
    GRedBounded R wTag wSamp q qOut B₂ := by
  rcases h with ⟨hCost, hSize, hQ, hO, hS, hSig, hNoTbl, -, hRun⟩
  exact ⟨le_trans hCost hB, le_trans hSize (reductionSizeBudget_add_bits_mono hB),
    hQ, hO, hS, hSig, hNoTbl, fun B => R.time_le_timeBudget_of_ioHonest hIo (le_trans hCost hB) _,
    fun B hOut A hAq hFit x hx => (hRun B hOut A hAq hFit x hx).mono (by bound_solve)⟩

theorem gTwoStageBounded_mono_budget {S : ReductionDsl.Sig}
    {O : ReductionDsl.Ops S} {ι κ : Type}
    {T : OracleSpec ι} {I : ReductionDsl.Iface S T} {G : OracleSpec κ}
    {C : ReductionDsl.GameCodec S G} {rIn aIn aOut ch rIn2 out : ReductionDsl.Ty S}
    {R : ReductionDsl.TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out}
    {wTag : I.Tag → ℕ} {wSamp : I.smp.Samp → ℕ}
    {q qOut B₁ B₂ : ℕ} (hB : B₁ ≤ B₂) (hIo : ReductionDsl.IoHonest O I C)
    (h : GTwoStageBounded R wTag wSamp q qOut B₁) :
    GTwoStageBounded R wTag wSamp q qOut B₂ := by
  rcases h with ⟨hCost, hSize, hQ, hO, hS, hSig, hNoTbl, -, hRun⟩
  exact ⟨le_trans hCost hB, le_trans hSize (reductionSizeBudget_add_bits_mono hB),
    hQ, hO, hS, hSig, hNoTbl, fun B => R.time_le_timeBudget_of_ioHonest hIo (le_trans hCost hB) _,
    fun B hOut A hFit x hx dflt => (hRun B hOut A hFit x hx dflt).mono (by bound_solve)⟩

theorem fsCostedBounds_mono_qep {Pt : Type} [DecidableEq Pt]
    {C : Crypto} {codec : SignalMessageProtoCodec} {ℓ : ℕ}
    {encT : Pt → PublicKey} {idOf : Party → IdentityKey}
    {qR qep₁ qep₂ : ℕ} (hqep : qep₁ ≤ qep₂)
    {R : FsCostedReds C codec ℓ encT idOf}
    (h : fsCostedBounds qR qep₁ R) :
    fsCostedBounds qR qep₂ R := by
  have hAdapt := ratchetFsAdapterBudget_mono (qR₁ := qR) le_rfl hqep
  have hHyb := fsRatchetCostBudget_mono (q₁ := qR) le_rfl hqep
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  exact ⟨gRedBounded_mono_budget hAdapt (ReductionDsl.fsPub_ioHonest ℓ Pt C encT) h1,
    fun j hj => gTwoStageBounded_mono_budget hHyb (ReductionDsl.fsPrg_ioHonest ℓ Pt C encT) (h2 j hj),
    fun la => gTwoStageBounded_mono_budget hHyb (ReductionDsl.fsMulti_ioHonest ℓ Pt C encT) (h3 la),
    fun j hj => gRedBounded_mono_budget hAdapt (ReductionDsl.fsSlot_ioHonest ℓ Pt C encT) (h4 j hj),
    gRedBounded_mono_budget hAdapt (ReductionDsl.fsLSalt_ioHonest ℓ Pt C encT) h5,
    fun j hj => gRedBounded_mono_budget hAdapt (ReductionDsl.fsSlot_ioHonest ℓ Pt C encT) (h6 j hj),
    gRedBounded_mono_budget hAdapt (ReductionDsl.fsLWire_ioHonest ℓ Pt C encT) h7,
    fun j hj => gTwoStageBounded_mono_budget hHyb (ReductionDsl.fsPrg_ioHonest ℓ Pt C encT) (h8 j hj),
    fun la => gTwoStageBounded_mono_budget hHyb (ReductionDsl.fsMulti_ioHonest ℓ Pt C encT) (h9 la)⟩

/-! ## Two-tier SPK budgets -/

theorem spkLeakRedUBudget_le_ratchetCostBudget (q qep : ℕ) :
    spkLeakRedUBudget q ≤ ratchetCostBudget q qep := by
  have := two_pow_24_mul_le_ratchetCostBudget q qep
  bound_solve [spkLeakRedUBudget]

theorem spkTier1Budget_mono {q₁ q₂ qep₁ qep₂ : ℕ} (hq : q₁ ≤ q₂) (hqep : qep₁ ≤ qep₂) :
    spkTier1Budget q₁ qep₁ ≤ spkTier1Budget q₂ qep₂ := by
  have := SizeBudgetBridge.bits_mono hqep
  unfold spkTier1Budget
  refine Nat.add_le_add (Nat.add_le_add ?_ ?_) (Nat.mul_le_mul ?_ ?_) <;> bound_solve

theorem spkTier2Budget_mono {q₁ q₂ qep₁ qep₂ ℓ₁ ℓ₂ : ℕ}
    (hq : q₁ ≤ q₂) (hqep : qep₁ ≤ qep₂) (hℓ : ℓ₁ ≤ ℓ₂) :
    spkTier2Budget q₁ qep₁ ℓ₁ ≤ spkTier2Budget q₂ qep₂ ℓ₂ := by
  have := SizeBudgetBridge.bits_mono (by omega : q₁ + 1 ≤ q₂ + 1)
  have := SizeBudgetBridge.bits_mono hqep
  unfold spkTier2Budget; refine Nat.mul_le_mul ?_ ?_ <;> bound_solve

theorem spkHopBudget_mono {q₁ q₂ qep₁ qep₂ ℓ₁ ℓ₂ : ℕ}
    (hq : q₁ ≤ q₂) (hqep : qep₁ ≤ qep₂) (hℓ : ℓ₁ ≤ ℓ₂) :
    spkHopBudget q₁ qep₁ ℓ₁ ≤ spkHopBudget q₂ qep₂ ℓ₂ :=
  min_le_min (spkTier1Budget_mono hq hqep) (spkTier2Budget_mono hq hqep hℓ)

theorem spkHopBudget_mono_qep {q qep₁ qep₂ ℓ : ℕ} (hqep : qep₁ ≤ qep₂) :
    spkHopBudget q qep₁ ℓ ≤ spkHopBudget q qep₂ ℓ :=
  spkHopBudget_mono le_rfl hqep le_rfl

theorem spkHopBudget_le_spkTier1Budget (q qep ℓ : ℕ) :
    spkHopBudget q qep ℓ ≤ spkTier1Budget q qep :=
  min_le_left _ _

theorem spkTier1Budget_le_ratchetCostBudget (q qep : ℕ) :
    spkTier1Budget q qep ≤ ratchetCostBudget q qep := by
  have hsq : q + 1 ≤ (q + 1) ^ 2 := Nat.le_self_pow (by decide) _
  have hb : 2 ^ 8 * (q + 1) * ReductionDsl.bits qep ≤
      2 ^ 12 * (q + 1) ^ 2 * ReductionDsl.bits qep := by bound_solve
  have hmfj : maxForwardJumps = 25000 := rfl
  unfold spkTier1Budget ratchetCostBudget; nlinarith

theorem spkHopBudget_le_ratchetCostBudget (q qep ℓ : ℕ) :
    spkHopBudget q qep ℓ ≤ ratchetCostBudget q qep :=
  le_trans (spkHopBudget_le_spkTier1Budget q qep ℓ) (spkTier1Budget_le_ratchetCostBudget q qep)

theorem spkCostedBounds_mono_qep {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ℓ : ℕ} {C : Crypto} {K : CryptoVerification.LibsignalSpqrV1.MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {q qep₁ qep₂ : ℕ} (hqep : qep₁ ≤ qep₂)
    {R : SpkCostedReds Pt ℓ C K Dh encPt encT decT lam}
    (h : spkCostedBounds q qep₁ R) :
    spkCostedBounds q qep₂ R := by
  have hB := spkHopBudget_mono_qep (q := q) (ℓ := ℓ) hqep
  have hX := ReductionDsl.spkExtract_ioHonest ℓ Pt C K Dh encPt encT decT lam
  have hC := ReductionDsl.spkCoin_ioHonest ℓ Pt C K Dh encPt encT decT lam
  rcases h with ⟨h1, h2, h3, h4⟩
  exact ⟨gRedBounded_mono_budget hB hX h1, h2,
    fun k hk => gRedBounded_mono_budget hB hC (h3 k hk),
    fun k hk => gRedBounded_mono_budget hB hX (h4 k hk)⟩

/-! ## Session mixture bound monotonicity -/

theorem spuriousStepTerm_mono {Pt : Type}
    (F : ShaState → List (BitVec 8) → ShaState)
    (encPt : Pt → List (BitVec 8)) (Dh : DHFun (BitVec 256) Pt)
    {q₁ q₂ qep₁ qep₂ : ℕ} (hq : q₁ ≤ q₂) (hqep : qep₁ ≤ qep₂) :
    spuriousStepTerm F encPt Dh q₁ qep₁ ≤ spuriousStepTerm F encPt Dh q₂ qep₂ := by
  unfold spuriousStepTerm; gcongr

theorem spuriousStepTerm_mono_qep {Pt : Type}
    (F : ShaState → List (BitVec 8) → ShaState)
    (encPt : Pt → List (BitVec 8)) (Dh : DHFun (BitVec 256) Pt) (q : ℕ)
    {qep₁ qep₂ : ℕ} (hqep : qep₁ ≤ qep₂) :
    spuriousStepTerm F encPt Dh q qep₁ ≤ spuriousStepTerm F encPt Dh q qep₂ :=
  spuriousStepTerm_mono F encPt Dh le_rfl hqep

theorem refineConst_mono_qep {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (Z : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (q : ℕ) (δ : ℝ≥0∞)
    {qep₁ qep₂ : ℕ} (hqep : qep₁ ≤ qep₂) :
    refineConst Z Dh encPt q qep₁ δ ≤ refineConst Z Dh encPt q qep₂ δ := by
  unfold refineConst
  have := spuriousStepTerm_mono_qep Z.F encPt Dh q hqep
  have : (qep₁ : ℝ≥0∞) ≤ (qep₂ : ℝ≥0∞) := Nat.cast_le.mpr hqep
  gcongr

private theorem sum_guess_mono {Δ a b : ℕ} (h : a ≤ b) {f g : Option ℕ → ℝ≥0∞}
    (hfg : ∀ tL, f tL ≤ g tL) :
    ∑ tL ∈ admissibleLastLeakGuesses Δ a, f tL ≤
      ∑ tL ∈ admissibleLastLeakGuesses Δ b, g tL :=
  le_trans (Finset.sum_le_sum fun tL _ => hfg tL)
    (Finset.sum_le_sum_of_subset (admissibleLastLeakGuesses_mono Δ h))

/-- `hiddenSaltMixtureBound` (with unclamped `B_{cka,prng,fs}_u` and hoisted `macForgeryTerm`)
is monotone in `qep`. -/
theorem hiddenSaltMixtureBound_mono_qep {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {α : Type} (Z : Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) {qep₁ qep₂ : ℕ} (hqep : qep₁ ≤ qep₂)
    (q : ℕ) (δ : ℝ≥0∞) (oa : ProbComp α) (ida idb : α → IdentityKey)
    (R : ∀ o, SessionCostedReductions Pt ℓ Z K (ida o) (idb o) Dh encPt encT decT lam)
    (A : α → SM.Adversary (GhostState Bytes) (CBC.Plain ℓ) (BitVec 512) Bytes) :
    hiddenSaltMixtureBound Z K ℓ Dh encPt encT decT lam qep₁ q δ oa ida idb R A ≤
      hiddenSaltMixtureBound Z K ℓ Dh encPt encT decT lam qep₂ q δ oa ida idb R A :=
  letI : MeasurableSpace α := ⊤
  by
    unfold hiddenSaltMixtureBound; dsimp only
    have hsp := spuriousStepTerm_mono_qep Z.F encPt Dh q hqep
    have hqcast : (qep₁ : ℝ≥0∞) ≤ (qep₂ : ℝ≥0∞) := Nat.cast_le.mpr hqep
    refine add_le_add (add_le_add (add_le_add (add_le_add
      (Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right (by omega)))
      (Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right (by omega))))
      (sum_guess_mono (by omega) fun _ => Finset.sum_le_sum fun _ _ =>
        add_le_add (add_le_add le_rfl
          (Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right (by omega)))) le_rfl))
      hsp) (by gcongr)

/-- `fig8MixShortAuthV1` (with hoisted `8 * macForgeryTerm Z q` per `tL` bucket) is monotone
in `qep`. -/
theorem fig8MixShortAuthV1_mono_qep {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {α : Type} (Z : Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) {qep₁ qep₂ : ℕ} (hqep : qep₁ ≤ qep₂)
    (q : ℕ) (oa : ProbComp α) (ida idb : α → IdentityKey)
    (R : ∀ o, SessionCostedReductions Pt ℓ Z K (ida o) (idb o) Dh encPt encT decT lam)
    (A : α → SM.Adversary (GhostState Bytes) (CBC.Plain ℓ) (BitVec 512) Bytes) :
    fig8MixShortAuthV1 Z K ℓ Dh encPt encT decT lam qep₁ q oa ida idb R A ≤
      fig8MixShortAuthV1 Z K ℓ Dh encPt encT decT lam qep₂ q oa ida idb R A := by
  unfold fig8MixShortAuthV1; dsimp only
  exact mul_le_mul_of_nonneg_left
    (sum_guess_mono (by omega) fun _ => add_le_add
      (add_le_add le_rfl (Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right (by omega))))
      le_rfl) zero_le

theorem fig8MixShortPrivV1_mono_qep {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {α : Type} (Z : Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) {qep₁ qep₂ : ℕ} (hqep : qep₁ ≤ qep₂)
    (q : ℕ) (oa : ProbComp α) (ida idb : α → IdentityKey)
    (R : ∀ o, SessionCostedReductions Pt ℓ Z K (ida o) (idb o) Dh encPt encT decT lam)
    (A : α → SM.Adversary (GhostState Bytes) (CBC.Plain ℓ) (BitVec 512) Bytes) :
    fig8MixShortPrivV1 Z K ℓ Dh encPt encT decT lam qep₁ q oa ida idb R A ≤
      fig8MixShortPrivV1 Z K ℓ Dh encPt encT decT lam qep₂ q oa ida idb R A := by
  unfold fig8MixShortPrivV1
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))) zero_le

theorem uniformStartMixtureBound_mono_qep
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {α : Type} (Z : Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) {qep₁ qep₂ : ℕ} (hqep : qep₁ ≤ qep₂)
    (q : ℕ) (δ : ℝ≥0∞) (oa : ProbComp α) (ida idb : α → IdentityKey)
    (R : ∀ o, SessionCostedReductions Pt ℓ Z K (ida o) (idb o) Dh encPt encT decT lam)
    (A : α → SM.Adversary (GhostState Bytes) (CBC.Plain ℓ) (BitVec 512) Bytes) :
    uniformStartMixtureBound Z K ℓ Dh encPt encT decT lam qep₁ q δ oa ida idb R A ≤
      uniformStartMixtureBound Z K ℓ Dh encPt encT decT lam qep₂ q δ oa ida idb R A := by
  unfold uniformStartMixtureBound
  have := fig8MixShortAuthV1_mono_qep Z K ℓ Dh encPt encT decT lam hqep q oa ida idb R
    (fun o => RefuseB0.refuseCorrB0 (A o))
  have := fig8MixShortPrivV1_mono_qep Z K ℓ Dh encPt encT decT lam hqep q oa ida idb R
    (fun o => RefuseB0.refuseCorrB0 (A o))
  have := refineConst_mono_qep Z Dh encPt q δ hqep
  have := hiddenSaltMixtureBound_mono_qep Z K ℓ Dh encPt encT decT lam hqep q δ oa ida idb R
    (fun o => RefuseB0.refuseCorrB0 (A o))
  gcongr

end Computational.Proofs.SpecLemmas.Session.StatementComposed

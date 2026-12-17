/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.AbstractBoundCollapse  -- proof-setup: allow-public-import SessMapsPurePreds/SessLeafPreds/sessionAdvantageMixAvgGMW appear in public bridge signatures
public import Computational.Proofs.WordRAM.Session.LinkSlices  -- proof-setup: allow-public-import SessionRAMLinkWAbs/SessionLinkHolesAbs/compileSessionFamily/slotQueryFit appear in public bridge theorems
public import Computational.Proofs.IntermediateSpecs.LegacyHeadlines.Session
import Computational.Proofs.SpecLemmas.Session.HonestCoinsKemFailBound
import Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.Composition.HeadlineSessionMix
import Computational.Proofs.WordRAM.Session.DslMaps

/-!
# Bridge from `SessionRAMLinkWAbs` to Abstract Word-RAM Session Security (`HeadlineAbstract`)

**Not trusted.** Proves the Lemma 2 bridge (`sessionSecureAbstractAt_of_family`,
`sessionSecureAbstract_of_ramLink`) deriving `SessionSecureAbstractAt` / `SessionSecureAbstract`
via `eqOnAnsAt` leaf injection, query-guarded multi-wire slot transfer, and unconditional
`RAMWidthOK` / `AllGameQueriesFit` projections.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open scoped ENNReal
open PRGScheme (PRGAdversary)
open CryptoGames (MACScheme PRFPRNG WireAEAD)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (Adversary DHFun advantage dhScheme)
open CryptoGames.LibsignalAead (SerializedIdentityKeys)
open CryptoGames.LibsignalSession (Crypto GhostState IdentityKey PublicKey)
open CryptoGames.Ratchet (expandPRG extractPRF rootPRNG)
open CryptoGames.Ratchet.LibsignalInst (Salt32 X25519RealizesDh dummyKey lChainPRG
  lMultiWireRedOfIds lSaltPRF32 lWire prependIdsSlot)
open CryptoGames.Ratchet.LibsignalSim (rootKdfAsPrg)
open CryptoGames.SM (MakesAtMostQueries)
open CryptoVerification.E2E (Bytes DhKerUniform Encaps1Total FsMaps SMHonestSendCoins SessAdv
  SessionMaps configRefuseEarlyBobCorr paramsIdsWithSpqr prefixAdvAvg sessionKemFailProb
  sessionSchemeFixedSpk spkSwapHybridCount v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.RefuseB0 (refuseCorrB0)
open CryptoVerification.E2E.Abstract (CkaGA MultiSlotWireGA PtPrfGA PrngGA SaltPrfGA SessAdvA
  SessGA SessInSecValues SessOracleAdvRAMWithin SessPrgAdvRAMWithin SessPrimBundle
  SessionGroupAndKemOK SessionSecureAbstract SessionSecureAbstractAt ckaAnsBudget
  evalSessInSecs fsQA multiSlotWireAnsBudget prngAnsBudget ptPrfAnsBudget saltPrfAnsBudget
  sessGameAnsBudget sessionAbstractBound sessionAdviceBudget sessionAnsSlack
  sessionDescH sessionGameAnsBound sessionIOBound sessionPrimCap sessionStepTimeMax sessionTimeH)
open CryptoVerification.E2E.RAM (SessPrimArgs SessionRAMFamily SlotG sessionRAMTimeMax
  sessionWireMin)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSession (FsAdv)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins)
open MainSecurity (AllGameQueriesFit BitCodec Fits GameAdvRAMWithinAt LawfulBitCodec
  OracleRangeCodec RAMWidthOK RAMWordWindow ShortAnsAt eqOnAnsAt restrictAnsAt specAnsAt)
open Computational.Proofs.SpecLemmas.Session.HonestCoinsKemFailBound
  (boolBias_session_le_trackHalted_add_two_mul_q_mul_delta)
open Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge
  (boolBias_session_le_trackHalted_add_two_mul_sessionKemFailProb)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (cka_shortAnsAt_all encode_bitvec_len
  encode_identityKey_len encode_option_none_len encode_prod_len multiSlotWireChallImpl
  multiSlotWireChallImpl_ans_len_le_dec multiSlotWireChallImpl_ans_len_le_enc
  multiWireBranch_lMultiWireRedOfIds_eq_chall multiWireOtcca_shortAnsAt prng_shortAnsAt_all
  ptPrf_shortAnsAt_all saltPrf_shortAnsAt_all)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries)
open Computational.Proofs.WordRAM.Compile.ReSampDist (CoinUnif sim_coin)
open Computational.Proofs.WordRAM.Form1.Composition.HeadlineSessionMix
  (boolBias_gameRTrackHalted_session_mixAvg_mw_dsl_le)
open Computational.Proofs.WordRAM.Session.AbstractBoundCollapse (SessLeafPreds SessLeafPredsBounded
  SessMapsPurePreds SessScalarVals fig8MixShortAuthV1GMW fig8MixShortPrivV1GMW
  fsAeadAuthMixtureCompBoundGMW fsAeadMixtureBoundGMW hiddenSaltMixAvgCore hiddenSaltMixAvgGMW
  ramTime_mono ramWidthOK_mono sessionAdvantageMixAvgCore sessionAdvantageMixAvgGMW
  sessionAdvantageMixAvgGMW_toMaps_pure_le sessionBoundScalar)
open Computational.Proofs.WordRAM.Session.DslMaps (dslMaps)
open Computational.Proofs.WordRAM.Session.LinkSlices (ImplWFitOn SessionRAMLinkWAbs
  advEqW_of_allGameQueries sessSendMaxSlot slotQueryFit)
open Computational.Proofs.WordRAM.Session.MapsCongr (AdvEq AdvEqW Classes FsAgreeW FsCongrW FsPres
  SessAgreeW SessCongrW SessPres WFits advCoin ckaAdvantage_congr_advEq
  ckaAdvantage_prefixAdvAvg_congr_advEq prfAdvantage_congr_advEq prfAdvantage_prefixPrfAvg_congr_advEq
  prgAdvantage_congr_prgEq prgAdvantage_prefixPrgAvg_congr_prgEq prngAdvantage_congr_advEq
  prngAdvantage_prefixAdvAvg_congr_advEq)

namespace Computational.Proofs.WordRAM.Session.AbstractBridge

/-! ## 1. Conversion between `Abstract.SessInSecValues` and `SessScalarVals` -/

/-- View `Abstract.SessInSecValues` as `AbstractBoundCollapse.SessScalarVals`. -/
@[expose] def toScalarVals (E : SessInSecValues) : SessScalarVals :=
  ⟨E.cka, E.prng, E.chainPrg, E.saltPrf, E.multiWireOtcca, E.rootPrg, E.extractPrf, E.expandPrg⟩

/-- `sessionBoundScalar` over `toScalarVals E` is definitionally `sessionAbstractBound`. -/
theorem sessionBoundScalar_eq_sessionAbstractBound {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (qep q : ℕ) (δ : ℝ≥0∞) (E : SessInSecValues) :
    sessionBoundScalar C Dh encPt qep q δ (toScalarVals E) =
      sessionAbstractBound C Dh encPt qep q δ E := rfl

/-! ## 2. `eqOnAnsAt` + `AdvEq` / `=ᵈ` leaf predicates and unconditional `iSup` upper bounds -/

private def restrictImplStateT {ι σ : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (ansBudget : spec.Domain → ℕ) (impl : QueryImpl spec (StateT σ ProbComp))
    (hFit : ∀ q s x, x ∈ support ((impl q).run s) → ShortAnsAt spec ansBudget q x.1) :
    QueryImpl (specAnsAt spec ansBudget) (StateT σ ProbComp) :=
  fun q s => (fun x => (⟨x.1.1, hFit q s x.1 x.2⟩, x.1.2)) <$> MonadAttach.attach ((impl q).run s)

private theorem simulateQ_stateT_factor_restrictAnsAt {ι σ α : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (ansBudget : spec.Domain → ℕ) (impl : QueryImpl spec (StateT σ ProbComp))
    (hFit : ∀ q s x, x ∈ support ((impl q).run s) → ShortAnsAt spec ansBudget q x.1)
    (oa : OracleComp (unifSpec + spec) α) (s : σ) :
    (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + impl)
        oa).run s =
      (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) +
          restrictImplStateT ansBudget impl hFit)
        (simulateQ (restrictAnsAt (spec := spec) ansBudget) oa)).run s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure _ => simp
  | query_bind q mx ih =>
    rcases q with u | t
    · simp [restrictAnsAt, StateT.run_monadLift]; exact bind_congr fun r => ih r s
    · simp [restrictAnsAt]; dsimp only [StateT.run, restrictImplStateT]
      rw [bind_map_left]; conv_lhs => rw [← WeaklyLawfulMonadAttach.map_attach (x := impl t s)]
      rw [bind_map_left]
      exact bind_congr fun x => by simpa [StateT.run, restrictImplStateT] using ih x.1.1 x.1.2

private theorem run'_eq_of_shortAns {ι σ α : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (ansBudget : spec.Domain → ℕ) (impl : QueryImpl spec (StateT σ ProbComp))
    (hFit : ∀ q s x, x ∈ support ((impl q).run s) → ShortAnsAt spec ansBudget q x.1)
    {oa₁ oa₂ : OracleComp (unifSpec + spec) α}
    (hEq : eqOnAnsAt (spec := spec) ansBudget oa₁ oa₂) (s₀ : σ) :
    (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + impl)
        oa₁).run' s₀ =
      (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + impl)
        oa₂).run' s₀ := by
  simp only [StateT.run'_eq]
  rw [simulateQ_stateT_factor_restrictAnsAt ansBudget impl hFit oa₁ s₀,
    simulateQ_stateT_factor_restrictAnsAt ansBudget impl hFit oa₂ s₀,
    show simulateQ (restrictAnsAt (spec := spec) ansBudget) oa₁ = _ from hEq]

/-- Distributional congruence of `multiWireOtccaAdvantage` from branchwise `=ᵈ`. -/
theorem multiWireOtccaAdvantage_congr_branch {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey)
    {B₁ B₂ : OracleComp (unifSpec + MultiSlotWireGA Pt ℓ) Bool}
    (hBranch : ∀ b,
      (lWire C protoSignalCodec ℓ).multiWireBranch b
          (lMultiWireRedOfIds C protoSignalCodec ℓ encT B₁) =ᵈ
        (lWire C protoSignalCodec ℓ).multiWireBranch b
          (lMultiWireRedOfIds C protoSignalCodec ℓ encT B₂)) :
    (lWire C protoSignalCodec ℓ).multiWireOtccaAdvantage
        (lMultiWireRedOfIds C protoSignalCodec ℓ encT B₁) =
      (lWire C protoSignalCodec ℓ).multiWireOtccaAdvantage
        (lMultiWireRedOfIds C protoSignalCodec ℓ encT B₂) := by
  unfold WireAEAD.multiWireOtccaAdvantage WireAEAD.multiWireOtccaGame; congr 1
  exact (EvalDistEq.rfl.bind fun b => (hBranch b).bind fun _ => EvalDistEq.rfl).evalDist_eq

/-- Every 64-byte PRG challenge encodes in `512 ≤ sessionWireMin` bits. -/
theorem prg64_prgEq_of_wireMin {B₁ B₂ : PRGAdversary (BitVec 256 × BitVec 256)}
    (hEq : ∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin →
      B₁ rc =ᵈ B₂ rc) : MapsCongr.PrgEq B₁ B₂ := fun rc =>
  hEq rc (by rw [encode_prod_len, encode_bitvec_len, encode_bitvec_len]; unfold sessionWireMin; decide)

/-! ## 2b. Query-guarded `SlotG` → `multiWireBranch` transfer (`slotMultiWireAnsFit`) -/

/-- Minimal answer-length acceptance property on `WF.slot` for `multiSlotWireChallImpl`. -/
@[expose] def slotMultiWireAnsFit {Pt : Type} [BitCodec Pt] (ℓ : ℕ)
    (WSlot : ∀ t : (SlotG Pt ℓ).Domain, (SlotG Pt ℓ).Range t → Prop) : Prop :=
  ∀ (gq : (SlotG Pt ℓ).Domain) (y : (SlotG Pt ℓ).Range gq),
    (@BitCodec.encode _ (OracleRangeCodec.codec (G := SlotG Pt ℓ) gq) y).length ≤
      (match gq with | .inl _ => 48 * ℓ + 2 ^ 23 | .inr _ => 9 * ℓ + 2 ^ 12) →
    WSlot gq y

private abbrev SlotMWState :=
  (ℕ → Option Salt32) ×
    WireAEAD.MultiWireState CryptoGames.HKDF.DerivedMessageKeys SerializedIdentityKeys (BitVec 64)

private def slotMultiWireChallImpl {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (ids : IdentityKey × IdentityKey) :
    QueryImpl (unifSpec + SlotG Pt ℓ) (StateT SlotMWState ProbComp)
  | .inl u => StateT.mk fun s => (fun r => (r, s)) <$> (liftM (unifSpec.query u) : ProbComp _)
  | .inr (.inl qEnc) => multiSlotWireChallImpl C ℓ encT (.inl (qEnc, ids))
  | .inr (.inr qDec) => multiSlotWireChallImpl C ℓ encT (.inr (qDec, ids))

private theorem slotMultiWireChallImpl_coinUnif {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (ids : IdentityKey × IdentityKey) :
    CoinUnif (advCoin (SlotG Pt ℓ)) (slotMultiWireChallImpl C ℓ encT ids) := fun _ _ => by
  simp [advCoin, slotMultiWireChallImpl, ProbComp.uniformFin_def]

private theorem simulateQ_slotMultiWireChallImpl_eq {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (ids : IdentityKey × IdentityKey)
    (X : OracleComp (unifSpec + SlotG Pt ℓ) Bool) (s : SlotMWState) :
    (simulateQ
        ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT SlotMWState ProbComp) +
          multiSlotWireChallImpl C ℓ encT)
        (prependIdsSlot ids X)).run s =
      (simulateQ (slotMultiWireChallImpl C ℓ encT ids) X).run s := by
  induction X using OracleComp.inductionOn generalizing s with
  | pure _ => simp [prependIdsSlot]
  | query_bind q mx ih =>
    rcases q with u | (qEnc | qDec)
    · simp [prependIdsSlot, slotMultiWireChallImpl, StateT.run_monadLift, bind_map_left]
      exact bind_congr fun r => ih r s
    · simp [prependIdsSlot, slotMultiWireChallImpl]; exact bind_congr fun p => ih p.1 p.2
    · simp [prependIdsSlot, slotMultiWireChallImpl]; exact bind_congr fun p => ih p.1 p.2

private theorem slotMultiWireChallImpl_wfitOn {Pt : Type} [DecidableEq Pt] [BitCodec Pt]
    (C : Crypto) (ℓ n : ℕ) (encT : Pt → PublicKey) (ids : IdentityKey × IdentityKey)
    {WSlot : ∀ t : (SlotG Pt ℓ).Domain, (SlotG Pt ℓ).Range t → Prop}
    (hSlotWF : slotMultiWireAnsFit ℓ WSlot) :
    ImplWFitOn (slotQueryFit ℓ n) WSlot (slotMultiWireChallImpl C ℓ encT ids) (fun _ => True) where
  coin_inv _ _ _ _ _ := trivial
  chal_fit_on gq hq s _ p hp := ⟨by
    rcases gq with qEnc | qDec
    · have hLen := multiSlotWireChallImpl_ans_len_le_enc C ℓ encT (qEnc, ids) s p.2 p.1 hp
      have hQ : (BitCodec.encode qEnc).length + 1 ≤ sessSendMaxSlot ℓ := by
        simpa [slotQueryFit] using hq
      have hPair : (BitCodec.encode (qEnc, ids)).length = (BitCodec.encode qEnc).length + 512 := by
        rw [encode_prod_len (p := (qEnc, ids)), encode_prod_len (p := ids),
          encode_identityKey_len, encode_identityKey_len]
      apply hSlotWF (.inl qEnc) p.1
      change (BitCodec.encode (α := Option _) p.1).length ≤ 48 * ℓ + 2 ^ 23
      unfold sessSendMaxSlot at hQ; omega
    · apply hSlotWF (.inr qDec) p.1
      change (BitCodec.encode (α := Option (Plain ℓ)) p.1).length ≤ 9 * ℓ + 2 ^ 12
      have := multiSlotWireChallImpl_ans_len_le_dec (Pt := Pt) ℓ p.1; omega, trivial⟩

/-- **Query-guarded `AdvEqW WF.slot` → `multiWireBranch` `=ᵈ` transfer**. -/
theorem multiWireBranch_congr_advEqW_slot {Pt : Type} [DecidableEq Pt] [BitCodec Pt]
    (C : Crypto) (ℓ n : ℕ) (encT : Pt → PublicKey) (ids : IdentityKey × IdentityKey)
    {WSlot : ∀ t : (SlotG Pt ℓ).Domain, (SlotG Pt ℓ).Range t → Prop}
    (hSlotWF : slotMultiWireAnsFit ℓ WSlot)
    {X X' X₀ : OracleComp (unifSpec + SlotG Pt ℓ) Bool}
    (hXX' : AdvEqW WSlot X X') (hX'X₀ : AdvEqW WSlot X' X₀)
    (hQ₀ : AllGameQueries (slotQueryFit ℓ n) X₀) (b : Bool) :
    (lWire C protoSignalCodec ℓ).multiWireBranch b
        (lMultiWireRedOfIds C protoSignalCodec ℓ encT (prependIdsSlot ids X)) =ᵈ
      (lWire C protoSignalCodec ℓ).multiWireBranch b
        (lMultiWireRedOfIds C protoSignalCodec ℓ encT (prependIdsSlot ids X')) := by
  let dflt : (t : (SlotG Pt ℓ).Domain) → (SlotG Pt ℓ).Range t
    | .inl _ => none | .inr _ => none
  have hdflt : ∀ t, WSlot t (dflt t) := fun t => by
    rcases t with qEnc | qDec
    · exact hSlotWF (.inl qEnc) none (by
        change (BitCodec.encode (none : Option _)).length ≤ 48 * ℓ + 2 ^ 23
        rw [encode_option_none_len]; omega)
    · exact hSlotWF (.inr qDec) none (by
        change (BitCodec.encode (none : Option (Plain ℓ))).length ≤ 9 * ℓ + 2 ^ 12
        rw [encode_option_none_len]; omega)
  rw [multiWireBranch_lMultiWireRedOfIds_eq_chall C ℓ encT b (prependIdsSlot ids X),
    multiWireBranch_lMultiWireRedOfIds_eq_chall C ℓ encT b (prependIdsSlot ids X'),
    StateT.run'_eq, StateT.run'_eq,
    simulateQ_slotMultiWireChallImpl_eq C ℓ encT ids X,
    simulateQ_slotMultiWireChallImpl_eq C ℓ encT ids X']
  have hrun := fun {Y} (hY : AdvEqW WSlot Y X₀) =>
    advEqW_of_allGameQueries dflt hdflt hQ₀ hY (slotMultiWireChallImpl C ℓ encT ids) (fun _ => True)
      (slotMultiWireChallImpl_coinUnif C ℓ encT ids)
      (slotMultiWireChallImpl_wfitOn C ℓ n encT ids hSlotWF) (fun _ => none, { b }) trivial
  exact ((hrun (hXX'.trans hX'X₀)).trans (hrun hX'X₀).symm).map Prod.fst

private theorem multiWireBranch_prefixAdvAvg_eq {Pt : Type} [DecidableEq Pt] {α : Type}
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey)
    (oa : ProbComp α) (B : α → OracleComp (unifSpec + MultiSlotWireGA Pt ℓ) Bool) (b : Bool) :
    (lWire C protoSignalCodec ℓ).multiWireBranch b
        (lMultiWireRedOfIds C protoSignalCodec ℓ encT (prefixAdvAvg oa B)) =ᵈ
      oa >>= fun o =>
        (lWire C protoSignalCodec ℓ).multiWireBranch b
          (lMultiWireRedOfIds C protoSignalCodec ℓ encT (B o)) := by
  rw [multiWireBranch_lMultiWireRedOfIds_eq_chall C ℓ encT b (prefixAdvAvg oa B), StateT.run'_eq]
  unfold prefixAdvAvg; rw [simulateQ_bind, StateT.run_bind]
  have hAdv : simulateQ (advCoin (MultiSlotWireGA Pt ℓ)) oa =
      (liftM oa : OracleComp (unifSpec + MultiSlotWireGA Pt ℓ) α) := by
    induction oa using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind _ _ ih => simp only [simulateQ_bind, simulateQ_spec_query, advCoin]; exact bind_congr ih
  have hv := Computational.Proofs.ReductionDsl.PureAuxMacroLift.validCoinSim_challengerImpl
    (multiSlotWireChallImpl C ℓ encT)
  have hLift := sim_coin (coin := advCoin (MultiSlotWireGA Pt ℓ)) (fun n s' => by
      rw [map_eq_bind_pure_comp, ProbComp.uniformFin_def]; exact hv.coin_eq n s') oa
    ((fun _ => none, { b }) : SlotMWState)
  rw [hAdv] at hLift
  refine ((EvalDistEq.bind hLift fun _ => EvalDistEq.refl _).map Prod.fst).trans ?_
  rw [bind_map_left, map_bind]
  exact EvalDistEq.rfl.bind fun o => by
    rw [multiWireBranch_lMultiWireRedOfIds_eq_chall C ℓ encT b (B o), StateT.run'_eq]

/-- Pointwise `support oa` branchwise `=ᵈ` lifts through `prefixAdvAvg oa`. -/
theorem multiWireBranch_prefixAdvAvg_congr {Pt : Type} [DecidableEq Pt] {α : Type}
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey)
    (oa : ProbComp α) (B₁ B₂ : α → OracleComp (unifSpec + MultiSlotWireGA Pt ℓ) Bool) (b : Bool)
    (h : ∀ o ∈ support oa,
      (lWire C protoSignalCodec ℓ).multiWireBranch b
          (lMultiWireRedOfIds C protoSignalCodec ℓ encT (B₁ o)) =ᵈ
        (lWire C protoSignalCodec ℓ).multiWireBranch b
          (lMultiWireRedOfIds C protoSignalCodec ℓ encT (B₂ o))) :
    (lWire C protoSignalCodec ℓ).multiWireBranch b
        (lMultiWireRedOfIds C protoSignalCodec ℓ encT (prefixAdvAvg oa B₁)) =ᵈ
      (lWire C protoSignalCodec ℓ).multiWireBranch b
        (lMultiWireRedOfIds C protoSignalCodec ℓ encT (prefixAdvAvg oa B₂)) := by
  refine (multiWireBranch_prefixAdvAvg_eq C ℓ encT oa B₁ b).trans
    (EvalDistEq.trans ?_ (multiWireBranch_prefixAdvAvg_eq C ℓ encT oa B₂ b).symm)
  let : MeasurableSpace Bool := ⊤
  exact evalDistEq_iff_evalDist_eq.mpr
    (OracleComp.evalDist_bind_congr_of_support oa _ _ fun o ho => (h o ho).evalDist_eq)

/-- Exact-equality 8-leaf predicates of `HeadlineAbstract`. -/
@[expose] def sessAbstractLeafPreds (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (sP : SessPrimBundle ℓ Pt)
    (w T_H D_H q q_prim : ℕ) : SessLeafPreds Pt ℓ where
  cka := SessOracleAdvRAMWithin ℓ Pt (CkaGA Pt) ckaAnsBudget sP w T_H D_H (2 + 2 * q) q_prim
  prng := SessOracleAdvRAMWithin ℓ Pt (PrngGA Pt) prngAnsBudget sP w T_H D_H
    (min (2 + 2 * q) (q + 3)) q_prim
  chainPrg := SessPrgAdvRAMWithin ℓ Pt sP w T_H D_H q_prim
  saltPrf := SessOracleAdvRAMWithin ℓ Pt SaltPrfGA saltPrfAnsBudget sP w T_H D_H (fsQA q) q_prim
  multiWireOtcca := SessOracleAdvRAMWithin ℓ Pt (MultiSlotWireGA Pt ℓ) (multiSlotWireAnsBudget ℓ)
    sP w T_H D_H (fsQA q) q_prim
  rootPrg := SessPrgAdvRAMWithin ℓ Pt sP w T_H D_H q_prim
  extractPrf := SessOracleAdvRAMWithin ℓ Pt (PtPrfGA Pt) ptPrfAnsBudget sP w T_H D_H (q + 1) q_prim
  expandPrg := SessPrgAdvRAMWithin ℓ Pt sP w T_H D_H q_prim

/-- **`eqOnAnsAt` + `AdvEq` / `=ᵈ` relaxed Session leaf predicates**. -/
@[expose] def sessAbstractLeafPredsEqOn (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (sP : SessPrimBundle ℓ Pt)
    (w T_H D_H q q_prim : ℕ) : SessLeafPreds Pt ℓ :=
  let prgP (L : PRGAdversary (BitVec 256 × BitVec 256)) : Prop :=
    ∃ B_ram, SessPrgAdvRAMWithin ℓ Pt sP w T_H D_H q_prim B_ram ∧
      ∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin → L rc =ᵈ B_ram rc
  { cka := fun L => ∃ L' B_ram, AdvEq L L' ∧ CryptoGames.CKA.MakesAtMostQueries B_ram (2 + 2 * q) ∧
      SessOracleAdvRAMWithin ℓ Pt (CkaGA Pt) ckaAnsBudget sP w T_H D_H (2 + 2 * q) q_prim B_ram ∧
      eqOnAnsAt (spec := CkaGA Pt) ckaAnsBudget L' B_ram
    prng := fun L => ∃ L' B_ram, AdvEq L L' ∧
      PRFPRNG.MakesAtMostQueries B_ram (min (2 + 2 * q) (q + 3)) ∧
      SessOracleAdvRAMWithin ℓ Pt (PrngGA Pt) prngAnsBudget sP w T_H D_H
        (min (2 + 2 * q) (q + 3)) q_prim B_ram ∧
      eqOnAnsAt (spec := PrngGA Pt) prngAnsBudget L' B_ram
    chainPrg := prgP
    saltPrf := fun L => ∃ L' B_ram, AdvEq L L' ∧
      SessOracleAdvRAMWithin ℓ Pt SaltPrfGA saltPrfAnsBudget sP w T_H D_H (fsQA q) q_prim B_ram ∧
      eqOnAnsAt (spec := SaltPrfGA) saltPrfAnsBudget L' B_ram
    multiWireOtcca := fun L => ∃ L' B_ram,
      (∀ b, (lWire sP.C protoSignalCodec ℓ).multiWireBranch b
          (lMultiWireRedOfIds sP.C protoSignalCodec ℓ sP.encT L) =ᵈ
        (lWire sP.C protoSignalCodec ℓ).multiWireBranch b
          (lMultiWireRedOfIds sP.C protoSignalCodec ℓ sP.encT L')) ∧
      SessOracleAdvRAMWithin ℓ Pt (MultiSlotWireGA Pt ℓ) (multiSlotWireAnsBudget ℓ) sP w T_H D_H
        (fsQA q) q_prim B_ram ∧
      eqOnAnsAt (spec := MultiSlotWireGA Pt ℓ) (multiSlotWireAnsBudget ℓ) L' B_ram
    rootPrg := prgP
    extractPrf := fun L => ∃ L' B_ram, AdvEq L L' ∧
      SessOracleAdvRAMWithin ℓ Pt (PtPrfGA Pt) ptPrfAnsBudget sP w T_H D_H (q + 1) q_prim B_ram ∧
      eqOnAnsAt (spec := PtPrfGA Pt) ptPrfAnsBudget L' B_ram
    expandPrg := prgP }

/-- **Unconditional `SessLeafPredsBounded` for `sessAbstractLeafPredsEqOn`**. -/
theorem sessLeafPredsBounded_evalSessInSecs_eqOn (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (sP : SessPrimBundle ℓ Pt) (qep q w T_H D_H q_prim : ℕ) :
    SessLeafPredsBounded sP.C sP.Dh sP.encPt sP.encT qep q
      (sessAbstractLeafPredsEqOn ℓ Pt sP w T_H D_H q q_prim)
      (toScalarVals (evalSessInSecs ℓ Pt sP qep q w T_H D_H q_prim)) where
  cka_le h_ep hh _ _ := fun ⟨L', B_ram, hAdv, hQ, hB, hEq⟩ => by
    rw [ckaAdvantage_congr_advEq (dhScheme sP.Dh) 1 h_ep hAdv]
    have hE : advantage (dhScheme sP.Dh) 1 h_ep L' = advantage (dhScheme sP.Dh) 1 h_ep B_ram := by
      unfold advantage CryptoGames.CKA.game; congr 2
      refine bind_congr fun _ => bind_congr fun _ => ?_
      dsimp only; rw [run'_eq_of_shortAns (spec := CkaGA Pt) ckaAnsBudget _
        (fun q _ x _ => cka_shortAnsAt_all hPt q x.1) hEq]
    rw [hE]
    exact le_iSup_of_le h_ep (le_iSup_of_le hh (le_iSup_of_le B_ram (le_iSup_of_le ⟨hQ, hB⟩ le_rfl)))
  prng_le _ _ := fun ⟨L', B_ram, hAdv, hQ, hB, hEq⟩ => by
    rw [prngAdvantage_congr_advEq (rootPRNG sP.C.F sP.encPt) hAdv]
    have hE : PRFPRNG.advantage (rootPRNG sP.C.F sP.encPt) L' =
        PRFPRNG.advantage (rootPRNG sP.C.F sP.encPt) B_ram := by
      unfold PRFPRNG.advantage PRFPRNG.game; congr 2
      refine bind_congr fun _ => bind_congr fun _ => ?_
      dsimp only; rw [run'_eq_of_shortAns (spec := PrngGA Pt) prngAnsBudget _
        (fun q _ x _ => prng_shortAnsAt_all q x.1) hEq]
    rw [hE]; exact le_iSup_of_le B_ram (le_iSup_of_le ⟨hQ, hB⟩ le_rfl)
  chainPrg_le idx hidx _ := fun ⟨B_ram, hB, hEq⟩ => by
    rw [prgAdvantage_congr_prgEq (lChainPRG sP.C.F idx) (prg64_prgEq_of_wireMin hEq)]
    exact le_iSup_of_le idx (le_iSup_of_le hidx (le_iSup_of_le B_ram (le_iSup_of_le hB le_rfl)))
  saltPrf_le _ := fun ⟨L', B_ram, hAdv, hB, hEq⟩ => by
    rw [prfAdvantage_congr_advEq (lSaltPRF32 sP.C.F) hAdv]
    have hE : (lSaltPRF32 sP.C.F).prfAdvantage L' = (lSaltPRF32 sP.C.F).prfAdvantage B_ram := by
      unfold MACScheme.prfAdvantage MACScheme.prfGame; congr 2
      refine bind_congr fun _ => bind_congr fun _ => ?_
      dsimp only; rw [run'_eq_of_shortAns (spec := SaltPrfGA) saltPrfAnsBudget _
        (fun q _ x _ => saltPrf_shortAnsAt_all q x.1) hEq]
    rw [hE]; exact le_iSup_of_le B_ram (le_iSup_of_le hB le_rfl)
  multiWireOtcca_le _ := fun ⟨L', B_ram, hBranch, hB, hEq⟩ => by
    rw [multiWireOtccaAdvantage_congr_branch sP.C ℓ sP.encT hBranch,
      multiWireOtccaAdvantage_congr_branch sP.C ℓ sP.encT (B₁ := L') (B₂ := B_ram) fun b => by
        rw [multiWireBranch_lMultiWireRedOfIds_eq_chall sP.C ℓ sP.encT b L',
          multiWireBranch_lMultiWireRedOfIds_eq_chall sP.C ℓ sP.encT b B_ram,
          run'_eq_of_shortAns (spec := MultiSlotWireGA Pt ℓ) (multiSlotWireAnsBudget ℓ) _
            (fun q s x hx => multiWireOtcca_shortAnsAt sP.C ℓ sP.encT q s x.1 x.2 hx) hEq _]]
    exact le_iSup_of_le B_ram (le_iSup_of_le hB le_rfl)
  rootPrg_le _ := fun ⟨B_ram, hB, hEq⟩ => by
    rw [prgAdvantage_congr_prgEq (rootKdfAsPrg sP.C.F (sP.encPt 0)) (prg64_prgEq_of_wireMin hEq)]
    exact le_iSup_of_le B_ram (le_iSup_of_le hB le_rfl)
  extractPrf_le _ := fun ⟨L', B_ram, hAdv, hB, hEq⟩ => by
    rw [prfAdvantage_congr_advEq (extractPRF sP.C.F sP.encPt) hAdv]
    have hE : (extractPRF sP.C.F sP.encPt).prfAdvantage L' =
        (extractPRF sP.C.F sP.encPt).prfAdvantage B_ram := by
      unfold MACScheme.prfAdvantage MACScheme.prfGame; congr 2
      refine bind_congr fun _ => bind_congr fun _ => ?_
      dsimp only; rw [run'_eq_of_shortAns (spec := PtPrfGA Pt) ptPrfAnsBudget _
        (fun q _ x _ => ptPrf_shortAnsAt_all q x.1) hEq]
    rw [hE]; exact le_iSup_of_le B_ram (le_iSup_of_le hB le_rfl)
  expandPrg_le _ := fun ⟨B_ram, hB, hEq⟩ => by
    rw [prgAdvantage_congr_prgEq (expandPRG sP.C.F) (prg64_prgEq_of_wireMin hEq)]
    exact le_iSup_of_le B_ram (le_iSup_of_le hB le_rfl)

/-! ## 2c. `WF`-indexed congruence of `sessionAdvantageMixAvgGMW` and `session_bias_le_GMW_of_agreeW` -/

private theorem addC {a a' b b' : ℝ≥0∞} (h₁ : a = a') (h₂ : b = b') : a + b = a' + b' :=
  h₁ ▸ h₂ ▸ rfl

private theorem mulC (c : ℝ≥0∞) {a a' : ℝ≥0∞} (h : a = a') : c * a = c * a' :=
  congrArg (c * ·) h

section CongrW

variable {Pt : Type} [DecidableEq Pt] [BitCodec Pt] {ℓ n : ℕ} {WF : WFits Pt ℓ} {K : Classes Pt ℓ}
  {α : Type} (Z : Crypto) (encT : Pt → PublicKey) (hSlotWF : slotMultiWireAnsFit ℓ WF.slot)
  (hKcSlot : ∀ X, K.slot X → ∃ X₀, AdvEqW WF.slot X X₀ ∧ AllGameQueries (slotQueryFit ℓ n) X₀)
  (oa : ProbComp α) (ida idb : α → IdentityKey)

include hSlotWF hKcSlot

private theorem multiWire_prefix_congrW (X X' : α → OracleComp (unifSpec + SlotG Pt ℓ) Bool)
    (hEq : ∀ o ∈ support oa, AdvEqW WF.slot (X o) (X' o)) (hK : ∀ o ∈ support oa, K.slot (X' o)) :
    (lWire Z protoSignalCodec ℓ).multiWireOtccaAdvantage
        (lMultiWireRedOfIds Z protoSignalCodec ℓ encT
          (prefixAdvAvg oa fun o => prependIdsSlot (ida o, idb o) (X o))) =
      (lWire Z protoSignalCodec ℓ).multiWireOtccaAdvantage
        (lMultiWireRedOfIds Z protoSignalCodec ℓ encT
          (prefixAdvAvg oa fun o => prependIdsSlot (ida o, idb o) (X' o))) :=
  multiWireOtccaAdvantage_congr_branch Z ℓ encT fun b =>
    multiWireBranch_prefixAdvAvg_congr Z ℓ encT oa _ _ b fun o ho =>
      let ⟨_, hEq₀, hQ₀⟩ := hKcSlot _ (hK o ho)
      multiWireBranch_congr_advEqW_slot Z ℓ n encT (ida o, idb o) hSlotWF (hEq o ho) hEq₀ hQ₀ b

private theorem fsAeadAuthMixtureCompBoundGMW_congrW {qR : ℕ}
    (M M' : α → FsMaps Pt ℓ) (A A' : Bool → Bool → α → FsAdv Pt ℓ)
    (hCg : ∀ o ∈ support oa, FsCongrW WF K qR (M o))
    (hAg : ∀ o ∈ support oa, FsAgreeW WF K qR (M o) (M' o))
    (hP : ∀ o ∈ support oa, FsPres K qR (M' o))
    (hA : ∀ stage la, ∀ o ∈ support oa, AdvEqW WF.fs (A stage la o) (A' stage la o))
    (hK : ∀ stage la, ∀ o ∈ support oa, K.fs (A' stage la o)) :
    fsAeadAuthMixtureCompBoundGMW Z protoSignalCodec encT oa ida idb qR M A =
      fsAeadAuthMixtureCompBoundGMW Z protoSignalCodec encT oa ida idb qR M' A' := by
  unfold fsAeadAuthMixtureCompBoundGMW
  have hc := fun st la o ho => (hAg o ho).chain (hCg o ho) (hP o ho) (hA st la o ho) (hK st la o ho)
  have hMW := fun la => multiWire_prefix_congrW Z encT hSlotWF hKcSlot oa ida idb _ _
    (fun o ho => ((hCg o ho).multiRedAuth la ((hP o ho).pubRed _ (hK true la o ho)) (hc true la o ho).1).trans
      ((hAg o ho).multiRedAuth la _ ((hP o ho).pubRed _ (hK true la o ho))))
    (fun o ho => (hP o ho).multiRedAuth la _ ((hP o ho).pubRed _ (hK true la o ho)))
  refine addC (Finset.sum_congr rfl fun j hj => ?_) (addC (hMW false) (hMW true))
  have hj' := Finset.mem_range.mp hj
  exact addC (prgAdvantage_prefixPrgAvg_congr_prgEq _ oa _ _ fun o ho => (hc false _ o ho).2.2.1 j hj')
    (mulC 2 (prfAdvantage_prefixPrfAvg_congr_advEq _ oa _ _ fun o ho =>
      (hc false _ o ho).2.2.2.2.2.1 j hj' _))

private theorem fsAeadMixtureBoundGMW_congrW {qR qd : ℕ}
    (M M' : α → FsMaps Pt ℓ) (A A' : α → FsAdv Pt ℓ)
    (hCg : ∀ o ∈ support oa, FsCongrW WF K qR (M o))
    (hAg : ∀ o ∈ support oa, FsAgreeW WF K qR (M o) (M' o))
    (hP : ∀ o ∈ support oa, FsPres K qR (M' o))
    (hA : ∀ o ∈ support oa, AdvEqW WF.fs (A o) (A' o))
    (hK : ∀ o ∈ support oa, K.fs (A' o)) :
    fsAeadMixtureBoundGMW Z protoSignalCodec encT oa ida idb qR qd M A =
      fsAeadMixtureBoundGMW Z protoSignalCodec encT oa ida idb qR qd M' A' := by
  unfold fsAeadMixtureBoundGMW
  have hc := fun o ho => (hAg o ho).chain (hCg o ho) (hP o ho) (hA o ho) (hK o ho)
  have hMW := fun la => multiWire_prefix_congrW Z encT hSlotWF hKcSlot oa ida idb _ _
    (fun o ho => ((hCg o ho).multiRed la ((hP o ho).pubRed _ (hK o ho)) (hc o ho).1).trans
      ((hAg o ho).multiRed la _ ((hP o ho).pubRed _ (hK o ho))))
    (fun o ho => (hP o ho).multiRed la _ ((hP o ho).pubRed _ (hK o ho)))
  refine addC (mulC 2 (addC (Finset.sum_congr rfl fun j hj => ?_) (addC (hMW false) (hMW true)))) rfl
  have hj' := Finset.mem_range.mp hj
  exact addC (prgAdvantage_prefixPrgAvg_congr_prgEq _ oa _ _ fun o ho => (hc o ho).2.1 j hj')
    (mulC 2 (prfAdvantage_prefixPrfAvg_congr_advEq _ oa _ _ fun o ho => (hc o ho).2.2.2.1 j hj' _))

variable [Zero Pt] [SampleableType Pt] {qep q : ℕ} (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
  (M M' : α → SessionMaps Pt ℓ) (A : α → SessAdv ℓ)
  (hCg : ∀ o ∈ support oa, SessCongrW WF K qep q (M o))
  (hAg : ∀ o ∈ support oa, SessAgreeW WF K qep q (M o) (M' o))
  (hP : ∀ o ∈ support oa, SessPres K qep q (M' o))
  (hK : ∀ o ∈ support oa, K.sess (A o))

include hCg hAg hP hK

private theorem fig8MixShortAuthV1GMW_congrW :
    fig8MixShortAuthV1GMW Z Dh encPt encT qep q oa ida idb M A =
      fig8MixShortAuthV1GMW Z Dh encPt encT qep q oa ida idb M' A := by
  unfold fig8MixShortAuthV1GMW
  have hc := fun o ho => (hAg o ho).simChain (hCg o ho) (hP o ho) (hK o ho)
  refine mulC 2 (Finset.sum_congr rfl fun tL htL => addC (addC
    (ckaAdvantage_prefixAdvAvg_congr_advEq _ _ _ oa _ _ fun o ho =>
      ((hCg o ho).fig8.redCKAAuth tL htL (hc o ho).2.2.2.1 (hc o ho).2.2.1).trans
        ((hAg o ho).fig8.redCKAAuth tL htL _ (hc o ho).2.2.2.1))
    (Finset.sum_congr rfl fun t ht => addC
      (mulC 2 (prngAdvantage_prefixAdvAvg_congr_advEq _ oa _ _ fun o ho =>
        ((hCg o ho).fig8.redPRNGAuth tL htL t ht (hc o ho).2.2.2.1 (hc o ho).2.2.1).trans
          ((hAg o ho).fig8.redPRNGAuth tL htL t ht _ (hc o ho).2.2.2.1)))
      (Finset.sum_congr rfl fun j hj =>
        fsAeadAuthMixtureCompBoundGMW_congrW Z encT hSlotWF hKcSlot oa ida idb _ _ _ _
          (fun o ho => (hCg o ho).fs) (fun o ho => (hAg o ho).fs) (fun o ho => (hP o ho).fs)
          (fun st la o ho =>
            ((hCg o ho).fig8.redFSAuth tL htL t ht j (Finset.mem_range.mp hj) st la
              (hc o ho).2.2.2.1 (hc o ho).2.2.1).trans
            ((hAg o ho).fig8.redFSAuth tL htL t ht j (Finset.mem_range.mp hj) st la _
              (hc o ho).2.2.2.1))
          (fun st la o ho =>
            (hP o ho).fig8.redFSAuth tL htL t ht j (Finset.mem_range.mp hj) st la _
              (hc o ho).2.2.2.1)))) rfl)

private theorem fig8MixShortPrivV1GMW_congrW :
    fig8MixShortPrivV1GMW Z Dh encPt encT qep q oa ida idb M A =
      fig8MixShortPrivV1GMW Z Dh encPt encT qep q oa ida idb M' A := by
  unfold fig8MixShortPrivV1GMW
  have hc := fun o ho => (hAg o ho).simChain (hCg o ho) (hP o ho) (hK o ho)
  refine mulC 2 (Finset.sum_congr rfl fun i hi => ?_)
  have hi' := Finset.mem_range.mp hi
  have hpv := fun o ho => (hc o ho).2.2.2.2 i hi'
  exact addC (addC
    (Finset.sum_congr rfl fun tL htL => addC (addC
      (mulC 2 (ckaAdvantage_prefixAdvAvg_congr_advEq _ _ _ oa _ _ fun o ho =>
        ((hCg o ho).fig8.redCKAPriv i hi' tL htL (hpv o ho).2 (hpv o ho).1).trans
          ((hAg o ho).fig8.redCKAPriv i hi' tL htL _ (hpv o ho).2)))
      (mulC 2 (ckaAdvantage_prefixAdvAvg_congr_advEq _ _ _ oa _ _ fun o ho =>
        ((hCg o ho).fig8.redCKAPrivU i hi' tL htL (hpv o ho).2 (hpv o ho).1).trans
          ((hAg o ho).fig8.redCKAPrivU i hi' tL htL _ (hpv o ho).2))))
      (mulC 2 (prngAdvantage_prefixAdvAvg_congr_advEq _ oa _ _ fun o ho =>
        ((hCg o ho).fig8.redPRNGPriv i hi' tL htL (hpv o ho).2 (hpv o ho).1).trans
          ((hAg o ho).fig8.redPRNGPriv i hi' tL htL _ (hpv o ho).2))))
    (fsAeadMixtureBoundGMW_congrW Z encT hSlotWF hKcSlot oa ida idb _ _ _ _
      (fun o ho => (hCg o ho).fs) (fun o ho => (hAg o ho).fs) (fun o ho => (hP o ho).fs)
      (fun o ho => ((hCg o ho).fig8.redFSPriv i hi' (hpv o ho).2 (hpv o ho).1).trans
        ((hAg o ho).fig8.redFSPriv i hi' _ (hpv o ho).2))
      (fun o ho => (hP o ho).fig8.redFSPriv i hi' _ (hpv o ho).2)))
    (mulC 2 (fsAeadMixtureBoundGMW_congrW Z encT hSlotWF hKcSlot oa ida idb _ _ _ _
      (fun o ho => (hCg o ho).fs) (fun o ho => (hAg o ho).fs) (fun o ho => (hP o ho).fs)
      (fun o ho => ((hCg o ho).fig8.redFSPrivCoin i hi' (hpv o ho).2 (hpv o ho).1).trans
        ((hAg o ho).fig8.redFSPrivCoin i hi' _ (hpv o ho).2))
      (fun o ho => (hP o ho).fig8.redFSPrivCoin i hi' _ (hpv o ho).2)))

private theorem hiddenSaltMixAvgGMW_congrW (δ : ℝ≥0∞) :
    hiddenSaltMixAvgGMW Z Dh encPt encT qep q δ oa ida idb M A =
      hiddenSaltMixAvgGMW Z Dh encPt encT qep q δ oa ida idb M' A := by
  unfold hiddenSaltMixAvgGMW hiddenSaltMixAvgCore; dsimp only
  have hc := fun o ho => (hAg o ho).dfChain (hCg o ho) (hP o ho) (hK o ho)
  refine addC (addC (addC (addC (Finset.sum_congr rfl fun t ht => ?_)
    (Finset.sum_congr rfl fun t ht => ?_))
    (Finset.sum_congr rfl fun tL htL => Finset.sum_congr rfl fun par _ => ?_)) rfl) rfl
  · exact addC (addC (addC
      (ckaAdvantage_prefixAdvAvg_congr_advEq _ _ _ oa _ _ fun o ho =>
        ((hCg o ho).B_cka2 t ht (hc o ho).2 (hc o ho).1).trans ((hAg o ho).B_cka2 t ht _ (hc o ho).2))
      (prngAdvantage_prefixAdvAvg_congr_advEq _ oa _ _ fun o ho =>
        ((hCg o ho).B_prng2 t ht (hc o ho).2 (hc o ho).1).trans ((hAg o ho).B_prng2 t ht _ (hc o ho).2)))
      (Finset.sum_congr rfl fun j hj =>
        fsAeadAuthMixtureCompBoundGMW_congrW Z encT hSlotWF hKcSlot oa ida idb _ _ _ _
          (fun o ho => (hCg o ho).fs) (fun o ho => (hAg o ho).fs) (fun o ho => (hP o ho).fs)
          (fun st la o ho => ((hCg o ho).B_fs2 t ht j (Finset.mem_range.mp hj) st la (hc o ho).2 (hc o ho).1).trans
            ((hAg o ho).B_fs2 t ht j (Finset.mem_range.mp hj) st la _ (hc o ho).2))
          (fun st la o ho => (hP o ho).B_fs2 t ht j (Finset.mem_range.mp hj) st la _ (hc o ho).2))) rfl
  · exact addC (addC (addC
      (ckaAdvantage_prefixAdvAvg_congr_advEq _ _ _ oa _ _ fun o ho =>
        ((hCg o ho).B_cka3 t ht (hc o ho).2 (hc o ho).1).trans ((hAg o ho).B_cka3 t ht _ (hc o ho).2))
      (prngAdvantage_prefixAdvAvg_congr_advEq _ oa _ _ fun o ho =>
        ((hCg o ho).B_prng3 t ht (hc o ho).2 (hc o ho).1).trans ((hAg o ho).B_prng3 t ht _ (hc o ho).2)))
      (Finset.sum_congr rfl fun j hj =>
        fsAeadAuthMixtureCompBoundGMW_congrW Z encT hSlotWF hKcSlot oa ida idb _ _ _ _
          (fun o ho => (hCg o ho).fs) (fun o ho => (hAg o ho).fs) (fun o ho => (hP o ho).fs)
          (fun st la o ho => ((hCg o ho).B_fs3 t ht j (Finset.mem_range.mp hj) st la (hc o ho).2 (hc o ho).1).trans
            ((hAg o ho).B_fs3 t ht j (Finset.mem_range.mp hj) st la _ (hc o ho).2))
          (fun st la o ho => (hP o ho).B_fs3 t ht j (Finset.mem_range.mp hj) st la _ (hc o ho).2))) rfl
  · exact addC (addC
      (ckaAdvantage_prefixAdvAvg_congr_advEq _ _ _ oa _ _ fun o ho =>
        ((hCg o ho).B_cka_u tL htL par (hc o ho).2 (hc o ho).1).trans
          ((hAg o ho).B_cka_u tL htL par _ (hc o ho).2))
      (Finset.sum_congr rfl fun t ht => addC
        (prngAdvantage_prefixAdvAvg_congr_advEq _ oa _ _ fun o ho =>
          ((hCg o ho).B_prng_u tL htL par t ht (hc o ho).2 (hc o ho).1).trans
            ((hAg o ho).B_prng_u tL htL par t ht _ (hc o ho).2))
        (Finset.sum_congr rfl fun j hj => mulC 2
          (fsAeadAuthMixtureCompBoundGMW_congrW Z encT hSlotWF hKcSlot oa ida idb _ _ _ _
            (fun o ho => (hCg o ho).fs) (fun o ho => (hAg o ho).fs) (fun o ho => (hP o ho).fs)
            (fun st la o ho =>
              ((hCg o ho).B_fs_u tL htL par t ht j (Finset.mem_range.mp hj) st la (hc o ho).2 (hc o ho).1).trans
                ((hAg o ho).B_fs_u tL htL par t ht j (Finset.mem_range.mp hj) st la _ (hc o ho).2))
            (fun st la o ho =>
              (hP o ho).B_fs_u tL htL par t ht j (Finset.mem_range.mp hj) st la _ (hc o ho).2))))) rfl

private theorem sessionAdvantageMixAvgGMW_congrW (δ : ℝ≥0∞) (s : α → BitVec 256)
    (hR : ∀ X, K.sess X → K.sess (refuseCorrB0 X)) :
    sessionAdvantageMixAvgGMW Z Dh encPt encT qep q δ oa ida idb s M A =
      sessionAdvantageMixAvgGMW Z Dh encPt encT qep q δ oa ida idb s M' A := by
  have hK' : ∀ o ∈ support oa, K.sess ((fun o => refuseCorrB0 (A o)) o) := fun o ho => hR _ (hK o ho)
  have hU : ∀ o ∈ support oa,
      AdvEq ((M o).spk.spkLeakRedU (fun x => (M o).spk.spkLeakRed x (A o)))
        ((M' o).spk.spkLeakRedU (fun x => (M' o).spk.spkLeakRed x (A o))) := fun o ho =>
    ((hCg o ho).spkLeakRedU fun x => (hAg o ho).spkLeakRed x _ (hK o ho)).trans
      ((hAg o ho).spkLeakRedU _ ((hP o ho).spkLeakRed _ (hK o ho)))
  unfold sessionAdvantageMixAvgGMW sessionAdvantageMixAvgCore
  rw [fig8MixShortAuthV1GMW_congrW Z encT hSlotWF hKcSlot oa ida idb Dh encPt M M' _ hCg hAg hP hK',
    fig8MixShortPrivV1GMW_congrW Z encT hSlotWF hKcSlot oa ida idb Dh encPt M M' _ hCg hAg hP hK',
    hiddenSaltMixAvgGMW_congrW Z encT hSlotWF hKcSlot oa ida idb Dh encPt M M' _ hCg hAg hP hK' δ,
    prgAdvantage_prefixPrgAvg_congr_prgEq _ oa _ _ (fun o ho => (hAg o ho).epoch0Red _ (hK' o ho)),
    prgAdvantage_prefixPrgAvg_congr_prgEq _ oa _ _ (fun o ho => (hAg o ho).uniformStartRed _ (hK' o ho)),
    prfAdvantage_prefixPrfAvg_congr_advEq _ oa _ _ (fun o ho => (hAg o ho).spkLeakRed _ _ (hK o ho)),
    prfAdvantage_prefixPrfAvg_congr_advEq _ oa _ _ hU]
  refine addC rfl (mulC 2 (addC (addC (addC (addC (addC rfl
    (Finset.sum_congr rfl fun j hj => ?_)) rfl) rfl) rfl) rfl))
  have hj' := Finset.mem_range.mp hj
  rw [prgAdvantage_prefixPrgAvg_congr_prgEq _ oa _ _ (fun o ho => (hAg o ho).hop2PrgRedK j hj' _ _ (hK o ho)),
    prfAdvantage_prefixPrfAvg_congr_advEq _ oa _ _ (fun o ho => (hAg o ho).hop2PrfRedK j hj' _ _ (hK o ho))]

end CongrW

section BiasGMW

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] (ℓ n : ℕ)
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
  (hK : Encaps1Total K) (hD : ∀ k x, C.D k (C.E k x) = x) (hℓ : ℓ < 10 ^ 6)
  (hDh : Dh.Commutes) (hX : X25519RealizesDh C Dh encPt encT)
  (hdec : ∀ T, decT (encT T) = some T) (hdum : ∀ T, encT T ≠ dummyKey)
  (hz : ∀ x, Dh.dh x 0 = 0) (hker : DhKerUniform Dh)
  (qep q : ℕ) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (δ : ℝ≥0∞)

include n hK hD hℓ hDh hX hdec hdum hz hker hq32

/-- **Multi-wire `session_bias_le_GMW_of_agreeW`**. -/
theorem session_bias_le_GMW_of_agreeW
    (hδ : ∀ Q : Pt, 𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256))] {x | Dh.dh x Dh.base = Q} ≤ δ)
    {α : Type} (oa : ProbComp α) (ida idb : α → IdentityKey) (s : α → BitVec 256)
    (A : α → CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hA : ∀ o ∈ support oa, MakesAtMostQueries (A o) q)
    (WF : WFits Pt ℓ) (hSlotWF : slotMultiWireAnsFit ℓ WF.slot) (Kc : Classes Pt ℓ)
    (hKcSlot : ∀ X, Kc.slot X → ∃ X₀, AdvEqW WF.slot X X₀ ∧ AllGameQueries (slotQueryFit ℓ n) X₀)
    (M : α → SessionMaps Pt ℓ)
    (hCg : ∀ o ∈ support oa, SessCongrW WF Kc qep q (M o))
    (hAg : ∀ o ∈ support oa, SessAgreeW WF Kc qep q (M o) (dslMaps q
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep q)))
    (hP : ∀ o ∈ support oa, SessPres Kc qep q (dslMaps q
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep q)))
    (hR : ∀ X, Kc.sess X → Kc.sess (refuseCorrB0 X))
    (hKA : ∀ o ∈ support oa, Kc.sess (A o)) :
    𝒟[oa >>= fun o =>
        CryptoGames.SM.gameR
          (sessionSchemeFixedSpk
            (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) (ida o) (idb o)) ℓ (s o))
          3 qep (configRefuseEarlyBobCorr decT encT) (A o)].boolBias ≤
      sessionAdvantageMixAvgGMW C Dh encPt encT qep q δ oa ida idb s M A
        + 2 * sessionKemFailProb C K ℓ decT encT qep oa ida idb s A := by
  rw [sessionAdvantageMixAvgGMW_congrW (n := n) C encT hSlotWF hKcSlot oa ida idb Dh encPt M
    (fun o => dslMaps q
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep q))
    A hCg hAg hP hKA δ s hR]
  exact (boolBias_session_le_trackHalted_add_two_mul_sessionKemFailProb
      C K ℓ decT encT qep oa ida idb s A).trans
    (add_le_add (boolBias_gameRTrackHalted_session_mixAvg_mw_dsl_le ℓ C K Dh encPt encT decT
      hK hD hℓ hDh hX hdec hdum hz hker qep q hq32 δ hδ oa ida idb s A hA) le_rfl)

/-- **Multi-wire honest-send-coins `session_bias_le_GMW_of_agreeW_honestCoins`**. -/
theorem session_bias_le_GMW_of_agreeW_honestCoins (δ_spqr : ℝ≥0∞)
    (hδ : ∀ Q : Pt, 𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256))] {x | Dh.dh x Dh.base = Q} ≤ δ)
    (hSpqr : K.CorrectWith δ_spqr)
    {α : Type} (oa : ProbComp α) (ida idb : α → IdentityKey) (s : α → BitVec 256)
    (A : α → CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hA : ∀ o ∈ support oa, MakesAtMostQueries (A o) q)
    (hHC : ∀ o ∈ support oa, SMHonestSendCoins (A o))
    (WF : WFits Pt ℓ) (hSlotWF : slotMultiWireAnsFit ℓ WF.slot) (Kc : Classes Pt ℓ)
    (hKcSlot : ∀ X, Kc.slot X → ∃ X₀, AdvEqW WF.slot X X₀ ∧ AllGameQueries (slotQueryFit ℓ n) X₀)
    (M : α → SessionMaps Pt ℓ)
    (hCg : ∀ o ∈ support oa, SessCongrW WF Kc qep q (M o))
    (hAg : ∀ o ∈ support oa, SessAgreeW WF Kc qep q (M o) (dslMaps q
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep q)))
    (hP : ∀ o ∈ support oa, SessPres Kc qep q (dslMaps q
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep q)))
    (hR : ∀ X, Kc.sess X → Kc.sess (refuseCorrB0 X))
    (hKA : ∀ o ∈ support oa, Kc.sess (A o)) :
    𝒟[oa >>= fun o =>
        CryptoGames.SM.gameR
          (sessionSchemeFixedSpk
            (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) (ida o) (idb o)) ℓ (s o))
          3 qep (configRefuseEarlyBobCorr decT encT) (A o)].boolBias ≤
      sessionAdvantageMixAvgGMW C Dh encPt encT qep q δ oa ida idb s M A
        + 2 * (q : ℝ≥0∞) * δ_spqr := by
  rw [sessionAdvantageMixAvgGMW_congrW (n := n) C encT hSlotWF hKcSlot oa ida idb Dh encPt M
    (fun o => dslMaps q
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep q))
    A hCg hAg hP hKA δ s hR]
  have hTrack := boolBias_session_le_trackHalted_add_two_mul_q_mul_delta
    C K hK hSpqr ℓ decT encT qep q oa ida idb s A hA hHC
  rw [← mul_assoc] at hTrack
  exact hTrack.trans
    (add_le_add (boolBias_gameRTrackHalted_session_mixAvg_mw_dsl_le ℓ C K Dh encPt encT decT
      hK hD hℓ hDh hX hdec hdum hz hker qep q hq32 δ hδ oa ida idb s A hA) le_rfl)

end BiasGMW

/-! ## 3. Unconditional `RAMWidthOK` and `GameAdvRAMWithinAt` projections -/

theorem ramWidthOK_sessionRAMTimeMax_of_timeH {w ℓ qep q T_A n : ℕ}
    (hW : RAMWidthOK w (16 * sessionTimeH ℓ qep q T_A n) (sessionIOBound ℓ qep n)) :
    RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n := by
  have hStep : sessionRAMTimeMax ℓ qep q n ≤ sessionStepTimeMax ℓ qep q n :=
    ramTime_mono le_rfl le_rfl (by unfold sessionIOBound sessionGameAnsBound sessionAnsSlack; omega)
  exact ramWidthOK_mono (by unfold sessionTimeH; dsimp only; omega)
    (by unfold sessionIOBound sessionGameAnsBound sessionAnsSlack; omega) hW

theorem allGameQueriesFit_of_gameAdvRAMWithinAt {ℓ addrBound w n T_A q D_A : ℕ}
    {ansBudget : (SessGA ℓ).Domain → ℕ} {A : SessAdvA ℓ}
    (hA : GameAdvRAMWithinAt (SessGA ℓ) addrBound w n ansBudget T_A q D_A A) :
    AllGameQueriesFit n A := hA.2

/-! ## 4. Pre-composed linker obligations & Abstract Lemma 2 bridges -/

/-- **Pre-composed Session chain membership in `sessAbstractLeafPredsEqOn`** (at `D_sess`). -/
def SessionChainInLeafClasses {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (D_sess ℓ : ℕ)
    (D : (w n : ℕ) → RAMWordWindow w → SessionRAMFamily Pt) : Prop :=
  LawfulBitCodec Pt →
  (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
  ∀ (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idA idB : IdentityKey) (s : BitVec 256) (δ_dh : ℝ≥0∞),
    SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh →
  ∀ (qep q : ℕ), 2 * (q + 1) + 25002 < 2 ^ 32 →
  ∀ (w n T_A D_A : ℕ),
    let nIO := sessionIOBound ℓ qep n
    ∀ (hWin : RAMWordWindow w), sessionWireMin ≤ n →
    RAMWidthOK w (16 * sessionTimeH ℓ qep q T_A n) nIO →
    Fits w D_A →
    ∀ (A : SessAdvA ℓ),
      MakesAtMostQueries A q →
      GameAdvRAMWithinAt (SessGA ℓ) (4 * 2 ^ (w - 4)) w n (sessGameAnsBudget ℓ qep) T_A q D_A A →
      let T_H := sessionTimeH ℓ qep q T_A n
      let D_H := sessionDescH D_sess D_A
      let sP : SessPrimBundle ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
      let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
      SessMapsPurePreds idA idB qep q s
        (sessAbstractLeafPredsEqOn ℓ Pt sP w T_H D_H q (sessionPrimCap ℓ qep q))
        ((D w n hWin C K idA idB Dh encPt encT decT 0 qep q).toMaps P_args w q qep) A ∧
      ∃ (WF : Crypto → ℕ → ℕ → WFits Pt ℓ) (Kc : Crypto → ℕ → ℕ → Classes Pt ℓ),
        SessionRAMLinkWAbs ℓ w n WF (D w n hWin) Kc ∧
        slotMultiWireAnsFit ℓ (WF C qep q).slot ∧
        ∀ X, (Kc C qep q).slot X →
          ∃ X₀, AdvEqW (WF C qep q).slot X X₀ ∧ AllGameQueries (slotQueryFit ℓ n) X₀

/-- **Named link bundle for Abstract Lemma 2**. -/
structure SessionAbstractLinkHoles {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (D_sess ℓ : ℕ) : Prop where
  exists_family :
    ℓ < 10 ^ 6 →
    LawfulBitCodec Pt →
    (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
    ∃ (WF : ℕ → ℕ → Crypto → ℕ → ℕ → WFits Pt ℓ)
      (D : (w n : ℕ) → RAMWordWindow w → SessionRAMFamily Pt)
      (Kc : ℕ → ℕ → Crypto → ℕ → ℕ → Classes Pt ℓ),
      (∀ (w n : ℕ) (hWin : RAMWordWindow w),
        sessionWireMin ≤ n → SessionRAMLinkWAbs ℓ w n (WF w n) (D w n hWin) (Kc w n)) ∧
      SessionChainInLeafClasses D_sess ℓ D

/-- **Abstract Lemma 2 (`SessionSecureAbstractAt D_sess ℓ`) from a concrete family `D`**. -/
theorem sessionSecureAbstractAt_of_family {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (D_sess ℓ : ℕ)
    (WF : ℕ → ℕ → Crypto → ℕ → ℕ → WFits Pt ℓ)
    (D : (w n : ℕ) → RAMWordWindow w → SessionRAMFamily Pt)
    (Kc : ℕ → ℕ → Crypto → ℕ → ℕ → Classes Pt ℓ)
    (_hLink : ℓ < 10 ^ 6 → LawfulBitCodec Pt →
      (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
      ∀ (w n : ℕ) (hWin : RAMWordWindow w),
        sessionWireMin ≤ n → SessionRAMLinkWAbs ℓ w n (WF w n) (D w n hWin) (Kc w n))
    (hLeaf : SessionChainInLeafClasses D_sess ℓ D) :
    SessionSecureAbstractAt (Pt := Pt) D_sess ℓ := by
  intro hLaw hPtFixed C K Dh encPt encT decT idA idB s δ_dh δ_spqr hOK hSpqr qep q hq32 w n T_A D_A
    _nIO hWin hnMin hW hFitsDA A hAq hHC hARAM
  obtain ⟨k, hk512, hk⟩ := hPtFixed
  have hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := fun p => (hk p).le.trans hk512
  have hWRAM := ramWidthOK_sessionRAMTimeMax_of_timeH hW
  let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
  let R₀ := D w n hWin C K idA idB Dh encPt encT decT 0 qep q
  have hInjEncT : Function.Injective encT := fun a b hab =>
    Option.some.inj ((hOK.dec_enc a).symm.trans (hab ▸ hOK.dec_enc b))
  obtain ⟨hPure, WF', Kc', hL', hSlotWF', hKcSlot'⟩ := hLeaf hLaw ⟨k, hk512, hk⟩ C K Dh encPt encT
    decT idA idB s δ_dh hOK qep q hq32 w n T_A D_A hWin hnMin hW hFitsDA A hAq hARAM
  have hBias := session_bias_le_GMW_of_agreeW_honestCoins ℓ n C K Dh encPt encT decT
    hOK.encaps1_total hOK.sym_roundtrip hOK.plain_bound hOK.dh_commutes hOK.x25519_realizes
    hOK.dec_enc hOK.enc_ne_dummy hOK.dh_zero hOK.dh_ker_uniform qep q hq32 δ_dh δ_spqr
    hOK.dh_base_coll hSpqr (pure ()) (fun _ => idA) (fun _ => idB) (fun _ => s) (fun _ => A)
    (fun _ _ => hAq) (fun _ _ => hHC) (WF' C qep q) hSlotWF' (Kc' C qep q) hKcSlot'
    (fun _ => R₀.toMaps P_args w q qep)
    (fun _ _ => hL'.congr C K idA idB Dh encPt encT decT qep q hOK.plain_bound hq32 hWRAM)
    (fun _ _ => hL'.agree C K idA idB Dh encPt encT decT qep q hInjEncT hOK.plain_bound hq32 hWRAM)
    (fun _ _ => hL'.pres C K idA idB Dh encPt encT decT qep q hOK.plain_bound hq32 hWRAM)
    (hL'.refuse C qep q) (fun _ _ => hL'.adv C qep q A hAq hARAM.2)
  simp only [pure_bind] at hBias
  let sP : SessPrimBundle ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
  have hCollapse := sessionAdvantageMixAvgGMW_toMaps_pure_le C Dh encPt encT R₀ P_args w qep q δ_dh
    idA idB s A
    (sessAbstractLeafPredsEqOn ℓ Pt sP w (sessionTimeH ℓ qep q T_A n) (sessionDescH D_sess D_A) q
      (sessionPrimCap ℓ qep q))
    (toScalarVals (evalSessInSecs ℓ Pt sP qep q w (sessionTimeH ℓ qep q T_A n)
      (sessionDescH D_sess D_A) (sessionPrimCap ℓ qep q)))
    hPure
    (sessLeafPredsBounded_evalSessInSecs_eqOn ℓ Pt hPtLe sP qep q w (sessionTimeH ℓ qep q T_A n)
      (sessionDescH D_sess D_A) (sessionPrimCap ℓ qep q))
  exact hBias.trans (add_le_add hCollapse le_rfl)

/-- **Abstract Word-RAM Session Security (Lemma 2, `SessionSecureAbstract ℓ`)**. -/
theorem sessionSecureAbstract_of_ramLink {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (ℓ : ℕ)
    (hHoles : SessionAbstractLinkHoles (Pt := Pt) sessionAdviceBudget ℓ) :
    SessionSecureAbstract (Pt := Pt) ℓ := by
  by_cases hℓ : ℓ < 10 ^ 6
  · intro hLaw hPtFixed
    obtain ⟨WF, D, Kc, hLink, hLeaf⟩ := hHoles.exists_family hℓ hLaw hPtFixed
    exact sessionSecureAbstractAt_of_family sessionAdviceBudget ℓ WF D Kc (fun _ _ _ => hLink) hLeaf
      hLaw hPtFixed
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ hOK; exact absurd hOK.plain_bound hℓ

end Computational.Proofs.WordRAM.Session.AbstractBridge

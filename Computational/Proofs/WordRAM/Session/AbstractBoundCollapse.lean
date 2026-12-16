/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.Session.HeadlineRAM
public import Computational.Specifications.Session.MultiWireDefs
import Computational.Proofs.SessionCostedDF
import Computational.Proofs.WordRAM.Form1.SessionMapsCaps

/-!
# Algebraic & Measure Collapse from `sessionAdvantageBoundG` to Scalar `InSec*` Bounds

Untrusted, proofs only. Bridges the Form-1 map-parameterized Session bound `sessionAdvantageBoundG`
to the closed-form scalar `sessionBoundScalar` (`sessionAbstractBound` in `HeadlineAbstract.lean`):
epoch/slot index bounds, single-context (`oa = pure x`) collapse, general-`oa` multi-wire collapse
(`sessionAdvantageMixAvgGMW_le_of_preds`, `sessionAdvantageMixAvgGMW_toMaps_pure_le`), and `ramTime`
/ `RAMWidthOK` monotonicity.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open scoped BigOperators ENNReal
open CryptoGames (MACScheme PRFPRNG WireAEAD)
open CryptoGames.CKA (DHFun advantage dhScheme)
open CryptoGames.FSAEAD.Thm5 (isLookaheadHop slotToHybridHopIndex)
open CryptoGames.LibsignalSM (Fig8Adv)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey SignalMessageProtoCodec)
open CryptoGames.Ratchet (expandPRG extractPRF rootPRNG)
open CryptoGames.Ratchet.LibsignalInst (MultiSlotIdsSpec lChainPRG lMultiWireRedOfIds lSaltPRF32
  lWire macForgeryProb prependIdsSlot)
open CryptoGames.Ratchet.LibsignalSim (rootKdfAsPrg spuriousStepTerm)
open CryptoGames.SM (admissibleLastLeakGuesses)
open CryptoGames.SM.Construction (healEpoch)
open CryptoVerification.E2E (Bytes CkaAdv Fig8AdvDF FsMaps PrngAdv PtPrfAdv SaltPrfAdv SessAdv
  SessionMaps WireAdv epoch0ChainForgeryTerm eps0IdealUnit fig8MixShortAuthV1G fig8MixShortPrivV1G
  fsAeadAuthMixtureCompBoundG fsRatchetCostBudgetN hop2CreateCollTerm lintegral_congr_of_support
  prefixAdvAvg prefixPrfAvg prefixPrgAvg prefixWireAvg ratchetCostBudgetN ratchetFsAdapterBudgetN
  refineConst spkSwapCreationPointHitTerm spkSwapHiddenScalarGuessTerm spkSwapHybridCount
  spkSwapSpuriousStepTerm)
open CryptoVerification.E2E.RAM (SessPrimArgs SessionRAMReds runAdv_isQueryBoundP)
open CryptoVerification.E2E.RefuseB0 (refuseCorrB0)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSession (FsAdv fsSlotCount macForgeryTerm)
open MainSecurity (BitCodec RAMWidthOK)
open MainSecurity.RAMBound (ramTime)
open MeasureTheory (lintegral lintegral_const)

namespace Computational.Proofs.WordRAM.Session.AbstractBoundCollapse

/-! ## 1. Epoch and FS-AEAD slot index range lemmas -/

theorem healEpoch_le_of_mem_admissibleLastLeakGuesses {Δ tStar N : ℕ} (hΔ : 2 ≤ Δ) (ht : tStar ≤ N)
    {tL : Option ℕ} (h : tL ∈ admissibleLastLeakGuesses Δ tStar) : healEpoch tL ≤ N := by
  simp only [admissibleLastLeakGuesses, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at h
  rcases h with rfl | ⟨l, hl, rfl⟩
  · simp [healEpoch]
  · simp only [healEpoch]; omega

theorem slotToHybridHopIndex_div_two_lt {qR j : ℕ} (hj : j < fsSlotCount qR) :
    slotToHybridHopIndex qR j / 2 < fsSlotCount qR := by
  unfold fsSlotCount at hj ⊢; unfold slotToHybridHopIndex; split_ifs <;> omega

/-! ## 2. Single-context (`oa = pure x`) collapse lemmas -/

@[simp] theorem prefixPrgAvg_pure {α R : Type} (x : α) (D : α → PRGScheme.PRGAdversary R) :
    prefixPrgAvg (pure x) D = D x := funext fun _ => by simp [prefixPrgAvg]

@[simp] theorem prefixPrfAvg_pure {α Input Tag : Type} (x : α)
    (D : α → MACScheme.PRFAdversary Input Tag) :
    prefixPrfAvg (pure x) D = D x := by simp [prefixPrfAvg]

@[simp] theorem prefixWireAvg_pure {α AD H M M' T : Type} (x : α)
    (A : α → WireAEAD.WireAdversary AD H M M' T) :
    prefixWireAvg (pure x) A = A x := by simp [prefixWireAvg]

@[simp] theorem prefixAdvAvg_pure {ι : Type} {spec : OracleSpec ι} {α β : Type} (x : α)
    (D : α → OracleComp (unifSpec + spec) β) :
    prefixAdvAvg (pure x) D = D x := by simp [prefixAdvAvg]

theorem lintegral_evalDist_pure_top {α : Type} (x : α) (f : α → ℝ≥0∞) :
    (letI : MeasurableSpace α := ⊤; ∫⁻ o, f o ∂𝒟[(pure x : ProbComp α)]) = f x := by
  let _ : MeasurableSpace α := ⊤
  exact (lintegral_congr_of_support (pure x : ProbComp α) f (fun _ => f x)
    fun o ho => by simp at ho; subst ho; rfl).trans (by simp [lintegral_const])

private theorem addL {a₁ a₂ b₁ b₂ : ℝ≥0∞} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) : a₁ + b₁ ≤ a₂ + b₂ :=
  add_le_add ha hb

private theorem mulL (c : ℝ≥0∞) {a₁ a₂ : ℝ≥0∞} (ha : a₁ ≤ a₂) : c * a₁ ≤ c * a₂ :=
  mul_le_mul_of_nonneg_left ha zero_le

private theorem sumL {ι : Type} (s : Finset ι) {f g : ι → ℝ≥0∞}
    (h : ∀ i ∈ s, f i ≤ g i) : ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i := Finset.sum_le_sum h

/-! ## 3. Scalar bound combinations matching `HeadlineAbstract` definitionally -/

/-- 8-field scalar insecurity tuple matching `Abstract.SessInSecValues`. -/
structure SessScalarVals where
  cka : ℝ≥0∞
  prng : ℝ≥0∞
  chainPrg : ℝ≥0∞
  saltPrf : ℝ≥0∞
  multiWireOtcca : ℝ≥0∞
  rootPrg : ℝ≥0∞
  extractPrf : ℝ≥0∞
  expandPrg : ℝ≥0∞

@[expose] noncomputable def fsSlotScalar (qR : ℕ) (E : SessScalarVals) : ℝ≥0∞ :=
  (∑ _k ∈ Finset.range (fsSlotCount qR), (E.chainPrg + 2 * E.saltPrf)) + 2 * E.multiWireOtcca

@[expose] noncomputable def fsPrivScalar (C : Crypto) (qR qd : ℕ) (E : SessScalarVals) : ℝ≥0∞ :=
  2 * fsSlotScalar qR E + 4 * ((qd : ℝ≥0∞) * macForgeryProb C.F)

@[expose] noncomputable def hiddenSaltScalar {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (qep q : ℕ) (δ : ℝ≥0∞)
    (E : SessScalarVals) : ℝ≥0∞ :=
  let qR := min (2 * q) (q + 2)
  (∑ _t ∈ Finset.Ico 2 ((qep + 1) + 2),
      (E.cka + E.prng + (∑ _j ∈ Finset.range q, fsSlotScalar qR E) + 2 * macForgeryTerm C q)) +
    (∑ _t ∈ Finset.Ico 3 ((qep + 1) + 2),
      (E.cka + E.prng + (∑ _j ∈ Finset.range q, fsSlotScalar qR E) + 2 * macForgeryTerm C q)) +
    (∑ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∑ _par ∈ ({false, true} : Finset Bool),
      (E.cka +
        (∑ _t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
          (E.prng + (∑ _j ∈ Finset.range q, 2 * fsSlotScalar qR E))) +
        4 * macForgeryTerm C q)) +
    spuriousStepTerm C.F encPt Dh q qep +
    (qep + 1) * (qep + 2) * δ

@[expose] noncomputable def fig8AuthScalar (C : Crypto) (qep q : ℕ) (E : SessScalarVals) : ℝ≥0∞ :=
  let qR := min (2 * q) (q + 2)
  2 * ∑ tL ∈ admissibleLastLeakGuesses (2 + 1) ((qep + 1) + 1),
    (E.cka +
      (∑ _t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
        (2 * E.prng + ∑ _j ∈ Finset.range (q + 1), fsSlotScalar qR E)) +
      8 * macForgeryTerm C q)

@[expose] noncomputable def fig8PrivScalar (C : Crypto) (qep q : ℕ) (E : SessScalarVals) : ℝ≥0∞ :=
  let qR := min (2 * q) (q + 2)
  2 * ∑ i ∈ Finset.range ((qep + 1) + 1),
    ((∑ _tL ∈ admissibleLastLeakGuesses (2 + 1) i, (2 * E.cka + 2 * E.cka + 2 * E.prng)) +
      fsPrivScalar C qR q E + 2 * fsPrivScalar C qR q E)

@[expose] noncomputable def sessionBoundScalar {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (qep q : ℕ) (δ : ℝ≥0∞) (E : SessScalarVals) : ℝ≥0∞ :=
  (2 * fig8AuthScalar C qep q E +
      fig8PrivScalar C qep q E +
      2 * refineConst C Dh encPt q qep δ +
      2 * (E.rootPrg + q * eps0IdealUnit C.F) +
      2 * hiddenSaltScalar C Dh encPt qep q δ E +
      2 * E.rootPrg) +
    2 * E.extractPrf + 2 * E.extractPrf +
    2 * (epoch0ChainForgeryTerm C.F q +
      (∑ _j ∈ Finset.range spkSwapHybridCount, (E.expandPrg + E.extractPrf)) +
      hop2CreateCollTerm Dh q + spkSwapSpuriousStepTerm C.F q +
      spkSwapCreationPointHitTerm Dh q + spkSwapHiddenScalarGuessTerm Dh q)

/-! ## 4. General-`oa` multi-wire bounds & component collapse lemmas -/

/-- Leaf adversary class predicates for the 8 Session assumptions. -/
structure SessLeafPreds (Pt : Type) (ℓ : ℕ) where
  cka : CkaAdv Pt → Prop
  prng : PrngAdv Pt → Prop
  chainPrg : PRGScheme.PRGAdversary (BitVec 256 × BitVec 256) → Prop
  saltPrf : SaltPrfAdv → Prop
  multiWireOtcca : OracleComp (unifSpec + MultiSlotIdsSpec Pt ℓ) Bool → Prop
  rootPrg : PRGScheme.PRGAdversary (BitVec 256 × BitVec 256) → Prop
  extractPrf : PtPrfAdv Pt → Prop
  expandPrg : PRGScheme.PRGAdversary (BitVec 256 × BitVec 256) → Prop

/-- `E` upper-bounds every leaf advantage in `P` at the `evalSessInSecs` ranges. -/
structure SessLeafPredsBounded {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ : ℕ}
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (qep q : ℕ) (P : SessLeafPreds Pt ℓ) (E : SessScalarVals) : Prop where
  cka_le : ∀ h_ep ≤ qep + 2, ∀ B : CkaAdv Pt,
    CryptoGames.CKA.MakesAtMostQueries B (2 + 2 * q) → P.cka B →
      advantage (dhScheme Dh) 1 h_ep B ≤ E.cka
  prng_le : ∀ B : PrngAdv Pt,
    CryptoGames.PRFPRNG.MakesAtMostQueries B (min (2 + 2 * q) (q + 3)) → P.prng B →
      PRFPRNG.advantage (rootPRNG C.F encPt) B ≤ E.prng
  chainPrg_le : ∀ idx < fsSlotCount (min (2 * q) (q + 2)),
    ∀ B : PRGScheme.PRGAdversary (BitVec 256 × BitVec 256), P.chainPrg B →
      (lChainPRG C.F idx).prgAdvantage B ≤ E.chainPrg
  saltPrf_le : ∀ B : SaltPrfAdv, P.saltPrf B → (lSaltPRF32 C.F).prfAdvantage B ≤ E.saltPrf
  multiWireOtcca_le : ∀ B : OracleComp (unifSpec + MultiSlotIdsSpec Pt ℓ) Bool,
    P.multiWireOtcca B →
      (lWire C protoSignalCodec ℓ).multiWireOtccaAdvantage
        (lMultiWireRedOfIds C protoSignalCodec ℓ encT B) ≤ E.multiWireOtcca
  rootPrg_le : ∀ B : PRGScheme.PRGAdversary (BitVec 256 × BitVec 256), P.rootPrg B →
    (rootKdfAsPrg C.F (encPt 0)).prgAdvantage B ≤ E.rootPrg
  extractPrf_le : ∀ B : PtPrfAdv Pt, P.extractPrf B →
    (extractPRF C.F encPt).prfAdvantage B ≤ E.extractPrf
  expandPrg_le : ∀ B : PRGScheme.PRGAdversary (BitVec 256 × BitVec 256), P.expandPrg B →
    (expandPRG C.F).prgAdvantage B ≤ E.expandPrg

/-- Plain-map multi-wire FS-AEAD per-session authentication mixture bound. -/
@[expose] noncomputable def fsAeadAuthMixtureCompBoundGMW {Pt : Type} [DecidableEq Pt] {ℓ : ℕ}
    {α : Type} (C : Crypto) (codec : SignalMessageProtoCodec) (encT : Pt → PublicKey)
    (oa : ProbComp α) (ida idb : α → IdentityKey) (qR : ℕ)
    (M : α → FsMaps Pt ℓ) (A : Bool → Bool → α → FsAdv Pt ℓ) : ℝ≥0∞ :=
  (∑ j ∈ Finset.range (fsSlotCount qR),
    let m := slotToHybridHopIndex qR j
    let la := isLookaheadHop m
    ((lChainPRG C.F (m / 2)).prgAdvantage
        (prefixPrgAvg oa fun o => (M o).prgRedAuth m ((M o).pubRed (A false la o))) +
      2 * (lSaltPRF32 C.F).prfAdvantage
        (prefixPrfAvg oa fun o =>
          (M o).lSaltRed ((M o).slotSaltRed m ((M o).multiRedAuth la ((M o).pubRed (A false la o))))))) +
    ((lWire C codec ℓ).multiWireOtccaAdvantage
        (lMultiWireRedOfIds C codec ℓ encT
          (prefixAdvAvg oa fun o =>
            prependIdsSlot (ida o, idb o) ((M o).multiRedAuth false ((M o).pubRed (A true false o))))) +
      (lWire C codec ℓ).multiWireOtccaAdvantage
        (lMultiWireRedOfIds C codec ℓ encT
          (prefixAdvAvg oa fun o =>
            prependIdsSlot (ida o, idb o) ((M o).multiRedAuth true ((M o).pubRed (A true true o))))))

/-- Plain-map multi-wire FS-AEAD privacy mixture bound. -/
@[expose] noncomputable def fsAeadMixtureBoundGMW {Pt : Type} [DecidableEq Pt] {ℓ : ℕ} {α : Type}
    (C : Crypto) (codec : SignalMessageProtoCodec) (encT : Pt → PublicKey)
    (oa : ProbComp α) (ida idb : α → IdentityKey) (qR qd : ℕ)
    (M : α → FsMaps Pt ℓ) (A : α → FsAdv Pt ℓ) : ℝ≥0∞ :=
  2 * ((∑ j ∈ Finset.range (fsSlotCount qR),
        let m := slotToHybridHopIndex qR j
        let la := isLookaheadHop m
        ((lChainPRG C.F (m / 2)).prgAdvantage
            (prefixPrgAvg oa fun o => (M o).prgRedZero m ((M o).pubRed (A o))) +
          2 * (lSaltPRF32 C.F).prfAdvantage
            (prefixPrfAvg oa fun o =>
              (M o).lSaltRed ((M o).slotSaltRed m ((M o).multiRed la ((M o).pubRed (A o))))))) +
      ((lWire C codec ℓ).multiWireOtccaAdvantage
          (lMultiWireRedOfIds C codec ℓ encT
            (prefixAdvAvg oa fun o =>
              prependIdsSlot (ida o, idb o) ((M o).multiRed false ((M o).pubRed (A o))))) +
        (lWire C codec ℓ).multiWireOtccaAdvantage
          (lMultiWireRedOfIds C codec ℓ encT
            (prefixAdvAvg oa fun o =>
              prependIdsSlot (ida o, idb o) ((M o).multiRed true ((M o).pubRed (A o))))))) +
    4 * ((qd : ℝ≥0∞) * macForgeryProb C.F)

/-- Plain-map multi-wire Fig. 8 authentication mixture bound. -/
@[expose] noncomputable def fig8MixShortAuthV1GMW {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ℓ : ℕ} {α : Type} (Z : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (qep q : ℕ)
    (oa : ProbComp α) (ida idb : α → IdentityKey) (M : α → SessionMaps Pt ℓ)
    (A : α → SessAdv ℓ) : ℝ≥0∞ :=
  let qR := min (2 * q) (q + 2)
  let challAdv : α → Fig8Adv Pt ℓ := fun o => (M o).fig8.challSim ((M o).simFig8 (A o))
  2 * ∑ tL ∈ admissibleLastLeakGuesses (2 + 1) ((qep + 1) + 1),
    (advantage (dhScheme Dh) 1 (healEpoch tL)
        (prefixAdvAvg oa fun o => (M o).fig8.redCKAAuth tL (challAdv o)) +
      (∑ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
        (2 * PRFPRNG.advantage (rootPRNG Z.F encPt)
            (prefixAdvAvg oa fun o => (M o).fig8.redPRNGAuth tL t (challAdv o)) +
          ∑ j ∈ Finset.range (q + 1),
            fsAeadAuthMixtureCompBoundGMW Z protoSignalCodec encT oa ida idb qR (fun o => (M o).fs)
              (fun stage la o => (M o).fig8.redFSAuth stage la j tL t (challAdv o)))) +
      8 * macForgeryTerm Z q)

/-- Plain-map multi-wire Fig. 8 privacy mixture bound. -/
@[expose] noncomputable def fig8MixShortPrivV1GMW {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ℓ : ℕ} {α : Type} (Z : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (qep q : ℕ)
    (oa : ProbComp α) (ida idb : α → IdentityKey) (M : α → SessionMaps Pt ℓ)
    (A : α → SessAdv ℓ) : ℝ≥0∞ :=
  let qR := min (2 * q) (q + 2)
  let simAdv : α → Fig8Adv Pt ℓ := fun o => (M o).simFig8 (A o)
  2 * ∑ i ∈ Finset.range ((qep + 1) + 1),
    let privAdv : α → Fig8Adv Pt ℓ := fun o => (M o).fig8.privRedB i (simAdv o)
    ((∑ tL ∈ admissibleLastLeakGuesses (2 + 1) i,
        (2 * advantage (dhScheme Dh) 1 (healEpoch tL)
              (prefixAdvAvg oa fun o => (M o).fig8.redCKAPriv tL i (privAdv o)) +
          2 * advantage (dhScheme Dh) 1 (healEpoch tL)
              (prefixAdvAvg oa fun o => (M o).fig8.redCKAPrivU tL i (privAdv o)) +
          2 * PRFPRNG.advantage (rootPRNG Z.F encPt)
              (prefixAdvAvg oa fun o => (M o).fig8.redPRNGPriv tL i (privAdv o)))) +
      fsAeadMixtureBoundGMW Z protoSignalCodec encT oa ida idb qR q (fun o => (M o).fs)
        (fun o => (M o).fig8.redFSPriv i (privAdv o)) +
      2 * fsAeadMixtureBoundGMW Z protoSignalCodec encT oa ida idb qR q (fun o => (M o).fs)
        (fun o => (M o).fig8.redFSPrivCoin i (privAdv o)))

theorem fsAeadAuthMixtureCompBoundGMW_le {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ℓ : ℕ} {α : Type} (C : Crypto) (encT : Pt → PublicKey) (oa : ProbComp α)
    (ida idb : α → IdentityKey) (qR : ℕ) (E : SessScalarVals)
    (M : α → FsMaps Pt ℓ) (A : Bool → Bool → α → FsAdv Pt ℓ)
    (hChain : ∀ j ∈ Finset.range (fsSlotCount qR),
      let m := slotToHybridHopIndex qR j
      let la := isLookaheadHop m
      (lChainPRG C.F (m / 2)).prgAdvantage
        (prefixPrgAvg oa fun o => (M o).prgRedAuth m ((M o).pubRed (A false la o))) ≤ E.chainPrg)
    (hSalt : ∀ j ∈ Finset.range (fsSlotCount qR),
      let m := slotToHybridHopIndex qR j
      let la := isLookaheadHop m
      (lSaltPRF32 C.F).prfAdvantage
        (prefixPrfAvg oa fun o =>
          (M o).lSaltRed ((M o).slotSaltRed m ((M o).multiRedAuth la ((M o).pubRed (A false la o))))) ≤
        E.saltPrf)
    (hWire : ∀ la : Bool,
      (lWire C protoSignalCodec ℓ).multiWireOtccaAdvantage
        (lMultiWireRedOfIds C protoSignalCodec ℓ encT
          (prefixAdvAvg oa fun o =>
            prependIdsSlot (ida o, idb o) ((M o).multiRedAuth la ((M o).pubRed (A true la o))))) ≤
        E.multiWireOtcca) :
    fsAeadAuthMixtureCompBoundGMW C protoSignalCodec encT oa ida idb qR M A ≤ fsSlotScalar qR E := by
  unfold fsAeadAuthMixtureCompBoundGMW fsSlotScalar
  exact addL (sumL _ fun j hj => addL (hChain j hj) (mulL 2 (hSalt j hj)))
    ((addL (hWire false) (hWire true)).trans_eq (two_mul _).symm)

theorem fsAeadMixtureBoundGMW_le {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ℓ : ℕ} {α : Type} (C : Crypto) (encT : Pt → PublicKey) (oa : ProbComp α)
    (ida idb : α → IdentityKey) (qR qd : ℕ) (E : SessScalarVals)
    (M : α → FsMaps Pt ℓ) (A : α → FsAdv Pt ℓ)
    (hChain : ∀ j ∈ Finset.range (fsSlotCount qR),
      (lChainPRG C.F (slotToHybridHopIndex qR j / 2)).prgAdvantage
        (prefixPrgAvg oa fun o =>
          (M o).prgRedZero (slotToHybridHopIndex qR j) ((M o).pubRed (A o))) ≤ E.chainPrg)
    (hSalt : ∀ j ∈ Finset.range (fsSlotCount qR),
      let m := slotToHybridHopIndex qR j
      let la := isLookaheadHop m
      (lSaltPRF32 C.F).prfAdvantage
        (prefixPrfAvg oa fun o =>
          (M o).lSaltRed ((M o).slotSaltRed m ((M o).multiRed la ((M o).pubRed (A o))))) ≤ E.saltPrf)
    (hWire : ∀ la : Bool,
      (lWire C protoSignalCodec ℓ).multiWireOtccaAdvantage
        (lMultiWireRedOfIds C protoSignalCodec ℓ encT
          (prefixAdvAvg oa fun o =>
            prependIdsSlot (ida o, idb o) ((M o).multiRed la ((M o).pubRed (A o))))) ≤
        E.multiWireOtcca) :
    fsAeadMixtureBoundGMW C protoSignalCodec encT oa ida idb qR qd M A ≤ fsPrivScalar C qR qd E := by
  unfold fsAeadMixtureBoundGMW fsPrivScalar fsSlotScalar
  exact addL (mulL 2 (addL (sumL _ fun j hj => addL (hChain j hj) (mulL 2 (hSalt j hj)))
    ((addL (hWire false) (hWire true)).trans_eq (two_mul _).symm))) le_rfl

/-- Shared core of `hiddenSaltMixAvgGMW` and legacy `hiddenSaltMixAvgG`. -/
@[expose] noncomputable def hiddenSaltMixAvgCore {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ℓ : ℕ} {α : Type} (Z : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (qep q : ℕ) (δ : ℝ≥0∞) (oa : ProbComp α) (M : α → SessionMaps Pt ℓ)
    (A : α → SessAdv ℓ) (macK uK : ℝ≥0∞)
    (fsAuth : (Bool → Bool → α → FsAdv Pt ℓ) → ℝ≥0∞) : ℝ≥0∞ :=
  let challAdvDF : α → Fig8AdvDF Pt ℓ := fun o => (M o).challSimDF ((M o).simDeliverForge (A o))
  (∑ t ∈ Finset.Ico 2 ((qep + 1) + 2),
      let tL : Option ℕ := some (t - 2)
      (advantage (dhScheme Dh) 1 (healEpoch tL)
          (prefixAdvAvg oa fun o => (M o).B_cka tL t (challAdvDF o)) +
        PRFPRNG.advantage (rootPRNG Z.F encPt)
          (prefixAdvAvg oa fun o => (M o).B_prng tL t (challAdvDF o)) +
        (∑ j ∈ Finset.range q,
          fsAuth (fun stage la o => (M o).B_fs stage la j tL t (challAdvDF o))) +
        macK * macForgeryTerm Z q)) +
    (∑ t ∈ Finset.Ico 3 ((qep + 1) + 2),
      let tL : Option ℕ := some (t - 3)
      (advantage (dhScheme Dh) 1 (healEpoch tL)
          (prefixAdvAvg oa fun o => (M o).B_cka tL t (challAdvDF o)) +
        PRFPRNG.advantage (rootPRNG Z.F encPt)
          (prefixAdvAvg oa fun o => (M o).B_prng tL t (challAdvDF o)) +
        (∑ j ∈ Finset.range q,
          fsAuth (fun stage la o => (M o).B_fs stage la j tL t (challAdvDF o))) +
        macK * macForgeryTerm Z q)) +
    (∑ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∑ par ∈ ({false, true} : Finset Bool),
      (advantage (dhScheme Dh) 1 (healEpoch tL)
          (prefixAdvAvg oa fun o => (M o).B_cka_u tL par (challAdvDF o)) +
        (∑ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
          (PRFPRNG.advantage (rootPRNG Z.F encPt)
              (prefixAdvAvg oa fun o => (M o).B_prng_u tL par t (challAdvDF o)) +
            (∑ j ∈ Finset.range q,
              uK * fsAuth (fun stage la o => (M o).B_fs_u stage la j tL par t (challAdvDF o))))) +
        4 * macForgeryTerm Z q)) +
    spuriousStepTerm Z.F encPt Dh q qep +
    (qep + 1) * (qep + 2) * δ

/-- Shared core of `sessionAdvantageMixAvgGMW` and legacy `sessionAdvantageMixAvgG`. -/
@[expose] noncomputable def sessionAdvantageMixAvgCore {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ℓ : ℕ} {α : Type} (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (qep q : ℕ) (δ : ℝ≥0∞) (oa : ProbComp α) (s : α → BitVec 256)
    (M : α → SessionMaps Pt ℓ) (A : α → SessAdv ℓ) (authT privT hidT : ℝ≥0∞) : ℝ≥0∞ :=
  (2 * authT + privT + 2 * refineConst C Dh encPt q qep δ +
      2 * ((rootKdfAsPrg C.F (encPt 0)).prgAdvantage
            (prefixPrgAvg oa fun o => (M o).epoch0Red (refuseCorrB0 (A o))) +
          q * eps0IdealUnit C.F) +
      2 * hidT +
      2 * (rootKdfAsPrg C.F (encPt 0)).prgAdvantage
          (prefixPrgAvg oa fun o => (M o).uniformStartRed (refuseCorrB0 (A o)))) +
    2 * (extractPRF C.F encPt).prfAdvantage
        (prefixPrfAvg oa (fun o => (M o).spk.spkLeakRed (s o) (A o))) +
    2 * (extractPRF C.F encPt).prfAdvantage
        (prefixPrfAvg oa (fun o =>
          (M o).spk.spkLeakRedU (fun x => (M o).spk.spkLeakRed x (A o)))) +
    2 * (epoch0ChainForgeryTerm C.F q +
      (∑ j ∈ Finset.range spkSwapHybridCount,
        ((expandPRG C.F).prgAdvantage
            (prefixPrgAvg oa (fun o => (M o).spk.hop2PrgRedK j (s o) (A o))) +
          (extractPRF C.F encPt).prfAdvantage
            (prefixPrfAvg oa (fun o => (M o).spk.hop2PrfRedK j (s o) (A o))))) +
      hop2CreateCollTerm Dh q + spkSwapSpuriousStepTerm C.F q +
      spkSwapCreationPointHitTerm Dh q + spkSwapHiddenScalarGuessTerm Dh q)

/-- Plain-map multi-wire mixture-averaged `DeliverForge` (`hiddenSalt`) bound. -/
@[expose] noncomputable def hiddenSaltMixAvgGMW {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ℓ : ℕ} {α : Type} (Z : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (qep q : ℕ) (δ : ℝ≥0∞) (oa : ProbComp α)
    (ida idb : α → IdentityKey) (M : α → SessionMaps Pt ℓ) (A : α → SessAdv ℓ) : ℝ≥0∞ :=
  hiddenSaltMixAvgCore Z Dh encPt qep q δ oa M A 2 2
    (fsAeadAuthMixtureCompBoundGMW Z protoSignalCodec encT oa ida idb (min (2 * q) (q + 2))
      (fun o => (M o).fs))

/-- Plain-map multi-wire mixture-averaged Session bound. -/
@[expose] noncomputable def sessionAdvantageMixAvgGMW {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ℓ : ℕ} {α : Type} (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (qep q : ℕ) (δ : ℝ≥0∞) (oa : ProbComp α)
    (ida idb : α → IdentityKey) (s : α → BitVec 256)
    (M : α → SessionMaps Pt ℓ) (A : α → SessAdv ℓ) : ℝ≥0∞ :=
  sessionAdvantageMixAvgCore C Dh encPt qep q δ oa s M A
    (fig8MixShortAuthV1GMW C Dh encPt encT qep q oa ida idb M (fun o => refuseCorrB0 (A o)))
    (fig8MixShortPrivV1GMW C Dh encPt encT qep q oa ida idb M (fun o => refuseCorrB0 (A o)))
    (hiddenSaltMixAvgGMW C Dh encPt encT qep q δ oa ida idb M (fun o => refuseCorrB0 (A o)))

/-- Legacy scalarized per-slot wire mixture-averaged `DeliverForge` bound. -/
@[expose] noncomputable def hiddenSaltMixAvgG {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ℓ : ℕ} {α : Type} (Z : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (qep q : ℕ) (δ : ℝ≥0∞) (oa : ProbComp α) (M : α → SessionMaps Pt ℓ)
    (A : α → SessAdv ℓ) : ℝ≥0∞ :=
  hiddenSaltMixAvgCore Z Dh encPt qep q δ oa M A 4 1
    (fsAeadAuthMixtureCompBoundG Z protoSignalCodec oa (min (2 * q) (q + 2)) (fun o => (M o).fs))

/-- Legacy scalarized per-slot wire mixture-averaged `sessionAdvantageBoundG`. -/
@[expose] noncomputable def sessionAdvantageMixAvgG {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ℓ : ℕ} {α : Type} (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (qep q : ℕ) (δ : ℝ≥0∞) (oa : ProbComp α) (s : α → BitVec 256)
    (M : α → SessionMaps Pt ℓ) (A : α → SessAdv ℓ) : ℝ≥0∞ :=
  sessionAdvantageMixAvgCore C Dh encPt qep q δ oa s M A
    (fig8MixShortAuthV1G C Dh encPt qep q oa M (fun o => refuseCorrB0 (A o)))
    (fig8MixShortPrivV1G C Dh encPt qep q oa M (fun o => refuseCorrB0 (A o)))
    (hiddenSaltMixAvgG C Dh encPt qep q δ oa M (fun o => refuseCorrB0 (A o)))

/-- General-`oa` FS-AEAD auth-slot mixture membership in `P`. -/
@[expose] def FsSlotAuthMixInPreds {Pt : Type} {ℓ : ℕ} {α : Type} (oa : ProbComp α)
    (ida idb : α → IdentityKey) (qR : ℕ) (P : SessLeafPreds Pt ℓ) (M : α → FsMaps Pt ℓ)
    (A : Bool → Bool → α → FsAdv Pt ℓ) : Prop :=
  (∀ j ∈ Finset.range (fsSlotCount qR),
    let m := slotToHybridHopIndex qR j
    let la := isLookaheadHop m
    P.chainPrg (prefixPrgAvg oa fun o => (M o).prgRedAuth m ((M o).pubRed (A false la o))) ∧
      P.saltPrf (prefixPrfAvg oa fun o =>
        (M o).lSaltRed ((M o).slotSaltRed m ((M o).multiRedAuth la ((M o).pubRed (A false la o)))))) ∧
  (∀ la : Bool,
    P.multiWireOtcca (prefixAdvAvg oa fun o =>
      prependIdsSlot (ida o, idb o) ((M o).multiRedAuth la ((M o).pubRed (A true la o)))))

/-- General-`oa` FS-AEAD priv-slot mixture membership in `P`. -/
@[expose] def FsPrivMixInPreds {Pt : Type} {ℓ : ℕ} {α : Type} (oa : ProbComp α)
    (ida idb : α → IdentityKey) (qR : ℕ) (P : SessLeafPreds Pt ℓ) (M : α → FsMaps Pt ℓ)
    (A : α → FsAdv Pt ℓ) : Prop :=
  (∀ j ∈ Finset.range (fsSlotCount qR),
    let m := slotToHybridHopIndex qR j
    let la := isLookaheadHop m
    P.chainPrg (prefixPrgAvg oa fun o => (M o).prgRedZero m ((M o).pubRed (A o))) ∧
      P.saltPrf (prefixPrfAvg oa fun o =>
        (M o).lSaltRed ((M o).slotSaltRed m ((M o).multiRed la ((M o).pubRed (A o)))))) ∧
  (∀ la : Bool,
    P.multiWireOtcca (prefixAdvAvg oa fun o =>
      prependIdsSlot (ida o, idb o) ((M o).multiRed la ((M o).pubRed (A o)))))

/-- General-`oa` mixture leaf membership obligations for `sessionAdvantageMixAvgGMW`. -/
structure SessMixMapsInPreds {Pt : Type} {ℓ : ℕ} {α : Type} (oa : ProbComp α)
    (ida idb : α → IdentityKey) (qep q : ℕ) (s : α → BitVec 256) (P : SessLeafPreds Pt ℓ)
    (M : α → SessionMaps Pt ℓ) (A : α → SessAdv ℓ) : Prop where
  fig8Auth :
    let qR := min (2 * q) (q + 2)
    let challAdv : α → Fig8Adv Pt ℓ := fun o => (M o).fig8.challSim ((M o).simFig8 (refuseCorrB0 (A o)))
    ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) ((qep + 1) + 1),
      (CryptoGames.CKA.MakesAtMostQueries
          (prefixAdvAvg oa fun o => (M o).fig8.redCKAAuth tL (challAdv o)) (2 + 2 * q) ∧
        P.cka (prefixAdvAvg oa fun o => (M o).fig8.redCKAAuth tL (challAdv o))) ∧
      ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
        (CryptoGames.PRFPRNG.MakesAtMostQueries
            (prefixAdvAvg oa fun o => (M o).fig8.redPRNGAuth tL t (challAdv o))
            (min (2 + 2 * q) (q + 3)) ∧
          P.prng (prefixAdvAvg oa fun o => (M o).fig8.redPRNGAuth tL t (challAdv o))) ∧
        ∀ j ∈ Finset.range (q + 1),
          FsSlotAuthMixInPreds oa ida idb qR P (fun o => (M o).fs)
            (fun stage la o => (M o).fig8.redFSAuth stage la j tL t (challAdv o))
  fig8Priv :
    let qR := min (2 * q) (q + 2)
    let simAdv : α → Fig8Adv Pt ℓ := fun o => (M o).simFig8 (refuseCorrB0 (A o))
    ∀ i ∈ Finset.range ((qep + 1) + 1),
      let privAdv : α → Fig8Adv Pt ℓ := fun o => (M o).fig8.privRedB i (simAdv o)
      (∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i,
        (CryptoGames.CKA.MakesAtMostQueries
            (prefixAdvAvg oa fun o => (M o).fig8.redCKAPriv tL i (privAdv o)) (2 + 2 * q) ∧
          P.cka (prefixAdvAvg oa fun o => (M o).fig8.redCKAPriv tL i (privAdv o))) ∧
        (CryptoGames.CKA.MakesAtMostQueries
            (prefixAdvAvg oa fun o => (M o).fig8.redCKAPrivU tL i (privAdv o)) (2 + 2 * q) ∧
          P.cka (prefixAdvAvg oa fun o => (M o).fig8.redCKAPrivU tL i (privAdv o))) ∧
        (CryptoGames.PRFPRNG.MakesAtMostQueries
            (prefixAdvAvg oa fun o => (M o).fig8.redPRNGPriv tL i (privAdv o))
            (min (2 + 2 * q) (q + 3)) ∧
          P.prng (prefixAdvAvg oa fun o => (M o).fig8.redPRNGPriv tL i (privAdv o)))) ∧
      FsPrivMixInPreds oa ida idb qR P (fun o => (M o).fs)
        (fun o => (M o).fig8.redFSPriv i (privAdv o)) ∧
      FsPrivMixInPreds oa ida idb qR P (fun o => (M o).fs)
        (fun o => (M o).fig8.redFSPrivCoin i (privAdv o))
  hiddenSalt2 :
    let qR := min (2 * q) (q + 2)
    let challAdvDF : α → Fig8AdvDF Pt ℓ := fun o =>
      (M o).challSimDF ((M o).simDeliverForge (refuseCorrB0 (A o)))
    ∀ t ∈ Finset.Ico 2 ((qep + 1) + 2),
      let tL := some (t - 2)
      (CryptoGames.CKA.MakesAtMostQueries
          (prefixAdvAvg oa fun o => (M o).B_cka tL t (challAdvDF o)) (2 + 2 * q) ∧
        P.cka (prefixAdvAvg oa fun o => (M o).B_cka tL t (challAdvDF o))) ∧
      (CryptoGames.PRFPRNG.MakesAtMostQueries
          (prefixAdvAvg oa fun o => (M o).B_prng tL t (challAdvDF o))
          (min (2 + 2 * q) (q + 3)) ∧
        P.prng (prefixAdvAvg oa fun o => (M o).B_prng tL t (challAdvDF o))) ∧
      ∀ j ∈ Finset.range q,
        FsSlotAuthMixInPreds oa ida idb qR P (fun o => (M o).fs)
          (fun stage la o => (M o).B_fs stage la j tL t (challAdvDF o))
  hiddenSalt3 :
    let qR := min (2 * q) (q + 2)
    let challAdvDF : α → Fig8AdvDF Pt ℓ := fun o =>
      (M o).challSimDF ((M o).simDeliverForge (refuseCorrB0 (A o)))
    ∀ t ∈ Finset.Ico 3 ((qep + 1) + 2),
      let tL := some (t - 3)
      (CryptoGames.CKA.MakesAtMostQueries
          (prefixAdvAvg oa fun o => (M o).B_cka tL t (challAdvDF o)) (2 + 2 * q) ∧
        P.cka (prefixAdvAvg oa fun o => (M o).B_cka tL t (challAdvDF o))) ∧
      (CryptoGames.PRFPRNG.MakesAtMostQueries
          (prefixAdvAvg oa fun o => (M o).B_prng tL t (challAdvDF o))
          (min (2 + 2 * q) (q + 3)) ∧
        P.prng (prefixAdvAvg oa fun o => (M o).B_prng tL t (challAdvDF o))) ∧
      ∀ j ∈ Finset.range q,
        FsSlotAuthMixInPreds oa ida idb qR P (fun o => (M o).fs)
          (fun stage la o => (M o).B_fs stage la j tL t (challAdvDF o))
  hiddenSaltU :
    let qR := min (2 * q) (q + 2)
    let challAdvDF : α → Fig8AdvDF Pt ℓ := fun o =>
      (M o).challSimDF ((M o).simDeliverForge (refuseCorrB0 (A o)))
    ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1),
      ∀ par ∈ ({false, true} : Finset Bool),
        (CryptoGames.CKA.MakesAtMostQueries
            (prefixAdvAvg oa fun o => (M o).B_cka_u tL par (challAdvDF o)) (2 + 2 * q) ∧
          P.cka (prefixAdvAvg oa fun o => (M o).B_cka_u tL par (challAdvDF o))) ∧
        ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
          (CryptoGames.PRFPRNG.MakesAtMostQueries
              (prefixAdvAvg oa fun o => (M o).B_prng_u tL par t (challAdvDF o))
              (min (2 + 2 * q) (q + 3)) ∧
            P.prng (prefixAdvAvg oa fun o => (M o).B_prng_u tL par t (challAdvDF o))) ∧
          ∀ j ∈ Finset.range q,
            FsSlotAuthMixInPreds oa ida idb qR P (fun o => (M o).fs)
              (fun stage la o => (M o).B_fs_u stage la j tL par t (challAdvDF o))
  epoch0 : P.rootPrg (prefixPrgAvg oa fun o => (M o).epoch0Red (refuseCorrB0 (A o)))
  uniformStart : P.rootPrg (prefixPrgAvg oa fun o => (M o).uniformStartRed (refuseCorrB0 (A o)))
  spkLeak : P.extractPrf (prefixPrfAvg oa fun o => (M o).spk.spkLeakRed (s o) (A o))
  spkLeakU :
    P.extractPrf (prefixPrfAvg oa fun o =>
      (M o).spk.spkLeakRedU (fun x => (M o).spk.spkLeakRed x (A o)))
  hop2Prg :
    ∀ j ∈ Finset.range spkSwapHybridCount,
      P.expandPrg (prefixPrgAvg oa fun o => (M o).spk.hop2PrgRedK j (s o) (A o))
  hop2Prf :
    ∀ j ∈ Finset.range spkSwapHybridCount,
      P.extractPrf (prefixPrfAvg oa fun o => (M o).spk.hop2PrfRedK j (s o) (A o))

/-- **General-`oa` multi-wire mixture collapse**. -/
theorem sessionAdvantageMixAvgGMW_le_of_preds {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ℓ : ℕ} {α : Type}
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (qep q : ℕ) (δ : ℝ≥0∞) (oa : ProbComp α) (ida idb : α → IdentityKey) (s : α → BitVec 256)
    (M : α → SessionMaps Pt ℓ) (A : α → SessAdv ℓ) (P : SessLeafPreds Pt ℓ) (E : SessScalarVals)
    (hM : SessMixMapsInPreds oa ida idb qep q s P M A)
    (hE : SessLeafPredsBounded C Dh encPt encT qep q P E) :
    sessionAdvantageMixAvgGMW C Dh encPt encT qep q δ oa ida idb s M A ≤
      sessionBoundScalar C Dh encPt qep q δ E := by
  let qR := min (2 * q) (q + 2)
  have hSlotA : ∀ B : Bool → Bool → α → FsAdv Pt ℓ,
      FsSlotAuthMixInPreds oa ida idb qR P (fun o => (M o).fs) B →
        fsAeadAuthMixtureCompBoundGMW C protoSignalCodec encT oa ida idb qR (fun o => (M o).fs) B ≤
          fsSlotScalar qR E := fun B hB =>
    fsAeadAuthMixtureCompBoundGMW_le C encT oa ida idb qR E _ B
      (fun k hk => hE.chainPrg_le _ (slotToHybridHopIndex_div_two_lt (Finset.mem_range.mp hk)) _ (hB.1 k hk).1)
      (fun k hk => hE.saltPrf_le _ (hB.1 k hk).2) (fun la => hE.multiWireOtcca_le _ (hB.2 la))
  have hSlotP : ∀ B : α → FsAdv Pt ℓ,
      FsPrivMixInPreds oa ida idb qR P (fun o => (M o).fs) B →
        fsAeadMixtureBoundGMW C protoSignalCodec encT oa ida idb qR q (fun o => (M o).fs) B ≤
          fsPrivScalar C qR q E := fun B hB =>
    fsAeadMixtureBoundGMW_le C encT oa ida idb qR q E _ B
      (fun k hk => hE.chainPrg_le _ (slotToHybridHopIndex_div_two_lt (Finset.mem_range.mp hk)) _ (hB.1 k hk).1)
      (fun k hk => hE.saltPrf_le _ (hB.1 k hk).2) (fun la => hE.multiWireOtcca_le _ (hB.2 la))
  have hAuth :
      fig8MixShortAuthV1GMW C Dh encPt encT qep q oa ida idb M (fun o => refuseCorrB0 (A o)) ≤
        fig8AuthScalar C qep q E :=
    mulL 2 (sumL _ fun tL htL =>
      let h := hM.fig8Auth tL htL
      addL (addL
        (hE.cka_le _ (healEpoch_le_of_mem_admissibleLastLeakGuesses (by omega) (by omega) htL) _ h.1.1 h.1.2)
        (sumL _ fun t ht =>
          let ht' := h.2 t ht
          addL (mulL 2 (hE.prng_le _ ht'.1.1 ht'.1.2))
            (sumL _ fun j hj => hSlotA _ (ht'.2 j hj)))) le_rfl)
  have hPriv :
      fig8MixShortPrivV1GMW C Dh encPt encT qep q oa ida idb M (fun o => refuseCorrB0 (A o)) ≤
        fig8PrivScalar C qep q E :=
    mulL 2 (sumL _ fun i hi =>
      let h := hM.fig8Priv i hi
      let hi' := Finset.mem_range.mp hi
      addL (addL
        (sumL _ fun tL htL =>
          let hl := h.1 tL htL
          let hep := healEpoch_le_of_mem_admissibleLastLeakGuesses (by omega) (by omega : i ≤ qep + 2) htL
          addL (addL (mulL 2 (hE.cka_le _ hep _ hl.1.1 hl.1.2))
            (mulL 2 (hE.cka_le _ hep _ hl.2.1.1 hl.2.1.2)))
            (mulL 2 (hE.prng_le _ hl.2.2.1 hl.2.2.2)))
        (hSlotP _ h.2.1)) (mulL 2 (hSlotP _ h.2.2)))
  have hHid :
      hiddenSaltMixAvgGMW C Dh encPt encT qep q δ oa ida idb M (fun o => refuseCorrB0 (A o)) ≤
        hiddenSaltScalar C Dh encPt qep q δ E :=
    addL (addL (addL (addL
      (sumL _ fun t ht =>
        let h := hM.hiddenSalt2 t ht
        addL (addL (addL
          (hE.cka_le _ (by rw [Finset.mem_Ico] at ht; simp only [healEpoch]; omega) _ h.1.1 h.1.2)
          (hE.prng_le _ h.2.1.1 h.2.1.2))
          (sumL _ fun j hj => hSlotA _ (h.2.2 j hj))) le_rfl)
      (sumL _ fun t ht =>
        let h := hM.hiddenSalt3 t ht
        addL (addL (addL
          (hE.cka_le _ (by rw [Finset.mem_Ico] at ht; simp only [healEpoch]; omega) _ h.1.1 h.1.2)
          (hE.prng_le _ h.2.1.1 h.2.1.2))
          (sumL _ fun j hj => hSlotA _ (h.2.2 j hj))) le_rfl))
      (sumL _ fun tL htL => sumL _ fun par hpar =>
        let h := hM.hiddenSaltU tL htL par hpar
        addL (addL
          (hE.cka_le _ (healEpoch_le_of_mem_admissibleLastLeakGuesses (by omega) (by omega) htL) _ h.1.1 h.1.2)
          (sumL _ fun t ht =>
            let ht' := h.2 t ht
            addL (hE.prng_le _ ht'.1.1 ht'.1.2)
              (sumL _ fun j hj => mulL 2 (hSlotA _ (ht'.2 j hj))))) le_rfl))
      le_rfl) le_rfl
  exact addL (addL (addL
    (addL (addL (addL (addL (addL (mulL 2 hAuth) hPriv) le_rfl)
      (mulL 2 (addL (hE.rootPrg_le _ hM.epoch0) le_rfl)))
      (mulL 2 hHid)) (mulL 2 (hE.rootPrg_le _ hM.uniformStart)))
    (mulL 2 (hE.extractPrf_le _ hM.spkLeak)))
    (mulL 2 (hE.extractPrf_le _ hM.spkLeakU)))
    (mulL 2 (addL (addL (addL (addL (addL le_rfl
      (sumL _ fun j hj => addL (hE.expandPrg_le _ (hM.hop2Prg j hj))
        (hE.extractPrf_le _ (hM.hop2Prf j hj)))) le_rfl) le_rfl) le_rfl) le_rfl))

/-! ## 5. Single-session (`oa = pure ()`) membership & full `sessionAdvantageMixAvgGMW` collapse -/

/-- All FS-AEAD auth-slot leaf adversaries produced from `A` lie in `P`. -/
@[expose] def FsSlotAuthInPreds {Pt : Type} {ℓ : ℕ} (idA idB : IdentityKey) (qR : ℕ)
    (P : SessLeafPreds Pt ℓ) (M : FsMaps Pt ℓ) (A : Bool → Bool → FsAdv Pt ℓ) : Prop :=
  (∀ k ∈ Finset.range (fsSlotCount qR),
    let m := slotToHybridHopIndex qR k
    let la := isLookaheadHop m
    P.chainPrg (M.prgRedAuth m (M.pubRed (A false la))) ∧
      P.saltPrf (M.lSaltRed (M.slotSaltRed m (M.multiRedAuth la (M.pubRed (A false la)))))) ∧
  (∀ la : Bool,
    P.multiWireOtcca (prependIdsSlot (idA, idB) (M.multiRedAuth la (M.pubRed (A true la)))))

/-- All FS-AEAD priv-slot leaf adversaries produced from `A` lie in `P`. -/
@[expose] def FsPrivInPreds {Pt : Type} {ℓ : ℕ} (idA idB : IdentityKey) (qR : ℕ)
    (P : SessLeafPreds Pt ℓ) (M : FsMaps Pt ℓ) (A : FsAdv Pt ℓ) : Prop :=
  (∀ j ∈ Finset.range (fsSlotCount qR),
    let m := slotToHybridHopIndex qR j
    let la := isLookaheadHop m
    P.chainPrg (M.prgRedZero m (M.pubRed A)) ∧
      P.saltPrf (M.lSaltRed (M.slotSaltRed m (M.multiRed la (M.pubRed A))))) ∧
  (∀ la : Bool,
    P.multiWireOtcca (prependIdsSlot (idA, idB) (M.multiRed la (M.pubRed A))))

/-- Pure class-membership obligations on `SessionMaps` WITHOUT `MakesAtMostQueries` conjuncts. -/
structure SessMapsPurePreds {Pt : Type} {ℓ : ℕ} (idA idB : IdentityKey) (qep q : ℕ)
    (s : BitVec 256) (P : SessLeafPreds Pt ℓ) (M : SessionMaps Pt ℓ) (A : SessAdv ℓ) : Prop where
  fig8Auth :
    let qR := min (2 * q) (q + 2)
    let challAdv := M.fig8.challSim (M.simFig8 (refuseCorrB0 A))
    ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) ((qep + 1) + 1),
      P.cka (M.fig8.redCKAAuth tL challAdv) ∧
      ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
        P.prng (M.fig8.redPRNGAuth tL t challAdv) ∧
        ∀ j ∈ Finset.range (q + 1),
          FsSlotAuthInPreds idA idB qR P M.fs
            (fun stage la => M.fig8.redFSAuth stage la j tL t challAdv)
  fig8Priv :
    let qR := min (2 * q) (q + 2)
    let simAdv := M.simFig8 (refuseCorrB0 A)
    ∀ i ∈ Finset.range ((qep + 1) + 1),
      let privAdv := M.fig8.privRedB i simAdv
      (∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i,
        P.cka (M.fig8.redCKAPriv tL i privAdv) ∧
        P.cka (M.fig8.redCKAPrivU tL i privAdv) ∧
        P.prng (M.fig8.redPRNGPriv tL i privAdv)) ∧
      FsPrivInPreds idA idB qR P M.fs (M.fig8.redFSPriv i privAdv) ∧
      FsPrivInPreds idA idB qR P M.fs (M.fig8.redFSPrivCoin i privAdv)
  hiddenSalt2 :
    let qR := min (2 * q) (q + 2)
    let challAdvDF := M.challSimDF (M.simDeliverForge (refuseCorrB0 A))
    ∀ t ∈ Finset.Ico 2 ((qep + 1) + 2),
      let tL := some (t - 2)
      P.cka (M.B_cka tL t challAdvDF) ∧ P.prng (M.B_prng tL t challAdvDF) ∧
      ∀ j ∈ Finset.range q,
        FsSlotAuthInPreds idA idB qR P M.fs (fun stage la => M.B_fs stage la j tL t challAdvDF)
  hiddenSalt3 :
    let qR := min (2 * q) (q + 2)
    let challAdvDF := M.challSimDF (M.simDeliverForge (refuseCorrB0 A))
    ∀ t ∈ Finset.Ico 3 ((qep + 1) + 2),
      let tL := some (t - 3)
      P.cka (M.B_cka tL t challAdvDF) ∧ P.prng (M.B_prng tL t challAdvDF) ∧
      ∀ j ∈ Finset.range q,
        FsSlotAuthInPreds idA idB qR P M.fs (fun stage la => M.B_fs stage la j tL t challAdvDF)
  hiddenSaltU :
    let qR := min (2 * q) (q + 2)
    let challAdvDF := M.challSimDF (M.simDeliverForge (refuseCorrB0 A))
    ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1),
      ∀ par ∈ ({false, true} : Finset Bool),
        P.cka (M.B_cka_u tL par challAdvDF) ∧
        ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
          P.prng (M.B_prng_u tL par t challAdvDF) ∧
          ∀ j ∈ Finset.range q,
            FsSlotAuthInPreds idA idB qR P M.fs
              (fun stage la => M.B_fs_u stage la j tL par t challAdvDF)
  epoch0 : P.rootPrg (M.epoch0Red (refuseCorrB0 A))
  uniformStart : P.rootPrg (M.uniformStartRed (refuseCorrB0 A))
  spkLeak : P.extractPrf (M.spk.spkLeakRed s A)
  spkLeakU : P.extractPrf (M.spk.spkLeakRedU (fun x => M.spk.spkLeakRed x A))
  hop2Prg : ∀ j ∈ Finset.range spkSwapHybridCount, P.expandPrg (M.spk.hop2PrgRedK j s A)
  hop2Prf : ∀ j ∈ Finset.range spkSwapHybridCount, P.extractPrf (M.spk.hop2PrfRedK j s A)

private theorem runAdv_prefix_qb {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ℓ : ℕ} (P_args : SessPrimArgs ℓ Pt) {ι ιW : Type}
    {G : OracleSpec ι} [∀ t, Inhabited (G.Range t)] {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)] [∀ t, Inhabited (W t)] {g : MainSecurity.GameWireCodec G}
    {In aIn : Type} [BitCodec In] [BitCodec aIn] {dIn : In} {dA : aIn} {w qF qOut c : ℕ}
    {R₀ : MainSecurity.OracleRAMTransducer} {B : aIn → OracleComp (unifSpec + G) Bool} {x : In}
    {p : ℕ ⊕ ιW → Prop} [DecidablePred p] {k : ℕ} (h : qOut ≤ k)
    (hp : ∀ u, ¬ p (.inl u) := by intro _ h; simp at h) :
    IsQueryBoundP
      (prefixAdvAvg (pure ()) fun _ =>
        CryptoVerification.E2E.RAM.runAdv P_args W g dIn dA w qF qOut c R₀ B x) p k := by
  rw [prefixAdvAvg_pure]
  exact (runAdv_isQueryBoundP _ _ _ _ _ _ _ _ _ _ _ _ hp).mono h

private theorem sessMixMapsInPreds_of_toMaps_pure {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ : ℕ}
    (R : SessionRAMReds) (P_args : SessPrimArgs ℓ Pt) (w qep q : ℕ) (idA idB : IdentityKey)
    (s : BitVec 256) (P : SessLeafPreds Pt ℓ) (A : SessAdv ℓ)
    (hPure : SessMapsPurePreds idA idB qep q s P (R.toMaps P_args w q qep) A) :
    SessMixMapsInPreds (pure ()) (fun _ => idA) (fun _ => idB) qep q (fun _ => s) P
      (fun _ => R.toMaps P_args w q qep) (fun _ => A) := by
  have hA : ∀ {B : Bool → Bool → FsAdv Pt ℓ} {qR},
      FsSlotAuthInPreds idA idB qR P (R.toMaps P_args w q qep).fs B →
        FsSlotAuthMixInPreds (pure ()) (fun _ => idA) (fun _ => idB) qR P
          (fun _ => (R.toMaps P_args w q qep).fs) (fun st la _ => B st la) := fun h =>
    ⟨fun k hk => by simpa only [prefixPrgAvg_pure, prefixPrfAvg_pure] using h.1 k hk,
     fun la => by simpa only [prefixAdvAvg_pure] using h.2 la⟩
  have hP : ∀ {B : FsAdv Pt ℓ} {qR},
      FsPrivInPreds idA idB qR P (R.toMaps P_args w q qep).fs B →
        FsPrivMixInPreds (pure ()) (fun _ => idA) (fun _ => idB) qR P
          (fun _ => (R.toMaps P_args w q qep).fs) (fun _ => B) := fun h =>
    ⟨fun k hk => by simpa only [prefixPrgAvg_pure, prefixPrfAvg_pure] using h.1 k hk,
     fun la => by simpa only [prefixAdvAvg_pure] using h.2 la⟩
  refine
    { fig8Auth := fun tL htL =>
        let h := hPure.fig8Auth tL htL
        ⟨⟨runAdv_prefix_qb P_args (by omega), by simpa only [prefixAdvAvg_pure] using h.1⟩,
         fun t ht =>
          let ht' := h.2 t ht
          ⟨⟨runAdv_prefix_qb P_args le_rfl, by simpa only [prefixAdvAvg_pure] using ht'.1⟩,
           fun j hj => hA (ht'.2 j hj)⟩⟩
      fig8Priv := fun i hi =>
        let h := hPure.fig8Priv i hi
        ⟨fun tL htL =>
          let hl := h.1 tL htL
          ⟨⟨runAdv_prefix_qb P_args (by omega), by simpa only [prefixAdvAvg_pure] using hl.1⟩,
           ⟨runAdv_prefix_qb P_args (by omega), by simpa only [prefixAdvAvg_pure] using hl.2.1⟩,
           ⟨runAdv_prefix_qb P_args (by omega), by simpa only [prefixAdvAvg_pure] using hl.2.2⟩⟩,
         hP h.2.1, hP h.2.2⟩
      hiddenSalt2 := fun t ht =>
        let h := hPure.hiddenSalt2 t ht
        ⟨⟨runAdv_prefix_qb P_args le_rfl, by simpa only [prefixAdvAvg_pure] using h.1⟩,
         ⟨runAdv_prefix_qb P_args le_rfl, by simpa only [prefixAdvAvg_pure] using h.2.1⟩,
         fun j hj => hA (h.2.2 j hj)⟩
      hiddenSalt3 := fun t ht =>
        let h := hPure.hiddenSalt3 t ht
        ⟨⟨runAdv_prefix_qb P_args le_rfl, by simpa only [prefixAdvAvg_pure] using h.1⟩,
         ⟨runAdv_prefix_qb P_args le_rfl, by simpa only [prefixAdvAvg_pure] using h.2.1⟩,
         fun j hj => hA (h.2.2 j hj)⟩
      hiddenSaltU := fun tL htL par hpar =>
        let h := hPure.hiddenSaltU tL htL par hpar
        ⟨⟨runAdv_prefix_qb P_args le_rfl, by simpa only [prefixAdvAvg_pure] using h.1⟩,
         fun t ht =>
          let ht' := h.2 t ht
          ⟨⟨runAdv_prefix_qb P_args le_rfl, by simpa only [prefixAdvAvg_pure] using ht'.1⟩,
           fun j hj => hA (ht'.2 j hj)⟩⟩
      epoch0 := by simpa only [prefixPrgAvg_pure] using hPure.epoch0
      uniformStart := by simpa only [prefixPrgAvg_pure] using hPure.uniformStart
      spkLeak := by simpa only [prefixPrfAvg_pure] using hPure.spkLeak
      spkLeakU := by simpa only [prefixPrfAvg_pure] using hPure.spkLeakU
      hop2Prg := fun j hj => by simpa only [prefixPrgAvg_pure] using hPure.hop2Prg j hj
      hop2Prf := fun j hj => by simpa only [prefixPrfAvg_pure] using hPure.hop2Prf j hj }

/-- **`sessionAdvantageMixAvgGMW` collapse on `R.toMaps` at `oa = pure ()`**. -/
theorem sessionAdvantageMixAvgGMW_toMaps_pure_le {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ : ℕ}
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (R : SessionRAMReds) (P_args : SessPrimArgs ℓ Pt) (w qep q : ℕ) (δ : ℝ≥0∞)
    (idA idB : IdentityKey) (s : BitVec 256) (A : SessAdv ℓ)
    (P : SessLeafPreds Pt ℓ) (E : SessScalarVals)
    (hPure : SessMapsPurePreds idA idB qep q s P (R.toMaps P_args w q qep) A)
    (hE : SessLeafPredsBounded C Dh encPt encT qep q P E) :
    sessionAdvantageMixAvgGMW C Dh encPt encT qep q δ (pure ()) (fun _ => idA) (fun _ => idB)
        (fun _ => s) (fun _ => R.toMaps P_args w q qep) (fun _ => A) ≤
      sessionBoundScalar C Dh encPt qep q δ E :=
  sessionAdvantageMixAvgGMW_le_of_preds C Dh encPt encT qep q δ (pure ()) (fun _ => idA)
    (fun _ => idB) (fun _ => s) (fun _ => R.toMaps P_args w q qep) (fun _ => A) P E
    (sessMixMapsInPreds_of_toMaps_pure R P_args w qep q idA idB s P A hPure) hE

/-! ## 6. Session cost, `ramTime`, and `RAMWidthOK` monotonicity lemmas -/

theorem ramTime_mono {c₁ c₂ q₁ q₂ n₁ n₂ : ℕ} (hc : c₁ ≤ c₂) (hq : q₁ ≤ q₂) (hn : n₁ ≤ n₂) :
    ramTime c₁ q₁ n₁ ≤ ramTime c₂ q₂ n₂ := by unfold ramTime; gcongr

theorem ramWidthOK_mono {w T₁ T₂ n₁ n₂ : ℕ} (hT : T₁ ≤ T₂) (hn : n₁ ≤ n₂)
    (hW : RAMWidthOK w T₂ n₂) : RAMWidthOK w T₁ n₁ := by
  unfold RAMWidthOK at hW ⊢
  exact le_trans (Nat.add_le_add_right (Nat.log_mono_right (Nat.mul_le_mul_right (w + 1) (by omega))) 1) hW

theorem ratchetCostBudgetN_mono {q₁ q₂ qep₁ qep₂ : ℕ} (hq : q₁ ≤ q₂) (hqe : qep₁ ≤ qep₂) :
    ratchetCostBudgetN q₁ qep₁ ≤ ratchetCostBudgetN q₂ qep₂ := by
  unfold ratchetCostBudgetN; have := Nat.log_mono_right hqe (b := 2); gcongr

theorem ratchetFsAdapterBudgetN_mono {q₁ q₂ qep₁ qep₂ : ℕ} (hq : q₁ ≤ q₂) (hqe : qep₁ ≤ qep₂) :
    ratchetFsAdapterBudgetN q₁ qep₁ ≤ ratchetFsAdapterBudgetN q₂ qep₂ := by
  unfold ratchetFsAdapterBudgetN; have := Nat.log_mono_right hqe (b := 2); gcongr

theorem fsRatchetCostBudgetN_mono {q₁ q₂ qep₁ qep₂ : ℕ} (hq : q₁ ≤ q₂) (hqe : qep₁ ≤ qep₂) :
    fsRatchetCostBudgetN q₁ qep₁ ≤ fsRatchetCostBudgetN q₂ qep₂ := by
  unfold fsRatchetCostBudgetN
  have h1 := ratchetCostBudgetN_mono hq hqe
  have := Nat.log_mono_right hqe (b := 2)
  exact le_min (le_trans (min_le_left _ _) h1) (le_trans (min_le_right _ _) (by gcongr))

end Computational.Proofs.WordRAM.Session.AbstractBoundCollapse

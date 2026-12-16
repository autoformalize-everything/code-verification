/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Composition.AbstractInSec
public import Computational.Specifications.Session.MultiWireDefs
public import Computational.Proofs.Hndl.CompCli.Defs
public import Computational.Proofs.LibsignalCli.HeadlineSession -- proof-setup: allow-public-import v1SessionRedsHaltedRaw and v1SessionRedsHaltedClamped appear in public signatures
public import Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge -- proof-setup: allow-public-import gameRTrackHalted and sampledSessionPqrOf appear in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import sessMPrimLeafPredsEqOn appears in public signatures
public import Computational.Proofs.WordRAM.Session.AbstractBoundCollapse -- proof-setup: allow-public-import SessMixMapsInPreds appears in public signatures
public import Computational.Proofs.WordRAM.Session.DslMaps -- proof-setup: allow-public-import dslMaps appears in public signatures
import Computational.Proofs.CryptoGames.CKA.DHProof
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.ProstCodec.PrivRedQueries
import Computational.Proofs.CryptoGames.SM.BucketAuthBridge
import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuth
import Computational.Proofs.CryptoGames.SM.Theorem8.Stage2Bucket
import Computational.Proofs.CryptoGames.SM.Theorem6Libsignal
import Computational.Proofs.E2E.Fig8Stage2MixHelpers
import Computational.Proofs.E2E.HeadlineComposed
import Computational.Proofs.E2E.MultiWireSessionBridge
import Computational.Proofs.E2E.RefuseCorrB0Core
import Computational.Proofs.E2E.SignedFig8
import Computational.Proofs.Fig8SchemeBridge
import Computational.Proofs.Game.PromotedCostedReds.SimFig8HaltedEval
import Computational.Proofs.Hndl.CompCli.ZeroDdhSession
import Computational.Proofs.SessionCostedDF
import Computational.Proofs.SessionCostedDFStage2Auth
import Computational.Proofs.SessionCostedDFStage2Priv
import Computational.Proofs.SessionCostedFig8.BucketPRNGSwap
import Computational.Proofs.SessionCostedFig8.BundlesEval
import Computational.Proofs.SessionCostedFig8.QuerySubsumes
import Computational.Proofs.SessionCostedFig8.RedFSUniSafePost
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.SignalWireRoundTrip
import Computational.Proofs.WordRAM.Session.AbstractBridge
import Computational.Proofs.WordRAM.Session.MapsCongr
import VCVio.EvalDist.Monad.Basic

/-!
# Native Word-RAM Multi-Wire HNDL Session Adversary Classes & Zero-DDH FS Bound (`SessClasses`)

Instantiates the 7 zero-DDH symmetric/KDF/multi-wire-AEAD native Word-RAM session adversary classes
(`SessMPrimOracleAdvRAMWithin` / `SessMPrimPrgAdvRAMWithin` via `sessMPrimLeafPredsEqOn`, zero CKA/DDH,
aligned with `#1629` multi-wire OT-CCA hoisting and `#1654` Forward-Secrecy `SmFsGuarded`):

1. **`SessHndlMultiWireInSecValues`, `SessHndlMultiWireAdvClasses`, `sessHndlMPrimAdvClasses`, &
   `evalSessHndlMPrimInSecs`:** The 7 non-CKA symmetric/KDF/multi-wire-AEAD Word-RAM adversary
   classes and their corresponding `InSec*MPrim` suprema (`prng`, `chainPrg`, `saltPrf`,
   `multiWireOtcca`, `rootPrg`, `extractPrf`, `expandPrg`), independent of `qep`.
2. **`sessHndlMultiWirePrimitiveBounds_mprim`:** Unconditional `SessHndlMultiWirePrimitiveBounds`
   proving every adversary in `sessHndlMPrimAdvClasses` has primitive advantage bounded by the
   matching field of `evalSessHndlMPrimInSecs`.
3. **`sessHndlMultiWireRedsInClasses_of_sessMixMapsInPreds_clamped`:** Bridges `SessMixMapsInPreds`
   on `dslMaps q (v1SessionRedsHaltedClamped … 0 qep q)` directly to
   `SessHndlMultiWireRedsInClasses` on `v1SessionRedsHaltedRaw` at `(min qep (q + 4), q)`.
4. **`boolBias_gameRTrackHalted_hndl_mw_le_scalar`:** Zero-DDH Forward-Secrecy (`SmFsGuarded false`)
   multi-wire single-session confidentiality bound collapsing `gameRTrackHalted` directly into
   `sessionHndlScalarBoundMW` (hoisting multi-wire OT-CCA outside the per-slot sum and eliminating
   all `CKA` and `DeliverForge`/hidden-salt terms).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.CompCli.SessClasses

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec)
open _root_.CryptoGames (MACScheme PRFPRNG Party WireAEAD)
open _root_.CryptoGames.HKDF (DerivedMessageKeys)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun dhScheme dhScheme_correct)
open _root_.CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open _root_.CryptoGames.FSAEAD.Thm5 (isLookaheadHop slotToHybridHopIndex)
open _root_.CryptoGames.LibsignalSM (Fig8Adv lBlank)
open _root_.CryptoGames.LibsignalSession (Crypto GhostState IdentityKey PublicKey)
open _root_.CryptoGames.Ratchet (expandPRG extractPRF rootPRNG)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart
  MultiSlotIdsSpec Salt32 X25519RealizesDh configR1OnCurve dummyKey lChainPRG lFS lFig8
  lMultiWireRedOfIds lSaltPRF32 lWire macForgeryProb prependIdsSlot ratchetKeyAdmissible)
open _root_.CryptoGames.Ratchet.LibsignalSim (rootKdfAsPrg)
open _root_.CryptoGames.SM (Adversary Config MakesAtMostQueries admissibleLastLeakGuesses)
open _root_.CryptoGames.SM.BucketAuthBridge (bucketAuthGame lemma17_bucket_mix run_win_prob_le_bucketAuth)
open _root_.CryptoGames.SM.Construction (healEpoch lemma9_bucket_at)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSession (FsAdv FsCostedReds evalTwoStage1 fsCostedRedsInst
  fsSlotCount macForgeryTerm multiSlotAdvAuthCosted multiSlotAdvCosted pubToADCosted
  signalEncodeFits32_proto signalRoundTripShort_proto)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins)
open CryptoVerification.E2E (Bytes DhKerUniform Encaps1Total SessAdv SessionCostedReductionFamily
  SessionCostedReductions boolBias_mixRTrackHalted_le_v1 configRefuseEarlyBobCorr
  epoch0ChainForgeryTerm eps0IdealUnit evalDist_mixGameRTrackHalted_min_eq evalSpkLeakRed
  evalSpkLeakRedU evalSpkSwapPrfHybrid evalSpkSwapPrgHybrid hop2CreateCollTerm idsOf
  paramsIdsWithSpqr paramsV1 prefixAdvAvg prefixPrfAvg prefixPrgAvg refineConst refuseCorrB0_eq
  sessionSchemeFixedSpk sessionSchemeU simFig8CostedEvalAgreesGen_v1SessionRedsHaltedRaw
  spkCostedEvalAgreesGen_v1SessionRedsHaltedRaw spkLeakRedU spkSwapCreationPointHitTerm
  spkSwapHiddenScalarGuessTerm spkSwapHybridCount spkSwapSpuriousStepTerm
  uniformEpoch0CostedEvalAgreesGen_v1SessionRedsHaltedRaw v1SessionReds
  v1SessionRedsHaltedClamped v1SessionRedsHaltedClamped_eq v1SessionRedsHaltedRaw
  v1SessionReds_fig8 v1SessionReds_fs)
open CryptoVerification.E2E.Abstract (ModelPrimBundle evalSessMPrimInSecs fsQA)
open CryptoVerification.E2E.Signed (advAvg prngBranch_avg)
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuth (
  cka_branch_true_redCKAAuthBucket_mix_le_sum_two_mul_prng_add_par redCKAAuthBucket
  redPRNGAuthBucketHybrid)
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs (
  redPRNGAuthBucketHybridProg)
open Computational.Proofs.E2E.Fig8Stage2MixHelpers (FsOkAtomic prng_boolDist_mix_eq_advantage)
open Computational.Proofs.E2E.HaltedSessionChain (boolBias_mixUTrackHaltedWithSpqr_le
  epoch0DistinguisherTrackHalted evalDist_mixEps0TrackHalted_le_v1 pqrOfSessionU
  uniformStartDistinguisherTrackHalted)
open Computational.Proofs.E2E.HaltedSpkDefs (hop2PrfRedKTrackHalted hop2PrgRedKTrackHalted
  spkLeakRedTrackHalted)
open Computational.Proofs.E2E.HaltedSpkSession (boolBias_mixSpkTrackHaltedWithSpqr_le_of_support)
open Computational.Proofs.E2E.MultiWireSessionBridge (fsAeadAuthMixtureCompBoundMW
  fsAeadMixtureBoundMW fsAeadMixtureBoundMW_inst_eq idsPairOf lFS_bound_mix_mw
  multiWireOtccaAdvantage_prefixAdvAvg_congr_of_support)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted (libsignalToModularSchemeSimHalted
  simCNoneWinEventHalted)
open Computational.Proofs.Hndl.CompCli.Defs (SmFsGuarded)
open Computational.Proofs.Hndl.CompCli.ZeroDdhSession (bucketAuthGame_some_eq_zero_of_smFsGuarded
  cka_branch_zero_eq hiddenSaltGameTrackHalted_eq_zero_of_smFsGuarded smFsGuarded_challSim
  smFsGuarded_privRedB smFsGuarded_refuseCorrB0 smFsGuarded_simFig8RedProgHalted_eval
  theorem12_stage2_mix_fsGuarded)
open Computational.Proofs.ReductionDsl.Fig8Atomic (atomicShortPubB)
open Computational.Proofs.SessionCostedHalt (clampFig8CostedReds clampSessionCostedReductionFamily
  clampSessionCostedReductionFamily_of_gt clampSessionCostedReductionFamily_of_le
  clampSessionCostedReductions)
open Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge (gameRTrackHalted
  sampledSessionPqrOf)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (
  multiWireOtcca_advantage_eq_of_deqOnAnsAt prg64_prgEq_of_wireMin
  prng_advantage_eq_of_deqOnAnsAt ptPrf_advantage_eq_of_deqOnAnsAt
  saltPrf_advantage_eq_of_deqOnAnsAt sessMPrimLeafPredsEqOn)
open Computational.Proofs.WordRAM.Session.AbstractBoundCollapse (SessMixMapsInPreds
  slotToHybridHopIndex_div_two_lt)
open Computational.Proofs.WordRAM.Session.AbstractBridge (multiWireOtccaAdvantage_congr_branch)
open Computational.Proofs.WordRAM.Session.DslMaps (dslMaps)
open Computational.Proofs.WordRAM.Session.MapsCongr (prfAdvantage_congr_advEq
  prgAdvantage_congr_prgEq prngAdvantage_congr_advEq)

local instance instInhabitedOfZeroHndlMW {Pt : Type} [Zero Pt] : Inhabited Pt := ⟨0⟩

/-! ## 1. Native Word-RAM Multi-Wire HNDL Session Adversary Classes & `InSec*` Tuple -/

/-- The 7 symmetric/KDF/multi-wire-AEAD primitive insecurity bounds for zero-DDH Forward-Secrecy
HNDL sessions — intentionally omitting any `cka` (DDH) field and using `#1629` hoisted
`multiWireOtcca`. -/
structure SessHndlMultiWireInSecValues where
  prng : ℝ≥0∞
  chainPrg : ℝ≥0∞
  saltPrf : ℝ≥0∞
  multiWireOtcca : ℝ≥0∞
  rootPrg : ℝ≥0∞
  extractPrf : ℝ≥0∞
  expandPrg : ℝ≥0∞

/-- Bundle of adversary-class / resource predicates for the 7 zero-DDH symmetric/KDF/multi-wire-AEAD
session primitives. -/
structure SessHndlMultiWireAdvClasses (Pt : Type) (ℓ : ℕ) where
  prng : PRFPRNG.Adversary (BitVec 256) Pt (BitVec 256) → Prop
  chainPrg : ℕ → PRGScheme.PRGAdversary (BitVec 256 × BitVec 256) → Prop
  saltPrf : MACScheme.PRFAdversary Salt32 DerivedMessageKeys → Prop
  multiWireOtcca : OracleComp (unifSpec + MultiSlotIdsSpec Pt ℓ) Bool → Prop
  rootPrg : PRGScheme.PRGAdversary (BitVec 256 × BitVec 256) → Prop
  extractPrf : MACScheme.PRFAdversary Pt (BitVec 256) → Prop
  expandPrg : PRGScheme.PRGAdversary (BitVec 256 × BitVec 256) → Prop

/-- Predicate asserting that `E` dominates the 7 symmetric/KDF/multi-wire-AEAD primitive advantages
restricted to the adversary classes `cls : SessHndlMultiWireAdvClasses Pt ℓ`. -/
@[expose] def SessHndlMultiWirePrimitiveBounds {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (ℓ : ℕ)
    (cls : SessHndlMultiWireAdvClasses Pt ℓ) (E : SessHndlMultiWireInSecValues) : Prop :=
  (∀ B, cls.prng B → (rootPRNG C.F encPt).advantage B ≤ E.prng) ∧
  (∀ n B, cls.chainPrg n B → (lChainPRG C.F n).prgAdvantage B ≤ E.chainPrg) ∧
  (∀ B, cls.saltPrf B → (lSaltPRF32 C.F).prfAdvantage B ≤ E.saltPrf) ∧
  (∀ B, cls.multiWireOtcca B →
    (lWire C protoSignalCodec ℓ).multiWireOtccaAdvantage
      (lMultiWireRedOfIds C protoSignalCodec ℓ encT B) ≤ E.multiWireOtcca) ∧
  (∀ B, cls.rootPrg B → (rootKdfAsPrg C.F (encPt 0)).prgAdvantage B ≤ E.rootPrg) ∧
  (∀ B, cls.extractPrf B → (extractPRF C.F encPt).prfAdvantage B ≤ E.extractPrf) ∧
  (∀ B, cls.expandPrg B → (expandPRG C.F).prgAdvantage B ≤ E.expandPrg)

/-- Native Word-RAM `(w, T, D, q, q_mprim)` adversary classes for the 7 zero-DDH
symmetric/KDF/multi-wire-AEAD session primitives (projecting the 7 non-CKA fields of
`sessMPrimLeafPredsEqOn`). -/
@[expose] def sessHndlMPrimAdvClasses (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (MP : ModelPrimBundle ℓ Pt)
    (w T D q q_mprim : ℕ) : SessHndlMultiWireAdvClasses Pt ℓ where
  prng := (sessMPrimLeafPredsEqOn ℓ Pt MP w T D q q_mprim).prng
  chainPrg n L := n < fsSlotCount (fsQA q) ∧
    (sessMPrimLeafPredsEqOn ℓ Pt MP w T D q q_mprim).chainPrg L
  saltPrf := (sessMPrimLeafPredsEqOn ℓ Pt MP w T D q q_mprim).saltPrf
  multiWireOtcca := (sessMPrimLeafPredsEqOn ℓ Pt MP w T D q q_mprim).multiWireOtcca
  rootPrg := (sessMPrimLeafPredsEqOn ℓ Pt MP w T D q q_mprim).rootPrg
  extractPrf := (sessMPrimLeafPredsEqOn ℓ Pt MP w T D q q_mprim).extractPrf
  expandPrg := (sessMPrimLeafPredsEqOn ℓ Pt MP w T D q q_mprim).expandPrg

/-- Native Word-RAM `(w, T, D, q, q_mprim)` insecurity suprema for the 7 zero-DDH
symmetric/KDF/multi-wire-AEAD session primitives (the 7 non-CKA fields of `evalSessMPrimInSecs`,
independent of `qep`). -/
@[expose] noncomputable def evalSessHndlMPrimInSecs (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (MP : ModelPrimBundle ℓ Pt)
    (q w T D q_mprim : ℕ) : SessHndlMultiWireInSecValues where
  prng := (evalSessMPrimInSecs ℓ Pt MP 0 q w T D q_mprim).prng
  chainPrg := (evalSessMPrimInSecs ℓ Pt MP 0 q w T D q_mprim).chainPrg
  saltPrf := (evalSessMPrimInSecs ℓ Pt MP 0 q w T D q_mprim).saltPrf
  multiWireOtcca := (evalSessMPrimInSecs ℓ Pt MP 0 q w T D q_mprim).multiWireOtcca
  rootPrg := (evalSessMPrimInSecs ℓ Pt MP 0 q w T D q_mprim).rootPrg
  extractPrf := (evalSessMPrimInSecs ℓ Pt MP 0 q w T D q_mprim).extractPrf
  expandPrg := (evalSessMPrimInSecs ℓ Pt MP 0 q w T D q_mprim).expandPrg

/-- **Unconditional `SessHndlMultiWirePrimitiveBounds` for `sessHndlMPrimAdvClasses`:**
every adversary in each of the 7 native Word-RAM classes has primitive advantage bounded by the
corresponding `InSec*MPrim` supremum in `evalSessHndlMPrimInSecs`. -/
theorem sessHndlMultiWirePrimitiveBounds_mprim (ℓ : ℕ) (Pt : Type)
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimBundle ℓ Pt) (q w T D q_mprim : ℕ) :
    SessHndlMultiWirePrimitiveBounds MP.sP.C MP.sP.encPt MP.sP.encT ℓ
      (sessHndlMPrimAdvClasses ℓ Pt MP w T D q q_mprim)
      (evalSessHndlMPrimInSecs ℓ Pt MP q w T D q_mprim) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro B ⟨L', B_ram, hAdv, hQ, hB, hDeq⟩
    rw [prngAdvantage_congr_advEq (rootPRNG MP.sP.C.F MP.sP.encPt) hAdv,
      prng_advantage_eq_of_deqOnAnsAt MP.sP.C MP.sP.encPt hDeq]
    exact le_iSup_of_le B_ram (le_iSup_of_le ⟨hQ, hB⟩ le_rfl)
  · intro idx B ⟨hidx, B_ram, hB, hDeq⟩
    rw [prgAdvantage_congr_prgEq (lChainPRG MP.sP.C.F idx) (prg64_prgEq_of_wireMin hDeq)]
    exact le_iSup_of_le idx (le_iSup_of_le hidx (le_iSup_of_le B_ram (le_iSup_of_le hB le_rfl)))
  · intro B ⟨L', B_ram, hAdv, hB, hDeq⟩
    rw [prfAdvantage_congr_advEq (lSaltPRF32 MP.sP.C.F) hAdv,
      saltPrf_advantage_eq_of_deqOnAnsAt MP.sP.C hDeq]
    exact le_iSup_of_le B_ram (le_iSup_of_le hB le_rfl)
  · intro B ⟨_, B_ram, hBranch, hB, hDeq⟩
    rw [multiWireOtccaAdvantage_congr_branch MP.sP.C ℓ MP.sP.encT hBranch,
      multiWireOtcca_advantage_eq_of_deqOnAnsAt MP.sP.C ℓ MP.sP.encT hDeq]
    exact le_iSup_of_le B_ram (le_iSup_of_le hB le_rfl)
  · intro B ⟨B_ram, hB, hDeq⟩
    rw [prgAdvantage_congr_prgEq (rootKdfAsPrg MP.sP.C.F (MP.sP.encPt 0))
      (prg64_prgEq_of_wireMin hDeq)]
    exact le_iSup_of_le B_ram (le_iSup_of_le hB le_rfl)
  · intro B ⟨L', B_ram, hAdv, hB, hDeq⟩
    rw [prfAdvantage_congr_advEq (extractPRF MP.sP.C.F MP.sP.encPt) hAdv,
      ptPrf_advantage_eq_of_deqOnAnsAt MP.sP.C MP.sP.encPt hDeq]
    exact le_iSup_of_le B_ram (le_iSup_of_le hB le_rfl)
  · intro B ⟨B_ram, hB, hDeq⟩
    rw [prgAdvantage_congr_prgEq (expandPRG MP.sP.C.F) (prg64_prgEq_of_wireMin hDeq)]
    exact le_iSup_of_le B_ram (le_iSup_of_le hB le_rfl)

/-! ## 2. Multi-Wire Zero-DDH Scalar Bounds & Class Membership -/

/-- Scalar FS-AEAD slot-sum bound with `#1629` hoisted `multiWireOtcca` (matching
`AbstractBoundCollapse.fsSlotScalar`). -/
@[expose] noncomputable def fsSlotScalarBoundHndlMW (qR : ℕ)
    (E : SessHndlMultiWireInSecValues) : ℝ≥0∞ :=
  (∑ _k ∈ Finset.range (fsSlotCount qR), (E.chainPrg + 2 * E.saltPrf)) + 2 * E.multiWireOtcca

/-- Scalar FS-AEAD privacy bound (`2 * fsSlotScalarBoundHndlMW + 4 * qd * macForgeryProb`). -/
@[expose] noncomputable def fsPrivScalarBoundHndlMW (C : Crypto) (qR qd : ℕ)
    (E : SessHndlMultiWireInSecValues) : ℝ≥0∞ :=
  2 * fsSlotScalarBoundHndlMW qR E + 4 * ((qd : ℝ≥0∞) * macForgeryProb C.F)

/-- Scalar zero-DDH Figure 8 authentication bound (`tL = none` only, zero CKA, hoisted multi-wire). -/
@[expose] noncomputable def fig8AuthHndlScalarBoundMW (C : Crypto) (qep q : ℕ)
    (E : SessHndlMultiWireInSecValues) : ℝ≥0∞ :=
  let qR := min (2 * q) (q + 2)
  2 * ((∑ _t ∈ Finset.Ico (healEpoch none) ((qep + 1) + 2),
      (2 * E.prng + ∑ _j ∈ Finset.range (q + 1), fsSlotScalarBoundHndlMW qR E))
    + 8 * macForgeryTerm C q)

/-- Scalar zero-DDH Figure 8 privacy bound (`tL = none` only, zero CKA, hoisted multi-wire). -/
@[expose] noncomputable def fig8PrivHndlScalarBoundMW (C : Crypto) (qep q : ℕ)
    (E : SessHndlMultiWireInSecValues) : ℝ≥0∞ :=
  let qR := min (2 * q) (q + 2)
  2 * ∑ _i ∈ Finset.range ((qep + 1) + 1),
    (2 * E.prng + fsPrivScalarBoundHndlMW C qR q E + 2 * fsPrivScalarBoundHndlMW C qR q E)

/-- Closed-form zero-DDH Forward-Secrecy multi-wire scalar session bound over the 7 symmetric/KDF/
multi-wire-AEAD bounds `E` (zero `CKA`, zero `DeliverForge`/hidden-salt). -/
@[expose] noncomputable def sessionHndlScalarBoundMW {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (qep q : ℕ) (δ : ℝ≥0∞) (E : SessHndlMultiWireInSecValues) : ℝ≥0∞ :=
  (2 * fig8AuthHndlScalarBoundMW C qep q E +
      fig8PrivHndlScalarBoundMW C qep q E +
      2 * refineConst C Dh encPt q qep δ +
      2 * (E.rootPrg + q * eps0IdealUnit C.F) +
      2 * E.rootPrg) +
    2 * E.extractPrf +
    2 * E.extractPrf +
    2 * (epoch0ChainForgeryTerm C.F q +
      (∑ _j ∈ Finset.range spkSwapHybridCount, (E.expandPrg + E.extractPrf)) +
      hop2CreateCollTerm Dh q + spkSwapSpuriousStepTerm C.F q +
      spkSwapCreationPointHitTerm Dh q + spkSwapHiddenScalarGuessTerm Dh q)

/-- Membership of all FS-AEAD multi-wire authentication mixture reductions (at fuel `qR`) in `cls`. -/
@[expose] def FsAuthRedsInClassesMW {Pt : Type} [DecidableEq Pt] {α : Type} (C : Crypto)
    (ℓ : ℕ) {encT : Pt → PublicKey} (oa : ProbComp α) (ida idb : α → IdentityKey) (qR : ℕ)
    (Rfs : ∀ o, FsCostedReds C protoSignalCodec ℓ encT (idsOf (ida o) (idb o)))
    (F : Bool → Bool → α → FsAdv Pt ℓ)
    (cls : SessHndlMultiWireAdvClasses Pt ℓ) : Prop :=
  (∀ j < fsSlotCount qR,
    let m := slotToHybridHopIndex qR j
    let la := isLookaheadHop m
    cls.chainPrg (m / 2)
      (prefixPrgAvg oa fun o =>
        fun mt =>
          evalTwoStage1 ((Rfs o).prgRedAuth m) qR false
            (fun _ => pubToADCosted (Rfs o) (F false la o)) mt) ∧
    cls.saltPrf
      (prefixPrfAvg oa fun o =>
        (Rfs o).lSaltRed.eval
          (fun _ => ((Rfs o).slotSaltRed m).eval
            (fun _ => multiSlotAdvAuthCosted qR (Rfs o) la (F false la o)) ()) ())) ∧
  (∀ la : Bool,
    cls.multiWireOtcca
      (prefixAdvAvg oa fun o =>
        prependIdsSlot (ida o, idb o) (multiSlotAdvAuthCosted qR (Rfs o) la (F true la o))))

/-- Membership of all FS-AEAD multi-wire privacy mixture reductions (at fuel `qR`) in `cls`. -/
@[expose] def FsMixRedsInClassesMW {Pt : Type} [DecidableEq Pt] {α : Type} (C : Crypto)
    (ℓ : ℕ) {encT : Pt → PublicKey} (oa : ProbComp α) (ida idb : α → IdentityKey) (qR : ℕ)
    (Rfs : ∀ o, FsCostedReds C protoSignalCodec ℓ encT (idsOf (ida o) (idb o)))
    (F : α → FsAdv Pt ℓ)
    (cls : SessHndlMultiWireAdvClasses Pt ℓ) : Prop :=
  (∀ j < fsSlotCount qR,
    let m := slotToHybridHopIndex qR j
    let la := isLookaheadHop m
    cls.chainPrg (m / 2)
      (prefixPrgAvg oa fun o =>
        fun mt =>
          evalTwoStage1 ((Rfs o).prgRedZero m) qR false
            (fun _ => pubToADCosted (Rfs o) (F o)) mt) ∧
    cls.saltPrf
      (prefixPrfAvg oa fun o =>
        (Rfs o).lSaltRed.eval
          (fun _ => ((Rfs o).slotSaltRed m).eval
            (fun _ => multiSlotAdvCosted qR (Rfs o) la (F o)) ()) ())) ∧
  (∀ la : Bool,
    cls.multiWireOtcca
      (prefixAdvAvg oa fun o =>
        prependIdsSlot (ida o, idb o) (multiSlotAdvCosted qR (Rfs o) la (F o))))

/-- Membership of every explicit symmetric/KDF/multi-wire-AEAD reduction appearing in the zero-DDH
Forward-Secrecy multi-wire session bound in `cls : SessHndlMultiWireAdvClasses Pt ℓ`. -/
@[expose] def SessHndlMultiWireRedsInClasses {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {α : Type} (ℓ : ℕ) (D : SessionCostedReductionFamily Pt ℓ)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (qep q : ℕ)
    (oa : ProbComp α) (ida idb : α → IdentityKey) (s : α → BitVec 256)
    (A : α → Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (cls : SessHndlMultiWireAdvClasses Pt ℓ) : Prop :=
  let R := fun o => D C K (ida o) (idb o) Dh encPt encT decT 0 qep q
  let Rspk := fun o => (R o).spk
  let A' := fun o => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A o)
  let qR := min (2 * q) (q + 2)
  let simAdv := fun o => (R o).simFig8.eval (fun _ => A' o) ()
  let challAdv := fun o => (R o).fig8.challSim.eval (fun _ => simAdv o) ()
  (∀ t ∈ Finset.Ico (healEpoch none) ((qep + 1) + 2),
    cls.prng
      (prefixAdvAvg oa fun o => ((R o).fig8.redPRNGAuth none t).eval (fun _ => challAdv o) ()) ∧
    ∀ j < q + 1,
      FsAuthRedsInClassesMW C ℓ oa ida idb qR (fun o => (R o).fs)
        (fun stage la o => ((R o).fig8.redFSAuth stage la j none t).eval (fun _ => challAdv o) ())
        cls) ∧
  (∀ i < (qep + 1) + 1,
    let privAdv := fun o => ((R o).fig8.privRedB i).eval (fun _ => simAdv o) ()
    cls.prng
      (prefixAdvAvg oa fun o => ((R o).fig8.redPRNGPriv none i).eval (fun _ => privAdv o) ()) ∧
    FsMixRedsInClassesMW C ℓ oa ida idb qR (fun o => (R o).fs)
      (fun o => ((R o).fig8.redFSPriv i).eval (fun _ => privAdv o) ()) cls ∧
    FsMixRedsInClassesMW C ℓ oa ida idb qR (fun o => (R o).fs)
      (fun o => ((R o).fig8.redFSPrivCoin i).eval (fun _ => privAdv o) ()) cls) ∧
  cls.rootPrg
    (prefixPrgAvg oa fun o => (R o).epoch0Red.eval (fun _ => A' o)) ∧
  cls.rootPrg
    (prefixPrgAvg oa fun o => (R o).uniformStartRed.eval (fun _ => A' o)) ∧
  cls.extractPrf
    (prefixPrfAvg oa fun o => evalSpkLeakRed (Rspk o).spkLeakRed (s o) (A o)) ∧
  cls.extractPrf
    (prefixPrfAvg oa fun o =>
      evalSpkLeakRedU (Rspk o).spkLeakRedU
        (fun x => evalSpkLeakRed (Rspk o).spkLeakRed x (A o))) ∧
  (∀ j < spkSwapHybridCount,
    cls.expandPrg
      (prefixPrgAvg oa fun o => evalSpkSwapPrgHybrid ((Rspk o).hop2PrgRedK j) (s o) (A o)) ∧
    cls.extractPrf
      (prefixPrfAvg oa fun o => evalSpkSwapPrfHybrid ((Rspk o).hop2PrfRedK j) (s o) (A o)))

/-! ## 3. Bridge: `SessMixMapsInPreds` (Clamped) → `SessHndlMultiWireRedsInClasses` (Raw) -/

private theorem none_mem_admissibleLastLeakGuesses (Δ t : ℕ) :
    (none : Option ℕ) ∈ admissibleLastLeakGuesses Δ t := by
  unfold admissibleLastLeakGuesses
  simp

/-- Projects `SessMixMapsInPreds` over `dslMaps q (v1SessionRedsHaltedClamped … 0 qep q)` into
`SessHndlMultiWireRedsInClasses` over `v1SessionRedsHaltedRaw` at the clamped epoch count
`min qep (q + 4)` for the native Word-RAM classes `sessHndlMPrimAdvClasses`. -/
theorem sessHndlMultiWireRedsInClasses_of_sessMixMapsInPreds_clamped
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ℓ : ℕ} {α : Type}
    (MP : ModelPrimBundle ℓ Pt)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (qep q w T D q_mprim : ℕ)
    (oa : ProbComp α) (ida idb : α → IdentityKey) (s : α → BitVec 256)
    (A : α → SessAdv ℓ)
    (hMix : SessMixMapsInPreds oa ida idb qep q s
      (sessMPrimLeafPredsEqOn ℓ Pt MP w T D q q_mprim)
      (fun o => dslMaps q
        (v1SessionRedsHaltedClamped ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep q))
      A) :
    SessHndlMultiWireRedsInClasses ℓ (v1SessionRedsHaltedRaw ℓ) C K Dh encPt encT decT
      (min qep (q + 4)) q oa ida idb s A
      (sessHndlMPrimAdvClasses ℓ Pt MP w T D q q_mprim) := by
  let qep_c := min qep (q + 4)
  have hqep_c_le : qep_c ≤ qep := Nat.min_le_left _ _
  let Rraw := fun o => v1SessionRedsHaltedRaw ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep_c q
  let Rcl := fun o => v1SessionRedsHaltedClamped ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep q
  have hEqFields : ∀ o,
      Rcl o =
        if qep ≤ q + 4 then Rraw o
        else clampSessionCostedReductions (q + 4) (Rraw o) := by
    intro o
    dsimp only [Rcl, Rraw, qep_c]
    rw [v1SessionRedsHaltedClamped_eq]
    by_cases hle : qep ≤ q + 4
    · simp only [hle, ↓reduceIte, Nat.min_eq_left hle]
      exact clampSessionCostedReductionFamily_of_le ℓ (v1SessionRedsHaltedRaw ℓ)
        C K (ida o) (idb o) Dh encPt encT decT 0 hle
    · have hgt : q + 4 < qep := Nat.lt_of_not_ge hle
      simp only [hle, ↓reduceIte, Nat.min_eq_right hgt.le]
      exact clampSessionCostedReductionFamily_of_gt ℓ (v1SessionRedsHaltedRaw ℓ)
        C K (ida o) (idb o) Dh encPt encT decT 0 hgt
  have hSpk : ∀ o, (Rcl o).spk = (Rraw o).spk := fun o => by
    rw [hEqFields o]; split_ifs <;> rfl
  have hFs : ∀ o, (Rcl o).fs = (Rraw o).fs := fun o => by
    rw [hEqFields o]; split_ifs <;> rfl
  have hSimFig8 : ∀ o, (Rcl o).simFig8 = (Rraw o).simFig8 := fun o => by
    rw [hEqFields o]; split_ifs <;> rfl
  have hEpoch0 : ∀ o, (Rcl o).epoch0Red = (Rraw o).epoch0Red := fun o => by
    rw [hEqFields o]; split_ifs <;> rfl
  have hUnif : ∀ o, (Rcl o).uniformStartRed = (Rraw o).uniformStartRed := fun o => by
    rw [hEqFields o]; split_ifs <;> rfl
  have hChallSim : ∀ o, (Rcl o).fig8.challSim = (Rraw o).fig8.challSim := fun o => by
    rw [hEqFields o]; split_ifs <;> rfl
  have hPrivRedB : ∀ o i, i < (qep_c + 1) + 1 →
      (Rcl o).fig8.privRedB i = (Rraw o).fig8.privRedB i := fun o i hi => by
    rw [hEqFields o]
    split_ifs with hle
    · rfl
    · have hmin : qep_c = q + 4 := Nat.min_eq_right (Nat.le_of_not_ge hle)
      have hi' : i < (q + 4 + 1) + 1 := hmin ▸ hi
      simp only [clampSessionCostedReductions, clampFig8CostedReds, hi', ↓reduceIte]
  have hRedPRNGAuth : ∀ o t, t ∈ Finset.Ico (healEpoch none) ((qep_c + 1) + 2) →
      (Rcl o).fig8.redPRNGAuth none t = (Rraw o).fig8.redPRNGAuth none t := fun o t ht => by
    rw [hEqFields o]
    split_ifs with hle
    · rfl
    · have hmin : qep_c = q + 4 := Nat.min_eq_right (Nat.le_of_not_ge hle)
      have ht' : t ∈ Finset.Ico (healEpoch none) ((q + 4 + 1) + 2) := hmin ▸ ht
      have hcond : (none : Option ℕ) ∈ admissibleLastLeakGuesses (2 + 1) ((q + 4 + 1) + 1) ∧
          t ∈ Finset.Ico (healEpoch none) ((q + 4 + 1) + 2) :=
        ⟨none_mem_admissibleLastLeakGuesses _ _, ht'⟩
      simp only [clampSessionCostedReductions, clampFig8CostedReds, hcond.1, hcond.2, and_self,
        ↓reduceIte]
  have hRedFSAuth : ∀ o stage la j t, t ∈ Finset.Ico (healEpoch none) ((qep_c + 1) + 2) →
      (Rcl o).fig8.redFSAuth stage la j none t = (Rraw o).fig8.redFSAuth stage la j none t :=
    fun o stage la j t ht => by
      rw [hEqFields o]
      split_ifs with hle
      · rfl
      · have hmin : qep_c = q + 4 := Nat.min_eq_right (Nat.le_of_not_ge hle)
        have ht' : t ∈ Finset.Ico (healEpoch none) ((q + 4 + 1) + 2) := hmin ▸ ht
        have hcond : (none : Option ℕ) ∈ admissibleLastLeakGuesses (2 + 1) ((q + 4 + 1) + 1) ∧
            t ∈ Finset.Ico (healEpoch none) ((q + 4 + 1) + 2) :=
          ⟨none_mem_admissibleLastLeakGuesses _ _, ht'⟩
        simp only [clampSessionCostedReductions, clampFig8CostedReds, hcond.1, hcond.2, and_self,
          ↓reduceIte]
  have hRedPRNGPriv : ∀ o i, i < (qep_c + 1) + 1 →
      (Rcl o).fig8.redPRNGPriv none i = (Rraw o).fig8.redPRNGPriv none i := fun o i hi => by
    rw [hEqFields o]
    split_ifs with hle
    · rfl
    · have hmin : qep_c = q + 4 := Nat.min_eq_right (Nat.le_of_not_ge hle)
      have hi' : i < (q + 4 + 1) + 1 := hmin ▸ hi
      simp only [clampSessionCostedReductions, clampFig8CostedReds, hi', ↓reduceIte]
  have hRedFSPriv : ∀ o i, i < (qep_c + 1) + 1 →
      (Rcl o).fig8.redFSPriv i = (Rraw o).fig8.redFSPriv i := fun o i hi => by
    rw [hEqFields o]
    split_ifs with hle
    · rfl
    · have hmin : qep_c = q + 4 := Nat.min_eq_right (Nat.le_of_not_ge hle)
      have hi' : i < (q + 4 + 1) + 1 := hmin ▸ hi
      simp only [clampSessionCostedReductions, clampFig8CostedReds, hi', ↓reduceIte]
  have hRedFSPrivCoin : ∀ o i, i < (qep_c + 1) + 1 →
      (Rcl o).fig8.redFSPrivCoin i = (Rraw o).fig8.redFSPrivCoin i := fun o i hi => by
    rw [hEqFields o]
    split_ifs with hle
    · rfl
    · have hmin : qep_c = q + 4 := Nat.min_eq_right (Nat.le_of_not_ge hle)
      have hi' : i < (q + 4 + 1) + 1 := hmin ▸ hi
      simp only [clampSessionCostedReductions, clampFig8CostedReds, hi', ↓reduceIte]
  unfold SessHndlMultiWireRedsInClasses
  dsimp only [sessHndlMPrimAdvClasses, FsAuthRedsInClassesMW, FsMixRedsInClassesMW]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have ht' : t ∈ Finset.Ico (healEpoch none) ((qep + 1) + 2) :=
      Finset.Ico_subset_Ico_right (by omega) ht
    have hAuth := (hMix.fig8Auth none (none_mem_admissibleLastLeakGuesses _ _)).2 t ht'
    refine ⟨?_, ?_⟩
    · have hP := hAuth.1.2
      convert hP using 2
      ext o
      dsimp only [dslMaps, Computational.Proofs.WordRAM.Session.DslMaps.fig8DslMaps]
      rw [hRedPRNGAuth o t ht, hChallSim o, hSimFig8 o]
    · intro j hj
      have hFsA := hAuth.2 j (Finset.mem_range.mpr hj)
      refine ⟨fun slot hslot => ?_, fun la => ?_⟩
      · have hS := hFsA.1 slot (Finset.mem_range.mpr hslot)
        refine ⟨⟨slotToHybridHopIndex_div_two_lt hslot, ?_⟩, ?_⟩
        · convert hS.1 using 2
          ext o
          dsimp only [dslMaps, Computational.Proofs.WordRAM.Session.DslMaps.fsDslMaps,
            Computational.Proofs.WordRAM.Session.DslMaps.fig8DslMaps]
          rw [hFs o, hRedFSAuth o _ _ j t ht, hChallSim o, hSimFig8 o]; rfl
        · convert hS.2 using 2
          ext o
          dsimp only [dslMaps, Computational.Proofs.WordRAM.Session.DslMaps.fsDslMaps,
            Computational.Proofs.WordRAM.Session.DslMaps.fig8DslMaps]
          rw [hFs o, hRedFSAuth o _ _ j t ht, hChallSim o, hSimFig8 o]; rfl
      · have hMW := hFsA.2 la
        convert hMW using 2
        ext o
        dsimp only [dslMaps, Computational.Proofs.WordRAM.Session.DslMaps.fsDslMaps,
          Computational.Proofs.WordRAM.Session.DslMaps.fig8DslMaps]
        rw [hFs o, hRedFSAuth o _ _ j t ht, hChallSim o, hSimFig8 o]; rfl
  · intro i hi
    have hi' : i ∈ Finset.range ((qep + 1) + 1) := Finset.mem_range.mpr (by omega)
    have hPriv := hMix.fig8Priv i hi'
    refine ⟨?_, ?_, ?_⟩
    · have hP := (hPriv.1 none (none_mem_admissibleLastLeakGuesses _ _)).2.2.2
      convert hP using 2
      ext o
      dsimp only [dslMaps, Computational.Proofs.WordRAM.Session.DslMaps.fig8DslMaps]
      rw [hRedPRNGPriv o i hi, hPrivRedB o i hi, hSimFig8 o]
    · refine ⟨fun slot hslot => ?_, fun la => ?_⟩
      · have hS := hPriv.2.1.1 slot (Finset.mem_range.mpr hslot)
        refine ⟨⟨slotToHybridHopIndex_div_two_lt hslot, ?_⟩, ?_⟩
        · convert hS.1 using 2
          ext o
          dsimp only [dslMaps, Computational.Proofs.WordRAM.Session.DslMaps.fsDslMaps,
            Computational.Proofs.WordRAM.Session.DslMaps.fig8DslMaps]
          rw [hFs o, hRedFSPriv o i hi, hPrivRedB o i hi, hSimFig8 o]; rfl
        · convert hS.2 using 2
          ext o
          dsimp only [dslMaps, Computational.Proofs.WordRAM.Session.DslMaps.fsDslMaps,
            Computational.Proofs.WordRAM.Session.DslMaps.fig8DslMaps]
          rw [hFs o, hRedFSPriv o i hi, hPrivRedB o i hi, hSimFig8 o]; rfl
      · have hMW := hPriv.2.1.2 la
        convert hMW using 2
        ext o
        dsimp only [dslMaps, Computational.Proofs.WordRAM.Session.DslMaps.fsDslMaps,
          Computational.Proofs.WordRAM.Session.DslMaps.fig8DslMaps]
        rw [hFs o, hRedFSPriv o i hi, hPrivRedB o i hi, hSimFig8 o]; rfl
    · refine ⟨fun slot hslot => ?_, fun la => ?_⟩
      · have hS := hPriv.2.2.1 slot (Finset.mem_range.mpr hslot)
        refine ⟨⟨slotToHybridHopIndex_div_two_lt hslot, ?_⟩, ?_⟩
        · convert hS.1 using 2
          ext o
          dsimp only [dslMaps, Computational.Proofs.WordRAM.Session.DslMaps.fsDslMaps,
            Computational.Proofs.WordRAM.Session.DslMaps.fig8DslMaps]
          rw [hFs o, hRedFSPrivCoin o i hi, hPrivRedB o i hi, hSimFig8 o]; rfl
        · convert hS.2 using 2
          ext o
          dsimp only [dslMaps, Computational.Proofs.WordRAM.Session.DslMaps.fsDslMaps,
            Computational.Proofs.WordRAM.Session.DslMaps.fig8DslMaps]
          rw [hFs o, hRedFSPrivCoin o i hi, hPrivRedB o i hi, hSimFig8 o]; rfl
      · have hMW := hPriv.2.2.2 la
        convert hMW using 2
        ext o
        dsimp only [dslMaps, Computational.Proofs.WordRAM.Session.DslMaps.fsDslMaps,
          Computational.Proofs.WordRAM.Session.DslMaps.fig8DslMaps]
        rw [hFs o, hRedFSPrivCoin o i hi, hPrivRedB o i hi, hSimFig8 o]; rfl
  · convert hMix.epoch0 using 2
    ext o
    dsimp only [dslMaps]
    rw [hEpoch0 o]
  · convert hMix.uniformStart using 2
    ext o
    dsimp only [dslMaps]
    rw [hUnif o]
  · convert hMix.spkLeak using 2
    ext o
    dsimp only [dslMaps, Computational.Proofs.WordRAM.Session.DslMaps.spkDslMaps]
    rw [hSpk o]
  · convert hMix.spkLeakU using 2
    ext o
    dsimp only [dslMaps, Computational.Proofs.WordRAM.Session.DslMaps.spkDslMaps]
    rw [hSpk o]
  · intro j hj
    refine ⟨?_, ?_⟩
    · convert hMix.hop2Prg j (Finset.mem_range.mpr hj) using 2
      ext o
      dsimp only [dslMaps, Computational.Proofs.WordRAM.Session.DslMaps.spkDslMaps]
      rw [hSpk o]
    · convert hMix.hop2Prf j (Finset.mem_range.mpr hj) using 2
      ext o
      dsimp only [dslMaps, Computational.Proofs.WordRAM.Session.DslMaps.spkDslMaps]
      rw [hSpk o]

/-! ## 4. Zero-DDH Forward-Secrecy Multi-Wire Single-Session Confidentiality Bound -/

private noncomputable def fig8MixHndlAuthV1MW {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {α : Type} (C : Crypto) (K : MlKem) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep q : ℕ) (oa : ProbComp α) (ida idb : α → IdentityKey)
    (R : ∀ o, SessionCostedReductions Pt ℓ C K (ida o) (idb o) Dh encPt encT decT lam)
    (A : α → Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes) : ℝ≥0∞ :=
  let qR := min (2 * q) (q + 2)
  let simAdv : α → Fig8Adv Pt ℓ := fun o => (R o).simFig8.eval (fun _ => A o) ()
  let challAdv : α → Fig8Adv Pt ℓ := fun o => (R o).fig8.challSim.eval (fun _ => simAdv o) ()
  2 * ((∑ t ∈ Finset.Ico (healEpoch none) ((qep + 1) + 2),
        (2 * PRFPRNG.advantage (rootPRNG C.F encPt)
            (prefixAdvAvg oa fun o => ((R o).fig8.redPRNGAuth none t).eval (fun _ => challAdv o) ()) +
          ∑ j ∈ Finset.range (q + 1),
            fsAeadAuthMixtureCompBoundMW C protoSignalCodec ℓ oa qR (fun o => (R o).fs)
              (fun stage la o =>
                ((R o).fig8.redFSAuth stage la j none t).eval (fun _ => challAdv o) ()))) +
      8 * macForgeryTerm C q)

private noncomputable def fig8MixHndlPrivV1MW {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {α : Type} (C : Crypto) (K : MlKem) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep q : ℕ) (oa : ProbComp α) (ida idb : α → IdentityKey)
    (R : ∀ o, SessionCostedReductions Pt ℓ C K (ida o) (idb o) Dh encPt encT decT lam)
    (A : α → Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes) : ℝ≥0∞ :=
  let qR := min (2 * q) (q + 2)
  let simAdv : α → Fig8Adv Pt ℓ := fun o => (R o).simFig8.eval (fun _ => A o) ()
  2 * ∑ i ∈ Finset.range ((qep + 1) + 1),
    let privAdv : α → Fig8Adv Pt ℓ := fun o => ((R o).fig8.privRedB i).eval (fun _ => simAdv o) ()
    (2 * PRFPRNG.advantage (rootPRNG C.F encPt)
        (prefixAdvAvg oa fun o => ((R o).fig8.redPRNGPriv none i).eval (fun _ => privAdv o) ()) +
      fsAeadMixtureBoundMW C protoSignalCodec ℓ oa qR q (fun o => (R o).fs)
        (fun o => ((R o).fig8.redFSPriv i).eval (fun _ => privAdv o) ()) +
      2 * fsAeadMixtureBoundMW C protoSignalCodec ℓ oa qR q (fun o => (R o).fs)
        (fun o => ((R o).fig8.redFSPrivCoin i).eval (fun _ => privAdv o) ()))

private noncomputable def uniformStartHndlMixtureBoundMW {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {α : Type} (C : Crypto) (K : MlKem) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep q : ℕ) (δ : ℝ≥0∞) (oa : ProbComp α) (ida idb : α → IdentityKey)
    (R : ∀ o, SessionCostedReductions Pt ℓ C K (ida o) (idb o) Dh encPt encT decT lam)
    (A : α → Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes) : ℝ≥0∞ :=
  let A' := fun o => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A o)
  2 * fig8MixHndlAuthV1MW C K ℓ Dh encPt encT decT lam qep q oa ida idb R A' +
    fig8MixHndlPrivV1MW C K ℓ Dh encPt encT decT lam qep q oa ida idb R A' +
    2 * refineConst C Dh encPt q qep δ +
    2 * ((rootKdfAsPrg C.F (encPt 0)).prgAdvantage
          (prefixPrgAvg oa fun o => (R o).epoch0Red.eval (fun _ => A' o)) +
        q * eps0IdealUnit C.F) +
    2 * (rootKdfAsPrg C.F (encPt 0)).prgAdvantage
        (prefixPrgAvg oa fun o => (R o).uniformStartRed.eval (fun _ => A' o))

private noncomputable def sessionHndlAdvantageBoundMW {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {α : Type} (ℓ : ℕ) (D : SessionCostedReductionFamily Pt ℓ)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (qep q : ℕ) (δ : ℝ≥0∞)
    (oa : ProbComp α) (ida idb : α → IdentityKey) (s : α → BitVec 256)
    (A : α → Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes) : ℝ≥0∞ :=
  let R := fun o => D C K (ida o) (idb o) Dh encPt encT decT 0 qep q
  let Rspk := fun o => (R o).spk
  uniformStartHndlMixtureBoundMW C K ℓ Dh encPt encT decT 0 qep q δ oa ida idb R A +
    2 * (extractPRF C.F encPt).prfAdvantage
        (prefixPrfAvg oa (fun o => evalSpkLeakRed (Rspk o).spkLeakRed (s o) (A o))) +
    2 * (extractPRF C.F encPt).prfAdvantage
        (prefixPrfAvg oa (fun o =>
          evalSpkLeakRedU (Rspk o).spkLeakRedU
            (fun x => evalSpkLeakRed (Rspk o).spkLeakRed x (A o)))) +
    2 * (epoch0ChainForgeryTerm C.F q +
      (∑ j ∈ Finset.range spkSwapHybridCount,
        ((expandPRG C.F).prgAdvantage
            (prefixPrgAvg oa (fun o => evalSpkSwapPrgHybrid ((Rspk o).hop2PrgRedK j) (s o) (A o))) +
          (extractPRF C.F encPt).prfAdvantage
            (prefixPrfAvg oa (fun o => evalSpkSwapPrfHybrid ((Rspk o).hop2PrfRedK j) (s o) (A o))))) +
      hop2CreateCollTerm Dh q + spkSwapSpuriousStepTerm C.F q +
      spkSwapCreationPointHitTerm Dh q + spkSwapHiddenScalarGuessTerm Dh q)

private lemma evalDist_bind_apply_mw {α β : Type} [MeasurableSpace β] [DiscreteMeasurableSpace β]
    (oa : ProbComp α) (ob : α → ProbComp β) (s : Set β) :
    letI : MeasurableSpace α := ⊤
    𝒟[oa >>= ob] s = ∫⁻ a, 𝒟[ob a] s ∂𝒟[oa] := by
  let _ : MeasurableSpace α := ⊤
  have _ : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  rw [evalDist_bind_of_discrete,
    MeasureTheory.Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable]

private theorem fsMixBias_le_fsAeadMixtureBoundMW_of_fsOk_mw {Pt α : Type} [DecidableEq Pt]
    (Z : Crypto) (hD : ∀ k x, Z.D k (Z.E k x) = x) {ℓ : ℕ} (hℓ : ℓ < 10 ^ 6)
    (encT : Pt → PublicKey) (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey)
    (oa : ProbComp α) (idOf : α → Party → IdentityKey) (qR qd : ℕ)
    (hqR32 : qR + 25002 < 2 ^ 32)
    (Rfs : ∀ o, FsCostedReds Z protoSignalCodec ℓ encT (idOf o))
    (hRfs : ∀ o, Rfs o = fsCostedRedsInst Z protoSignalCodec ℓ encT (idOf o) qR)
    (B_cost B_sem : α → FsAdv Pt ℓ)
    (hEq : (oa >>= fun o => CryptoGames.FSAEAD.game (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) (B_cost o)) =ᵈ
      (oa >>= fun o => CryptoGames.FSAEAD.game (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) (B_sem o)))
    (hOk : ∀ o, FsOkAtomic ℓ qR qd (B_cost o)) :
    𝒟[oa >>= fun o => CryptoGames.FSAEAD.game (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) (B_sem o)].boolBias ≤
      fsAeadMixtureBoundMW Z protoSignalCodec ℓ oa qR qd Rfs B_cost := by
  rw [← hEq.evalDist_eq,
    show Rfs = (fun o => fsCostedRedsInst Z protoSignalCodec ℓ encT (idOf o) qR) from funext hRfs,
    fsAeadMixtureBoundMW_inst_eq Z ℓ encT oa idOf qR qd hℓ hinj B_cost
      (fun o => (hOk o).1.1) (fun o => (hOk o).2)]
  exact lFS_bound_mix_mw Z hD protoSignalCodec signalRoundTripShort_proto
    signalEncodeFits32_proto ℓ (by omega) encT hinj hdum oa idOf 25000 le_rfl
    B_cost qR qd (fun o => (hOk o).1.1) (fun o => (hOk o).1.2.1) hqR32
    (fun o => (hOk o).1.2.2.1) (fun o => (hOk o).1.2.2.2.1)
    (fun o => (hOk o).1.2.2.2.2.1) (fun o => (hOk o).1.2.2.2.2.2)

private theorem fig8MixAuth_of_simFig8_le_fig8MixHndlAuthV1MW_of_smFsGuarded
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {α : Type}
    (Z : Crypto) (K : MlKem)
    (hD : ∀ k x, Z.D k (Z.E k x) = x) {ℓ : ℕ} (hℓ : ℓ < 10 ^ 6) (Dh : DHFun (BitVec 256) Pt)
    (hDh : Dh.Commutes) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey) (lam : Pt)
    (qep q : ℕ) (hq32 : 2 * q + 25002 < 2 ^ 32) (oa : ProbComp α) (ida idb : α → IdentityKey)
    (R : ∀ o, SessionCostedReductions Pt ℓ Z K (ida o) (idb o) Dh encPt encT decT lam)
    (A : α → Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hqSim : ∀ o, MakesAtMostQueries ((R o).simFig8.eval (fun _ => A o) ()) q)
    (hshSim : ∀ o, CryptoGames.LibsignalSM.Proofs.SessionShort.SendMsgsOk
      (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1)
      ((R o).simFig8.eval (fun _ => A o) ()))
    (hgSim : ∀ o, CryptoGames.LibsignalSM.Proofs.SessionShort.GuardedSMShort
      ((R o).simFig8.eval (fun _ => A o) ()))
    (hfsSim : ∀ o, SmFsGuarded false ((R o).simFig8.eval (fun _ => A o) ()))
    (hfig8 : ∀ o, (R o).fig8 =
      (v1SessionReds ℓ Z K (ida o) (idb o) Dh encPt encT decT lam qep q).fig8)
    (hfs : ∀ o, (R o).fs =
      (v1SessionReds ℓ Z K (ida o) (idb o) Dh encPt encT decT lam qep q).fs) :
    let simAdv : α → Fig8Adv Pt ℓ := fun o => (R o).simFig8.eval (fun _ => A o) ()
    2 * ∑ tL ∈ admissibleLastLeakGuesses (2 + 1) ((qep + 1) + 1),
      𝒟[oa >>= fun o =>
        bucketAuthGame
          (lFig8 Dh encPt Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000 lam)
          (2 + 1) (qep + 1) tL
          (CryptoGames.SM.Thm1.challSim (2 + 1) (qep + 1) (simAdv o))] {true} ≤
      fig8MixHndlAuthV1MW Z K ℓ Dh encPt encT decT lam qep q oa ida idb R A := by
  intro simAdv
  let _ : MeasurableSpace α := ⊤
  let idOf : α → Party → IdentityKey := fun o => idsOf (ida o) (idb o)
  let B0 : ℕ := (q + 1) * (CryptoGames.LibsignalSession.maxForwardJumps + 1)
  let B : α → Fig8Adv Pt ℓ := fun o => CryptoGames.SM.Thm1.challSim (2 + 1) (qep + 1) (simAdv o)
  have hfsB : ∀ o, SmFsGuarded false (B o) := fun o =>
    smFsGuarded_challSim (2 + 1) (qep + 1) (simAdv o) (hfsSim o)
  have hnone_mem : (none : Option ℕ) ∈ admissibleLastLeakGuesses (2 + 1) ((qep + 1) + 1) :=
    none_mem_admissibleLastLeakGuesses _ _
  have hSumCollapse :
      ∑ tL ∈ admissibleLastLeakGuesses (2 + 1) ((qep + 1) + 1),
        𝒟[oa >>= fun o =>
          bucketAuthGame
            (lFig8 Dh encPt Z protoSignalCodec ℓ encT (idOf o) 25000 lam)
            (2 + 1) (qep + 1) tL (B o)] {true} =
      𝒟[oa >>= fun o =>
        bucketAuthGame
          (lFig8 Dh encPt Z protoSignalCodec ℓ encT (idOf o) 25000 lam)
          (2 + 1) (qep + 1) none (B o)] {true} := by
    rw [Finset.sum_eq_single_of_mem none hnone_mem]
    intro tL _ hne
    cases tL with
    | none => exact absurd rfl hne
    | some l =>
      rw [evalDist_bind_apply_mw]
      have h0 : ∀ o, 𝒟[bucketAuthGame
          (lFig8 Dh encPt Z protoSignalCodec ℓ encT (idOf o) 25000 lam)
          (2 + 1) (qep + 1) (some l) (B o)] {true} = 0 := fun o =>
        bucketAuthGame_some_eq_zero_of_smFsGuarded _ (2 + 1) (qep + 1) l (B o) (hfsB o)
      simp [h0]
  rw [hSumCollapse]
  unfold fig8MixHndlAuthV1MW
  dsimp only
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  have hChallField : ∀ o, (R o).fig8.challSim =
      (Computational.Proofs.SessionCostedFig8.Bundles.fig8RedsInst Dh encPt Z protoSignalCodec ℓ
        encT (idOf o) lam (qep + 1) q).challSim := fun o => by rw [hfig8 o]; rfl
  have hFsInst : ∀ o, (R o).fs =
      fsCostedRedsInst Z protoSignalCodec ℓ encT (idOf o) (min (2 * q) (q + 2)) := fun o => by
    rw [hfs o]; rfl
  have hChallEq : ∀ o,
      (R o).fig8.challSim.eval (fun _ => simAdv o) () = B o := fun o => by
    rw [hChallField o]
    exact Computational.Proofs.SessionCostedFig8.BundlesEval.fig8RedsInst_challSim_eval
      Dh encPt Z protoSignalCodec ℓ hℓ encT (idOf o) lam (qep + 1) q (simAdv o) (hqSim o)
  have hqB : ∀ o, MakesAtMostQueries (B o) q := fun o =>
    CryptoGames.SM.Thm1.challSim_queries (2 + 1) (qep + 1) (simAdv o) q (hqSim o)
  have heqB : ∀ o, CryptoGames.SM.EqualPubChalls (fun m : LibsignalMsgPublicPart × Plain ℓ => m.1) (B o) :=
    fun o => CryptoGames.LibsignalSM.Proofs.RestrictedReds.challSim_equalPub (2 + 1) (qep + 1)
      (fun m : LibsignalMsgPublicPart × Plain ℓ => m.1) (simAdv o)
  have hshB0 : ∀ o, CryptoGames.LibsignalSM.Proofs.SessionShort.SendMsgsOk
      (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) (B o) := fun o =>
    CryptoGames.LibsignalSM.Proofs.SessionShort.challSim_sendOk (2 + 1) (qep + 1)
      (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) (simAdv o) (hshSim o)
  have hshB : ∀ o, CryptoGames.LibsignalSM.Proofs.SessionShort.FSAEADRed.SendMsgsOk
      (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) (B o) := fun o =>
    CryptoGames.LibsignalSM.Proofs.QueryBounds.isQueryBoundP_congr
      (by rintro (_ | ((((_ | _) | _) | _) | _)) <;> rfl) (hshB0 o)
  have hgB : ∀ o, CryptoGames.LibsignalSM.Proofs.SessionShort.GuardedSMShort (B o) := fun o =>
    CryptoGames.LibsignalSM.Proofs.SessionShort.challSim_guardedSMShort (2 + 1) (qep + 1)
      (simAdv o) (hgSim o)
  have hHop1 :
      𝒟[oa >>= fun o =>
          bucketAuthGame
            (lFig8 Dh encPt Z protoSignalCodec ℓ encT (idOf o) 25000 lam)
            (2 + 1) (qep + 1) none (B o)] {true} ≤
        𝒟[oa >>= fun o =>
          CryptoGames.CKA.branch (dhScheme Dh) 1 0 true
            (redCKAAuthBucket (dhScheme Dh) (rootPRNG Z.F encPt)
              (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) lam 1 (qep + 1) none (B o))] {true} := by
    have hle1 :
        𝒟[oa >>= fun o =>
            bucketAuthGame
              (lFig8 Dh encPt Z protoSignalCodec ℓ encT (idOf o) 25000 lam)
              (2 + 1) (qep + 1) none (B o)] {true} ≤
          𝒟[oa >>= fun o =>
            CryptoGames.CKA.branch (dhScheme Dh) 1 0 false
              (redCKAAuthBucket (dhScheme Dh) (rootPRNG Z.F encPt)
                (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) lam 1 (qep + 1) none (B o))] {true} :=
      CryptoGames.SM.Construction.AuthL11.evalDist_bind_mono oa _ _ fun o _ =>
        lemma9_bucket_at (dhScheme Dh) (rootPRNG Z.F encPt)
          (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) lam 1 (qep + 1)
          (dhScheme_correct Dh hDh) none (B o)
    have hckaz :
        (oa >>= fun o => CryptoGames.CKA.branch (dhScheme Dh) 1 0 false
            (redCKAAuthBucket (dhScheme Dh) (rootPRNG Z.F encPt)
              (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) lam 1 (qep + 1) none (B o))) =
        (oa >>= fun o => CryptoGames.CKA.branch (dhScheme Dh) 1 0 true
            (redCKAAuthBucket (dhScheme Dh) (rootPRNG Z.F encPt)
              (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) lam 1 (qep + 1) none (B o))) :=
      bind_congr fun o => (cka_branch_zero_eq (dhScheme Dh) 1 _).symm
    rwa [hckaz] at hle1
  have hHop2 := cka_branch_true_redCKAAuthBucket_mix_le_sum_two_mul_prng_add_par
    (dhScheme Dh) (rootPRNG Z.F encPt) lam 1 (qep + 1) (dhScheme_correct Dh hDh) oa
    (fun o => lFS Z protoSignalCodec ℓ encT (idOf o) 25000) none hnone_mem B
  have hPRNGSum :
      (∑ t ∈ Finset.Ico (healEpoch none) ((qep + 1) + 2),
        2 * (𝒟[oa >>= fun o => PRFPRNG.branch (rootPRNG Z.F encPt) true
              (redPRNGAuthBucketHybrid (dhScheme Dh) (rootPRNG Z.F encPt)
                (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) lam 1 (qep + 1) none t (B o))].boolDist
          𝒟[oa >>= fun o => PRFPRNG.branch (rootPRNG Z.F encPt) false
              (redPRNGAuthBucketHybrid (dhScheme Dh) (rootPRNG Z.F encPt)
                (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) lam 1 (qep + 1) none t (B o))])) ≤
      ∑ t ∈ Finset.Ico (healEpoch none) ((qep + 1) + 2),
        2 * PRFPRNG.advantage (rootPRNG Z.F encPt)
          (prefixAdvAvg oa fun o =>
            ((R o).fig8.redPRNGAuth none t).eval
              (fun _ => (R o).fig8.challSim.eval (fun _ => simAdv o) ()) ()) := by
    refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ zero_le
    rw [prng_boolDist_mix_eq_advantage]
    simp only [hChallEq]
    refine le_of_eq ?_
    symm
    change PRFPRNG.advantage (rootPRNG Z.F encPt) (advAvg oa _) =
      PRFPRNG.advantage (rootPRNG Z.F encPt) (advAvg oa _)
    have hPRNGCoin : ∀ o,
        Computational.Proofs.ReductionDsl.PureAuxMacroLift.CoinSimEquiv _
          (((R o).fig8.redPRNGAuth none t).eval (fun _ => B o) ())
          ((redPRNGAuthBucketHybridProg
              (q + 1) B0 1 (qep + 1) CryptoGames.LibsignalSession.maxForwardJumps none t :
            ReductionDsl.CostedReduction
              (Computational.Proofs.SessionCostedFig8.Bundles.fig8CkaOpsShallow ℓ Pt Z Dh encPt encT
                (idOf o) lam B0)
              (PRFPRNG.prngIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
                (BitVec 256) (BitVec 256) (BitVec 256)
                (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
                (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
                ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
              _ _ .unit .unit .bool .bool).eval (fun _ => B o) ()) := fun o => by
      rw [hfig8 o]
      exact Computational.Proofs.SessionCostedFig8.BundlesEval.compilePrngAtomic_coinSimEquiv
        ℓ Pt Z Dh encPt encT (idOf o) lam hℓ B0 _ (B o)
    rw [Computational.Proofs.SessionCostedFig8.QuerySubsumes.prngAdvantage_advAvg_congr
      (rootPRNG Z.F encPt) oa hPRNGCoin]
    rw [PRFPRNG.advantage_eq_boolDist, PRFPRNG.advantage_eq_boolDist,
      prngBranch_avg, prngBranch_avg, prngBranch_avg, prngBranch_avg]
    have hBr : ∀ b,
        (oa >>= fun o => PRFPRNG.branch (rootPRNG Z.F encPt) b
          ((redPRNGAuthBucketHybridProg
              (q + 1) B0 1 (qep + 1) CryptoGames.LibsignalSession.maxForwardJumps none t :
            ReductionDsl.CostedReduction
              (Computational.Proofs.SessionCostedFig8.Bundles.fig8CkaOpsShallow ℓ Pt Z Dh encPt encT
                (idOf o) lam B0)
              (PRFPRNG.prngIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
                (BitVec 256) (BitVec 256) (BitVec 256)
                (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
                (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
                ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
              _ _ .unit .unit .bool .bool).eval (fun _ => B o) ())) =
        (oa >>= fun o => PRFPRNG.branch (rootPRNG Z.F encPt) b
          (redPRNGAuthBucketHybrid (dhScheme Dh) (rootPRNG Z.F encPt)
            (lFS Z protoSignalCodec ℓ encT (idOf o) CryptoGames.LibsignalSession.maxForwardJumps)
            lam 1 (qep + 1) none t (B o))) :=
      fun b => bind_congr fun o => by
        rw [Computational.Proofs.SessionCostedFig8.BucketPRNGSwap.redPRNGAuthBucketHybridProg_branch_eval_atomic
          Dh encPt Z ℓ encT (idOf o) lam (qep + 1) q none t (B o) (hqB o) b,
          Computational.Proofs.SessionCostedFig8.BucketPRNGSwap.redPRNGAuthBucketHybrid_atomic_eq
            Dh (rootPRNG Z.F encPt) Z ℓ encT (idOf o) lam B0 q 1 (qep + 1) none t
            (Nat.le_refl _) (B o) q (hqB o) (Nat.le_refl q) (hshB0 o)]
    rw [hBr true, hBr false]; rfl
  have hFSAuth :=
    Computational.Proofs.SessionCostedDFStage2Auth.localAuthBucketMix_par_le_sum_fsAeadAuthMixtureCompBoundMW
      Z hD hℓ Dh hDh encPt encT hinj hdum oa idOf lam (qep + 1) q hq32
      (fun o => (R o).fs) hFsInst none B hqB heqB hshB hgB
      (fun stage la j t o =>
        ((R o).fig8.redFSAuth stage la j none t).eval
          (fun _ => (R o).fig8.challSim.eval (fun _ => simAdv o) ()) ())
      (fun j t _ _ _ stage la o => by rw [hChallEq o, hfig8 o]; rfl)
  have hReassoc : ∀ s a b c d : ℝ≥0∞, s + a + b + c + d = s + (a + b + c + d) :=
    fun _ _ _ _ _ => by ac_rfl
  rw [hReassoc] at hHop2
  refine hHop1.trans (hHop2.trans ?_)
  refine (add_le_add hPRNGSum hFSAuth).trans_eq ?_
  rw [← add_assoc, ← Finset.sum_add_distrib]

private theorem fig8MixPriv_of_simFig8_le_fig8MixHndlPrivV1MW_of_smFsGuarded
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {α : Type}
    (Z : Crypto) (K : MlKem)
    (hD : ∀ k x, Z.D k (Z.E k x) = x) {ℓ : ℕ} (hℓ : ℓ < 10 ^ 6) (Dh : DHFun (BitVec 256) Pt)
    (hDh : Dh.Commutes) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey) (lam : Pt)
    (qep q : ℕ) (hq32 : 2 * q + 25002 < 2 ^ 32) (oa : ProbComp α) (ida idb : α → IdentityKey)
    (R : ∀ o, SessionCostedReductions Pt ℓ Z K (ida o) (idb o) Dh encPt encT decT lam)
    (A : α → Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hqSim : ∀ o, MakesAtMostQueries ((R o).simFig8.eval (fun _ => A o) ()) q)
    (hshSim : ∀ o, CryptoGames.LibsignalSM.Proofs.SessionShort.SendMsgsOk
      (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1)
      ((R o).simFig8.eval (fun _ => A o) ()))
    (hgSim : ∀ o, CryptoGames.LibsignalSM.Proofs.SessionShort.GuardedSMShort
      ((R o).simFig8.eval (fun _ => A o) ()))
    (hfsSim : ∀ o, SmFsGuarded false ((R o).simFig8.eval (fun _ => A o) ()))
    (hfig8 : ∀ o, (R o).fig8 =
      (v1SessionReds ℓ Z K (ida o) (idb o) Dh encPt encT decT lam qep q).fig8)
    (hfs : ∀ o, (R o).fs =
      (v1SessionReds ℓ Z K (ida o) (idb o) Dh encPt encT decT lam qep q).fs)
    (heqSim : ∀ o ∈ support oa,
      CryptoGames.SM.EqualPubChalls (fun m : LibsignalMsgPublicPart × Plain ℓ => m.1)
        ((R o).simFig8.eval (fun _ => A o) ())) :
    𝒟[oa >>= fun o => CryptoGames.SM.game (lFig8 Dh encPt Z protoSignalCodec ℓ encT
        (idsOf (ida o) (idb o)) 25000 lam) (2 + 1) (qep + 1) Config.h2
        ((R o).simFig8.eval (fun _ => A o) ())].boolBias ≤
      fig8MixHndlPrivV1MW Z K ℓ Dh encPt encT decT lam qep q oa ida idb R A := by
  let _ : MeasurableSpace α := ⊤
  let idOf : α → Party → IdentityKey := fun o => idsOf (ida o) (idb o)
  let simAdv : α → Fig8Adv Pt ℓ := fun o => (R o).simFig8.eval (fun _ => A o) ()
  let Rfig8 : ∀ o, CryptoVerification.LibsignalSession.Fig8CostedReds Dh encPt Z protoSignalCodec ℓ encT (idOf o) lam :=
    fun o => Computational.Proofs.SessionCostedFig8.Bundles.fig8RedsInst Dh encPt Z
      protoSignalCodec ℓ encT (idOf o) lam (qep + 1) q
  have hPrivBField : ∀ o, (R o).fig8.privRedB = (Rfig8 o).privRedB := fun o => by rw [hfig8 o]; rfl
  have hPRNGPrivField : ∀ o, (R o).fig8.redPRNGPriv = (Rfig8 o).redPRNGPriv := fun o => by rw [hfig8 o]; rfl
  have hFSPrivField : ∀ o, (R o).fig8.redFSPriv = (Rfig8 o).redFSPriv := fun o => by rw [hfig8 o]; rfl
  have hFSPrivCoinField : ∀ o, (R o).fig8.redFSPrivCoin = (Rfig8 o).redFSPrivCoin := fun o => by rw [hfig8 o]; rfl
  have hFsInst : ∀ o, (R o).fs =
      fsCostedRedsInst Z protoSignalCodec ℓ encT (idOf o) (min (2 * q) (q + 2)) :=
    fun o => by rw [hfs o]; rfl
  let privAdv : ℕ → α → Fig8Adv Pt ℓ := fun i o =>
    CryptoGames.SM.ThmB.privRedB (2 + 1) (qep + 1) i (lBlank ℓ) (simAdv o)
  have hPrivEq : ∀ i o,
      ((R o).fig8.privRedB i).eval (fun _ => simAdv o) () = privAdv i o := fun i o => by
    rw [hPrivBField o]
    exact Computational.Proofs.SessionCostedFig8.BundlesEval.fig8RedsInst_privRedB_eval
      Dh encPt Z protoSignalCodec ℓ hℓ encT (idOf o) lam (qep + 1) q i (simAdv o) (hqSim o)
  have hqPriv : ∀ i o, MakesAtMostQueries (privAdv i o) q := fun i o =>
    CryptoGames.LibsignalSM.Proofs.PrivRedQueries.privRedB_queries
      (2 + 1) (qep + 1) i (lBlank ℓ) (simAdv o) q (hqSim o)
  have hshPriv : ∀ i o, CryptoGames.LibsignalSM.Proofs.SessionShort.SendMsgsOk
      (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) (privAdv i o) := fun i o =>
    CryptoGames.LibsignalSM.Proofs.SessionShort.privRedB_sendOk (2 + 1) (qep + 1) i
      (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1)
      (lBlank ℓ) (fun _ => rfl) (simAdv o) (hshSim o)
  have hfsPriv : ∀ i o, SmFsGuarded false (privAdv i o) := fun i o =>
    smFsGuarded_privRedB (2 + 1) (qep + 1) i (lBlank ℓ) (simAdv o) (hfsSim o)
  have hqR32 : min (2 * q) (q + 2) + 25002 < 2 ^ 32 := by omega
  have h18 := CryptoGames.SM.lemma18_h2_blank_mix_stage2
    (fun o => lFig8 Dh encPt Z protoSignalCodec ℓ encT (idOf o) 25000 lam)
    (2 + 1) (qep + 1) (by omega) oa (fun m : LibsignalMsgPublicPart × Plain ℓ => m.1) (lBlank ℓ)
    (fun _ _ h => congrArg (·, default) h) simAdv heqSim
  refine h18.trans ?_
  unfold fig8MixHndlPrivV1MW
  dsimp only
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) zero_le
  have h12 := theorem12_stage2_mix_fsGuarded
    (dhScheme Dh) (rootPRNG Z.F encPt) lam 1 (qep + 1) (dhScheme_correct Dh hDh) oa
    (fun o => lFS Z protoSignalCodec ℓ encT (idOf o) 25000) i (privAdv i) (hfsPriv i)
  refine h12.trans ?_
  refine add_le_add (add_le_add ?_ ?_) ?_
  · rw [prng_boolDist_mix_eq_advantage]
    refine le_of_eq (congrArg (2 * ·) ?_)
    symm
    have hPrivEq' : ∀ o, ((R o).fig8.privRedB i).eval
        (fun _ => (R o).simFig8.eval (fun _ => A o) ()) () = privAdv i o := hPrivEq i
    simp only [hPrivEq', hPRNGPrivField]
    change PRFPRNG.advantage (rootPRNG Z.F encPt) (advAvg oa _) =
      PRFPRNG.advantage (rootPRNG Z.F encPt) (advAvg oa _)
    exact _root_.CryptoVerification.LibsignalSession.fig8RedsInst_redPRNGPriv_advAvg_advantage
      Dh encPt Z protoSignalCodec rfl ℓ hℓ encT oa idOf lam (qep + 1) q none i
      (privAdv i) (hqPriv i) (hshPriv i)
  · refine fsMixBias_le_fsAeadMixtureBoundMW_of_fsOk_mw Z hD hℓ encT hinj hdum oa
      idOf (min (2 * q) (q + 2)) q hqR32 (fun o => (R o).fs) hFsInst _ _ ?_ ?_
    · refine EvalDistEq.rfl.bind fun o => ?_
      rw [hPrivEq i o, hFSPrivField o]
      exact Computational.Proofs.SessionCostedDFStage2Priv.fig8RedsInst_redFSPriv_semantic_game_evalDistEq
        Dh encPt Z protoSignalCodec rfl ℓ hℓ encT (idOf o) lam (qep + 1) q i
        (privAdv i o) (hqPriv i o) (hshPriv i o)
    · intro o
      rw [hFSPrivField o, hPrivBField o]
      exact (Computational.Proofs.SessionCostedFig8.RedFSUniSafePost.fig8RedsInst_priv_fsOk_min_and_encAtomicShort
        Dh encPt Z protoSignalCodec rfl ℓ hℓ encT (idOf o) lam (qep + 1) q i
        (simAdv o) (hqSim o) (hshSim o) (hgSim o)).1
  · refine mul_le_mul_of_nonneg_left
      (fsMixBias_le_fsAeadMixtureBoundMW_of_fsOk_mw Z hD hℓ encT hinj hdum oa
        idOf (min (2 * q) (q + 2)) q hqR32 (fun o => (R o).fs) hFsInst _ _ ?_ ?_) zero_le
    · refine EvalDistEq.rfl.bind fun o => ?_
      rw [hPrivEq i o, hFSPrivCoinField o]
      exact Computational.Proofs.SessionCostedDFStage2Priv.fig8RedsInst_redFSPrivCoin_semantic_game_evalDistEq
        Dh encPt Z protoSignalCodec rfl ℓ hℓ encT (idOf o) lam (qep + 1) q i
        (privAdv i o) (hqPriv i o) (hshPriv i o)
    · intro o
      rw [hFSPrivCoinField o, hPrivBField o]
      exact (Computational.Proofs.SessionCostedFig8.RedFSUniSafePost.fig8RedsInst_priv_fsOk_min_and_encAtomicShort
        Dh encPt Z protoSignalCodec rfl ℓ hℓ encT (idOf o) lam (qep + 1) q i
        (simAdv o) (hqSim o) (hshSim o) (hgSim o)).2

private theorem prngAdvantage_prefixAdvAvg_congr_of_support_mw
    {KR Sig I K α : Type} [SampleableType KR] [SampleableType I] [SampleableType K] [DecidableEq I]
    (prng : PRFPRNG KR Sig I K) (oa : ProbComp α)
    (D₁ D₂ : α → PRFPRNG.Adversary Sig I K) (hD : ∀ o ∈ support oa, D₁ o = D₂ o) :
    prng.advantage (prefixAdvAvg oa D₁) = prng.advantage (prefixAdvAvg oa D₂) := by
  have hb : ∀ b, 𝒟[oa >>= fun o => PRFPRNG.branch prng b (D₁ o)] =
      𝒟[oa >>= fun o => PRFPRNG.branch prng b (D₂ o)] := fun b =>
    evalDist_bind_congr_of_support oa _ _ fun o ho => by rw [hD o ho]
  rw [PRFPRNG.advantage_eq_boolDist, PRFPRNG.advantage_eq_boolDist]
  change (𝒟[PRFPRNG.branch prng true (advAvg oa D₁)].boolDist
      𝒟[PRFPRNG.branch prng false (advAvg oa D₁)]) =
    (𝒟[PRFPRNG.branch prng true (advAvg oa D₂)].boolDist
      𝒟[PRFPRNG.branch prng false (advAvg oa D₂)])
  rw [prngBranch_avg, prngBranch_avg, prngBranch_avg, prngBranch_avg, hb true, hb false]

private theorem uniformStartHndlMixtureBoundMW_congr_of_support
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {α : Type}
    (Z : Crypto) (K : MlKem) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) (δ : ℝ≥0∞) (oa : ProbComp α) (ida idb : α → IdentityKey)
    (R : ∀ o, SessionCostedReductions Pt ℓ Z K (ida o) (idb o) Dh encPt encT decT lam)
    (A₁ A₂ : α → Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hA : ∀ o ∈ support oa, A₁ o = A₂ o) :
    uniformStartHndlMixtureBoundMW Z K ℓ Dh encPt encT decT lam qep q δ oa ida idb R A₁ =
      uniformStartHndlMixtureBoundMW Z K ℓ Dh encPt encT decT lam qep q δ oa ida idb R A₂ := by
  have hRef : ∀ o ∈ support oa,
      CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A₁ o) =
        CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A₂ o) := fun o ho => by rw [hA o ho]
  have hFsAuth : ∀ {F₁ F₂ : Bool → Bool → α → FsAdv Pt ℓ},
      (∀ stage la, ∀ o ∈ support oa, F₁ stage la o = F₂ stage la o) →
      fsAeadAuthMixtureCompBoundMW Z protoSignalCodec ℓ oa (min (2 * q) (q + 2)) (fun o => (R o).fs) F₁ =
      fsAeadAuthMixtureCompBoundMW Z protoSignalCodec ℓ oa (min (2 * q) (q + 2)) (fun o => (R o).fs) F₂ := by
    intro F₁ F₂ hF
    unfold fsAeadAuthMixtureCompBoundMW
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_) (congrArg₂ (· + ·) ?_ ?_)
    · dsimp only
      refine congrArg₂ (· + ·) ?_ ?_
      · exact CryptoVerification.E2E.Signed.prgAdvantage_prgAvg_congr_of_support' _ oa _ _
          fun o ho => by rw [hF false _ o ho]
      · exact congrArg (2 * ·)
          (CryptoVerification.E2E.Signed.prfAdvantage_prfAvg_congr_of_support' _ oa _ _
            fun o ho => by rw [hF false _ o ho])
    · exact multiWireOtccaAdvantage_prefixAdvAvg_congr_of_support Z protoSignalCodec ℓ encT oa _ _
        fun o ho => by rw [hF true false o ho]
    · exact multiWireOtccaAdvantage_prefixAdvAvg_congr_of_support Z protoSignalCodec ℓ encT oa _ _
        fun o ho => by rw [hF true true o ho]
  have hFsMix : ∀ {F₁ F₂ : α → FsAdv Pt ℓ},
      (∀ o ∈ support oa, F₁ o = F₂ o) →
      fsAeadMixtureBoundMW Z protoSignalCodec ℓ oa (min (2 * q) (q + 2)) q (fun o => (R o).fs) F₁ =
      fsAeadMixtureBoundMW Z protoSignalCodec ℓ oa (min (2 * q) (q + 2)) q (fun o => (R o).fs) F₂ := by
    intro F₁ F₂ hF
    unfold fsAeadMixtureBoundMW CryptoVerification.E2E.fsChainPrgMixtureTerm
    refine congrArg₂ (· + ·)
      (congrArg (2 * ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_) (congrArg₂ (· + ·) ?_ ?_)))
      rfl
    · dsimp only
      refine congrArg₂ (· + ·) ?_ ?_
      · exact CryptoVerification.E2E.Signed.prgAdvantage_prgAvg_congr_of_support' _ oa _ _
          fun o ho => by rw [hF o ho]
      · exact congrArg (2 * ·)
          (CryptoVerification.E2E.Signed.prfAdvantage_prfAvg_congr_of_support' _ oa _ _
            fun o ho => by rw [hF o ho])
    · exact multiWireOtccaAdvantage_prefixAdvAvg_congr_of_support Z protoSignalCodec ℓ encT oa _ _
        fun o ho => by rw [hF o ho]
    · exact multiWireOtccaAdvantage_prefixAdvAvg_congr_of_support Z protoSignalCodec ℓ encT oa _ _
        fun o ho => by rw [hF o ho]
  unfold uniformStartHndlMixtureBoundMW fig8MixHndlAuthV1MW fig8MixHndlPrivV1MW
  dsimp only
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) rfl) ?_) ?_
  · refine congrArg (2 * ·) (congrArg (2 * ·) (congrArg (· + _) (Finset.sum_congr rfl fun t _ => ?_)))
    refine congrArg₂ (· + ·) ?_ ?_
    · exact congrArg (2 * ·) (prngAdvantage_prefixAdvAvg_congr_of_support_mw _ oa _ _
        fun o ho => by rw [hRef o ho])
    · exact Finset.sum_congr rfl fun j _ => hFsAuth fun _ _ o ho => by rw [hRef o ho]
  · refine congrArg (2 * ·) (Finset.sum_congr rfl fun i _ => ?_)
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · exact congrArg (2 * ·) (prngAdvantage_prefixAdvAvg_congr_of_support_mw _ oa _ _
        fun o ho => by rw [hRef o ho])
    · exact hFsMix fun o ho => by rw [hRef o ho]
    · exact congrArg (2 * ·) (hFsMix fun o ho => by rw [hRef o ho])
  · exact congrArg (2 * ·) (congrArg (· + _)
      (CryptoVerification.E2E.Signed.prgAdvantage_prgAvg_congr_of_support' _ oa _ _
        fun o ho => by rw [hRef o ho]))
  · exact congrArg (2 * ·) (CryptoVerification.E2E.Signed.prgAdvantage_prgAvg_congr_of_support' _ oa _ _
      fun o ho => by rw [hRef o ho])

private theorem sessionHndlAdvantageBoundMW_le_scalar
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {α : Type}
    (ℓ : ℕ) (D : SessionCostedReductionFamily Pt ℓ)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (qep q : ℕ) (δ : ℝ≥0∞)
    (oa : ProbComp α) (ida idb : α → IdentityKey) (s : α → BitVec 256)
    (A : α → Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (cls : SessHndlMultiWireAdvClasses Pt ℓ) (E : SessHndlMultiWireInSecValues)
    (hE : SessHndlMultiWirePrimitiveBounds C encPt encT ℓ cls E)
    (hMem : SessHndlMultiWireRedsInClasses ℓ D C K Dh encPt encT decT qep q oa ida idb s A cls) :
    sessionHndlAdvantageBoundMW ℓ D C K Dh encPt encT decT qep q δ oa ida idb s A ≤
      sessionHndlScalarBoundMW C Dh encPt qep q δ E := by
  obtain ⟨hPrng, hChain, hSalt, hMW, hRoot, hExt, hExp⟩ := hE
  obtain ⟨hAuth, hPriv, hEp0, hUnif, hSpkL, hSpkLU, hHop2⟩ := hMem
  have hFsAuth : ∀ {Rfs : ∀ o, FsCostedReds C protoSignalCodec ℓ encT (idsOf (ida o) (idb o))}
      {F : Bool → Bool → α → FsAdv Pt ℓ} {qR : ℕ},
      FsAuthRedsInClassesMW C ℓ oa ida idb qR Rfs F cls →
      fsAeadAuthMixtureCompBoundMW C protoSignalCodec ℓ oa qR Rfs F ≤
        fsSlotScalarBoundHndlMW qR E := by
    intro Rfs F qR hF
    unfold fsAeadAuthMixtureCompBoundMW fsSlotScalarBoundHndlMW
    refine add_le_add (Finset.sum_le_sum fun j hj => ?_) ?_
    · have hj' := hF.1 j (Finset.mem_range.mp hj)
      exact add_le_add (hChain _ _ hj'.1) (mul_le_mul_of_nonneg_left (hSalt _ hj'.2) zero_le)
    · rw [two_mul]
      exact add_le_add (hMW _ (hF.2 false)) (hMW _ (hF.2 true))
  have hFsMix : ∀ {Rfs : ∀ o, FsCostedReds C protoSignalCodec ℓ encT (idsOf (ida o) (idb o))}
      {F : α → FsAdv Pt ℓ} {qR qd : ℕ},
      FsMixRedsInClassesMW C ℓ oa ida idb qR Rfs F cls →
      fsAeadMixtureBoundMW C protoSignalCodec ℓ oa qR qd Rfs F ≤
        fsPrivScalarBoundHndlMW C qR qd E := by
    intro Rfs F qR qd hF
    unfold fsAeadMixtureBoundMW fsPrivScalarBoundHndlMW fsSlotScalarBoundHndlMW
      CryptoVerification.E2E.fsChainPrgMixtureTerm
    refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add (Finset.sum_le_sum fun j hj => ?_) ?_) zero_le) le_rfl
    · have hj' := hF.1 j (Finset.mem_range.mp hj)
      exact add_le_add (hChain _ _ hj'.1) (mul_le_mul_of_nonneg_left (hSalt _ hj'.2) zero_le)
    · rw [two_mul]
      exact add_le_add (hMW _ (hF.2 false)) (hMW _ (hF.2 true))
  unfold sessionHndlAdvantageBoundMW sessionHndlScalarBoundMW uniformStartHndlMixtureBoundMW
    fig8MixHndlAuthV1MW fig8MixHndlPrivV1MW fig8AuthHndlScalarBoundMW fig8PrivHndlScalarBoundMW
  dsimp only
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  · refine add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) le_rfl) ?_) ?_
    · refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add
        (Finset.sum_le_sum fun t ht => ?_) le_rfl) zero_le) zero_le
      have ht' := hAuth t ht
      refine add_le_add (mul_le_mul_of_nonneg_left (hPrng _ ht'.1) zero_le)
        (Finset.sum_le_sum fun j hj => hFsAuth (ht'.2 j (Finset.mem_range.mp hj)))
    · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) zero_le
      have hi' := hPriv i (Finset.mem_range.mp hi)
      refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hPrng _ hi'.1) zero_le)
        (hFsMix hi'.2.1)) (mul_le_mul_of_nonneg_left (hFsMix hi'.2.2) zero_le)
    · exact mul_le_mul_of_nonneg_left (add_le_add (hRoot _ hEp0) le_rfl) zero_le
    · exact mul_le_mul_of_nonneg_left (hRoot _ hUnif) zero_le
  · exact mul_le_mul_of_nonneg_left (hExt _ hSpkL) zero_le
  · exact mul_le_mul_of_nonneg_left (hExt _ hSpkLU) zero_le
  · refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add le_rfl
      (Finset.sum_le_sum fun j hj => ?_)) le_rfl) le_rfl) le_rfl) le_rfl) zero_le
    have hj' := hHop2 j (Finset.mem_range.mp hj)
    exact add_le_add (hExp _ hj'.1) (hExt _ hj'.2)

/-- **Zero-DDH Forward-Secrecy multi-wire single-session confidentiality bound:**
combines `#1654` Forward-Secrecy (`SmFsGuarded false`) with `#1629` multi-wire OT-CCA hoisting,
collapsing `gameRTrackHalted` directly into `sessionHndlScalarBoundMW` over `cls` and `E`. -/
theorem boolBias_gameRTrackHalted_hndl_mw_le_scalar
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {α : Type}
    (ℓ : ℕ) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt)
    (hK : Encaps1Total K) (hD : ∀ k x, C.D k (C.E k x) = x)
    (hℓ : ℓ < 10 ^ 6) (hDh : Dh.Commutes) (hX : X25519RealizesDh C Dh encPt encT)
    (hdec : ∀ T, decT (encT T) = some T) (hdum : ∀ T, encT T ≠ dummyKey)
    (hz : ∀ x, Dh.dh x 0 = 0) (hker : DhKerUniform Dh)
    (qep q : ℕ) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (δ : ℝ≥0∞)
    (hδ : ∀ Q : Pt, 𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256))] {x | Dh.dh x Dh.base = Q} ≤ δ)
    (oa : ProbComp α) (ida idb : α → IdentityKey) (s : α → BitVec 256)
    (A : α → Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hA : ∀ o ∈ support oa, MakesAtMostQueries (A o) q)
    (hfs : ∀ o ∈ support oa, SmFsGuarded false (A o))
    (cls : SessHndlMultiWireAdvClasses Pt ℓ) (E : SessHndlMultiWireInSecValues)
    (hE : SessHndlMultiWirePrimitiveBounds C encPt encT ℓ cls E)
    (hMem : SessHndlMultiWireRedsInClasses ℓ (v1SessionRedsHaltedRaw (Pt := Pt) ℓ)
      C K Dh encPt encT decT (min qep (q + 4)) q oa ida idb s A cls) :
    𝒟[oa >>= fun o =>
        Prod.fst <$>
          gameRTrackHalted sampledSessionPqrOf C.F K
            (sessionSchemeFixedSpk
              (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) (ida o) (idb o))
              ℓ (s o))
            3 qep (configRefuseEarlyBobCorr decT encT) (A o)].boolBias ≤
      sessionHndlScalarBoundMW C Dh encPt (min qep (q + 4)) q δ E := by
  have hMain :
      𝒟[oa >>= fun o =>
          Prod.fst <$>
            gameRTrackHalted sampledSessionPqrOf C.F K
              (sessionSchemeFixedSpk
                (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) (ida o) (idb o))
                ℓ (s o))
              3 qep (configRefuseEarlyBobCorr decT encT) (A o)].boolBias ≤
        sessionHndlAdvantageBoundMW ℓ (v1SessionRedsHaltedRaw (Pt := Pt) ℓ)
          C K Dh encPt encT decT (min qep (q + 4)) q δ oa ida idb s A := by
    let spqr := spqrV1SessionUniformCoins C.F K
    let adm := ratchetKeyAdmissible protoSignalCodec decT encT
    have hinj : Function.Injective encT := fun x y h =>
      Option.some.inj (by rw [← hdec x, ← hdec y, h])
    have hℓ31 : ℓ < 2 ^ 31 := by omega
    have h_clamp :=
      evalDist_mixGameRTrackHalted_min_eq sampledSessionPqrOf C.F K
        (fun o => paramsIdsWithSpqr C spqr (ida o) (idb o)) (fun _ => rfl)
        ℓ 3 qep q s (configRefuseEarlyBobCorr decT encT) oa A hA
    rw [h_clamp]
    set qep_c := min qep (q + 4)
    obtain ⟨A', hsup, hq', hfs'⟩ :
        ∃ A' : α → Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes,
          (∀ o ∈ support oa, A' o = A o) ∧ (∀ o, MakesAtMostQueries (A' o) q) ∧
          (∀ o, SmFsGuarded false (A' o)) := by
      classical
      refine ⟨fun o => if o ∈ support oa then A o
          else (pure false : OracleComp (unifSpec + CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes) Bool),
        fun o ho => by simp [ho], fun o => ?_, fun o => ?_⟩
      · dsimp only; split_ifs with ho
        · exact hA o ho
        · exact trivial
      · dsimp only; split_ifs with ho
        · exact hfs o ho
        · trivial
    let A'' : α → Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes := fun o =>
      CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A' o)
    have hA''Eq : ∀ o, (A' o).refuseCorrB0 = A'' o := fun o => (refuseCorrB0_eq (A' o)).symm
    have hq'' : ∀ o, MakesAtMostQueries (A'' o) q := fun o => by
      rw [← hA''Eq o]
      exact CryptoVerification.E2E.RefuseCorrB0.refuseCorrB0_queries (A' o) q (hq' o)
    have hfs'' : ∀ o, SmFsGuarded false (A'' o) := fun o => by
      rw [← hA''Eq o]
      exact smFsGuarded_refuseCorrB0 (A' o) (hfs' o)
    have hSpk := boolBias_mixSpkTrackHaltedWithSpqr_le_of_support
      C K hℓ31 Dh hDh encPt encT decT hX hdec hz qep_c q oa ida idb s A
      (fun o x P₁ P₂ => hker (s o) x P₁ P₂) hA
    set R := fun o => v1SessionRedsHaltedRaw (Pt := Pt) ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep_c q
    have hspkAg := fun o => spkCostedEvalAgreesGen_v1SessionRedsHaltedRaw (Pt := Pt)
      ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep_c q
    have hUE := fun o => uniformEpoch0CostedEvalAgreesGen_v1SessionRedsHaltedRaw (Pt := Pt)
      ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep_c q
    have hSim := fun o => simFig8CostedEvalAgreesGen_v1SessionRedsHaltedRaw (Pt := Pt)
      ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep_c q
    have hfig8 : ∀ o, (R o).fig8 =
        (v1SessionReds ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep_c q).fig8 := fun o =>
      (CryptoVerification.E2E.v1SessionRedsHaltedRaw_fig8 ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep_c q).trans
        (v1SessionReds_fig8 ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep_c q).symm
    have hfsR : ∀ o, (R o).fs =
        (v1SessionReds ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep_c q).fs := fun o =>
      (CryptoVerification.E2E.v1SessionRedsHaltedRaw_fs ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep_c q).trans
        (v1SessionReds_fs ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep_c q).symm
    have hU_congr :
        𝒟[oa >>= fun o => Prod.fst <$> gameRTrackHalted pqrOfSessionU C.F K
            (sessionSchemeU (paramsIdsWithSpqr C spqr (ida o) (idb o)) ℓ) 3 qep_c
            (configRefuseEarlyBobCorr decT encT) (A o)] =
        𝒟[oa >>= fun o => Prod.fst <$> gameRTrackHalted pqrOfSessionU C.F K
            (sessionSchemeU (paramsIdsWithSpqr C spqr (ida o) (idb o)) ℓ) 3 qep_c
            (configRefuseEarlyBobCorr decT encT) (A' o)] :=
      evalDist_bind_congr_of_support oa _ _ fun o ho => by rw [hsup o ho]
    have hU_step := boolBias_mixUTrackHaltedWithSpqr_le C K spqr encPt (0 : Pt) encT decT qep_c
      oa ida idb A'
    simp_rw [hA''Eq] at hU_step
    have hR_step := boolBias_mixRTrackHalted_le_v1 C K hK hℓ Dh hDh encPt encT decT
      hX hdec hD hinj hdum hz (0 : Pt) qep_c q hq32 δ hδ oa ida idb A'' hq''
    have hEps0_step := evalDist_mixEps0TrackHalted_le_v1 C K hℓ Dh encPt encT decT
      hX hdec hinj hdum (0 : Pt) qep_c q oa ida idb A'' hq''
    have hHid_zero :
        𝒟[oa >>= fun o => CryptoGames.LibsignalSM.Proofs.Refinement.hiddenSaltGameTrackHalted
            (paramsV1 C K (ida o) (idb o)) K ℓ Dh encPt encT decT (idsOf (ida o) (idb o))
            0 qep_c (A'' o)] {true} = 0 := by
      let _ : MeasurableSpace α := ⊤
      rw [evalDist_bind_apply_mw]
      have h0 : ∀ o, 𝒟[CryptoGames.LibsignalSM.Proofs.Refinement.hiddenSaltGameTrackHalted
          (paramsV1 C K (ida o) (idb o)) K ℓ Dh encPt encT decT (idsOf (ida o) (idb o))
          0 qep_c (A'' o)] {true} = 0 := fun o =>
        hiddenSaltGameTrackHalted_eq_zero_of_smFsGuarded _ K ℓ Dh encPt encT decT _ 0 qep_c (A'' o) (hfs'' o)
      simp [h0]
    have hS := fun o => hSim o hℓ (A'' o) (hq'' o)
    have hfsSim : ∀ o, SmFsGuarded false ((R o).simFig8.eval (fun _ => A'' o) ()) := fun o =>
      smFsGuarded_simFig8RedProgHalted_eval hℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep_c q
        (A'' o) (hq'' o) (hfs'' o)
    have hFig8_auth := fig8MixAuth_of_simFig8_le_fig8MixHndlAuthV1MW_of_smFsGuarded
      C K hD hℓ Dh hDh encPt encT decT hinj hdum 0 qep_c q (by omega) oa ida idb R A''
      (fun o => (hS o).1) (fun o => (hS o).2.2.1) (fun o => (hS o).2.2.2.1) hfsSim hfig8 hfsR
    have hFig8_priv := fig8MixPriv_of_simFig8_le_fig8MixHndlPrivV1MW_of_smFsGuarded
      C K hD hℓ Dh hDh encPt encT decT hinj hdum 0 qep_c q (by omega) oa ida idb R A''
      (fun o => (hS o).1) (fun o => (hS o).2.2.1) (fun o => (hS o).2.2.2.1) hfsSim hfig8 hfsR
      (fun o _ => (hS o).2.1)
    have hFig8_bias :
        𝒟[oa >>= fun o => CryptoGames.SM.game (lFig8 Dh encPt C protoSignalCodec ℓ encT
            (idsOf (ida o) (idb o)) 25000 0) 3 (qep_c + 1) Config.h1
            (libsignalToModularSchemeSimHalted (paramsV1 C K (ida o) (idb o)) K ℓ Dh encPt encT decT
              (idsOf (ida o) (idb o)) 0 qep_c (A'' o))].boolBias ≤
          fig8MixHndlAuthV1MW C K ℓ Dh encPt encT decT 0 qep_c q oa ida idb R A'' +
          fig8MixHndlPrivV1MW C K ℓ Dh encPt encT decT 0 qep_c q oa ida idb R A'' := by
      have hGame :
          (oa >>= fun o => CryptoGames.SM.game (lFig8 Dh encPt C protoSignalCodec ℓ encT
            (idsOf (ida o) (idb o)) 25000 0) 3 (qep_c + 1) Config.h1
            (libsignalToModularSchemeSimHalted (paramsV1 C K (ida o) (idb o)) K ℓ Dh encPt encT decT
              (idsOf (ida o) (idb o)) 0 qep_c (A'' o))) =
          (oa >>= fun o => CryptoGames.SM.game (lFig8 Dh encPt C protoSignalCodec ℓ encT
            (idsOf (ida o) (idb o)) 25000 0) 3 (qep_c + 1) Config.h1
            ((R o).simFig8.eval (fun _ => A'' o) ())) :=
        bind_congr fun o => (hS o).2.2.2.2.1.symm
      rw [hGame]
      have h17 := lemma17_bucket_mix
        (fun o => lFig8 Dh encPt C protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000 0)
        (2 + 1) (qep_c + 1) (by omega) oa (fun o => (R o).simFig8.eval (fun _ => A'' o) ())
      calc _ ≤ _ := h17
        _ ≤ fig8MixHndlPrivV1MW C K ℓ Dh encPt encT decT 0 qep_c q oa ida idb R A'' +
            fig8MixHndlAuthV1MW C K ℓ Dh encPt encT decT 0 qep_c q oa ida idb R A'' :=
          add_le_add hFig8_priv hFig8_auth
        _ = _ := add_comm _ _
    have hWin_bound :
        2 * 𝒟[oa >>= fun o => simCNoneWinEventHalted (paramsV1 C K (ida o) (idb o)) K ℓ Dh
            encPt encT decT (idsOf (ida o) (idb o)) 0 qep_c (A'' o)] {true} ≤
          fig8MixHndlAuthV1MW C K ℓ Dh encPt encT decT 0 qep_c q oa ida idb R A'' := by
      have hWin :
          𝒟[oa >>= fun o => simCNoneWinEventHalted (paramsV1 C K (ida o) (idb o)) K ℓ Dh
              encPt encT decT (idsOf (ida o) (idb o)) 0 qep_c (A'' o)] {true} ≤
            ∑ tL ∈ admissibleLastLeakGuesses (2 + 1) ((qep_c + 1) + 1),
              𝒟[oa >>= fun o =>
                bucketAuthGame
                  (lFig8 Dh encPt C protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000 0)
                  (2 + 1) (qep_c + 1) tL
                  (CryptoGames.SM.Thm1.challSim (2 + 1) (qep_c + 1)
                    ((R o).simFig8.eval (fun _ => A'' o) ()))] {true} :=
        Computational.Proofs.E2E.Fig8Stage2MixHelpers.evalDist_bind_apply_le_sum oa _ _ _ fun o => by
          have hwin := (hS o).2.2.2.2.2
          dsimp only at hwin
          rw [hwin]
          exact run_win_prob_le_bucketAuth
            (lFig8 Dh encPt C protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000 0)
            (2 + 1) (qep_c + 1) (by omega) ((R o).simFig8.eval (fun _ => A'' o) ())
      exact (mul_le_mul_right hWin 2).trans hFig8_auth
    have hUsEq :
        (CryptoVerification.E2E.Signed.prgAvg oa fun o =>
          uniformStartDistinguisherTrackHalted (paramsIdsWithSpqr C spqr (ida o) (idb o)) K ℓ
            (configR1OnCurve adm) qep_c (A'' o)) =
        (prefixPrgAvg oa fun o => (R o).uniformStartRed.eval (fun _ => A'' o)) := by
      funext rc
      unfold CryptoVerification.E2E.Signed.prgAvg prefixPrgAvg
      congr 1; funext o
      exact ((hUE o hℓ (A'' o) (hq'' o) rc).1).symm
    have hEps0Eq :
        (CryptoVerification.E2E.Signed.prgAvg oa fun o =>
          epoch0DistinguisherTrackHalted (paramsV1 C K (ida o) (idb o)) K ℓ adm qep_c (A'' o)) =
        (prefixPrgAvg oa fun o => (R o).epoch0Red.eval (fun _ => A'' o)) := by
      funext rc
      unfold CryptoVerification.E2E.Signed.prgAvg prefixPrgAvg
      congr 1; funext o
      exact ((hUE o hℓ (A'' o) (hq'' o) rc).2).symm
    have hU_bound :
        𝒟[oa >>= fun o => Prod.fst <$> gameRTrackHalted pqrOfSessionU C.F K
            (sessionSchemeU (paramsIdsWithSpqr C spqr (ida o) (idb o)) ℓ) 3 qep_c
            (configRefuseEarlyBobCorr decT encT) (A o)].boolBias ≤
          uniformStartHndlMixtureBoundMW C K ℓ Dh encPt encT decT 0 qep_c q δ oa ida idb R A := by
      rw [hU_congr, ← uniformStartHndlMixtureBoundMW_congr_of_support C K ℓ Dh encPt encT decT
        0 qep_c q δ oa ida idb R A' A hsup]
      rw [hUsEq] at hU_step
      rw [hEps0Eq] at hEps0_step
      simp only [hHid_zero, add_zero] at hR_step
      refine hU_step.trans ((add_le_add hR_step le_rfl).trans ?_)
      rw [mul_add, mul_add]
      refine (add_le_add (add_le_add hFig8_bias (add_le_add le_rfl (add_le_add hWin_bound
        (mul_le_mul_right hEps0_step 2)))) le_rfl).trans_eq ?_
      unfold uniformStartHndlMixtureBoundMW
      have hEpsUnit : CryptoGames.LibsignalSM.Proofs.Refinement.eps0IdealUnit C.F =
          CryptoVerification.E2E.eps0IdealUnit C.F := rfl
      rw [hEpsUnit]
      ring
    have hl1 :
        (extractPRF C.F encPt).prfAdvantage
          (CryptoVerification.E2E.Signed.prfAvg oa fun o =>
            spkLeakRedTrackHalted K (paramsIdsWithSpqr C spqr (ida o) (idb o)) Dh encPt encT decT
              qep_c (s o) (A o)) =
        (extractPRF C.F encPt).prfAdvantage
          (prefixPrfAvg oa (fun o => evalSpkLeakRed (R o).spk.spkLeakRed (s o) (A o))) :=
      CryptoVerification.E2E.Signed.prfAdvantage_prfAvg_congr_of_support' (extractPRF C.F encPt) oa _ _
        fun o ho => ((hspkAg o hℓ hdec (A o) (hA o ho)).1 (s o)).symm
    have hl2 :
        (extractPRF C.F encPt).prfAdvantage
          (CryptoVerification.E2E.Signed.prfAvg oa fun o =>
            spkLeakRedU (spkLeakRedTrackHalted K) (paramsIdsWithSpqr C spqr (ida o) (idb o))
              Dh encPt encT decT qep_c (A o)) =
        (extractPRF C.F encPt).prfAdvantage
          (prefixPrfAvg oa (fun o => evalSpkLeakRedU (R o).spk.spkLeakRedU
            (fun x => evalSpkLeakRed (R o).spk.spkLeakRed x (A o)))) :=
      CryptoVerification.E2E.Signed.prfAdvantage_prfAvg_congr_of_support' (extractPRF C.F encPt) oa _ _
        fun o ho => ((hspkAg o hℓ hdec (A o) (hA o ho)).2.1).symm
    have hsum :
        (∑ j ∈ Finset.range spkSwapHybridCount,
          ((expandPRG C.F).prgAdvantage
              (CryptoVerification.E2E.Signed.prgAvg oa fun o =>
                hop2PrgRedKTrackHalted (paramsIdsWithSpqr C spqr (ida o) (idb o)) K ℓ
                  Dh encPt encT decT qep_c (s o) j (A o))
            + (extractPRF C.F encPt).prfAdvantage
              (CryptoVerification.E2E.Signed.prfAvg oa fun o =>
                hop2PrfRedKTrackHalted (paramsIdsWithSpqr C spqr (ida o) (idb o)) K ℓ
                  Dh encT decT qep_c (s o) j (A o)))) =
        (∑ j ∈ Finset.range spkSwapHybridCount,
          ((expandPRG C.F).prgAdvantage
              (prefixPrgAvg oa fun o => evalSpkSwapPrgHybrid ((R o).spk.hop2PrgRedK j) (s o) (A o))
            + (extractPRF C.F encPt).prfAdvantage
              (prefixPrfAvg oa fun o => evalSpkSwapPrfHybrid ((R o).spk.hop2PrfRedK j) (s o) (A o)))) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_lt : j < spkSwapHybridCount := Finset.mem_range.mp hj
      rw [CryptoVerification.E2E.Signed.prgAdvantage_prgAvg_congr_of_support' (expandPRG C.F) oa _ _
            (fun o ho => ((hspkAg o hℓ hdec (A o) (hA o ho)).2.2.1 (s o) j hj_lt).symm),
          CryptoVerification.E2E.Signed.prfAdvantage_prfAvg_congr_of_support' (extractPRF C.F encPt) oa _ _
            (fun o ho => ((hspkAg o hℓ hdec (A o) (hA o ho)).2.2.2 (s o) j hj_lt).symm)]
      rfl
    refine hSpk.trans ?_
    unfold sessionHndlAdvantageBoundMW
    dsimp only [R] at hU_bound hl1 hl2 hsum ⊢
    unfold Computational.Proofs.E2E.HaltedSpkDefs.hop2TermAvgTrackHaltedWithSpqr
      Computational.Proofs.E2E.HaltedSpkDefs.hop2PrgAvgTrackHaltedWithSpqr
      Computational.Proofs.E2E.HaltedSpkDefs.hop2PrfAvgTrackHaltedWithSpqr
    rw [hl1, hl2, hsum]
    exact add_le_add (add_le_add (add_le_add hU_bound le_rfl) le_rfl) le_rfl
  exact hMain.trans (sessionHndlAdvantageBoundMW_le_scalar ℓ
    (v1SessionRedsHaltedRaw (Pt := Pt) ℓ) C K Dh encPt encT decT (min qep (q + 4)) q δ
    oa ida idb s A cls E hE hMem)

end Computational.Proofs.Hndl.WordRAM.CompCli.SessClasses

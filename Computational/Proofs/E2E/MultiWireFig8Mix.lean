/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.MultiWireSessionBridge -- proof-setup: allow-public-import re-exports fsAeadMixtureBoundMW and fsAeadAuthMixtureCompBoundMW
public import Computational.Proofs.E2E.HeadlineComposed -- proof-setup: allow-public-import re-exports SimFig8CostedEvalAgreesGen and SessionCostedReductions
public import Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNEReds -- proof-setup: allow-public-import re-exports v1SessionRedsPaper and forgeStage2CellBucketSumPaper
public import Computational.Proofs.SessionCostedHalt -- proof-setup: allow-public-import re-exports clampSessionCostedReductions
import Computational.Proofs.SessionCostedDFStage2Auth
import Computational.Proofs.SessionCostedDFStage2Priv
import Computational.Proofs.E2E.Fig8Stage2MixHelpers
import Computational.Proofs.E2E.SignedFig8
import Computational.Proofs.E2E.SignedThm8
import Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNERedsHop3B1
import Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNERedsHop3B2
import Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNERedsHop3Bucket
import Computational.Proofs.HeadlineV1.DeliverForgePaperChallSim
import Computational.Proofs.HeadlineV1.Stage2BucketCKASwap
import Computational.Proofs.HeadlineV1.Stage2BucketPRNGSwap
import Computational.Proofs.WordRAM.Form1.Composition.SessionMixPRNG
import Computational.Proofs.SessionCostedFig8.BundlesEval
import Computational.Proofs.SessionCostedFig8.BucketCKAEval
import Computational.Proofs.SessionCostedFig8.BucketCKASwap
import Computational.Proofs.SessionCostedFig8.BucketPRNGSwap
import Computational.Proofs.SessionCostedFig8.DFFsAtomicBSwapShifted
import Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper
import Computational.Proofs.SessionCostedFig8.QuerySubsumes
import Computational.Proofs.SessionCostedFig8.RedFSUniSafePost
import Computational.Proofs.ReductionDsl.Fig8Atomic
import Computational.Proofs.Fig8SchemeBridge
import Computational.Proofs.CryptoGames.CKA.DHProof
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.ProstCodec.PrivRedQueries
import Computational.Proofs.CryptoGames.SM.BlankedPrivRed
import Computational.Proofs.CryptoGames.SM.BucketAuthBridge
import Computational.Proofs.CryptoGames.SM.Theorem1
import Computational.Proofs.CryptoGames.SM.Theorem6Libsignal
import Computational.Proofs.CryptoGames.SM.Theorem8.Stage2Bucket
import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuth
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperCKA
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperShiftedCKA
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperShiftedPRNG3
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperBucketPRNG
import Computational.Proofs.CryptoGames.SM.Theorem12
import Computational.Proofs.SignalWireRoundTrip
import Computational.Proofs.SpecLemmas.Session.StatementComposed

/-!
# Multi-Wire Figure-8 & DeliverForge Stage-2 Mixture Bounds (`M3` Hoisting)

Untrusted, proofs only. Defines `fig8MixShortAuthV1MW` and `fig8MixShortPrivV1MW` using the
multi-instance wire OT-CCA bounds (`fsAeadAuthMixtureCompBoundMW`, `fsAeadMixtureBoundMW`), proves
their congruence/clamping/monotonicity lemmas, and exports the Stage-2 Figure-8 and `DeliverForge`
mixture bounds consumed by `HeadlineSessionMix`:
- `boolBias_mixFig8_of_simFig8_le_fig8MixShortV1MW`
- `evalDist_mixWin_of_simFig8_le_fig8MixShortAuthV1MW`
- `forgeStage2CellBucketSumPaper_mix_le_v1SessionRedsPaper_dfAdv_mw`
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.E2E.MultiWireFig8Mix

open scoped ENNReal BigOperators
open OracleSpec OracleComp MeasureTheory
open _root_.CryptoGames
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun dhScheme dhScheme_correct)
open _root_.CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open _root_.CryptoGames.LibsignalSM (Fig8Adv LibAdv lBlank)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open _root_.CryptoGames.Ratchet (RootKey ChainKey rootPRNG)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32
  LibsignalMsgPublicPart dummyKey lChainPRG lFS lFig8 lSaltPRF32 lPubOf)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8C Fig8St)
open _root_.CryptoGames.SM (admissibleLastLeakGuesses)
open _root_.CryptoGames.SM.Construction (healEpoch)
open _root_.CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open _root_.CryptoVerification.LibsignalSession (FsAdv FsCostedReds fsCostedRedsInst
  macForgeryTerm signalEncodeFits32_proto signalRoundTripShort_proto
  fig8RedsInst_redCKAPriv_advAvg_advantage fig8RedsInst_redPRNGPriv_advAvg_advantage)
open _root_.CryptoVerification.LibsignalSession.HeadlineV1 (GuardedSMDFShort SendMsgsOkDF
  challSimDF'Paper_guardedSMDFShort challSimDF'Paper_queries challSimDF'Paper_sendOk)
open _root_.CryptoVerification.E2E (Bytes SessionCostedReductions SimFig8CostedEvalAgreesGen
  ckaAdvantage_prefixAdvAvg_congr_of_support forgeStage2CellBucketSumPaper idsOf prefixAdvAvg
  prfAdvantage_prefixPrfAvg_congr_of_support prgAdvantage_prefixPrgAvg_congr_of_support
  prngAdvantage_prefixAdvAvg_congr_of_support v1SessionReds v1SessionRedsPaper)
open _root_.CryptoVerification.E2E.Signed (advAvg ckaBranch_avg prngBranch_avg)
open _root_.CryptoVerification.LibsignalSpqrV1 (MlKem)
open Computational.Proofs.ReductionDsl.Fig8Atomic (atomicShortPubB dhSchemeFb fsAtomicB aeadAtomic)
open Computational.Proofs.E2E.MultiWireSessionBridge (fsAeadAuthMixtureCompBoundMW
  fsAeadMixtureBoundMW fsAeadMixtureBoundMW_inst_eq lFS_bound_mix_mw
  multiWireOtccaAdvantage_prefixAdvAvg_congr_of_support)
open Computational.Proofs.E2E.Fig8Stage2MixHelpers (FsOkAtomic cka_boolDist_mix_eq_advantage
  evalDist_bind_apply_le_sum prng_boolDist_mix_eq_advantage)
open Computational.Proofs.SessionCostedHalt
open Computational.Proofs.SpecLemmas.Session.StatementComposed (admissibleLastLeakGuesses_mono)
open Computational.Proofs.SessionCostedDFStage2Auth (localAuthBucketMix_par_le_sum_fsAeadAuthMixtureCompBoundMW)
open Computational.Proofs.SessionCostedDFStage2Priv
  (fig8RedsInst_redCKAPrivU_semantic_advAvg_advantage
   fig8RedsInst_redFSPriv_semantic_game_evalDistEq
   fig8RedsInst_redFSPrivCoin_semantic_game_evalDistEq)
open Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNERedsHop3B1
  (localAuthDFShiftedDir2Paper_mix_le_casePaperAtomic_sum_min_mw)
open Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNERedsHop3B2
  (localAuthDFShiftedPaper_mix_le_casePaperAtomic_sum_min_mw)
open Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNERedsHop3Bucket
  (localAuthDFPaperBucket_mix_main_add_forgedHdr_le_B_fs_u_sum_min_mw)
open Computational.Proofs.HeadlineV1.Stage2BucketCKASwap (compileCkaDFAtomic_paperBucket_mix_advantage)
open Computational.Proofs.HeadlineV1.Stage2BucketPRNGSwap (admissibleLastLeakGuesses_four_healEpoch_le)
open Computational.Proofs.WordRAM.Form1.Composition.SessionMixPRNG
  (redPRNGAuthDFShiftedPaperProg_branch_eval_vr)
open _root_.CryptoGames.SM.Construction.DeliverForge
open _root_.CryptoGames.SM.BucketAuthBridge
open Computational.Proofs.SessionCostedFig8.Bundles
open Computational.Proofs.SessionCostedFig8.BundlesEval
open Computational.Proofs.SessionCostedFig8.DFFsAtomicBSwapShifted
open Computational.Proofs.SessionCostedFig8.QuerySubsumes
open Computational.Proofs.SessionCostedFig8.BucketCKAEval
open Computational.Proofs.SessionCostedFig8.BucketCKASwap
open Computational.Proofs.SessionCostedFig8.BucketPRNGSwap
open Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper
open Computational.Proofs.SessionCostedFig8.RedFSUniSafePost
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuth
open _root_.CryptoVerification.E2E.Stage2BucketPRNGPackedBridge

local instance instInhabitedOfZeroMWFig8 {Pt : Type} [Zero Pt] : Inhabited Pt := ⟨0⟩

private abbrev fig8CkaIfc (Pt : Type) [SampleableType Pt] (ℓ : ℕ) :=
  CKA.ckaIface (BitVec 256) (CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
    ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))

private abbrev fig8PrngIfc (Pt : Type) [SampleableType Pt] (ℓ : ℕ) :=
  PRFPRNG.prngIface (BitVec 256) (CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
    ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))

/-! ## 1. Multi-Wire Figure-8 Mixture Bounds (`fig8MixShortAuthV1MW`, `fig8MixShortPrivV1MW`) -/

/-- Multi-wire counterpart of `fig8MixShortAuthV1` (using `fsAeadAuthMixtureCompBoundMW` without
the per-slot wire sum or wasted factor of `2`). -/
@[expose] noncomputable def fig8MixShortAuthV1MW {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {α : Type}
    (Z : Crypto) (K : MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ)
    (oa : ProbComp α) (ida idb : α → IdentityKey)
    (R : ∀ o, SessionCostedReductions Pt ℓ Z K (ida o) (idb o) Dh encPt encT decT lam)
    (A : α → LibAdv Bytes (BitVec 512) ℓ) : ℝ≥0∞ :=
  let qR := min (2 * q) (q + 2)
  let simAdv := fun o => (R o).simFig8.eval (fun _ => A o) ()
  let challAdv := fun o => (R o).fig8.challSim.eval (fun _ => simAdv o) ()
  2 * ∑ tL ∈ admissibleLastLeakGuesses (2 + 1) ((qep + 1) + 1),
    (CKA.advantage (dhScheme Dh) 1 (healEpoch tL)
        (prefixAdvAvg oa fun o => ((R o).fig8.redCKAAuth tL).eval (fun _ => challAdv o) ()) +
      (∑ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
        (2 * PRFPRNG.advantage (rootPRNG Z.F encPt)
            (prefixAdvAvg oa fun o => ((R o).fig8.redPRNGAuth tL t).eval (fun _ => challAdv o) ()) +
          ∑ j ∈ Finset.range (q + 1),
            fsAeadAuthMixtureCompBoundMW Z protoSignalCodec ℓ oa qR
              (fun o => (R o).fs)
              (fun stage la o => ((R o).fig8.redFSAuth stage la j tL t).eval (fun _ => challAdv o) ()))) +
      8 * macForgeryTerm Z q)

/-- Multi-wire counterpart of `fig8MixShortPrivV1` (using `fsAeadMixtureBoundMW`). -/
@[expose] noncomputable def fig8MixShortPrivV1MW {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {α : Type}
    (Z : Crypto) (K : MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ)
    (oa : ProbComp α) (ida idb : α → IdentityKey)
    (R : ∀ o, SessionCostedReductions Pt ℓ Z K (ida o) (idb o) Dh encPt encT decT lam)
    (A : α → LibAdv Bytes (BitVec 512) ℓ) : ℝ≥0∞ :=
  let qR := min (2 * q) (q + 2)
  let simAdv := fun o => (R o).simFig8.eval (fun _ => A o) ()
  2 * ∑ i ∈ Finset.range ((qep + 1) + 1),
    let privAdv := fun o => ((R o).fig8.privRedB i).eval (fun _ => simAdv o) ()
    ((∑ tL ∈ admissibleLastLeakGuesses (2 + 1) i,
        (2 * CKA.advantage (dhScheme Dh) 1 (healEpoch tL)
              (prefixAdvAvg oa fun o => ((R o).fig8.redCKAPriv tL i).eval (fun _ => privAdv o) ()) +
          2 * CKA.advantage (dhScheme Dh) 1 (healEpoch tL)
              (prefixAdvAvg oa fun o => ((R o).fig8.redCKAPrivU tL i).eval (fun _ => privAdv o) ()) +
          2 * PRFPRNG.advantage (rootPRNG Z.F encPt)
              (prefixAdvAvg oa fun o => ((R o).fig8.redPRNGPriv tL i).eval (fun _ => privAdv o) ()))) +
      fsAeadMixtureBoundMW Z protoSignalCodec ℓ oa qR q (fun o => (R o).fs)
        (fun o => ((R o).fig8.redFSPriv i).eval (fun _ => privAdv o) ()) +
      2 * fsAeadMixtureBoundMW Z protoSignalCodec ℓ oa qR q (fun o => (R o).fs)
        (fun o => ((R o).fig8.redFSPrivCoin i).eval (fun _ => privAdv o) ()))

/-! ## 2. Congruence, Clamping, and Monotonicity Helpers -/

theorem fsAuthMixCompMW_congr_support {Pt α : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) {encT : Pt → PublicKey} (oa : ProbComp α)
    {idOf : α → Party → IdentityKey} (qR : ℕ)
    (R : ∀ o, FsCostedReds C protoSignalCodec ℓ encT (idOf o))
    (A₁ A₂ : Bool → Bool → α → FsAdv Pt ℓ)
    (hA : ∀ stage la, ∀ o ∈ support oa, A₁ stage la o = A₂ stage la o) :
    fsAeadAuthMixtureCompBoundMW C protoSignalCodec ℓ oa qR R A₁ =
      fsAeadAuthMixtureCompBoundMW C protoSignalCodec ℓ oa qR R A₂ := by
  unfold fsAeadAuthMixtureCompBoundMW
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_) (congrArg₂ (· + ·) ?_ ?_)
  · dsimp only
    set m := FSAEAD.Thm5.slotToHybridHopIndex qR j
    set la := FSAEAD.Thm5.isLookaheadHop m
    rw [prgAdvantage_prefixPrgAvg_congr_of_support (lChainPRG C.F (m / 2)) oa _ _
          (fun o ho => by rw [hA false la o ho]),
        prfAdvantage_prefixPrfAvg_congr_of_support (lSaltPRF32 C.F) oa _ _
          (fun o ho => by rw [hA false la o ho])]
  · exact multiWireOtccaAdvantage_prefixAdvAvg_congr_of_support C protoSignalCodec ℓ encT oa _ _
      fun o ho => by rw [hA true false o ho]
  · exact multiWireOtccaAdvantage_prefixAdvAvg_congr_of_support C protoSignalCodec ℓ encT oa _ _
      fun o ho => by rw [hA true true o ho]

private theorem fsPrivMixMW_congr_support {Pt α : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) {encT : Pt → PublicKey} (oa : ProbComp α)
    {idOf : α → Party → IdentityKey} (qR qd : ℕ)
    (R : ∀ o, FsCostedReds C protoSignalCodec ℓ encT (idOf o))
    (A₁ A₂ : α → FsAdv Pt ℓ) (hA : ∀ o ∈ support oa, A₁ o = A₂ o) :
    fsAeadMixtureBoundMW C protoSignalCodec ℓ oa qR qd R A₁ =
      fsAeadMixtureBoundMW C protoSignalCodec ℓ oa qR qd R A₂ := by
  unfold fsAeadMixtureBoundMW
  refine congrArg (· + 4 * ((qd : ℝ≥0∞) * CryptoGames.Ratchet.LibsignalInst.macForgeryProb C.F))
    (congrArg (2 * ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_)
      (congrArg₂ (· + ·) ?_ ?_)))
  · dsimp only
    set m := FSAEAD.Thm5.slotToHybridHopIndex qR j
    rw [CryptoVerification.E2E.fsChainPrgMixtureTerm, CryptoVerification.E2E.fsChainPrgMixtureTerm,
      prgAdvantage_prefixPrgAvg_congr_of_support (lChainPRG C.F (m / 2)) oa _ _
        (fun o ho => by rw [hA o ho]),
      prfAdvantage_prefixPrfAvg_congr_of_support (lSaltPRF32 C.F) oa _ _
        (fun o ho => by rw [hA o ho])]
  · exact multiWireOtccaAdvantage_prefixAdvAvg_congr_of_support C protoSignalCodec ℓ encT oa _ _
      fun o ho => by rw [hA o ho]
  · exact multiWireOtccaAdvantage_prefixAdvAvg_congr_of_support C protoSignalCodec ℓ encT oa _ _
      fun o ho => by rw [hA o ho]

section MixProps

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {α : Type}
  (Z : Crypto) (K : MlKem) (ℓ : ℕ)
  (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
  (decT : PublicKey → Option Pt) (lam : Pt)

theorem fig8MixShortAuthV1MW_congr_of_support (qep q : ℕ)
    (oa : ProbComp α) (ida idb : α → IdentityKey)
    (R : ∀ o, SessionCostedReductions Pt ℓ Z K (ida o) (idb o) Dh encPt encT decT lam)
    (A₁ A₂ : α → LibAdv Bytes (BitVec 512) ℓ) (hA : ∀ o ∈ support oa, A₁ o = A₂ o) :
    fig8MixShortAuthV1MW Z K ℓ Dh encPt encT decT lam qep q oa ida idb R A₁ =
      fig8MixShortAuthV1MW Z K ℓ Dh encPt encT decT lam qep q oa ida idb R A₂ := by
  unfold fig8MixShortAuthV1MW; dsimp only
  refine congrArg (2 * ·) (Finset.sum_congr rfl fun tL _ =>
    congrArg (· + 8 * macForgeryTerm Z q) (congrArg₂ (· + ·)
      (ckaAdvantage_prefixAdvAvg_congr_of_support (dhScheme Dh) 1 (healEpoch tL) oa _ _
        fun o ho => by rw [hA o ho])
      (Finset.sum_congr rfl fun t _ => congrArg₂ (· + ·)
        (congrArg (2 * ·) (prngAdvantage_prefixAdvAvg_congr_of_support (rootPRNG Z.F encPt) oa _ _
          fun o ho => by rw [hA o ho]))
        (Finset.sum_congr rfl fun j _ => fsAuthMixCompMW_congr_support Z ℓ oa (min (2 * q) (q + 2))
          (fun o => (R o).fs) _ _ fun _ _ o ho => by rw [hA o ho]))))

theorem fig8MixShortPrivV1MW_congr_of_support (qep q : ℕ)
    (oa : ProbComp α) (ida idb : α → IdentityKey)
    (R : ∀ o, SessionCostedReductions Pt ℓ Z K (ida o) (idb o) Dh encPt encT decT lam)
    (A₁ A₂ : α → LibAdv Bytes (BitVec 512) ℓ) (hA : ∀ o ∈ support oa, A₁ o = A₂ o) :
    fig8MixShortPrivV1MW Z K ℓ Dh encPt encT decT lam qep q oa ida idb R A₁ =
      fig8MixShortPrivV1MW Z K ℓ Dh encPt encT decT lam qep q oa ida idb R A₂ := by
  unfold fig8MixShortPrivV1MW; dsimp only
  refine congrArg (2 * ·) (Finset.sum_congr rfl fun i _ =>
    congrArg₂ (· + ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun tL _ =>
      congrArg₂ (· + ·) (congrArg₂ (· + ·)
        (congrArg (2 * ·) (ckaAdvantage_prefixAdvAvg_congr_of_support (dhScheme Dh) 1 (healEpoch tL) oa _ _
          fun o ho => by rw [hA o ho]))
        (congrArg (2 * ·) (ckaAdvantage_prefixAdvAvg_congr_of_support (dhScheme Dh) 1 (healEpoch tL) oa _ _
          fun o ho => by rw [hA o ho])))
        (congrArg (2 * ·) (prngAdvantage_prefixAdvAvg_congr_of_support (rootPRNG Z.F encPt) oa _ _
          fun o ho => by rw [hA o ho])))
      (fsPrivMixMW_congr_support Z ℓ oa (min (2 * q) (q + 2)) q (fun o => (R o).fs) _ _
        fun o ho => by rw [hA o ho]))
      (congrArg (2 * ·) (fsPrivMixMW_congr_support Z ℓ oa (min (2 * q) (q + 2)) q (fun o => (R o).fs) _ _
        fun o ho => by rw [hA o ho])))

theorem fig8MixShortAuthV1MW_mono_qep {qep₁ qep₂ : ℕ} (hqep : qep₁ ≤ qep₂) (q : ℕ)
    (oa : ProbComp α) (ida idb : α → IdentityKey)
    (R : ∀ o, SessionCostedReductions Pt ℓ Z K (ida o) (idb o) Dh encPt encT decT lam)
    (A : α → LibAdv Bytes (BitVec 512) ℓ) :
    fig8MixShortAuthV1MW Z K ℓ Dh encPt encT decT lam qep₁ q oa ida idb R A ≤
      fig8MixShortAuthV1MW Z K ℓ Dh encPt encT decT lam qep₂ q oa ida idb R A := by
  unfold fig8MixShortAuthV1MW; dsimp only
  exact mul_le_mul_of_nonneg_left
    ((Finset.sum_le_sum fun tL _ => add_le_add (add_le_add le_rfl
      (Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right (a := healEpoch tL) (by omega)))) le_rfl).trans
      (Finset.sum_le_sum_of_subset (admissibleLastLeakGuesses_mono (2 + 1)
        (t₁ := (qep₁ + 1) + 1) (t₂ := (qep₂ + 1) + 1) (by omega)))) zero_le

theorem fig8MixShortPrivV1MW_mono_qep {qep₁ qep₂ : ℕ} (hqep : qep₁ ≤ qep₂) (q : ℕ)
    (oa : ProbComp α) (ida idb : α → IdentityKey)
    (R : ∀ o, SessionCostedReductions Pt ℓ Z K (ida o) (idb o) Dh encPt encT decT lam)
    (A : α → LibAdv Bytes (BitVec 512) ℓ) :
    fig8MixShortPrivV1MW Z K ℓ Dh encPt encT decT lam qep₁ q oa ida idb R A ≤
      fig8MixShortPrivV1MW Z K ℓ Dh encPt encT decT lam qep₂ q oa ida idb R A := by
  unfold fig8MixShortPrivV1MW; dsimp only
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))) zero_le

theorem fig8MixShortAuthV1MW_clampSessionCostedReductions_eq {qep qep_c : ℕ} (hqep : qep ≤ qep_c)
    (q : ℕ) (oa : ProbComp α) (ida idb : α → IdentityKey)
    (R : ∀ o, SessionCostedReductions Pt ℓ Z K (ida o) (idb o) Dh encPt encT decT lam)
    (A : α → LibAdv Bytes (BitVec 512) ℓ) :
    fig8MixShortAuthV1MW Z K ℓ Dh encPt encT decT lam qep q oa ida idb
        (fun o => clampSessionCostedReductions qep_c (R o)) A =
      fig8MixShortAuthV1MW Z K ℓ Dh encPt encT decT lam qep q oa ida idb R A := by
  have hsub := admissibleLastLeakGuesses_mono (2 + 1)
    (t₁ := (qep + 1) + 1) (t₂ := (qep_c + 1) + 1) (by omega)
  unfold fig8MixShortAuthV1MW; dsimp only
  refine congrArg (2 * ·) (Finset.sum_congr rfl fun tL htL => ?_)
  have htL_c := hsub htL
  refine congrArg (· + 8 * macForgeryTerm Z q) (congrArg₂ (· + ·)
    (by simp only [clampSessionCostedReductions_simFig8, clampSessionCostedReductions_fig8_challSim,
          clampSessionCostedReductions_fig8_redCKAAuth_of_mem qep_c _ htL_c])
    (Finset.sum_congr rfl fun t ht => by
      have ht_c := Finset.Ico_subset_Ico_right (a := healEpoch tL)
        (by omega : (qep + 1) + 2 ≤ (qep_c + 1) + 2) ht
      simp only [clampSessionCostedReductions_fs, clampSessionCostedReductions_simFig8,
        clampSessionCostedReductions_fig8_challSim,
        clampSessionCostedReductions_fig8_redPRNGAuth_of_mem qep_c _ htL_c ht_c,
        clampSessionCostedReductions_fig8_redFSAuth_of_mem qep_c _ htL_c ht_c]))

theorem fig8MixShortPrivV1MW_clampSessionCostedReductions_eq {qep qep_c : ℕ} (hqep : qep ≤ qep_c)
    (q : ℕ) (oa : ProbComp α) (ida idb : α → IdentityKey)
    (R : ∀ o, SessionCostedReductions Pt ℓ Z K (ida o) (idb o) Dh encPt encT decT lam)
    (A : α → LibAdv Bytes (BitVec 512) ℓ) :
    fig8MixShortPrivV1MW Z K ℓ Dh encPt encT decT lam qep q oa ida idb
        (fun o => clampSessionCostedReductions qep_c (R o)) A =
      fig8MixShortPrivV1MW Z K ℓ Dh encPt encT decT lam qep q oa ida idb R A := by
  unfold fig8MixShortPrivV1MW; dsimp only
  refine congrArg (2 * ·) (Finset.sum_congr rfl fun i hi => ?_)
  have hi_c : i < (qep_c + 1) + 1 := Nat.lt_of_lt_of_le (Finset.mem_range.mp hi) (by omega)
  simp only [clampSessionCostedReductions_fs, clampSessionCostedReductions_simFig8,
    clampSessionCostedReductions_fig8_privRedB_of_lt qep_c _ hi_c,
    clampSessionCostedReductions_fig8_redCKAPriv_of_lt qep_c _ hi_c,
    clampSessionCostedReductions_fig8_redCKAPrivU_of_lt qep_c _ hi_c,
    clampSessionCostedReductions_fig8_redPRNGPriv_of_lt qep_c _ hi_c,
    clampSessionCostedReductions_fig8_redFSPriv_of_lt qep_c _ hi_c,
    clampSessionCostedReductions_fig8_redFSPrivCoin_of_lt qep_c _ hi_c]

end MixProps

/-! ## 3. Shared Branch-Swap & Multi-Wire Figure-8 Stage-2 Bounds -/

private theorem ckaAdvantage_prefixAdvAvg_eq_of_branch {Key State Coins Msg CKey α : Type}
    [SampleableType Key] [SampleableType Coins] [SampleableType CKey]
    (cka : CKAScheme Key State Coins Msg CKey) (Δ tStar : ℕ) (oa : ProbComp α)
    (A₁ A₂ : α → CKA.Adversary State Coins Msg CKey)
    (hBr : ∀ b o, CKA.branch cka Δ tStar b (A₁ o) = CKA.branch cka Δ tStar b (A₂ o)) :
    CKA.advantage cka Δ tStar (prefixAdvAvg oa A₁) =
      CKA.advantage cka Δ tStar (prefixAdvAvg oa A₂) := by
  change CKA.advantage cka Δ tStar (advAvg oa A₁) = CKA.advantage cka Δ tStar (advAvg oa A₂)
  simp only [CKA.advantage_eq_boolDist, ckaBranch_avg]
  rw [bind_congr (hBr true), bind_congr (hBr false)]

private theorem prngAdvantage_prefixAdvAvg_eq_of_branch {Key State Input Output α : Type}
    [DecidableEq Input] [SampleableType Key] [SampleableType Input] [SampleableType Output]
    (prng : PRFPRNG Key State Input Output) (oa : ProbComp α)
    (A₁ A₂ : α → PRFPRNG.Adversary State Input Output)
    (hBr : ∀ b o, PRFPRNG.branch prng b (A₁ o) = PRFPRNG.branch prng b (A₂ o)) :
    PRFPRNG.advantage prng (prefixAdvAvg oa A₁) =
      PRFPRNG.advantage prng (prefixAdvAvg oa A₂) := by
  change PRFPRNG.advantage prng (advAvg oa A₁) = PRFPRNG.advantage prng (advAvg oa A₂)
  simp only [PRFPRNG.advantage_eq_boolDist, prngBranch_avg]
  rw [bind_congr (hBr true), bind_congr (hBr false)]

private theorem fsMixBias_le_fsAeadMixtureBoundMW_of_fsOk {Pt α : Type} [DecidableEq Pt]
    (Z : Crypto) (hD : ∀ k x, Z.D k (Z.E k x) = x) {ℓ : ℕ} (hℓ : ℓ < 10 ^ 6)
    (encT : Pt → PublicKey) (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey)
    (oa : ProbComp α) (idOf : α → Party → IdentityKey) (qR qd : ℕ) (hqR32 : qR + 25002 < 2 ^ 32)
    (Rfs : ∀ o, FsCostedReds Z protoSignalCodec ℓ encT (idOf o))
    (hRfs : ∀ o, Rfs o = fsCostedRedsInst Z protoSignalCodec ℓ encT (idOf o) qR)
    (B_cost B_sem : α → FsAdv Pt ℓ)
    (hEq : (oa >>= fun o => FSAEAD.game (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) (B_cost o)) =ᵈ
      (oa >>= fun o => FSAEAD.game (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) (B_sem o)))
    (hOk : ∀ o, FsOkAtomic ℓ qR qd (B_cost o)) :
    𝒟[oa >>= fun o => FSAEAD.game (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) (B_sem o)].boolBias ≤
      fsAeadMixtureBoundMW Z protoSignalCodec ℓ oa qR qd Rfs B_cost := by
  rw [← hEq.evalDist_eq,
    show Rfs = (fun o => fsCostedRedsInst Z protoSignalCodec ℓ encT (idOf o) qR) from funext hRfs,
    fsAeadMixtureBoundMW_inst_eq Z ℓ encT oa idOf qR qd hℓ hinj B_cost
      (fun o => (hOk o).1.1) (fun o => (hOk o).2)]
  exact lFS_bound_mix_mw Z hD protoSignalCodec signalRoundTripShort_proto signalEncodeFits32_proto
    ℓ (by omega) encT hinj hdum oa idOf 25000 le_rfl B_cost qR qd
    (fun o => (hOk o).1.1) (fun o => (hOk o).1.2.1) hqR32 (fun o => (hOk o).1.2.2.1)
    (fun o => (hOk o).1.2.2.2.1) (fun o => (hOk o).1.2.2.2.2.1) (fun o => (hOk o).1.2.2.2.2.2)

section Stage2Exports

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {α : Type}
  (Z : Crypto) (K : MlKem)
  (hD : ∀ k x, Z.D k (Z.E k x) = x) {ℓ : ℕ} (hℓ : ℓ < 10 ^ 6) (Dh : DHFun (BitVec 256) Pt)
  (hDh : Dh.Commutes) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
  (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey) (lam : Pt)
  (qep q : ℕ) (hq32 : 2 * q + 25002 < 2 ^ 32) (oa : ProbComp α) (ida idb : α → IdentityKey)
  (R : ∀ o, SessionCostedReductions Pt ℓ Z K (ida o) (idb o) Dh encPt encT decT lam)

section PrivateStage2

variable (A : α → LibAdv Bytes (BitVec 512) ℓ)
  (hqSim : ∀ o, SM.MakesAtMostQueries ((R o).simFig8.eval (fun _ => A o) ()) q)
  (hshSim : ∀ o, CryptoGames.LibsignalSM.Proofs.SessionShort.SendMsgsOk
    (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1)
    ((R o).simFig8.eval (fun _ => A o) ()))
  (hgSim : ∀ o, CryptoGames.LibsignalSM.Proofs.SessionShort.GuardedSMShort
    ((R o).simFig8.eval (fun _ => A o) ()))
  (hfig8 : ∀ o, (R o).fig8 =
    (v1SessionReds ℓ Z K (ida o) (idb o) Dh encPt encT decT lam qep q).fig8)
  (hfs : ∀ o, (R o).fs =
    (v1SessionReds ℓ Z K (ida o) (idb o) Dh encPt encT decT lam qep q).fs)

include hD hℓ hDh hinj hdum hq32 hqSim hshSim hgSim hfig8 hfs

private theorem fig8MixAuth_of_simFig8_le_fig8MixShortAuthV1MW :
    letI : MeasurableSpace α := ⊤
    let simAdv : α → Fig8Adv Pt ℓ := fun o => (R o).simFig8.eval (fun _ => A o) ()
    2 * ∑ tL ∈ admissibleLastLeakGuesses (2 + 1) ((qep + 1) + 1),
      𝒟[oa >>= fun o => bucketAuthGame
          (lFig8 Dh encPt Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000 lam)
          (2 + 1) (qep + 1) tL (SM.Thm1.challSim (2 + 1) (qep + 1) (simAdv o))] {true} ≤
      fig8MixShortAuthV1MW Z K ℓ Dh encPt encT decT lam qep q oa ida idb R A := by
  intro simAdv; let _ : MeasurableSpace α := ⊤
  let idOf := fun o => idsOf (ida o) (idb o)
  let cka := dhScheme Dh; let prng := rootPRNG Z.F encPt
  let fs := fun o => lFS Z protoSignalCodec ℓ encT (idOf o) maxForwardJumps
  let B0 : ℕ := (q + 1) * (maxForwardJumps + 1)
  let B : α → Fig8Adv Pt ℓ := fun o => SM.Thm1.challSim (2 + 1) (qep + 1) (simAdv o)
  have hFsInst : ∀ o, (R o).fs = fsCostedRedsInst Z protoSignalCodec ℓ encT (idOf o) (min (2 * q) (q + 2)) :=
    fun o => by rw [hfs o]; rfl
  have hChallEq : ∀ o, (R o).fig8.challSim.eval (fun _ => simAdv o) () = B o := fun o => by
    rw [hfig8 o]
    exact fig8RedsInst_challSim_eval Dh encPt Z protoSignalCodec ℓ hℓ encT (idOf o) lam (qep + 1) q (simAdv o) (hqSim o)
  have hqB := fun o => SM.Thm1.challSim_queries (2 + 1) (qep + 1) (simAdv o) q (hqSim o)
  have heqB := fun o => CryptoGames.LibsignalSM.Proofs.RestrictedReds.challSim_equalPub
    (2 + 1) (qep + 1) (fun m : LibsignalMsgPublicPart × Plain ℓ => m.1) (simAdv o)
  have hshB0 := fun o => CryptoGames.LibsignalSM.Proofs.SessionShort.challSim_sendOk
    (2 + 1) (qep + 1) (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) (simAdv o) (hshSim o)
  have hshB : ∀ o, CryptoGames.LibsignalSM.Proofs.SessionShort.FSAEADRed.SendMsgsOk
      (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) (B o) := fun o =>
    CryptoGames.LibsignalSM.Proofs.QueryBounds.isQueryBoundP_congr
      (by rintro (_ | ((((_ | _) | _) | _) | _)) <;> rfl) (hshB0 o)
  have hgB := fun o => CryptoGames.LibsignalSM.Proofs.SessionShort.challSim_guardedSMShort
    (2 + 1) (qep + 1) (simAdv o) (hgSim o)
  unfold fig8MixShortAuthV1MW; dsimp only
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun tL htL => ?_) zero_le
  set pT := 𝒟[oa >>= fun o => CKA.branch cka 1 (healEpoch tL) true
    (redCKAAuthBucket cka prng (fs o) lam 1 (qep + 1) tL (B o))]
  set pF := 𝒟[oa >>= fun o => CKA.branch cka 1 (healEpoch tL) false
    (redCKAAuthBucket cka prng (fs o) lam 1 (qep + 1) tL (B o))]
  have hHop1 : 𝒟[oa >>= fun o => bucketAuthGame
      (lFig8 Dh encPt Z protoSignalCodec ℓ encT (idOf o) 25000 lam) (2 + 1) (qep + 1) tL (B o)] {true} ≤ pF {true} :=
    SM.Construction.AuthL11.evalDist_bind_mono oa _ _ fun o _ =>
      SM.Construction.lemma9_bucket_at cka prng (fs o) lam 1 (qep + 1) (dhScheme_correct Dh hDh) tL (B o)
  have hCKAEq : pT.boolDist pF = CKA.advantage cka 1 (healEpoch tL)
      (prefixAdvAvg oa fun o => ((R o).fig8.redCKAAuth tL).eval (fun _ => (R o).fig8.challSim.eval (fun _ => simAdv o) ()) ()) := by
    rw [cka_boolDist_mix_eq_advantage]; symm; simp only [hChallEq]
    have hCoin : ∀ o, Computational.Proofs.ReductionDsl.PureAuxMacroLift.CoinSimEquiv _
        (((R o).fig8.redCKAAuth tL).eval (fun _ => B o) ())
        ((SM.Construction.redCKAAuthBucketProg (q + 1) B0 1 (qep + 1) maxForwardJumps tL :
          ReductionDsl.CostedReduction (fig8CkaOpsShallow ℓ Pt Z Dh encPt encT (idOf o) lam B0)
            (fig8CkaIfc Pt ℓ) _ _ .unit .unit .bool .bool).eval (fun _ => B o) ()) := fun o => by
      rw [hfig8 o]
      exact fig8RedsInst_redCKAAuth_coinSimEquiv Dh encPt Z protoSignalCodec ℓ hℓ encT (idOf o) lam (qep + 1) q tL (B o)
    exact (ckaAdvantage_advAvg_congr cka 1 (healEpoch tL) oa hCoin).trans
      (ckaAdvantage_prefixAdvAvg_eq_of_branch cka 1 (healEpoch tL) oa _ _ fun b o => by
        rw [redCKAAuthBucketProg_eval_atomic Dh encPt Z ℓ encT (idOf o) lam (qep + 1) q tL (B o) (hqB o),
          ← CryptoVerification.LibsignalSession.Fig8SchemeBridge.ckaBranch_dhSchemeFb_eq]
        exact ckaBranch_redCKAAuthBucket_atomic_eq Dh prng Z ℓ encT (idOf o) lam B0 q 1
          (healEpoch tL) (qep + 1) tL b (Nat.le_refl _) (B o) q (hqB o) (Nat.le_refl q) (hshB0 o))
  have hHop2 := cka_branch_true_redCKAAuthBucket_mix_le_sum_two_mul_prng_add_par
    cka prng lam 1 (qep + 1) (dhScheme_correct Dh hDh) oa fs tL htL B
  have hPRNGSum :
      (∑ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
        2 * (𝒟[oa >>= fun o => PRFPRNG.branch prng true
              (redPRNGAuthBucketHybrid cka prng (fs o) lam 1 (qep + 1) tL t (B o))].boolDist
          𝒟[oa >>= fun o => PRFPRNG.branch prng false
              (redPRNGAuthBucketHybrid cka prng (fs o) lam 1 (qep + 1) tL t (B o))])) ≤
      ∑ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
        2 * PRFPRNG.advantage prng
          (prefixAdvAvg oa fun o => ((R o).fig8.redPRNGAuth tL t).eval
            (fun _ => (R o).fig8.challSim.eval (fun _ => simAdv o) ()) ()) := by
    refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (le_of_eq ?_) zero_le
    rw [prng_boolDist_mix_eq_advantage]; symm; simp only [hChallEq]
    have hCoin : ∀ o, Computational.Proofs.ReductionDsl.PureAuxMacroLift.CoinSimEquiv _
        (((R o).fig8.redPRNGAuth tL t).eval (fun _ => B o) ())
        ((redPRNGAuthBucketHybridProg (q + 1) B0 1 (qep + 1) maxForwardJumps tL t :
          ReductionDsl.CostedReduction (fig8CkaOpsShallow ℓ Pt Z Dh encPt encT (idOf o) lam B0)
            (fig8PrngIfc Pt ℓ) _ _ .unit .unit .bool .bool).eval (fun _ => B o) ()) := fun o => by
      rw [hfig8 o]; exact compilePrngAtomic_coinSimEquiv ℓ Pt Z Dh encPt encT (idOf o) lam hℓ B0 _ (B o)
    exact (prngAdvantage_advAvg_congr prng oa hCoin).trans
      (prngAdvantage_prefixAdvAvg_eq_of_branch prng oa _ _ fun b o => by
        rw [redPRNGAuthBucketHybridProg_branch_eval_atomic Dh encPt Z ℓ encT (idOf o) lam (qep + 1) q tL t (B o) (hqB o) b,
          redPRNGAuthBucketHybrid_atomic_eq Dh prng Z ℓ encT (idOf o) lam B0 q 1 (qep + 1) tL t
            (Nat.le_refl _) (B o) q (hqB o) (Nat.le_refl q) (hshB0 o)])
  have hFSAuth := localAuthBucketMix_par_le_sum_fsAeadAuthMixtureCompBoundMW
    Z hD hℓ Dh hDh encPt encT hinj hdum oa idOf lam (qep + 1) q hq32 (fun o => (R o).fs) hFsInst tL B hqB heqB hshB hgB
    (fun stage la j t o => ((R o).fig8.redFSAuth stage la j tL t).eval
      (fun _ => (R o).fig8.challSim.eval (fun _ => simAdv o) ()) ())
    (fun _ _ _ _ _ _ _ o => by rw [hChallEq o, hfig8 o]; rfl)
  rw [show ∀ s a b c d : ℝ≥0∞, s + a + b + c + d = s + (a + b + c + d) from fun _ _ _ _ _ => by ac_rfl] at hHop2
  have hHop23 := hHop2.trans ((add_le_add hPRNGSum hFSAuth).trans_eq (by rw [← add_assoc, ← Finset.sum_add_distrib]))
  calc _ ≤ pF {true} := hHop1
    _ ≤ pT.boolDist pF + pT {true} := by rw [Measure.boolDist_comm, add_comm]; exact Measure.apply_true_le_add_boolDist pF pT
    _ ≤ _ := by rw [hCKAEq]; exact (add_le_add le_rfl hHop23).trans_eq (add_assoc _ _ _).symm

private theorem fig8MixPriv_of_simFig8_le_fig8MixShortPrivV1MW
    (heqSim : ∀ o ∈ support oa,
      SM.EqualPubChalls (fun m : LibsignalMsgPublicPart × Plain ℓ => m.1)
        ((R o).simFig8.eval (fun _ => A o) ())) :
    letI : MeasurableSpace α := ⊤
    let simAdv : α → Fig8Adv Pt ℓ := fun o => (R o).simFig8.eval (fun _ => A o) ()
    𝒟[oa >>= fun o => SM.game (lFig8 Dh encPt Z protoSignalCodec ℓ encT
        (idsOf (ida o) (idb o)) 25000 lam) (2 + 1) (qep + 1) SM.Config.h2 (simAdv o)].boolBias ≤
      fig8MixShortPrivV1MW Z K ℓ Dh encPt encT decT lam qep q oa ida idb R A := by
  intro simAdv; let _ : MeasurableSpace α := ⊤
  let idOf := fun o => idsOf (ida o) (idb o)
  let Rfig8 := fun o => fig8RedsInst Dh encPt Z protoSignalCodec ℓ encT (idOf o) lam (qep + 1) q
  have hFsInst : ∀ o, (R o).fs = fsCostedRedsInst Z protoSignalCodec ℓ encT (idOf o) (min (2 * q) (q + 2)) :=
    fun o => by rw [hfs o]; rfl
  let privAdv : ℕ → α → Fig8Adv Pt ℓ := fun i o =>
    SM.ThmB.privRedB (2 + 1) (qep + 1) i (lBlank ℓ) (simAdv o)
  have hPrivEq : ∀ i o, ((R o).fig8.privRedB i).eval (fun _ => simAdv o) () = privAdv i o := fun i o => by
    rw [show (R o).fig8.privRedB = (Rfig8 o).privRedB from by rw [hfig8 o]; rfl]
    exact fig8RedsInst_privRedB_eval Dh encPt Z protoSignalCodec ℓ hℓ encT (idOf o) lam (qep + 1) q i (simAdv o) (hqSim o)
  have hqPriv := fun i o => CryptoGames.LibsignalSM.Proofs.PrivRedQueries.privRedB_queries
    (2 + 1) (qep + 1) i (lBlank ℓ) (simAdv o) q (hqSim o)
  have hshPriv := fun i o => CryptoGames.LibsignalSM.Proofs.SessionShort.privRedB_sendOk
    (2 + 1) (qep + 1) i _ (lBlank ℓ) (fun _ => rfl) (simAdv o) (hshSim o)
  refine (SM.lemma18_h2_blank_mix_stage2
    (fun o => lFig8 Dh encPt Z protoSignalCodec ℓ encT (idOf o) 25000 lam) (2 + 1) (qep + 1) (by omega) oa
    (fun m : LibsignalMsgPublicPart × Plain ℓ => m.1) (lBlank ℓ) (fun _ _ h => congrArg (·, default) h) simAdv heqSim).trans ?_
  unfold fig8MixShortPrivV1MW; dsimp only
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) zero_le
  refine (SM.Construction.theorem12_stage2_mix (dhScheme Dh) (rootPRNG Z.F encPt) lam 1 (qep + 1)
    (dhScheme_correct Dh hDh) oa (fun o => lFS Z protoSignalCodec ℓ encT (idOf o) 25000) i (privAdv i)).trans ?_
  have hOkPair := fun o => fig8RedsInst_priv_fsOk_min_and_encAtomicShort
    Dh encPt Z protoSignalCodec rfl ℓ hℓ encT (idOf o) lam (qep + 1) q i (simAdv o) (hqSim o) (hshSim o) (hgSim o)
  have hFsArm : ∀ (B_cost B_sem : α → FsAdv Pt ℓ),
      (∀ o, FSAEAD.game (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) (B_cost o) =ᵈ
        FSAEAD.game (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) (B_sem o)) →
      (∀ o, FsOkAtomic ℓ (min (2 * q) (q + 2)) q (B_cost o)) →
      𝒟[oa >>= fun o => FSAEAD.game (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) (B_sem o)].boolBias ≤
        fsAeadMixtureBoundMW Z protoSignalCodec ℓ oa (min (2 * q) (q + 2)) q (fun o => (R o).fs) B_cost :=
    fun B_cost B_sem hEq hOk =>
      fsMixBias_le_fsAeadMixtureBoundMW_of_fsOk Z hD hℓ encT hinj hdum oa idOf (min (2 * q) (q + 2)) q
        (by omega) (fun o => (R o).fs) hFsInst B_cost B_sem (EvalDistEq.rfl.bind hEq) hOk
  refine add_le_add (add_le_add (le_of_eq (Finset.sum_congr rfl fun tL _ => ?_)) ?_)
    (mul_le_mul_of_nonneg_left ?_ zero_le)
  · rw [cka_boolDist_mix_eq_advantage, cka_boolDist_mix_eq_advantage, prng_boolDist_mix_eq_advantage]
    have h1 := fig8RedsInst_redCKAPriv_advAvg_advantage
      Dh encPt Z protoSignalCodec rfl ℓ hℓ encT oa idOf lam (qep + 1) q (healEpoch tL) tL i (privAdv i) (hqPriv i) (hshPriv i)
    have h2 := fig8RedsInst_redCKAPrivU_semantic_advAvg_advantage
      Dh encPt Z protoSignalCodec rfl ℓ hℓ encT oa idOf lam (qep + 1) q (healEpoch tL) tL i (privAdv i) (hqPriv i) (hshPriv i)
    have h3 := fig8RedsInst_redPRNGPriv_advAvg_advantage
      Dh encPt Z protoSignalCodec rfl ℓ hℓ encT oa idOf lam (qep + 1) q tL i (privAdv i) (hqPriv i) (hshPriv i)
    simp only [show ∀ o, ((R o).fig8.privRedB i).eval (fun _ => (R o).simFig8.eval (fun _ => A o) ()) () = privAdv i o from hPrivEq i,
      show ∀ o, (R o).fig8.redCKAPriv = (Rfig8 o).redCKAPriv from fun o => by rw [hfig8 o]; rfl,
      show ∀ o, (R o).fig8.redCKAPrivU = (Rfig8 o).redCKAPrivU from fun o => by rw [hfig8 o]; rfl,
      show ∀ o, (R o).fig8.redPRNGPriv = (Rfig8 o).redPRNGPriv from fun o => by rw [hfig8 o]; rfl]
    change 2 * CKA.advantage (dhScheme Dh) 1 (healEpoch tL) (advAvg oa _) +
      2 * CKA.advantage (dhScheme Dh) 1 (healEpoch tL) (prefixAdvAvg oa _) +
      2 * PRFPRNG.advantage (rootPRNG Z.F encPt) (advAvg oa _) =
      2 * CKA.advantage (dhScheme Dh) 1 (healEpoch tL) (advAvg oa _) +
      2 * CKA.advantage (dhScheme Dh) 1 (healEpoch tL) (prefixAdvAvg oa _) +
      2 * PRFPRNG.advantage (rootPRNG Z.F encPt) (advAvg oa _)
    rw [show (25000 : ℕ) = maxForwardJumps from rfl, ← h1, ← h2, ← h3]
  · exact hFsArm _ _
      (fun o => by
        rw [hPrivEq i o, show (R o).fig8.redFSPriv = (Rfig8 o).redFSPriv from by rw [hfig8 o]; rfl]
        exact fig8RedsInst_redFSPriv_semantic_game_evalDistEq
          Dh encPt Z protoSignalCodec rfl ℓ hℓ encT (idOf o) lam (qep + 1) q i (privAdv i o) (hqPriv i o) (hshPriv i o))
      fun o => by
        rw [show (R o).fig8.redFSPriv = (Rfig8 o).redFSPriv from by rw [hfig8 o]; rfl,
          show (R o).fig8.privRedB = (Rfig8 o).privRedB from by rw [hfig8 o]; rfl]; exact (hOkPair o).1
  · exact hFsArm _ _
      (fun o => by
        rw [hPrivEq i o, show (R o).fig8.redFSPrivCoin = (Rfig8 o).redFSPrivCoin from by rw [hfig8 o]; rfl]
        exact fig8RedsInst_redFSPrivCoin_semantic_game_evalDistEq
          Dh encPt Z protoSignalCodec rfl ℓ hℓ encT (idOf o) lam (qep + 1) q i (privAdv i o) (hqPriv i o) (hshPriv i o))
      fun o => by
        rw [show (R o).fig8.redFSPrivCoin = (Rfig8 o).redFSPrivCoin from by rw [hfig8 o]; rfl,
          show (R o).fig8.privRedB = (Rfig8 o).privRedB from by rw [hfig8 o]; rfl]; exact (hOkPair o).2

end PrivateStage2

variable
  (simT : α → LibAdv Bytes (BitVec 512) ℓ → Fig8Adv Pt ℓ)
  (winT : α → LibAdv Bytes (BitVec 512) ℓ → ProbComp Bool)
  (A : α → LibAdv Bytes (BitVec 512) ℓ)
  (hq : ∀ o, SM.MakesAtMostQueries (A o) q)
  (hSim : ∀ o, SimFig8CostedEvalAgreesGen Z K (ida o) (idb o) ℓ Dh encPt encT decT lam qep q
    (simT o) (winT o) (R o))
  (hfig8 : ∀ o, (R o).fig8 =
    (v1SessionReds ℓ Z K (ida o) (idb o) Dh encPt encT decT lam qep q).fig8)
  (hfs : ∀ o, (R o).fs =
    (v1SessionReds ℓ Z K (ida o) (idb o) Dh encPt encT decT lam qep q).fs)

include hD hℓ hDh hinj hdum hq32 hq hSim hfig8 hfs

theorem boolBias_mixFig8_of_simFig8_le_fig8MixShortV1MW :
    𝒟[oa >>= fun o => SM.game (lFig8 Dh encPt Z protoSignalCodec ℓ encT
        (idsOf (ida o) (idb o)) 25000 lam) 3 (qep + 1) SM.Config.h1 (simT o (A o))].boolBias ≤
      fig8MixShortAuthV1MW Z K ℓ Dh encPt encT decT lam qep q oa ida idb R A +
      fig8MixShortPrivV1MW Z K ℓ Dh encPt encT decT lam qep q oa ida idb R A := by
  let _ : MeasurableSpace α := ⊤
  let simAdv : α → Fig8Adv Pt ℓ := fun o => (R o).simFig8.eval (fun _ => A o) ()
  have hS := fun o => hSim o hℓ (A o) (hq o)
  rw [show (oa >>= fun o => SM.game (lFig8 Dh encPt Z protoSignalCodec ℓ encT
        (idsOf (ida o) (idb o)) 25000 lam) 3 (qep + 1) SM.Config.h1 (simT o (A o))) =
      (oa >>= fun o => SM.game (lFig8 Dh encPt Z protoSignalCodec ℓ encT
        (idsOf (ida o) (idb o)) 25000 lam) 3 (qep + 1) SM.Config.h1 (simAdv o)) from
    bind_congr fun o => (hS o).2.2.2.2.1.symm]
  refine (lemma17_bucket_mix
    (fun o => lFig8 Dh encPt Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000 lam)
    (2 + 1) (qep + 1) (by omega) oa simAdv).trans ?_
  rw [add_comm (fig8MixShortAuthV1MW ..)]
  exact add_le_add
    (fig8MixPriv_of_simFig8_le_fig8MixShortPrivV1MW Z K hD hℓ Dh hDh encPt encT decT hinj hdum lam qep q
      hq32 oa ida idb R A (fun o => (hS o).1) (fun o => (hS o).2.2.1) (fun o => (hS o).2.2.2.1)
      hfig8 hfs (fun o _ => (hS o).2.1))
    (fig8MixAuth_of_simFig8_le_fig8MixShortAuthV1MW Z K hD hℓ Dh hDh encPt encT decT hinj hdum lam qep q
      hq32 oa ida idb R A (fun o => (hS o).1) (fun o => (hS o).2.2.1) (fun o => (hS o).2.2.2.1)
      hfig8 hfs)

theorem evalDist_mixWin_of_simFig8_le_fig8MixShortAuthV1MW :
    2 * 𝒟[oa >>= fun o => winT o (A o)] {true} ≤
      fig8MixShortAuthV1MW Z K ℓ Dh encPt encT decT lam qep q oa ida idb R A := by
  let _ : MeasurableSpace α := ⊤
  let simAdv : α → Fig8Adv Pt ℓ := fun o => (R o).simFig8.eval (fun _ => A o) ()
  have hS := fun o => hSim o hℓ (A o) (hq o)
  have hWin := evalDist_bind_apply_le_sum oa (fun o => winT o (A o))
    (admissibleLastLeakGuesses (2 + 1) (qep + 1 + 1))
    (fun tL o => bucketAuthGame
      (lFig8 Dh encPt Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000 lam) (2 + 1) (qep + 1) tL
      (SM.Thm1.challSim (2 + 1) (qep + 1) (simAdv o))) fun o => by
    rw [(hS o).2.2.2.2.2]
    exact run_win_prob_le_bucketAuth
      (lFig8 Dh encPt Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000 lam) (2 + 1) (qep + 1)
      (by omega) (simAdv o)
  exact (mul_le_mul_of_nonneg_left hWin zero_le).trans
    (fig8MixAuth_of_simFig8_le_fig8MixShortAuthV1MW Z K hD hℓ Dh hDh encPt encT decT hinj hdum lam qep q
      hq32 oa ida idb R A (fun o => (hS o).1) (fun o => (hS o).2.2.1) (fun o => (hS o).2.2.2.1)
      hfig8 hfs)

end Stage2Exports

/-! ## 4. Multi-Wire `DeliverForge` Stage-2 Mixture Bound -/

private abbrev DfAdv (Pt : Type) (ℓ : ℕ) :=
  AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)

private theorem evalDist_bind_true_eq_lintegral {α : Type} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (oa : ProbComp α) (f : α → ProbComp Bool) :
    𝒟[oa >>= f] {true} = ∫⁻ o, 𝒟[f o] {true} ∂𝒟[oa] := by
  rw [evalDist_bind_of_discrete,
    Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable]

private theorem evalDist_bind_true_mono_mw {α : Type} (oa : ProbComp α) (f g : α → ProbComp Bool)
    (h : ∀ o, 𝒟[f o] {true} ≤ 𝒟[g o] {true}) : 𝒟[oa >>= f] {true} ≤ 𝒟[oa >>= g] {true} := by
  let _ : MeasurableSpace α := ⊤; have _ : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  rw [evalDist_bind_true_eq_lintegral, evalDist_bind_true_eq_lintegral]; exact lintegral_mono h

private theorem evalDist_bind_true_le_add_mw {α : Type} (oa : ProbComp α) (f g₁ g₂ : α → ProbComp Bool)
    (h : ∀ o, 𝒟[f o] {true} ≤ 𝒟[g₁ o] {true} + 𝒟[g₂ o] {true}) :
    𝒟[oa >>= f] {true} ≤ 𝒟[oa >>= g₁] {true} + 𝒟[oa >>= g₂] {true} := by
  let _ : MeasurableSpace α := ⊤; have _ : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  rw [evalDist_bind_true_eq_lintegral, evalDist_bind_true_eq_lintegral,
    evalDist_bind_true_eq_lintegral, ← lintegral_add_left Measurable.of_discrete]
  exact lintegral_mono h

section DeliverForgeMix

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {α : Type}
  (Z : Crypto) {ℓ : ℕ} (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
  (encT : Pt → PublicKey) (oa : ProbComp α) (idOf : α → Party → IdentityKey) (lam : Pt)

private theorem compileCkaDFAtomic_shiftedPaperGen_mix_adv
    (hℓ : ℓ < 10 ^ 6) (Δgame tStarGame Δcka qep q l tStarH tStar : ℕ)
    (A : α → DfAdv Pt ℓ) (hqA : ∀ o, MakesAtMostQueriesDF (A o) q)
    (hshA : ∀ o, SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) (A o)) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    CKA.advantage (dhScheme Dh) Δgame tStarGame
      (prefixAdvAvg oa fun o =>
        (compileCkaDFAtomic ℓ Pt Z Dh encPt encT (idOf o) lam B0
          (SM.Construction.redCKAAuthDFShiftedPaperGenProg (q + 1) B0 Δcka qep
            maxForwardJumps l tStarH tStar)).eval (fun _ => A o) ()) =
    CKA.advantage (dhScheme Dh) Δgame tStarGame
      (prefixAdvAvg oa fun o =>
        redCKAAuthDFShiftedPaperGen (dhScheme Dh) (rootPRNG Z.F encPt)
          (lFS Z protoSignalCodec ℓ encT (idOf o) maxForwardJumps) lam Δcka qep l tStarH tStar (A o)) := by
  intro B0
  exact (ckaAdvantage_advAvg_congr (dhScheme Dh) Δgame tStarGame oa fun o =>
      compileCkaDFAtomic_shiftedPaperGen_coinSimEquiv
        Dh encPt Z ℓ hℓ encT (idOf o) lam Δcka qep q l tStarH tStar (A o) (hqA o)).trans
    (ckaAdvantage_prefixAdvAvg_eq_of_branch (dhScheme Dh) Δgame tStarGame oa _ _ fun b o => by
      rw [← CryptoVerification.LibsignalSession.Fig8SchemeBridge.ckaBranch_dhSchemeFb_eq]
      exact ckaBranch_authSimDFShiftedPaperGen_atomic_eq
        Dh encPt Z ℓ encT (idOf o) lam B0 q Δgame tStarGame Δcka qep l tStarH tStar b
        (Nat.le_refl _) (A o) q (hqA o) (Nat.le_refl q) (hshA o))

private theorem compilePrngDFAtomic_shiftedPaperGen_mix_adv
    (hℓ : ℓ < 10 ^ 6) (Δcka qep q l t : ℕ) (useSafeCh : Bool)
    (A : α → DfAdv Pt ℓ) (hqA : ∀ o, MakesAtMostQueriesDF (A o) q)
    (hshA : ∀ o, SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) (A o)) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    PRFPRNG.advantage (rootPRNG Z.F encPt)
      (prefixAdvAvg oa fun o =>
        (compilePrngDFAtomic ℓ Pt Z Dh encPt encT (idOf o) lam B0
          (SM.Construction.redPRNGAuthDFShiftedPaperGenProg (q + 1) B0 Δcka qep
            maxForwardJumps l t useSafeCh)).eval (fun _ => A o) ()) =
    PRFPRNG.advantage (rootPRNG Z.F encPt)
      (prefixAdvAvg oa fun o =>
        redPRNGAuthDFShiftedPaperGen (dhScheme Dh) (rootPRNG Z.F encPt)
          (lFS Z protoSignalCodec ℓ encT (idOf o) maxForwardJumps) lam Δcka qep l t useSafeCh (A o)) := by
  intro B0; let prng := rootPRNG Z.F encPt
  exact (prngAdvantage_advAvg_congr prng oa fun o =>
      compilePrngDFAtomic_shiftedPaperGen_coinSimEquiv
        Dh encPt Z ℓ hℓ encT (idOf o) lam Δcka qep q l t useSafeCh (A o)).trans
    (prngAdvantage_prefixAdvAvg_eq_of_branch prng oa _ _ fun b o => by
      refine (redPRNGAuthDFShiftedPaperProg_branch_eval_vr
        (dhSchemeFb Dh) prng (fsAtomicB Z ℓ encT (idOf o) B0) (q + 1) B0 q Δcka qep l t useSafeCh
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hooksPRNG_vrInv_fsAtomicB Dh encPt Z ℓ encT (idOf o) B0 ⟨useSafeCh, some (l - 1), t⟩)
        (SM.Engine.RSReach.init ((aeadAtomic Z ℓ encT (idOf o)).movePubPartToAD
          (lPubOf protoSignalCodec)) (lChainPRG Z.F) maxForwardJumps)
        (fun _ _ _ _ _ _ hVR hrec => (fsAtomicB_receive_rsReach Z ℓ encT (idOf o) B0 q hVR hrec).1)
        (Nat.le_refl _) (Nat.mul_le_mul (Nat.le_succ q) (Nat.le_succ q)) (A o) q (hqA o) (Nat.le_refl q) b).trans
        (congrArg (PRFPRNG.branch prng b)
          (redPRNGAuthDFShiftedPaperGen_atomic_eq Dh encPt Z ℓ encT (idOf o) lam B0 q Δcka qep l t useSafeCh
            (Nat.le_refl _) (A o) q (hqA o) (Nat.le_refl q) (hshA o))))

private theorem df_hops12_mix_le [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (tStar : ℕ) (f : α → ℝ≥0∞)
    (BCka : α → CKA.Adversary (CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt)
    (BPrng : α → PRFPRNG.Adversary RootKey Pt ChainKey) (BLoc : α → ProbComp Bool)
    (h9 : ∀ o, f o ≤ 𝒟[CKA.branch (dhScheme Dh) 1 tStar false (BCka o)] {true})
    (h10 : ∀ o, 𝒟[CKA.branch (dhScheme Dh) 1 tStar true (BCka o)] {true} ≤
      𝒟[PRFPRNG.branch (rootPRNG Z.F encPt) false (BPrng o)] {true})
    (h11 : ∀ o, 𝒟[PRFPRNG.branch (rootPRNG Z.F encPt) true (BPrng o)] {true} ≤ 𝒟[BLoc o] {true}) :
    (∫⁻ o, f o ∂𝒟[oa]) ≤
      CKA.advantage (dhScheme Dh) 1 tStar (prefixAdvAvg oa BCka) +
      PRFPRNG.advantage (rootPRNG Z.F encPt) (prefixAdvAvg oa BPrng) + 𝒟[oa >>= BLoc] {true} := by
  change _ ≤ CKA.advantage (dhScheme Dh) 1 tStar (advAvg oa BCka) +
    PRFPRNG.advantage (rootPRNG Z.F encPt) (advAvg oa BPrng) + _
  simp only [CKA.advantage_eq_boolDist, PRFPRNG.advantage_eq_boolDist, ckaBranch_avg, prngBranch_avg]
  set cT := 𝒟[oa >>= fun o => CKA.branch (dhScheme Dh) 1 tStar true (BCka o)]
  set cF := 𝒟[oa >>= fun o => CKA.branch (dhScheme Dh) 1 tStar false (BCka o)]
  set pT := 𝒟[oa >>= fun o => PRFPRNG.branch (rootPRNG Z.F encPt) true (BPrng o)]
  set pF := 𝒟[oa >>= fun o => PRFPRNG.branch (rootPRNG Z.F encPt) false (BPrng o)]
  have hle : ∀ (μ ν : Measure Bool), ν {true} ≤ μ {true} + μ.boolDist ν := fun μ ν => by
    rw [Measure.boolDist_comm]; exact Measure.apply_true_le_add_boolDist ν μ
  calc _ ≤ cF {true} := by rw [evalDist_bind_true_eq_lintegral]; exact lintegral_mono h9
    _ ≤ cT {true} + cT.boolDist cF := hle cT cF
    _ ≤ (pT {true} + pT.boolDist pF) + cT.boolDist cF :=
      add_le_add ((evalDist_bind_true_mono_mw oa _ _ h10).trans (hle pT pF)) le_rfl
    _ ≤ (𝒟[oa >>= BLoc] {true} + pT.boolDist pF) + cT.boolDist cF :=
      add_le_add (add_le_add (evalDist_bind_true_mono_mw oa _ _ h11) le_rfl) le_rfl
    _ = _ := by ac_rfl

private theorem df_shifted_cell_mix_le [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (hℓ : ℓ < 10 ^ 6) (Δcka qep q l tStarH t : ℕ) (useSafeCh : Bool) (tL : Option ℕ)
    (A : α → DfAdv Pt ℓ) (hqA : ∀ o, MakesAtMostQueriesDF (A o) q)
    (hshA : ∀ o, SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) (A o))
    (f : α → ℝ≥0∞)
    (BCka : α → CKA.Adversary (CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt)
    (BPrng : α → PRFPRNG.Adversary RootKey Pt ChainKey) (BLoc : α → ProbComp Bool)
    (h9 : ∀ o, f o ≤ 𝒟[CKA.branch (dhScheme Dh) 1 (healEpoch tL) false (BCka o)] {true})
    (h10 : ∀ o, 𝒟[CKA.branch (dhScheme Dh) 1 (healEpoch tL) true (BCka o)] {true} ≤
      𝒟[PRFPRNG.branch (rootPRNG Z.F encPt) false (BPrng o)] {true})
    (h11 : ∀ o, 𝒟[PRFPRNG.branch (rootPRNG Z.F encPt) true (BPrng o)] {true} ≤ 𝒟[BLoc o] {true})
    (hCkaEq : ∀ o, redCKAAuthDFShiftedPaperGen (dhScheme Dh) (rootPRNG Z.F encPt)
      (lFS Z protoSignalCodec ℓ encT (idOf o) maxForwardJumps) lam Δcka (qep + 1) l tStarH t (A o) = BCka o)
    (hPrngEq : ∀ o, redPRNGAuthDFShiftedPaperGen (dhScheme Dh) (rootPRNG Z.F encPt)
      (lFS Z protoSignalCodec ℓ encT (idOf o) maxForwardJumps) lam Δcka (qep + 1) l t useSafeCh (A o) = BPrng o)
    {fsBnd : ℝ≥0∞} (hFs : 𝒟[oa >>= BLoc] {true} ≤ fsBnd) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    (∫⁻ o, f o ∂𝒟[oa]) ≤
      CKA.advantage (dhScheme Dh) 1 (healEpoch tL)
        (prefixAdvAvg oa fun o => (compileCkaDFAtomic ℓ Pt Z Dh encPt encT (idOf o) lam B0
          (SM.Construction.redCKAAuthDFShiftedPaperGenProg (q + 1) B0 Δcka (qep + 1)
            maxForwardJumps l tStarH t)).eval (fun _ => A o) ()) +
      PRFPRNG.advantage (rootPRNG Z.F encPt)
        (prefixAdvAvg oa fun o => (compilePrngDFAtomic ℓ Pt Z Dh encPt encT (idOf o) lam B0
          (SM.Construction.redPRNGAuthDFShiftedPaperGenProg (q + 1) B0 Δcka (qep + 1)
            maxForwardJumps l t useSafeCh)).eval (fun _ => A o) ()) + fsBnd := by
  intro B0
  have h12 := df_hops12_mix_le Z Dh encPt oa (healEpoch tL) f BCka BPrng BLoc h9 h10 h11
  have hcka := (compileCkaDFAtomic_shiftedPaperGen_mix_adv Z Dh encPt encT oa idOf lam hℓ
    1 (healEpoch tL) Δcka (qep + 1) q l tStarH t A hqA hshA).trans
    (congrArg (CKA.advantage (dhScheme Dh) 1 (healEpoch tL)) (congrArg (prefixAdvAvg oa) (funext hCkaEq)))
  have hprng := (compilePrngDFAtomic_shiftedPaperGen_mix_adv Z Dh encPt encT oa idOf lam hℓ
    Δcka (qep + 1) q l t useSafeCh A hqA hshA).trans
    (congrArg (PRFPRNG.advantage (rootPRNG Z.F encPt)) (congrArg (prefixAdvAvg oa) (funext hPrngEq)))
  rw [hcka, hprng]
  exact h12.trans (add_le_add le_rfl hFs)

private theorem cka_branch_true_redCKAAuthDFPaperBucket_mix_le_mw
    (hDh : Dh.Commutes) (qep : ℕ) (tL : Option ℕ) (par : Bool) (htH : healEpoch tL ≤ (qep + 1) + 1)
    (A : α → DfAdv Pt ℓ) :
    let cka := dhScheme Dh; let prng := rootPRNG Z.F encPt
    let fs := fun o => lFS Z protoSignalCodec ℓ encT (idOf o) maxForwardJumps
    𝒟[oa >>= fun o => CKA.branch cka 1 (healEpoch tL) true
        (redCKAAuthDFPaperBucket cka prng (fs o) lam 1 (qep + 1) tL par (A o))] {true} ≤
      (∑ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
        PRFPRNG.advantage prng (prefixAdvAvg oa fun o =>
          redPRNGAuthDFPaperBucketPacked cka prng (fs o) lam 1 (qep + 1) tL par t (A o))) +
      (𝒟[oa >>= fun o => localAuthDFPaperBucketMode cka prng (fs o) lam 1 (qep + 1) true tL par (A o)] {true} +
        𝒟[oa >>= fun o => localAuthDFPaperBucketMode cka prng (fs o) lam 1 (qep + 1) false tL par (A o)] {true}) := by
  intro cka prng fs
  let _ : MeasurableSpace α := ⊤; have _ : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  let N := qep + 1
  let B_main := fun t => advAvg oa fun o => redPRNGAuthDFPaperBucketMain cka prng (fs o) lam 1 N tL par t (A o)
  let B_forged := fun t => advAvg oa fun o => redPRNGAuthDFPaperBucketForgedHdr cka prng (fs o) lam 1 N tL par t (A o)
  let L_main := fun t => 𝒟[oa >>= fun o => localAuthDFPaperBucketMainLcEq cka prng (fs o) lam 1 N tL par (some t) (A o)] {true}
  let locMode := fun m => 𝒟[oa >>= fun o => localAuthDFPaperBucketMode cka prng (fs o) lam 1 N m tL par (A o)] {true}
  have hSplit : 𝒟[oa >>= fun o => CKA.branch cka 1 (healEpoch tL) true
      (redCKAAuthDFPaperBucket cka prng (fs o) lam 1 N tL par (A o))] {true} ≤
      𝒟[PRFPRNG.branch prng false (B_main (healEpoch tL))] {true} +
      𝒟[PRFPRNG.branch prng false (B_forged (healEpoch tL))] {true} := by
    rw [prngBranch_avg, prngBranch_avg]
    exact evalDist_bind_true_le_add_mw oa _ _ _ fun o =>
      cka_branch_true_redCKAAuthDFPaperBucket_le_main_add_forgedHdr cka prng (fs o) lam 1 N
        (dhScheme_correct Dh hDh) tL par (A o)
  set a := healEpoch tL; set k := (N + 1) - a
  have hak : a + k = N + 1 := Nat.add_sub_of_le htH
  have hak1 : a + k + 1 = N + 2 := by omega
  have hMain : 𝒟[PRFPRNG.branch prng false (B_main a)] {true} ≤
      (∑ t ∈ Finset.Ico a (N + 1), PRFPRNG.advantage prng (B_main t)) + locMode true := by
    have hTel := T1_telescope prng B_main L_main a k fun t ht1 ht2 => by
      dsimp only [B_main, L_main]; rw [prngBranch_avg, prngBranch_avg]
      exact evalDist_bind_true_le_add_mw oa _ _ _ fun o =>
        T1_step cka prng (fs o) lam 1 N tL par t ht1 (by omega) (A o)
    rw [hak1, hak] at hTel
    have hTop : 𝒟[PRFPRNG.branch prng true (B_main (N + 1))] {true} ≤ L_main (N + 1) +
        𝒟[oa >>= fun o => localAuthDFPaperBucketMainLcEq cka prng (fs o) lam 1 N tL par none (A o)] {true} := by
      dsimp only [B_main, L_main]; rw [prngBranch_avg]
      exact evalDist_bind_true_le_add_mw oa _ _ _ fun o => T1_top cka prng (fs o) lam 1 N tL par htH (A o)
    have hSumLc : (∑ t ∈ Finset.Ico a (N + 1), L_main t) + (L_main (N + 1) +
        𝒟[oa >>= fun o => localAuthDFPaperBucketMainLcEq cka prng (fs o) lam 1 N tL par none (A o)] {true}) ≤
        locMode true := by
      rw [← add_assoc, ← Finset.sum_Ico_succ_top htH]
      have hSumInt : (∑ t ∈ Finset.Ico a (N + 2), L_main t) = ∫⁻ o, (∑ t ∈ Finset.Ico a (N + 2),
          𝒟[localAuthDFPaperBucketMainLcEq cka prng (fs o) lam 1 N tL par (some t) (A o)] {true}) ∂𝒟[oa] := by
        dsimp only [L_main]; simp_rw [evalDist_bind_true_eq_lintegral]
        exact (lintegral_finsetSum _ fun _ _ => Measurable.of_discrete).symm
      dsimp only [locMode]
      rw [hSumInt, evalDist_bind_true_eq_lintegral, evalDist_bind_true_eq_lintegral,
        ← lintegral_add_left Measurable.of_discrete]
      exact lintegral_mono fun o => T1_sum_lcEq_add_none_le cka prng (fs o) lam 1 N tL par a (N + 2) (A o)
    rw [show N + 2 = (N + 1) + 1 by omega, Finset.sum_Ico_succ_top htH,
      prng_advantage_advAvg_eq_zero_of_forall_zero prng oa _ (fun o =>
        prng_advantage_redPRNGAuthDFPaperBucketMain_top_eq_zero cka prng (fs o) lam 1 N tL par (A o)),
      add_zero] at hTel
    exact (hTel.trans (add_le_add le_rfl hTop)).trans ((le_of_eq (add_assoc _ _ _)).trans (add_le_add le_rfl hSumLc))
  have hForged : 𝒟[PRFPRNG.branch prng false (B_forged a)] {true} ≤
      (∑ t ∈ Finset.Ico a (N + 2), PRFPRNG.advantage prng (B_forged t)) + locMode false := by
    have hTel := SM.Construction.DeliverForge.prng_ico_telescope prng B_forged a k fun t ht1 ht2 => by
      dsimp only [B_forged]; rw [prngBranch_avg, prngBranch_avg]
      exact evalDist_bind_true_mono_mw oa _ _ fun o =>
        prng_branch_true_redPRNGAuthDFPaperBucketForgedHdr_le_succ_false cka prng (fs o) lam 1 N tL par t ht1 (by omega) (A o)
    rw [hak1, hak] at hTel
    exact hTel.trans (add_le_add le_rfl (by
      dsimp only [B_forged]; rw [prngBranch_avg]
      exact evalDist_bind_true_mono_mw oa _ _ fun o =>
        prng_branch_true_redPRNGAuthDFPaperBucketForgedHdr_top_le_local cka prng (fs o) lam 1 N tL par htH (A o)))
  have hPack := sum_ico_forged_add_main_eq_bucketSlotPacked (by omega : 4 ≤ 3 + 1) tL par N
    (fun t0 => PRFPRNG.advantage prng (B_forged t0)) (fun t0 => PRFPRNG.advantage prng (B_main t0))
    (fun t0 _ hInact => prng_advantage_advAvg_eq_zero_of_forall_zero prng oa _ fun o =>
      prng_advantage_redPRNGAuthDFPaperBucketForgedHdr_eq_zero_of_inactive cka prng (fs o) lam 1 N tL par t0 hInact (A o))
    (fun t0 _ hInact => prng_advantage_advAvg_eq_zero_of_forall_zero prng oa _ fun o =>
      prng_advantage_redPRNGAuthDFPaperBucketMain_eq_zero_of_inactive cka prng (fs o) lam 1 N tL par t0 hInact (A o))
  rw [Finset.sum_congr rfl fun t _ => (by unfold redPRNGAuthDFPaperBucketPacked redPRNGAuthDFPaperBucketSplit; split_ifs <;> rfl :
      (if bucketSlotIsMain (3 + 1) tL par t then
        PRFPRNG.advantage prng (B_main (bucketSlotEpoch (3 + 1) tL par t))
      else PRFPRNG.advantage prng (B_forged (bucketSlotEpoch (3 + 1) tL par t))) =
      PRFPRNG.advantage prng (prefixAdvAvg oa fun o =>
        redPRNGAuthDFPaperBucketPacked cka prng (fs o) lam 1 N tL par t (A o)))] at hPack
  calc _ ≤ _ := hSplit.trans (add_le_add hMain hForged)
    _ = ((∑ t0 ∈ Finset.Ico a (N + 2), PRFPRNG.advantage prng (B_forged t0)) +
          (∑ t0 ∈ Finset.Ico a (N + 1), PRFPRNG.advantage prng (B_main t0))) + (locMode true + locMode false) := by ac_rfl
    _ = _ := by rw [hPack]

end DeliverForgeMix

/-- Multi-wire counterpart of `forgeStage2CellBucketSumPaper_mix_le_v1SessionRedsPaper_dfAdv`:
bounds `∫⁻ o, forgeStage2CellBucketSumPaper ... ∂𝒟[oa]` with `fsAeadAuthMixtureCompBoundMW`
(tight `2 * macForgeryTerm` in B1/B2 and `2 * fsAeadAuthMixtureCompBoundMW + 4 * macForgeryTerm`
in U). -/
theorem forgeStage2CellBucketSumPaper_mix_le_v1SessionRedsPaper_dfAdv_mw
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (Z : Crypto) (K : MlKem) (hD : ∀ k x, Z.D k (Z.E k x) = x)
    {ℓ : ℕ} (hℓ : ℓ < 10 ^ 6) (Dh : DHFun (BitVec 256) Pt) (hDh : Dh.Commutes)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey)
    (oa : ProbComp α) (ida idb : α → IdentityKey) (lam : Pt) (qep q : ℕ)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (dfAdv : α → AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (hq_df : ∀ o, MakesAtMostQueriesDF (dfAdv o) q)
    (hsh_df : ∀ o, SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) (dfAdv o))
    (hg_df : ∀ o, GuardedSMDFShort (dfAdv o)) :
    let qR := min (2 * q) (q + 2)
    let R := fun o => v1SessionRedsPaper ℓ Z K (ida o) (idb o) Dh encPt encT decT lam qep q
    let challAdvDF := fun o => challSimDF'Paper (2 + 1) (qep + 1) (dfAdv o)
    (∫⁻ o, forgeStage2CellBucketSumPaper
        (lFig8 Dh encPt Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000 lam)
        qep sameHdrScheme (challAdvDF o) ∂𝒟[oa]) ≤
    (∑ t ∈ Finset.Ico 2 ((qep + 1) + 2),
      let tL : Option ℕ := some (t - 2)
      (CKA.advantage (dhScheme Dh) 1 (healEpoch tL)
          (prefixAdvAvg oa fun o => ((R o).B_cka tL t).eval (fun _ => challAdvDF o) ()) +
        PRFPRNG.advantage (rootPRNG Z.F encPt)
          (prefixAdvAvg oa fun o => ((R o).B_prng tL t).eval (fun _ => challAdvDF o) ()) +
        (∑ j ∈ Finset.range q,
          fsAeadAuthMixtureCompBoundMW Z protoSignalCodec ℓ oa qR
            (fun o => (R o).fs)
            (fun stage la o => ((R o).B_fs stage la j tL t).eval (fun _ => challAdvDF o) ())) +
        2 * macForgeryTerm Z q)) +
      (∑ t ∈ Finset.Ico 3 ((qep + 1) + 2),
        let tL : Option ℕ := some (t - 3)
        (CKA.advantage (dhScheme Dh) 1 (healEpoch tL)
            (prefixAdvAvg oa fun o => ((R o).B_cka tL t).eval (fun _ => challAdvDF o) ()) +
          PRFPRNG.advantage (rootPRNG Z.F encPt)
            (prefixAdvAvg oa fun o => ((R o).B_prng tL t).eval (fun _ => challAdvDF o) ()) +
          (∑ j ∈ Finset.range q,
            fsAeadAuthMixtureCompBoundMW Z protoSignalCodec ℓ oa qR
              (fun o => (R o).fs)
              (fun stage la o => ((R o).B_fs stage la j tL t).eval (fun _ => challAdvDF o) ())) +
          2 * macForgeryTerm Z q)) +
      (∑ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∑ par ∈ ({false, true} : Finset Bool),
        (CKA.advantage (dhScheme Dh) 1 (healEpoch tL)
            (prefixAdvAvg oa fun o => ((R o).B_cka_u tL par).eval (fun _ => challAdvDF o) ()) +
          (∑ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
            (PRFPRNG.advantage (rootPRNG Z.F encPt)
                (prefixAdvAvg oa fun o => ((R o).B_prng_u tL par t).eval (fun _ => challAdvDF o) ()) +
              (∑ j ∈ Finset.range q,
                2 * fsAeadAuthMixtureCompBoundMW Z protoSignalCodec ℓ oa qR
                  (fun o => (R o).fs)
                  (fun stage la o => ((R o).B_fs_u stage la j tL par t).eval (fun _ => challAdvDF o) ())))) +
          4 * macForgeryTerm Z q)) := by
  intro qR R challAdvDF
  let idOf := fun o => idsOf (ida o) (idb o)
  let cka := dhScheme Dh; let prng := rootPRNG Z.F encPt
  let fs := fun o => lFS Z protoSignalCodec ℓ encT (idOf o) maxForwardJumps
  let B0 := (q + 1) * (maxForwardJumps + 1)
  have hq32' : 2 * q + 25002 < 2 ^ 32 := by omega
  have hq_ch := fun o => challSimDF'Paper_queries (2 + 1) (qep + 1) (dfAdv o) (hq_df o)
  have hsh_ch := fun o => challSimDF'Paper_sendOk (2 + 1) (qep + 1) _ (dfAdv o) (hsh_df o)
  have hg_ch := fun o => challSimDF'Paper_guardedSMDFShort (2 + 1) (qep + 1) (dfAdv o) (hg_df o)
  have hRfs : (fun o => (R o).fs) = (fun o => fsCostedRedsInst Z protoSignalCodec ℓ encT (idOf o) qR) := rfl
  have hc : cka.Correct := dhScheme_correct Dh hDh
  unfold forgeStage2CellBucketSumPaper
  rw [lintegral_add_left Measurable.of_discrete, lintegral_add_left Measurable.of_discrete,
    lintegral_finsetSum _ (fun _ _ => Measurable.of_discrete),
    lintegral_finsetSum _ (fun _ _ => Measurable.of_discrete),
    lintegral_finsetSum _ (fun _ _ => Measurable.of_discrete)]
  refine add_le_add (add_le_add (Finset.sum_le_sum fun t ht => ?_) (Finset.sum_le_sum fun t ht => ?_)) ?_
  · dsimp only []
    have ht2 : 2 ≤ t := (Finset.mem_Ico.mp ht).1
    have hheal : healEpoch (some (t - 2)) = (t - 1) + 1 := by simp only [healEpoch]; omega
    simp_rw [fun o => show (R o).B_cka (some (t - 2)) t = compileCkaDFAtomic ℓ Pt Z Dh encPt encT (idOf o) lam B0
          (SM.Construction.redCKAAuthDFShiftedPaperGenProg (q + 1) B0 0 (qep + 1) maxForwardJumps (t - 1) 0 t) by
        simp only [R, idOf, B0, v1SessionRedsPaper, redCKAAuthDFCasePaperAtomicProg, ht2, and_self, ↓reduceIte],
      fun o => show (R o).B_prng (some (t - 2)) t = compilePrngDFAtomic ℓ Pt Z Dh encPt encT (idOf o) lam B0
          (SM.Construction.redPRNGAuthDFShiftedPaperGenProg (q + 1) B0 0 (qep + 1) maxForwardJumps (t - 1) t false) by
        simp only [R, idOf, B0, v1SessionRedsPaper, redPRNGAuthDFCasePaperAtomicProg, ht2, and_self, ↓reduceIte]]
    rw [hRfs, add_assoc]
    exact df_shifted_cell_mix_le Z Dh encPt encT oa idOf lam hℓ 0 qep q (t - 1) 0 t false (some (t - 2))
      challAdvDF hq_ch hsh_ch _ _ _ _
      (fun o => by
        have ht_eq : (t - 1) + 1 = t := by omega
        rw [hheal, ← ht_eq]
        exact lemma9_df_shifted_dir2_paper cka prng (fs o) lam (qep + 1) (t - 1) hc (by omega)
          (challAdvDF o) (noBadCoinsDF_challSimDF'Paper (2 + 1) (qep + 1) (dfAdv o)))
      (fun o => by rw [hheal]; exact lemma10_df_shifted_dir2_paper cka prng (fs o) lam (qep + 1) (t - 1) t (by omega) (challAdvDF o))
      (fun o => branch_redPRNGAuthDFShiftedDir2Paper_le_localAuthDFShiftedDir2Paper cka prng (fs o) lam (qep + 1) (t - 1) t (challAdvDF o))
      (fun o => redCKAAuthDFShiftedPaperGen_zero cka prng (fs o) lam (qep + 1) (t - 1) t (challAdvDF o))
      (fun o => redPRNGAuthDFShiftedPaperGen_false cka prng (fs o) lam (qep + 1) (t - 1) t (challAdvDF o))
      (localAuthDFShiftedDir2Paper_mix_le_casePaperAtomic_sum_min_mw
        ℓ Z Dh hD encPt encT hinj hdum oa ida idb lam hℓ q qep t hq32' ht challAdvDF hq_ch hsh_ch hg_ch)
  · dsimp only []
    have ht3 : 3 ≤ t := (Finset.mem_Ico.mp ht).1
    have hne2 : ¬ (2 ≤ t ∧ (some (t - 3) : Option ℕ) = some (t - 2)) := by
      rintro ⟨_, hEq⟩; have := Option.some.inj hEq; omega
    have hheal : healEpoch (some (t - 3)) = (t - 2) + 1 := by simp only [healEpoch]; omega
    simp_rw [fun o => show (R o).B_cka (some (t - 3)) t = compileCkaDFAtomic ℓ Pt Z Dh encPt encT (idOf o) lam B0
          (SM.Construction.redCKAAuthDFShiftedPaperGenProg (q + 1) B0 1 (qep + 1) maxForwardJumps (t - 2) t t) by
        simp only [R, idOf, B0, v1SessionRedsPaper, redCKAAuthDFCasePaperAtomicProg, hne2, ht3, and_self, ↓reduceIte],
      fun o => show (R o).B_prng (some (t - 3)) t = compilePrngDFAtomic ℓ Pt Z Dh encPt encT (idOf o) lam B0
          (SM.Construction.redPRNGAuthDFShiftedPaperGenProg (q + 1) B0 1 (qep + 1) maxForwardJumps (t - 2) t true) by
        simp only [R, idOf, B0, v1SessionRedsPaper, redPRNGAuthDFCasePaperAtomicProg, hne2, ht3, and_self, ↓reduceIte]]
    rw [hRfs, add_assoc]
    exact df_shifted_cell_mix_le Z Dh encPt encT oa idOf lam hℓ 1 qep q (t - 2) t t true (some (t - 3))
      challAdvDF hq_ch hsh_ch _ _ _ _
      (fun o => by
        rw [hheal]
        exact lemma9_df_shifted_paper cka prng (fs o) lam (qep + 1) (t - 2) t hc (by omega)
          (challAdvDF o) (noBadCoinsDF_challSimDF'Paper (2 + 1) (qep + 1) (dfAdv o)))
      (fun o => by rw [hheal]; exact lemma10_df_shifted_paper cka prng (fs o) lam 1 (qep + 1) (t - 2) t (by omega) (challAdvDF o))
      (fun o => branch_redPRNGAuthDFShiftedPaper_le_localAuthDFShiftedPaper cka prng (fs o) lam 1 (qep + 1) (t - 2) t (challAdvDF o))
      (fun o => redCKAAuthDFShiftedPaperGen_one cka prng (fs o) lam (qep + 1) (t - 2) t (challAdvDF o))
      (fun o => redPRNGAuthDFShiftedPaperGen_true cka prng (fs o) lam 1 (qep + 1) (t - 2) t (challAdvDF o))
      (localAuthDFShiftedPaper_mix_le_casePaperAtomic_sum_min_mw
        ℓ Z Dh hD encPt encT hinj hdum oa ida idb lam hℓ q qep t hq32' ht challAdvDF hq_ch hsh_ch hg_ch)
  · refine Finset.sum_le_sum fun tL htL => ?_
    rw [lintegral_finsetSum _ (fun _ _ => Measurable.of_discrete)]
    refine Finset.sum_le_sum fun par _ => ?_
    set D_b := advAvg oa fun o => redCKAAuthDFPaperBucket cka prng (fs o) lam 1 (qep + 1) tL par (challAdvDF o)
    have h9_mix : (∫⁻ o, forgeBucketAdvantagePaper
        (lFig8 Dh encPt Z protoSignalCodec ℓ encT (idOf o) 25000 lam) 1 (qep + 1) sameHdrScheme tL par (challAdvDF o) ∂𝒟[oa]) ≤
        CKA.advantage cka 1 (healEpoch tL) D_b +
        𝒟[oa >>= fun o => CKA.branch cka 1 (healEpoch tL) true
          (redCKAAuthDFPaperBucket cka prng (fs o) lam 1 (qep + 1) tL par (challAdvDF o))] {true} := by
      have hle : (∫⁻ o, forgeBucketAdvantagePaper (lFig8 Dh encPt Z protoSignalCodec ℓ encT (idOf o) 25000 lam)
            1 (qep + 1) sameHdrScheme tL par (challAdvDF o) ∂𝒟[oa]) ≤
          𝒟[oa >>= fun o => CKA.branch cka 1 (healEpoch tL) false
            (redCKAAuthDFPaperBucket cka prng (fs o) lam 1 (qep + 1) tL par (challAdvDF o))] {true} := by
        rw [evalDist_bind_true_eq_lintegral]
        exact lintegral_mono fun o => lemma9_df_paper_bucket cka prng (fs o) lam 1 (qep + 1) hc Nat.one_pos tL par (challAdvDF o)
      refine hle.trans ?_
      have hb := Measure.apply_true_le_add_boolDist
        𝒟[CKA.branch cka 1 (healEpoch tL) false D_b]
        𝒟[CKA.branch cka 1 (healEpoch tL) true D_b]
      rw [Measure.boolDist_comm, ← CKA.advantage_eq_boolDist,
        add_comm (𝒟[CKA.branch cka 1 (healEpoch tL) true D_b] {true})] at hb
      simpa only [D_b, ckaBranch_avg] using hb
    have hcka_u := compileCkaDFAtomic_paperBucket_mix_advantage
      Dh encPt Z ℓ hℓ encT oa idOf lam (healEpoch tL) (qep + 1) q tL par challAdvDF hq_ch hsh_ch
    have hprng := cka_branch_true_redCKAAuthDFPaperBucket_mix_le_mw Z Dh encPt encT oa idOf lam hDh qep tL par
      (admissibleLastLeakGuesses_four_healEpoch_le htL) challAdvDF
    have hprng_sum : (∑ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
        PRFPRNG.advantage prng (prefixAdvAvg oa fun o => redPRNGAuthDFPaperBucketPacked cka prng (fs o) lam 1 (qep + 1) tL par t (challAdvDF o))) ≤
        ∑ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
          PRFPRNG.advantage prng (prefixAdvAvg oa fun o => ((R o).B_prng_u tL par t).eval (fun _ => challAdvDF o) ()) :=
      Finset.sum_le_sum fun t _ => compilePrngDFAtomic_paperBucketPacked_mix_le_advantage_nereds
        Dh encPt Z ℓ hℓ encT oa idOf lam (qep + 1) q tL par t challAdvDF hq_ch hsh_ch
    have hfs := localAuthDFPaperBucket_mix_main_add_forgedHdr_le_B_fs_u_sum_min_mw
      ℓ Z Dh hDh hD encPt encT hinj hdum oa ida idb lam hℓ q qep hq32' tL htL par challAdvDF hq_ch hsh_ch hg_ch
    rw [hRfs]
    refine h9_mix.trans ?_
    rw [add_assoc]
    exact add_le_add (le_of_eq hcka_u.symm)
      (hprng.trans ((add_le_add hprng_sum hfs).trans_eq (by rw [← add_assoc, ← Finset.sum_add_distrib]; rfl)))

end Computational.Proofs.E2E.MultiWireFig8Mix

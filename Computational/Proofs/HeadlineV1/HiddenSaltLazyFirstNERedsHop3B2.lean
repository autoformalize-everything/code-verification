/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LegacySpec.Session.StatementComposed -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperFSMulti -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.Fig8Atomic -- proof-setup: allow-public-import
public import Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs
public import Computational.Proofs.E2E.MultiWireSessionBridge -- proof-setup: allow-public-import

import Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNERedsHop3B1

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNERedsHop3B2

public section

open scoped ENNReal
open OracleComp OracleSpec
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun dhScheme)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open _root_.CryptoVerification.E2E (idsOf)
open _root_.CryptoVerification.LibsignalSession.HeadlineV1 (GuardedSMDFShort SendMsgsOkDF)
open _root_.CryptoGames.Ratchet (rootPRNG)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart dummyKey lFS)
open _root_.CryptoGames.SM.Construction.DeliverForge (AdversaryDF MakesAtMostQueriesDF
  localAuthDFShiftedPaper)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8C Fig8St)
open _root_.CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open _root_.CryptoVerification.LibsignalSession (fsCostedRedsInst macForgeryTerm)
open Computational.Proofs.ReductionDsl.Fig8Atomic (atomicShortPubB)
open Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs (redFSAuthDFCasePaperMultiAtomicProg)
open Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNERedsHop3B1
  (localAuthDFShiftedPaperGen_le_casePaperAtomic_sum_min localAuthDFShiftedPaperGen_mix_both)

/-- Stage-2 Hop-3 `B2` (`localAuthDFShiftedPaper`) bound into `fsAeadAuthSlotSumBound` +
`4 * macForgeryTerm` at `qR = min (2 * q) (q + 2)` (`N11b`). -/
theorem localAuthDFShiftedPaper_le_casePaperAtomic_sum_min
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (ℓ : ℕ) (Z : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (hD : ∀ k x, Z.D k (Z.E k x) = x)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey)
    (idA idB : IdentityKey) (lam : Pt)
    (hℓ : ℓ < 10 ^ 6) (q qep t : ℕ)
    (hq32 : 2 * q + 25002 < 2 ^ 32)
    (ht : t ∈ Finset.Ico 3 ((qep + 1) + 2))
    (challAdvDF : AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (hq_ch : MakesAtMostQueriesDF challAdvDF q)
    (hsh_ch : SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) challAdvDF)
    (hg_ch : GuardedSMDFShort challAdvDF) :
    𝒟[localAuthDFShiftedPaper (dhScheme Dh) (rootPRNG Z.F encPt)
        (lFS Z protoSignalCodec ℓ encT (idsOf idA idB) 25000) lam 1 (qep + 1) (t - 2)
        (some ((t - 2) - 1)) t challAdvDF] {true} ≤
      (∑ j ∈ Finset.range q,
        CryptoVerification.E2E.fsAeadAuthSlotSumBound Z (min (2 * q) (q + 2))
          (fsCostedRedsInst Z protoSignalCodec ℓ encT (idsOf idA idB) (min (2 * q) (q + 2)))
          (fun stage la =>
            (redFSAuthDFCasePaperMultiAtomicProg ℓ Pt Z Dh encPt encT (idsOf idA idB) lam
              stage la j (min (2 * q) (q + 2)) q (qep + 1) (some (t - 3)) t).eval (fun _ => challAdvDF) ())) +
      4 * macForgeryTerm Z q :=
  localAuthDFShiftedPaperGen_le_casePaperAtomic_sum_min true ℓ Z Dh hD encPt encT hinj hdum
    idA idB lam hℓ q qep t hq32 ht challAdvDF hq_ch hsh_ch hg_ch

/-- Mixture (`oa : ProbComp α`) counterpart of `localAuthDFShiftedPaper_le_casePaperAtomic_sum_min`
landing in `CryptoVerification.E2E.fsAeadAuthMixtureCompBound`. -/
theorem localAuthDFShiftedPaper_mix_le_casePaperAtomic_sum_min
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {α : Type}
    (ℓ : ℕ) (Z : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (hD : ∀ k x, Z.D k (Z.E k x) = x)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey)
    (oa : ProbComp α) (ida idb : α → IdentityKey) (lam : Pt)
    (hℓ : ℓ < 10 ^ 6) (q qep t : ℕ)
    (hq32 : 2 * q + 25002 < 2 ^ 32)
    (ht : t ∈ Finset.Ico 3 ((qep + 1) + 2))
    (challAdvDF : α → AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (hq_ch : ∀ o, MakesAtMostQueriesDF (challAdvDF o) q)
    (hsh_ch : ∀ o, SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) (challAdvDF o))
    (hg_ch : ∀ o, GuardedSMDFShort (challAdvDF o)) :
    𝒟[oa >>= fun o =>
        localAuthDFShiftedPaper (dhScheme Dh) (rootPRNG Z.F encPt)
          (lFS Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000) lam 1 (qep + 1) (t - 2)
          (some ((t - 2) - 1)) t (challAdvDF o)] {true} ≤
      (∑ j ∈ Finset.range q,
        CryptoVerification.E2E.fsAeadAuthMixtureCompBound Z protoSignalCodec ℓ oa (min (2 * q) (q + 2))
          (fun o => fsCostedRedsInst Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) (min (2 * q) (q + 2)))
          (fun stage la o =>
            (redFSAuthDFCasePaperMultiAtomicProg ℓ Pt Z Dh encPt encT (idsOf (ida o) (idb o)) lam
              stage la j (min (2 * q) (q + 2)) q (qep + 1) (some (t - 3)) t).eval
              (fun _ => challAdvDF o) ())) +
      4 * macForgeryTerm Z q :=
  (localAuthDFShiftedPaperGen_mix_both true ℓ Z Dh hD encPt encT hinj hdum oa ida idb lam hℓ q qep t
    hq32 ht challAdvDF hq_ch hsh_ch hg_ch).1

/-- Multi-wire counterpart of `localAuthDFShiftedPaper_mix_le_casePaperAtomic_sum_min`
landing in `fsAeadAuthMixtureCompBoundMW + 2 * macForgeryTerm`. -/
theorem localAuthDFShiftedPaper_mix_le_casePaperAtomic_sum_min_mw
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {α : Type}
    (ℓ : ℕ) (Z : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (hD : ∀ k x, Z.D k (Z.E k x) = x)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey)
    (oa : ProbComp α) (ida idb : α → IdentityKey) (lam : Pt)
    (hℓ : ℓ < 10 ^ 6) (q qep t : ℕ)
    (hq32 : 2 * q + 25002 < 2 ^ 32)
    (ht : t ∈ Finset.Ico 3 ((qep + 1) + 2))
    (challAdvDF : α → AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (hq_ch : ∀ o, MakesAtMostQueriesDF (challAdvDF o) q)
    (hsh_ch : ∀ o, SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) (challAdvDF o))
    (hg_ch : ∀ o, GuardedSMDFShort (challAdvDF o)) :
    𝒟[oa >>= fun o =>
        localAuthDFShiftedPaper (dhScheme Dh) (rootPRNG Z.F encPt)
          (lFS Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000) lam 1 (qep + 1) (t - 2)
          (some ((t - 2) - 1)) t (challAdvDF o)] {true} ≤
      (∑ j ∈ Finset.range q,
        Computational.Proofs.E2E.MultiWireSessionBridge.fsAeadAuthMixtureCompBoundMW
          Z protoSignalCodec ℓ oa (min (2 * q) (q + 2))
          (fun o => fsCostedRedsInst Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) (min (2 * q) (q + 2)))
          (fun stage la o =>
            (redFSAuthDFCasePaperMultiAtomicProg ℓ Pt Z Dh encPt encT (idsOf (ida o) (idb o)) lam
              stage la j (min (2 * q) (q + 2)) q (qep + 1) (some (t - 3)) t).eval
              (fun _ => challAdvDF o) ())) +
      2 * macForgeryTerm Z q :=
  (localAuthDFShiftedPaperGen_mix_both true ℓ Z Dh hD encPt encT hinj hdum oa ida idb lam hℓ q qep t
    hq32 ht challAdvDF hq_ch hsh_ch hg_ch).2

end

end Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNERedsHop3B2

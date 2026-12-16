/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedReds2
import Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNECell
import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperSim
public import Computational.Proofs.SessionCostedDF -- proof-setup: allow-public-import
import Computational.Proofs.HeadlineV1.DeliverForgePaperChallSim
public import Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper -- proof-setup: allow-public-import
import Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs
import Computational.Proofs.SessionCostedFig8.DFProgFsStage2Bounds
import Computational.Proofs.SessionCostedFig8.DFProgBucketBounds
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperCKA
import Computational.Proofs.SessionCostedFig8.DFFsAtomicBSwapPaper
import Computational.Proofs.SignalWireRoundTrip
import Computational.Proofs.ReductionDsl.GRedBoundedOfBounds
import Computational.Proofs.ReductionDsl.CkaIoFacts
import Computational.Proofs.CryptoGames.CKA.DHProof
import Computational.Proofs.HeadlineV1.DeliverForgePaperUnshiftedPotOK
import Computational.Proofs.HeadlineV1.DeliverForgePaperMultiBucketPotOK
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperFSMulti
import Computational.Proofs.HeadlineV1.Stage2RouterHelpers
import Computational.Proofs.HeadlineV1.Stage2BucketPRNGSwap
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperShiftedCKA
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperShiftedPRNG3
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperBucketPRNG
import Computational.Proofs.SessionCostedFig8.BundlesMultiFs
import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2
import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperBucketFS
import Computational.Proofs.HeadlineV1.Stage2BucketCKASwap
import Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNERedsHop3B1
import Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNERedsHop3B2
import Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNERedsHop3Bucket
import Computational.Proofs.ReductionDsl.SM.DeliverForgeBucketSimEval
import Computational.Proofs.E2E.SpkCostedEval
import Computational.Proofs.E2E.SpkHop2
import Computational.Proofs.E2E.SpkHop2A
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdSkip
import Computational.Proofs.Game.PromotedCostedReds.SimFig8Kept
import Computational.Proofs.Game.PromotedCostedReds.SimFig8SpqrDesc
import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepSend
import Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap
import Computational.Proofs.HeadlineV1.CouplingV1
import Computational.Proofs.HeadlineV1.SignedRefineC
import Computational.Proofs.ReductionDsl.AtomicTablesHonest
import Computational.Proofs.ReductionDsl.FSAEAD.SaltWire
import Computational.Proofs.ReductionDsl.FsAtomicBoundsBase
import Computational.Proofs.ReductionDsl.LibsignalBoundDDHChain
import Computational.Proofs.ReductionDsl.PubRed
import Computational.Proofs.ReductionDsl.SpkHop2Red
import Computational.Proofs.ReductionDsl.SpkLeakRed
import Computational.Proofs.ReductionDsl.SpkLeakRedU
import Computational.Proofs.SessionCostedFig8.ProgSizeBounds
import Computational.Proofs.Fig8SchemeBridge
import Computational.Proofs.SessionCostedFig8.BundlesEval
import Computational.Proofs.SessionCostedFig8.DFFsAtomicBSwapShifted
import Computational.Proofs.SessionCostedFig8.FsAtomicBSwap
import Computational.Proofs.SessionCostedFig8.QuerySubsumes
import Computational.Proofs.WordRAM.Form1.Composition.SessionMixPRNG

/-!
# Paper-Semantics Session Reductions and Cell-Sum Bridge

Defines the paper-semantics `DeliverForge` session reduction package `v1SessionRedsPaper` from
3-way case-split CKA, PRF-PRNG, and FS-AEAD reductions, proves `sessionCostedReductionsBounded`,
and bounds the per-cell and summed advantage terms by `hiddenSaltBoundV1`.-/

public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped BigOperators ENNReal
open ReductionDsl ReductionDsl.Comp OracleSpec OracleComp ENNReal
open CryptoGames CryptoGames.CKA CryptoGames.PRFPRNG CryptoGames.FSAEAD CryptoGames.SM
open CryptoGames.SM.Engine CryptoGames.SM.Engine.RedPRNG CryptoGames.SM.Construction
open CryptoGames.SM.Construction.DeliverForge
namespace CryptoGames.LibsignalSM.Proofs.Refinement

open CryptoGames.Ratchet CryptoGames.SM.Thm1 CryptoVerification.LibsignalSession
open CryptoGames.LibsignalSM CryptoGames.LibsignalSM.Inst CryptoGames.LibsignalSession
open CryptoGames.Ratchet.LibsignalInst CryptoGames.Ratchet.LibsignalSim
open CryptoGames.Ratchet.LibsignalSimC HMAC HKDF CBC LibsignalAead WireAEAD FSAEAD

/-- Paper-engine CKA reduction for cell `(tL, t)` on `challSimDF'Paper (2 + 1) (qep + 1) dfAdv`. -/
@[expose] def redCKAHiddenSaltPaperDF {Pt PQ PQC : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [SampleableType PQC]
    (P : Params PQ PQC) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ) (tL : Option ℕ) (t : ℕ)
    (dfAdv : DeliverForge.AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)) :=
  if 2 ≤ t ∧ tL = some (t - 2) then
    DeliverForge.redCKAAuthDFShiftedDir2Paper (dhScheme Dh) (Ratchet.rootPRNG P.C.F encPt)
      (lFS P.C P.codec ℓ encT idOf 25000) lam (qep + 1) (t - 1) t (DeliverForge.challSimDF'Paper (2 + 1) (qep +
        1) dfAdv)
  else if 3 ≤ t ∧ tL = some (t - 3) then
    DeliverForge.redCKAAuthDFShiftedPaper (dhScheme Dh) (Ratchet.rootPRNG P.C.F encPt)
      (lFS P.C P.codec ℓ encT idOf 25000) lam 1 (qep + 1) (t - 2) t (DeliverForge.challSimDF'Paper (2 + 1) (qep +
        1) dfAdv)
  else
    DeliverForge.redCKAAuthDFPaper (dhScheme Dh) (Ratchet.rootPRNG P.C.F encPt)
      (lFS P.C P.codec ℓ encT idOf 25000) lam 1 (qep + 1) tL t (DeliverForge.challSimDF'Paper (2 + 1) (qep + 1) dfAdv)

/-- Paper-engine PRF-PRNG reduction for cell `(tL, t)` on `challSimDF'Paper (2 + 1) (qep + 1) dfAdv`. -/
@[expose] def redPRNGHiddenSaltPaperDF {Pt PQ PQC : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [SampleableType PQC]
    (P : Params PQ PQC) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ) (tL : Option ℕ) (t : ℕ)
    (dfAdv : DeliverForge.AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)) :=
  if 2 ≤ t ∧ tL = some (t - 2) then
    DeliverForge.redPRNGAuthDFShiftedDir2Paper (dhScheme Dh) (Ratchet.rootPRNG P.C.F encPt)
      (lFS P.C P.codec ℓ encT idOf 25000) lam (qep + 1) (t - 1) t (DeliverForge.challSimDF'Paper (2 + 1) (qep +
        1) dfAdv)
  else if 3 ≤ t ∧ tL = some (t - 3) then
    DeliverForge.redPRNGAuthDFShiftedPaper (dhScheme Dh) (Ratchet.rootPRNG P.C.F encPt)
      (lFS P.C P.codec ℓ encT idOf 25000) lam 1 (qep + 1) (t - 2) t (DeliverForge.challSimDF'Paper (2 + 1) (qep +
        1) dfAdv)
  else
    DeliverForge.redPRNGAuthDFPaper (dhScheme Dh) (Ratchet.rootPRNG P.C.F encPt)
      (lFS P.C P.codec ℓ encT idOf 25000) lam 1 (qep + 1) tL t (DeliverForge.challSimDF'Paper (2 + 1) (qep + 1) dfAdv)

/-- Paper-engine FS-AEAD reduction for cell `(tL, t)` and session `j` on `challSimDF'Paper (2 + 1) (qep + 1) dfAdv`. -/
@[expose] def redFSHiddenSaltPaperDF {Pt PQ PQC : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [SampleableType PQC]
    (P : Params PQ PQC) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (qep j : ℕ) (tL : Option ℕ) (t : ℕ)
    (dfAdv : DeliverForge.AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)) :=
  if 2 ≤ t ∧ tL = some (t - 2) then
    DeliverForge.redFSAuthDFShiftedDir2Paper (dhScheme Dh) (Ratchet.rootPRNG P.C.F encPt)
      (lFS P.C P.codec ℓ encT idOf 25000) lam (qep + 1) j (t - 1) t (DeliverForge.challSimDF'Paper (2 + 1) (qep +
        1) dfAdv)
  else if 3 ≤ t ∧ tL = some (t - 3) then
    DeliverForge.redFSAuthDFShiftedPaper (dhScheme Dh) (Ratchet.rootPRNG P.C.F encPt)
      (lFS P.C P.codec ℓ encT idOf 25000) lam 1 (qep + 1) j (t - 2) t (DeliverForge.challSimDF'Paper (2 +
        1) (qep + 1) dfAdv)
  else
    DeliverForge.redFSAuthDFPaper (dhScheme Dh) (Ratchet.rootPRNG P.C.F encPt)
      (lFS P.C P.codec ℓ encT idOf 25000) lam 1 (qep + 1) j tL t (DeliverForge.challSimDF'Paper (2 + 1) (qep + 1) dfAdv)

/-- Concrete per-cell advantage term for cell `(tL, t)` under the paper engine on `dfAdv`. -/
@[expose] noncomputable def hiddenSaltCellTermPaperDF {Pt PQ PQC : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [SampleableType PQC]
    (P : Params PQ PQC) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (t : ℕ)
    (dfAdv : DeliverForge.AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)) : ℝ≥0∞ :=
  CKA.advantage (dhScheme Dh) 1 (healEpoch tL) (redCKAHiddenSaltPaperDF P ℓ Dh encPt encT idOf lam qep tL t dfAdv) +
  PRFPRNG.advantage (Ratchet.rootPRNG P.C.F encPt)
    (redPRNGHiddenSaltPaperDF P ℓ Dh encPt encT idOf lam qep tL t dfAdv) +
  ∑ j ∈ Finset.range q,
    FSAEAD.advantage (lFS P.C P.codec ℓ encT idOf 25000)
    (redFSHiddenSaltPaperDF P ℓ Dh encPt encT idOf lam qep j tL t dfAdv)

end CryptoGames.LibsignalSM.Proofs.Refinement

namespace CryptoVerification.LibsignalSession

open _root_.ReductionDsl OracleSpec OracleComp _root_.CryptoGames _root_.CryptoGames.SM
  _root_.CryptoGames.SM.Construction _root_.CryptoGames.Ratchet _root_.CryptoGames.LibsignalSM
  _root_.CryptoGames.LibsignalSession _root_.CryptoVerification.LibsignalSession
open Computational.Proofs.ReductionDsl.Fig8SourceCosts (HooksCostBounded bits_succ_le
  bits_le_bits_qep_add cInTransitE_cost_le cCompContainsE_cost_le vRecvC_cost_le
  cTrivialE_cost_le commitEC_cost_le modeCfgEC_injectFullE_cost_le esG_cost esH_cost esSetH_cost
  esSetG_cost esAbort_cost pGet_cost cGsSt_cost cGsSetWin_cost cRecPos_cost otherE_cost
  v0_cost v1_cost v2_cost v3_cost v4_cost implEC_cost_le authOutE_cost_le
  initPRNGEStateC_cost_le initFSEStateC_cost_le hooksPRNGC_costBounded hooksFSC_costBounded
  hooksFSC_costBounded_linear)

section ShiftedPaperDeliverForgeCost

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}
  {ckaInitA ckaInitB : KC → Γ} {ckaSend : Γ → CCoins → Γ × T × I}
  {ckaReceive : Γ → T → Γ × I} {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → SS} {fsInitReceiver : K → RS}
  {fsSend : SS → Header T → M → SS × E} {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
  {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
  {lam : I} {defaultE : E} {sampKR : ProbComp KR} {sampKC : ProbComp KC}
  {sampCCoins : ProbComp CCoins} {sampI : ProbComp I} {sampK : ProbComp K}

local notation "OO_cka" =>
  CKA.ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp fsInitSender fsInitReceiver fsSend fsReceive
    eqT eqI eqM eqE lam defaultE
local notation "S_cka" => CKA.ckaSig KC Γ CCoins T I KR RSt K SS RS M E
local syntax:max "withCkaArgs " ident : term
local macro_rules
  | `(withCkaArgs $f:ident) =>
    `($f (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend) (ckaReceive := ckaReceive)
      (prngInit := prngInit) (prngUp := prngUp) (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
      (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
      (lam := lam) (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC)
      (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK))

/-- Case-split `B_cka` paper reduction program (3-way dispatch). -/
def redCKAAuthDFCasePaperProg (L B qep maxSkip : ℕ) (tL : Option ℕ) (t : ℕ) :
    CostedReduction OO_cka
      (CKA.ckaIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI sampK)
      (SM.specDF (SM.Construction.PartyState Γ T RSt SS RS) M CCoins (Header T × E))
      (CKA.ckaSMCodecDF KC Γ CCoins T I KR RSt K SS RS M E) .unit .unit .bool .bool :=
  if 2 ≤ t ∧ tL = some (t - 2) then
    withCkaArgs SM.Construction.redCKAAuthDFShiftedDir2PaperProg L B qep maxSkip (t - 1) t
  else if 3 ≤ t ∧ tL =
    some (t - 3) then withCkaArgs SM.Construction.redCKAAuthDFShiftedPaperProg L B 1 qep maxSkip (t - 2) t
  else withCkaArgs SM.Construction.redCKAAuthDFPaperProg L B 1 qep maxSkip tL t

/-- Case-split `B_prng` paper reduction program (3-way dispatch). -/
def redPRNGAuthDFCasePaperProg (L B qep maxSkip : ℕ) (tL : Option ℕ) (t : ℕ) :
    CostedReduction (PRFPRNG.prngOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
        fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE)
      (PRFPRNG.prngIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI sampK)
      (SM.specDF (SM.Construction.PartyState Γ T RSt SS RS) M CCoins (Header T × E))
      (PRFPRNG.prngSMCodecDF KC Γ CCoins T I KR RSt K SS RS M E) .unit .unit .bool .bool :=
  if 2 ≤ t ∧ tL = some (t - 2) then
    withCkaArgs SM.Construction.redPRNGAuthDFShiftedDir2PaperProg L B qep maxSkip (t - 1) t
  else if 3 ≤ t ∧ tL =
    some (t - 3) then withCkaArgs SM.Construction.redPRNGAuthDFShiftedPaperProg L B 1 qep maxSkip (t - 2) t
  else withCkaArgs SM.Construction.redPRNGAuthDFPaperProg L B 1 qep maxSkip tL t

/-- Case-split `B_fs` paper reduction program (3-way dispatch). -/
def redFSAuthDFCasePaperProg (L B qep maxSkip j : ℕ) (tL : Option ℕ) (t : ℕ) :
    CostedReduction (PRFPRNG.prngOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
        fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE)
      (PRFPRNG.fsaeadHeaderAdIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI sampK)
      (SM.specDF (SM.Construction.PartyState Γ T RSt SS RS) M CCoins (Header T × E))
      (PRFPRNG.prngSMCodecDF KC Γ CCoins T I KR RSt K SS RS M E) .unit .unit .bool .bool :=
  if 2 ≤ t ∧ tL = some (t - 2) then
    withCkaArgs SM.Construction.redFSAuthDFShiftedDir2PaperProg L B qep maxSkip j (t - 1) t
  else if 3 ≤ t ∧ tL =
    some (t - 3) then withCkaArgs SM.Construction.redFSAuthDFShiftedPaperProg L B 1 qep maxSkip j (t - 2) t
  else withCkaArgs SM.Construction.redFSAuthDFPaperProg L B 1 qep maxSkip j tL t

local notation "redCKACaseP" => withCkaArgs redCKAAuthDFCasePaperProg
local notation "redPRNGCaseP" => withCkaArgs redPRNGAuthDFCasePaperProg
local notation "redFSCaseP" => withCkaArgs redFSAuthDFCasePaperProg

private lemma hdrEqE_cost_le {Γ'}
    (c₁ c₂ : Expr OO_cka Γ' (CKA.ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E)) :
    (SM.Engine.hdrEqE c₁ c₂).cost ≤ c₁.cost + c₂.cost + 40 := by
  have hmax11 : max 1 1 = 1 := rfl
  have hmax14 : max 1 4 = 4 := rfl
  simp only [SM.Engine.hdrEqE, SM.Engine.optTEqE, CKA.ckaOps, Expr.cost, v0_cost, v1_cost, hmax11, hmax14,
    Nat.reduceAdd]
  omega

private lemma deliverForgeEC_cost_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT) (H L qep : ℕ)
    (mo : SM.Construction.Mode) (hhk : HooksCostBounded hk H) {Γ'}
    (es : Expr OO_cka Γ' (SM.Engine.esTy (@SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT) hsT))
    (arg : Expr OO_cka Γ' (.prod .bool (.prod (CKA.ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E)
      (CKA.ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E)))) :
    (SM.Engine.deliverForgeEC hk L 3 qep (SM.Engine.modeCfgEC OO_cka mo) es arg).cost ≤
      es.cost + arg.cost + 3 * H + 650 * L + ReductionDsl.bits qep + ReductionDsl.bits mo.tStar + 4210 := by
  have hqep1 := bits_succ_le qep
  let vpT := @SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT
  let hdrCtT := CKA.ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E
  let decT : Ty S_cka := .prod vpT (.prod .nat (.prod .nat (.base .msg)))
  let Γ0 := .prod (SM.Engine.esTy vpT hsT) (.prod .bool (.prod hdrCtT hdrCtT)) :: Γ'
  let Γ1 : List (Ty S_cka) := SM.Engine.cRecTy :: Γ0
  let Γ2 : List (Ty S_cka) := decT :: .opt decT :: .prod (.opt (.opt decT)) hsT :: Γ1
  have hit0 := cInTransitE_cost_le (vpT := vpT) L (Γ' := Γ0) (SM.Engine.esG (O' :=
    OO_cka) (.fst .v0)) (SM.otherE (.fst (.snd .v0))) (.fst (.snd (.snd .v0)))
  have hit1 := cInTransitE_cost_le (vpT := vpT) L (Γ' := Γ1) (SM.Engine.esG (O' :=
    OO_cka) (.fst .v1)) (SM.otherE (.fst (.snd .v1))) (.snd (.snd (.snd .v1)))
  have hcc1 := cCompContainsE_cost_le (O' := OO_cka) (vpT := vpT) L (Γ' :=
    Γ1) (SM.Engine.esG (.fst .v1)) (SM.Engine.cRecPos .v0)
  have hhe1 := hdrEqE_cost_le (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend) (ckaReceive :=
    ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend) (fsReceive :=
      fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
    (Γ' := Γ1) (.fst (.snd (.snd .v1))) (.snd (.snd (.snd .v1)))
  have hvr := vRecvC_cost_le hk H hhk (Γ' :=
    Γ1) (SM.Engine.esH (.fst .v1)) (SM.Engine.esG (.fst .v1)) (.fst (.snd .v1))
    (SM.pGet (SM.Engine.cGsSt (SM.Engine.esG (.fst .v1))) (.fst (.snd .v1))) (.snd (.snd (.snd .v1))) .none
  have htr := cTrivialE_cost_le (O' := OO_cka) (vpT := vpT) L (Γ' :=
    Γ2) (SM.Engine.esG (.fst .v4))
    (.pair (SM.otherE (.fst (.snd .v4))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))))
  have hcm := commitEC_cost_le hk H L hhk (Γ' :=
    Γ2) (SM.Engine.esSetH (.fst .v4) (.snd .v2)) (SM.Engine.esG (.fst .v4)) (.fst (.snd .v4))
    (SM.pGet (SM.Engine.cGsSt (SM.Engine.esG (.fst .v4))) (.fst (.snd .v4))) (.fst .v0)
    (.pair (SM.otherE (.fst (.snd .v4))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))))
  have hij := modeCfgEC_injectFullE_cost_le (O' := OO_cka) mo (Γ' := Γ2) (.fst (.snd .v0))
  simp only [esG_cost, esH_cost, esSetH_cost, pGet_cost, cGsSt_cost, cRecPos_cost, otherE_cost, Expr.cost,
    v0_cost, v1_cost, v2_cost, v4_cost, Nat.reduceAdd] at hit0 hit1 hcc1 hhe1 hvr htr hcm hij
  simp only [SM.Engine.deliverForgeEC, SM.orE, SM.isSomeE, SM.Engine.cGsWin, SM.Engine.esMk, SM.posEpoch,
    cRecPos_cost, esG_cost, esAbort_cost, esSetH_cost, esSetG_cost, cGsSetWin_cost, Comp.cost, Expr.cost,
    v0_cost, v1_cost, v2_cost, v3_cost, v4_cost, Nat.reduceAdd]
  omega

private lemma implECDF_cost_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT) (H L qep maxSkip : ℕ)
    (mo : SM.Construction.Mode) (hhk : HooksCostBounded hk H) {Γ'}
    (es : Expr OO_cka Γ' (SM.Engine.esTy (@SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT) hsT))
    (q : Expr OO_cka Γ' (CKA.ckaSMQDF KC Γ CCoins T I KR RSt K SS RS M E)) :
    (SM.Engine.implECDF hk L 3 qep maxSkip (SM.Engine.modeCfgEC OO_cka mo) mo.policy es q).cost ≤
      es.cost + q.cost + 18650 * L + L * (ReductionDsl.bits (mo.tL.getD 0) + 2 * ReductionDsl.bits mo.tStar + 40) +
        3 * H + 6 * ReductionDsl.bits qep + (ReductionDsl.bits (mo.tL.getD 0) + 3) + 6 * ReductionDsl.bits mo.tStar +
          (maxSkip + 1) + 22300 := by
  let vpT := @SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT
  let hdrCtT := CKA.ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E
  let Γ0 : List (Ty S_cka) := .prod (SM.Engine.esTy vpT hsT) (CKA.ckaSMQDF KC Γ CCoins T I KR RSt K SS RS M E) :: Γ'
  have himpl := implEC_cost_le hk H L qep maxSkip mo hhk (Γ' :=
    CKA.ckaSMQ KC Γ CCoins T I KR RSt K SS RS M E :: Γ0) (.fst .v1) .v0
  have hdf := deliverForgeEC_cost_le hk H L qep mo hhk (Γ' := (.prod .bool (.prod hdrCtT hdrCtT)) :: Γ0) (.fst .v1) .v0
  simp only [v0_cost, v1_cost, Expr.cost, Nat.reduceAdd] at himpl hdf
  simp only [SM.Engine.implECDF, Comp.cost, Expr.cost, v0_cost, Nat.reduceAdd]
  omega

private lemma cAfterCorrShiftedE_cost_le_cAfterCorrE {O' : Ops S_cka} {vpT : Ty S_cka}
    (L l : ℕ) {Γ'} (s : Expr O' Γ' (SM.Engine.cGsTy vpT)) (p : Expr O' Γ' .bool) :
    (SM.Engine.cAfterCorrShiftedE L l s p).cost ≤ (SM.Engine.cAfterCorrE L s p).cost + 36 * ReductionDsl.bits l +
      650 := by
  have hl1 := ReductionDsl.bits_mono (Nat.sub_le l 1)
  have hb1 : ReductionDsl.bits 1 = 1 := rfl
  simp only [SM.Engine.cAfterCorrShiftedE, SM.Engine.cAfterCorrE, SM.Engine.cGsMk, SM.Engine.cLeakE, SM.maxOptE,
    SM.maxN, SM.leN, SM.boolEq, SM.otherE, SM.pGet, SM.Engine.cRecPos, SM.posSender,
    SM.Engine.cGsSt, SM.Engine.cGsB, SM.Engine.cGsWin, SM.Engine.cGsEpoch, SM.Engine.cGsIdx, SM.Engine.cGsTL,
      SM.Engine.cGsTrans, SM.Engine.cGsChall, SM.Engine.cGsComp, SM.Engine.cGsMaxAcc, SM.Engine.cGsLeaks,
      SM.Engine.cGsCorrs,
    Expr.cost, v0_cost, v1_cost, v2_cost, hb1, Nat.reduceAdd]; omega

private lemma corrECShifted_cost_le_corrEC {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT) (L l : ℕ) (π : SM.Engine.Policy) {Γ'}
    (es : Expr OO_cka Γ' (SM.Engine.esTy (@SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT) hsT))
    (p : Expr OO_cka Γ' .bool) :
    (SM.Engine.corrECShifted hk L l π es p).cost ≤ (SM.Engine.corrEC hk L π es p).cost + 72 * ReductionDsl.bits l +
      1300 := by
  let vpT := @SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT
  let Γ0 : List (Ty S_cka) := .prod (SM.Engine.esTy vpT hsT) .bool :: Γ'
  let psT := CKA.ckaPsTy KC Γ CCoins T I KR RSt K SS RS M E
  have hac0 := cAfterCorrShiftedE_cost_le_cAfterCorrE (O' := OO_cka) (vpT := vpT) L l (Γ' :=
    Γ0) (SM.Engine.esG (.fst .v0)) (.snd .v0)
  have hld : (SM.Engine.leakDoomE (O' := OO_cka) (vpT := vpT) (Γ' :=
    Γ0) L π (SM.Engine.esG (.fst .v0)) (SM.Engine.cAfterCorrShiftedE L l (SM.Engine.esG (.fst .v0)) (.snd .v0))).cost ≤
      (SM.Engine.leakDoomE (O' := OO_cka) (vpT := vpT) (Γ' :=
        Γ0) L π (SM.Engine.esG (.fst .v0)) (SM.Engine.cAfterCorrE L (SM.Engine.esG (.fst .v0)) (.snd .v0))).cost +
        (36 * ReductionDsl.bits l + 650) := by
    simp only [SM.Engine.leakDoomE, Expr.cost]
    omega
  have hac1 := cAfterCorrShiftedE_cost_le_cAfterCorrE (O' := OO_cka) (vpT := vpT) L l (Γ' :=
    psT :: .prod (.opt psT) hsT :: Γ0) (SM.Engine.esG (.fst .v2)) (.snd .v2)
  simp only [SM.Engine.corrECShifted, SM.Engine.corrEC, SM.orE, SM.Engine.esMk, Comp.cost, Expr.cost]
  omega

private lemma implECDFShifted_cost_le_implECDF {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT) (L l Δ qep maxSkip : ℕ) (cfg : SM.Engine.ConfigEC OO_cka)
      (π : SM.Engine.Policy) {Γ'}
    (es : Expr OO_cka Γ' (SM.Engine.esTy (@SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT) hsT))
    (q : Expr OO_cka Γ' (CKA.ckaSMQDF KC Γ CCoins T I KR RSt K SS RS M E)) :
    (SM.Engine.implECDFShifted hk L l Δ qep maxSkip cfg π es q).cost ≤
      (SM.Engine.implECDF hk L Δ qep maxSkip cfg π es q).cost + 72 * ReductionDsl.bits l + 1300 := by
  let vpT := @SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT
  let esT := SM.Engine.esTy vpT hsT
  let smqT := CKA.ckaSMQ KC Γ CCoins T I KR RSt K SS RS M E
  have hcr := corrECShifted_cost_le_corrEC hk L l π (Γ' :=
    .bool :: .prod esT smqT :: smqT :: .prod esT (CKA.ckaSMQDF KC Γ CCoins T I KR RSt K SS RS M E) :: Γ') (.fst .v1) .v0
  simp only [SM.Engine.implECDFShifted, SM.Engine.implECDF, SM.Engine.implECShifted, SM.Engine.implEC, Comp.cost,
    Expr.cost]
  omega

private lemma hooksCKAShiftedC_costBounded (B l tStar : ℕ) :
    HooksCostBounded (withCkaArgs SM.Construction.hooksCKAShiftedC B l tStar) (5 * ReductionDsl.bits l +
      ReductionDsl.bits tStar + (B + 1) + 530) := by
  have hl1 := bits_succ_le l
  have hl2 : ReductionDsl.bits (l + 2) ≤ ReductionDsl.bits (l + 1) + 1 := bits_succ_le (l + 1)
  have hb1 : ReductionDsl.bits 1 = 1 := rfl
  have hB := ReductionDsl.bits_le_succ B
  refine
    { startSend_le :=
      fun _ _ _ _ _ _
      _ => by simp only [SM.Construction.hooksCKAShiftedC, SM.Construction.ckaShiftedStartSendC, SM.Construction.ckaShiftedSetCache, SM.Construction.ckaShiftedSetΓPre, SM.pSet, SM.leN, CKA.ckaIface, CKA.ckaSamplers, CKA.ckaOps, Comp.cost, Expr.cost, v0_cost, v1_cost, v2_cost, v3_cost, v4_cost, hb1, Nat.reduceAdd]; omega
      startRecv_le := fun _ _ _ _ _ _ _ => by
        simp only [SM.Construction.hooksCKAShiftedC, SM.Construction.ckaShiftedStartRecvC,
          SM.Construction.ckaStartRecvAnsE, CKA.ckaOps, Comp.cost, Expr.cost, v0_cost, v1_cost, v2_cost, Nat.reduceAdd]
        omega
      fsSend_le := fun _ _ _ _ _ _ _ _ => by
        simp only [SM.Construction.hooksCKAShiftedC, SM.Construction.ckaShiftedFsSendC, CKA.ckaOps, Comp.cost,
          Expr.cost]
        omega
      fsRecv_le := fun _ _ _ _ _ _ _ _ => by
        simp only [SM.Construction.hooksCKAShiftedC, SM.Construction.ckaShiftedFsRecvC, CKA.ckaOps, Comp.cost,
          Expr.cost]
        omega
      commit_le := fun _ _ _ _ _ => by
        simp only [SM.Construction.hooksCKAShiftedC, SM.Construction.ckaShiftedCommitC,
          SM.Construction.ckaShiftedSetΓPre, SM.pSet, SM.isSomeE, SM.leN, SM.Engine.vpTcurNat, SM.Engine.vpΓ, SM.Engine.vpSetΓ, SM.Engine.vpMk, SM.Engine.vpId, SM.Engine.vpRoot, SM.Engine.vpVS, SM.Engine.vpVR, SM.Engine.vpTcur, CKA.ckaIface, Comp.cost, Expr.cost, v0_cost, v1_cost, v2_cost, v3_cost, v4_cost, hb1, Nat.reduceAdd]
        omega
      reveal_le := fun _ _ _ _ => by simp only [SM.Construction.hooksCKAShiftedC, SM.Construction.ckaShiftedRevealC, SM.Engine.realPartyE, SM.Engine.vpMk, SM.Engine.vpId, SM.Engine.vpRoot, SM.Engine.vpVS, SM.Engine.vpVR, SM.Engine.vpΓ, SM.Engine.vpTcur, SM.Engine.vpTcurNat, SM.leN, SM.pGet, CKA.ckaIface, Comp.cost, Expr.cost, v0_cost, v1_cost, v2_cost, hb1, Nat.reduceAdd]; omega }

private lemma initCKAShiftedEStateC_cost_le (l : ℕ) {Γ'} (bE : Expr OO_cka Γ' .bool) :
    (withCkaArgs SM.Construction.initCKAShiftedEStateC l bE).cost ≤ bE.cost + 800 := by
  have hb0 : ReductionDsl.bits 0 = 1 := rfl
  simp only [SM.Construction.initCKAShiftedEStateC, SM.Engine.mkPartiesE, SM.Engine.cGsInitE, SM.Engine.cGsMk,
    SM.Engine.vpMk, SM.Engine.esMk, CKA.ckaIface, CKA.ckaSamplers, CKA.ckaOps, Comp.cost, Expr.cost, v0_cost,
    v1_cost, v2_cost, hb0, Nat.reduceAdd]
  omega

private abbrev dfStepBound (q qep : ℕ) : ℕ :=
  let L := q + 1
  let B := (q + 1) * (maxForwardJumps + 1)
  24000 * L + L * (3 * ReductionDsl.bits qep + 60) + 3 * B + 200 * ReductionDsl.bits qep + 350000

private lemma add_mul_add_le_ratchetCostBudget_df {q qep a b c : ℕ}
    (ha : a ≤ dfStepBound q qep) (hb : b + c ≤ dfStepBound q qep) :
    a + q * b + q * c ≤ ratchetCostBudget q qep := by
  have hpoly : (q + 1) * dfStepBound q qep ≤ ratchetCostBudget q qep := by
    unfold ratchetCostBudget dfStepBound
    dsimp only
    set M := maxForwardJumps + ReductionDsl.bits qep; set L := q + 1; set B := (q + 1) * (maxForwardJumps + 1)
    have hmfj : maxForwardJumps = 25000 := rfl
    have hbq := ReductionDsl.one_le_bits qep
    have hB_le : B ≤ L * M := Nat.mul_le_mul_left L (by omega)
    have h24 : 24000 * L ≤ L * M := (Nat.mul_comm _ _).trans_le (Nat.mul_le_mul_left L (by omega))
    have hL3b : L * (3 * ReductionDsl.bits qep + 60) ≤ 4 * (L * M) :=
      (Nat.mul_le_mul_left L (by omega : 3 * ReductionDsl.bits qep + 60 ≤ 4 * M)).trans_eq (by ring)
    have hb_LM : ReductionDsl.bits qep ≤ L * M :=
      le_trans (by omega) ((Nat.one_mul M).symm.trans_le (Nat.mul_le_mul_right M (by omega)))
    have h1_LM : 25001 ≤ L * M := (Nat.one_mul _).symm.trans_le (Nat.mul_le_mul (by omega) (by omega))
    exact (Nat.mul_le_mul_left (q +
      1) (by omega : 24000 * L + L * (3 * ReductionDsl.bits qep + 60) + 3 * B + 200 * ReductionDsl.bits qep + 350000 ≤ 2 ^ 12 * (L * M))).trans_eq (by change (q + 1) * (2 ^ 12 * ((q + 1) * M)) = _; ring)
  have hmul := Nat.mul_le_mul_left q hb
  have hring : (q + 1) * dfStepBound q qep = q * dfStepBound q qep + dfStepBound q qep := by
    rw [Nat.add_mul, Nat.one_mul]
  have : q * b + q * c = q * (b + c) := by ring
  exact (by omega : a + q * b + q * c ≤ (q + 1) * dfStepBound q qep).trans hpoly

private lemma implECDFShifted_step_add_le_dfStepBound {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT) (q qep l : ℕ)
    (mo : SM.Construction.Mode) (htStar : mo.tStar < qep + 2) (htL : mo.tL.getD 0 ≤ mo.tStar) (hl : l ≤ mo.tStar)
    (hhk : HooksCostBounded hk
      (let L := q + 1; let B := (q + 1) * (maxForwardJumps + 1); 320 * L + 10 * ReductionDsl.bits qep + B + 2500)) :
    (SM.Engine.implECDFShifted (Γ' :=
      [SM.Engine.esTy (@SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT) hsT,
      CKA.ckaSMQDF KC Γ CCoins T I KR RSt K SS RS M E])
      hk (q + 1) l 3 qep maxForwardJumps (SM.Engine.modeCfgEC OO_cka mo) mo.policy .v0 .v1).cost + 13 +
        (ReductionDsl.bits mo.tStar + 81) ≤ dfStepBound q qep := by
  let L := q + 1
  let B := (q + 1) * (maxForwardJumps + 1)
  have hmfj : maxForwardJumps = 25000 := rfl
  have htStar_bits := bits_le_bits_qep_add (x := mo.tStar) (qep := qep) (by omega)
  have htL_bits := bits_le_bits_qep_add (x := mo.tL.getD 0) (qep := qep) (by omega)
  have hl_bits := bits_le_bits_qep_add (x := l) (qep := qep) (by omega)
  have hsh := implECDFShifted_cost_le_implECDF hk L l 3 qep maxForwardJumps (SM.Engine.modeCfgEC OO_cka mo) mo.policy
    (Γ' := [_, _]) .v0 .v1
  have himpl := implECDF_cost_le hk (320 * L + 10 * ReductionDsl.bits qep + B +
    2500) L qep maxForwardJumps mo hhk (Γ' := [_, _]) .v0 .v1
  simp only [v0_cost, v1_cost] at himpl
  have hmul : L * (ReductionDsl.bits (mo.tL.getD 0) + 2 * ReductionDsl.bits mo.tStar + 40) ≤
    L * (3 * ReductionDsl.bits qep + 60) := Nat.mul_le_mul_left L (by omega)
  dsimp only [L, B, dfStepBound] at hsh himpl hmul ⊢
  omega

theorem redCKAAuthDFShiftedProg_add_totalCost_le (q qep l t : ℕ) (ht : t < qep + 2) (hl : l ≤ t) :
    (withCkaArgs SM.Construction.redCKAAuthDFShiftedProg (q + 1) ((q + 1) * (maxForwardJumps +
      1)) qep maxForwardJumps l t).totalCost q +
      q * (ReductionDsl.bits t + 81) ≤ ratchetCostBudget q qep := by
  let L := q + 1
  let B := (q + 1) * (maxForwardJumps + 1)
  let mo : SM.Construction.Mode := ⟨true, some (l - 1), t⟩
  have hmfj : maxForwardJumps = 25000 := rfl
  have ht_bits := bits_le_bits_qep_add (x := t) (qep := qep) (by omega)
  have hl_bits := bits_le_bits_qep_add (x := l) (qep := qep) (by omega)
  have hl1_bits := bits_le_bits_qep_add (x := l - 1) (qep := qep) (by omega)
  have hstep := implECDFShifted_step_add_le_dfStepBound _ q qep l mo ht (by dsimp [mo]; omega) hl
    ((withCkaArgs hooksCKAShiftedC_costBounded B l t).mono (by dsimp only [L, B]; omega))
  have hinit := withCkaArgs initCKAShiftedEStateC_cost_le l (Γ' := [.unit]) (.bool false)
  have hout := authOutE_cost_le (O' := OO_cka) (vpT :=
    @SM.Construction.ckaVpTy KC Γ CCoins T I KR RSt K SS RS M E) (hsT :=
    @SM.Construction.ckaShiftedHsTy KC Γ CCoins T I KR RSt K SS RS M E) L mo.policy (Γ' :=
    [SM.Construction.ckaShiftedEsTy, .bool]) .v0
  simp only [v0_cost, Expr.cost] at hinit hout
  rw [SM.Construction.redCKAAuthDFShiftedProg_totalCost, add_right_comm _ (q * _)]
  refine add_mul_add_le_ratchetCostBudget_df ?_ hstep
  dsimp only [L, B, mo, SM.Construction.Mode.tH, SM.Construction.Mode.policy, dfStepBound] at hinit hout ⊢
  simp only [Option.getD_some] at hout ⊢
  omega

theorem redPRNGAuthDFShiftedProg_add_totalCost_le (q qep l t : ℕ) (ht : t < qep + 2) (hl : l ≤ t) :
    (withCkaArgs SM.Construction.redPRNGAuthDFShiftedProg (q + 1) ((q + 1) * (maxForwardJumps +
      1)) 1 qep maxForwardJumps l t).totalCost q +
      q * (ReductionDsl.bits t + 81) ≤ ratchetCostBudget q qep := by
  let L := q + 1
  let B := (q + 1) * (maxForwardJumps + 1)
  let mo : SM.Construction.Mode := ⟨true, some (l - 1), t⟩
  have hmfj : maxForwardJumps = 25000 := rfl
  have ht_bits := bits_le_bits_qep_add (x := t) (qep := qep) (by omega)
  have hl_bits := bits_le_bits_qep_add (x := l) (qep := qep) (by omega)
  have hl1_bits := bits_le_bits_qep_add (x := l - 1) (qep := qep) (by omega)
  have htH_bits := bits_le_bits_qep_add (x := healEpoch (some (l - 1))) (qep := qep) (by dsimp [healEpoch]; omega)
  have hstep := implECDFShifted_step_add_le_dfStepBound _ q qep l mo ht (by dsimp [mo]; omega) hl
    ((withCkaArgs hooksPRNGC_costBounded B mo).mono (by dsimp only [L, B, mo, SM.Construction.Mode.tH]; omega))
  have hinit := withCkaArgs initPRNGEStateC_cost_le mo (Γ' := [.unit]) (.bool false)
  have hout := authOutE_cost_le (O' := OO_cka) (vpT :=
    @SM.Construction.prngVpTy KC Γ CCoins T I KR RSt K SS RS M E) (hsT :=
    @SM.Construction.prngHsTy KC Γ CCoins T I KR RSt K SS RS M E) L mo.policy (Γ' := [SM.Construction.prngEsTy,
    .bool]) .v0
  simp only [v0_cost, Expr.cost] at hinit hout
  rw [SM.Construction.redPRNGAuthDFShiftedProg_totalCost, add_right_comm _ (q * _)]
  refine add_mul_add_le_ratchetCostBudget_df ?_ hstep
  dsimp only [L, B, mo, SM.Construction.Mode.tH, SM.Construction.Mode.policy, dfStepBound] at hinit hout ⊢
  simp only [Option.getD_some, Nat.reduceAdd] at hinit hout ⊢
  omega

theorem redFSAuthDFShiftedProg_add_totalCost_le (q qep j l t : ℕ) (ht : t < qep + 2) (hl : l ≤ t) (hj : j < q) :
    (withCkaArgs SM.Construction.redFSAuthDFShiftedProg (q + 1) ((q + 1) * (maxForwardJumps +
      1)) 1 qep maxForwardJumps j l t).totalCost q +
      q * (ReductionDsl.bits t + 81) ≤ ratchetCostBudget q qep := by
  let L := q + 1
  let B := (q + 1) * (maxForwardJumps + 1)
  let mo : SM.Construction.Mode := ⟨true, some (l - 1), t⟩
  have hmfj : maxForwardJumps = 25000 := rfl
  have ht_bits := bits_le_bits_qep_add (x := t) (qep := qep) (by omega)
  have hl_bits := bits_le_bits_qep_add (x := l) (qep := qep) (by omega)
  have hl1_bits := bits_le_bits_qep_add (x := l - 1) (qep := qep) (by omega)
  have htH_bits := bits_le_bits_qep_add (x := healEpoch (some (l - 1))) (qep := qep) (by dsimp [healEpoch]; omega)
  have hstep := implECDFShifted_step_add_le_dfStepBound _ q qep l mo ht (by dsimp [mo]; omega) hl
    ((withCkaArgs hooksFSC_costBounded_linear L B mo j).mono (by dsimp only [L, B, mo, SM.Construction.Mode.tH]; omega))
  have hinit := withCkaArgs initFSEStateC_cost_le L mo j (Γ' := [.unit]) (.bool false)
  simp only [Expr.cost] at hinit
  rw [SM.Construction.redFSAuthDFShiftedProg_totalCost]
  refine add_mul_add_le_ratchetCostBudget_df ?_ hstep
  dsimp only [L, B, mo, SM.Construction.Mode.tH, dfStepBound] at hinit ⊢
  omega

theorem redCKAAuthDFCasePaperProg_totalCost_le (q qep t : ℕ) (tL : Option ℕ) (ht : t < qep + 2) (htL : tL.getD 0 ≤ t) :
    (redCKACaseP (q + 1) ((q + 1) * (maxForwardJumps + 1)) qep maxForwardJumps tL t).totalCost q ≤
      ratchetCostBudget q qep := by
  unfold redCKAAuthDFCasePaperProg
  split_ifs with h2 h3
  · exact (SM.Construction.redCKAAuthDFShiftedDir2PaperProg_totalCost_le_nonPaper (q + 1) ((q +
      1) * (maxForwardJumps +
      1)) (t - 1) t qep maxForwardJumps q).trans
      (redCKAAuthDFShiftedProg_add_totalCost_le q qep (t - 1) t ht (by omega))
  · exact (SM.Construction.redCKAAuthDFShiftedPaperProg_totalCost_le_nonPaper (q + 1) ((q + 1) * (maxForwardJumps +
      1)) (t - 2) t qep maxForwardJumps q).trans (redCKAAuthDFShiftedProg_totalCost_le q qep (t - 2) t ht (by omega))
  · exact (SM.Construction.redCKAAuthDFPaperProg_totalCost_le_nonPaper (q + 1) ((q + 1) * (maxForwardJumps +
      1)) 1 qep maxForwardJumps tL t q).trans (redCKAAuthDFProg_totalCost_le q qep t tL ht htL)

theorem redPRNGAuthDFCasePaperProg_totalCost_le (q qep t : ℕ) (tL : Option ℕ) (ht : t < qep + 2) (htL : tL.getD 0 ≤ t) :
    (redPRNGCaseP (q + 1) ((q + 1) * (maxForwardJumps + 1)) qep maxForwardJumps tL t).totalCost q ≤
      ratchetCostBudget q qep := by
  unfold redPRNGAuthDFCasePaperProg
  split_ifs with h2 h3
  · exact (SM.Construction.redPRNGAuthDFShiftedDir2PaperProg_totalCost_le_nonPaper (q + 1) ((q +
      1) * (maxForwardJumps +
      1)) (t - 1) t qep maxForwardJumps q).trans
      (redPRNGAuthDFShiftedProg_add_totalCost_le q qep (t - 1) t ht (by omega))
  · exact (SM.Construction.redPRNGAuthDFShiftedPaperProg_totalCost_le_nonPaper (q + 1) ((q + 1) * (maxForwardJumps +
      1)) (t - 2) t qep maxForwardJumps q).trans (redPRNGAuthDFShiftedProg_totalCost_le q qep (t - 2) t ht (by omega))
  · exact (SM.Construction.redPRNGAuthDFPaperProg_totalCost_le_nonPaper (q + 1) ((q + 1) * (maxForwardJumps +
      1)) 1 qep maxForwardJumps tL t q).trans (redPRNGAuthDFProg_totalCost_le q qep t tL ht htL)

theorem redFSAuthDFCasePaperProg_totalCost_le (q qep j t : ℕ) (tL : Option ℕ) (ht : t < qep + 2) (htL : tL.getD 0 ≤
    t) (hj : j < q) :
    (redFSCaseP (q + 1) ((q + 1) * (maxForwardJumps + 1)) qep maxForwardJumps j tL t).totalCost q ≤
      ratchetCostBudget q qep := by
  unfold redFSAuthDFCasePaperProg
  split_ifs with h2 h3
  · exact (SM.Construction.redFSAuthDFShiftedDir2PaperProg_totalCost_le_nonPaper (q + 1) ((q +
      1) * (maxForwardJumps +
      1)) j (t - 1) t qep maxForwardJumps q).trans
      (redFSAuthDFShiftedProg_add_totalCost_le q qep j (t - 1) t ht (by omega) hj)
  · exact (SM.Construction.redFSAuthDFShiftedPaperProg_totalCost_le_nonPaper (q + 1) ((q + 1) * (maxForwardJumps +
      1)) j (t - 2) t qep maxForwardJumps q).trans
      (redFSAuthDFShiftedProg_totalCost_le q qep j (t - 2) t ht (by omega) hj)
  · exact (SM.Construction.redFSAuthDFPaperProg_totalCost_le_nonPaper (q + 1) ((q + 1) * (maxForwardJumps +
      1)) 1 qep maxForwardJumps j tL t q).trans (redFSAuthDFProg_totalCost_le q qep j t tL ht htL hj)

theorem redCKAAuthDFCasePaperProg_totalQueries_le (L B qep maxSkip : ℕ) (tL : Option ℕ) (t q : ℕ) :
    (redCKACaseP L B qep maxSkip tL t).totalQueries (fun _ => 1) (fun _ => 0) q ≤ 2 + 2 * q := by
  unfold redCKAAuthDFCasePaperProg
  split_ifs
  · have h : (withCkaArgs SM.Construction.redCKAAuthDFShiftedDir2PaperProg L B qep maxSkip (t - 1) t).totalQueries
      (fun _ => 1) (fun _ => 0) q = 2 + q * 2 := by
      simp [CostedReduction.totalQueries, SM.Construction.redCKAAuthDFShiftedDir2PaperProg,
        SM.Construction.redCKAAuthDFShiftedPaperGenProg, ReductionDsl.Comp.queries]
    omega
  · have h : (withCkaArgs SM.Construction.redCKAAuthDFShiftedPaperProg L B 1 qep maxSkip (t - 2) t).totalQueries
      (fun _ => 1) (fun _ => 0) q = 2 + q * 2 := by
      simp [CostedReduction.totalQueries, SM.Construction.redCKAAuthDFShiftedPaperProg,
        SM.Construction.redCKAAuthDFShiftedPaperGenProg, ReductionDsl.Comp.queries]
    omega
  · rw [SM.Construction.redCKAAuthDFPaperProg_totalQueries]
    omega

theorem redPRNGAuthDFCasePaperProg_totalQueries (L B qep maxSkip : ℕ) (tL : Option ℕ) (t q : ℕ) :
    (redPRNGCaseP L B qep maxSkip tL t).totalQueries (fun _ => 1) (fun _ => 0) q = 2 + q * 2 := by
  unfold redPRNGAuthDFCasePaperProg
  split_ifs
  · dsimp only [CostedReduction.totalQueries, SM.Construction.redPRNGAuthDFShiftedDir2PaperProg,
      SM.Construction.redPRNGAuthDFShiftedPaperGenProg, ReductionDsl.Comp.queries]
    rw [SM.Construction.initPRNGEStateC_queries, SM.Construction.implECDFShiftedPaper_hooksPRNGC_queries]
    omega
  · dsimp only [CostedReduction.totalQueries, SM.Construction.redPRNGAuthDFShiftedPaperProg,
      SM.Construction.redPRNGAuthDFShiftedPaperGenProg, ReductionDsl.Comp.queries]
    rw [SM.Construction.initPRNGEStateC_queries, SM.Construction.implECDFShiftedPaper_hooksPRNGC_queries]
    omega
  · exact SM.Construction.redPRNGAuthDFPaperProg_totalQueries _ _ _ _ _ _ _ _

theorem redFSAuthDFCasePaperProg_totalQueries (L B qep maxSkip j : ℕ) (tL : Option ℕ) (t q : ℕ) :
    (redFSCaseP L B qep maxSkip j tL t).totalQueries (fun _ => 1) (fun _ => 0) q = q * 2 := by
  unfold redFSAuthDFCasePaperProg
  split_ifs
  · dsimp only [CostedReduction.totalQueries, SM.Construction.redFSAuthDFShiftedDir2PaperProg,
      SM.Construction.redFSAuthDFShiftedPaperGenProg, ReductionDsl.Comp.queries]
    rw [SM.Construction.initFSEStateC_queries, SM.Construction.implECDFShiftedPaper_hooksFSC_queries]
    omega
  · dsimp only [CostedReduction.totalQueries, SM.Construction.redFSAuthDFShiftedPaperProg,
      SM.Construction.redFSAuthDFShiftedPaperGenProg, ReductionDsl.Comp.queries]
    rw [SM.Construction.initFSEStateC_queries, SM.Construction.implECDFShiftedPaper_hooksFSC_queries]
    omega
  · exact SM.Construction.redFSAuthDFPaperProg_totalQueries _ _ _ _ _ _ _ _ _

theorem redCKAAuthDFCasePaperProg_gredBounded (q qep t : ℕ) (tL : Option ℕ) (ht : t < qep + 2) (htL : tL.getD 0 ≤ t)
    (hsize : (redCKACaseP (q + 1) ((q + 1) * (maxForwardJumps + 1)) qep maxForwardJumps tL t).size ≤
      ReductionDsl.reductionSizeBudget) :
    GRedBounded (redCKACaseP (q + 1) ((q + 1) * (maxForwardJumps + 1)) qep maxForwardJumps tL t) (fun _ =>
      1) (fun _ => 0) q (2 + 2 * q) (ratchetCostBudget q qep) :=
  _root_.CryptoVerification.E2E.Costed.gRedBounded_of_bounds_const _ _ _ q (2 + 2 * q) (ratchetCostBudget q qep)
    (redCKAAuthDFCasePaperProg_totalCost_le q qep t tL ht htL) hsize
      (redCKAAuthDFCasePaperProg_totalQueries_le _ _ _ _ _ _ _)
    (CKA.ckaOps_sizeHonest _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) (CKA.ckaSamplers_sizeHonest _ _ _ _ _)
    (ReductionDsl.ckaSig_ioCapSound _ _ _ _ _ _ _ _ _ _ _ _) (ReductionDsl.ckaOps_noTbl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (ReductionDsl.ckaIface_ckaDF_ioHonest _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)

theorem redPRNGAuthDFCasePaperProg_gredBounded (q qep t : ℕ) (tL : Option ℕ) (ht : t < qep + 2) (htL : tL.getD 0 ≤ t)
    (hsize : (redPRNGCaseP (q + 1) ((q + 1) * (maxForwardJumps + 1)) qep maxForwardJumps tL t).size ≤
      ReductionDsl.reductionSizeBudget) :
    GRedBounded (redPRNGCaseP (q + 1) ((q + 1) * (maxForwardJumps + 1)) qep maxForwardJumps tL t) (fun _ =>
      1) (fun _ => 0) q (2 + 2 * q) (ratchetCostBudget q qep) :=
  _root_.CryptoVerification.E2E.Costed.gRedBounded_of_bounds_const _ _ _ q (2 + 2 * q) (ratchetCostBudget q qep)
    (redPRNGAuthDFCasePaperProg_totalCost_le q qep t tL ht htL) hsize
      (by rw [redPRNGAuthDFCasePaperProg_totalQueries]; omega)
    (PRFPRNG.prngOps_sizeHonest _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) (PRFPRNG.prngSamplers_sizeHonest _ _ _ _ _)
    (ReductionDsl.ckaSig_ioCapSound _ _ _ _ _ _ _ _ _ _ _ _) (ReductionDsl.ckaOps_noTbl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (ReductionDsl.prngIface_ckaDF_ioHonest _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)

theorem redFSAuthDFCasePaperProg_gredBounded (q qep j t : ℕ) (tL : Option ℕ) (ht : t < qep + 2) (htL : tL.getD 0 ≤
    t) (hj : j < q)
    (hsize : (redFSCaseP (q + 1) ((q + 1) * (maxForwardJumps + 1)) qep maxForwardJumps j tL t).size ≤
      ReductionDsl.reductionSizeBudget) :
    GRedBounded (redFSCaseP (q + 1) ((q + 1) * (maxForwardJumps + 1)) qep maxForwardJumps j tL t) (fun _ =>
      1) (fun _ => 0) q (2 * q) (ratchetCostBudget q qep) :=
  _root_.CryptoVerification.E2E.Costed.gRedBounded_of_bounds_const _ _ _ q (2 * q) (ratchetCostBudget q qep)
    (redFSAuthDFCasePaperProg_totalCost_le q qep j t tL ht htL hj) hsize
      (by rw [redFSAuthDFCasePaperProg_totalQueries]; omega)
    (PRFPRNG.prngOps_sizeHonest _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) (PRFPRNG.prngSamplers_sizeHonest _ _ _ _ _)
    (ReductionDsl.ckaSig_ioCapSound _ _ _ _ _ _ _ _ _ _ _ _) (ReductionDsl.ckaOps_noTbl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (ReductionDsl.fsaeadHeaderAdIface_ckaDF_ioHonest _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)

end ShiftedPaperDeliverForgeCost
end CryptoVerification.LibsignalSession

namespace CryptoVerification.E2E

open _root_.ReductionDsl OracleSpec OracleComp ENNReal MeasureTheory
open _root_.CryptoGames _root_.CryptoGames.LibsignalSM _root_.CryptoGames.LibsignalSM.Inst
open _root_.CryptoGames.Ratchet _root_.CryptoGames.CKA _root_.CryptoGames.SM _root_.CryptoGames.SM.Construction
open _root_.CryptoGames.SM.Engine _root_.CryptoGames.SM.Thm1 _root_.CryptoGames.SM.ThmB
open _root_.CryptoGames.LibsignalSession _root_.CryptoGames.Ratchet.LibsignalInst
open _root_.CryptoGames.Ratchet.LibsignalSim _root_.CryptoGames.LibsignalSM.Proofs
open _root_.CryptoVerification.LibsignalSession _root_.CryptoVerification.LibsignalProtoCodec
open _root_.CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins)
open _root_.CryptoVerification.SpqrV1Sync.SendTotal (Encaps1Total)
open _root_.CryptoVerification.LibsignalSession.HeadlineV1
open _root_.CryptoVerification.E2E _root_.CryptoVerification.E2E.Signed
open _root_.CryptoGames.SM.Construction.AuthL11
open HMAC HKDF CBC LibsignalAead AEADScheme MACScheme WireAEAD FSAEAD
open Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper
open Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs
open Computational.Proofs.SessionCostedFig8.DFProgFsStage2Bounds
open Computational.Proofs.SessionCostedFig8.DFProgBucketBounds

/-- Paper-engine `SessionCostedReductions` instance sharing the first 7 projections with
`v1SessionReds` and replacing the 4 `DeliverForge` reductions with compiled atomic paper programs. -/
@[expose] def v1SessionRedsPaper {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (ℓ : ℕ) (C : Crypto) (K : LibsignalSpqrV1.MlKem) (idA idB : IdentityKey)
    (Dh : CKA.DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) :
    SessionCostedReductions Pt ℓ C K idA idB Dh encPt encT decT lam :=
  { v1SessionReds ℓ C K idA idB Dh encPt encT decT lam qep q with
    challSimDF := challSimDF'PaperAtomicProg Dh encPt C ℓ encT (idsOf idA idB) lam (qep + 1) q
    B_cka := fun tL t => redCKAAuthDFCasePaperAtomicProg Dh encPt C ℓ encT (idsOf idA idB) lam (qep + 1) q tL t
    B_prng := fun tL t => redPRNGAuthDFCasePaperAtomicProg Dh encPt C ℓ encT (idsOf idA idB) lam (qep + 1) q tL t
    B_fs := fun stage la j tL t => redFSAuthDFCasePaperMultiAtomicProg ℓ Pt C Dh encPt encT (idsOf idA
      idB) lam stage la j (min (2 * q) (q + 2)) q (qep + 1) tL t
    B_cka_u := fun tL par => redCKAAuthDFPaperBucketAtomicProg Dh encPt C ℓ encT (idsOf idA idB) lam (qep + 1) q tL par
    B_prng_u := fun tL par t => redPRNGAuthDFPaperBucketHybridAtomicProg Dh encPt C ℓ encT (idsOf idA idB) lam (qep +
      1) q tL par t
    B_fs_u := fun stage la j tL par t =>
      if healEpoch tL ≤ t ∧ t ≤ min (qep + 1) (q + 11) + 3 ∧ j < q then
        redFSAuthDFPaperMultiBucketAtomicProg ℓ Pt C Dh encPt encT (idsOf idA idB) lam stage la (q *
          (t - healEpoch tL) + j) (min (2 * q) (q + 2)) q (qep + 1) tL par
      else dummyFsStage2AtomicProg Dh encPt C ℓ encT (idsOf idA idB) lam }

/-- `v1SessionRedsPaper` satisfies `sessionCostedReductionsBounded` when `qep ≤ q + 10`. -/
theorem v1SessionRedsPaper_bounded {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (ℓ : ℕ) (C : Crypto) (K : LibsignalSpqrV1.MlKem) (idA idB : IdentityKey)
    (Dh : CKA.DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (hqep : qep ≤ q + 10) :
    sessionCostedReductionsBounded ℓ C K idA idB Dh encPt encT decT lam qep q
      (v1SessionRedsPaper ℓ C K idA idB Dh encPt encT decT lam qep q) := by
  have hb := v1SessionReds_bounded ℓ C K idA idB Dh encPt encT decT lam qep q hqep
  refine ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1,
    challSimDF'PaperAtomicProg_gRedBounded Dh encPt C ℓ encT (idsOf idA idB) lam (qep + 1) q,
    fun t ht => let ht2 := (Finset.mem_Ico.mp ht).2; ⟨redCKAAuthDFCasePaperAtomicProg_gRedBounded Dh encPt C ℓ encT (idsOf idA idB) lam (qep + 1) q t (some (t - 2)) ht2 (by simp),
      redPRNGAuthDFCasePaperAtomicProg_gRedBounded Dh encPt C ℓ encT (idsOf idA idB) lam (qep + 1) q t (some (t - 2)) ht2 (by simp),
      fun j _ stage la => redFSAuthDFCasePaperMultiAtomicProg_gRedBounded ℓ Pt C Dh encPt encT (idsOf idA idB) lam stage la j (min (2 * q) (q + 2)) q (qep + 1) (some (t - 2)) t⟩,
    fun t ht => let ht2 := (Finset.mem_Ico.mp ht).2; ⟨redCKAAuthDFCasePaperAtomicProg_gRedBounded Dh encPt C ℓ encT (idsOf idA idB) lam (qep + 1) q t (some (t - 3)) ht2 (by simp),
      redPRNGAuthDFCasePaperAtomicProg_gRedBounded Dh encPt C ℓ encT (idsOf idA idB) lam (qep + 1) q t (some (t - 3)) ht2 (by simp),
      fun j _ stage la => redFSAuthDFCasePaperMultiAtomicProg_gRedBounded ℓ Pt C Dh encPt encT (idsOf idA idB) lam stage la j (min (2 * q) (q + 2)) q (qep + 1) (some (t - 3)) t⟩,
    fun tL htL par => by
      have htL_le : tL.getD 0 ≤ (qep + 1) + 2 := by
        simp only [admissibleLastLeakGuesses, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at htL
        rcases htL with rfl | ⟨l, hl, rfl⟩ <;> [simp; (simp; omega)]
      exact ⟨redCKAAuthDFPaperBucketAtomicProg_gRedBounded Dh encPt C ℓ encT (idsOf idA idB) lam (qep + 1) q tL par htL_le (by omega),
        fun t ht => ⟨redPRNGAuthDFPaperBucketHybridAtomicProg_gRedBounded Dh encPt C ℓ encT (idsOf idA idB) lam (qep + 1) q tL par t (Finset.mem_Ico.mp ht).2 htL_le (by omega),
          fun j _ stage la => by dsimp only [v1SessionRedsPaper]; split_ifs <;> [exact redFSAuthDFPaperMultiBucketAtomicProg_gRedBounded ℓ Pt C Dh encPt encT (idsOf idA idB) lam stage la (q * (t - healEpoch tL) + j) (min (2 * q) (q + 2)) q (qep + 1) tL par; exact dummyFsStage2AtomicProg_gRedBounded Dh encPt C ℓ encT (idsOf idA idB) lam (qep + 1) q (2 * q)]⟩⟩,
    fun t _ A hA => ⟨Computational.Proofs.HeadlineV1.DeliverForgePaperUnshiftedPotOK.redPRNGAuthDFCasePaperAtomicProg_makesAtMostQueries ℓ C Dh encPt encT (idsOf idA idB) lam (qep + 1) q (some (t - 2)) t A hA,
      fun j _ stage la => Computational.Proofs.HeadlineV1.DeliverForgePaperMultiBucketPotOK.redFSAuthDFCasePaperMultiAtomicProg_makesAtMostQueries_min ℓ C Dh encPt encT (idsOf idA idB) lam stage la j (min (2 * q) (q + 2)) q (qep + 1) (some (t - 2)) t A hA⟩,
    fun t _ A hA => ⟨Computational.Proofs.HeadlineV1.DeliverForgePaperUnshiftedPotOK.redPRNGAuthDFCasePaperAtomicProg_makesAtMostQueries ℓ C Dh encPt encT (idsOf idA idB) lam (qep + 1) q (some (t - 3)) t A hA,
      fun j _ stage la => Computational.Proofs.HeadlineV1.DeliverForgePaperMultiBucketPotOK.redFSAuthDFCasePaperMultiAtomicProg_makesAtMostQueries_min ℓ C Dh encPt encT (idsOf idA idB) lam stage la j (min (2 * q) (q + 2)) q (qep + 1) (some (t - 3)) t A hA⟩,
    fun tL _ par t _ A hA => ⟨Computational.Proofs.HeadlineV1.DeliverForgePaperMultiBucketPotOK.redPRNGAuthDFPaperBucketHybridAtomicProg_makesAtMostQueries Dh encPt C ℓ encT (idsOf idA idB) lam (qep + 1) q tL par t A hA,
      fun j _ stage la => by dsimp only [v1SessionRedsPaper]; split_ifs <;> [exact Computational.Proofs.HeadlineV1.DeliverForgePaperMultiBucketPotOK.redFSAuthDFPaperMultiBucketAtomicProg_makesAtMostQueries_min ℓ C Dh encPt encT (idsOf idA idB) lam stage la (q * (t - healEpoch tL) + j) (min (2 * q) (q + 2)) q (qep + 1) tL par A hA; exact Computational.Proofs.HeadlineV1.DeliverForgePaperMultiBucketPotOK.dummyFsStage2AtomicProg_makesAtMostQueries Dh encPt C ℓ encT (idsOf idA idB) lam q (min (2 * q) (q + 2)) A hA]⟩⟩

section PaperEvalBridges

open _root_.CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins)
open _root_.CryptoVerification.LibsignalSession.HeadlineV1 _root_.CryptoVerification.E2E.Signed
open _root_.CryptoGames.SM.Construction.AuthL11
open Computational.Proofs.ReductionDsl.Fig8Atomic (atomicShortPubB)

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

@[simp] theorem v1SessionRedsPaper_spk (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : CKA.DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey →
    Option Pt) (lam : Pt) (qep q : ℕ) :
    (v1SessionRedsPaper ℓ C K idA idB Dh encPt encT decT lam qep q).spk =
      (v1SessionReds ℓ C K idA idB Dh encPt encT decT lam qep q).spk := rfl
@[simp] theorem v1SessionRedsPaper_fig8 (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : CKA.DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey →
    Option Pt) (lam : Pt) (qep q : ℕ) :
    (v1SessionRedsPaper ℓ C K idA idB Dh encPt encT decT lam qep q).fig8 =
      fig8RedsInst Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) lam (qep + 1) q := rfl
@[simp] theorem v1SessionRedsPaper_fs (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : CKA.DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey →
    Option Pt) (lam : Pt) (qep q : ℕ) :
    (v1SessionRedsPaper ℓ C K idA idB Dh encPt encT decT lam qep q).fs =
      fsCostedRedsInst C protoSignalCodec ℓ encT (idsOf idA idB) (min (2 * q) (q + 2)) := rfl
@[simp] theorem v1SessionRedsPaper_simFig8 (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : CKA.DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey →
    Option Pt) (lam : Pt) (qep q : ℕ) :
    (v1SessionRedsPaper ℓ C K idA idB Dh encPt encT decT lam qep q).simFig8 =
      (v1SessionReds ℓ C K idA idB Dh encPt encT decT lam qep q).simFig8 := rfl
@[simp] theorem v1SessionRedsPaper_simDeliverForge (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : CKA.DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey →
    Option Pt) (lam : Pt) (qep q : ℕ) :
    (v1SessionRedsPaper ℓ C K idA idB Dh encPt encT decT lam qep q).simDeliverForge =
      (v1SessionReds ℓ C K idA idB Dh encPt encT decT lam qep q).simDeliverForge := rfl
@[simp] theorem v1SessionRedsPaper_epoch0Red (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : CKA.DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey →
    Option Pt) (lam : Pt) (qep q : ℕ) :
    (v1SessionRedsPaper ℓ C K idA idB Dh encPt encT decT lam qep q).epoch0Red =
      (v1SessionReds ℓ C K idA idB Dh encPt encT decT lam qep q).epoch0Red := rfl
@[simp] theorem v1SessionRedsPaper_uniformStartRed (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : CKA.DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey →
    Option Pt) (lam : Pt) (qep q : ℕ) :
    (v1SessionRedsPaper ℓ C K idA idB Dh encPt encT decT lam qep q).uniformStartRed =
      (v1SessionReds ℓ C K idA idB Dh encPt encT decT lam qep q).uniformStartRed := rfl

theorem v1SessionRedsPaper_challSimDF_eval (ℓ : ℕ) (hℓ : ℓ < 10 ^ 6) (C : Crypto) (K : MlKem)
    (idA idB : IdentityKey) (Dh : CKA.DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt →
      PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ)
    (B_adv : DeliverForge.AdversaryDF (LibsignalSim.Fig8St Pt) (LibsignalMsgPublicPart ×
      Plain ℓ) (BitVec 256) (LibsignalSim.Fig8C Pt))
    (hqB : DeliverForge.MakesAtMostQueriesDF B_adv q) :
    (v1SessionRedsPaper ℓ C K idA idB Dh encPt encT decT lam qep q).challSimDF.eval (fun _ => B_adv) () =
      DeliverForge.challSimDF'Paper (2 + 1) (qep + 1) B_adv :=
  Computational.Proofs.SessionCostedFig8.DFFsAtomicBSwapPaper.compileSmDFAtomic_challSimDF'PaperProg_eval Dh
    encPt C ℓ hℓ encT (idsOf idA idB) lam (qep + 1) q B_adv hqB

theorem v1SessionRedsPaper_B_cka_advantage_df (ℓ : ℕ) (hℓ : ℓ < 10 ^ 6) (Z : Crypto) (K : MlKem)
    (idA idB : IdentityKey) (Dh : CKA.DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt →
      PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (qep q tStar : ℕ) (tL : Option ℕ) (t : ℕ)
    (dfAdv : DeliverForge.AdversaryDF (LibsignalSim.Fig8St Pt) (LibsignalMsgPublicPart ×
      Plain ℓ) (BitVec 256) (LibsignalSim.Fig8C Pt))
    (hq_df : DeliverForge.MakesAtMostQueriesDF dfAdv q) (hsh_df : SendMsgsOkDF (fun m : LibsignalMsgPublicPart ×
      Plain ℓ => atomicShortPubB m.1) dfAdv) :
    let P := paramsV1 Z K idA idB
    let challAdvDF := DeliverForge.challSimDF'Paper (2 + 1) (qep + 1) dfAdv
    CKA.advantage (dhScheme Dh) 1 tStar
      (((v1SessionRedsPaper ℓ Z K idA idB Dh encPt encT decT lam qep q).B_cka tL t).eval (fun _ => challAdvDF) ()) =
    CKA.advantage (dhScheme Dh) 1 tStar
      (Proofs.Refinement.redCKAHiddenSaltPaperDF P ℓ Dh encPt encT (idsOf idA idB) lam qep tL t dfAdv) :=
  Computational.Proofs.SessionCostedFig8.DFFsAtomicBSwapPaper.compileCkaDFAtomic_casePaper_advantage Dh encPt
    Z ℓ hℓ encT (idsOf idA idB) lam 1 tStar (qep + 1) q tL t
    (DeliverForge.challSimDF'Paper (2 + 1) (qep + 1) dfAdv) (challSimDF'Paper_queries (2 + 1) (qep +
      1) dfAdv hq_df) (challSimDF'Paper_sendOk (2 + 1) (qep + 1) _ dfAdv hsh_df)

theorem v1SessionRedsPaper_B_prng_advantage_df (ℓ : ℕ) (hℓ : ℓ < 10 ^ 6) (Z : Crypto) (K : MlKem)
    (idA idB : IdentityKey) (Dh : CKA.DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt →
      PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (t : ℕ)
    (dfAdv : DeliverForge.AdversaryDF (LibsignalSim.Fig8St Pt) (LibsignalMsgPublicPart ×
      Plain ℓ) (BitVec 256) (LibsignalSim.Fig8C Pt))
    (hq_df : DeliverForge.MakesAtMostQueriesDF dfAdv q) (hsh_df : SendMsgsOkDF (fun m : LibsignalMsgPublicPart ×
      Plain ℓ => atomicShortPubB m.1) dfAdv) :
    let P := paramsV1 Z K idA idB
    let challAdvDF := DeliverForge.challSimDF'Paper (2 + 1) (qep + 1) dfAdv
    PRFPRNG.advantage (rootPRNG Z.F encPt)
      (((v1SessionRedsPaper ℓ Z K idA idB Dh encPt encT decT lam qep q).B_prng tL t).eval (fun _ => challAdvDF) ()) =
    PRFPRNG.advantage (rootPRNG Z.F encPt)
      (Proofs.Refinement.redPRNGHiddenSaltPaperDF P ℓ Dh encPt encT (idsOf idA idB) lam qep tL t dfAdv) :=
  Computational.Proofs.SessionCostedFig8.DFFsAtomicBSwapPaper.compilePrngDFAtomic_casePaper_advantage Dh encPt
    Z ℓ hℓ encT (idsOf idA idB) lam (qep + 1) q tL t
    (DeliverForge.challSimDF'Paper (2 + 1) (qep + 1) dfAdv) (challSimDF'Paper_queries (2 + 1) (qep +
      1) dfAdv hq_df) (challSimDF'Paper_sendOk (2 + 1) (qep + 1) _ dfAdv hsh_df)

section SimDeliverForgeGuarded

set_option linter.unusedSectionVars false

open _root_.CryptoGames.GuardedSafe
open _root_.CryptoGames.LibsignalSM.Proofs.SessionShort.SimAndSM
  (SimShortInv simShortInv_initSim smRespShort smRecvLong SimSafeS guardedSafeS_simSend inTransit_mem_and_ct
    mem_accept_trans)

private abbrev dfResp (Pt : Type) (ℓ : ℕ) :=
    smDFRespShort (St := LibsignalSim.Fig8St Pt) (Msg := LibsignalMsgPublicPart × Plain ℓ) (Coins :=
    BitVec 256) (T := Pt)
private abbrev dfRecv (Pt : Type) (ℓ : ℕ) :=
    smDFRecvLong (St := LibsignalSim.Fig8St Pt) (Msg := LibsignalMsgPublicPart × Plain ℓ) (Coins :=
    BitVec 256) (T := Pt)
private abbrev smResp (Pt : Type) (ℓ : ℕ) :=
    smRespShort (St := LibsignalSim.Fig8St Pt) (Msg := LibsignalMsgPublicPart × Plain ℓ) (Coins := BitVec 256) (T := Pt)
private abbrev smRecv (Pt : Type) (ℓ : ℕ) :=
    smRecvLong (St := LibsignalSim.Fig8St Pt) (Msg := LibsignalMsgPublicPart × Plain ℓ) (Coins := BitVec 256) (T := Pt)

private theorem guardedSafePost_fig8ToDFImpl_step {ℓ : ℕ} (t : (QueryBounds.FSpec Pt ℓ).Domain)
    (ht : ¬ smRecv Pt ℓ t) (sent : List (LibsignalSim.Fig8C Pt)) :
    GuardedSafePost (dfResp Pt ℓ) (dfRecv Pt ℓ) (fun r =>
      smResp Pt ℓ t r.1) ((Proofs.Refinement.fig8ToDFImpl Pt ℓ t).run sent) := by
  have hq := GuardedSafePost.query (RespOk := dfResp Pt ℓ) (Q := dfRecv Pt ℓ) (t :=
    toDFDom t) (by rcases t with _ | _ <;> [exact not_false; exact ht])
  rcases t with (n | ((((⟨R, m, r⟩ | ⟨R, m₀, m₁, r⟩) | ⟨R, c⟩) | ⟨R, c⟩) | R))
  · exact hq.bind fun _ _ => GuardedSafePost.pure trivial
  · unfold Proofs.Refinement.fig8ToDFImpl DeliverForge.transmitQueryDF
    rw [StateT.run_bind]
    have hlift : GuardedSafePost (dfResp Pt ℓ) (dfRecv Pt ℓ) (fun p : Option (LibsignalSim.Fig8C Pt) ×
      List (LibsignalSim.Fig8C Pt) => smResp Pt ℓ (.inr (.inl (.inl (.inl (.inl (R, m, r)))))) p.1)
        ((StateT.lift (query (spec := DFSpec Pt ℓ) (toDFDom (.inr (.inl (.inl (.inl (.inl (R, m,
          r)))))))) : Proofs.Refinement.DeliverForgeM Pt ℓ _).run sent) :=
      hq.bind fun _ ha => GuardedSafePost.pure ha
    exact hlift.bind fun ⟨res, _⟩ hres => by
      cases res <;> (simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]; exact GuardedSafePost.pure hres)
  · unfold Proofs.Refinement.fig8ToDFImpl DeliverForge.challQueryDF
    rw [StateT.run_bind]
    have hlift : GuardedSafePost (dfResp Pt ℓ) (dfRecv Pt ℓ) (fun p : Option (LibsignalSim.Fig8C Pt) ×
      List (LibsignalSim.Fig8C Pt) => smResp Pt ℓ (.inr (.inl (.inl (.inl (.inr (R, m₀, m₁, r)))))) p.1)
        ((StateT.lift (query (spec := DFSpec Pt ℓ) (toDFDom (.inr (.inl (.inl (.inl (.inr (R, m₀, m₁,
          r)))))))) : Proofs.Refinement.DeliverForgeM Pt ℓ _).run sent) :=
      hq.bind fun _ ha => GuardedSafePost.pure ha
    exact hlift.bind fun ⟨res, _⟩ hres => by
      cases res <;> (simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]; exact GuardedSafePost.pure hres)
  · exact hq.bind fun _ _ => GuardedSafePost.pure trivial
  · exact hq.bind fun _ _ => GuardedSafePost.pure trivial
  · exact hq.bind fun _ _ => GuardedSafePost.pure trivial

private theorem guardedSafePost_deliverForgeHook_lift {ℓ : ℕ} {α : Type} {P : α → Prop}
    {x : LibsignalSim.Fig8Comp Pt ℓ α}
    (hx : GuardedSafePost (smResp Pt ℓ) (smRecv Pt ℓ) P x) (sent : List (LibsignalSim.Fig8C Pt)) :
    GuardedSafePost (dfResp Pt ℓ) (dfRecv Pt ℓ) (fun r =>
      P r.1) (((Proofs.Refinement.deliverForgeHook Pt ℓ).lift x).run sent) := by
  dsimp only [Proofs.Refinement.deliverForgeHook]
  induction hx generalizing sent with
  | pure h =>
    simp only [simulateQ_pure, StateT.run_pure]
    exact GuardedSafePost.pure (P := fun r : α × List (LibsignalSim.Fig8C Pt) => P r.1) h
  | @query_bind t mx hQt _ ih =>
    rw [simulateQ_query_bind, StateT.run_bind]
    have hlift : GuardedSafePost (dfResp Pt ℓ) (dfRecv Pt ℓ) (fun r : (QueryBounds.FSpec Pt ℓ).Range t ×
      List (LibsignalSim.Fig8C Pt) => smResp Pt ℓ t r.1)
        ((liftM (Proofs.Refinement.fig8ToDFImpl Pt ℓ t) : Proofs.Refinement.DeliverForgeM Pt ℓ _).run sent) := by
      simpa [OracleComp.liftM_run_StateT, MonadLift.monadLift] using guardedSafePost_fig8ToDFImpl_step t hQt sent
    exact hlift.bind fun pu hpu => ih pu.1 hpu pu.2

private abbrev DFSafePost (PQ Pt : Type) (ℓ : ℕ) {α : Type}
    (oa : DeliverForge.AdversaryCompDF (LibsignalSim.Fig8St Pt) (LibsignalMsgPublicPart ×
      Plain ℓ) (BitVec 256) (LibsignalSim.Fig8C Pt)
      (α × (LibsignalSimC.LibsignalToModularSchemeSimState PQ Pt ℓ × List (LibsignalSim.Fig8C Pt)))) : Prop :=
  GuardedSafePost (dfResp Pt ℓ) (dfRecv Pt ℓ) (fun r => True ∧ SimShortInv r.2.1.base) oa

private def dfSafeC (PQ Pt : Type) (ℓ : ℕ) {α : Type}
    (x : StateT (LibsignalSimC.LibsignalToModularSchemeSimState PQ Pt ℓ)
      (Proofs.Refinement.DeliverForgeM Pt ℓ) α) : Prop :=
  ∀ (sC : LibsignalSimC.LibsignalToModularSchemeSimState PQ Pt ℓ) (sent : List (LibsignalSim.Fig8C Pt)),
    SimShortInv sC.base →
      GuardedSafePost (dfResp Pt ℓ) (dfRecv Pt ℓ) (fun p => SimShortInv p.1.2.base) ((x.run sC).run sent)

private theorem dfSafePost_runDFM {PQ : Type} {ℓ : ℕ} {α : Type}
    {x : StateT (LibsignalSimC.LibsignalToModularSchemeSimState PQ Pt ℓ) (Proofs.Refinement.DeliverForgeM Pt ℓ) α}
    (hx : dfSafeC PQ Pt ℓ x) (sC : LibsignalSimC.LibsignalToModularSchemeSimState PQ Pt ℓ)
      (ex : List (LibsignalSim.Fig8C Pt)) (hs : SimShortInv sC.base) :
    DFSafePost PQ Pt ℓ (LibsignalSim.runDFM x sC ex) := (hx sC ex hs).bind fun _ hp => GuardedSafePost.pure ⟨trivial,
      hp⟩

private theorem dfSafeC_pure {PQ : Type} {ℓ : ℕ} {α : Type} (a : α) : dfSafeC PQ Pt ℓ (pure a) := fun _ _ hs => by
  simp only [StateT.run_pure]
  exact GuardedSafePost.pure hs

private theorem dfSafeC_bind {PQ : Type} {ℓ : ℕ} {α β : Type} {x : StateT _ _ α} {f : α → StateT _ _ β}
    (hx : dfSafeC PQ Pt ℓ x) (hf : ∀ a, dfSafeC PQ Pt ℓ (f a)) : dfSafeC PQ Pt ℓ (x >>= f) := fun sC sent hs => by
  rw [StateT.run_bind, StateT.run_bind]
  exact (hx sC sent hs).bind fun p hp => hf p.1.1 p.1.2 p.2 hp

private theorem dfSafeC_get_bind {PQ : Type} {ℓ : ℕ} {α : Type} {f : _ → StateT _ _ α}
    (hf : ∀ sC, SimShortInv sC.base → dfSafeC PQ Pt ℓ (f sC)) : dfSafeC PQ Pt ℓ (get >>= f) := fun sC sent hs => by
  rw [StateT.run_bind, StateT.run_get, pure_bind]
  exact hf sC hs sC sent hs

private theorem dfSafeC_set {PQ : Type} {ℓ : ℕ} (sC' : LibsignalSimC.LibsignalToModularSchemeSimState PQ Pt ℓ)
    (h : SimShortInv sC'.base) :
    dfSafeC PQ Pt ℓ (set sC') := fun _ _ _ => by
      simp only [StateT.run_set, StateT.run_pure]
      exact GuardedSafePost.pure h

private theorem dfSafeC_guardC {PQ : Type} {ℓ : ℕ} {α : Type} {x : StateT _ _ (Option α)} (hx : dfSafeC PQ Pt ℓ x) :
    dfSafeC PQ Pt ℓ (LibsignalSimC.guardC x) := by
  unfold LibsignalSimC.guardC
  refine dfSafeC_get_bind fun _ _ => ?_; split <;> [exact dfSafeC_pure none; exact hx]

private theorem dfSafeC_simSendC {PQ PQC : Type} [Inhabited PQ] [SampleableType PQC] (P : Params PQ PQC) {ℓ : ℕ}
    (qep : ℕ)
    (fig : SMScheme (BitVec 256 × BitVec 256) (LibsignalSim.Fig8St Pt) (LibsignalMsgPublicPart ×
      Plain ℓ) (BitVec 256) (LibsignalSim.Fig8C Pt))
    (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (r : Option PQC) :
    dfSafeC PQ Pt ℓ (LibsignalSimC.simSendC P qep fig (Proofs.Refinement.deliverForgeHook Pt ℓ) Q m₀ chal r) := by
  unfold LibsignalSimC.simSendC
  refine dfSafeC_bind (fun sC sent hs => by
    show GuardedSafePost _ _ _ (((Proofs.Refinement.deliverForgeHook Pt ℓ).lift ((LibsignalSim.simSend P qep Q m₀ chal r).run sC.base) >>= fun p => pure (p.1, { sC with base := p.2 })).run sent)
    rw [StateT.run_bind]
    exact (guardedSafePost_deliverForgeHook_lift (guardedSafeS_simSend P qep Q m₀ chal r sC.base hs) sent).bind fun _ hp => by
      simp only [StateT.run_pure]; exact GuardedSafePost.pure hp) fun res => ?_
  cases res with
  | none => exact dfSafeC_pure none
  | some w => exact dfSafeC_get_bind fun _ hsC => dfSafeC_bind (dfSafeC_set _ hsC) fun _ => dfSafeC_pure (some w)

private theorem dfSafeC_simCorrC {PQ PQC : Type} (P : Params PQ PQC) {ℓ : ℕ} (Dh : DHFun (BitVec 256) Pt) (encT : Pt →
    PublicKey) (Q : Party) :
    dfSafeC PQ Pt ℓ (LibsignalSimC.simCorrC P encT (Proofs.Refinement.deliverForgeHook Pt ℓ) Dh Q) := by
  unfold LibsignalSimC.simCorrC
  refine dfSafeC_get_bind fun sC hsC => ?_; dsimp only; split; · exact dfSafeC_pure none
  refine dfSafeC_bind (fun sC₁ sent hs₁ => by
    show GuardedSafePost _ _ _ (((Proofs.Refinement.deliverForgeHook Pt ℓ).lift (SM.corrQuery Q) >>= fun a => pure (a, sC₁)).run sent)
    rw [StateT.run_bind]
    have hq : GuardedSafePost (smResp Pt ℓ) (smRecv Pt ℓ) (fun _ => True) (SM.corrQuery Q) := GuardedSafePost.query (spec := QueryBounds.FSpec Pt ℓ) (RespOk := smResp Pt ℓ) (Q := smRecv Pt ℓ) (t := Sum.inr (Sum.inr Q)) not_false
    exact (guardedSafePost_deliverForgeHook_lift hq sent).bind fun _ _ => by simp only [StateT.run_pure]; exact GuardedSafePost.pure hs₁) fun res => ?_
  cases res with
  | none => exact dfSafeC_pure none
  | some _ => exact dfSafeC_bind (dfSafeC_set _ ⟨hsC.1, hsC.2⟩) fun _ => dfSafeC_pure _

private theorem simShortInv_onAcceptPure {PQ : Type} {ℓ : ℕ} (qep : ℕ) (Q : Party) (w : Bytes) (isDel : Bool)
    (t i : ℕ) (m : Plain ℓ) (ci? : Option ℕ) (T : PublicKey) (pq' : PQ)
    (s : LibsignalSim.SimState PQ Pt ℓ) (hs : SimShortInv s) : SimShortInv
      (LibsignalSim.onAcceptPure qep Q w isDel t i m ci? T pq' s).2 := by
  unfold LibsignalSim.onAcceptPure
  dsimp only
  split_ifs
  · rcases s.mir.inTransit Q.other w with _
      | r <;> [exact hs; exact ⟨fun rec hrec => hs.1 rec (mem_accept_trans hrec), hs.2⟩]
  · exact hs
  · exact ⟨fun rec hrec => hs.1 rec (mem_accept_trans hrec), hs.2⟩
  · exact ⟨hs.1, hs.2⟩

private theorem guardedSafePost_onProbe {PQC : Type} [SampleableType PQC] {ℓ : ℕ} (Q : Party)
    (c' : LibsignalSim.Fig8C Pt) (hc' : c'.2.2.1.1.length < 2 ^ 32) (ex : List (LibsignalSim.Fig8C Pt)) :
    GuardedSafePost (dfResp Pt ℓ) (dfRecv Pt ℓ) (fun _ => True) ((LibsignalSim.deliverForgeSemHook (PQC :=
      PQC) (Pt := Pt) (ℓ := ℓ)).onProbe Q c' ex) := by
  unfold LibsignalSim.deliverForgeSemHook
  dsimp only
  rcases ex.find? (fun c => Proofs.Refinement.sameWireFig8 c c') with _ | c
  · exact GuardedSafePost.pure trivial
  exact (GuardedSafePost.query (spec := DFSpec Pt ℓ) (RespOk := dfResp Pt ℓ) (Q := dfRecv Pt ℓ) (t :=
    Sum.inr (Sum.inr (Q, c, c'))) (fun h => h hc')).bind fun _ _ => GuardedSafePost.pure trivial

private theorem dfSafePost_semFwdAnswerHook {PQ PQC : Type} [Inhabited PQ] [SampleableType PQC] {ℓ : ℕ}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt) (qep : ℕ)
    (sC : LibsignalSimC.LibsignalToModularSchemeSimState PQ Pt ℓ) (ex : List (LibsignalSim.Fig8C Pt))
      (hs : SimShortInv sC.base) (Q : Party) (w : Bytes) (isDel : Bool) (ci? : Option ℕ) (Tpk : PublicKey) (pq' : PQ)
    (c' : LibsignalSim.Fig8C Pt) (hc' : c'.2.2.1.1.length < 2 ^ 32) :
    DFSafePost PQ Pt ℓ
      (LibsignalSim.semFwdAnswerHook P Dh encPt encT lam LibsignalSim.deliverForgeSemHook qep sC ex Q w isDel
      ci? Tpk pq' c') := by
  unfold LibsignalSim.semFwdAnswerHook LibsignalSim.deliverForgeSemHook
  dsimp only
  refine GuardedSafePost.bind (P := fun _ => True) ?_ fun ⟨res, _⟩ _ =>
    GuardedSafePost.pure ⟨trivial, by unfold LibsignalSim.onAnswerPure; rcases res with _ | (_ | ⟨t, i, _⟩) <;> [exact hs; exact hs; exact simShortInv_onAcceptPure qep Q w isDel t i _ ci? Tpk pq' sC.base hs]⟩
  split_ifs
  · exact (GuardedSafePost.query (spec := DFSpec Pt ℓ) (RespOk := dfResp Pt ℓ) (Q := dfRecv Pt ℓ) (t :=
      Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Q,
      c')))))) (fun h => h hc')).bind fun _ _ => GuardedSafePost.pure trivial
  · exact (GuardedSafePost.query (spec := DFSpec Pt ℓ) (RespOk := dfResp Pt ℓ) (Q := dfRecv Pt ℓ) (t :=
      Sum.inr (Sum.inl (Sum.inl (Sum.inr (Q, c'))))) (fun h => h hc')).bind fun _ _ => GuardedSafePost.pure trivial

private theorem dfSafePost_semFwdHook {PQ PQC : Type} [Inhabited PQ] [SampleableType PQC] {ℓ : ℕ}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt) (qep B : ℕ)
    (sC : LibsignalSimC.LibsignalToModularSchemeSimState PQ Pt ℓ) (ex : List (LibsignalSim.Fig8C Pt))
      (hs : SimShortInv sC.base) (Q : Party) (w : Bytes) (isDel : Bool) (ci? : Option ℕ) (Tpk : PublicKey) (pq' : PQ)
    (honestC : Option (LibsignalSim.Fig8C Pt)) (hhon : ∀ c,
      honestC = some c → c.2.2.1.1.length < 2 ^ 32) (c' : LibsignalSim.Fig8C Pt) (hc' : c'.2.2.1.1.length < 2 ^ 32) :
    DFSafePost PQ Pt ℓ
      (LibsignalSim.semFwdHook P Dh encPt encT lam LibsignalSim.deliverForgeSemHook qep B sC ex Q w isDel ci?
      Tpk pq' honestC c') := by
  unfold LibsignalSim.semFwdHook
  rcases honestC with _ | c
  · exact dfSafePost_semFwdAnswerHook P Dh encPt encT lam qep sC ex hs Q w isDel ci? Tpk pq' c' hc'
  dsimp only
  split_ifs
  swap
  exact dfSafePost_semFwdAnswerHook P Dh encPt encT lam qep sC ex hs Q w isDel ci? Tpk pq' c' hc'
  rcases LibsignalSim.evalCKClamp P Dh encPt encT lam B sC Q w c c' with _ | r
  · exact (guardedSafePost_onProbe (PQC := PQC) Q c' hc' ex).bind fun _ _ => GuardedSafePost.pure ⟨trivial, hs⟩
  · unfold LibsignalSim.semResyncHook LibsignalSim.deliverForgeSemHook
    rcases r with _ | ⟨t, i, _, m'⟩
    · exact GuardedSafePost.pure ⟨trivial, hs⟩
    dsimp only
    exact GuardedSafePost.bind (P := fun _ => True)
      ((GuardedSafePost.query (spec := DFSpec Pt ℓ) (RespOk := dfResp Pt ℓ) (Q := dfRecv Pt ℓ) (t :=
        Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Q,
        c)))))) (fun h => h (hhon c rfl))).bind fun _ _ => GuardedSafePost.pure trivial)
      fun ⟨res, _⟩ _ => by
        rcases res with _
          | (_ | _) <;>
          [exact GuardedSafePost.pure ⟨trivial, hs⟩; exact GuardedSafePost.pure ⟨trivial, hs⟩; exact GuardedSafePost.pure ⟨trivial, simShortInv_onAcceptPure qep Q w true t i m' ci? Tpk pq' sC.base hs⟩]

private theorem dfSafePost_semRecvHook {PQ PQC : Type} [Inhabited PQ] [SampleableType PQC] {ℓ : ℕ}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (qep B : ℕ)
    (sC : LibsignalSimC.LibsignalToModularSchemeSimState PQ Pt ℓ) (ex : List (LibsignalSim.Fig8C Pt))
      (hs : SimShortInv sC.base) (Q : Party) (w : Bytes) (isDel : Bool) :
    DFSafePost PQ Pt ℓ
      (LibsignalSim.semRecvHook P Dh encPt encT decT lam LibsignalSim.deliverForgeSemHook qep B sC ex Q w isDel) := by
  unfold LibsignalSim.semRecvHook
  dsimp only []
  cases href : (sC.base.stopped || sC.base.mir.win || (isDel && (sC.base.mir.inTransit Q.other w).isNone) ||
    (!isDel && ((sC.base.mir.inTransit Q.other w).isSome || !(sC.base.mir.safeInj 3) || !(ratchetKeyAdmissible
    P.codec decT encT w))))
  swap
  · simp only [↓reduceIte]
    exact GuardedSafePost.pure ⟨trivial, hs⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  rcases hp : LibsignalSim.simParseRecvC P decT (2 ^ 32) (partyEnc Q) (sC.base.pq Q) w with _ | ⟨pq', i, pk, T?, lct⟩
  · exact GuardedSafePost.pure ⟨trivial, hs⟩
  have hwlen : w.length < 2 ^ 32 := by
    cases isDel with
    | true =>
      rcases htr : sC.base.mir.inTransit Q.other w with _
        | rec' <;> [simp [htr] at href; (obtain ⟨hmem, rfl⟩ := inTransit_mem_and_ct htr; exact hs.1 rec' hmem)]
    | false =>
      by_cases hw9 : w.length < 9
      · omega
      have hadm : ratchetKeyAdmissible P.codec decT encT w = true := by
        revert href
        cases ratchetKeyAdmissible P.codec decT encT w <;> simp
      unfold ratchetKeyAdmissible at hadm
      simp only [hw9, ↓reduceIte] at hadm
      have hp0 := hp
      unfold LibsignalSim.simParseRecvC at hp0
      split_ifs at hp0
      dsimp only [] at hp0
      cases hparse : (signalWireCodec P.codec).parse (w.take (w.length - 8)) with
      | none =>
        rw [hparse] at hp0
        cases hp0
      | some _ =>
        simp only [hparse, Bool.and_eq_true, decide_eq_true_eq] at hadm
        exact hadm.1
  have hlct : lct.2.1.1.length < 2 ^ 32 := by
    have hser : lct.2.1.1 = w.take (w.length - 8) := by
      unfold LibsignalSim.simParseRecvC at hp
      split_ifs at hp
      dsimp only [] at hp
      rcases hparse : (signalWireCodec P.codec).parse (w.take (w.length - 8)) with _ | ⟨h, _⟩
      · rw [hparse] at hp
        cases hp
      rw [hparse] at hp
      dsimp only [] at hp
      split_ifs at hp
      rcases hspqr : P.spqr.recv (sC.base.pq Q) h.pqRatchet with _ | ⟨_, _⟩
      · rw [hspqr] at hp
        cases hp
      rw [hspqr] at hp
      simp only [Option.some.injEq, Prod.mk.injEq] at hp
      exact congrArg (fun x : ℕ × LibsignalCiphertextWithSalt32 => x.2.1.1) hp.2.2.2.2.symm
    rw [hser, List.length_take]
    omega
  have hhon : ∀ c : LibsignalSim.Fig8C Pt, (sC.base.honest.find? fun (wc : Bytes × LibsignalSim.Fig8C Pt) =>
    wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map Prod.snd = some c → c.2.2.1.1.length < 2 ^ 32 :=
    fun c hc_eq => by
    rcases Option.mem_map.mp hc_eq with ⟨wc, hfind, rfl⟩
    exact hs.2 wc (List.mem_of_find?_eq_some hfind)
  have hmkC : ∀ (t : ℕ) (To : Option Pt),
    (match (sC.base.honest.find? fun (wc : Bytes × LibsignalSim.Fig8C Pt) => wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map Prod.snd with | some c => if c.2.2.2 = lct.2.2 then c else ((t, To), lct) | none => ((t, To), lct)).2.2.1.1.length < 2 ^ 32 := fun t To => by
    cases hfind : sC.base.honest.find? (fun (wc : Bytes × LibsignalSim.Fig8C Pt) => wc.1 ==
      w && Party.senderOf wc.2.1.1 == Q.other) with
    | none => exact hlct
    | some wc =>
      simp only [Option.map_some]
      split <;> [exact hs.2 wc (List.mem_of_find?_eq_some hfind); exact hlct]
  rcases hidx : (sC.base.chains Q).findIdx? (fun g => g.key == some pk) with _ | ci <;> simp only [hidx]
  · set sAmb : LibsignalSimC.LibsignalToModularSchemeSimState PQ Pt ℓ :=
      { sC with base := if inReceiveOnlyEpoch sC.base.mir Q || (Q == Party.A && (sC.base.chains Q).any (·.key.isNone)) then { sC.base with amb := sC.base.amb + 1 } else sC.base }
    have hsAmb : SimShortInv sAmb.base := by
      dsimp only [sAmb]
      split_ifs <;> exact ⟨hs.1, hs.2⟩
    split
    · exact GuardedSafePost.pure ⟨trivial, hs⟩
    split
    · exact GuardedSafePost.pure ⟨trivial, hs⟩
    split
    · exact GuardedSafePost.pure ⟨trivial, hsAmb⟩
    rcases T? with _ | T
    · exact GuardedSafePost.pure ⟨trivial, hsAmb⟩
    dsimp only
    split
    · unfold LibsignalSim.semFwdEvictHook
      split
      · exact (guardedSafePost_onProbe (PQC := PQC) Q ((sC.base.mir.epoch Q + 1, some T),
          lct) hlct ex).bind fun _ _ => GuardedSafePost.pure ⟨trivial, hsAmb⟩
      · exact dfSafePost_semFwdAnswerHook P Dh encPt encT lam qep sAmb ex hsAmb Q w isDel none pk pq'
          ((sC.base.mir.epoch Q + 1, some T), lct) hlct
    · exact dfSafePost_semFwdHook P Dh encPt encT lam qep B sAmb ex hsAmb Q w isDel none pk pq' _ hhon _ (hmkC _ _)
  · split
    · exact GuardedSafePost.pure ⟨trivial, hs⟩
    · exact dfSafePost_semFwdHook P Dh encPt encT lam qep B sC ex hs Q w isDel (some ci) pk pq' _ hhon _ (hmkC _ _)

theorem simDeliverForgeClamp_guardedSMDFShort {PQ PQC : Type} [Inhabited PQ] [SampleableType PQC]
    (P : Params PQ PQC) {ℓ : ℕ}
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey →
      Option Pt) (lam : Pt) (qep B : ℕ)
    (A : SM.Adversary (GhostState PQ) (CBC.Plain ℓ) PQC Bytes) :
    GuardedSMDFShort (LibsignalSim.simDeliverForgeClamp P Dh encPt encT decT lam qep B A) := by
  unfold GuardedSMDFShort LibsignalSim.simDeliverForgeClamp
  refine (GuardedSafePost.liftComp_unif hQu_smDFRecvLong ($ᵗ BitVec 256)).bind fun pqrKey _ => ?_
  rw [StateT.run'_eq]
  have hsim : GuardedSafePost (dfResp Pt ℓ) (dfRecv Pt ℓ) (fun r => SimShortInv r.2.1.base)
      ((simulateQ (LibsignalSim.simDeliverForgeOracle P Dh encPt encT decT lam qep B) A).run (LibsignalSimC.initSimC
        (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey), [])) := by
    refine GuardedSafePost.simulateQ_run (I := fun p : LibsignalSimC.LibsignalToModularSchemeSimState PQ Pt ℓ ×
      List (LibsignalSim.Fig8C Pt) =>
      SimShortInv p.1.base) (GuardedSafePost.true_of_false A) ?_ (simShortInv_initSim _ _)
    rintro (n | ((((⟨Q, m, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)) _ ⟨sC, ex⟩ hs
    · exact (GuardedSafePost.query (hQu_smDFRecvLong n)).bind fun _ _ => GuardedSafePost.pure ⟨trivial, hs⟩
    · change DFSafePost PQ Pt ℓ
        (LibsignalSim.semSendHook P Dh encPt encT lam LibsignalSim.deliverForgeSemHook qep sC ex Q m none r)
      rw [LibsignalSim.semSendHook_deliverForge_eq]
      exact dfSafePost_runDFM (dfSafeC_guardC (dfSafeC_simSendC P qep _ Q m none r)) sC ex hs
    · change DFSafePost PQ Pt ℓ
        (LibsignalSim.semSendHook P Dh encPt encT lam LibsignalSim.deliverForgeSemHook qep sC ex Q m₀ (some m₁) r)
      rw [LibsignalSim.semSendHook_deliverForge_eq]
      exact dfSafePost_runDFM (dfSafeC_guardC (dfSafeC_simSendC P qep _ Q m₀ (some m₁) r)) sC ex hs
    · change DFSafePost PQ Pt ℓ
        (LibsignalSim.semRecvHook P Dh encPt encT decT lam LibsignalSim.deliverForgeSemHook qep B sC ex Q w true >>=
        fun ⟨rr, sC₁,
        ex₁⟩ => (LibsignalSim.deliverForgeSemHook (PQC := PQC)).onDeliverPost Q none rr ex₁ >>= fun ex₂ => pure (rr,
        (sC₁, ex₂)))
      exact (dfSafePost_semRecvHook P Dh encPt encT decT lam qep B sC ex hs Q w true).bind fun ⟨_, _, _⟩ ⟨_, hs₁⟩ => by
        dsimp only [LibsignalSim.deliverForgeSemHook]
        rw [pure_bind]
        exact GuardedSafePost.pure ⟨trivial, hs₁⟩
    · exact dfSafePost_semRecvHook P Dh encPt encT decT lam qep B sC ex hs Q w false
    · change DFSafePost PQ Pt ℓ (LibsignalSim.semCorrHook P Dh encT LibsignalSim.deliverForgeSemHook sC ex Q)
      rw [LibsignalSim.semCorrHook_deliverForge_eq]
      exact dfSafePost_runDFM (dfSafeC_guardC (dfSafeC_simCorrC P Dh encT Q)) sC ex hs
  exact hsim.map (R := fun _ => True) Prod.fst fun _ _ => trivial

end SimDeliverForgeGuarded

/-- Single-win 3-family Stage-2 `DeliverForge` advantage sum (`B1` + `B2` + `(tL, par)` buckets),
which replaces the pre-`[B7]` per-cell `forgeGuessedAdvantageCellPaper` cut point between
`firstNESimImpl'` / `firstNEHalted'` and `HiddenSaltLazyFirstNEReds`. -/
@[expose] noncomputable def forgeStage2CellBucketSumPaper
    {Key St Msg Coins : Type} {T E : Type} [DecidableEq Msg] [DecidableEq T] [DecidableEq E] [SampleableType Key]
      [SampleableType Coins]
    (sm : SMScheme Key St Msg Coins (Header T × E)) (qep : ℕ) (sameHdr : (Header T × E) → (Header T × E) → Bool)
    (B : DeliverForge.AdversaryDF St Msg Coins (Header T × E)) : ℝ≥0∞ :=
  (∑ t ∈ Finset.Ico 2 ((qep + 1) + 2),
    DeliverForge.forgeGuessedAdvantageShiftedDir2Paper sm (qep + 1) sameHdr (t - 1) t B) +
  (∑ t ∈ Finset.Ico 3 ((qep + 1) + 2),
    DeliverForge.forgeGuessedAdvantageShiftedPaper sm (2 + 1) (qep + 1) sameHdr (t - 2) t B) +
  (∑ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∑ par ∈ ({false, true} : Finset Bool),
    DeliverForge.forgeBucketAdvantagePaper sm 1 (qep + 1) sameHdr tL par B)

/-- Stage-2 reduction bridge from `forgeStage2CellBucketSumPaper` to any `SessionCostedReductions`
bundle `R` (instantiating `DeliverForge.forgeBucketAdvantagePaper_le_cka_add_branch_true` on each `(tL, par)` bucket). -/
theorem forgeStage2CellBucketSumPaper_le_of_stage2_bounds
    {ℓ : ℕ} (Z : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (hDh : Dh.Commutes)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey →
      Option Pt) (idA idB : IdentityKey) (lam : Pt) (qep q : ℕ)
    (R : SessionCostedReductions Pt ℓ Z K idA idB Dh encPt encT decT lam)
    (challAdvDF : DeliverForge.AdversaryDF (LibsignalSim.Fig8St Pt) (LibsignalMsgPublicPart ×
      Plain ℓ) (BitVec 256) (LibsignalSim.Fig8C Pt))
    (hB1 : ∀ t ∈ Finset.Ico 2 ((qep + 1) + 2), let tL : Option ℕ := some (t - 2)
      DeliverForge.forgeGuessedAdvantageShiftedDir2Paper (lFig8 Dh encPt Z protoSignalCodec ℓ encT
        (idsOf idA idB) 25000 lam) (qep + 1) DeliverForge.sameHdrScheme (t - 1) t challAdvDF ≤
      CKA.advantage (dhScheme Dh) 1 (healEpoch tL) ((R.B_cka tL t).eval (fun _ =>
        challAdvDF) ()) + PRFPRNG.advantage (rootPRNG Z.F encPt) ((R.B_prng tL t).eval (fun _ => challAdvDF) ()) +
      (∑ j ∈ Finset.range q, CryptoVerification.E2E.fsAeadAuthSlotSumBound Z (min (2 * q) (q + 2)) R.fs (fun stage la => (R.B_fs stage la j tL t).eval (fun _ => challAdvDF) ())) + 4 * CryptoVerification.LibsignalSession.macForgeryTerm Z q)
    (hB2 : ∀ t ∈ Finset.Ico 3 ((qep + 1) + 2), let tL : Option ℕ := some (t - 3)
      DeliverForge.forgeGuessedAdvantageShiftedPaper (lFig8 Dh encPt Z protoSignalCodec ℓ encT
        (idsOf idA idB) 25000 lam) (2 + 1) (qep + 1) DeliverForge.sameHdrScheme (t - 2) t challAdvDF ≤
      CKA.advantage (dhScheme Dh) 1 (healEpoch tL) ((R.B_cka tL t).eval (fun _ =>
        challAdvDF) ()) + PRFPRNG.advantage (rootPRNG Z.F encPt) ((R.B_prng tL t).eval (fun _ => challAdvDF) ()) +
      (∑ j ∈ Finset.range q, CryptoVerification.E2E.fsAeadAuthSlotSumBound Z (min (2 * q) (q + 2)) R.fs (fun stage la => (R.B_fs stage la j tL t).eval (fun _ => challAdvDF) ())) + 4 * CryptoVerification.LibsignalSession.macForgeryTerm Z q)
    (hU_cka : ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par : Bool,
      CKA.advantage (dhScheme Dh) 1 (healEpoch tL)
        (DeliverForge.redCKAAuthDFPaperBucket (dhScheme Dh) (rootPRNG Z.F encPt) (lFS Z protoSignalCodec ℓ encT
        (idsOf idA idB) 25000) lam 1 (qep + 1) tL par challAdvDF) ≤
      CKA.advantage (dhScheme Dh) 1 (healEpoch tL) ((R.B_cka_u tL par).eval (fun _ => challAdvDF) ()))
    (hU_ideal : ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par ∈ ({false, true} : Finset Bool),
      𝒟[CKA.branch (dhScheme Dh) 1 (healEpoch tL) true (DeliverForge.redCKAAuthDFPaperBucket (dhScheme Dh)
        (rootPRNG Z.F encPt) (lFS Z protoSignalCodec ℓ encT (idsOf idA idB) 25000) lam 1 (qep +
        1) tL par challAdvDF)] {true} ≤
      (∑ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
        (PRFPRNG.advantage (rootPRNG Z.F encPt) ((R.B_prng_u tL par t).eval (fun _ => challAdvDF) ()) +
        (∑ j ∈ Finset.range q,
          CryptoVerification.E2E.fsAeadAuthSlotSumBound Z (min (2 * q) (q + 2)) R.fs (fun stage la =>
          (R.B_fs_u stage la j tL par t).eval (fun _ => challAdvDF) ())))) +
          4 * CryptoVerification.LibsignalSession.macForgeryTerm Z q) :
    let qR := min (2 * q) (q + 2)
    forgeStage2CellBucketSumPaper
      (lFig8 Dh encPt Z protoSignalCodec ℓ encT (idsOf idA idB) 25000 lam) qep DeliverForge.sameHdrScheme challAdvDF ≤
    (∑ t ∈ Finset.Ico 2 ((qep + 1) + 2), let tL : Option ℕ := some (t - 2)
      (CKA.advantage (dhScheme Dh) 1 (healEpoch tL) ((R.B_cka tL t).eval (fun _ => challAdvDF) ()) + PRFPRNG.advantage (rootPRNG Z.F encPt) ((R.B_prng tL t).eval (fun _ => challAdvDF) ()) +
        (∑ j ∈ Finset.range q, CryptoVerification.E2E.fsAeadAuthSlotSumBound Z qR R.fs (fun stage la => (R.B_fs stage la j tL t).eval (fun _ => challAdvDF) ())) + 4 * CryptoVerification.LibsignalSession.macForgeryTerm Z q)) +
    (∑ t ∈ Finset.Ico 3 ((qep + 1) + 2), let tL : Option ℕ := some (t - 3)
      (CKA.advantage (dhScheme Dh) 1 (healEpoch tL) ((R.B_cka tL t).eval (fun _ => challAdvDF) ()) + PRFPRNG.advantage (rootPRNG Z.F encPt) ((R.B_prng tL t).eval (fun _ => challAdvDF) ()) +
        (∑ j ∈ Finset.range q, CryptoVerification.E2E.fsAeadAuthSlotSumBound Z qR R.fs (fun stage la => (R.B_fs stage la j tL t).eval (fun _ => challAdvDF) ())) + 4 * CryptoVerification.LibsignalSession.macForgeryTerm Z q)) +
    (∑ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∑ par ∈ ({false, true} : Finset Bool),
      (CKA.advantage (dhScheme Dh) 1 (healEpoch tL) ((R.B_cka_u tL par).eval (fun _ => challAdvDF) ()) +
        (∑ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
          (PRFPRNG.advantage (rootPRNG Z.F encPt) ((R.B_prng_u tL par t).eval (fun _ => challAdvDF) ()) +
          (∑ j ∈ Finset.range q,
            CryptoVerification.E2E.fsAeadAuthSlotSumBound Z qR R.fs (fun stage la =>
            (R.B_fs_u stage la j tL par t).eval (fun _ => challAdvDF) ())))) +
            4 * CryptoVerification.LibsignalSession.macForgeryTerm Z q)) := by
  intro qR
  unfold forgeStage2CellBucketSumPaper
  refine add_le_add (add_le_add (Finset.sum_le_sum hB1) (Finset.sum_le_sum hB2)) (Finset.sum_le_sum fun tL htL =>
    Finset.sum_le_sum fun par hpar => ?_)
  have hcka := DeliverForge.forgeBucketAdvantagePaper_le_cka_add_branch_true (dhScheme Dh) (rootPRNG Z.F encPt)
    (lFS Z protoSignalCodec ℓ encT (idsOf idA idB) 25000) lam 1 (qep +
    1) (dhScheme_correct Dh hDh) Nat.one_pos tL par challAdvDF
  refine hcka.trans ?_
  rw [add_assoc]
  exact add_le_add (hU_cka tL htL par) (hU_ideal tL htL par hpar)

end PaperEvalBridges
end CryptoVerification.E2E

namespace CryptoVerification.E2E.Stage2BucketPRNGPackedBridge

open scoped BigOperators ENNReal MeasureTheory
open OracleSpec OracleComp
open ReductionDsl (CostedReduction)
open Computational.Proofs.ReductionDsl.Fig8Atomic (
  dhSchemeFb aeadAtomic atomicShortPubB fsAtomicB fsAtomicB_send_eq fsAtomicB_receive_eq RSReachB)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (prngAdvantage_congr)
open Computational.Proofs.SessionCostedFig8.Bundles (fig8CkaOpsShallow compilePrngDFAtomic)
open Computational.Proofs.SessionCostedFig8.BundlesEval (compilePrngDFAtomic_coinSimEquiv fsAtomicB_receive_rsReach)
open Computational.Proofs.SessionCostedFig8.FsAtomicBSwap (HooksLocalFsAgree vRecv_localFs_eq vSend_localFs_eq)
open CryptoGames (CKAScheme FSAEADScheme PRFPRNG Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun dhScheme)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.PRFPRNG (prngIface)
open CryptoGames.Ratchet (rootPRNG)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart lAead lChainPRG lFS lPubOf)
open CryptoGames.Ratchet.LibsignalSim (Fig8C Fig8St)
open CryptoGames.SM (Config lastLeakGuessAdmissible)
open CryptoGames.SM.Construction (Header PartyState healEpoch mkParties redPRNGAuthDFPaperBucketSplitProg)
open CryptoGames.SM.Construction.DeliverForge
open CryptoGames.SM.Engine (
  Ctx EState Hooks HooksVRInv RSReach SMEngineInv SMVRInv VP abortE coinsE commitE deliverE
  implEDFPaperBucketRaw_inv implEDFPaperBucketRaw_vrInv injectE noDoomPolicy run_liftH_bind
  transmitEBucket_eq_transmitE)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSession.Fig8SchemeBridge (
  DdhRoleOk AllPartiesInv HooksLocalCKAAgree badSendMsg_transmit_false commitE_localCKA_eq
  dhSchemeFb_receive_of_roleOk dhSchemeFb_send_of_roleOk implE_localCKA_eq localPartyInv_mkParties
  vRecv_localCKA_eq)
open CryptoVerification.LibsignalSession.HeadlineV1 (SendMsgsOkDF badSendMsgDF)

local instance {Pt : Type} [Zero Pt] : Inhabited Pt := ⟨0⟩

private lemma hooksPRNGBucketHybridGen_startRecv_mem {KC Γ CCoins T I KR Sig K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [SampleableType CCoins] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K) (fs : FSAEADScheme K SS RS (Header T) M E)
    (Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ)
    (ctx : Ctx Γ T (Option Sig) SS RS M E) (P : Party) (t0 : ℕ) (γ0 : Γ) (σv0 : Option Sig) (tn0 : T)
    (h : PRNGBucketState T Sig K I) (res : _)
    (hmem : res ∈ support
      (((hooksPRNGBucketHybridGen cka prng fs Δbucket qep tL par t).startRecv ctx P t0 γ0 σv0 tn0).run h))
    (γ' : Γ) (σ' : Option Sig) (rs : RS) (hEq : res.1 = some (some (γ', σ', rs))) :
    γ' = (cka.receive γ0 tn0).1 ∧ ∃ k, rs = fs.initReceiver k := by
  dsimp only [hooksPRNGBucketHybridGen] at hmem
  rw [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  have hTail : res ∈ support ((do
      if !(qep + 1 < t0) && (lastLeakGuessAdmissible Δbucket tL t0 && (partyPar (Party.senderOf t0) == par)) then
        if tL.isSome && t0 = healEpoch tL then return none
        else if postLeak tL ctx || h.corrRoot.isSome || t < t0 then
          match resolveCorrRoot h (t0 - 1) σv0 with
          | none => return none
          | some σ =>
            let kk := cka.receive γ0 tn0
            let p := prng.up σ kk.2
            return some (some (kk.1, some p.1, fs.initReceiver p.2))
        else if t0 = t then
          let kk := cka.receive γ0 tn0
          match ← liftPBucket (CryptoGames.PRFPRNG.challPrfQuery (State := Sig) (Input := I) (Output := K) kk.2) with
          | none => return none | some (σOut, kOut) => return some (some (kk.1, some σOut, fs.initReceiver kOut))
        else if !(t0 < healEpoch tL) then
          let kk := cka.receive γ0 tn0
          let kOut ← lookupPRNGBucketF t0 kk.2
          return some (some (kk.1, none, fs.initReceiver kOut))
        else return some none
      else return some none).run h) → γ' = (cka.receive γ0 tn0).1 ∧ ∃ k, rs = fs.initReceiver k := fun hmem' => by
    split_ifs at hmem'
    · rw [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem'
      subst hmem'
      simp at hEq
    · rcases hres : resolveCorrRoot h
        (t0 - 1) σv0 with _
        | σ <;> (rw [hres, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem'; subst hmem')
      · simp at hEq
      · rcases Option.some.inj (Option.some.inj hEq) with ⟨rfl, _, rfl⟩
        exact ⟨rfl, _, rfl⟩
    · rw [StateT.run_bind, mem_support_bind_iff] at hmem'
      obtain ⟨⟨o, _⟩, _, hmem'⟩ := hmem'
      rcases o with _
        | ⟨σOut, kOut⟩ <;> (rw [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem'; subst hmem')
      · simp at hEq
      · rcases Option.some.inj (Option.some.inj hEq) with ⟨rfl, _, rfl⟩
        exact ⟨rfl, _, rfl⟩
    · rw [StateT.run_bind, mem_support_bind_iff] at hmem'
      obtain ⟨⟨kOut, _⟩, _, hmem'⟩ := hmem'
      rw [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem'
      subst hmem'
      rcases Option.some.inj (Option.some.inj hEq) with ⟨rfl, _, rfl⟩
      exact ⟨rfl, _, rfl⟩
    · rw [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem'
      subst hmem'
      simp at hEq
    · rw [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem'
      subst hmem'
      simp at hEq
  rcases hc : h.cache t0 with _ | ⟨tCached, σc, kVal⟩
  · simp only [hc] at hmem
    exact hTail hmem
  · by_cases hEqT : tCached = tn0
    · simp only [hc, hEqT, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
      subst hmem
      rcases Option.some.inj (Option.some.inj hEq) with ⟨rfl, _, rfl⟩
      exact ⟨rfl, _, rfl⟩
    · simp only [hc, hEqT, ↓reduceIte] at hmem
      exact hTail hmem

private lemma hooksPRNGBucketMainGen_startRecv_mem {KC Γ CCoins T I KR Sig K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [SampleableType CCoins] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K) (fs : FSAEADScheme K SS RS (Header T) M E)
    (Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ)
    (ctx : Ctx Γ T (Option Sig) SS RS M E) (P : Party) (t0 : ℕ) (γ0 : Γ) (σv0 : Option Sig) (tn0 : T)
    (h : PRNGBucketState T Sig K I) (res : _)
    (hmem : res ∈ support
      (((hooksPRNGBucketMainGen cka prng fs Δbucket qep tL par t).startRecv ctx P t0 γ0 σv0 tn0).run h))
    (γ' : Γ) (σ' : Option Sig) (rs : RS) (hEq : res.1 = some (some (γ', σ', rs))) :
    γ' = (cka.receive γ0 tn0).1 ∧ ∃ k, rs = fs.initReceiver k := by
  dsimp only [hooksPRNGBucketMainGen] at hmem
  rw [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  rcases hc : h.cache t0 with _ | ⟨tCached, _, _⟩
  · simp only [hc] at hmem
    split_ifs at hmem <;> (rw [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem; subst hmem; simp at hEq)
  · by_cases hEqT : tCached = tn0
    · simp only [hc, hEqT, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
      subst hmem
      rcases Option.some.inj (Option.some.inj hEq) with ⟨rfl, _, rfl⟩
      exact ⟨rfl, _, rfl⟩
    · simp only [hc, hEqT, ↓reduceIte] at hmem
      split_ifs at hmem <;> (rw [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem; subst hmem; simp at hEq)

private theorem hooksPRNGBucketHybrid_df_vrInv_fsAtomicB_nereds {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (C : Crypto) (ℓ : ℕ) (encT : Pt →
      PublicKey) (idOf : Party → IdentityKey) (B0 Δcka qep : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ) :
    HooksVRInv (RSReach maxForwardJumps)
      (hooksPRNGBucketHybrid (dhSchemeFb Dh) (rootPRNG C.F encPt) (fsAtomicB C ℓ encT idOf B0) Δcka qep tL par t) where
  mono hle hv := hv.mono hle
  startRecv_step ctx P t0 γ0 σ0 tn0 h res hmem γ' σ' rs hEq :=
    let ⟨_, k, hk⟩ :=
      hooksPRNGBucketHybridGen_startRecv_mem (dhSchemeFb Dh) (rootPRNG C.F encPt) (fsAtomicB C ℓ encT idOf B0) (3 +
      Δcka) qep tL par t ctx P t0 γ0 σ0 tn0 h res hmem γ' σ' rs hEq
    hk ▸ (RSReach.init ((aeadAtomic C ℓ encT idOf).movePubPartToAD (lPubOf protoSignalCodec))
      (lChainPRG C.F) maxForwardJumps k).mono (Nat.zero_le _)
  fsRecv_step _ _ _ _ _ _ _ _ res hVR hmem _ _ _ hEq := by
    dsimp only [hooksPRNGBucketHybrid, hooksPRNGBucketHybridGen] at hmem
    rw [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
    subst hmem
    exact (fsAtomicB_receive_rsReach C ℓ encT idOf B0 _ hVR (Option.some.inj hEq)).2
  commit_vR _ _ _ _ _ _ hmem _ hEq := by
    dsimp only [hooksPRNGBucketHybrid, hooksPRNGBucketHybridGen] at hmem
    rw [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
    subst hmem
    cases Option.some.inj hEq
    rfl

private theorem hooksPRNGBucketSplit_df_vrInv_lFS_nereds {Pt KC Γ CCoins I KR RSt : Type} [DecidableEq Pt]
    [DecidableEq I] [SampleableType CCoins]
    (cka : CKAScheme KC Γ CCoins Pt I) (prng : PRFPRNG KR RSt I (BitVec 256)) (C : Crypto) (ℓ : ℕ) (encT : Pt →
      PublicKey) (idOf : Party → IdentityKey) (Δcka qep : ℕ) (tL : Option ℕ) (par gMain : Bool) (t : ℕ) :
    HooksVRInv (RSReachB maxForwardJumps)
      (if gMain then hooksPRNGBucketMain cka prng
      (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) Δcka qep tL par t else
      hooksPRNGBucketForgedHdr cka prng (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) Δcka qep tL par t) := by
  cases gMain with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact
      { mono := fun hle hv => hv.mono hle
        startRecv_step := fun ctx P t0 γ0 σ0 tn0 h res hmem γ' σ' rs hEq => by
          obtain ⟨_, k,
            rfl⟩ := hooksPRNGBucketHybridGen_startRecv_mem cka prng (lFS C protoSignalCodec ℓ encT idOf
            maxForwardJumps) (3 + Δcka) qep tL par t ctx P t0 γ0 σ0 tn0 h res hmem γ' σ' rs hEq
          exact (RSReachB.init ((lAead C protoSignalCodec ℓ encT idOf).movePubPartToAD (lPubOf protoSignalCodec))
            (lChainPRG C.F) maxForwardJumps k).mono (Nat.zero_le _)
        fsRecv_step := fun _ _ _ _ _ _ _ _ res hVR hmem _ _ _ hEq => by
          dsimp only [hooksPRNGBucketForgedHdr, hooksPRNGBucketForgedHdrGen, hooksPRNGBucketHybridGen] at hmem
          rw [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
          subst hmem
          exact (RSReachB.receive_fromAEADPRG ((lAead C protoSignalCodec ℓ encT idOf).movePubPartToAD
            (lPubOf protoSignalCodec)) (lChainPRG C.F) maxForwardJumps _ hVR (Option.some.inj hEq)).2
        commit_vR := fun _ _ _ _ _ _ hmem _ hEq => by
          dsimp only [hooksPRNGBucketForgedHdr, hooksPRNGBucketForgedHdrGen, hooksPRNGBucketHybridGen] at hmem
          rw [StateT.run_pure, support_pure,
            Set.mem_singleton_iff] at hmem; subst hmem; cases Option.some.inj hEq; rfl }
  | true =>
    simp only [↓reduceIte]
    exact
      { mono := fun hle hv => hv.mono hle
        startRecv_step := fun ctx P t0 γ0 σ0 tn0 h res hmem γ' σ' rs hEq => by
          obtain ⟨_, k,
            rfl⟩ := hooksPRNGBucketMainGen_startRecv_mem cka prng (lFS C protoSignalCodec ℓ encT idOf
            maxForwardJumps) (3 + Δcka) qep tL par t ctx P t0 γ0 σ0 tn0 h res hmem γ' σ' rs hEq
          exact (RSReachB.init ((lAead C protoSignalCodec ℓ encT idOf).movePubPartToAD (lPubOf protoSignalCodec))
            (lChainPRG C.F) maxForwardJumps k).mono (Nat.zero_le _)
        fsRecv_step := fun _ _ _ _ _ _ _ _ res hVR hmem _ _ _ hEq => by
          dsimp only [hooksPRNGBucketMain, hooksPRNGBucketMainGen, hooksPRNGBucketHybridGen] at hmem
          rw [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
          subst hmem
          exact (RSReachB.receive_fromAEADPRG ((lAead C protoSignalCodec ℓ encT idOf).movePubPartToAD
            (lPubOf protoSignalCodec)) (lChainPRG C.F) maxForwardJumps _ hVR (Option.some.inj hEq)).2
        commit_vR := fun _ _ _ _ _ _ hmem _ hEq => by
          dsimp only [hooksPRNGBucketMain, hooksPRNGBucketMainGen, hooksPRNGBucketHybridGen] at hmem
          rw [StateT.run_pure, support_pure,
            Set.mem_singleton_iff] at hmem; subst hmem; cases Option.some.inj hEq; rfl }

private theorem hooksPRNGBucketSplit_df_localFsAgree_nereds {Pt KC Γ CCoins I KR RSt : Type} [DecidableEq Pt]
    [DecidableEq I] [SampleableType CCoins]
    (cka : CKAScheme KC Γ CCoins Pt I) (prng : PRFPRNG KR RSt I (BitVec 256)) (C : Crypto) (ℓ : ℕ) (encT : Pt →
      PublicKey) (idOf : Party → IdentityKey) (B0 Δcka qep : ℕ) (tL : Option ℕ) (par gMain : Bool) (t : ℕ) :
    HooksLocalFsAgree ℓ B0
      (if gMain then hooksPRNGBucketMain cka prng
        (fsAtomicB C ℓ encT idOf B0) Δcka qep tL par t else
        hooksPRNGBucketForgedHdr cka prng (fsAtomicB C ℓ encT idOf B0) Δcka qep tL par t)
      (if gMain then hooksPRNGBucketMain cka prng
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) Δcka qep tL par t else
        hooksPRNGBucketForgedHdr cka prng (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) Δcka qep tL par t) := by
  have hcongr : ∀ (fs₁ fs₂ : FSAEADScheme (BitVec 256) (RatchetSenderState (BitVec 256)) (RatchetReceiverState
    (BitVec 256) (BitVec 256)) (Header Pt) (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)),
      fs₁.initSender = fs₂.initSender → fs₁.initReceiver = fs₂.initReceiver →
      let h1 := if gMain then hooksPRNGBucketMain cka prng fs₁ Δcka qep tL par t else
        hooksPRNGBucketForgedHdr cka prng fs₁ Δcka qep tL par t
      let h2 := if gMain then hooksPRNGBucketMain cka prng fs₂ Δcka qep tL par t else
        hooksPRNGBucketForgedHdr cka prng fs₂ Δcka qep tL par t
      h1.startSend = h2.startSend ∧ h1.startRecv = h2.startRecv ∧ h1.commit = h2.commit ∧ h1.reveal = h2.reveal :=
        fun fs₁ fs₂ hS hR => by
    cases fs₁
    cases fs₂
    cases hS
    cases hR
    cases gMain <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have hc := hcongr (fsAtomicB C ℓ encT idOf B0) (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) rfl rfl
  exact { startSend_eq := hc.1, startRecv_eq := hc.2.1, commit_eq := hc.2.2.1, reveal_eq := hc.2.2.2
          fsSend_eq := fun _ _ _ ss hdr m _ hm => by
            cases gMain <;> (simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only [hooksPRNGBucketMain, hooksPRNGBucketMainGen, hooksPRNGBucketForgedHdr, hooksPRNGBucketForgedHdrGen, hooksPRNGBucketHybridGen]; rw [fsAtomicB_send_eq C ℓ encT idOf B0 ss hdr m hm])
          fsRecv_eq := fun _ _ _ rs hdr e _ hlen => by cases gMain <;> (simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only [hooksPRNGBucketMain, hooksPRNGBucketMainGen, hooksPRNGBucketForgedHdr, hooksPRNGBucketForgedHdrGen, hooksPRNGBucketHybridGen]; rw [fsAtomicB_receive_eq C ℓ encT idOf B0 rs hdr e hlen]) }

private theorem hooksPRNGBucketSplit_df_localCKAAgree_nereds {Pt KR RSt K SS RS M E : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType K]
    (Dh : DHFun (BitVec 256) Pt) (prng : PRFPRNG KR RSt Pt K) (fs : FSAEADScheme K SS RS (Header Pt) M E)
      (Δcka qep : ℕ) (tL : Option ℕ) (par gMain : Bool) (t : ℕ) :
    HooksLocalCKAAgree (fun P γ t0 => DdhRoleOk P t0 γ)
      (if gMain then hooksPRNGBucketMain (dhSchemeFb Dh) prng fs Δcka qep tL par t else hooksPRNGBucketForgedHdr
        (dhSchemeFb Dh) prng fs Δcka qep tL par t)
      (if gMain then hooksPRNGBucketMain (dhScheme Dh) prng fs Δcka qep tL par t else hooksPRNGBucketForgedHdr
        (dhScheme Dh) prng fs Δcka qep tL par t) := by
  have hSendHyb : ∀ ctx P t0 γ σ r h, 1 ≤ t0 → P.sendsIn t0 = true → DdhRoleOk P (t0 - 1) γ →
      ((hooksPRNGBucketHybrid (dhSchemeFb Dh) prng fs Δcka qep tL par t).startSend ctx P t0 γ σ r).run h =
        ((hooksPRNGBucketHybrid (dhScheme Dh) prng fs Δcka qep tL par t).startSend ctx P t0 γ σ r).run h ∧
      ∀ res ∈ support
        (((hooksPRNGBucketHybrid (dhScheme Dh) prng fs Δcka qep tL par t).startSend ctx P t0 γ σ r).run h),
        ∀ γ' T σ' ss, res.1 = some (γ', T, σ', ss) → DdhRoleOk P t0 γ' := fun ctx P t0 γ σ r h ht hSend hOk => by
    have ht1 : (t0 - 1) + 1 = t0 := Nat.sub_add_cancel ht
    have hSend' : P.sendsIn ((t0 - 1) + 1) = true := ht1.symm ▸ hSend
    dsimp only [hooksPRNGBucketHybrid, hooksPRNGBucketHybridGen]
    have hCoin : ∀ (coins : BitVec 256) (h₁ : PRNGBucketState Pt RSt K Pt) (res : _),
        res ∈ support ((do
          let c := (dhScheme Dh).send γ coins
          match ← rootPRNGBucketHybrid prng (3 + Δcka) tL par t t0 (postLeak tL ctx) c.2.2 σ with
          | none => return none
          | some (σ', kVal) =>
            modify fun (s : PRNGBucketState Pt RSt K Pt) => { s with cache := Function.update s.cache t0 (some (c.2.1, σ', kVal)) }
            return some (c.1, c.2.1, σ', fs.initSender kVal)).run h₁) →
        ∀ γ' T σ' ss, res.1 = some (γ', T, σ', ss) → DdhRoleOk P t0 γ' := fun coins h₁ res hmem γ' T σ' ss hSome => by
      simp only [StateT.run_bind, mem_support_bind_iff] at hmem
      obtain ⟨⟨rtRes, _⟩, _, hmem⟩ := hmem
      rcases rtRes with _ | ⟨σ₁, kVal⟩
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
        subst hmem
        cases hSome
      · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, support_pure,
          Set.mem_singleton_iff] at hmem
        subst hmem
        cases hSome
        exact ht1 ▸ (dhSchemeFb_send_of_roleOk Dh hOk hSend' coins).2
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    refine ⟨?_, fun res hmem γ' T σ' ss hSome => ?_⟩
    · split_ifs <;> (try simp only [StateT.run_bind, StateT.run_modify, pure_bind]) <;> cases r with
      | none =>
        simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
        exact bind_congr fun coins => by rw [(dhSchemeFb_send_of_roleOk Dh hOk hSend' coins).1]
      | some coins =>
        dsimp only
        rw [(dhSchemeFb_send_of_roleOk Dh hOk hSend' coins).1]
    · split_ifs at hmem <;> (try rw [StateT.run_bind, StateT.run_modify, pure_bind] at hmem) <;> cases r with
      | none =>
        rw [StateT.run_bind, StateT.run_lift, bind_assoc, mem_support_bind_iff] at hmem
        obtain ⟨coins, _, hmem⟩ := hmem
        rw [pure_bind] at hmem
        exact hCoin coins _ res hmem γ' T σ' ss hSome
      | some coins => exact hCoin coins _ res hmem γ' T σ' ss hSome
  cases gMain with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact
      { startSend_eq := hSendHyb, fsSend_eq := rfl, fsRecv_eq := rfl, commit_eq := fun _ _ _ _ => ⟨rfl, rfl⟩,
        reveal_eq := rfl
        startRecv_eq := fun ctx P t0 γ σ Tn h ht hRecv hOk => by
          have ht1 : (t0 - 1) + 1 = t0 := Nat.sub_add_cancel ht
          have hrcv := dhSchemeFb_receive_of_roleOk Dh hOk (ht1.symm ▸ hRecv) Tn
          refine ⟨by dsimp only [hooksPRNGBucketForgedHdr, hooksPRNGBucketForgedHdrGen, hooksPRNGBucketHybridGen]; simp only [hrcv.1], fun res hmem γ' σ' rs hSome => ?_⟩
          obtain ⟨rfl,
            _⟩ := hooksPRNGBucketHybridGen_startRecv_mem (dhScheme Dh) prng fs (3 +
            Δcka) qep tL par t ctx P t0 γ σ Tn h res hmem γ' σ' rs hSome
          exact ht1 ▸ hrcv.2 }
  | true =>
    simp only [↓reduceIte]
    exact
      { startSend_eq := hSendHyb, fsSend_eq := rfl, fsRecv_eq := rfl, commit_eq := fun _ _ _ _ => ⟨rfl, rfl⟩,
        reveal_eq := rfl
        startRecv_eq := fun ctx P t0 γ σ Tn h ht hRecv hOk => by
          have ht1 : (t0 - 1) + 1 = t0 := Nat.sub_add_cancel ht
          have hrcv := dhSchemeFb_receive_of_roleOk Dh hOk (ht1.symm ▸ hRecv) Tn
          refine ⟨by dsimp only [hooksPRNGBucketMain, hooksPRNGBucketMainGen, hooksPRNGBucketHybridGen]; simp only [hrcv.1], fun res hmem γ' σ' rs hSome => ?_⟩
          obtain ⟨rfl,
            _⟩ := hooksPRNGBucketMainGen_startRecv_mem (dhScheme Dh) prng fs (3 +
            Δcka) qep tL par t ctx P t0 γ σ Tn h res hmem γ' σ' rs hSome
          exact ht1 ▸ hrcv.2 }

private theorem implEDFPaperBucketRaw_localFs_eq_nereds {Pt ι : Type} [DecidableEq Pt] {TSpec : OracleSpec.{0, 0} ι}
    {HS Γ RSt CCoins γV σV : Type} {ℓ B0 B_q q' Δ qep : ℕ} {cfg : Config (LibsignalMsgPublicPart × Plain ℓ)}
    {hk₁ hk₂ : Hooks TSpec HS Γ Pt RSt (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256)
      (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ) (ℕ ×
      LibsignalCiphertextWithSalt32) CCoins γV σV (RatchetSenderState (BitVec 256))
      (RatchetReceiverState (BitVec 256) (BitVec 256))}
    (hAg : HooksLocalFsAgree ℓ B0 hk₁ hk₂) (hVRHk : HooksVRInv (RSReachB maxForwardJumps) hk₂) (hB0 : (B_q +
      1) * (maxForwardJumps + 1) ≤ B0)
    (es : EState (VP γV Pt σV (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256)))
      (LibsignalMsgPublicPart × Plain ℓ) (Header Pt × (ℕ × LibsignalCiphertextWithSalt32)) HS)
    (t_sm : (CryptoGames.SM.Construction.DeliverForge.specDF (PartyState Γ Pt RSt (RatchetSenderState
      (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))) (LibsignalMsgPublicPart ×
      Plain ℓ) CCoins (Header Pt × (ℕ × LibsignalCiphertextWithSalt32))).Domain)
    (hBad : badSendMsgDF (St :=
      PartyState Γ Pt RSt (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))) (Coins :=
      CCoins) (C := Header Pt × (ℕ × LibsignalCiphertextWithSalt32)) (fun m => atomicShortPubB m.1) (.inr t_sm) = false)
    (hVR : SMVRInv (RSReachB maxForwardJumps) B_q (q' + 1) es.g) :
    (implEDFPaperBucketRaw hk₁ Δ qep maxForwardJumps cfg (.inr t_sm)).run es =
      (implEDFPaperBucketRaw hk₂ Δ qep maxForwardJumps cfg (.inr t_sm)).run es := by
  have hkB : (B_q - (q' + 1) + 1) * (maxForwardJumps + 1) ≤ B0 :=
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.sub_le _ _) 1)).trans hB0
  have hCommit : commitE hk₁ = commitE hk₂ := by
    unfold commitE
    rw [hAg.commit_eq]
  rcases t_sm with ((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩
  · change (transmitEBucket hk₁ Δ qep (P, m, r)).run es = (transmitEBucket hk₂ Δ qep (P, m, r)).run es
    unfold transmitEBucket
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    by_cases hab : (es.abort || es.g.win) = true
    · simp [hab]
    simp only [hab, Bool.false_eq_true, ↓reduceIte]
    rcases es.g.epMgmt Δ qep P r.isSome with _ | s₁
    · rfl
    simp only [run_liftH_bind]
    exact congrArg (· >>= _) (vSend_localFs_eq hAg s₁ P (s₁.st P) m none r (by simpa [badSendMsgDF] using hBad) es.h)
  · rfl
  · change (deliverE hk₁ maxForwardJumps cfg (P, c)).run es = (deliverE hk₂ maxForwardJumps cfg (P, c)).run es
    unfold deliverE
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    by_cases hab : (es.abort || es.g.win) = true
    · simp [hab]
    simp only [hab, Bool.false_eq_true, ↓reduceIte]
    rcases es.g.inTransit P.other c with _ | r
    · rfl
    simp only [run_liftH_bind, vRecv_localFs_eq hAg hVRHk hkB es.g P (es.g.st P) c (some r) es.h (hVR P), hCommit]
  · change (injectE hk₁ Δ qep cfg (P, c)).run es = (injectE hk₂ Δ qep cfg (P, c)).run es
    unfold injectE
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    by_cases href : (es.abort || es.g.win || (es.g.inTransit P.other c).isSome || !(es.g.safeInj Δ)) = true
    · simp [href]
    simp only [href, Bool.false_eq_true, ↓reduceIte, run_liftH_bind,
      vRecv_localFs_eq hAg hVRHk hkB es.g P (es.g.st P) c none es.h (hVR P), hCommit]
  · change (corrEPaperBucket hk₁ P).run es = (corrEPaperBucket hk₂ P).run es
    unfold corrEPaperBucket
    rw [hAg.reveal_eq]
  · change (deliverForgeE hk₁ Δ qep cfg (P, c, c')).run es = (deliverForgeE hk₂ Δ qep cfg (P, c, c')).run es
    unfold deliverForgeE
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    by_cases hab : (es.abort || es.g.win) = true
    · simp [hab]
    simp only [hab, Bool.false_eq_true, ↓reduceIte]
    rcases es.g.inTransit P.other c with _ | r
    · rfl
    dsimp only
    split_ifs
    · rfl
    simp only [run_liftH_bind, vRecv_localFs_eq hAg hVRHk hkB es.g P (es.g.st P) c' none es.h (hVR P), hCommit]

private theorem simulateQ_implEDFPaperBucketMode_localFs_eq_nereds {Pt ι : Type} [DecidableEq Pt]
    {TSpec : OracleSpec.{0, 0} ι}
    {HS Γ RSt CCoins γV σV α : Type} {ℓ L B0 B_q q Δ qep : ℕ} {cfg : Config (LibsignalMsgPublicPart × Plain ℓ)}
      (gMain : Bool) (isHonest : HS → Header Pt → Bool)
    {hk₁ hk₂ : Hooks TSpec HS Γ Pt RSt (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256)
      (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ) (ℕ ×
      LibsignalCiphertextWithSalt32) CCoins γV σV (RatchetSenderState (BitVec 256))
      (RatchetReceiverState (BitVec 256) (BitVec 256))}
    (hAg : HooksLocalFsAgree ℓ B0 hk₁ hk₂) (hVRHk : HooksVRInv (RSReachB maxForwardJumps) hk₂) (hB0 : (B_q +
      1) * (maxForwardJumps + 1) ≤ B0)
    {oa : AdversaryCompDF (PartyState Γ Pt RSt (RatchetSenderState (BitVec 256)) (RatchetReceiverState
      (BitVec 256) (BitVec 256))) (LibsignalMsgPublicPart × Plain ℓ) CCoins (Header Pt × (ℕ ×
      LibsignalCiphertextWithSalt32)) α}
    (hoa : oa.IsQueryBoundP (ReductionDsl.isGameQuery (G :=
      CryptoGames.SM.Construction.DeliverForge.specDF
      (PartyState Γ Pt RSt (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256)))
      (LibsignalMsgPublicPart × Plain ℓ) CCoins (Header Pt × (ℕ × LibsignalCiphertextWithSalt32)))) q)
    (hSendOk : IsQueryBoundP oa (fun t => badSendMsgDF (St :=
      PartyState Γ Pt RSt (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))) (Coins :=
      CCoins) (C := Header Pt × (ℕ × LibsignalCiphertextWithSalt32)) (fun m => atomicShortPubB m.1) t = true) 0)
    (es : EState (VP γV Pt σV (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256)))
      (LibsignalMsgPublicPart × Plain ℓ) (Header Pt × (ℕ × LibsignalCiphertextWithSalt32)) HS) (winEp : Option ℕ)
    (hInv : SMEngineInv L B_q q es.g) (hVR : SMVRInv (RSReachB maxForwardJumps) B_q q es.g) :
    (simulateQ (implEDFPaperBucketMode hk₁ Δ qep maxForwardJumps cfg gMain isHonest) oa).run (es, winEp) =
      (simulateQ (implEDFPaperBucketMode hk₂ Δ qep maxForwardJumps cfg gMain isHonest) oa).run (es, winEp) := by
  have hLift : ∀ {M' : Type → Type} [Monad M'] {σ' α' : Type} (m : StateT σ' M' α') (s : σ'),
    (liftM m : StateT σ' M' α').run s = m.run s := fun _ _ => rfl
  induction oa using OracleComp.inductionOn generalizing q es winEp with
  | pure _ => simp only [simulateQ_pure]
  | query_bind qy mx ih =>
    rw [isQueryBoundP_query_bind_iff] at hSendOk hoa
    have hBadQ : badSendMsgDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) qy = false :=
      Bool.eq_false_iff.mpr (hSendOk.1.resolve_right (by omega))
    have hBadMx : ∀ u, IsQueryBoundP (mx u) _ 0 := fun u => by
      have hu := hSendOk.2 u
      simp only [hBadQ, Bool.false_eq_true, ↓reduceIte] at hu
      exact hu
    rw [simulateQ_query_bind, simulateQ_query_bind, StateT.run_bind, StateT.run_bind, hLift, hLift]
    simp only [OracleQuery.input_query, OracleQuery.cont_query]
    rcases qy with n | t_sm
    · have hmx : ∀ u, (mx u).IsQueryBoundP _ q :=
        fun u => by have hu := hoa.2 u; simp only [ReductionDsl.isGameQuery, ↓reduceIte] at hu; exact hu
      cases gMain <;>
        (unfold implEDFPaperBucketMode withWinEpDFMode withWinEpDF; simp only [↓reduceIte, Bool.false_eq_true, StateT.run_mk, show (implEDFPaperBucketRaw hk₁ Δ qep maxForwardJumps cfg (.inl n)).run es = (coinsE n).run es from rfl, show (implEDFPaperBucketRaw hk₂ Δ qep maxForwardJumps cfg (.inl n)).run es = (coinsE n).run es from rfl, coinsE, StateT.run_lift, bind_assoc, pure_bind]; exact bind_congr fun u => ih u (hmx u) (hBadMx u) es _ hInv hVR)
    · rcases q with _ | q'
      · exact absurd (hoa.1.resolve_left (by simp [ReductionDsl.isGameQuery])) (by omega)
      have hmx : ∀ u, (mx u).IsQueryBoundP _ q' := fun u => by
        have hu := hoa.2 u
        simp only [ReductionDsl.isGameQuery, ↓reduceIte] at hu
        exact hu
      have hRaw := implEDFPaperBucketRaw_localFs_eq_nereds (Δ := Δ) (qep := qep) (cfg :=
        cfg) hAg hVRHk hB0 es t_sm hBadQ hVR
      cases gMain <;> unfold implEDFPaperBucketMode withWinEpDFMode withWinEpDF <;> simp only [↓reduceIte,
        Bool.false_eq_true, StateT.run_mk, bind_assoc, hRaw] <;>
        exact OracleComp.bind_congr_of_forall_mem_support _ fun ⟨u, es'⟩ hr => by
        simp only [pure_bind]
        exact ih u (hmx u) (hBadMx u) es' _ (implEDFPaperBucketRaw_inv hk₂ cfg es t_sm hInv (u,
          es') hr) (implEDFPaperBucketRaw_vrInv hk₂ hVRHk cfg es t_sm hInv hVR (u, es') hr)

private theorem implEDFPaperBucketRaw_localCKA_eq_nereds {Pt ι : Type} [DecidableEq Pt] {TSpec : OracleSpec.{0, 0} ι}
    {HS RSt SS RS M E σV ssV rsV : Type} [DecidableEq M] [DecidableEq E] [Inhabited E]
    {hk₁ hk₂ : Hooks TSpec HS (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt RSt SS RS M E (BitVec 256)
      (CryptoGames.CKA.DDH.State (BitVec 256) Pt) σV ssV rsV}
    (hAg : HooksLocalCKAAgree (fun P γ t => DdhRoleOk P t γ) hk₁ hk₂) (Δ qep maxSkip : ℕ) (cfg : Config M)
    (es : EState (VP (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt σV ssV rsV) M (Header Pt × E) HS)
    (t_sm : (CryptoGames.SM.Construction.DeliverForge.specDF (PartyState (CryptoGames.CKA.DDH.State
      (BitVec 256) Pt) Pt RSt SS RS) M (BitVec 256) (Header Pt × E)).Domain)
    (hEs : AllPartiesInv es) :
    (implEDFPaperBucketRaw hk₁ Δ qep maxSkip cfg (.inr t_sm)).run es =
      (implEDFPaperBucketRaw hk₂ Δ qep maxSkip cfg (.inr t_sm)).run es ∧
    ∀ res ∈ support ((implEDFPaperBucketRaw hk₂ Δ qep maxSkip cfg (.inr t_sm)).run es), AllPartiesInv res.2 := by
  rcases t_sm with ((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩
  · change (transmitEBucket hk₁ Δ qep (P, m, r)).run es = (transmitEBucket hk₂ Δ qep (P, m,
      r)).run es ∧ ∀ res ∈ support ((transmitEBucket hk₂ Δ qep (P, m, r)).run es), AllPartiesInv res.2
    rw [transmitEBucket_eq_transmitE, transmitEBucket_eq_transmitE]
    exact implE_localCKA_eq hAg Δ qep maxSkip cfg noDoomPolicy es (.inl (.inl (.inl (.inl (P, m, r))))) hEs
  · change (challEBucket (P, m₀, m₁, r)).run es = (challEBucket (P, m₀, m₁,
      r)).run es ∧ ∀ res ∈ support ((challEBucket (P, m₀, m₁, r)).run es), AllPartiesInv res.2
    exact ⟨rfl, fun _
      hmem => by dsimp only [challEBucket] at hmem; rw [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem; subst hmem; exact hEs⟩
  · exact implE_localCKA_eq hAg Δ qep maxSkip cfg noDoomPolicy es (.inl (.inl (.inr (P, c)))) hEs
  · exact implE_localCKA_eq hAg Δ qep maxSkip cfg noDoomPolicy es (.inl (.inr (P, c))) hEs
  · change (corrEPaperBucket hk₁ P).run es = (corrEPaperBucket hk₂ P).run es ∧
      ∀ res ∈ support ((corrEPaperBucket hk₂ P).run es), AllPartiesInv res.2
    unfold corrEPaperBucket abortE
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hAg.reveal_eq]
    refine ⟨trivial, fun res hmem => ?_⟩
    by_cases href : (es.abort || es.g.win || !(es.g.corrAllowedPaper P)) = true
    · simp only [href, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
      subst hmem
      exact hEs
    simp only [href, Bool.false_eq_true, ↓reduceIte, run_liftH_bind, mem_support_bind_iff] at hmem
    obtain ⟨⟨revRes, _⟩, _, hmem⟩ := hmem
    rcases revRes with _
      | _ <;> (simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hmem; subst hmem; intro Q; exact hEs Q)
  · change (deliverForgeE hk₁ Δ qep cfg (P, c, c')).run es = (deliverForgeE hk₂ Δ qep cfg (P, c,
      c')).run es ∧ ∀ res ∈ support ((deliverForgeE hk₂ Δ qep cfg (P, c, c')).run es), AllPartiesInv res.2
    unfold deliverForgeE abortE
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    by_cases hab : (es.abort || es.g.win) = true
    · simp only [hab, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff]
      exact ⟨trivial, fun _ h => by subst h; exact hEs⟩
    simp only [hab, Bool.false_eq_true, ↓reduceIte]
    rcases htr : es.g.inTransit P.other c with _ | r
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff]
      exact ⟨trivial, fun _ h => by subst h; exact hEs⟩
    by_cases hchk : ((es.g.inTransit P.other c').isSome || es.g.comp.contains r.pos || c.1 != c'.1) = true
    · simp only [hchk, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff]
      exact ⟨trivial, fun _ h => by subst h; exact hEs⟩
    have hvr := vRecv_localCKA_eq hAg es.g P (es.g.st P) c' none es.h (hEs P)
    simp only [hchk, Bool.false_eq_true, ↓reduceIte, run_liftH_bind, hvr.1]
    refine ⟨OracleComp.bind_congr_of_forall_mem_support _ fun ⟨vrRes, h'⟩ hvrMem => ?_, fun res hmem => ?_⟩
    · rcases vrRes with _ | _ | ⟨st', t', i', m'⟩
      · rfl
      · rfl
      by_cases hqep : (decide (qep + 1 < t') || t' != r.pos.epoch) = true
      · simp [hqep]
      simp only [hqep, Bool.false_eq_true, ↓reduceIte]
      by_cases htriv : es.g.trivial Δ ⟨P.other, t', i'⟩ = true
      swap
      simp [htriv]
      simp only [htriv, ↓reduceIte, StateT.run_bind]
      rw [(commitE_localCKA_eq hAg es.g P (es.g.st P) st' ⟨P.other, t',
        i'⟩ { es with h := h' } hEs (hvr.2 _ hvrMem st' t' i' m' rfl)).1]
    · rw [mem_support_bind_iff] at hmem
      obtain ⟨⟨vrRes, h'⟩, hvrMem, hmem⟩ := hmem
      rcases vrRes with _ | _ | ⟨st', t', i', m'⟩
      · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, support_pure,
          Set.mem_singleton_iff] at hmem
        subst hmem
        exact hEs
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
        subst hmem
        exact hEs
      · by_cases hqep : (decide (qep + 1 < t') || t' != r.pos.epoch) = true
        · simp only [hqep, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
          subst hmem
          exact hEs
        simp only [hqep, Bool.false_eq_true, ↓reduceIte] at hmem
        by_cases htriv : es.g.trivial Δ ⟨P.other, t', i'⟩ = true
        · simp only [htriv, ↓reduceIte, StateT.run_bind, mem_support_bind_iff] at hmem
          obtain ⟨⟨cmRes, _⟩, hcmMem, hmem⟩ := hmem
          have hcm := (commitE_localCKA_eq hAg es.g P (es.g.st P) st' ⟨P.other, t',
            i'⟩ { es with h := h' } hEs (hvr.2 _ hvrMem st' t' i' m' rfl)).2 _ hcmMem
          rcases cmRes with _ | s₁
          · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
            subst hmem
            intro Q
            dsimp [AllPartiesInv] at *
            rw [hcm.1]
            exact hEs Q
          · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, support_pure,
              Set.mem_singleton_iff] at hmem
            subst hmem
            exact hcm.2 s₁ rfl
        · simp only [htriv, Bool.false_eq_true, ↓reduceIte] at hmem
          split_ifs at hmem <;>
            (simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hmem; subst hmem; exact hEs)

private theorem simulateQ_implEDFPaperBucketMode_localCKA_eq_nereds {Pt ι : Type} [DecidableEq Pt]
    {TSpec : OracleSpec.{0, 0} ι}
    {HS RSt SS RS M E σV ssV rsV α : Type} [DecidableEq M] [DecidableEq E] [Inhabited E] (gMain : Bool) (isHonest : HS →
      Header Pt → Bool)
    {hk₁ hk₂ : Hooks TSpec HS (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt RSt SS RS M E (BitVec 256)
      (CryptoGames.CKA.DDH.State (BitVec 256) Pt) σV ssV rsV}
    (hAg : HooksLocalCKAAgree (fun P γ t => DdhRoleOk P t γ) hk₁ hk₂) (Δ qep maxSkip : ℕ) (cfg : Config M)
    (oa : AdversaryCompDF (PartyState (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt RSt SS RS) M (BitVec 256)
      (Header Pt × E) α)
    (es : EState (VP (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt σV ssV rsV) M (Header Pt ×
      E) HS) (winEp : Option ℕ) (hEs : AllPartiesInv es) :
    (simulateQ (implEDFPaperBucketMode hk₁ Δ qep maxSkip cfg gMain isHonest) oa).run (es, winEp) =
      (simulateQ (implEDFPaperBucketMode hk₂ Δ qep maxSkip cfg gMain isHonest) oa).run (es, winEp) := by
  have hLift : ∀ {M' : Type → Type} [Monad M'] {σ' α' : Type} (m : StateT σ' M' α') (s : σ'),
    (liftM m : StateT σ' M' α').run s = m.run s := fun _ _ => rfl
  induction oa using OracleComp.inductionOn generalizing es winEp with
  | pure _ => simp only [simulateQ_pure]
  | query_bind qy mx ih =>
    rw [simulateQ_query_bind, simulateQ_query_bind, StateT.run_bind, StateT.run_bind, hLift, hLift]
    simp only [OracleQuery.input_query, OracleQuery.cont_query]
    rcases qy with n | t_sm
    · cases gMain <;>
        (unfold implEDFPaperBucketMode withWinEpDFMode withWinEpDF; simp only [↓reduceIte, Bool.false_eq_true, StateT.run_mk, show (implEDFPaperBucketRaw hk₁ Δ qep maxSkip cfg (.inl n)).run es = (coinsE n).run es from rfl, show (implEDFPaperBucketRaw hk₂ Δ qep maxSkip cfg (.inl n)).run es = (coinsE n).run es from rfl, coinsE, StateT.run_lift, bind_assoc, pure_bind]; exact bind_congr fun u => ih u es _ hEs)
    · have hStep := implEDFPaperBucketRaw_localCKA_eq_nereds hAg Δ qep maxSkip cfg es t_sm hEs
      cases gMain <;>
        (unfold implEDFPaperBucketMode withWinEpDFMode withWinEpDF; simp only [↓reduceIte, Bool.false_eq_true, StateT.run_mk, bind_assoc, hStep.1]; exact OracleComp.bind_congr_of_forall_mem_support _ fun ⟨u, es'⟩ hr => by simp only [pure_bind]; exact ih u es' _ (hStep.2 (u, es') hr))

private theorem redPRNGAuthDFPaperBucketSplit_dhSchemeFb_eq_nereds {Pt KR RSt K SS RS M E : Type}
    [DecidableEq Pt] [Zero Pt] [DecidableEq M] [DecidableEq E] [Inhabited E] [SampleableType K]
    (Dh : DHFun (BitVec 256) Pt) (prng : PRFPRNG KR RSt Pt K) (fs : FSAEADScheme K SS RS (Header Pt) M E)
    (lam : Pt) (Δcka qep : ℕ) (tL : Option ℕ) (par gMain : Bool) (t0 : ℕ)
    (A : SchemeAdversaryDF (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt RSt SS RS M (BitVec 256) E) :
    redPRNGAuthDFPaperBucketSplit (dhSchemeFb Dh) prng fs lam Δcka qep tL par gMain t0 A =
      redPRNGAuthDFPaperBucketSplit (dhScheme Dh) prng fs lam Δcka qep tL par gMain t0 A := by
  have hInitA : (dhSchemeFb Dh).initA = (dhScheme Dh).initA := rfl
  have hInitB : (dhSchemeFb Dh).initB = (dhScheme Dh).initB := rfl
  have hAg := hooksPRNGBucketSplit_df_localCKAAgree_nereds Dh prng fs Δcka qep tL par gMain t0
  cases gMain
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte] at hAg
    unfold redPRNGAuthDFPaperBucketSplit redPRNGAuthDFPaperBucketForgedHdr redPRNGAuthDFPaperBucketMain
      engRunDFPaperBucketMode engRunDFPaperBucket initPRNGBucketHybrid
    simp only [Bool.false_eq_true, ↓reduceIte, hInitA, hInitB, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
    refine bind_congr fun kc => OracleComp.bind_congr_of_forall_mem_support _ fun ⟨rtRes, h₀⟩ _ => ?_
    cases rtRes with
    | none => simp [StateT.run_pure]
    | some p =>
      rcases p with ⟨σv, kVal⟩
      simp only [StateT.run_pure, pure_bind, bind_assoc]
      try rw [show implEDFPaperBucket (hooksPRNGBucketMain (dhSchemeFb Dh) prng fs Δcka qep tL par t0) (2 +
        Δcka) qep fs.maxSkip (bucketAuthCfg Δcka tL par) =
        implEDFPaperBucketMode (hooksPRNGBucketMain (dhSchemeFb Dh) prng fs Δcka qep tL par t0) (2 +
        Δcka) qep fs.maxSkip (bucketAuthCfg Δcka tL par) true (isHonestHdrPRNGBucket (I := Pt)) from rfl,
        show implEDFPaperBucket (hooksPRNGBucketMain (dhScheme Dh) prng fs Δcka qep tL par t0) (2 +
        Δcka) qep fs.maxSkip (bucketAuthCfg Δcka tL par) =
        implEDFPaperBucketMode (hooksPRNGBucketMain (dhScheme Dh) prng fs Δcka qep tL par t0) (2 +
        Δcka) qep fs.maxSkip (bucketAuthCfg Δcka tL par) true (isHonestHdrPRNGBucket (I := Pt)) from rfl]
      refine congrArg (· >>= _) (simulateQ_implEDFPaperBucketMode_localCKA_eq_nereds _ (isHonestHdrPRNGBucket (I :=
        Pt)) hAg (2 + Δcka) qep fs.maxSkip (bucketAuthCfg Δcka tL par) A _ none ?_)
      exact localPartyInv_mkParties Dh kc σv (fs.initSender kVal) (fs.initReceiver kVal)

private theorem redPRNGAuthDFPaperBucketSplit_fsAtomicB_eq_lFS_nereds {Pt KC Γ CCoins I KR RSt : Type}
    [DecidableEq Pt] [DecidableEq I] [SampleableType KC] [SampleableType CCoins]
    (cka : CKAScheme KC Γ CCoins Pt I) (prng : PRFPRNG KR RSt I (BitVec 256)) (C : Crypto) (ℓ : ℕ) (encT : Pt →
      PublicKey) (idOf : Party → IdentityKey) (lam : I)
    (B0 B_q Δcka qep : ℕ) (tL : Option ℕ) (par gMain : Bool) (t0 : ℕ) (hB0 : (B_q + 1) * (maxForwardJumps + 1) ≤ B0)
    (A : SchemeAdversaryDF Γ Pt RSt (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256)
      (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ) CCoins (ℕ × LibsignalCiphertextWithSalt32))
    (qAdv : ℕ) (hA : MakesAtMostQueriesDF A qAdv) (hqB : qAdv ≤
      B_q) (hSendOk : SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) A) :
    redPRNGAuthDFPaperBucketSplit cka prng (fsAtomicB C ℓ encT idOf B0) lam Δcka qep tL par gMain t0 A =
      redPRNGAuthDFPaperBucketSplit cka prng
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam Δcka qep tL par gMain t0 A := by
  have hA' : A.IsQueryBoundP (ReductionDsl.isGameQuery (G :=
    CryptoGames.SM.Construction.DeliverForge.specDF
    (PartyState Γ Pt RSt (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256)))
    (LibsignalMsgPublicPart × Plain ℓ) CCoins (Header Pt × (ℕ × LibsignalCiphertextWithSalt32)))) qAdv :=
    hA.of_imp fun x hx => by rcases x with _ | _ <;> simp_all [ReductionDsl.isGameQuery]
  have hS : (fsAtomicB C ℓ encT idOf B0).initSender = (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).initSender :=
    rfl
  have hR : (fsAtomicB C ℓ encT idOf B0).initReceiver =
    (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).initReceiver := rfl
  have hms1 : (fsAtomicB C ℓ encT idOf B0).maxSkip = maxForwardJumps := rfl
  have hms2 : (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).maxSkip = maxForwardJumps := rfl
  have hVRHk := hooksPRNGBucketSplit_df_vrInv_lFS_nereds cka prng C ℓ encT idOf Δcka qep tL par gMain t0
  have hAg := hooksPRNGBucketSplit_df_localFsAgree_nereds cka prng C ℓ encT idOf B0 Δcka qep tL par gMain t0
  cases gMain
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte] at hAg hVRHk
    unfold redPRNGAuthDFPaperBucketSplit redPRNGAuthDFPaperBucketForgedHdr redPRNGAuthDFPaperBucketMain
      engRunDFPaperBucketMode engRunDFPaperBucket initPRNGBucketHybrid
    simp only [Bool.false_eq_true, ↓reduceIte, hS, hR, hms1, hms2, StateT.run_bind, StateT.run_lift, bind_assoc,
      pure_bind]
    refine bind_congr fun kc => OracleComp.bind_congr_of_forall_mem_support _ fun ⟨rtRes, h₀⟩ _ => ?_
    cases rtRes with
    | none => simp [StateT.run_pure]
    | some p =>
      rcases p with ⟨σv, kVal⟩
      simp only [StateT.run_pure, pure_bind, bind_assoc]
      let st₀ : Party →
        VP Γ Pt (Option RSt) (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256)) :=
        fun | .A => (mkParties (cka.initA kc) (cka.initB kc) σv ((lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).initSender kVal) ((lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).initReceiver kVal)).1 | .B => (mkParties (cka.initA kc) (cka.initB kc) σv ((lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).initSender kVal) ((lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).initReceiver kVal)).2
      have hVR₀ : SMVRInv (RSReachB maxForwardJumps) B_q qAdv
        ({ st := st₀, b := false } : Ctx Γ Pt (Option RSt) (RatchetSenderState (BitVec 256)) (RatchetReceiverState
        (BitVec 256) (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ) (Header Pt × (ℕ ×
        LibsignalCiphertextWithSalt32))) := fun P t₁ v hv => by
        cases P <;> simp only [st₀, mkParties] at hv
        swap
        cases hv
        by_cases ht0 : t₁ = 0
        · simp only [ht0, ↓reduceIte, Option.some.injEq] at hv
          subst hv
          exact hVRHk.mono (Nat.zero_le _)
            (RSReachB.init ((lAead C protoSignalCodec ℓ encT idOf).movePubPartToAD (lPubOf protoSignalCodec))
            (lChainPRG C.F) maxForwardJumps kVal)
        · simp [ht0] at hv
      try rw [show implEDFPaperBucket (hooksPRNGBucketMain cka prng (fsAtomicB C ℓ encT idOf B0) Δcka qep tL par t0)
        (2 + Δcka) qep maxForwardJumps (bucketAuthCfg Δcka tL par) =
        implEDFPaperBucketMode (hooksPRNGBucketMain cka prng (fsAtomicB C ℓ encT idOf B0) Δcka qep tL par t0) (2 +
        Δcka) qep maxForwardJumps (bucketAuthCfg Δcka tL par) true (isHonestHdrPRNGBucket (I := I)) from rfl,
        show implEDFPaperBucket
        (hooksPRNGBucketMain cka prng (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) Δcka qep tL par t0) (2 +
        Δcka) qep maxForwardJumps (bucketAuthCfg Δcka tL par) =
        implEDFPaperBucketMode
        (hooksPRNGBucketMain cka prng (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) Δcka qep tL par t0) (2 +
        Δcka) qep maxForwardJumps (bucketAuthCfg Δcka tL par) true (isHonestHdrPRNGBucket (I := I)) from rfl]
      exact congrArg (· >>= _) (simulateQ_implEDFPaperBucketMode_localFs_eq_nereds (Δ := 2 + Δcka) (qep :=
        qep) (cfg := bucketAuthCfg Δcka tL par) _ (isHonestHdrPRNGBucket (I :=
        I)) hAg hVRHk hB0 hA' hSendOk { g := { st := st₀, b := false }, h := h₀ } none
        ((SMEngineInv.init _ false (Nat.le_refl _) (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _))).mono hqB) hVR₀)

private theorem compilePrngDFAtomic_paperBucketSplit_mix_advantage_nereds {Pt α : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (C : Crypto) (ℓ : ℕ) (hℓ : ℓ < 10 ^ 6)
    (encT : Pt → PublicKey) (oa : ProbComp α) (idOf : α → Party →
      IdentityKey) (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (par gMain : Bool) (t0 : ℕ)
    (A : α → AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (hqA : ∀ o, MakesAtMostQueriesDF (A o) q) (hshA : ∀ o,
      SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) (A o)) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    PRFPRNG.advantage (rootPRNG C.F encPt) (CryptoVerification.E2E.Signed.advAvg oa fun o =>
      (compilePrngDFAtomic ℓ Pt C Dh encPt encT (idOf o) lam B0 (redPRNGAuthDFPaperBucketSplitProg (q +
      1) B0 1 qep maxForwardJumps tL par gMain t0)).eval (fun _ => A o) ()) =
    PRFPRNG.advantage (rootPRNG C.F encPt) (CryptoVerification.E2E.Signed.advAvg oa fun o =>
      redPRNGAuthDFPaperBucketSplit (dhScheme Dh) (rootPRNG C.F encPt)
      (lFS C protoSignalCodec ℓ encT (idOf o) maxForwardJumps) lam 1 qep tL par gMain t0 (A o)) := by
  intro B0
  rw [Computational.Proofs.SessionCostedFig8.QuerySubsumes.prngAdvantage_advAvg_congr (rootPRNG C.F encPt) oa (fun o =>
    compilePrngDFAtomic_coinSimEquiv ℓ Pt C Dh encPt encT (idOf o) lam hℓ B0 (redPRNGAuthDFPaperBucketSplitProg (q +
    1) B0 1 qep maxForwardJumps tL par gMain t0) (A o)),
    PRFPRNG.advantage_eq_boolDist, PRFPRNG.advantage_eq_boolDist, CryptoVerification.E2E.Signed.prngBranch_avg,
      CryptoVerification.E2E.Signed.prngBranch_avg, CryptoVerification.E2E.Signed.prngBranch_avg,
      CryptoVerification.E2E.Signed.prngBranch_avg]
  have hBr : ∀ b : Bool, (oa >>= fun o => PRFPRNG.branch (rootPRNG C.F encPt) b ((redPRNGAuthDFPaperBucketSplitProg (q +
    1) B0 1 qep maxForwardJumps tL par gMain t0 : CostedReduction
    (fig8CkaOpsShallow ℓ Pt C Dh encPt encT (idOf o) lam B0)
    (PRFPRNG.prngIface (BitVec 256) (CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256)
    (BitVec 256) (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ ×
    LibsignalCiphertextWithSalt32) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt)
    ($ᵗ (BitVec 256))) _ _ .unit .unit .bool .bool).eval (fun _ => A o) ())) =
      (oa >>= fun o =>
        PRFPRNG.branch (rootPRNG C.F encPt) b
        (redPRNGAuthDFPaperBucketSplit (dhScheme Dh) (rootPRNG C.F encPt) (lFS C protoSignalCodec ℓ encT
        (idOf o) maxForwardJumps) lam 1 qep tL par gMain t0 (A o))) := fun b =>
    bind_congr fun o => by
      have hms : maxForwardJumps = (fsAtomicB C ℓ encT (idOf o) B0).maxSkip := rfl
      rw [hms, Computational.Proofs.WordRAM.Form1.Composition.SessionMixPRNG.redPRNGAuthDFPaperBucketSplitProg_branch_eval_vr (dhSchemeFb Dh) (rootPRNG C.F encPt) (fsAtomicB C ℓ encT (idOf o) B0) (q + 1) B0 q 1 qep tL par gMain t0
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (hooksPRNGBucketHybrid_df_vrInv_fsAtomicB_nereds Dh encPt C ℓ encT (idOf o) B0 1 qep tL par t0)
          (RSReach.init ((aeadAtomic C ℓ encT (idOf o)).movePubPartToAD (lPubOf protoSignalCodec))
            (lChainPRG C.F) maxForwardJumps) (fun _ _ _ _ _ _ hVR hrec =>
            (fsAtomicB_receive_rsReach C ℓ encT (idOf o) B0 q hVR hrec).1) (Nat.le_refl _)
            (Nat.mul_le_mul (Nat.le_succ q) (Nat.le_succ q)) (A o) q (hqA o) (Nat.le_refl q) b,
        redPRNGAuthDFPaperBucketSplit_dhSchemeFb_eq_nereds Dh (rootPRNG C.F encPt)
          (fsAtomicB C ℓ encT (idOf o) B0) lam 1 qep tL par gMain t0 (A o),
        redPRNGAuthDFPaperBucketSplit_fsAtomicB_eq_lFS_nereds (dhScheme Dh) (rootPRNG C.F encPt) C ℓ encT
          (idOf o) lam B0 q 1 qep tL par gMain t0 (Nat.le_refl _) (A o) q (hqA o) (Nat.le_refl q) (hshA o), ← hms]
  rw [hBr true, hBr false]

theorem prng_advantage_advAvg_eq_zero_of_forall_zero {KR Sig I K α : Type} [DecidableEq I] [SampleableType KR]
    [SampleableType I] [SampleableType K]
    (prng : PRFPRNG KR Sig I K) (oa : ProbComp α) (D : α → PRFPRNG.Adversary Sig I K) (h : ∀ o,
      PRFPRNG.advantage prng (D o) = 0) :
    PRFPRNG.advantage prng (CryptoVerification.E2E.Signed.advAvg oa D) = 0 := by
  let _ : MeasurableSpace α := ⊤
  have _ : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  have hpt : ∀ o, 𝒟[PRFPRNG.branch prng true (D o)] {true} = 𝒟[PRFPRNG.branch prng false (D o)] {true} := fun o => by
    have h0 : 𝒟[PRFPRNG.branch prng true (D o)].boolDist 𝒟[PRFPRNG.branch prng false (D o)] = 0 := by
      rw [← PRFPRNG.advantage_eq_boolDist]
      exact h o
    refine le_antisymm
      (by simpa [h0] using MeasureTheory.Measure.apply_true_le_add_boolDist 𝒟[PRFPRNG.branch prng true (D o)] 𝒟[PRFPRNG.branch prng false (D o)]) ?_
    rw [MeasureTheory.Measure.boolDist_comm] at h0
    simpa [h0] using MeasureTheory.Measure.apply_true_le_add_boolDist 𝒟[PRFPRNG.branch prng false
      (D o)] 𝒟[PRFPRNG.branch prng true (D o)]
  have hEq : 𝒟[PRFPRNG.branch prng true (CryptoVerification.E2E.Signed.advAvg oa D)] {true} =
    𝒟[PRFPRNG.branch prng false (CryptoVerification.E2E.Signed.advAvg oa D)] {true} := by
    rw [CryptoVerification.E2E.Signed.prngBranch_avg, CryptoVerification.E2E.Signed.prngBranch_avg,
      evalDist_bind_of_discrete, evalDist_bind_of_discrete,
      MeasureTheory.Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
      MeasureTheory.Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable]
    exact MeasureTheory.lintegral_congr hpt
  rw [PRFPRNG.advantage_eq_boolDist, MeasureTheory.Measure.boolDist, hEq, ENNReal.absDiff_self]

theorem compilePrngDFAtomic_paperBucketPacked_mix_le_advantage_nereds {Pt α : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt]
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (C : Crypto) (ℓ : ℕ) (hℓ : ℓ < 10 ^ 6)
    (encT : Pt → PublicKey) (oa : ProbComp α) (idOf : α → Party →
      IdentityKey) (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ)
    (A : α → AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (hqA : ∀ o, MakesAtMostQueriesDF (A o) q) (hshA : ∀ o,
      SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) (A o)) :
    PRFPRNG.advantage (rootPRNG C.F encPt) (CryptoVerification.E2E.Signed.advAvg oa fun o =>
      redPRNGAuthDFPaperBucketPacked (dhScheme Dh) (rootPRNG C.F encPt)
      (lFS C protoSignalCodec ℓ encT (idOf o) maxForwardJumps) lam 1 qep tL par t (A o)) ≤
    PRFPRNG.advantage (rootPRNG C.F encPt) (CryptoVerification.E2E.Signed.advAvg oa fun o =>
      (Computational.Proofs.SessionCostedFig8.DFProgBucketBounds.redPRNGAuthDFPaperBucketHybridAtomicProg Dh
      encPt C ℓ encT (idOf o) lam qep q tL par t).eval (fun _ => A o) ()) := by
  by_cases hAct : isActiveBucketEpoch (3 + 1) tL par t = true
  · have hProg : ∀ o,
      Computational.Proofs.SessionCostedFig8.DFProgBucketBounds.redPRNGAuthDFPaperBucketHybridAtomicProg Dh
      encPt C ℓ encT (idOf o) lam qep q tL par t =
      compilePrngDFAtomic ℓ Pt C Dh encPt encT (idOf o) lam ((q + 1) * (maxForwardJumps +
      1)) (redPRNGAuthDFPaperBucketSplitProg (q + 1) ((q + 1) * (maxForwardJumps +
      1)) 1 qep maxForwardJumps tL par false t) := fun o => by
      unfold Computational.Proofs.SessionCostedFig8.DFProgBucketBounds.redPRNGAuthDFPaperBucketHybridAtomicProg
      rw [hAct]
      rfl
    have hSlotM : bucketSlotIsMain (3 + 1) tL par t = false := by simp [bucketSlotIsMain, hAct]
    have hSlotE : bucketSlotEpoch (3 + 1) tL par t = t := by simp [bucketSlotEpoch, hSlotM]
    unfold redPRNGAuthDFPaperBucketPacked
    simp_rw [hProg, hSlotM, hSlotE]
    exact le_of_eq (compilePrngDFAtomic_paperBucketSplit_mix_advantage_nereds Dh encPt C ℓ hℓ encT oa idOf lam
      qep q tL par false t A hqA hshA).symm
  · have hActF := Bool.eq_false_iff.mpr hAct
    by_cases hPrev : (decide (healEpoch tL < t) && isActiveBucketEpoch (3 + 1) tL par (t - 1)) = true
    · have hProg : ∀ o,
        Computational.Proofs.SessionCostedFig8.DFProgBucketBounds.redPRNGAuthDFPaperBucketHybridAtomicProg Dh
        encPt C ℓ encT (idOf o) lam qep q tL par t =
        compilePrngDFAtomic ℓ Pt C Dh encPt encT (idOf o) lam ((q + 1) * (maxForwardJumps +
        1)) (redPRNGAuthDFPaperBucketSplitProg (q + 1) ((q + 1) * (maxForwardJumps +
        1)) 1 qep maxForwardJumps tL par true (t - 1)) := fun o => by
        unfold Computational.Proofs.SessionCostedFig8.DFProgBucketBounds.redPRNGAuthDFPaperBucketHybridAtomicProg
        dsimp only
        rw [hActF, hPrev]
        rfl
      have hSlotM : bucketSlotIsMain (3 + 1) tL par t = true := by
        unfold bucketSlotIsMain
        rw [Bool.and_assoc, hActF, Bool.not_false, Bool.true_and]
        exact hPrev
      have hSlotE : bucketSlotEpoch (3 + 1) tL par t = t - 1 := by simp [bucketSlotEpoch, hSlotM]
      unfold redPRNGAuthDFPaperBucketPacked
      simp_rw [hProg, hSlotM, hSlotE]
      exact le_of_eq
        (compilePrngDFAtomic_paperBucketSplit_mix_advantage_nereds Dh encPt C ℓ hℓ encT oa idOf lam qep q tL par true
        (t - 1) A hqA hshA).symm
    · have hSlotM : bucketSlotIsMain (3 + 1) tL par t =
        false := by unfold bucketSlotIsMain; rw [Bool.and_assoc, hActF, Bool.not_false, Bool.true_and]; exact Bool.eq_false_iff.mpr hPrev
      have hSlotE : bucketSlotEpoch (3 + 1) tL par t = t := by simp [bucketSlotEpoch, hSlotM]
      unfold redPRNGAuthDFPaperBucketPacked
      simp_rw [hSlotM, hSlotE]
      change PRFPRNG.advantage (rootPRNG C.F encPt) (CryptoVerification.E2E.Signed.advAvg oa fun o =>
        redPRNGAuthDFPaperBucketForgedHdr (dhScheme Dh) (rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT (idOf o) maxForwardJumps) lam 1 qep tL par t (A o)) ≤ _
      rw [prng_advantage_advAvg_eq_zero_of_forall_zero (rootPRNG C.F encPt) oa _ (fun o =>
        prng_advantage_redPRNGAuthDFPaperBucketForgedHdr_eq_zero_of_inactive (dhScheme Dh) (rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT (idOf o) maxForwardJumps) lam 1 qep tL par t hActF (A o))]
      exact bot_le

private theorem compilePrngDFAtomic_paperBucketPacked_le_advantage_nereds {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt]
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (C : Crypto) (ℓ : ℕ) (hℓ : ℓ < 10 ^ 6)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ)
    (A : AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (hqA : MakesAtMostQueriesDF A q) (hshA : SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ =>
      atomicShortPubB m.1) A) :
    PRFPRNG.advantage (rootPRNG C.F encPt)
      (redPRNGAuthDFPaperBucketPacked (dhScheme Dh) (rootPRNG C.F encPt)
      (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam 1 qep tL par t A) ≤
    PRFPRNG.advantage (rootPRNG C.F encPt)
      ((Computational.Proofs.SessionCostedFig8.DFProgBucketBounds.redPRNGAuthDFPaperBucketHybridAtomicProg Dh
      encPt C ℓ encT idOf lam qep q tL par t).eval (fun _ => A) ()) := by
  have h := compilePrngDFAtomic_paperBucketPacked_mix_le_advantage_nereds Dh encPt C ℓ hℓ encT (pure PUnit.unit)
    (fun _ => idOf) lam qep q tL par t (fun _ => A) (fun _ => hqA) (fun _ => hshA)
  simpa only [CryptoVerification.E2E.Signed.advAvg, liftM_pure, pure_bind] using h

end CryptoVerification.E2E.Stage2BucketPRNGPackedBridge

namespace CryptoVerification.E2E

open _root_.ReductionDsl OracleSpec OracleComp ENNReal MeasureTheory
open _root_.CryptoGames _root_.CryptoGames.LibsignalSM _root_.CryptoGames.LibsignalSM.Inst
open _root_.CryptoGames.Ratchet _root_.CryptoGames.CKA _root_.CryptoGames.SM _root_.CryptoGames.SM.Construction
open _root_.CryptoGames.SM.Engine _root_.CryptoGames.SM.Thm1 _root_.CryptoGames.SM.ThmB
open _root_.CryptoGames.LibsignalSession _root_.CryptoGames.Ratchet.LibsignalInst
open _root_.CryptoGames.Ratchet.LibsignalSim _root_.CryptoGames.LibsignalSM.Proofs
open _root_.CryptoVerification.LibsignalSession _root_.CryptoVerification.LibsignalProtoCodec
open _root_.CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins)
open _root_.CryptoVerification.LibsignalSession.HeadlineV1
open _root_.CryptoVerification.E2E _root_.CryptoVerification.E2E.Signed
open _root_.CryptoGames.SM.Construction.AuthL11
open HMAC HKDF CBC LibsignalAead AEADScheme MACScheme WireAEAD FSAEAD

section PaperEvalBridges

open Computational.Proofs.ReductionDsl.Fig8Atomic (atomicShortPubB dhSchemeFb fsAtomicB aeadAtomic)

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

/-- Direct Stage-2 / hoisted-MAC bound for any `DeliverForge` adversary `dfAdv`
making at most `q` queries with `SendMsgsOkDF` and `GuardedSMDFShort`: bounds
`forgeStage2CellBucketSumPaper` on `challSimDF'Paper (2 + 1) (qep + 1) dfAdv` by
`v1SessionRedsPaper`'s `B1` + `B2` + `(tL, par)` Stage-2 terms. -/
theorem forgeStage2CellBucketSumPaper_le_v1SessionRedsPaper_dfAdv
    (Z : Crypto) (K : MlKem) (hD : ∀ k x, Z.D k (Z.E k x) = x) {ℓ : ℕ} (hℓ : ℓ < 10 ^ 6)
    (Dh : DHFun (BitVec 256) Pt) (hDh : Dh.Commutes) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey →
      Option Pt)
    (hinj : Function.Injective encT) (hdum : ∀ T,
      encT T ≠ dummyKey) (idA idB : IdentityKey) (lam : Pt) (qep q : ℕ) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (dfAdv : DeliverForge.AdversaryDF (LibsignalSim.Fig8St Pt) (LibsignalMsgPublicPart ×
      Plain ℓ) (BitVec 256) (LibsignalSim.Fig8C Pt))
    (hq_df : DeliverForge.MakesAtMostQueriesDF dfAdv q) (hsh_df : SendMsgsOkDF (fun m : LibsignalMsgPublicPart ×
      Plain ℓ => atomicShortPubB m.1) dfAdv) (hg_df : GuardedSMDFShort dfAdv) :
    let qR := min (2 * q) (q + 2)
    let R := v1SessionRedsPaper ℓ Z K idA idB Dh encPt encT decT lam qep q
    let challAdvDF := DeliverForge.challSimDF'Paper (2 + 1) (qep + 1) dfAdv
    forgeStage2CellBucketSumPaper
      (lFig8 Dh encPt Z protoSignalCodec ℓ encT (idsOf idA idB) 25000 lam) qep DeliverForge.sameHdrScheme challAdvDF ≤
    (∑ t ∈ Finset.Ico 2 ((qep + 1) + 2), let tL : Option ℕ := some (t - 2)
      (CKA.advantage (dhScheme Dh) 1 (healEpoch tL) ((R.B_cka tL t).eval (fun _ => challAdvDF) ()) + PRFPRNG.advantage (rootPRNG Z.F encPt) ((R.B_prng tL t).eval (fun _ => challAdvDF) ()) +
        (∑ j ∈ Finset.range q, CryptoVerification.E2E.fsAeadAuthSlotSumBound Z qR R.fs (fun stage la => (R.B_fs stage la j tL t).eval (fun _ => challAdvDF) ())) + 4 * CryptoVerification.LibsignalSession.macForgeryTerm Z q)) +
    (∑ t ∈ Finset.Ico 3 ((qep + 1) + 2), let tL : Option ℕ := some (t - 3)
      (CKA.advantage (dhScheme Dh) 1 (healEpoch tL) ((R.B_cka tL t).eval (fun _ => challAdvDF) ()) + PRFPRNG.advantage (rootPRNG Z.F encPt) ((R.B_prng tL t).eval (fun _ => challAdvDF) ()) +
        (∑ j ∈ Finset.range q, CryptoVerification.E2E.fsAeadAuthSlotSumBound Z qR R.fs (fun stage la => (R.B_fs stage la j tL t).eval (fun _ => challAdvDF) ())) + 4 * CryptoVerification.LibsignalSession.macForgeryTerm Z q)) +
    (∑ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∑ par ∈ ({false, true} : Finset Bool),
      (CKA.advantage (dhScheme Dh) 1 (healEpoch tL) ((R.B_cka_u tL par).eval (fun _ => challAdvDF) ()) +
        (∑ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
          (PRFPRNG.advantage (rootPRNG Z.F encPt) ((R.B_prng_u tL par t).eval (fun _ => challAdvDF) ()) +
          (∑ j ∈ Finset.range q,
            CryptoVerification.E2E.fsAeadAuthSlotSumBound Z qR R.fs (fun stage la =>
            (R.B_fs_u stage la j tL par t).eval (fun _ => challAdvDF) ())))) +
            4 * CryptoVerification.LibsignalSession.macForgeryTerm Z q)) := by
  intro qR R challAdvDF
  have hq32' : 2 * q + 25002 < 2 ^ 32 := by omega
  have hq_ch := challSimDF'Paper_queries (2 + 1) (qep + 1) dfAdv hq_df
  have hsh_ch := challSimDF'Paper_sendOk (2 + 1) (qep + 1) _ dfAdv hsh_df
  have hg_ch := challSimDF'Paper_guardedSMDFShort (2 + 1) (qep + 1) dfAdv hg_df
  have hRfs : R.fs = fsCostedRedsInst Z protoSignalCodec ℓ encT (idsOf idA idB) (min (2 * q) (q + 2)) := rfl
  refine forgeStage2CellBucketSumPaper_le_of_stage2_bounds Z K Dh hDh encPt encT decT idA idB lam qep q R challAdvDF
    (fun t ht => ?_) (fun t ht => ?_) (fun tL _ par =>
      le_of_eq (Computational.Proofs.HeadlineV1.Stage2BucketCKASwap.compileCkaDFAtomic_paperBucket_advantage
      Dh encPt Z ℓ hℓ encT (idsOf idA idB) lam (healEpoch tL) (qep +
      1) q tL par challAdvDF hq_ch hsh_ch).symm) (fun tL htL par _ => ?_)
  · dsimp only []
    have ht2 : 2 ≤ t := (Finset.mem_Ico.mp ht).1
    have hcka := v1SessionRedsPaper_B_cka_advantage_df ℓ hℓ Z K idA idB Dh encPt encT decT lam qep q
      (healEpoch (some (t - 2))) (some (t - 2)) t dfAdv hq_df hsh_df
    have hprng := v1SessionRedsPaper_B_prng_advantage_df ℓ hℓ Z K idA idB Dh encPt encT decT lam qep q
      (some (t - 2)) t dfAdv hq_df hsh_df
    dsimp only [Proofs.Refinement.redCKAHiddenSaltPaperDF, Proofs.Refinement.redPRNGHiddenSaltPaperDF] at hcka hprng
    simp only [ht2, and_self, ↓reduceIte] at hcka hprng
    change _ ≤ CKA.advantage (dhScheme Dh) 1 (healEpoch (some (t - 2)))
      (((v1SessionRedsPaper ℓ Z K idA idB Dh encPt encT decT lam qep q).B_cka (some (t - 2)) t).eval (fun _ =>
      challAdvDF) ()) +
      PRFPRNG.advantage (rootPRNG Z.F encPt)
      (((v1SessionRedsPaper ℓ Z K idA idB Dh encPt encT decT lam qep q).B_prng (some (t - 2)) t).eval (fun _ =>
      challAdvDF) ()) + _ + _
    rw [hcka, hprng, hRfs]
    exact (Computational.Proofs.HeadlineV1.Stage2BucketPRNGSwap.hB1_hops12 Z Dh hDh encPt encT
      (idsOf idA idB) lam qep t ht2 dfAdv).trans
      ((add_le_add le_rfl
      (Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNERedsHop3B1.localAuthDFShiftedDir2Paper_le_casePaperAtomic_sum_min ℓ Z Dh hD encPt encT hinj hdum idA idB lam hℓ q qep t hq32' ht challAdvDF hq_ch hsh_ch hg_ch)).trans (le_of_eq (add_assoc _ _ _).symm))
  · dsimp only []
    have ht3 : 3 ≤ t := (Finset.mem_Ico.mp ht).1
    have hne2 : ¬ (2 ≤ t ∧ (some (t - 3) : Option ℕ) = some (t - 2)) := fun ⟨_, hEq⟩ => by
      have := Option.some.inj hEq
      omega
    have hcka := v1SessionRedsPaper_B_cka_advantage_df ℓ hℓ Z K idA idB Dh encPt encT decT lam qep q
      (healEpoch (some (t - 3))) (some (t - 3)) t dfAdv hq_df hsh_df
    have hprng := v1SessionRedsPaper_B_prng_advantage_df ℓ hℓ Z K idA idB Dh encPt encT decT lam qep q
      (some (t - 3)) t dfAdv hq_df hsh_df
    dsimp only [Proofs.Refinement.redCKAHiddenSaltPaperDF, Proofs.Refinement.redPRNGHiddenSaltPaperDF] at hcka hprng
    simp only [hne2, ht3, and_self, ↓reduceIte] at hcka hprng
    change _ ≤ CKA.advantage (dhScheme Dh) 1 (healEpoch (some (t - 3)))
      (((v1SessionRedsPaper ℓ Z K idA idB Dh encPt encT decT lam qep q).B_cka (some (t - 3)) t).eval (fun _ =>
      challAdvDF) ()) +
      PRFPRNG.advantage (rootPRNG Z.F encPt)
      (((v1SessionRedsPaper ℓ Z K idA idB Dh encPt encT decT lam qep q).B_prng (some (t - 3)) t).eval (fun _ =>
      challAdvDF) ()) + _ + _
    rw [hcka, hprng, hRfs]
    exact (Computational.Proofs.HeadlineV1.Stage2BucketPRNGSwap.hB2_hops12 Z Dh hDh encPt encT
      (idsOf idA idB) lam qep t ht3 dfAdv).trans
      ((add_le_add le_rfl
      (Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNERedsHop3B2.localAuthDFShiftedPaper_le_casePaperAtomic_sum_min ℓ Z Dh hD encPt encT hinj hdum idA idB lam hℓ q qep t hq32' ht challAdvDF hq_ch hsh_ch hg_ch)).trans (le_of_eq (add_assoc _ _ _).symm))
  · have hprng := DeliverForge.cka_branch_true_redCKAAuthDFPaperBucket_le_sum_prng_add_local (dhScheme Dh)
      (rootPRNG Z.F encPt) (lFS Z protoSignalCodec ℓ encT (idsOf idA idB) 25000) lam 1 (qep +
      1) (dhScheme_correct Dh hDh) Nat.one_pos tL par
      (Computational.Proofs.HeadlineV1.Stage2BucketPRNGSwap.admissibleLastLeakGuesses_four_healEpoch_le htL) challAdvDF
    have hprng_sum := Finset.sum_le_sum fun t (_ : t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2)) =>
      Stage2BucketPRNGPackedBridge.compilePrngDFAtomic_paperBucketPacked_le_advantage_nereds Dh encPt Z ℓ hℓ encT
      (idsOf idA idB) lam (qep + 1) q tL par t challAdvDF hq_ch hsh_ch
    have hfs := Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNERedsHop3Bucket.localAuthDFPaperBucket_main_add_forgedHdr_le_B_fs_u_sum_min ℓ Z Dh hDh hD encPt encT hinj hdum idA idB lam hℓ q qep hq32' tL htL par challAdvDF hq_ch hsh_ch hg_ch
    rw [hRfs]
    exact hprng.trans ((add_le_add hprng_sum hfs).trans (le_of_eq (by rw [← add_assoc, ← Finset.sum_add_distrib]; rfl)))

/-- Unconditional Stage-2 sum bound on `R.simDeliverForge.eval (fun _ => A) ()`:
`forgeStage2CellBucketSumPaper` plus `spuriousStepTerm` and the ratchet-key collision term is
bounded above by `hiddenSaltBoundV1` evaluated on `v1SessionRedsPaper` (C001: ML-KEM failures
are charged as `MlKem.KemFailBad` at top level, not here). -/
theorem sum_hiddenSaltCellTermPaperDF_le_hiddenSaltBoundV1_paper
    (Z : Crypto) (K : MlKem) (hD : ∀ k x, Z.D k (Z.E k x) = x) {ℓ : ℕ} (hℓ : ℓ < 10 ^ 6)
    (Dh : DHFun (BitVec 256) Pt) (hDh : Dh.Commutes) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey →
      Option Pt)
    (hinj : Function.Injective encT) (hdum : ∀ T,
      encT T ≠ dummyKey) (idA idB : IdentityKey) (lam : Pt) (qep q : ℕ) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (δ : ℝ≥0∞) (A : SM.Adversary (GhostState Bytes) (CBC.Plain ℓ) (BitVec 512) Bytes) (hq : SM.MakesAtMostQueries A q) :
    let R := v1SessionRedsPaper ℓ Z K idA idB Dh encPt encT decT lam qep q
    let dfAdv := R.simDeliverForge.eval (fun _ => A) ()
    forgeStage2CellBucketSumPaper
      (lFig8 Dh encPt Z protoSignalCodec ℓ encT (idsOf idA idB) 25000 lam) qep DeliverForge.sameHdrScheme
      (DeliverForge.challSimDF'Paper (2 + 1) (qep + 1) dfAdv) +
      spuriousStepTerm Z.F encPt Dh q qep + (qep + 1) * (qep + 2) * δ ≤
        hiddenSaltBoundV1 Z K ℓ Dh encPt encT decT idA idB lam qep q δ R A := by
  intro R dfAdv
  have hq_df := Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeProg.simDeliverForgeRedProg_makesAtMostQueriesDF ℓ Z K idA idB Dh encPt encT decT lam qep q A hq
  have hsh_df := Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeProg.simDeliverForgeRedProg_sendAtomicShortDF hℓ Z K idA idB Dh encPt encT decT lam qep q A hq
  have hg_df := Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeProg.simDeliverForgeRedProg_guardedSMDFShort
    hℓ Z K idA idB Dh encPt encT decT lam qep q A hq
  unfold hiddenSaltBoundV1
  dsimp only
  rw [v1SessionRedsPaper_challSimDF_eval ℓ hℓ Z K idA idB Dh encPt encT decT lam qep q dfAdv hq_df]
  exact add_le_add (add_le_add
    (forgeStage2CellBucketSumPaper_le_v1SessionRedsPaper_dfAdv Z K hD hℓ Dh hDh encPt encT decT hinj hdum idA
    idB lam qep q hq32 dfAdv hq_df hsh_df hg_df) le_rfl) le_rfl

private theorem compileCkaDFAtomic_shiftedPaperGen_mix_advantage {α : Type}
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (C : Crypto) (ℓ : ℕ) (hℓ : ℓ < 10 ^ 6)
    (encT : Pt → PublicKey) (oa : ProbComp α) (idOf : α → Party →
      IdentityKey) (lam : Pt) (Δgame tStarGame Δcka qep q l tStarH tStar : ℕ)
    (A : α → DeliverForge.AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (hqA : ∀ o, DeliverForge.MakesAtMostQueriesDF (A o) q) (hshA : ∀ o,
      SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) (A o)) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    CKA.advantage (dhScheme Dh) Δgame tStarGame (Signed.advAvg oa fun o =>
      (Computational.Proofs.SessionCostedFig8.Bundles.compileCkaDFAtomic ℓ Pt C Dh encPt encT (idOf o) lam B0
      (SM.Construction.redCKAAuthDFShiftedPaperGenProg (q +
      1) B0 Δcka qep maxForwardJumps l tStarH tStar)).eval (fun _ => A o) ()) =
    CKA.advantage (dhScheme Dh) Δgame tStarGame (Signed.advAvg oa fun o =>
      Computational.Proofs.SessionCostedFig8.DFFsAtomicBSwapShifted.redCKAAuthDFShiftedPaperGen (dhScheme Dh)
      (rootPRNG C.F encPt) (lFS C protoSignalCodec ℓ encT (idOf o) maxForwardJumps) lam Δcka qep l tStarH tStar
      (A o)) := by
  intro B0
  have hDhEq : ∀ B, CKA.advantage (dhScheme Dh) Δgame tStarGame B = CKA.advantage (dhSchemeFb Dh) Δgame tStarGame B :=
    fun B => by
    rw [CKA.advantage_eq_boolDist, CKA.advantage_eq_boolDist,
      CryptoVerification.LibsignalSession.Fig8SchemeBridge.ckaBranch_dhSchemeFb_eq,
      CryptoVerification.LibsignalSession.Fig8SchemeBridge.ckaBranch_dhSchemeFb_eq]
  rw [Computational.Proofs.SessionCostedFig8.QuerySubsumes.ckaAdvantage_advAvg_congr (dhScheme Dh) Δgame tStarGame oa
    (fun o => Computational.Proofs.SessionCostedFig8.DFFsAtomicBSwapShifted.compileCkaDFAtomic_shiftedPaperGen_coinSimEquiv Dh encPt C ℓ hℓ encT (idOf o) lam Δcka qep q l tStarH tStar (A o) (hqA o)),
    hDhEq, CKA.advantage_eq_boolDist, CKA.advantage_eq_boolDist, Signed.ckaBranch_avg, Signed.ckaBranch_avg,
      Signed.ckaBranch_avg, Signed.ckaBranch_avg]
  have hBr : ∀ b : Bool, (oa >>= fun o =>
    CKA.branch (dhSchemeFb Dh) Δgame tStarGame b
    (Computational.Proofs.SessionCostedFig8.DFFsAtomicBSwapShifted.redCKAAuthDFShiftedPaperGen (dhSchemeFb Dh)
    (rootPRNG C.F encPt) (fsAtomicB C ℓ encT (idOf o) B0) lam Δcka qep l tStarH tStar (A o))) =
      (oa >>= fun o =>
        CKA.branch (dhScheme Dh) Δgame tStarGame b
        (Computational.Proofs.SessionCostedFig8.DFFsAtomicBSwapShifted.redCKAAuthDFShiftedPaperGen (dhScheme Dh)
        (rootPRNG C.F encPt) (lFS C protoSignalCodec ℓ encT (idOf o) maxForwardJumps) lam Δcka qep l tStarH tStar
        (A o))) := fun b =>
    bind_congr fun o =>
      Computational.Proofs.SessionCostedFig8.DFFsAtomicBSwapShifted.ckaBranch_authSimDFShiftedPaperGen_atomic_eq
      Dh encPt C ℓ encT (idOf o) lam B0 q Δgame tStarGame Δcka qep l tStarH tStar b (Nat.le_refl _) (A o) q
      (hqA o) (Nat.le_refl q) (hshA o)
  rw [hBr true, hBr false]

private theorem compilePrngDFAtomic_shiftedPaperGen_mix_advantage {α : Type}
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (C : Crypto) (ℓ : ℕ) (hℓ : ℓ < 10 ^ 6)
    (encT : Pt → PublicKey) (oa : ProbComp α) (idOf : α → Party →
      IdentityKey) (lam : Pt) (Δcka qep q l t : ℕ) (useSafeCh : Bool)
    (A : α → DeliverForge.AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (hqA : ∀ o, DeliverForge.MakesAtMostQueriesDF (A o) q) (hshA : ∀ o,
      SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) (A o)) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    PRFPRNG.advantage (rootPRNG C.F encPt) (Signed.advAvg oa fun o =>
      (Computational.Proofs.SessionCostedFig8.Bundles.compilePrngDFAtomic ℓ Pt C Dh encPt encT (idOf o) lam B0
      (SM.Construction.redPRNGAuthDFShiftedPaperGenProg (q +
      1) B0 Δcka qep maxForwardJumps l t useSafeCh)).eval (fun _ => A o) ()) =
    PRFPRNG.advantage (rootPRNG C.F encPt) (Signed.advAvg oa fun o =>
      DeliverForge.redPRNGAuthDFShiftedPaperGen (dhScheme Dh) (rootPRNG C.F encPt)
      (lFS C protoSignalCodec ℓ encT (idOf o) maxForwardJumps) lam Δcka qep l t useSafeCh (A o)) := by
  intro B0
  rw [Computational.Proofs.SessionCostedFig8.QuerySubsumes.prngAdvantage_advAvg_congr (rootPRNG C.F encPt) oa (fun o =>
    Computational.Proofs.SessionCostedFig8.DFFsAtomicBSwapShifted.compilePrngDFAtomic_shiftedPaperGen_coinSimEquiv
    Dh encPt C ℓ hℓ encT (idOf o) lam Δcka qep q l t useSafeCh (A o)),
    PRFPRNG.advantage_eq_boolDist, PRFPRNG.advantage_eq_boolDist, Signed.prngBranch_avg, Signed.prngBranch_avg,
      Signed.prngBranch_avg, Signed.prngBranch_avg]
  have hBr : ∀ b : Bool, (oa >>= fun o =>
    PRFPRNG.branch (rootPRNG C.F encPt) b ((SM.Construction.redPRNGAuthDFShiftedPaperGenProg (q +
    1) B0 Δcka qep maxForwardJumps l t useSafeCh : CostedReduction
    (Computational.Proofs.SessionCostedFig8.Bundles.fig8CkaOpsShallow ℓ Pt C Dh encPt encT (idOf o) lam B0)
    (PRFPRNG.prngIface (BitVec 256) (CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256)
    (BitVec 256) (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ ×
    LibsignalCiphertextWithSalt32) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt)
    ($ᵗ (BitVec 256))) _ _ .unit .unit .bool .bool).eval (fun _ => A o) ())) =
      (oa >>= fun o =>
        PRFPRNG.branch (rootPRNG C.F encPt) b
        (DeliverForge.redPRNGAuthDFShiftedPaperGen (dhScheme Dh) (rootPRNG C.F encPt) (lFS C protoSignalCodec ℓ encT
        (idOf o) maxForwardJumps) lam Δcka qep l t useSafeCh (A o))) := fun b =>
    bind_congr fun o => by
      have hms : maxForwardJumps = (fsAtomicB C ℓ encT (idOf o) B0).maxSkip := rfl
      rw [hms, Computational.Proofs.WordRAM.Form1.Composition.SessionMixPRNG.redPRNGAuthDFShiftedPaperProg_branch_eval_vr (dhSchemeFb Dh) (rootPRNG C.F encPt) (fsAtomicB C ℓ encT (idOf o) B0) (q + 1) B0 q Δcka qep l t useSafeCh rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (Computational.Proofs.SessionCostedFig8.BundlesEval.hooksPRNG_vrInv_fsAtomicB Dh encPt C ℓ encT
          (idOf o) B0 ⟨useSafeCh, some (l - 1),
          t⟩) (SM.Engine.RSReach.init ((aeadAtomic C ℓ encT (idOf o)).movePubPartToAD (lPubOf protoSignalCodec))
          (lChainPRG C.F) maxForwardJumps)
        (fun _ _ _ _ _ _ hVR hrec =>
          (Computational.Proofs.SessionCostedFig8.BundlesEval.fsAtomicB_receive_rsReach C ℓ encT
          (idOf o) B0 q hVR hrec).1) (Nat.le_refl _) (Nat.mul_le_mul (Nat.le_succ q) (Nat.le_succ q)) (A o) q
          (hqA o) (Nat.le_refl q) b]
      exact congrArg (PRFPRNG.branch (rootPRNG C.F encPt) b)
        (Computational.Proofs.SessionCostedFig8.DFFsAtomicBSwapShifted.redPRNGAuthDFShiftedPaperGen_atomic_eq
        Dh encPt C ℓ encT (idOf o) lam B0 q Δcka qep l t useSafeCh (Nat.le_refl _) (A o) q (hqA o) (Nat.le_refl q)
        (hshA o))
  rw [hBr true, hBr false]

private theorem evalDist_bind_true_mono {α : Type} (oa : ProbComp α) (f g : α → ProbComp Bool) (h : ∀ o,
    𝒟[f o] {true} ≤ 𝒟[g o] {true}) :
    𝒟[oa >>= f] {true} ≤ 𝒟[oa >>= g] {true} := by
  let _ : MeasurableSpace α := ⊤
  have _ : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  rw [evalDist_bind_of_discrete, evalDist_bind_of_discrete,
    Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
    Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable]
  exact lintegral_mono h

private theorem evalDist_bind_true_le_add {α : Type} (oa : ProbComp α) (f g₁ g₂ : α → ProbComp Bool) (h : ∀ o,
    𝒟[f o] {true} ≤ 𝒟[g₁ o] {true} + 𝒟[g₂ o] {true}) :
    𝒟[oa >>= f] {true} ≤ 𝒟[oa >>= g₁] {true} + 𝒟[oa >>= g₂] {true} := by
  let _ : MeasurableSpace α := ⊤
  have _ : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  rw [evalDist_bind_of_discrete, evalDist_bind_of_discrete, evalDist_bind_of_discrete,
    Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
      Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
      Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
      ← lintegral_add_left Measurable.of_discrete]
  exact lintegral_mono h

private theorem mix_three_hop_le {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (oa : ProbComp α) (adv : α → ℝ≥0∞) (cT cF pT pF loc : α → ProbComp Bool)
    (h9 : ∀ o, adv o ≤ 𝒟[cF o] {true}) (h10 : ∀ o, 𝒟[cT o] {true} ≤ 𝒟[pF o] {true}) (h11 : ∀ o,
      𝒟[pT o] {true} ≤ 𝒟[loc o] {true}) :
    (∫⁻ o, adv o ∂𝒟[oa]) ≤ 𝒟[oa >>= cT].boolDist 𝒟[oa >>= cF] + 𝒟[oa >>= pT].boolDist 𝒟[oa >>= pF] +
      𝒟[oa >>= loc] {true} := by
  have hc' : 𝒟[oa >>= cF] {true} ≤ 𝒟[oa >>= cT] {true} + 𝒟[oa >>= cT].boolDist 𝒟[oa >>= cF] := by
    rw [Measure.boolDist_comm]
    exact Measure.apply_true_le_add_boolDist _ _
  have hp' : 𝒟[oa >>= pF] {true} ≤ 𝒟[oa >>= pT] {true} + 𝒟[oa >>= pT].boolDist 𝒟[oa >>= pF] := by
    rw [Measure.boolDist_comm]
    exact Measure.apply_true_le_add_boolDist _ _
  have h9' : (∫⁻ o, adv o ∂𝒟[oa]) ≤ 𝒟[oa >>= cF] {true} := by
    rw [evalDist_bind_of_discrete, Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable]
    exact lintegral_mono h9
  calc (∫⁻ o, adv o ∂𝒟[oa]) ≤ 𝒟[oa >>= cF] {true} := h9'
    _ ≤ 𝒟[oa >>= cT] {true} + 𝒟[oa >>= cT].boolDist 𝒟[oa >>= cF] := hc'
    _ ≤ (𝒟[oa >>= pT] {true} + 𝒟[oa >>= pT].boolDist 𝒟[oa >>= pF]) + 𝒟[oa >>= cT].boolDist 𝒟[oa >>= cF] :=
      add_le_add ((evalDist_bind_true_mono oa cT pF h10).trans hp') le_rfl
    _ ≤ (𝒟[oa >>= loc] {true} + 𝒟[oa >>= pT].boolDist 𝒟[oa >>= pF]) + 𝒟[oa >>= cT].boolDist 𝒟[oa >>= cF] :=
      add_le_add (add_le_add (evalDist_bind_true_mono oa pT loc h11) le_rfl) le_rfl
    _ = _ := by ac_rfl

private theorem cka_branch_true_redCKAAuthDFPaperBucket_mix_le_sum_prng_add_local
    {α : Type} (Z : Crypto) {ℓ : ℕ} (Dh : DHFun (BitVec 256) Pt) (hDh : Dh.Commutes)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (oa : ProbComp α) (idOf : α → Party → IdentityKey) (lam : Pt)
    (qep : ℕ) (tL : Option ℕ) (par : Bool) (htH : healEpoch tL ≤ (qep + 1) + 1)
    (A : α → DeliverForge.AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)) :
    𝒟[oa >>= fun o =>
      CKA.branch (dhScheme Dh) 1 (healEpoch tL) true
      (DeliverForge.redCKAAuthDFPaperBucket (dhScheme Dh) (rootPRNG Z.F encPt) (lFS Z protoSignalCodec ℓ encT
      (idOf o) 25000) lam 1 (qep + 1) tL par (A o))] {true} ≤
      (∑ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
        PRFPRNG.advantage (rootPRNG Z.F encPt) (Signed.advAvg oa fun o =>
        DeliverForge.redPRNGAuthDFPaperBucketPacked (dhScheme Dh) (rootPRNG Z.F encPt)
        (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) lam 1 (qep + 1) tL par t (A o))) +
      (𝒟[oa >>= fun o =>
        DeliverForge.localAuthDFPaperBucketMode (dhScheme Dh) (rootPRNG Z.F encPt)
        (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) lam 1 (qep + 1) true tL par (A o)] {true} +
       𝒟[oa >>= fun o =>
         DeliverForge.localAuthDFPaperBucketMode (dhScheme Dh) (rootPRNG Z.F encPt)
         (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) lam 1 (qep + 1) false tL par (A o)] {true}) := by
  let _ : MeasurableSpace α := ⊤
  have _ : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  let cka := dhScheme Dh
  let prng := rootPRNG Z.F encPt
  let fs := fun o => lFS Z protoSignalCodec ℓ encT (idOf o) 25000; let N := qep + 1
  have hc : cka.Correct := dhScheme_correct Dh hDh
  let B_main : ℕ → _ := fun t => Signed.advAvg oa fun o =>
    DeliverForge.redPRNGAuthDFPaperBucketMain cka prng (fs o) lam 1 N tL par t (A o)
  let B_forged : ℕ → _ := fun t => Signed.advAvg oa fun o =>
    DeliverForge.redPRNGAuthDFPaperBucketForgedHdr cka prng (fs o) lam 1 N tL par t (A o)
  let L_main : ℕ → ℝ≥0∞ := fun t =>
    𝒟[oa >>= fun o => DeliverForge.localAuthDFPaperBucketMainLcEq cka prng (fs o) lam 1 N tL par (some t) (A o)] {true}
  have hSplit : 𝒟[oa >>= fun o =>
    CKA.branch cka 1 (healEpoch tL) true (DeliverForge.redCKAAuthDFPaperBucket cka prng (fs o) lam 1 N tL par (A o))]
    {true} ≤
      𝒟[PRFPRNG.branch prng false (B_main (healEpoch tL))] {true} +
        𝒟[PRFPRNG.branch prng false (B_forged (healEpoch tL))] {true} := by
    rw [Signed.prngBranch_avg, Signed.prngBranch_avg]
    exact evalDist_bind_true_le_add oa _ _ _ fun o =>
      DeliverForge.cka_branch_true_redCKAAuthDFPaperBucket_le_main_add_forgedHdr cka prng (fs o) lam 1 N hc tL par (A o)
  set a := healEpoch tL; set k := (N + 1) - a; have hak : a + k = N + 1 := Nat.add_sub_of_le htH; have hak1 : a +
    k + 1 = N + 2 := by
    omega
  have hMain : 𝒟[PRFPRNG.branch prng false (B_main a)] {true} ≤ (∑ t ∈ Finset.Ico a (N + 1),
    PRFPRNG.advantage prng (B_main t)) +
    𝒟[oa >>= fun o => DeliverForge.localAuthDFPaperBucketMode cka prng (fs o) lam 1 N true tL par (A o)] {true} := by
    have hTel := DeliverForge.T1_telescope prng B_main L_main a k fun t ht1 ht2 => by
      dsimp only [B_main, L_main]
      rw [Signed.prngBranch_avg, Signed.prngBranch_avg]
      exact evalDist_bind_true_le_add oa _ _ _ fun o =>
        DeliverForge.T1_step cka prng (fs o) lam 1 N tL par t ht1 (by omega) (A o)
    rw [hak1, hak] at hTel
    have hTop : 𝒟[PRFPRNG.branch prng true (B_main (N + 1))] {true} ≤ L_main (N + 1) +
      𝒟[oa >>= fun o =>
      DeliverForge.localAuthDFPaperBucketMainLcEq cka prng (fs o) lam 1 N tL par none (A o)] {true} := by
      dsimp only [B_main, L_main]
      rw [Signed.prngBranch_avg]
      exact evalDist_bind_true_le_add oa _ _ _ fun o => DeliverForge.T1_top cka prng (fs o) lam 1 N tL par htH (A o)
    have hSumLc : (∑ t ∈ Finset.Ico a (N + 1),
      L_main t) + (L_main (N + 1) + 𝒟[oa >>= fun o =>
      DeliverForge.localAuthDFPaperBucketMainLcEq cka prng (fs o) lam 1 N tL par none (A o)] {true}) ≤
      𝒟[oa >>= fun o => DeliverForge.localAuthDFPaperBucketMain cka prng (fs o) lam 1 N tL par (A o)] {true} := by
      rw [← add_assoc, ← Finset.sum_Ico_succ_top htH]
      have hSumInt : (∑ t ∈ Finset.Ico a (N + 2), L_main t) = ∫⁻ o, (∑ t ∈ Finset.Ico a (N + 2),
        𝒟[DeliverForge.localAuthDFPaperBucketMainLcEq cka prng (fs o) lam 1 N tL par (some t) (A o)]
        {true}) ∂𝒟[oa] := by
        dsimp only [L_main]
        simp_rw [evalDist_bind_of_discrete,
          Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable]
        exact (lintegral_finsetSum _ fun _ _ => Measurable.of_discrete).symm
      rw [hSumInt, evalDist_bind_of_discrete, evalDist_bind_of_discrete,
        Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
        Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
        ← lintegral_add_left Measurable.of_discrete]
      exact lintegral_mono fun o => DeliverForge.T1_sum_lcEq_add_none_le cka prng (fs o) lam 1 N tL par a (N + 2) (A o)
    rw [show (∑ t ∈ Finset.Ico a (N + 2), PRFPRNG.advantage prng (B_main t)) = ∑ t ∈ Finset.Ico a (N + 1),
      PRFPRNG.advantage prng (B_main t) by
      rw [show N + 2 = (N + 1) + 1 by omega, Finset.sum_Ico_succ_top htH, Stage2BucketPRNGPackedBridge.prng_advantage_advAvg_eq_zero_of_forall_zero prng oa _ (fun o => DeliverForge.prng_advantage_redPRNGAuthDFPaperBucketMain_top_eq_zero cka prng (fs o) lam 1 N tL par (A o)), add_zero]] at hTel
    exact (hTel.trans (add_le_add le_rfl hTop)).trans ((le_of_eq (add_assoc _ _ _)).trans (add_le_add le_rfl hSumLc))
  have hForged : 𝒟[PRFPRNG.branch prng false (B_forged a)] {true} ≤ (∑ t ∈ Finset.Ico a (N + 2),
    PRFPRNG.advantage prng (B_forged t)) +
    𝒟[oa >>= fun o => DeliverForge.localAuthDFPaperBucketMode cka prng (fs o) lam 1 N false tL par (A o)] {true} := by
    have hTel := DeliverForge.prng_ico_telescope prng B_forged a k fun t ht1 ht2 => by
      dsimp only [B_forged]
      rw [Signed.prngBranch_avg, Signed.prngBranch_avg]
      exact evalDist_bind_true_mono oa _ _ fun o =>
        DeliverForge.prng_branch_true_redPRNGAuthDFPaperBucketForgedHdr_le_succ_false cka prng
        (fs o) lam 1 N tL par t ht1 (by omega) (A o)
    rw [hak1, hak] at hTel
    exact hTel.trans
      (add_le_add le_rfl
      (by dsimp only [B_forged]; rw [Signed.prngBranch_avg]; exact evalDist_bind_true_mono oa _ _ fun o => DeliverForge.prng_branch_true_redPRNGAuthDFPaperBucketForgedHdr_top_le_local cka prng (fs o) lam 1 N tL par htH (A o)))
  have hPack := DeliverForge.sum_ico_forged_add_main_eq_bucketSlotPacked (by omega : 4 ≤ 3 + 1) tL par N (fun t0 =>
    PRFPRNG.advantage prng (B_forged t0)) (fun t0 => PRFPRNG.advantage prng (B_main t0))
    (fun t0 _ hInact => Stage2BucketPRNGPackedBridge.prng_advantage_advAvg_eq_zero_of_forall_zero prng oa _ fun o =>
      DeliverForge.prng_advantage_redPRNGAuthDFPaperBucketForgedHdr_eq_zero_of_inactive cka prng
      (fs o) lam 1 N tL par t0 hInact (A o))
    (fun t0 _ hInact => Stage2BucketPRNGPackedBridge.prng_advantage_advAvg_eq_zero_of_forall_zero prng oa _ fun o =>
      DeliverForge.prng_advantage_redPRNGAuthDFPaperBucketMain_eq_zero_of_inactive cka prng
      (fs o) lam 1 N tL par t0 hInact (A o))
  rw [show (∑ t ∈ Finset.Ico a (N + 2),
    if DeliverForge.bucketSlotIsMain (3 + 1) tL par t then
    PRFPRNG.advantage prng (B_main (DeliverForge.bucketSlotEpoch (3 + 1) tL par t)) else
    PRFPRNG.advantage prng (B_forged (DeliverForge.bucketSlotEpoch (3 + 1) tL par t))) =
      ∑ t ∈ Finset.Ico a (N + 2), PRFPRNG.advantage prng (Signed.advAvg oa fun o =>
        DeliverForge.redPRNGAuthDFPaperBucketPacked cka prng (fs o) lam 1 N tL par t
        (A o)) from Finset.sum_congr rfl fun t
        _ => by unfold DeliverForge.redPRNGAuthDFPaperBucketPacked DeliverForge.redPRNGAuthDFPaperBucketSplit; split_ifs <;> rfl] at hPack
  refine (hSplit.trans (add_le_add hMain hForged)).trans (le_of_eq ?_)
  rw [← hPack]
  ac_rfl

/-- Mixture (`oa : ProbComp α`) counterpart of `forgeStage2CellBucketSumPaper_le_v1SessionRedsPaper_dfAdv`:
bounds `∫⁻ o, forgeStage2CellBucketSumPaper ... ∂𝒟[oa]` with `prefixAdvAvg` and `fsAeadAuthMixtureCompBound` inside every leaf advantage. -/
theorem forgeStage2CellBucketSumPaper_mix_le_v1SessionRedsPaper_dfAdv
    {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (Z : Crypto) (K : MlKem) (hD : ∀ k x, Z.D k (Z.E k x) = x) {ℓ : ℕ} (hℓ : ℓ < 10 ^ 6)
    (Dh : DHFun (BitVec 256) Pt) (hDh : Dh.Commutes) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey →
      Option Pt)
    (hinj : Function.Injective encT) (hdum : ∀ T,
      encT T ≠ dummyKey) (oa : ProbComp α) (ida idb : α → IdentityKey) (lam : Pt) (qep q : ℕ) (hq32 : 2 * (q +
      1) + 25002 < 2 ^ 32)
    (dfAdv : α → DeliverForge.AdversaryDF (LibsignalSim.Fig8St Pt) (LibsignalMsgPublicPart ×
      Plain ℓ) (BitVec 256) (LibsignalSim.Fig8C Pt))
    (hq_df : ∀ o, DeliverForge.MakesAtMostQueriesDF (dfAdv o) q) (hsh_df : ∀ o,
      SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) (dfAdv o)) (hg_df : ∀ o,
      GuardedSMDFShort (dfAdv o)) :
    let qR := min (2 * q) (q + 2)
    let R := fun o => v1SessionRedsPaper ℓ Z K (ida o) (idb o) Dh encPt encT decT lam qep q
    let challAdvDF := fun o => DeliverForge.challSimDF'Paper (2 + 1) (qep + 1) (dfAdv o)
    (∫⁻ o, forgeStage2CellBucketSumPaper (lFig8 Dh encPt Z protoSignalCodec ℓ encT (idsOf (ida o)
      (idb o)) 25000 lam) qep DeliverForge.sameHdrScheme (challAdvDF o) ∂𝒟[oa]) ≤
    (∑ t ∈ Finset.Ico 2 ((qep + 1) + 2), let tL : Option ℕ := some (t - 2)
      (CKA.advantage (dhScheme Dh) 1 (healEpoch tL) (prefixAdvAvg oa fun o => ((R o).B_cka tL t).eval (fun _ => challAdvDF o) ()) +
       PRFPRNG.advantage (rootPRNG Z.F encPt) (prefixAdvAvg oa fun o => ((R o).B_prng tL t).eval (fun _ =>
         challAdvDF o) ()) +
       (∑ j ∈ Finset.range q, CryptoVerification.E2E.fsAeadAuthMixtureCompBound Z protoSignalCodec ℓ oa qR (fun o => (R o).fs) (fun stage la o => ((R o).B_fs stage la j tL t).eval (fun _ => challAdvDF o) ())) + 4 * CryptoVerification.LibsignalSession.macForgeryTerm Z q)) +
    (∑ t ∈ Finset.Ico 3 ((qep + 1) + 2), let tL : Option ℕ := some (t - 3)
      (CKA.advantage (dhScheme Dh) 1 (healEpoch tL) (prefixAdvAvg oa fun o => ((R o).B_cka tL t).eval (fun _ => challAdvDF o) ()) +
       PRFPRNG.advantage (rootPRNG Z.F encPt) (prefixAdvAvg oa fun o => ((R o).B_prng tL t).eval (fun _ =>
         challAdvDF o) ()) +
       (∑ j ∈ Finset.range q, CryptoVerification.E2E.fsAeadAuthMixtureCompBound Z protoSignalCodec ℓ oa qR (fun o => (R o).fs) (fun stage la o => ((R o).B_fs stage la j tL t).eval (fun _ => challAdvDF o) ())) + 4 * CryptoVerification.LibsignalSession.macForgeryTerm Z q)) +
    (∑ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∑ par ∈ ({false, true} : Finset Bool),
      (CKA.advantage (dhScheme Dh) 1 (healEpoch tL) (prefixAdvAvg oa fun o => ((R o).B_cka_u tL par).eval (fun _ =>
        challAdvDF o) ()) +
       (∑ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
         (PRFPRNG.advantage (rootPRNG Z.F encPt) (prefixAdvAvg oa fun o => ((R o).B_prng_u tL par t).eval (fun _ =>
         challAdvDF o) ()) +
         (∑ j ∈ Finset.range q,
           CryptoVerification.E2E.fsAeadAuthMixtureCompBound Z protoSignalCodec ℓ oa qR (fun o =>
           (R o).fs) (fun stage la o => ((R o).B_fs_u stage la j tL par t).eval (fun _ => challAdvDF o) ())))) +
           4 * CryptoVerification.LibsignalSession.macForgeryTerm Z q)) := by
  intro qR R challAdvDF
  let idOf : α → Party → IdentityKey := fun o => idsOf (ida o) (idb o)
  have hq32' : 2 * q + 25002 < 2 ^ 32 := by omega
  have hc : (dhScheme Dh).Correct := dhScheme_correct Dh hDh
  have hq_ch := fun o => challSimDF'Paper_queries (2 + 1) (qep + 1) (dfAdv o) (hq_df o)
  have hsh_ch := fun o => challSimDF'Paper_sendOk (2 + 1) (qep + 1) _ (dfAdv o) (hsh_df o)
  have hg_ch := fun o => challSimDF'Paper_guardedSMDFShort (2 + 1) (qep + 1) (dfAdv o) (hg_df o)
  have hRfs : (fun o => (R o).fs) = (fun o => fsCostedRedsInst Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) qR) :=
    rfl
  unfold forgeStage2CellBucketSumPaper
  rw [lintegral_add_left Measurable.of_discrete, lintegral_add_left Measurable.of_discrete,
    lintegral_finsetSum _ (fun _ _ => Measurable.of_discrete), lintegral_finsetSum _ (fun _ _ =>
    Measurable.of_discrete), lintegral_finsetSum _ (fun _ _ => Measurable.of_discrete)]
  refine add_le_add (add_le_add (Finset.sum_le_sum fun t ht => ?_) (Finset.sum_le_sum fun t ht =>
    ?_)) (Finset.sum_le_sum fun tL htL => ?_)
  · dsimp only []
    have ht2 : 2 ≤ t := (Finset.mem_Ico.mp ht).1
    have hheal : healEpoch (some (t - 2)) = (t - 1) + 1 := by simp only [healEpoch]; omega
    have h12 : (∫⁻ o,
      DeliverForge.forgeGuessedAdvantageShiftedDir2Paper (lFig8 Dh encPt Z protoSignalCodec ℓ encT (idOf o) 25000 lam)
      (qep + 1) DeliverForge.sameHdrScheme (t - 1) t (challAdvDF o) ∂𝒟[oa]) ≤
        CKA.advantage (dhScheme Dh) 1 (healEpoch (some (t - 2))) (Signed.advAvg oa fun o =>
          DeliverForge.redCKAAuthDFShiftedDir2Paper (dhScheme Dh) (rootPRNG Z.F encPt)
          (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) lam (qep + 1) (t - 1) t (challAdvDF o)) +
        PRFPRNG.advantage (rootPRNG Z.F encPt) (Signed.advAvg oa fun o =>
          DeliverForge.redPRNGAuthDFShiftedDir2Paper (dhScheme Dh) (rootPRNG Z.F encPt)
          (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) lam (qep + 1) (t - 1) t (challAdvDF o)) +
        𝒟[oa >>= fun o =>
          DeliverForge.localAuthDFShiftedDir2Paper (dhScheme Dh) (rootPRNG Z.F encPt)
          (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) lam 0 (qep +
          1) (t - 1) (some ((t - 1) - 1)) t (challAdvDF o)] {true} := by
      rw [CKA.advantage_eq_boolDist, PRFPRNG.advantage_eq_boolDist, Signed.ckaBranch_avg, Signed.ckaBranch_avg,
        Signed.prngBranch_avg, Signed.prngBranch_avg]
      exact mix_three_hop_le oa _ _ _ _ _ _
        (fun o => by rw [hheal, ← show (t - 1) + 1 = t by omega]; exact DeliverForge.lemma9_df_shifted_dir2_paper (dhScheme Dh) (rootPRNG Z.F encPt) (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) lam (qep + 1) (t - 1) hc (by omega) (challAdvDF o) (DeliverForge.noBadCoinsDF_challSimDF'Paper (2 + 1) (qep + 1) (dfAdv o)))
        (fun o => by rw [hheal]; exact DeliverForge.lemma10_df_shifted_dir2_paper (dhScheme Dh) (rootPRNG Z.F encPt) (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) lam (qep + 1) (t - 1) t (by omega) (challAdvDF o))
        (fun o => DeliverForge.branch_redPRNGAuthDFShiftedDir2Paper_le_localAuthDFShiftedDir2Paper (dhScheme Dh)
          (rootPRNG Z.F encPt) (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) lam (qep + 1) (t - 1) t (challAdvDF o))
    have hcka := compileCkaDFAtomic_shiftedPaperGen_mix_advantage Dh encPt Z ℓ hℓ encT oa idOf lam 1
      (healEpoch (some (t - 2))) 0 (qep + 1) q (t - 1) 0 t challAdvDF hq_ch hsh_ch
    have hprng := compilePrngDFAtomic_shiftedPaperGen_mix_advantage Dh encPt Z ℓ hℓ encT oa idOf lam 0 (qep +
      1) q (t - 1) t false challAdvDF hq_ch hsh_ch
    simp_rw [fun o =>
      Computational.Proofs.SessionCostedFig8.DFFsAtomicBSwapShifted.redCKAAuthDFShiftedPaperGen_zero (dhScheme Dh)
      (rootPRNG Z.F encPt) (lFS Z protoSignalCodec ℓ encT (idOf o) maxForwardJumps) lam (qep +
      1) (t - 1) t (challAdvDF o)] at hcka
    simp_rw [fun o =>
      DeliverForge.redPRNGAuthDFShiftedPaperGen_false (dhScheme Dh) (rootPRNG Z.F encPt)
      (lFS Z protoSignalCodec ℓ encT (idOf o) maxForwardJumps) lam (qep + 1) (t - 1) t (challAdvDF o)] at hprng
    have hcka_prog : ∀ o, ((R o).B_cka (some (t - 2)) t) =
      Computational.Proofs.SessionCostedFig8.Bundles.compileCkaDFAtomic ℓ Pt Z Dh encPt encT (idOf o) lam ((q +
      1) * (maxForwardJumps + 1)) (SM.Construction.redCKAAuthDFShiftedPaperGenProg (q + 1) ((q +
      1) * (maxForwardJumps + 1)) 0 (qep + 1) maxForwardJumps (t - 1) 0 t) := fun o => by
      simp only [R, idOf, v1SessionRedsPaper,
        Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper.redCKAAuthDFCasePaperAtomicProg, ht2, and_self,
        ↓reduceIte]
    have hprng_prog : ∀ o, ((R o).B_prng (some (t - 2)) t) =
      Computational.Proofs.SessionCostedFig8.Bundles.compilePrngDFAtomic ℓ Pt Z Dh encPt encT (idOf o) lam ((q +
      1) * (maxForwardJumps + 1)) (SM.Construction.redPRNGAuthDFShiftedPaperGenProg (q + 1) ((q +
      1) * (maxForwardJumps + 1)) 0 (qep + 1) maxForwardJumps (t - 1) t false) := fun o => by
      simp only [R, idOf, v1SessionRedsPaper,
        Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper.redPRNGAuthDFCasePaperAtomicProg, ht2, and_self,
        ↓reduceIte]
    change _ ≤ CKA.advantage (dhScheme Dh) 1 (healEpoch (some (t - 2))) (Signed.advAvg oa fun o =>
      ((R o).B_cka (some (t - 2)) t).eval (fun _ => challAdvDF o) ()) +
      PRFPRNG.advantage (rootPRNG Z.F encPt) (Signed.advAvg oa fun o => ((R o).B_prng (some (t - 2)) t).eval (fun _ =>
      challAdvDF o) ()) + _ + _
    simp_rw [hcka_prog, hprng_prog]
    rw [hcka, hprng, hRfs]
    exact h12.trans ((add_le_add le_rfl
      (Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNERedsHop3B1.localAuthDFShiftedDir2Paper_mix_le_casePaperAtomic_sum_min ℓ Z Dh hD encPt encT hinj hdum oa ida idb lam hℓ q qep t hq32' ht challAdvDF hq_ch hsh_ch hg_ch)).trans (le_of_eq (add_assoc _ _ _).symm))
  · dsimp only []
    have ht3 : 3 ≤ t := (Finset.mem_Ico.mp ht).1
    have hheal : healEpoch (some (t - 3)) = (t - 2) + 1 := by simp only [healEpoch]; omega
    have hne2 : ¬ (2 ≤ t ∧ (some (t - 3) : Option ℕ) = some (t - 2)) := fun ⟨_, hEq⟩ => by
      have := Option.some.inj hEq
      omega
    have h12 : (∫⁻ o,
      DeliverForge.forgeGuessedAdvantageShiftedPaper (lFig8 Dh encPt Z protoSignalCodec ℓ encT (idOf o) 25000 lam) (2 +
      1) (qep + 1) DeliverForge.sameHdrScheme (t - 2) t (challAdvDF o) ∂𝒟[oa]) ≤
        CKA.advantage (dhScheme Dh) 1 (healEpoch (some (t - 3))) (Signed.advAvg oa fun o =>
          DeliverForge.redCKAAuthDFShiftedPaper (dhScheme Dh) (rootPRNG Z.F encPt)
          (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) lam 1 (qep + 1) (t - 2) t (challAdvDF o)) +
        PRFPRNG.advantage (rootPRNG Z.F encPt) (Signed.advAvg oa fun o =>
          DeliverForge.redPRNGAuthDFShiftedPaper (dhScheme Dh) (rootPRNG Z.F encPt)
          (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) lam 1 (qep + 1) (t - 2) t (challAdvDF o)) +
        𝒟[oa >>= fun o =>
          DeliverForge.localAuthDFShiftedPaper (dhScheme Dh) (rootPRNG Z.F encPt)
          (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) lam 1 (qep +
          1) (t - 2) (some ((t - 2) - 1)) t (challAdvDF o)] {true} := by
      rw [CKA.advantage_eq_boolDist, PRFPRNG.advantage_eq_boolDist, Signed.ckaBranch_avg, Signed.ckaBranch_avg,
        Signed.prngBranch_avg, Signed.prngBranch_avg]
      exact mix_three_hop_le oa _ _ _ _ _ _
        (fun o => by rw [hheal]; exact DeliverForge.lemma9_df_shifted_paper (dhScheme Dh) (rootPRNG Z.F encPt) (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) lam (qep + 1) (t - 2) t hc (by omega) (challAdvDF o) (DeliverForge.noBadCoinsDF_challSimDF'Paper (2 + 1) (qep + 1) (dfAdv o)))
        (fun o => by rw [hheal]; exact DeliverForge.lemma10_df_shifted_paper (dhScheme Dh) (rootPRNG Z.F encPt) (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) lam 1 (qep + 1) (t - 2) t (by omega) (challAdvDF o))
        (fun o => DeliverForge.branch_redPRNGAuthDFShiftedPaper_le_localAuthDFShiftedPaper (dhScheme Dh)
          (rootPRNG Z.F encPt) (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) lam 1 (qep + 1) (t - 2) t (challAdvDF o))
    have hcka := compileCkaDFAtomic_shiftedPaperGen_mix_advantage Dh encPt Z ℓ hℓ encT oa idOf lam 1
      (healEpoch (some (t - 3))) 1 (qep + 1) q (t - 2) t t challAdvDF hq_ch hsh_ch
    have hprng := compilePrngDFAtomic_shiftedPaperGen_mix_advantage Dh encPt Z ℓ hℓ encT oa idOf lam 1 (qep +
      1) q (t - 2) t true challAdvDF hq_ch hsh_ch
    simp_rw [fun o =>
      Computational.Proofs.SessionCostedFig8.DFFsAtomicBSwapShifted.redCKAAuthDFShiftedPaperGen_one (dhScheme Dh)
      (rootPRNG Z.F encPt) (lFS Z protoSignalCodec ℓ encT (idOf o) maxForwardJumps) lam (qep +
      1) (t - 2) t (challAdvDF o)] at hcka
    simp_rw [fun o =>
      DeliverForge.redPRNGAuthDFShiftedPaperGen_true (dhScheme Dh) (rootPRNG Z.F encPt)
      (lFS Z protoSignalCodec ℓ encT (idOf o) maxForwardJumps) lam 1 (qep + 1) (t - 2) t (challAdvDF o)] at hprng
    have hcka_prog : ∀ o, ((R o).B_cka (some (t - 3)) t) =
      Computational.Proofs.SessionCostedFig8.Bundles.compileCkaDFAtomic ℓ Pt Z Dh encPt encT (idOf o) lam ((q +
      1) * (maxForwardJumps + 1)) (SM.Construction.redCKAAuthDFShiftedPaperGenProg (q + 1) ((q +
      1) * (maxForwardJumps + 1)) 1 (qep + 1) maxForwardJumps (t - 2) t t) := fun o => by
      simp only [R, idOf, v1SessionRedsPaper,
        Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper.redCKAAuthDFCasePaperAtomicProg, hne2, ht3,
        and_self, ↓reduceIte]
    have hprng_prog : ∀ o, ((R o).B_prng (some (t - 3)) t) =
      Computational.Proofs.SessionCostedFig8.Bundles.compilePrngDFAtomic ℓ Pt Z Dh encPt encT (idOf o) lam ((q +
      1) * (maxForwardJumps + 1)) (SM.Construction.redPRNGAuthDFShiftedPaperGenProg (q + 1) ((q +
      1) * (maxForwardJumps + 1)) 1 (qep + 1) maxForwardJumps (t - 2) t true) := fun o => by
      simp only [R, idOf, v1SessionRedsPaper,
        Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper.redPRNGAuthDFCasePaperAtomicProg, hne2, ht3,
        and_self, ↓reduceIte]
    change _ ≤ CKA.advantage (dhScheme Dh) 1 (healEpoch (some (t - 3))) (Signed.advAvg oa fun o =>
      ((R o).B_cka (some (t - 3)) t).eval (fun _ => challAdvDF o) ()) +
      PRFPRNG.advantage (rootPRNG Z.F encPt) (Signed.advAvg oa fun o => ((R o).B_prng (some (t - 3)) t).eval (fun _ =>
      challAdvDF o) ()) + _ + _
    simp_rw [hcka_prog, hprng_prog]
    rw [hcka, hprng, hRfs]
    exact h12.trans ((add_le_add le_rfl
      (Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNERedsHop3B2.localAuthDFShiftedPaper_mix_le_casePaperAtomic_sum_min ℓ Z Dh hD encPt encT hinj hdum oa ida idb lam hℓ q qep t hq32' ht challAdvDF hq_ch hsh_ch hg_ch)).trans (le_of_eq (add_assoc _ _ _).symm))
  · rw [lintegral_finsetSum _ (fun _ _ => Measurable.of_discrete)]
    refine Finset.sum_le_sum fun par _ => ?_
    set D_b := Signed.advAvg oa fun o =>
      DeliverForge.redCKAAuthDFPaperBucket (dhScheme Dh) (rootPRNG Z.F encPt)
      (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) lam 1 (qep + 1) tL par (challAdvDF o)
    have h9_mix : (∫⁻ o,
      DeliverForge.forgeBucketAdvantagePaper (lFig8 Dh encPt Z protoSignalCodec ℓ encT (idOf o) 25000 lam) 1 (qep +
      1) DeliverForge.sameHdrScheme tL par (challAdvDF o) ∂𝒟[oa]) ≤
        CKA.advantage (dhScheme Dh) 1 (healEpoch tL) D_b +
          𝒟[oa >>= fun o =>
          CKA.branch (dhScheme Dh) 1 (healEpoch tL) true
          (DeliverForge.redCKAAuthDFPaperBucket (dhScheme Dh) (rootPRNG Z.F encPt) (lFS Z protoSignalCodec ℓ encT
          (idOf o) 25000) lam 1 (qep + 1) tL par (challAdvDF o))] {true} := by
      have h9 : (∫⁻ o,
        DeliverForge.forgeBucketAdvantagePaper (lFig8 Dh encPt Z protoSignalCodec ℓ encT (idOf o) 25000 lam) 1 (qep +
        1) DeliverForge.sameHdrScheme tL par (challAdvDF o) ∂𝒟[oa]) ≤
        𝒟[CKA.branch (dhScheme Dh) 1 (healEpoch tL) false D_b] {true} := by
        rw [Signed.ckaBranch_avg, evalDist_bind_of_discrete,
          Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable]
        exact lintegral_mono fun o =>
          DeliverForge.lemma9_df_paper_bucket (dhScheme Dh) (rootPRNG Z.F encPt)
          (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) lam 1 (qep + 1) hc Nat.one_pos tL par (challAdvDF o)
      have hb := Measure.apply_true_le_add_boolDist 𝒟[CKA.branch (dhScheme Dh) 1 (healEpoch tL) false D_b] 𝒟[CKA.branch
        (dhScheme Dh) 1 (healEpoch tL) true D_b]
      rw [Measure.boolDist_comm, ← CKA.advantage_eq_boolDist,
        add_comm (𝒟[CKA.branch (dhScheme Dh) 1 (healEpoch tL) true D_b] {true})] at hb
      exact h9.trans (by simpa only [D_b, Signed.ckaBranch_avg] using hb)
    have hcka_u := Computational.Proofs.HeadlineV1.Stage2BucketCKASwap.compileCkaDFAtomic_paperBucket_mix_advantage
      Dh encPt Z ℓ hℓ encT oa idOf lam (healEpoch tL) (qep + 1) q tL par challAdvDF hq_ch hsh_ch
    have hprng := cka_branch_true_redCKAAuthDFPaperBucket_mix_le_sum_prng_add_local Z Dh hDh encPt encT oa idOf
      lam qep tL par
      (Computational.Proofs.HeadlineV1.Stage2BucketPRNGSwap.admissibleLastLeakGuesses_four_healEpoch_le htL) challAdvDF
    have hprng_sum := Finset.sum_le_sum fun t (_ : t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2)) =>
      Stage2BucketPRNGPackedBridge.compilePrngDFAtomic_paperBucketPacked_mix_le_advantage_nereds Dh encPt Z ℓ
      hℓ encT oa idOf lam (qep + 1) q tL par t challAdvDF hq_ch hsh_ch
    have hfs := Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNERedsHop3Bucket.localAuthDFPaperBucket_mix_main_add_forgedHdr_le_B_fs_u_sum_min ℓ Z Dh hDh hD encPt encT hinj hdum oa ida idb lam hℓ q qep hq32' tL htL par challAdvDF hq_ch hsh_ch hg_ch
    change _ ≤ CKA.advantage (dhScheme Dh) 1 (healEpoch tL) (Signed.advAvg oa fun o =>
      ((R o).B_cka_u tL par).eval (fun _ => challAdvDF o) ()) +
      (∑ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
        (PRFPRNG.advantage (rootPRNG Z.F encPt) (Signed.advAvg oa fun o => ((R o).B_prng_u tL par t).eval (fun _ =>
        challAdvDF o) ()) +
        (∑ j ∈ Finset.range q,
          CryptoVerification.E2E.fsAeadAuthMixtureCompBound Z protoSignalCodec ℓ oa qR (fun o =>
          (R o).fs) (fun stage la o => ((R o).B_fs_u stage la j tL par t).eval (fun _ => challAdvDF o) ())))) +
          4 * CryptoVerification.LibsignalSession.macForgeryTerm Z q
    rw [hRfs]
    refine h9_mix.trans ?_
    rw [add_assoc]
    exact add_le_add (le_of_eq hcka_u.symm)
      (hprng.trans ((add_le_add hprng_sum hfs).trans (le_of_eq (by rw [← add_assoc, ← Finset.sum_add_distrib]; rfl))))

end PaperEvalBridges
end CryptoVerification.E2E

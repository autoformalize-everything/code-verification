/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.Dsl.DrSessionSim -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.SpqrSim -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.SpqrSimChain
import Computational.Proofs.E2E.Dsl.SpqrSimHist
public import Computational.Proofs.E2E.Dsl.SpqrSimRecv -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.SpqrSimSend -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.GRedBoundedOfBounds
import Computational.Proofs.ReductionDsl.SM.GameCosted
import Computational.Proofs.ReductionDsl.Soundness
import Computational.Proofs.Tactics.RdslBoundTactic

/-!
# Compositional Size Bounds for `SpqrSim` and `DrSessionSim`

Proves closed-form `ReductionDsl.Expr.size` and `ReductionDsl.Comp.size` upper bounds for the SPQR
V1 send/receive sub-programs, `DrSessionSim` state operations, Double Ratchet + SPQR V1 step
simulators, and the five `SM.oracleImplR` arm handlers.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Game.PromotedCostedReds.DrSessionSimSize

open OracleSpec OracleComp
open ReductionDsl (Sig Ty Ops Iface Expr Comp bits)
open CryptoGames.SM (posTy posSender posEpoch posIdx posEq orE boolEq leN maxN minN
  isSomeE otherE sendsInE pGet pSet maxAccGet maxAccSet healedByE maxOptE)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open CryptoVerification.E2E (Bytes serializedPartyAddresses)
open CryptoVerification.E2E.Costed (e2eSig e2eOps E2EPureOp GhostStT PlainT B U32 BV256 BV512 PK
  IdKey drSenderChainT drRecvChainT ghostPartsT recvResultT)
open Computational.Proofs.E2E.Dsl.SmReachInvParty (serializedPartyAddresses_length_le_128)
open Computational.Proofs.E2E.Dsl.TablesHonest (size_e2ePureOp size_e2eCryptoOp size_e2eCurveOp)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (bytesEqE recvResultRejE recvResultAccE
  smRWireE smRRecvE smRCorrE ratchetKeyAdmissibleE
  e2eRecTy e2eRecPos e2eRecMsg e2eRecComp e2eRecCt e2eRecMk e2eGsTy e2eGsSt e2eGsB e2eGsWin e2eGsEpoch
  e2eGsIdx e2eGsTL e2eGsTrans e2eGsChall e2eGsComp e2eGsMaxAcc e2eGsLeaks e2eGsCorrs e2eGsMk
  e2eGsSetWin e2eSafeChE e2eSafeInjE e2eLeakE e2eEpMgmtE e2eCompContainsE e2eChallContainsE
  e2eRecordE e2eDeleteE e2eAcceptE e2eTrivialE e2eCorrAllowedE e2eAfterCorrAllowedE e2eInWindowE
  e2eSendOKE e2eCorrOKE e2eInTransitE)
open Computational.Proofs.E2E.Dsl.SpqrSim (spqrDslHooks)
open Computational.Proofs.E2E.Dsl.SpqrSimChain (spqrNegotiateInitC spqrBraidSendC spqrBraidRecvC
  spqrChainFromVnC spqrChainAddEpochC spqrChainNextKeyC listDropExpr listGetExpr listSetExpr
  spqrEpochIdxExpr spqrResolveChainComp spqrAddEpochOptComp clearLinkSendNextExpr
  linksClearSendPrefixExpr spqrChainSendKeyComp)
open Computational.Proofs.E2E.Dsl.SpqrSimHist (spqrListRevExpr spqrPrevGetFuelExpr spqrPrevGetExpr
  spqrPrevGcFuelExpr spqrPrevGcExpr spqrKeyAdvanceStep spqrKeyAdvanceFuelComp
  spqrKeyAdvanceComp spqrDirKeyFwdComp spqrDirKeyComp spqrChainRecvKeyComp)
open Computational.Proofs.E2E.Dsl.SpqrSimSend (spqrRunSendChainComp spqrSendComp)
open Computational.Proofs.E2E.Dsl.SpqrSimRecv (spqrRecvGreaterComp spqrRecvPrepStateComp
  spqrRunRecvChainComp spqrRecvV1BodyComp spqrRecvComp)
open Computational.Proofs.E2E.Dsl.DrSessionSimHooks (gpIsB gpVer gpLocId gpRemId gpRk gpPrevCtr
  gpPend gpEp gpCEps gpSc gpRcs gpPqSt gpMk optBytes32LitE sendAddrsE expectedAddrsE
  sessionVersionEffE drop1BE pushEvict5E getDZero5E findChainWithIdx5E replaceFirstChain5E
  takeSkippedFromListE advanceSingleChainC)
open Computational.Proofs.E2E.Dsl.DrSessionSimSend (drSendPreE drSendPostE drSendC)
open Computational.Proofs.E2E.Dsl.DrSessionSimRecv (drRecvPreE drRecvDhStepE drRecvChainSetupE
  drRecvTakeSkippedE drRecvAfterAdvE drRecvConsumeC drRecvFinishE drReceiveC)
open Computational.Proofs.E2E.Dsl.DrSessionSim (E2ECoinSamplers e2eSamIfNec512C drTrArmC drChArmC
  drDlArmC drIjArmC drCrArmC)

section SizeBounds
set_option linter.unusedSectionVars false

/-! ## `SpqrSim` size bounds -/

section SpqrSimSize
variable {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
  {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T)

local notation "ESig" => e2eSig ℓ
local notation "EOps" => e2eOps ℓ P C K decT encT

private theorem csize_spqrChainSendKeyComp {Γ} (ch epoch) :
    (spqrChainSendKeyComp (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      I (Γ := Γ) ch epoch).size ≤ ch.size + epoch.size + 5000 := by
  rdsl_ub_step [spqrChainSendKeyComp, spqrChainNextKeyC, spqrEpochIdxExpr, linksClearSendPrefixExpr,
    clearLinkSendNextExpr, listDropExpr, listGetExpr, listSetExpr, E2EPureOp.opSize]
    using [size_e2ePureOp, size_e2eCryptoOp]
  simp only [List.length_nil]; omega

private theorem esize_spqrListRevExpr {Γ} {t : Ty ESig} (cap : ℕ)
    (dflt : Expr EOps Γ t) (l : Expr EOps Γ (.list t)) :
    (spqrListRevExpr cap dflt l).size ≤ dflt.size + l.size + 3 * bits cap + 450 := by
  rdsl_ub [spqrListRevExpr, E2EPureOp.opSize] using [size_e2ePureOp]

private theorem esize_spqrPrevGetExpr {Γ} (entries tail atIdx curCtr maxOoo) :
    (spqrPrevGetExpr (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      (Γ := Γ) entries tail atIdx curCtr maxOoo).size ≤
      entries.size + tail.size + atIdx.size + curCtr.size + maxOoo.size + 2250 := by
  rdsl_ub_step [spqrPrevGetExpr, spqrPrevGetFuelExpr, listGetExpr, listSetExpr, E2EPureOp.opSize]
    using [size_e2ePureOp]
  simp only [List.length_nil]; omega

private theorem esize_spqrPrevGcExpr {Γ} (entries curKey maxOoo trimSize) :
    (spqrPrevGcExpr (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      (Γ := Γ) entries curKey maxOoo trimSize).size ≤
      entries.size + curKey.size + maxOoo.size + trimSize.size + 2500 := by
  rdsl_ub [spqrPrevGcExpr, spqrPrevGcFuelExpr, E2EPureOp.opSize] using [size_e2ePureOp]

private theorem csize_spqrKeyAdvanceComp {Γ} (ctr0 next0 entries0 atIdx maxOoo) :
    (spqrKeyAdvanceComp (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      I (Γ := Γ) ctr0 next0 entries0 atIdx maxOoo).size ≤
      ctr0.size + next0.size + entries0.size + atIdx.size + maxOoo.size + 3000 := by
  rdsl_ub [spqrKeyAdvanceComp, spqrKeyAdvanceFuelComp, spqrKeyAdvanceStep, spqrChainNextKeyC,
    E2EPureOp.opSize] using [size_e2ePureOp, size_e2eCryptoOp, esize_spqrListRevExpr]

private theorem csize_spqrDirKeyComp {Γ} (recvDir atIdx maxJump maxOoo trimSize) :
    (spqrDirKeyComp (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      I (Γ := Γ) recvDir atIdx maxJump maxOoo trimSize).size ≤
      recvDir.size + atIdx.size + maxJump.size + maxOoo.size + trimSize.size + 10000 := by
  rdsl_ub_step [spqrDirKeyComp, spqrDirKeyFwdComp, spqrChainNextKeyC, E2EPureOp.opSize]
    using [size_e2ePureOp, size_e2eCryptoOp, esize_spqrPrevGetExpr, esize_spqrPrevGcExpr,
      csize_spqrKeyAdvanceComp]
  simp only [List.length_nil]; omega

private theorem csize_spqrChainRecvKeyComp {Γ} (ch epoch index) :
    (spqrChainRecvKeyComp (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      I (Γ := Γ) ch epoch index).size ≤ ch.size + epoch.size + index.size + 14000 := by
  rdsl_ub [spqrChainRecvKeyComp, spqrEpochIdxExpr, listGetExpr, listSetExpr, E2EPureOp.opSize]
    using [size_e2ePureOp, csize_spqrDirKeyComp]

private theorem csize_spqrRunSendChainComp {Γ} (vn? ch? epSec? epoch) :
    (spqrRunSendChainComp (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      I (Γ := Γ) vn? ch? epSec? epoch).size ≤
      vn?.size + ch?.size + epSec?.size + epoch.size + 5500 := by
  rdsl_ub [spqrRunSendChainComp, spqrResolveChainComp, spqrAddEpochOptComp,
    spqrChainFromVnC, spqrChainAddEpochC, E2EPureOp.opSize]
    using [size_e2ePureOp, size_e2eCryptoOp, csize_spqrChainSendKeyComp]

private theorem spqrSendComp_size_le {Γ} (e : Expr EOps Γ (.prod (B 32) BV512)) :
    (spqrSendComp I e).size ≤ e.size + 9000 := by
  rdsl_ub_step [spqrSendComp, spqrNegotiateInitC, spqrBraidSendC, E2EPureOp.opSize]
    using [size_e2ePureOp, size_e2eCryptoOp, csize_spqrRunSendChainComp]
  simp only [List.length_nil]; omega

private theorem csize_spqrRunRecvChainComp {Γ} (vn? ch? epSec? msgEpoch msgIdx) :
    (spqrRunRecvChainComp (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      I (Γ := Γ) vn? ch? epSec? msgEpoch msgIdx).size ≤
      vn?.size + ch?.size + epSec?.size + msgEpoch.size + msgIdx.size + 14500 := by
  rdsl_ub [spqrRunRecvChainComp, spqrResolveChainComp, spqrAddEpochOptComp,
    spqrChainFromVnC, spqrChainAddEpochC, E2EPureOp.opSize]
    using [size_e2ePureOp, size_e2eCryptoOp, csize_spqrChainRecvKeyComp]

private theorem csize_spqrRecvV1BodyComp {Γ} (stateParts msgEp msgIdx msgRem) :
    (spqrRecvV1BodyComp (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      I (Γ := Γ) stateParts msgEp msgIdx msgRem).size ≤
      stateParts.size + msgEp.size + msgIdx.size + msgRem.size + 15000 := by
  rdsl_ub_step [spqrRecvV1BodyComp, spqrBraidRecvC, E2EPureOp.opSize]
    using [size_e2ePureOp, size_e2eCryptoOp, csize_spqrRunRecvChainComp]
  simp only [List.length_nil]; omega

private theorem spqrRecvComp_size_le {Γ} (e : Expr EOps Γ (.prod (B 32) (B 32))) :
    (spqrRecvComp I e).size ≤ e.size + 38000 := by
  rdsl_ub_step [spqrRecvComp, spqrRecvGreaterComp, spqrRecvPrepStateComp, spqrNegotiateInitC,
    spqrBraidRecvC, spqrResolveChainComp, spqrChainFromVnC, isSomeE, E2EPureOp.opSize]
    using [size_e2ePureOp, size_e2eCryptoOp, csize_spqrChainRecvKeyComp,
      csize_spqrRecvV1BodyComp]
  simp only [List.length_nil]; omega

end SpqrSimSize

/-! ## `DrSessionSim` size bounds -/

section DrSimSize
variable {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}

local notation "ESig" => e2eSig ℓ
local notation "EOps" => e2eOps ℓ P C K decT encT

private theorem size_optBytes32LitE_le {Γ : List (Ty ESig)} (opt : Option Bytes)
    (h : ∀ bs ∈ opt, bs.length ≤ 128) :
    (optBytes32LitE (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      (Γ := Γ) opt).size ≤ 132 := by
  cases opt with
  | none => simp [optBytes32LitE, Expr.size]
  | some bs =>
    have hbs := h bs rfl
    simp [optBytes32LitE, Expr.size, size_e2ePureOp, E2EPureOp.opSize]; omega

private theorem size_sendAddrsE_le {Γ : List (Ty ESig)} (isB : Expr EOps Γ .bool) :
    (sendAddrsE isB).size ≤ isB.size + 270 := by
  have hAB := size_optBytes32LitE_le (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
    (encT := encT) (Γ := Γ) (serializedPartyAddresses uuidTryParse .A .B)
    (serializedPartyAddresses_length_le_128 uuidTryParse .A .B)
  have hBA := size_optBytes32LitE_le (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
    (encT := encT) (Γ := Γ) (serializedPartyAddresses uuidTryParse .B .A)
    (serializedPartyAddresses_length_le_128 uuidTryParse .B .A)
  dsimp only [sendAddrsE, Expr.size]; omega

private theorem size_expectedAddrsE_le {Γ : List (Ty ESig)} (isB : Expr EOps Γ .bool) :
    (expectedAddrsE isB).size ≤ isB.size + 270 := by
  have hAB := size_optBytes32LitE_le (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
    (encT := encT) (Γ := Γ) (serializedPartyAddresses uuidTryParse .A .B)
    (serializedPartyAddresses_length_le_128 uuidTryParse .A .B)
  have hBA := size_optBytes32LitE_le (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
    (encT := encT) (Γ := Γ) (serializedPartyAddresses uuidTryParse .B .A)
    (serializedPartyAddresses_length_le_128 uuidTryParse .B .A)
  dsimp only [expectedAddrsE, Expr.size]; omega

theorem size_pushEvict5E_le {O' : Ops ESig} {Γ t}
    (xs : Expr O' Γ (.list t)) (x : Expr O' Γ t) :
    (pushEvict5E xs x).size ≤ xs.size + x.size + 60 := by
  rdsl_ub [pushEvict5E, drop1BE]

private theorem size_getDZero5E_le {O' : Ops ESig} {Γ}
    (cEps : Expr O' Γ (.list .nat)) (idx : Expr O' Γ .nat) :
    (getDZero5E cEps idx).size ≤ cEps.size + idx.size + 50 := by
  rdsl_ub [getDZero5E]

private theorem size_findChainWithIdx5E_le {Γ}
    (rcs : Expr EOps Γ (.list drRecvChainT)) (their : Expr EOps Γ PK) :
    (findChainWithIdx5E rcs their).size ≤ rcs.size + their.size + 60 := by
  rdsl_ub [findChainWithIdx5E, E2EPureOp.opSize] using [size_e2ePureOp]

private theorem size_replaceFirstChain5E_le {Γ}
    (rcs : Expr EOps Γ (.list drRecvChainT)) (their : Expr EOps Γ PK)
    (newRc : Expr EOps Γ drRecvChainT) :
    (replaceFirstChain5E rcs their newRc).size ≤ rcs.size + their.size + newRc.size + 80 := by
  rdsl_ub [replaceFirstChain5E, E2EPureOp.opSize] using [size_e2ePureOp]

private theorem size_takeSkippedFromListE_le {Γ}
    (mks : Expr EOps Γ (.list (.prod BV256 U32))) (targetCtr : Expr EOps Γ U32) :
    (takeSkippedFromListE mks targetCtr).size ≤ mks.size + targetCtr.size + 100 := by
  rdsl_ub [takeSkippedFromListE, E2EPureOp.opSize] using [size_e2ePureOp]

private theorem advanceSingleChainC_size_le {ι : Type} {T : OracleSpec ι}
    (I : Iface ESig T) {Γ} (ckInit : Expr EOps Γ (.prod BV256 U32))
    (mksInit : Expr EOps Γ (.list (.prod BV256 U32))) (targetCtr : Expr EOps Γ U32) :
    (advanceSingleChainC I ckInit mksInit targetCtr).size ≤
      ckInit.size + mksInit.size + targetCtr.size + 120 := by
  rdsl_ub [advanceSingleChainC, E2EPureOp.opSize] using [size_e2ePureOp, size_e2eCryptoOp]

private theorem esize_drSendPostE {Γ}
    (gE : Expr EOps Γ GhostStT) (mE : Expr EOps Γ PlainT) (partsE : Expr EOps Γ ghostPartsT)
    (scE : Expr EOps Γ drSenderChainT) (remIdE : Expr EOps Γ IdKey)
    (pqOutE : Expr EOps Γ (.prod (B 32) (.prod (.opt BV256) (B 32)))) :
    (drSendPostE gE mE partsE scE remIdE pqOutE).size ≤
      gE.size + mE.size + partsE.size + scE.size + remIdE.size + pqOutE.size + 600 := by
  rdsl_ub_step [drSendPostE, sendsInE, gpIsB, gpVer, gpLocId, gpRemId, gpRk, gpPrevCtr, gpPend,
    gpEp, gpCEps, gpRcs, gpMk, sessionVersionEffE, E2EPureOp.opSize]
    using [size_e2ePureOp, size_e2eCryptoOp, size_sendAddrsE_le]
  simp only [List.length_nil]; omega

theorem drSendC_spqr_size_le {ι : Type} {T : OracleSpec ι} (I : Iface ESig T) {Γ}
    (e : Expr EOps Γ (.prod GhostStT (.prod PlainT BV512))) :
    (drSendC (spqrDslHooks ℓ P C K decT encT) I e).size ≤ e.size + 10000 := by
  have hsend : ∀ {Γ'} (x : Expr EOps Γ' (.prod (B 32) BV512)),
      ((spqrDslHooks ℓ P C K decT encT).sendC I x).size ≤ x.size + 9000 :=
    fun x => spqrSendComp_size_le I x
  rdsl_ub_step [drSendC, drSendPreE, gpPqSt, gpSc, gpVer, gpRemId, sessionVersionEffE,
    E2EPureOp.opSize] using [size_e2ePureOp, hsend, esize_drSendPostE]
  simp only [List.length_nil]; omega

private theorem esize_drRecvChainSetupE {Γ}
    (partsE : Expr EOps Γ ghostPartsT) (theirE : Expr EOps Γ PK) (rcCoinsE : Expr EOps Γ BV256) :
    (drRecvChainSetupE partsE theirE rcCoinsE).size ≤
      partsE.size + theirE.size + rcCoinsE.size + 600 := by
  rdsl_ub [drRecvChainSetupE, drRecvDhStepE, gpRk, gpPrevCtr, gpSc, gpRcs, gpEp, gpCEps,
    E2EPureOp.opSize]
    using [size_e2ePureOp, size_e2eCryptoOp, size_findChainWithIdx5E_le,
      size_pushEvict5E_le, size_getDZero5E_le]

private theorem csize_drRecvConsumeC {ι : Type} {T : OracleSpec ι}
    (I : Iface ESig T) {Γ} (theirE msgCtrE rcs1E activeE) :
    (drRecvConsumeC (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      I (Γ := Γ) theirE msgCtrE rcs1E activeE).size ≤
      theirE.size + msgCtrE.size + rcs1E.size + activeE.size + 650 := by
  rdsl_ub [drRecvConsumeC, drRecvTakeSkippedE, drRecvAfterAdvE, E2EPureOp.opSize]
    using [size_e2ePureOp, size_e2eCryptoOp, size_takeSkippedFromListE_le,
      size_replaceFirstChain5E_le, advanceSingleChainC_size_le]

private theorem esize_drRecvFinishE {Γ}
    (cE partsE remIdE msgCtrE msgCtE midE consOutE pqOutE) :
    (drRecvFinishE (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      (Γ := Γ) cE partsE remIdE msgCtrE msgCtE midE consOutE pqOutE).size ≤
      cE.size + partsE.size + remIdE.size + msgCtrE.size + msgCtE.size +
        midE.size + consOutE.size + pqOutE.size + 550 := by
  rdsl_ub [drRecvFinishE, gpIsB, gpVer, gpLocId, gpRemId, gpMk, E2EPureOp.opSize]
    using [size_e2ePureOp, size_e2eCryptoOp, size_expectedAddrsE_le]

theorem drReceiveC_spqr_size_le {ι : Type} {T : OracleSpec ι} (I : Iface ESig T) {Γ}
    (e : Expr EOps Γ (.prod GhostStT (.prod (B 32) BV256))) :
    (drReceiveC (spqrDslHooks ℓ P C K decT encT) I e).size ≤ e.size + 41000 := by
  have hrecv : ∀ {Γ'} (x : Expr EOps Γ' (.prod (B 32) (B 32))),
      ((spqrDslHooks ℓ P C K decT encT).recvC I x).size ≤ x.size + 38000 :=
    fun x => spqrRecvComp_size_le I x
  rdsl_ub [drReceiveC, drRecvPreE, gpPqSt, gpVer, gpRemId, sessionVersionEffE, E2EPureOp.opSize]
    using [size_e2ePureOp, size_e2eCryptoOp, esize_drRecvChainSetupE,
      csize_drRecvConsumeC, hrecv, esize_drRecvFinishE]

@[simp] theorem size_ratchetKeyAdmissibleE {Γ : List (Ty ESig)} (c : Expr EOps Γ (B 32)) :
    (ratchetKeyAdmissibleE c).size = c.size + 1 := rfl

@[simp] theorem size_recvResultRejE {O' : Ops ESig} {Γ : List (Ty ESig)} :
    (recvResultRejE (ℓ := ℓ) (O' := O') (Γ := Γ)).size = 2 := rfl

theorem size_recvResultAccE_le {O' : Ops ESig} {Γ : List (Ty ESig)}
    (t i : Expr O' Γ .nat) (m? : Expr O' Γ (.opt PlainT)) :
    (recvResultAccE t i m?).size ≤ t.size + i.size + m?.size + 4 := by
  rdsl_ub [recvResultAccE]

theorem size_smRWireE_le {O' : Ops ESig} {stT : Ty ESig} {Γ : List (Ty ESig)}
    (w? : Expr O' Γ (.opt (B 32))) :
    (smRWireE (stT := stT) w?).size ≤ w?.size + 6 := by
  rdsl_ub [smRWireE]

theorem size_smRRecvE_le {O' : Ops ESig} {stT : Ty ESig} {Γ : List (Ty ESig)}
    (rr? : Expr O' Γ (.opt recvResultT)) :
    (smRRecvE (stT := stT) rr?).size ≤ rr?.size + 6 := by
  rdsl_ub [smRRecvE]

theorem size_smRCorrE_le {O' : Ops ESig} {stT : Ty ESig} {Γ : List (Ty ESig)}
    (st? : Expr O' Γ (.opt stT)) :
    (smRCorrE st?).size ≤ st?.size + 6 := by
  rdsl_ub [smRCorrE]

theorem size_e2eGsSetWin_le {O' : Ops ESig} {Γ}
    (s : Expr O' Γ (e2eGsTy ℓ)) (w : Expr O' Γ .bool) :
    (e2eGsSetWin s w).size ≤ s.size + w.size + 160 := by
  rdsl_ub [e2eGsSetWin, e2eGsMk, e2eGsSt, e2eGsB, e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans,
    e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs]

theorem size_e2eSafeChE_le {O' : Ops ESig} {Γ} (Δ : ℕ)
    (s : Expr O' Γ (e2eGsTy ℓ)) (p : Expr O' Γ .bool) :
    (e2eSafeChE Δ s p).size ≤ s.size + p.size + bits Δ + 50 := by
  rdsl_ub [e2eSafeChE, healedByE, leN, e2eGsTL, e2eGsEpoch, pGet]

theorem size_e2eSafeInjE_le {O' : Ops ESig} {Γ} (Δ : ℕ) (s : Expr O' Γ (e2eGsTy ℓ)) :
    (e2eSafeInjE Δ s).size ≤ s.size + bits Δ + 60 := by
  rdsl_ub [e2eSafeInjE, healedByE, leN, minN, e2eGsTL, e2eGsEpoch]

private theorem size_e2eLeakE_le {O' : Ops ESig} {Γ}
    (s : Expr O' Γ (e2eGsTy ℓ)) (l : Expr O' Γ .nat) :
    (e2eLeakE s l).size ≤ s.size + l.size + 180 := by
  rdsl_ub [e2eLeakE, maxOptE, maxN, leN, e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch,
    e2eGsIdx, e2eGsTL, e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs]

theorem size_e2eEpMgmtE_le {O' : Ops ESig} {Γ} (Δ qep : ℕ)
    (s : Expr O' Γ (e2eGsTy ℓ)) (p bad : Expr O' Γ .bool) :
    (e2eEpMgmtE Δ qep s p bad).size ≤
      s.size + p.size + bad.size + bits Δ + 2 * bits qep + 600 := by
  rdsl_ub [e2eEpMgmtE, sendsInE, pGet, pSet, e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin,
    e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc,
    e2eGsLeaks, e2eGsCorrs] using [size_e2eSafeChE_le, size_e2eLeakE_le]

private theorem size_e2eCompContainsE_le {O' : Ops ESig} {Γ} (q : ℕ)
    (s : Expr O' Γ (e2eGsTy ℓ)) (pos : Expr O' Γ posTy) :
    (e2eCompContainsE q s pos).size ≤ s.size + pos.size + bits q + 50 := by
  rdsl_ub [e2eCompContainsE, e2eGsComp, posEq, posSender, posEpoch, posIdx, boolEq]

theorem size_e2eChallContainsE_le {O' : Ops ESig} {Γ} (q : ℕ)
    (s : Expr O' Γ (e2eGsTy ℓ)) (pos : Expr O' Γ posTy) :
    (e2eChallContainsE q s pos).size ≤ s.size + pos.size + bits q + 50 := by
  rdsl_ub [e2eChallContainsE, e2eGsChall, posEq, posSender, posEpoch, posIdx, boolEq]

theorem size_e2eRecordE_le {O' : Ops ESig} {Γ} (q Δ : ℕ)
    (s : Expr O' Γ (e2eGsTy ℓ)) (p : Expr O' Γ .bool) (st' : Expr O' Γ GhostStT)
    (pos : Expr O' Γ posTy) (msg : Expr O' Γ PlainT) (ct : Expr O' Γ (B 32))
    (isChall : Expr O' Γ .bool) :
    (e2eRecordE q Δ s p st' pos msg ct isChall).size ≤
      s.size + p.size + st'.size + pos.size + msg.size + ct.size + isChall.size +
        2 * bits q + bits Δ + 600 := by
  rdsl_ub [e2eRecordE, e2eGsMk, e2eRecMk, e2eRecPos, e2eRecMsg, e2eRecCt, e2eRecComp,
    e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans, e2eGsChall,
    e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs, pSet, posEq, posSender, posEpoch,
    posIdx, boolEq, orE] using [size_e2eSafeChE_le, size_e2eCompContainsE_le]

private theorem size_e2eDeleteE_le {O' : Ops ESig} {Γ} (q : ℕ)
    (s : Expr O' Γ (e2eGsTy ℓ)) (pos : Expr O' Γ posTy) :
    (e2eDeleteE q s pos).size ≤ s.size + pos.size + 3 * bits q + 250 := by
  rdsl_ub [e2eDeleteE, e2eGsMk, e2eRecPos, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx,
    e2eGsTL, e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs,
    posEq, posSender, posEpoch, posIdx, boolEq]

theorem size_e2eAcceptE_le {O' : Ops ESig} {Γ} (q : ℕ)
    (s : Expr O' Γ (e2eGsTy ℓ)) (p : Expr O' Γ .bool) (st' : Expr O' Γ GhostStT)
    (pos : Expr O' Γ posTy) :
    (e2eAcceptE q s p st' pos).size ≤
      s.size + p.size + st'.size + 2 * pos.size + 3 * bits q + 700 := by
  rdsl_ub [e2eAcceptE, e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL,
    e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs, pSet, pGet,
    maxAccSet, maxAccGet, maxN, leN, posEpoch, posIdx] using [size_e2eDeleteE_le]

theorem size_e2eTrivialE_le {O' : Ops ESig} {Γ} (q Δ : ℕ)
    (s : Expr O' Γ (e2eGsTy ℓ)) (pos : Expr O' Γ posTy) :
    (e2eTrivialE q Δ s pos).size ≤ s.size + pos.size + 2 * bits q + bits Δ + 150 := by
  rdsl_ub [e2eTrivialE, e2eGsTrans, e2eGsTL, e2eRecPos, healedByE, leN, posEq, posSender,
    posEpoch, posIdx, boolEq, orE] using [size_e2eCompContainsE_le]

theorem size_e2eCorrAllowedE_le {O' : Ops ESig} {Γ} (q : ℕ)
    (s : Expr O' Γ (e2eGsTy ℓ)) (p : Expr O' Γ .bool) :
    (e2eCorrAllowedE q s p).size ≤ s.size + p.size + 2 * bits q + 80 := by
  rdsl_ub [e2eCorrAllowedE, e2eGsChall, e2eGsTrans, e2eRecPos, e2eRecComp, posSender,
    otherE, boolEq]

theorem size_e2eAfterCorrAllowedE_le {O' : Ops ESig} {Γ}
    (s : Expr O' Γ (e2eGsTy ℓ)) (p : Expr O' Γ .bool) :
    (e2eAfterCorrAllowedE s p).size ≤ s.size + p.size + 400 := by
  rdsl_ub [e2eAfterCorrAllowedE, maxN, leN, pGet, e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin,
    e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc,
    e2eGsLeaks, e2eGsCorrs] using [size_e2eLeakE_le]

theorem size_e2eInWindowE_le {O' : Ops ESig} {Γ}
    (s : Expr O' Γ (e2eGsTy ℓ)) (p : Expr O' Γ .bool) :
    (e2eInWindowE s p).size ≤ s.size + p.size + 50 := by
  rdsl_ub [e2eInWindowE, sendsInE, pGet, e2eGsEpoch]

theorem size_e2eSendOKE_le {O' : Ops ESig} {Γ}
    (s : Expr O' Γ (e2eGsTy ℓ)) (p : Expr O' Γ .bool) :
    (e2eSendOKE s p).size ≤ s.size + p.size + 30 := by
  rdsl_ub [e2eSendOKE, e2eGsEpoch]

theorem size_e2eCorrOKE_le {O' : Ops ESig} {Γ}
    (s : Expr O' Γ (e2eGsTy ℓ)) (p : Expr O' Γ .bool) :
    (e2eCorrOKE s p).size ≤ s.size + p.size + 80 := by
  rdsl_ub [e2eCorrOKE, e2eGsEpoch]

theorem size_e2eInTransitE_le {Γ} (q : ℕ)
    (s : Expr EOps Γ (e2eGsTy ℓ)) (qParty : Expr EOps Γ .bool) (c : Expr EOps Γ (B 32)) :
    (e2eInTransitE q s qParty c).size ≤ s.size + qParty.size + c.size + bits q + 50 := by
  rdsl_ub [e2eInTransitE, e2eGsTrans, e2eRecPos, e2eRecCt, posSender, boolEq, bytesEqE,
    E2EPureOp.opSize] using [size_e2ePureOp]

theorem drTrArmC_spqr_size_le {ι : Type} {T : OracleSpec ι} {I : Iface ESig T}
    (coins : E2ECoinSamplers ℓ P C K decT encT I)
    (h512 : ∀ {Γ}, (coins.draw512 (Γ := Γ)).size ≤ 4) (q Δ qep : ℕ) {Γ}
    (gsE : Expr EOps Γ (e2eGsTy ℓ))
    (trArg : Expr EOps Γ (.prod .bool (.prod PlainT (.opt BV512)))) :
    (drTrArmC (spqrDslHooks ℓ P C K decT encT) coins q Δ qep gsE trArg).size ≤
      gsE.size + trArg.size + 2 * bits q + 2 * bits Δ + 2 * bits qep + 11500 := by
  rdsl_ub [drTrArmC, e2eSamIfNec512C, orE, e2eGsWin, smRWireE, pGet, e2eGsSt, e2eGsEpoch, e2eGsIdx]
    using [h512, size_e2eSendOKE_le, size_e2eInWindowE_le, size_e2eEpMgmtE_le,
      drSendC_spqr_size_le, size_e2eRecordE_le]

theorem drChArmC_spqr_size_le {ι : Type} {T : OracleSpec ι} {I : Iface ESig T}
    (coins : E2ECoinSamplers ℓ P C K decT encT I)
    (h512 : ∀ {Γ}, (coins.draw512 (Γ := Γ)).size ≤ 4) (q Δ qep : ℕ) {Γ}
    (gsE : Expr EOps Γ (e2eGsTy ℓ))
    (chArg : Expr EOps Γ (.prod .bool (.prod PlainT (.prod PlainT (.opt BV512))))) :
    (drChArmC (spqrDslHooks ℓ P C K decT encT) coins q Δ qep gsE chArg).size ≤
      gsE.size + chArg.size + 2 * bits q + 3 * bits Δ + 2 * bits qep + 11800 := by
  rdsl_ub [drChArmC, e2eSamIfNec512C, orE, e2eGsWin, e2eGsB, smRWireE, pGet, e2eGsSt, e2eGsEpoch,
    e2eGsIdx]
    using [h512, size_e2eSendOKE_le, size_e2eInWindowE_le, size_e2eSafeChE_le,
      size_e2eEpMgmtE_le, drSendC_spqr_size_le, size_e2eRecordE_le]

theorem drDlArmC_spqr_size_le {ι : Type} {T : OracleSpec ι} {I : Iface ESig T}
    (coins : E2ECoinSamplers ℓ P C K decT encT I)
    (h256 : ∀ {Γ}, (coins.draw256 (Γ := Γ)).size ≤ 4) (q : ℕ) {Γ}
    (gsE : Expr EOps Γ (e2eGsTy ℓ)) (dlArg : Expr EOps Γ (.prod .bool (B 32))) :
    (drDlArmC (spqrDslHooks ℓ P C K decT encT) coins q gsE dlArg).size ≤
      gsE.size + dlArg.size + 5 * bits q + 42500 := by
  rdsl_ub [drDlArmC, e2eGsWin, otherE, smRRecvE, recvResultRejE, recvResultAccE, e2eRecPos,
    pGet, e2eGsSt]
    using [h256, size_e2eInTransitE_le, drReceiveC_spqr_size_le, size_e2eAcceptE_le,
      size_e2eChallContainsE_le]

theorem drIjArmC_spqr_size_le {ι : Type} {T : OracleSpec ι} {I : Iface ESig T}
    (coins : E2ECoinSamplers ℓ P C K decT encT I)
    (h256 : ∀ {Γ}, (coins.draw256 (Γ := Γ)).size ≤ 4) (q Δ qep : ℕ) {Γ}
    (gsE : Expr EOps Γ (e2eGsTy ℓ)) (ijArg : Expr EOps Γ (.prod .bool (B 32))) :
    (drIjArmC (spqrDslHooks ℓ P C K decT encT) coins q Δ qep gsE ijArg).size ≤
      gsE.size + ijArg.size + 6 * bits q + 2 * bits Δ + bits (qep + 1) + 42800 := by
  rdsl_ub [drIjArmC, orE, isSomeE, otherE, e2eGsWin, smRRecvE, recvResultRejE, recvResultAccE,
    pGet, e2eGsSt]
    using [h256, size_e2eInTransitE_le, size_e2eSafeInjE_le, size_ratchetKeyAdmissibleE,
      drReceiveC_spqr_size_le, size_e2eAcceptE_le, size_e2eTrivialE_le, size_e2eGsSetWin_le]

theorem drCrArmC_size_le {ι : Type} {T : OracleSpec ι} {I : Iface ESig T}
    (q : ℕ) {Γ} (gsE : Expr EOps Γ (e2eGsTy ℓ)) (crArg : Expr EOps Γ .bool) :
    (drCrArmC (I := I) q gsE crArg).size ≤ gsE.size + crArg.size + 2 * bits q + 900 := by
  rdsl_ub [drCrArmC, orE, e2eGsWin, smRCorrE, pGet, e2eGsSt]
    using [size_e2eCorrAllowedE_le, size_e2eCorrOKE_le, size_e2eInWindowE_le,
      size_e2eAfterCorrAllowedE_le]

end DrSimSize
end SizeBounds

end Computational.Proofs.Game.PromotedCostedReds.DrSessionSimSize

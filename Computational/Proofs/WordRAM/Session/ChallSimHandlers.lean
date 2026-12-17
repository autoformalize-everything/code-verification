/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.ChallSimPosts  -- proof-setup: allow-public-import Fig8ROutBound appears in exported statements
public import Computational.Proofs.WordRAM.Session.SessRestRegimeChallSim  -- proof-setup: allow-public-import MirrorRegimeAt, MirrorReach, SrcOK appear in exported statements
public import Computational.Proofs.WordRAM.Session.SessRestRegimeChallSimEqCt  -- proof-setup: allow-public-import LctEqOK and ptEqTag appear in exported statements
import ProofLib.Solvers

/-!
# Parametric `SrcOK` derivations for `challSimProg` / `privRedBProg` (`ChallSimHandlers`)

**Not trusted.** Discharges every phase and handler of the non-DF Theorem 1 simulator
`simHandleC q 3 qep realEpoch` (`realEpoch = none` → `challSim` `#40`; `some i` → `privRedB i`
`#41`), reusing the shared mirror/leaf/eqCt machinery in `SessRestRegimeChallSim*`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.LibsignalSM (lBlank)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart)
open CryptoGames.Ratchet.LibsignalSim (Fig8C Fig8St)
open CryptoGames.SM (Pos Record SMOp SMTag boolEq isSomeE mAcceptE mAcceptE_eval_trunc
  mAfterCorrE mAfterCorrE_eval mB mChallContainsE mEpMgmtE mEpoch mIdx mMk mRecordE
  mRecordE_eval mSafeChE mirrorEnc mirrorTy otherE pGet partyDec partyEnc partyEnc_other
  partyEnc_partyDec posEnc recEnc recPos simChallC simCorrC simDeliverC simHandleC simInitC
  simInjectC simSendC simTransmitC smIface smQ smR smRrTy)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8G)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (AtomicPureOp Comp Env Expr IdKey Ops Sig Ty UniformSamplerTag atomicSessionOps
  atomicSig fig8CtV fig8SmIface fig8StV)

namespace Computational.Proofs.WordRAM.Session.ChallSimHandlers

open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.MacroLift (mapTy toVal)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (compilePureAuxExpr)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (fSortSM toDenSM)
open Computational.Proofs.SessionCostedFig8.BundlesCompilers (fig8SmOpsShallow smOpMacro
  smOpMacro_eval smPureAuxBundle)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.ChallSimPosts (fig8ROutBound_arm1_mask
  fig8ROutBound_arm1_rejected)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (LiftQFree SrcOK)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (Fig8ROutBound fig8ROutBound_inl_none
  fig8ROutBound_inr_inl_none)
open Computational.Proofs.WordRAM.Session.PureAuxExprTransfer (macroWork srcFitsW)
open Computational.Proofs.WordRAM.Session.SessRestRegimeChallSim (LeafKit MirrorReach
  MirrorRegimeAt SmAuxT SmSrcSig SrcInv SrcLeaf SrcPost epMgmt_some_of_eval
  exprWork_eq_zero_of_opFree fits_mono' liftQFree_compilePureAuxExpr_of mIdx_pGet_eval opsAll
  opsAll_isSomeE opsAll_mAcceptE opsAll_mAfterCorrE opsAll_mChallContainsE opsAll_mEpMgmtE
  opsAll_mRecordE opsAll_mSafeChE opsAll_of_opFree opsAll_pGet sessOK_callQueryVar
  smBlankExpr_fits smBlankExpr_work smLeafKitGen smLiftQFreeOp smOpMacro_liftQFree
  srcFitsW_isSomeE srcFitsW_mAcceptE srcFitsW_mAfterCorrE srcFitsW_mChallContainsE
  srcFitsW_mEpMgmtE srcFitsW_mRecordE srcFitsW_mSafeChE srcFitsW_pGet srcLeaf_opFree
  srcOK_sample_smBit toVal_surj_sm)
open Computational.Proofs.WordRAM.Session.SessRestRegimeChallSimEqCt (LctEqOK ptEqTag
  srcOK_caseOpt_mInTransitE)

/-- Source `smIface` of the non-DF `challSim` / `privRedB` simulators. -/
@[expose, reducible] def SmSrcIface (ℓ : ℕ) (Pt : Type) :=
  smIface Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) Unit (Fig8C Pt)

/-- Source `smQ` type. -/
@[expose, reducible] def SmSQ (ℓ : ℕ) (Pt : Type) : Ty (SmSrcSig ℓ Pt) :=
  smQ Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) Unit (Fig8C Pt)

/-- Source `smR` type. -/
@[expose, reducible] def SmSR (ℓ : ℕ) (Pt : Type) : Ty (SmSrcSig ℓ Pt) :=
  smR Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) Unit (Fig8C Pt)

/-- Source `smRrTy` type. -/
@[expose, reducible] def SmRrT (ℓ : ℕ) (Pt : Type) : Ty (SmSrcSig ℓ Pt) :=
  smRrTy Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) Unit (Fig8C Pt)

/-- Source-level output predicate matching `Fig8ROutBound` (plus `.cr` `tcur` tail). -/
@[expose] def SmSrcOutOk {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w n q : ℕ)
    (sq : (SmSQ ℓ Pt).denote) (sr : (SmSR ℓ Pt).denote) : Prop :=
  match sq, sr with
  | .inl (.inl (.inl (.inl _))), .inl (.inl (.inl (.inl ct?)))
  | .inl (.inl (.inl (.inr _))), .inl (.inl (.inl (.inr ct?))) =>
      Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl (ct?.map (fig8CtV (ℓ := ℓ) (Pt := Pt))))
  | .inl (.inl (.inr _)), .inl (.inl (.inr rr?))
  | .inl (.inr _), .inl (.inr rr?) =>
      Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q
        (.inr (.inl (toVal (S₁ := SmSrcSig ℓ Pt) (S₂ := atomicSig ℓ Pt)
          (fSortSM ℓ Pt) (toDenSM ℓ Pt) (.opt (SmRrT ℓ Pt)) rr?)))
  | .inr _, .inr st? =>
      Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr (st?.map (fig8StV (ℓ := ℓ))))) ∧
        ∀ p rk vs? vrTbl γv cur? tc,
          st?.map (fig8StV (ℓ := ℓ)) = some (p, (rk, (vs?, (vrTbl, (γv, (cur?, tc)))))) →
          ∀ k > tc, vrTbl k = none
  | _, _ => False

/-- Dynamic-work budget of `simSendC`. -/
@[expose] def smSendBudget (Btr Bch Bblank : ℕ) : Option ℕ → ℕ
  | none => Btr
  | some _ => Bblank + max Bch Btr

/-- Dynamic-work budget of `simHandleC` (maximum across all 5 query arms). -/
@[expose] def smHandleBudget (q Btr Bch Bdl Bij Bcr BptEq Blct Bblank : ℕ)
    (realEpoch : Option ℕ) : ℕ :=
  max (max (max Btr (smSendBudget Btr Bch Bblank realEpoch)) (Bdl + q * (BptEq + Blct)))
    (max Bij Bcr)

/-- Admissibility of `SMOp.blank` inside `LeafKit`. -/
@[expose, reducible] def smBlankLeafKit {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}
    (idOf : Party → IdentityKey) (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6) :
    LeafKit (I := withAtomicSmp (fig8SmIface ℓ Pt)) w (aEnc ℓ Pt)
      (smPureAuxBundle ℓ Pt C Dh encPt encT lam) (toDenSM ℓ Pt) where
  AuxOK := (· = (idOf .A, idOf .B))
  OpOK _ o _ := o = SMOp.blank
  hOpE := by
    rintro _ rfl o x
    exact smOpMacro_eval (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) (idOf := idOf) o x
  hOp aux o x ho := by
    subst ho
    exact smBlankExpr_fits hw64 hw192 hℓ
      (toVal (S₁ := SmSrcSig ℓ Pt) (S₂ := atomicSig ℓ Pt) (fSortSM ℓ Pt) (toDenSM ℓ Pt) _ x) aux

local notation "smVal" =>
  toVal (S₁ := SmSrcSig _ _) (S₂ := atomicSig _ _) (fSortSM _ _) (toDenSM _ _)

/-- Parametric certificate bundle for the non-DF Theorem 1 simulator handlers. -/
structure SmHandlerCerts {ℓ w n q qep B₀ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw0 : 0 < w)
    (A : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)))
    (Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI
        (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
        (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)))
    (idOf : Party → IdentityKey)
    (MsgOK : (LibsignalMsgPublicPart × Plain ℓ) → Prop) (CtOK : Fig8C Pt → Prop)
    (QTrOk : Bool × (LibsignalMsgPublicPart × Plain ℓ) × Option (BitVec 256) → Prop)
    (QChOk : Bool × (LibsignalMsgPublicPart × Plain ℓ) × (LibsignalMsgPublicPart × Plain ℓ) ×
      Option (BitVec 256) → Prop)
    (QDlOk QIjOk : Bool × Fig8C Pt → Prop) (QCrOk : Bool → Prop)
    (Btr Bch Bdl Bij Bcr BptEq Blct Bblank Bsmp : ℕ) : Prop where
  hw64 : 64 ≤ w
  hw192 : w ≤ 192
  hℓ : ℓ < 10 ^ 6
  reg : MirrorRegimeAt w q qep B₀
  hBit : Wd.s UniformSamplerTag.bool () ≤ Bsmp
  hBlankW : Wd.f (.inl (.inl (.inl (.inl AtomicPureOp.plainDefault)))) () ≤ Bblank
  hPtEq : ∀ x : Pt × Pt,
    Wd.q (ptEqTag (W := Fig8G Pt ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (I := fig8SmIface ℓ Pt)) x ≤ BptEq
  hMsgTr : ∀ p m r, QTrOk (p, m, r) → MsgOK m
  hMsgCh : ∀ p m₀ m₁ r, QChOk (p, m₀, m₁, r) → MsgOK m₀ ∧ MsgOK m₁
  hBlankTr : ∀ p m₀ m₁ r (b : Bool), QChOk (p, m₀, m₁, r) →
    QTrOk (p, (if b then m₁ else m₀), r) ∧ QTrOk (p, lBlank ℓ (if b then m₁ else m₀), r)
  hBlankCh : ∀ p m₀ m₁ r (b : Bool), QChOk (p, m₀, m₁, r) →
    QChOk (p, lBlank ℓ (if b then m₁ else m₀), (if b then m₁ else m₀), r)
  hTrQ : ∀ p m r, QTrOk (p, m, r) →
    Wd.q (.inr (.inr ReductionDsl.SMTag.tr)) (smVal ((SmSrcIface ℓ Pt).dom .tr) (p, m, r)) ≤ Btr
  hTrA : ∀ p m r y, QTrOk (p, m, r) →
    A (.inr (.inr ReductionDsl.SMTag.tr)) (smVal ((SmSrcIface ℓ Pt).dom .tr) (p, m, r)) y →
    ValFitsW w (aEnc ℓ Pt) ((fig8SmIface ℓ Pt).cod .tr) y ∧
      (∀ c, y = some (fig8CtV c) → CtOK c) ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl y)
  hChQ : ∀ p m₀ m₁ r, QChOk (p, m₀, m₁, r) →
    Wd.q (.inr (.inr ReductionDsl.SMTag.ch))
      (smVal ((SmSrcIface ℓ Pt).dom .ch) (p, m₀, m₁, r)) ≤ Bch
  hChA : ∀ p m₀ m₁ r y, QChOk (p, m₀, m₁, r) →
    A (.inr (.inr ReductionDsl.SMTag.ch))
      (smVal ((SmSrcIface ℓ Pt).dom .ch) (p, m₀, m₁, r)) y →
    ValFitsW w (aEnc ℓ Pt) ((fig8SmIface ℓ Pt).cod .ch) y ∧
      (∀ c, y = some (fig8CtV c) → CtOK c) ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl y)
  hDlQ : ∀ p c, QDlOk (p, c) →
    Wd.q (.inr (.inr ReductionDsl.SMTag.dl)) (smVal ((SmSrcIface ℓ Pt).dom .dl) (p, c)) ≤ Bdl
  hDlA : ∀ p c y, QDlOk (p, c) →
    A (.inr (.inr ReductionDsl.SMTag.dl)) (smVal ((SmSrcIface ℓ Pt).dom .dl) (p, c)) y →
    ValFitsW w (aEnc ℓ Pt) ((fig8SmIface ℓ Pt).cod .dl) y ∧
      Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl y))
  hLctEq : ∀ c₁ c₂, CtOK c₁ → (∃ p, QDlOk (p, c₂)) →
    LctEqOK hw0 Wd (toDenSM ℓ Pt .ct c₁) (toDenSM ℓ Pt .ct c₂) Blct
  hIjQ : ∀ p c, QIjOk (p, c) →
    Wd.q (.inr (.inr ReductionDsl.SMTag.ij)) (smVal ((SmSrcIface ℓ Pt).dom .ij) (p, c)) ≤ Bij
  hIjA : ∀ p c y, QIjOk (p, c) →
    A (.inr (.inr ReductionDsl.SMTag.ij)) (smVal ((SmSrcIface ℓ Pt).dom .ij) (p, c)) y →
    ValFitsW w (aEnc ℓ Pt) ((fig8SmIface ℓ Pt).cod .ij) y ∧
      Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl y)) ∧
      ∀ t' i' m, y = some (.inr (t', i', m)) → t' ≤ B₀ ∧ i' ≤ B₀
  hCrQ : ∀ p, QCrOk p → Wd.q (.inr (.inr ReductionDsl.SMTag.cr)) p ≤ Bcr
  hCrA : ∀ p y, QCrOk p → A (.inr (.inr ReductionDsl.SMTag.cr)) p y →
    ValFitsW w (aEnc ℓ Pt) ((fig8SmIface ℓ Pt).cod .cr) y ∧
      Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr y)) ∧
      ∀ pr rk vs? vrTbl γv cur? tc,
        y = some (pr, (rk, (vs?, (vrTbl, (γv, (cur?, tc)))))) →
        ∀ k > tc, vrTbl k = none

/-- Incoming source query admissibility relation matching the 5 `SQ` arms. -/
@[expose] def SmQOk {ℓ : ℕ} {Pt : Type}
    (QTrOk : Bool × (LibsignalMsgPublicPart × Plain ℓ) × Option (BitVec 256) → Prop)
    (QChOk : Bool × (LibsignalMsgPublicPart × Plain ℓ) × (LibsignalMsgPublicPart × Plain ℓ) ×
      Option (BitVec 256) → Prop)
    (QDlOk QIjOk : Bool × Fig8C Pt → Prop) (QCrOk : Bool → Prop)
    (sq : (SmSQ ℓ Pt).denote) : Prop :=
  match sq with
  | .inl (.inl (.inl (.inl qTr))) => QTrOk qTr
  | .inl (.inl (.inl (.inr qCh))) => QChOk qCh
  | .inl (.inl (.inr qDl)) => QDlOk qDl
  | .inl (.inr qIj) => QIjOk qIj
  | .inr p => QCrOk p

section Handlers

variable {ℓ w n q qep B₀ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {hw0 : 0 < w}
  {A : AnsPred (reSampI
    (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
    (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0))}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0))}
  {idOf : Party → IdentityKey}
  {MsgOK : (LibsignalMsgPublicPart × Plain ℓ) → Prop} {CtOK : Fig8C Pt → Prop}
  {QTrOk : Bool × (LibsignalMsgPublicPart × Plain ℓ) × Option (BitVec 256) → Prop}
  {QChOk : Bool × (LibsignalMsgPublicPart × Plain ℓ) × (LibsignalMsgPublicPart × Plain ℓ) ×
    Option (BitVec 256) → Prop}
  {QDlOk QIjOk : Bool × Fig8C Pt → Prop} {QCrOk : Bool → Prop}
  {Btr Bch Bdl Bij Bcr BptEq Blct Bblank Bsmp : ℕ}

local notation "OSh" => fig8SmOpsShallow ℓ Pt
local notation "SIF" => SmSrcIface ℓ Pt
local notation "F8I" => fig8SmIface ℓ Pt
local notation "TOVAL" =>
  toVal (S₁ := SmSrcSig ℓ Pt) (S₂ := atomicSig ℓ Pt) (fSortSM ℓ Pt) (toDenSM ℓ Pt)
local notation "SINV" =>
  SrcInv (S₁ := SmSrcSig ℓ Pt) (S₂ := atomicSig ℓ Pt) (fSortSM ℓ Pt) (toDenSM ℓ Pt)
local notation "SPOST" =>
  SrcPost (S₁ := SmSrcSig ℓ Pt) (S₂ := atomicSig ℓ Pt) (fSortSM ℓ Pt) (toDenSM ℓ Pt)
local notation "SOK" =>
  SrcOK K decT hw0 (aEnc ℓ Pt) A Wd (smPureAuxBundle ℓ Pt C Dh encPt encT lam)
local notation "HC" =>
  SmHandlerCerts (n := n) (q := q) (qep := qep) (B₀ := B₀) hw0 A Wd idOf MsgOK
    CtOK QTrOk QChOk QDlOk QIjOk QCrOk Btr Bch Bdl Bij Bcr BptEq Blct Bblank Bsmp
local notation "Mty" => mirrorTy (Key := Unit) (St := Fig8St Pt) (St₂ := Unit)
  (Msg := LibsignalMsgPublicPart × Plain ℓ) (Coins := BitVec 256) (RCoins := Unit) (C := Fig8C Pt)
local notation "Mir" => CryptoGames.SM.Thm1.Mirror (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)
local notation "MR" => MirrorReach MsgOK CtOK B₀ qep q
local notation "FOB" => Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q
local notation "SFW" => srcFitsW w (fun o _ => o = SMOp.blank)
local notation "OP0" => opsAll (fun _ => false)
local notation "KIT" hc:max => smBlankLeafKit (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
  (lam := lam) idOf (SmHandlerCerts.hw64 hc) (SmHandlerCerts.hw192 hc) (SmHandlerCerts.hℓ hc)

local macro "smCall " f:ident : term =>
  `($f (Key := Unit) (St := Fig8St Pt) (St₂ := Unit)
    (Msg := LibsignalMsgPublicPart × Plain ℓ) (Coins := BitVec 256) (RCoins := Unit)
    (C := Fig8C Pt) (init := fun _ _ => none) (send := fun _ _ _ => none)
    (receive := fun _ _ _ => none)
    (eqMsg := @BEq.beq _ instBEqOfDecidableEq) (eqCt := @BEq.beq _ instBEqOfDecidableEq)
    (blank := lBlank ℓ) (injOK := fun _ => true) (stOK := fun _ _ => true)
    (φ := fun _ => none) (stSort := .st)
    (sampKey := pure none) (sampCoins := pure none) (sampRCoins := pure none))

private theorem get_zero_eq {S : Sig} {a : Ty S} {Γ : List (Ty S)} (ρ : Env (a :: Γ)) :
    ρ.get .zero = envHd ρ := by cases ρ; rfl
private theorem get_succ_eq {S : Sig} {a b : Ty S} {Γ : List (Ty S)}
    (v : ReductionDsl.Var Γ b) (ρ : Env (a :: Γ)) :
    ρ.get (.succ v) = (envTl ρ).get v := by cases ρ; rfl
private theorem v0_eval {S : Sig} {O : Ops S} {a : Ty S} {Γ : List (Ty S)}
    (ρ : Env (a :: Γ)) : (Expr.v0 (O := O)).eval ρ = envHd ρ := by cases ρ; rfl
private theorem v1_eval {S : Sig} {O : Ops S} {a b : Ty S} {Γ : List (Ty S)}
    (ρ : Env (a :: b :: Γ)) : (Expr.v1 (O := O)).eval ρ = envHd (envTl ρ) := by
  rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; rfl
private theorem v2_eval {S : Sig} {O : Ops S} {a b c : Ty S} {Γ : List (Ty S)}
    (ρ : Env (a :: b :: c :: Γ)) : (Expr.v2 (O := O)).eval ρ = envHd (envTl (envTl ρ)) := by
  rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; rfl
private theorem v3_eval {S : Sig} {O : Ops S} {a b c d : Ty S} {Γ : List (Ty S)}
    (ρ : Env (a :: b :: c :: d :: Γ)) :
    (Expr.v3 (O := O)).eval ρ = envHd (envTl (envTl (envTl ρ))) := by
  rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; rfl
private theorem v4_eval {S : Sig} {O : Ops S} {a b c d e : Ty S} {Γ : List (Ty S)}
    (ρ : Env (a :: b :: c :: d :: e :: Γ)) :
    (Expr.v4 (O := O)).eval ρ = envHd (envTl (envTl (envTl (envTl ρ)))) := by
  rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩; rfl

attribute [local simp] get_zero_eq get_succ_eq v0_eval v1_eval v2_eval v3_eval v4_eval

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem toVal_optCt_eq (ct? : Option (Fig8C Pt)) :
    TOVAL (.opt (.base .ct)) ct? = ct?.map (fig8CtV (Pt := Pt)) := by cases ct? <;> rfl

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem toVal_optSt_eq (st? : Option (Fig8St Pt)) :
    TOVAL (.opt (.base .st)) st? = st?.map (fig8StV (ℓ := ℓ)) := by cases st? <;> rfl

private theorem macroWork_blank_le (hc : HC) (aux : (SmAuxT ℓ Pt).denote)
    (m : LibsignalMsgPublicPart × Plain ℓ) :
    macroWork (smPureAuxBundle ℓ Pt C Dh encPt encT lam) (toDenSM ℓ Pt) aux
      (fun o x => Wd.f (.inl (.inl o)) x) SMOp.blank m ≤ Bblank := by
  change exprWork (fun o x => Wd.f (.inl (.inl o)) x)
    (smOpMacro ℓ Pt C Dh encPt encT lam SMOp.blank)
    (.cons (TOVAL (.base .msg) m) (.cons aux .nil)) ≤ Bblank
  rw [smBlankExpr_work]; exact hc.hBlankW

private theorem leaf0 (hc : HC) {Γ : List (Ty (SmSrcSig ℓ Pt))} {t : Ty (SmSrcSig ℓ Pt)}
    {R : (SmAuxT ℓ Pt).denote → Env Γ → Prop} {e : Expr OSh Γ t} (hfree : OP0 e = true)
    (hfit : ∀ aux ρs, R aux ρs → aux = (idOf .A, idOf .B) ∧ SFW e ρs) :
    SrcLeaf K decT hw0 Wd (KIT hc) R e 0 :=
  srcLeaf_opFree (KIT hc)
    (liftQFree_compilePureAuxExpr_of (W := Fig8G Pt ℓ) (smPureAuxBundle ℓ Pt C Dh encPt encT lam)
      (fun _ => false) (fun _ h => by cases h) e hfree)
    hfree hfit

private theorem ret_src0 (hc : HC) {Γ : List (Ty (SmSrcSig ℓ Pt))} {t : Ty (SmSrcSig ℓ Pt)}
    {R : (SmAuxT ℓ Pt).denote → Env Γ → Prop}
    {S : (SmAuxT ℓ Pt).denote → Env Γ → t.denote → Prop}
    {e : Expr OSh Γ t} (hfree : OP0 e = true)
    (hfit : ∀ aux ρs, R aux ρs → aux = (idOf .A, idOf .B) ∧ SFW e ρs)
    (hpost : ∀ aux ρs, R aux ρs → S aux ρs (e.eval ρs)) :
    SOK (SINV R) (.ret (I := SIF) e) (SPOST R S) 0 :=
  SessRestRegimeChallSim.SrcOK.ret_src (KIT hc) (leaf0 hc hfree hfit) hpost

private theorem sok_leB {Γ : List (Ty (SmSrcSig ℓ Pt))} {t : Ty (SmSrcSig ℓ Pt)}
    {P : _ → Prop} {Q : _ → _ → Prop} {c : Comp OSh SIF Γ t} {B₁ B₂ : ℕ}
    (h : SOK P c Q B₁) (hB : B₁ ≤ B₂) : SOK P c Q B₂ :=
  h.conseq (fun _ h => h) (fun _ _ _ h => h) hB

@[reducible] private def toRedTag : SMTag → ReductionDsl.SMTag
  | .tr => .tr | .ch => .ch | .dl => .dl | .ij => .ij | .cr => .cr

@[reducible] private def toValDom : ∀ g : SMTag, ((SIF).dom g).denote → ((F8I).dom (toRedTag g)).denote
  | .tr => TOVAL ((SIF).dom .tr) | .ch => TOVAL ((SIF).dom .ch)
  | .dl => TOVAL ((SIF).dom .dl) | .ij => TOVAL ((SIF).dom .ij)
  | .cr => TOVAL ((SIF).dom .cr)

@[reducible] private def toValCod : ∀ g : SMTag, ((SIF).cod g).denote → ((F8I).cod (toRedTag g)).denote
  | .tr => TOVAL ((SIF).cod .tr) | .ch => TOVAL ((SIF).cod .ch)
  | .dl => TOVAL ((SIF).cod .dl) | .ij => TOVAL ((SIF).cod .ij)
  | .cr => TOVAL ((SIF).cod .cr)

private theorem query_op_src (hc : HC) (g : SMTag) {Γ : List (Ty (SmSrcSig ℓ Pt))}
    {R : (SmAuxT ℓ Pt).denote → Env Γ → Prop}
    {e : Expr OSh Γ ((SIF).dom g)} {Be Bq : ℕ} {D : ((SIF).dom g).denote → Prop}
    {QPost : ((F8I).cod (toRedTag g)).denote → Prop} {SPost : ((SIF).cod g).denote → Prop}
    (hL : SrcLeaf K decT hw0 Wd (KIT hc) R e Be)
    (hpre : ∀ aux ρs, R aux ρs → D (e.eval ρs))
    (hWq : ∀ d, D d → Wd.q (.inr (.inr (toRedTag g))) (toValDom (ℓ := ℓ) (Pt := Pt) g d) ≤ Bq)
    (hA : ∀ d y, D d → A (.inr (.inr (toRedTag g))) (toValDom (ℓ := ℓ) (Pt := Pt) g d) y →
      ValFitsW w (aEnc ℓ Pt) ((F8I).cod (toRedTag g)) y ∧ QPost y)
    (hBack : ∀ v, QPost (toValCod (ℓ := ℓ) (Pt := Pt) g v) → SPost v) :
    SOK (SINV R) (.query (I := SIF) g e) (SPOST R (fun _ _ v => SPost v)) (Be + Bq) := by
  cases g <;>
  exact SessRestRegimeChallSim.SrcOK.query_src (KIT hc) _ (e := e)
    (QPre := fun x _ => ∃ d, x = TOVAL ((SIF).dom _) d ∧ D d) (QPost := fun _ _ y => QPost y) hL
    (sessOK_callQueryVar (W := Fig8G Pt ℓ) (I := F8I) (fSortSM ℓ Pt) (SmAuxT ℓ Pt) Γ _
      (QPre := fun x _ => ∃ d, x = TOVAL ((SIF).dom _) d ∧ D d) (QPost := fun _ _ y => QPost y)
      (fun _ _ ⟨d, hx, hd⟩ => by rw [hx]; exact hWq d hd)
      (fun _ _ y ⟨d, hx, hd⟩ hy => by rw [hx] at hy; exact hA d y hd hy))
    (fun aux ρs hR => ⟨e.eval ρs, rfl, hpre aux ρs hR⟩)
    (fun _ _ y _ hy => by
      obtain ⟨v, rfl⟩ := toVal_surj_sm ((SIF).cod _) y; exact ⟨v, rfl, hBack v hy⟩)

private theorem bind_pair_sa (hc : HC) {Γ : List (Ty (SmSrcSig ℓ Pt))} {a t : Ty (SmSrcSig ℓ Pt)}
    {R : (SmAuxT ℓ Pt).denote → Env Γ → Prop}
    {S : (SmAuxT ℓ Pt).denote → Env Γ → t.denote → Prop} {B : ℕ}
    {s : Expr OSh Γ Mty} {arg : Expr OSh Γ a} {k : Comp OSh SIF (.prod Mty a :: Γ) t}
    (hs0 : OP0 s = true) (ha0 : OP0 arg = true)
    (hfit : ∀ aux ρs, R aux ρs → aux = (idOf .A, idOf .B) ∧ SFW s ρs ∧ SFW arg ρs)
    (hk : SOK (SINV (fun aux ρ' =>
        R aux (envTl ρ') ∧ envHd ρ' = (s.eval (envTl ρ'), arg.eval (envTl ρ'))))
      k (SPOST (fun aux ρ' =>
          R aux (envTl ρ') ∧ envHd ρ' = (s.eval (envTl ρ'), arg.eval (envTl ρ')))
        (fun aux ρ' v => S aux (envTl ρ') v)) B) :
    SOK (SINV R) (.bind (.ret (.pair s arg)) k) (SPOST R S) B :=
  sok_leB (SessRestRegimeChallSim.SrcOK.bind_src
    (ret_src0 hc (e := .pair s arg) (S := fun _ ρs v => v = (s.eval ρs, arg.eval ρs))
      (by simp [opsAll, hs0, ha0]) hfit (fun _ _ _ => rfl)) hk) (by bound_solve)

private theorem ret_record_step (hc : HC) {Γ : List (Ty (SmSrcSig ℓ Pt))} {k : ℕ} {st : Mir}
    (hreach : MR (k + 1) st) {R : (SmAuxT ℓ Pt).denote → Env Γ → Prop}
    {eCt : Expr OSh Γ (.base .ct)} {eS1 : Expr OSh Γ Mty} {eP : Expr OSh Γ .bool}
    {eM : Expr OSh Γ (.base .msg)} {isCh : Bool}
    (hCt0 : OP0 eCt = true) (hS10 : OP0 eS1 = true) (hP0 : OP0 eP = true) (hM0 : OP0 eM = true)
    (hData : ∀ aux ρs, R aux ρs →
      aux = (idOf .A, idOf .B) ∧ SFW eCt ρs ∧ SFW eS1 ρs ∧ SFW eP ρs ∧ SFW eM ρs ∧
      FOB (.inl (some (fig8CtV (eCt.eval ρs)))) ∧ CtOK (eCt.eval ρs) ∧ MsgOK (eM.eval ρs) ∧
      ∃ (s₁ : Mir) (rFlag : Bool),
        st.epMgmt 3 qep (partyDec (eP.eval ρs)) rFlag = some s₁ ∧ eS1.eval ρs = mirrorEnc s₁) :
    SOK (SINV R)
      (.ret (I := SIF) (.pair (.some eCt)
        (mRecordE 3 eS1 eP
          (.pair (.pair eP (.pair (pGet (mEpoch eS1) eP) (.add (pGet (mIdx eS1) eP) (.nat 1))))
            (.pair eM eCt))
          (.bool isCh))))
      (SPOST R (fun _ _ (v : Option (Fig8C Pt) × (Mty).denote) =>
        FOB (.inl (v.1.map (fig8CtV (Pt := Pt)))) ∧ ∃ st', v.2 = mirrorEnc st' ∧ MR k st')) 0 :=
  ret_src0 hc
    (by
      simp only [opsAll, Bool.and_eq_true]
      exact ⟨hCt0, opsAll_mRecordE _ 3 _ _ _ _ hS10 hP0
        (by simp [opsAll, opsAll_pGet, mEpoch, mIdx, hCt0, hS10, hP0, hM0]) rfl⟩)
    (fun aux ρs h => by
      obtain ⟨haux, hctF, hs1F, hpF, hmF, _, _, _, s₁, _, hs₁, hs₁Enc⟩ := hData aux ρs h
      have hreach1 := hreach.epMgmt hs₁
      refine ⟨haux, hctF,
        srcFitsW_mRecordE hs₁Enc (hc.reg.fits_le le_rfl hreach1) hc.reg.hΔ hs1F hpF
          ⟨⟨hpF, srcFitsW_pGet (by simp [srcFitsW, mEpoch, hs1F]) hpF,
            ⟨srcFitsW_pGet (by simp [srcFitsW, mIdx, hs1F]) hpF,
              fits_mono' (by omega) hc.reg.h2, ?_⟩⟩, hmF, hctF⟩ trivial⟩
      change Fits w ((pGet (mIdx eS1) eP).eval ρs + 1)
      rw [mIdx_pGet_eval hs₁Enc]; exact hc.reg.idx_succ_fits le_rfl hreach1 _)
    (fun aux ρs h => by
      obtain ⟨_, _, _, _, _, hbd, hctOk, hmOk, s₁, _, hs₁, hs₁Enc⟩ := hData aux ρs h
      set P := partyDec (eP.eval ρs)
      have hpE : eP.eval ρs = partyEnc P := (partyEnc_partyDec _).symm
      let r_ : Record (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) :=
        ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, eM.eval ρs, eCt.eval ρs⟩
      refine ⟨hbd, s₁.record 3 P () r_ isCh, ?_, hreach.record hs₁ hmOk hctOk⟩
      refine mRecordE_eval 3 eS1 eP _ (.bool isCh) ρs s₁ P r_ hs₁Enc hpE ?_
      simp only [r_, recEnc, posEnc, mEpoch, mIdx, pGet, Expr.eval, hs₁Enc, hpE]
      cases P <;> simp [mirrorEnc, CryptoGames.SM.gsEnc, partyEnc])

/-- **`simInitC`** (`SMSamp.bit` followed by returning the initial mirror state at fuel `q`). -/
theorem simInitC_srcOK (hc : HC) :
    SOK (SINV (fun aux (_ : Env [.unit]) => aux = (idOf .A, idOf .B)))
      (smCall simInitC)
      (SPOST (fun aux (_ : Env [.unit]) => aux = (idOf .A, idOf .B))
        (fun _ _ (v : Unit × (Mty).denote) => ∃ st, v.2 = mirrorEnc st ∧ MR q st)) Bsmp := by
  have h0 : Fits w 0 := fits_mono' (Nat.zero_le _) hc.reg.h2
  unfold simInitC
  refine sok_leB (SessRestRegimeChallSim.SrcOK.bind_src
    (srcOK_sample_smBit (A := A) (Wd := Wd) (enc := aEnc ℓ Pt) hc.hBit)
    (ret_src0 hc (by simp [mMk, opsAll, Expr.v0])
      (fun _ _ ⟨haux, _⟩ => ⟨haux, by simp [srcFitsW, mMk, h0, Expr.v0]⟩)
      (fun _ ρs _ => by
        cases ρs with | cons b _ => exact ⟨{ st := fun _ => (), b := b }, rfl, MirrorReach.init b⟩)))
    (by bound_solve)

/-- **`simSendC`**, parametric in `realEpoch : Option ℕ`. -/
theorem simSendC_srcOK (hc : HC)
    (realEpoch : Option ℕ) (hEp : ∀ i, realEpoch = some i → Fits w i)
    {Γ : List (Ty (SmSrcSig ℓ Pt))}
    (p : Expr OSh Γ .bool) (ep : Expr OSh Γ .nat)
    (mb : Expr OSh Γ (.base .msg)) (r : Expr OSh Γ (.opt (.base .coins)))
    (hp0 : OP0 p = true) (hep0 : OP0 ep = true) (hmb0 : OP0 mb = true) (hr0 : OP0 r = true)
    {R : (SmAuxT ℓ Pt).denote → Env Γ → Prop}
    (hRaux : ∀ aux ρs, R aux ρs → aux = (idOf .A, idOf .B) ∧
      SFW p ρs ∧ SFW ep ρs ∧ SFW mb ρs ∧ SFW r ρs)
    (hQtr : ∀ aux ρs, R aux ρs →
      QTrOk (p.eval ρs, mb.eval ρs, r.eval ρs) ∧
      (realEpoch.isSome → QTrOk (p.eval ρs, lBlank ℓ (mb.eval ρs), r.eval ρs) ∧
        QChOk (p.eval ρs, lBlank ℓ (mb.eval ρs), mb.eval ρs, r.eval ρs))) :
    SOK (SINV R) ((smCall simSendC) realEpoch p ep mb r)
      (SPOST R (fun _ _ (ct? : Option (Fig8C Pt)) =>
        (∀ c, ct? = some c → CtOK c) ∧ FOB (.inl (ct?.map (fig8CtV (Pt := Pt))))))
      (smSendBudget Btr Bch Bblank realEpoch) := by
  have hQTr : ∀ {R' : (SmAuxT ℓ Pt).denote → Env Γ → Prop}
      {e' : Expr OSh Γ ((SIF).dom .tr)} {Be : ℕ},
      SrcLeaf K decT hw0 Wd (KIT hc) R' e' Be → (∀ aux ρs, R' aux ρs → QTrOk (e'.eval ρs)) →
      SOK (SINV R') (.query (I := SIF) .tr e')
        (SPOST R' (fun _ _ (ct? : Option (Fig8C Pt)) =>
          (∀ c, ct? = some c → CtOK c) ∧ FOB (.inl (ct?.map (fig8CtV (Pt := Pt)))))) (Be + Btr) :=
    fun hL hpre => query_op_src hc .tr (D := QTrOk)
      (QPost := fun y => (∀ c, y = some (fig8CtV c) → CtOK c) ∧ FOB (.inl y)) hL hpre
      (fun ⟨p0, m0, r0⟩ h => hc.hTrQ p0 m0 r0 h)
      (fun ⟨p0, m0, r0⟩ y h hy => hc.hTrA p0 m0 r0 y h hy)
      (fun _ hy => by dsimp only [toValCod] at hy; rw [toVal_optCt_eq] at hy; exact ⟨fun c h => hy.1 c (by subst h; rfl), hy.2⟩)
  cases realEpoch with
  | none =>
      unfold simSendC smSendBudget
      exact sok_leB (hQTr (e' := .pair p (.pair mb r))
        (leaf0 hc (by simp [opsAll, hp0, hmb0, hr0]) fun aux ρs hR =>
          ⟨(hRaux aux ρs hR).1,
            ⟨(hRaux aux ρs hR).2.1, (hRaux aux ρs hR).2.2.2.1, (hRaux aux ρs hR).2.2.2.2⟩⟩)
        (fun aux ρs hR => (hQtr aux ρs hR).1)) (by bound_solve)
  | some i =>
      have hiF : Fits w i := hEp i rfl
      have hLift : ∀ {t : Ty (SmSrcSig ℓ Pt)} (e : Expr OSh Γ t),
          opsAll smLiftQFreeOp e = true →
          LiftQFree (W := Fig8G Pt ℓ) C K Dh encPt encT decT lam
            (compilePureAuxExpr (smPureAuxBundle ℓ Pt C Dh encPt encT lam) e) :=
        fun e he => liftQFree_compilePureAuxExpr_of (W := Fig8G Pt ℓ)
          (smPureAuxBundle ℓ Pt C Dh encPt encT lam) smLiftQFreeOp
          (fun o ho => smOpMacro_liftQFree (W := Fig8G Pt ℓ) o ho) e he
      unfold simSendC smSendBudget
      refine sok_leB (SessRestRegimeChallSim.SrcOK.ite_src (KIT hc) (Bbody := Bblank + max Bch Btr)
        (leaf0 hc (e := .eqN ep (.nat i)) (by simp [opsAll, hep0])
          fun aux ρs hR => ⟨(hRaux aux ρs hR).1, ⟨(hRaux aux ρs hR).2.2.1, hiF⟩⟩)
        (sok_leB (query_op_src hc .ch (D := QChOk)
          (QPost := fun y => (∀ c, y = some (fig8CtV c) → CtOK c) ∧ FOB (.inl y))
          ⟨hLift _ (by simp [opsAll, smLiftQFreeOp, opsAll_of_opFree _ p hp0,
              opsAll_of_opFree _ mb hmb0, opsAll_of_opFree _ r hr0]),
            fun aux ρs ⟨hR, _⟩ => ⟨(hRaux aux ρs hR).1,
              ⟨(hRaux aux ρs hR).2.1, ⟨(hRaux aux ρs hR).2.2.2.1, rfl⟩,
                (hRaux aux ρs hR).2.2.2.1, (hRaux aux ρs hR).2.2.2.2⟩, by
              simp only [exprWork, exprWork_eq_zero_of_opFree _ p hp0,
                exprWork_eq_zero_of_opFree _ mb hmb0, exprWork_eq_zero_of_opFree _ r hr0,
                zero_add, add_zero]
              exact macroWork_blank_le hc aux (mb.eval ρs)⟩⟩
          (fun aux ρs ⟨hR, _⟩ => ((hQtr aux ρs hR).2 rfl).2)
          (fun ⟨p0, m0, m1, r0⟩ h => hc.hChQ p0 m0 m1 r0 h)
          (fun ⟨p0, m0, m1, r0⟩ y h hy => hc.hChA p0 m0 m1 r0 y h hy)
          (fun _ hy => by
            dsimp only [toValCod] at hy; rw [toVal_optCt_eq] at hy
            exact ⟨fun c h => hy.1 c (by subst h; rfl), hy.2⟩))
          (by omega))
        (sok_leB (hQTr
          ⟨hLift _ (by simp [opsAll, smLiftQFreeOp, opsAll_of_opFree _ p hp0,
              opsAll_of_opFree _ ep hep0, opsAll_of_opFree _ mb hmb0, opsAll_of_opFree _ r hr0]),
            fun aux ρs ⟨hR, _⟩ => ⟨(hRaux aux ρs hR).1,
              ⟨(hRaux aux ρs hR).2.1,
                ⟨⟨(hRaux aux ρs hR).2.2.1, hiF⟩, by
                  split
                  · exact ⟨(hRaux aux ρs hR).2.2.2.1, rfl⟩
                  · exact (hRaux aux ρs hR).2.2.2.1⟩,
                (hRaux aux ρs hR).2.2.2.2⟩, by
              simp only [exprWork, exprWork_eq_zero_of_opFree _ p hp0,
                exprWork_eq_zero_of_opFree _ ep hep0, exprWork_eq_zero_of_opFree _ mb hmb0,
                exprWork_eq_zero_of_opFree _ r hr0, zero_add, add_zero]
              exact max_le (macroWork_blank_le hc aux (mb.eval ρs)) (Nat.zero_le _)⟩⟩
          (fun aux ρs ⟨hR, _⟩ => by
            by_cases hlt : ep.eval ρs < i
            · simpa [Expr.eval, hlt, fig8SmOpsShallow, CryptoGames.SM.smOps] using
                ((hQtr aux ρs hR).2 rfl).1
            · simpa [Expr.eval, hlt] using (hQtr aux ρs hR).1))
          (by omega))) (by dsimp only; omega)

/-- **`simTransmitC`**, consuming fuel from `k + 1` down to `k`. -/
theorem simTransmitC_srcOK (hc : HC) (k : ℕ) (st : Mir) (hreach : MR (k + 1) st)
    {Γ : List (Ty (SmSrcSig ℓ Pt))} (s : Expr OSh Γ mirrorTy)
    (arg : Expr OSh Γ (.prod .bool (.prod (.base .msg) (.opt (.base .coins)))))
    (hs0 : OP0 s = true) (ha0 : OP0 arg = true) {R : (SmAuxT ℓ Pt).denote → Env Γ → Prop}
    (hR : ∀ aux ρs, R aux ρs → aux = (idOf .A, idOf .B) ∧ s.eval ρs = mirrorEnc st ∧
      QTrOk (arg.eval ρs) ∧ SFW s ρs ∧ SFW arg ρs) :
    SOK (SINV R) ((smCall simTransmitC) 3 qep s arg)
      (SPOST R (fun _ _ (v : Option (Fig8C Pt) × (Mty).denote) =>
        FOB (.inl (v.1.map (fig8CtV (Pt := Pt)))) ∧ ∃ st', v.2 = mirrorEnc st' ∧ MR k st')) Btr := by
  unfold simTransmitC
  refine bind_pair_sa hc hs0 ha0 (fun aux ρs h => ⟨(hR aux ρs h).1, (hR aux ρs h).2.2.2⟩) ?_
  refine sok_leB (SessRestRegimeChallSim.SrcOK.bind_src (Bk := 0)
    (query_op_src hc .tr (D := QTrOk)
      (QPost := fun y => (∀ c, y = some (fig8CtV c) → CtOK c) ∧ FOB (.inl y))
      (SPost := fun ct? => (∀ c, ct? = some c → CtOK c) ∧ FOB (.inl (ct?.map (fig8CtV (Pt := Pt)))))
      (leaf0 hc (by simp [opsAll, Expr.v0]) fun aux _ ⟨h, _⟩ =>
        ⟨(hR aux _ h).1, by simp [srcFitsW, Expr.v0]⟩)
      (fun aux _ ⟨h, heq⟩ => by simp [Expr.eval, heq]; exact (hR aux _ h).2.2.1)
      (fun ⟨p0, m0, r0⟩ h => hc.hTrQ p0 m0 r0 h)
      (fun ⟨p0, m0, r0⟩ y h hy => hc.hTrA p0 m0 r0 y h hy)
      (fun _ hy => by dsimp only [toValCod] at hy; rw [toVal_optCt_eq] at hy; exact ⟨fun c h => hy.1 c (by subst h; rfl), hy.2⟩))
    ?_) (by bound_solve)
  refine sok_leB (SessRestRegimeChallSim.SrcOK.caseOpt_src (KIT hc) (Bb := 0)
    (leaf0 hc (by simp [opsAll, Expr.v0]) fun aux _ ⟨⟨h, _⟩, _⟩ =>
      ⟨(hR aux _ h).1, by simp [srcFitsW, Expr.v0]⟩)
    (sok_leB (ret_src0 hc (by simp [opsAll, Expr.v1])
      (fun aux _ ⟨⟨⟨h, _⟩, _⟩, _⟩ => ⟨(hR aux _ h).1, trivial, by simp [srcFitsW, Expr.v1]⟩)
      (fun aux _ ⟨⟨⟨h, heq⟩, _⟩, _⟩ =>
        ⟨fig8ROutBound_inl_none w n q, st, by simp [Expr.eval, heq]; exact (hR aux _ h).2.1,
          hreach.mono (Nat.le_succ k)⟩)) (Nat.zero_le _))
    ?_) (by bound_solve)
  refine sok_leB (SessRestRegimeChallSim.SrcOK.caseOpt_src (KIT hc) (Bb := 0)
    (leaf0 hc
      (opsAll_mEpMgmtE _ 3 qep _ _ _ (by simp [opsAll, Expr.v2]) (by simp [opsAll, Expr.v2])
        (opsAll_isSomeE _ _ (by simp [opsAll, Expr.v2])))
      (fun aux _ ⟨⟨⟨h, heq⟩, _⟩, _⟩ => ⟨(hR aux _ h).1,
        srcFitsW_mEpMgmtE (by simp [Expr.eval, heq]; exact (hR aux _ h).2.1)
          (hc.reg.fits_le le_rfl hreach) hc.reg.hΔ hc.reg.h2 hc.reg.hqep
          (by simp [srcFitsW, Expr.v2]) (by simp [srcFitsW, Expr.v2])
          (srcFitsW_isSomeE (by simp [srcFitsW, Expr.v2]))⟩))
    (ret_src0 hc (by simp [opsAll, Expr.v0, Expr.v2])
      (fun aux _ ⟨⟨⟨⟨h, _⟩, _⟩, _⟩, _⟩ =>
        ⟨(hR aux _ h).1, by simp [srcFitsW, Expr.v0], by simp [srcFitsW, Expr.v2]⟩)
      (fun aux ρs' ⟨⟨⟨⟨h, heq⟩, hres⟩, hsome⟩, _⟩ => by
        have hct : envHd (envTl ρs') = some (envHd ρs') := by simpa [Expr.eval] using hsome
        have hbd := hres.2; rw [hct] at hbd
        exact ⟨by simpa [Expr.eval] using hbd, st, by simp [Expr.eval, heq]; exact (hR aux _ h).2.1,
          hreach.mono (Nat.le_succ k)⟩))
    (ret_record_step hc hreach (by simp [opsAll, Expr.v1]) (by simp [opsAll, Expr.v0])
      (by simp [opsAll, Expr.v3]) (by simp [opsAll, Expr.v3]) fun aux ρs' hp => by
      rcases hp with ⟨⟨⟨⟨h, heq⟩, hres⟩, hsome⟩, hep⟩
      have hct : envHd (envTl (envTl ρs')) = some (envHd (envTl ρs')) := by
        simpa [Expr.eval] using hsome
      have hbd := hres.2; rw [hct] at hbd
      have hqtr : QTrOk (envHd (envTl (envTl (envTl ρs')))).2 := by
        rw [heq]; exact (hR aux _ h).2.2.1
      obtain ⟨s₁, hs₁, hs₁Enc⟩ := epMgmt_some_of_eval (st := st) (qep := qep)
        (by simp [Expr.eval, heq]; exact (hR aux _ h).2.1) hep
      exact ⟨(hR aux _ h).1, by simp [srcFitsW, Expr.v1], by simp [srcFitsW, Expr.v0],
        by simp [srcFitsW, Expr.v3], by simp [srcFitsW, Expr.v3],
        by simpa [Expr.eval] using hbd, by simpa [Expr.eval] using hres.1 _ hct,
        by simpa [Expr.eval] using hc.hMsgTr _ _ _ hqtr,
        s₁, _, by simpa [Expr.eval] using hs₁, by simpa [Expr.eval] using hs₁Enc⟩)) le_rfl

/-- **`simChallC`**, parametric in `realEpoch : Option ℕ`. -/
theorem simChallC_srcOK (hc : HC)
    (realEpoch : Option ℕ) (hEp : ∀ i, realEpoch = some i → Fits w i)
    (k : ℕ) (st : Mir) (hreach : MR (k + 1) st)
    {Γ : List (Ty (SmSrcSig ℓ Pt))} (s : Expr OSh Γ mirrorTy)
    (arg : Expr OSh Γ (.prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .coins))))))
    (hs0 : OP0 s = true) (ha0 : OP0 arg = true) {R : (SmAuxT ℓ Pt).denote → Env Γ → Prop}
    (hR : ∀ aux ρs, R aux ρs → aux = (idOf .A, idOf .B) ∧ s.eval ρs = mirrorEnc st ∧
      QChOk (arg.eval ρs) ∧ SFW s ρs ∧ SFW arg ρs) :
    SOK (SINV R) ((smCall simChallC) 3 qep realEpoch s arg)
      (SPOST R (fun _ _ (v : Option (Fig8C Pt) × (Mty).denote) =>
        FOB (.inl (v.1.map (fig8CtV (Pt := Pt)))) ∧ ∃ st', v.2 = mirrorEnc st' ∧ MR k st'))
      (smSendBudget Btr Bch Bblank realEpoch) := by
  unfold simChallC
  refine bind_pair_sa hc hs0 ha0 (fun aux ρs h => ⟨(hR aux ρs h).1, (hR aux ρs h).2.2.2⟩) ?_
  refine sok_leB (SessRestRegimeChallSim.SrcOK.caseOpt_src (KIT hc)
    (Bb := smSendBudget Btr Bch Bblank realEpoch)
    (leaf0 hc
      (opsAll_mEpMgmtE _ 3 qep _ _ _ (by simp [opsAll, Expr.v0]) (by simp [opsAll, Expr.v0])
        (opsAll_isSomeE _ _ (by simp [opsAll, Expr.v0])))
      (fun aux _ ⟨h, heq⟩ => ⟨(hR aux _ h).1,
        srcFitsW_mEpMgmtE (by simp [Expr.eval, heq]; exact (hR aux _ h).2.1)
          (hc.reg.fits_le le_rfl hreach) hc.reg.hΔ hc.reg.h2 hc.reg.hqep
          (by simp [srcFitsW, Expr.v0]) (by simp [srcFitsW, Expr.v0])
          (srcFitsW_isSomeE (by simp [srcFitsW, Expr.v0]))⟩))
    (sok_leB (ret_src0 hc (by simp [opsAll, Expr.v0])
      (fun aux _ ⟨⟨h, _⟩, _⟩ => ⟨(hR aux _ h).1, by simp [srcFitsW, Expr.v0]⟩)
      (fun aux _ ⟨⟨h, heq⟩, _⟩ =>
        ⟨fig8ROutBound_inl_none w n q, st, by simp [Expr.eval, heq]; exact (hR aux _ h).2.1,
          hreach.mono (Nat.le_succ k)⟩)) (Nat.zero_le _))
    ?_) (by bound_solve)
  refine sok_leB (SessRestRegimeChallSim.SrcOK.ite_src (KIT hc)
    (Bbody := smSendBudget Btr Bch Bblank realEpoch) (b := .not (mSafeChE 3 .v0 (.fst (.snd .v1))))
    (leaf0 hc (opsAll_mSafeChE _ 3 _ _ (by simp [opsAll, Expr.v0]) (by simp [opsAll, Expr.v1]))
      (fun aux _ ⟨⟨h, heq⟩, hep⟩ => by
        obtain ⟨s₁, hs₁, hs₁Enc⟩ := epMgmt_some_of_eval (st := st) (qep := qep)
          (by simp [Expr.eval, heq]; exact (hR aux _ h).2.1) hep
        exact ⟨(hR aux _ h).1,
          srcFitsW_mSafeChE (by simpa [Expr.eval] using hs₁Enc)
            (hc.reg.fits_le le_rfl (hreach.epMgmt hs₁)) hc.reg.hΔ
            (by simp [srcFitsW, Expr.v0]) (by simp [srcFitsW, Expr.v1])⟩))
    (sok_leB (ret_src0 hc (by simp [opsAll, Expr.v1])
      (fun aux _ ⟨⟨⟨h, _⟩, _⟩, _⟩ => ⟨(hR aux _ h).1, trivial, by simp [srcFitsW, Expr.v1]⟩)
      (fun aux _ ⟨⟨⟨h, heq⟩, _⟩, _⟩ =>
        ⟨fig8ROutBound_inl_none w n q, st, by simp [Expr.eval, heq]; exact (hR aux _ h).2.1,
          hreach.mono (Nat.le_succ k)⟩)) (Nat.zero_le _))
    ?_) (by bound_solve)
  refine sok_leB (SessRestRegimeChallSim.SrcOK.bind_src (Bk := 0)
    (simSendC_srcOK hc realEpoch hEp (.fst (.snd .v1)) (pGet (mEpoch .v0) (.fst (.snd .v1)))
      (.ite (mB (.fst .v1)) (.fst (.snd (.snd (.snd .v1)))) (.fst (.snd (.snd .v1))))
      (.snd (.snd (.snd (.snd .v1))))
      (by simp [opsAll, Expr.v1])
      (opsAll_pGet _ _ _ (by simp [mEpoch, opsAll, Expr.v0]) (by simp [opsAll, Expr.v1]))
      (by simp [mB, opsAll, Expr.v1]) (by simp [opsAll, Expr.v1])
      (fun aux _ ⟨⟨⟨h, _⟩, _⟩, _⟩ => ⟨(hR aux _ h).1, by simp [srcFitsW, Expr.v1],
        srcFitsW_pGet (by simp [srcFitsW, mEpoch, Expr.v0]) (by simp [srcFitsW, Expr.v1]),
        by simp [srcFitsW, mB, Expr.v1], by simp [srcFitsW, Expr.v1]⟩)
      (fun aux ρs' ⟨⟨⟨h, heq⟩, _⟩, _⟩ => by
        have hch : QChOk (envHd (envTl ρs')).2 := by rw [heq]; exact (hR aux _ h).2.2.1
        rcases hcur : (envHd (envTl ρs')).2 with ⟨p0, m₀, m₁, rc⟩; rw [hcur] at hch
        have hb := hc.hBlankTr p0 m₀ m₁ rc (envHd (envTl ρs')).1.2.1 hch
        exact ⟨by simpa [Expr.eval, mB, hcur] using hb.1, fun _ =>
          ⟨by simpa [Expr.eval, mB, hcur] using hb.2,
           by simpa [Expr.eval, mB, hcur] using
             hc.hBlankCh p0 m₀ m₁ rc (envHd (envTl ρs')).1.2.1 hch⟩⟩))
    ?_) (by bound_solve)
  refine sok_leB (SessRestRegimeChallSim.SrcOK.caseOpt_src (KIT hc) (Bb := 0)
    (leaf0 hc (by simp [opsAll, Expr.v0]) fun aux _ ⟨⟨⟨⟨h, _⟩, _⟩, _⟩, _⟩ =>
      ⟨(hR aux _ h).1, by simp [srcFitsW, Expr.v0]⟩)
    (ret_src0 hc (by simp [opsAll, Expr.v2])
      (fun aux _ ⟨⟨⟨⟨⟨h, _⟩, _⟩, _⟩, _⟩, _⟩ =>
        ⟨(hR aux _ h).1, trivial, by simp [srcFitsW, Expr.v2]⟩)
      (fun aux _ ⟨⟨⟨⟨⟨h, heq⟩, _⟩, _⟩, _⟩, _⟩ =>
        ⟨fig8ROutBound_inl_none w n q, st, by simp [Expr.eval, heq]; exact (hR aux _ h).2.1,
          hreach.mono (Nat.le_succ k)⟩))
    (ret_record_step hc hreach (by simp [opsAll, Expr.v0]) (by simp [opsAll, Expr.v2])
      (by simp [opsAll, Expr.v3]) (by simp [opsAll, mB, Expr.v3]) fun aux ρs' hp => by
      rcases hp with ⟨⟨⟨⟨⟨h, heq⟩, hep⟩, _⟩, hres⟩, hsome⟩
      have hct : envHd (envTl ρs') = some (envHd ρs') := by simpa [Expr.eval] using hsome
      have hbd := hres.2; rw [hct] at hbd
      have hqch : QChOk (envHd (envTl (envTl (envTl ρs')))).2 := by
        rw [heq]; exact (hR aux _ h).2.2.1
      have ⟨hm0, hm1⟩ := hc.hMsgCh _ _ _ _ hqch
      obtain ⟨s₁, hs₁, hs₁Enc⟩ := epMgmt_some_of_eval (st := st) (qep := qep)
        (by simp [Expr.eval, heq]; exact (hR aux _ h).2.1) hep
      refine ⟨(hR aux _ h).1, by simp [srcFitsW, Expr.v0], by simp [srcFitsW, Expr.v2],
        by simp [srcFitsW, Expr.v3], by simp only [srcFitsW, mB, Expr.v3]; split <;> trivial,
        by simpa [Expr.eval] using hbd, by simpa [Expr.eval] using hres.1 _ hct, ?_,
        s₁, _, by simpa [Expr.eval] using hs₁, by simpa [Expr.eval] using hs₁Enc⟩
      simp only [Expr.eval, mB, v3_eval]; split_ifs <;> assumption)) le_rfl

private def dlIjComp {Γ : List (Ty (SmSrcSig ℓ Pt))} (isInj : Bool)
    (s : Expr OSh Γ mirrorTy) (arg : Expr OSh Γ (.prod .bool (.base .ct)))
    (kInr : Comp OSh SIF
      (.prod .nat (.prod .nat (.opt (.base .msg))) :: SmRrT ℓ Pt :: .opt (SmRrT ℓ Pt) ::
        .prod Mty (.prod .bool (.base .ct)) :: Γ)
      (.prod (.opt (SmRrT ℓ Pt)) Mty)) : Comp OSh SIF Γ (.prod (.opt (SmRrT ℓ Pt)) Mty) :=
  match isInj with
  | false =>
      .bind (.ret (.pair s arg))
        (.bind (.query (I := SIF) .dl (.snd .v0))
          (.caseOpt .v0 (.ret (.pair .none (.fst .v1)))
            (.caseSum .v0 (.ret (.pair (.some (.inl .unit)) (.fst .v3))) kInr)))
  | true =>
      .bind (.ret (.pair s arg))
        (.bind (.query (I := SIF) .ij (.snd .v0))
          (.caseOpt .v0 (.ret (.pair .none (.fst .v1)))
            (.caseSum .v0 (.ret (.pair (.some (.inl .unit)) (.fst .v3))) kInr)))

private theorem dl_ij_prefix (hc : HC) (isInj : Bool) (k Bq Bk : ℕ) (st : Mir) (hreach : MR (k + 1) st)
    {Γ : List (Ty (SmSrcSig ℓ Pt))} (s : Expr OSh Γ mirrorTy)
    (arg : Expr OSh Γ (.prod .bool (.base .ct))) (hs0 : OP0 s = true) (ha0 : OP0 arg = true)
    {R : (SmAuxT ℓ Pt).denote → Env Γ → Prop} {D : Bool × Fig8C Pt → Prop}
    {QPost : ((F8I).cod (if isInj then .ij else .dl)).denote → Prop}
    {SPost : (SmRrT ℓ Pt).opt.denote → Prop}
    (hR : ∀ aux ρs, R aux ρs → aux = (idOf .A, idOf .B) ∧ s.eval ρs = mirrorEnc st ∧
      D (arg.eval ρs) ∧ SFW s ρs ∧ SFW arg ρs)
    (hWq : ∀ d, D d → Wd.q (.inr (.inr (if isInj then .ij else .dl)))
      (match isInj with | false => TOVAL ((SIF).dom .dl) d | true => TOVAL ((SIF).dom .ij) d) ≤ Bq)
    (hA : ∀ d y, D d → A (.inr (.inr (if isInj then .ij else .dl)))
      (match isInj with | false => TOVAL ((SIF).dom .dl) d | true => TOVAL ((SIF).dom .ij) d) y →
      ValFitsW w (aEnc ℓ Pt) ((F8I).cod (if isInj then .ij else .dl)) y ∧ QPost y)
    (hBack : ∀ v, QPost (match isInj with | false => TOVAL ((SIF).cod .dl) v | true => TOVAL ((SIF).cod .ij) v) → SPost v)
    (kInr : Comp OSh SIF
      (.prod .nat (.prod .nat (.opt (.base .msg))) :: SmRrT ℓ Pt :: .opt (SmRrT ℓ Pt) ::
        .prod Mty (.prod .bool (.base .ct)) :: Γ)
      (.prod (.opt (SmRrT ℓ Pt)) Mty))
    (hK : SOK (SINV (fun aux ρs' =>
        (((R aux (envTl (envTl (envTl (envTl ρs')))) ∧
            envHd (envTl (envTl (envTl ρs'))) =
              (s.eval (envTl (envTl (envTl (envTl ρs')))),
               arg.eval (envTl (envTl (envTl (envTl ρs')))))) ∧
          SPost (envHd (envTl (envTl ρs')))) ∧
          (Expr.v0 (O := OSh)).eval (envTl (envTl ρs')) = some (envHd (envTl ρs'))) ∧
        (Expr.v0 (O := OSh)).eval (envTl ρs') = Sum.inr (envHd ρs')))
      kInr
      (SPOST (fun aux ρs' =>
        (((R aux (envTl (envTl (envTl (envTl ρs')))) ∧
            envHd (envTl (envTl (envTl ρs'))) =
              (s.eval (envTl (envTl (envTl (envTl ρs')))),
               arg.eval (envTl (envTl (envTl (envTl ρs')))))) ∧
          SPost (envHd (envTl (envTl ρs')))) ∧
          (Expr.v0 (O := OSh)).eval (envTl (envTl ρs')) = some (envHd (envTl ρs'))) ∧
        (Expr.v0 (O := OSh)).eval (envTl ρs') = Sum.inr (envHd ρs'))
        (fun _ _ (v : (SmRrT ℓ Pt).opt.denote × (Mty).denote) =>
        FOB (.inr (.inl (TOVAL (.opt (SmRrT ℓ Pt)) v.1))) ∧
          ∃ st', v.2 = mirrorEnc st' ∧ MR k st')) Bk) :
    SOK (SINV R) (dlIjComp isInj s arg kInr)
      (SPOST R (fun _ _ (v : (SmRrT ℓ Pt).opt.denote × (Mty).denote) =>
        FOB (.inr (.inl (TOVAL (.opt (SmRrT ℓ Pt)) v.1))) ∧
          ∃ st', v.2 = mirrorEnc st' ∧ MR k st')) (Bq + Bk) := by
  cases isInj <;> (
    dsimp only [dlIjComp]
    refine bind_pair_sa hc hs0 ha0 (fun aux ρs h => ⟨(hR aux ρs h).1, (hR aux ρs h).2.2.2⟩) ?_
    refine sok_leB (SessRestRegimeChallSim.SrcOK.bind_src (Bk := Bk)
      (query_op_src hc _ (D := D) (QPost := QPost) (SPost := SPost)
        (leaf0 hc (by simp [opsAll, Expr.v0]) fun aux _ ⟨h, _⟩ =>
          ⟨(hR aux _ h).1, by simp [srcFitsW, Expr.v0]⟩)
        (fun aux _ ⟨h, heq⟩ => by simp [Expr.eval, heq]; exact (hR aux _ h).2.2.1)
        hWq hA hBack) ?_) (by bound_solve)
    refine sok_leB (SessRestRegimeChallSim.SrcOK.caseOpt_src (KIT hc) (Bb := Bk)
      (leaf0 hc (by simp [opsAll, Expr.v0]) fun aux _ ⟨⟨h, _⟩, _⟩ =>
        ⟨(hR aux _ h).1, by simp [srcFitsW, Expr.v0]⟩)
      (sok_leB (ret_src0 hc (by simp [opsAll, Expr.v1])
        (fun aux _ ⟨⟨⟨h, _⟩, _⟩, _⟩ => ⟨(hR aux _ h).1, trivial, by simp [srcFitsW, Expr.v1]⟩)
        (fun aux _ ⟨⟨⟨h, heq⟩, _⟩, _⟩ =>
          ⟨fig8ROutBound_inr_inl_none w n q, st, by simp [Expr.eval, heq]; exact (hR aux _ h).2.1,
            hreach.mono (Nat.le_succ k)⟩)) (Nat.zero_le _))
      ?_) (by bound_solve)
    exact sok_leB (SessRestRegimeChallSim.SrcOK.caseSum_src (KIT hc) (Bb := Bk)
      (leaf0 hc (by simp [opsAll, Expr.v0]) fun aux _ ⟨⟨⟨h, _⟩, _⟩, _⟩ =>
        ⟨(hR aux _ h).1, by simp [srcFitsW, Expr.v0]⟩)
      (sok_leB (ret_src0 hc (by simp [opsAll, Expr.v3])
        (fun aux _ ⟨⟨⟨⟨h, _⟩, _⟩, _⟩, _⟩ =>
          ⟨(hR aux _ h).1, trivial, by simp [srcFitsW, Expr.v3]⟩)
        (fun aux _ ⟨⟨⟨⟨h, heq⟩, _⟩, _⟩, _⟩ =>
          ⟨fig8ROutBound_arm1_rejected, st, by simp [Expr.eval, heq]; exact (hR aux _ h).2.1,
            hreach.mono (Nat.le_succ k)⟩)) (Nat.zero_le _))
      hK) (by bound_solve))

/-- **`simDeliverC`**, consuming fuel from `k + 1` down to `k`. -/
theorem simDeliverC_srcOK (hc : HC) (k : ℕ) (st : Mir) (hreach : MR (k + 1) st)
    {Γ : List (Ty (SmSrcSig ℓ Pt))} (s : Expr OSh Γ mirrorTy)
    (arg : Expr OSh Γ (.prod .bool (.base .ct)))
    (hs0 : OP0 s = true) (ha0 : OP0 arg = true) {R : (SmAuxT ℓ Pt).denote → Env Γ → Prop}
    (hR : ∀ aux ρs, R aux ρs → aux = (idOf .A, idOf .B) ∧ s.eval ρs = mirrorEnc st ∧
      QDlOk (arg.eval ρs) ∧ SFW s ρs ∧ SFW arg ρs) :
    SOK (SINV R) ((smCall simDeliverC) q s arg)
      (SPOST R (fun _ _ (v : (SmRrT ℓ Pt).opt.denote × (Mty).denote) =>
        FOB (.inr (.inl (TOVAL (.opt (SmRrT ℓ Pt)) v.1))) ∧ ∃ st', v.2 = mirrorEnc st' ∧ MR k st'))
      (Bdl + q * (BptEq + Blct)) := by
  unfold simDeliverC
  refine dl_ij_prefix hc false k Bdl (q * (BptEq + Blct)) st hreach s arg hs0 ha0
    (QPost := fun y => FOB (.inr (.inl y)))
    (SPost := fun rr? => FOB (.inr (.inl (TOVAL (.opt (SmRrT ℓ Pt)) rr?))))
    hR (fun ⟨p0, c0⟩ h => hc.hDlQ p0 c0 h) (fun ⟨p0, c0⟩ y h hy => hc.hDlA p0 c0 y h hy)
    (fun _ hy => hy) _ ?_
  refine sok_leB (srcOK_caseOpt_mInTransitE (W := Fig8G Pt ℓ) (I := F8I) (I₁ := SIF)
    (hw0 := hw0) (enc := aEnc ℓ Pt) (A := A) (Wd := Wd)
    (smPureAuxBundle ℓ Pt C Dh encPt encT lam).sampMacro
    (smPureAuxBundle ℓ Pt C Dh encPt encT lam).queryMacro
    (Kc := q) (M_len := q) (BptEq := BptEq) (Blct := Blct) (Bb := 0)
    (B₀ := B₀) (qep := qep) (qFuel := q) (k := k + 1) (MsgOK := MsgOK) (CtOK := CtOK)
    (.fst (.v3 (O := OSh))) (otherE (.fst (.snd .v3))) (.snd (.snd .v3))
    _ _ (fun _ => st) hc.reg.hK hc.hPtEq rfl rfl rfl
    (fun aux ρs' ⟨⟨⟨⟨h, heq⟩, _⟩, _⟩, _⟩ => by
      refine ⟨?_, by simp [Expr.v3, compilePureAuxExpr, exprFitsW],
        by simp [Expr.v3, compilePureAuxExpr, exprWork],
        by simp [otherE, Expr.v3, compilePureAuxExpr, exprFitsW],
        by simp [otherE, Expr.v3, compilePureAuxExpr, exprWork],
        by simp [Expr.v3, compilePureAuxExpr, exprFitsW],
        by simp [Expr.v3, compilePureAuxExpr, exprWork],
        hreach, by rw [List.length_take]; exact Nat.min_le_left _ _, fun r₀ hr₀ => ?_⟩
      · rcases ρs' with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨x3, _⟩⟩⟩⟩
        exact congrArg (TOVAL mirrorTy)
          (by simp only [envHd, envTl] at heq; rw [heq]; exact (hR aux _ h).2.1 :
            x3.1 = mirrorEnc st)
      · have hqdl : QDlOk (envHd (envTl (envTl (envTl ρs')))).2 := by
          rw [heq]; exact (hR aux _ h).2.2.1
        rcases ρs' with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨x3, _⟩⟩⟩⟩
        exact hc.hLctEq r₀.ct x3.2.2 (hreach.trans_ok r₀ hr₀).2.2.2 ⟨x3.2.1, hqdl⟩)
    (ret_src0 hc (by simp [opsAll, Expr.v0, Expr.v3])
      (fun aux _ ⟨⟨⟨⟨h, _⟩, _⟩, _⟩, _⟩ =>
        ⟨(hR aux _ h).1, by simp [srcFitsW, Expr.v0], by simp [srcFitsW, Expr.v3]⟩)
      (fun aux ρs' ⟨⟨⟨⟨h, heq⟩, hres⟩, hsome⟩, hinr⟩ => by
        simp only [v0_eval] at hsome hinr
        have hbd := hres; rw [hsome, hinr] at hbd
        exact ⟨by simpa [Expr.eval] using hbd, st, by simp [Expr.eval, heq]; exact (hR aux _ h).2.1,
          hreach.mono (Nat.le_succ k)⟩))
    (ret_src0 hc
      (by
        simp [opsAll, Expr.v0, Expr.v1, Expr.v4, recPos]
        exact ⟨opsAll_mChallContainsE _ q _ _ rfl rfl, opsAll_mAcceptE _ q _ _ _ rfl rfl rfl⟩)
      (fun aux _ ⟨⟨⟨⟨⟨h, heq⟩, _⟩, _⟩, _⟩, _⟩ => ⟨(hR aux _ h).1,
        ⟨trivial, trivial,
          srcFitsW_mChallContainsE hc.reg.hK (by simp [srcFitsW, Expr.v4])
            (by simp [recPos, srcFitsW, Expr.v0]), by split <;> trivial⟩,
        srcFitsW_mAcceptE (by simp [Expr.eval, heq]; exact (hR aux _ h).2.1)
          (hc.reg.fits_le le_rfl hreach) hc.reg.hK
          (by simp [srcFitsW, Expr.v4]) (by simp [srcFitsW, Expr.v4])
          (by simp [recPos, srcFitsW, Expr.v0])⟩)
      (fun aux ρs' ⟨⟨⟨⟨⟨h, heq⟩, hres⟩, hsome⟩, hinr⟩, r₀, hr₀mem, hr₀eq⟩ => by
        have hst : (envHd (envTl (envTl (envTl (envTl ρs'))))).1 = mirrorEnc st := by
          rw [heq]; exact (hR aux _ h).2.1
        simp only [v0_eval] at hsome hinr
        have hbd := hres; rw [hsome, hinr] at hbd
        rcases hcur : envHd (envTl ρs') with ⟨t', i', m⟩; rw [hcur] at hbd
        have hOut : FOB (.inr (.inl (TOVAL (.opt (SmRrT ℓ Pt)) (some (.inr (t', i',
            if (mChallContainsE q (.fst (.v4 (O := OSh))) (recPos .v0)).eval ρs'
            then none else m)))))) := by
          split_ifs
          · exact fig8ROutBound_arm1_mask t' i' (TOVAL (.opt (.base .msg)) m) hbd
          · exact hbd
        set P := partyDec (envHd (envTl (envTl (envTl (envTl ρs'))))).2.1
        have hpE : (envHd (envTl (envTl (envTl (envTl ρs'))))).2.1 = partyEnc P :=
          (partyEnc_partyDec _).symm
        obtain ⟨hep, hidx, _, _⟩ := hreach.trans_ok r₀ hr₀mem
        refine ⟨by convert hOut using 3; simp only [Expr.eval, v1_eval, hcur],
          { st with comp := st.comp.take q }.accept P () r₀.pos, ?_,
          hreach.accept_take P r₀.pos (le_trans hep (le_max_left _ _))
            (le_trans hidx (le_max_left _ _))⟩
        refine mAcceptE_eval_trunc q (.fst (.v4 (O := OSh))) (.fst (.snd .v4)) (recPos .v0) ρs'
          st P r₀.pos (by have := hreach.trans_le; omega) (by have := hreach.chall_le; omega)
          (by simpa [Expr.eval] using hst) (by simpa [Expr.eval] using hpE)
          (by simp only [recPos, Expr.eval, v0_eval]; rw [hr₀eq]; rfl)))) (by bound_solve)

/-- **`simInjectC`**, consuming fuel from `k + 1` down to `k`. -/
theorem simInjectC_srcOK (hc : HC) (k : ℕ) (st : Mir) (hreach : MR (k + 1) st)
    {Γ : List (Ty (SmSrcSig ℓ Pt))} (s : Expr OSh Γ mirrorTy)
    (arg : Expr OSh Γ (.prod .bool (.base .ct)))
    (hs0 : OP0 s = true) (ha0 : OP0 arg = true) {R : (SmAuxT ℓ Pt).denote → Env Γ → Prop}
    (hR : ∀ aux ρs, R aux ρs → aux = (idOf .A, idOf .B) ∧ s.eval ρs = mirrorEnc st ∧
      QIjOk (arg.eval ρs) ∧ SFW s ρs ∧ SFW arg ρs) :
    SOK (SINV R) ((smCall simInjectC) q s arg)
      (SPOST R (fun _ _ (v : (SmRrT ℓ Pt).opt.denote × (Mty).denote) =>
        FOB (.inr (.inl (TOVAL (.opt (SmRrT ℓ Pt)) v.1))) ∧ ∃ st', v.2 = mirrorEnc st' ∧ MR k st'))
      Bij := by
  unfold simInjectC
  refine sok_leB (dl_ij_prefix hc true k Bij 0 st hreach s arg hs0 ha0
    (QPost := fun y => FOB (.inr (.inl y)) ∧
      ∀ t' i' m, y = some (.inr (t', i', m)) → t' ≤ B₀ ∧ i' ≤ B₀)
    (SPost := fun rr? => FOB (.inr (.inl (TOVAL (.opt (SmRrT ℓ Pt)) rr?))) ∧
      ∀ t' i' m, TOVAL (.opt (SmRrT ℓ Pt)) rr? = some (.inr (t', i', m)) → t' ≤ B₀ ∧ i' ≤ B₀)
    hR (fun ⟨p0, c0⟩ h => hc.hIjQ p0 c0 h) (fun ⟨p0, c0⟩ y h hy => hc.hIjA p0 c0 y h hy)
    (fun _ hy => hy) _
    (ret_src0 hc
      (by
        simp only [opsAll, Bool.and_eq_true]
        exact ⟨by simp [opsAll, Expr.v0],
          opsAll_mAcceptE _ q _ _ _ (by simp [opsAll, Expr.v3]) (by simp [opsAll, Expr.v3])
            (by simp [otherE, opsAll, Expr.v0, Expr.v3])⟩)
      (fun aux _ ⟨⟨⟨⟨h, heq⟩, _⟩, _⟩, _⟩ => ⟨(hR aux _ h).1, trivial,
        srcFitsW_mAcceptE (by simp [Expr.eval, heq]; exact (hR aux _ h).2.1)
          (hc.reg.fits_le le_rfl hreach) hc.reg.hK
          (by simp [srcFitsW, Expr.v3]) (by simp [srcFitsW, Expr.v3])
          (by simp [otherE, srcFitsW, Expr.v0, Expr.v3])⟩)
      (fun aux ρs' ⟨⟨⟨⟨h, heq⟩, hres⟩, hsome⟩, hinr⟩ => by
        simp only [v0_eval] at hsome hinr
        rcases hcur : envHd ρs' with ⟨t', i', m⟩
        have ⟨ht', hi'⟩ := hres.2 t' i' (TOVAL (.opt (.base .msg)) m) (by rw [hsome, hinr, hcur]; rfl)
        have hbd := hres.1; rw [hsome, hinr] at hbd
        set P := partyDec (envHd (envTl (envTl (envTl ρs')))).2.1
        have hpE : (envHd (envTl (envTl (envTl ρs')))).2.1 = partyEnc P := (partyEnc_partyDec _).symm
        let pos : Pos := ⟨P.other, t', i'⟩
        refine ⟨by simpa [Expr.eval] using hbd, { st with comp := st.comp.take q }.accept P () pos, ?_,
          hreach.accept_take P pos (le_trans ht' (le_max_right _ _))
            (le_trans hi' (le_max_right _ _))⟩
        refine mAcceptE_eval_trunc q (.fst (.v3 (O := OSh))) (.fst (.snd .v3)) _ ρs' st P pos
          (by have := hreach.trans_le; omega) (by have := hreach.chall_le; omega)
          (by simp [Expr.eval, heq]; exact (hR aux _ h).2.1) (by simpa [Expr.eval] using hpE) ?_
        simp [pos, posEnc, otherE, Expr.eval, hcur, hpE, ← partyEnc_other]))) (by bound_solve)

/-- **`simCorrC`**, consuming fuel from `k + 1` down to `k`. -/
theorem simCorrC_srcOK (hc : HC) (k : ℕ) (st : Mir) (hreach : MR (k + 1) st)
    {Γ : List (Ty (SmSrcSig ℓ Pt))} (s : Expr OSh Γ mirrorTy) (p : Expr OSh Γ .bool)
    (hs0 : OP0 s = true) (hp0 : OP0 p = true) {R : (SmAuxT ℓ Pt).denote → Env Γ → Prop}
    (hR : ∀ aux ρs, R aux ρs → aux = (idOf .A, idOf .B) ∧ s.eval ρs = mirrorEnc st ∧
      QCrOk (p.eval ρs) ∧ SFW s ρs ∧ SFW p ρs) :
    SOK (SINV R) ((smCall simCorrC) q s p)
      (SPOST R (fun _ _ (v : Option (Fig8St Pt) × (Mty).denote) =>
        FOB (.inr (.inr (v.1.map (fig8StV (ℓ := ℓ))))) ∧
          (∀ pr rk vs? vrTbl γv cur? tc,
            v.1.map (fig8StV (ℓ := ℓ)) = some (pr, (rk, (vs?, (vrTbl, (γv, (cur?, tc)))))) →
            ∀ j > tc, vrTbl j = none) ∧
          ∃ st', v.2 = mirrorEnc st' ∧ MR k st')) Bcr := by
  unfold simCorrC
  refine bind_pair_sa hc hs0 hp0 (fun aux ρs h => ⟨(hR aux ρs h).1, (hR aux ρs h).2.2.2⟩) ?_
  refine sok_leB (SessRestRegimeChallSim.SrcOK.bind_src (Bk := 0)
    (query_op_src hc .cr (D := QCrOk)
      (QPost := fun y => FOB (.inr (.inr y)) ∧
        ∀ pr rk vs? vrTbl γv cur? tc,
          y = some (pr, (rk, (vs?, (vrTbl, (γv, (cur?, tc)))))) → ∀ j > tc, vrTbl j = none)
      (SPost := fun st? => FOB (.inr (.inr (st?.map (fig8StV (ℓ := ℓ))))) ∧
        ∀ pr rk vs? vrTbl γv cur? tc,
          st?.map (fig8StV (ℓ := ℓ)) = some (pr, (rk, (vs?, (vrTbl, (γv, (cur?, tc)))))) →
          ∀ j > tc, vrTbl j = none)
      (leaf0 hc (by simp [opsAll, Expr.v0]) fun aux _ ⟨h, _⟩ =>
        ⟨(hR aux _ h).1, by simp [srcFitsW, Expr.v0]⟩)
      (fun aux _ ⟨h, heq⟩ => by simp [Expr.eval, heq]; exact (hR aux _ h).2.2.1)
      (fun p0 h => hc.hCrQ p0 h) (fun p0 y h hy => hc.hCrA p0 y h hy)
      (fun _ hy => by dsimp only [toValCod] at hy; rw [toVal_optSt_eq] at hy; exact hy)) ?_) (by bound_solve)
  exact sok_leB (SessRestRegimeChallSim.SrcOK.ite_src (KIT hc) (Bbody := 0)
    (leaf0 hc (opsAll_isSomeE _ _ (by simp [opsAll, Expr.v0]))
      fun aux _ ⟨⟨h, _⟩, _⟩ => ⟨(hR aux _ h).1, srcFitsW_isSomeE (by simp [srcFitsW, Expr.v0])⟩)
    (ret_src0 hc
      (by
        simp only [opsAll, Bool.and_eq_true]
        exact ⟨by simp [opsAll, Expr.v0],
          opsAll_mAfterCorrE _ q _ _ (by simp [opsAll, Expr.v1]) (by simp [opsAll, Expr.v1])⟩)
      (fun aux _ ⟨⟨⟨h, heq⟩, _⟩, _⟩ => ⟨(hR aux _ h).1, trivial,
        srcFitsW_mAfterCorrE (by simp [Expr.eval, heq]; exact (hR aux _ h).2.1)
          (hc.reg.fits_le le_rfl hreach) hc.reg.hK
          (by simp [srcFitsW, Expr.v1]) (by simp [srcFitsW, Expr.v1])⟩)
      (fun aux ρs' ⟨⟨⟨h, heq⟩, hres⟩, _⟩ => by
        set P := partyDec (envHd (envTl ρs')).2
        have hpE : (envHd (envTl ρs')).2 = partyEnc P := (partyEnc_partyDec _).symm
        exact ⟨by simpa [Expr.eval] using hres.1, by simpa [Expr.eval] using hres.2, st.afterCorr P,
          mAfterCorrE_eval q (.fst (.v1 (O := OSh))) (.snd .v1) ρs' st P
            (by have := hreach.trans_le; omega) (by simp [Expr.eval, heq]; exact (hR aux _ h).2.1)
            (by simpa [Expr.eval] using hpE),
          hreach.afterCorr P⟩))
    (ret_src0 hc (by simp [opsAll, Expr.v0, Expr.v1])
      (fun aux _ ⟨⟨⟨h, _⟩, _⟩, _⟩ => ⟨(hR aux _ h).1, by simp [srcFitsW, Expr.v0, Expr.v1]⟩)
      (fun aux _ ⟨⟨⟨h, heq⟩, hres⟩, _⟩ =>
        ⟨by simpa [Expr.eval] using hres.1, by simpa [Expr.eval] using hres.2, st,
          by simp [Expr.eval, heq]; exact (hR aux _ h).2.1, hreach.mono (Nat.le_succ k)⟩)))
    (by bound_solve)

/-- **`simHandleC q 3 qep realEpoch`**, dispatching all 5 `SQ` arms in source-invariant form. -/
theorem simHandleC_srcOK (hc : HC)
    (realEpoch : Option ℕ) (hEp : ∀ i, realEpoch = some i → Fits w i)
    (k : ℕ) (st : Mir) (hreach : MR (k + 1) st)
    (sq : (SmSQ ℓ Pt).denote) (hsq : SmQOk QTrOk QChOk QDlOk QIjOk QCrOk sq) :
    SOK (SINV (fun aux (ρs : Env [mirrorTy, SmSQ ℓ Pt]) =>
        aux = (idOf .A, idOf .B) ∧ envHd ρs = mirrorEnc st ∧ envHd (envTl ρs) = sq))
      ((smCall simHandleC) q 3 qep realEpoch)
      (SPOST (fun aux (ρs : Env [mirrorTy, SmSQ ℓ Pt]) =>
          aux = (idOf .A, idOf .B) ∧ envHd ρs = mirrorEnc st ∧ envHd (envTl ρs) = sq)
        (fun _ _ (v : (SmSR ℓ Pt).denote × (Mty).denote) => SmSrcOutOk w n q sq v.1 ∧
          ∃ st', v.2 = mirrorEnc st' ∧ MR k st'))
      (smHandleBudget q Btr Bch Bdl Bij Bcr BptEq Blct Bblank realEpoch) := by
  let Bmax := smHandleBudget q Btr Bch Bdl Bij Bcr BptEq Blct Bblank realEpoch
  let OutP : (SmSR ℓ Pt).denote × (Mty).denote → Prop := fun v =>
    SmSrcOutOk w n q sq v.1 ∧ ∃ st', v.2 = mirrorEnc st' ∧ MR k st'
  have hArm : ∀ {Γ : List (Ty (SmSrcSig ℓ Pt))} {a : Ty (SmSrcSig ℓ Pt)} {B : ℕ}
      {R : (SmAuxT ℓ Pt).denote → Env Γ → Prop} {P1 : a.denote → Prop}
      {c : Comp OSh SIF Γ (.prod a Mty)}
      (eWrap : Expr OSh (.prod a Mty :: Γ) (.prod (SmSR ℓ Pt) Mty)),
      OP0 eWrap = true → (∀ aux ρs, R aux ρs → aux = (idOf .A, idOf .B)) →
      (∀ ρs, SFW eWrap ρs) →
      SOK (SINV R) c (SPOST R (fun _ _ v => P1 v.1 ∧ ∃ st', v.2 = mirrorEnc st' ∧ MR k st')) B →
      B ≤ Bmax →
      (∀ aux ρs v, R aux ρs → P1 v.1 →
        SmSrcOutOk w n q sq (eWrap.eval (.cons v ρs)).1 ∧ (eWrap.eval (.cons v ρs)).2 = v.2) →
      SOK (SINV R) (.bind c (.ret eWrap)) (SPOST R (fun _ _ v => OutP v)) Bmax :=
    fun eWrap hfree haux hfw hcC hB hmap =>
      sok_leB (SessRestRegimeChallSim.SrcOK.bind_src hcC
        (ret_src0 hc hfree (fun aux ρs' ⟨hR, _⟩ => ⟨haux aux _ hR, hfw ρs'⟩)
          (fun aux ρs' ⟨hR, hp1, st', hst', hmr'⟩ => by
            rcases ρs' with _ | ⟨v, ρs⟩
            have ⟨ho, h2⟩ := hmap aux ρs v hR hp1; exact ⟨ho, st', h2.trans hst', hmr'⟩)))
        (by bound_solve)
  have hSplit : ∀ {Γ : List (Ty (SmSrcSig ℓ Pt))} {a b : Ty (SmSrcSig ℓ Pt)}
      {R : (SmAuxT ℓ Pt).denote → Env (.sum a b :: Γ) → Prop}
      {cl : Comp OSh SIF (a :: .sum a b :: Γ) (.prod (SmSR ℓ Pt) Mty)}
      {cr : Comp OSh SIF (b :: .sum a b :: Γ) (.prod (SmSR ℓ Pt) Mty)},
      (∀ aux ρs, R aux ρs → aux = (idOf .A, idOf .B)) →
      SOK (SINV (fun aux ρ' => R aux (envTl ρ') ∧ (Expr.v0 (O := OSh)).eval (envTl ρ') = .inl (envHd ρ')))
        cl (SPOST _ (fun _ _ v => OutP v)) Bmax →
      SOK (SINV (fun aux ρ' => R aux (envTl ρ') ∧ (Expr.v0 (O := OSh)).eval (envTl ρ') = .inr (envHd ρ')))
        cr (SPOST _ (fun _ _ v => OutP v)) Bmax →
      SOK (SINV R) (.caseSum .v0 cl cr) (SPOST R (fun _ _ v => OutP v)) Bmax :=
    fun haux hl hr => sok_leB (SessRestRegimeChallSim.SrcOK.caseSum_src (KIT hc) (Bb := Bmax)
      (leaf0 hc (e := .v0) (by simp [opsAll, Expr.v0])
        fun aux ρs h => ⟨haux aux ρs h, by simp [srcFitsW, Expr.v0]⟩) hl hr) (by bound_solve)
  let PTr : Option (Fig8C Pt) → Prop := fun ct? => FOB (.inl (ct?.map (fig8CtV (Pt := Pt))))
  let PDl : (SmRrT ℓ Pt).opt.denote → Prop := fun rr? =>
    FOB (.inr (.inl (TOVAL (.opt (SmRrT ℓ Pt)) rr?)))
  let PCr : Option (Fig8St Pt) → Prop := fun st? =>
    FOB (.inr (.inr (st?.map (fig8StV (ℓ := ℓ))))) ∧
      ∀ pr rk vs? vrTbl γv cur? tc,
        st?.map (fig8StV (ℓ := ℓ)) = some (pr, (rk, (vs?, (vrTbl, (γv, (cur?, tc)))))) →
        ∀ j > tc, vrTbl j = none
  unfold simHandleC
  refine sok_leB (SessRestRegimeChallSim.SrcOK.caseSum_src (KIT hc) (Bb := Bmax)
    (leaf0 hc (by simp [opsAll, Expr.v1]) fun _ _ h => ⟨h.1, by simp [srcFitsW, Expr.v1]⟩)
    ?_ ?_) (by bound_solve)
  · refine hSplit (fun _ _ hp => hp.1.1) ?_ ?_
    · refine hSplit (fun _ _ hp => hp.1.1.1) ?_ ?_
      · refine hSplit (fun _ _ hp => hp.1.1.1.1) ?_ ?_
        · refine hArm (B := Btr) (P1 := PTr) _ (by simp [opsAll, Expr.v0])
            (fun _ _ hp => hp.1.1.1.1.1) (fun _ => by simp [srcFitsW, Expr.v0]) ?_
            (by dsimp [Bmax, smHandleBudget]; bound_solve)
            (fun _ _ _ ⟨⟨⟨⟨⟨_, _, hq⟩, h1⟩, h2⟩, h3⟩, h4⟩ hbd => by
              simp only [v0_eval, v1_eval] at h1 h2 h3 h4
              exact ⟨by rw [← hq, h1, h2, h3, h4]; exact hbd, rfl⟩)
          exact simTransmitC_srcOK hc k st hreach (.v4 (O := OSh)) .v0
            (by simp [opsAll, Expr.v4]) (by simp [opsAll, Expr.v0])
            (fun _ _ ⟨⟨⟨⟨⟨haux, hst, hq⟩, h1⟩, h2⟩, h3⟩, h4⟩ => by
              simp only [v0_eval, v1_eval] at h1 h2 h3 h4; rw [← hq, h1, h2, h3, h4] at hsq
              dsimp only [SmQOk] at hsq
              exact ⟨haux, by simpa [Expr.eval] using hst, by simpa [Expr.eval] using hsq,
                by simp [srcFitsW, Expr.v4], by simp [srcFitsW, Expr.v0]⟩)
        · refine hArm (B := smSendBudget Btr Bch Bblank realEpoch) (P1 := PTr) _
            (by simp [opsAll, Expr.v0]) (fun _ _ hp => hp.1.1.1.1.1)
            (fun _ => by simp [srcFitsW, Expr.v0]) ?_
            (by dsimp [Bmax, smHandleBudget]; bound_solve)
            (fun _ _ _ ⟨⟨⟨⟨⟨_, _, hq⟩, h1⟩, h2⟩, h3⟩, h4⟩ hbd => by
              simp only [v0_eval, v1_eval] at h1 h2 h3 h4
              exact ⟨by rw [← hq, h1, h2, h3, h4]; exact hbd, rfl⟩)
          exact simChallC_srcOK hc realEpoch hEp k st hreach (.v4 (O := OSh)) .v0
            (by simp [opsAll, Expr.v4]) (by simp [opsAll, Expr.v0])
            (fun _ _ ⟨⟨⟨⟨⟨haux, hst, hq⟩, h1⟩, h2⟩, h3⟩, h4⟩ => by
              simp only [v0_eval, v1_eval] at h1 h2 h3 h4; rw [← hq, h1, h2, h3, h4] at hsq
              dsimp only [SmQOk] at hsq
              exact ⟨haux, by simpa [Expr.eval] using hst, by simpa [Expr.eval] using hsq,
                by simp [srcFitsW, Expr.v4], by simp [srcFitsW, Expr.v0]⟩)
      · refine hArm (B := Bdl + q * (BptEq + Blct)) (P1 := PDl) _ (by simp [opsAll, Expr.v0])
          (fun _ _ hp => hp.1.1.1.1) (fun _ => by simp [srcFitsW, Expr.v0]) ?_
          (by dsimp [Bmax, smHandleBudget]; bound_solve)
          (fun _ _ _ ⟨⟨⟨⟨_, _, hq⟩, h1⟩, h2⟩, h3⟩ hbd => by
            simp only [v0_eval, v1_eval] at h1 h2 h3
            exact ⟨by rw [← hq, h1, h2, h3]; exact hbd, rfl⟩)
        exact simDeliverC_srcOK hc k st hreach (.v3 (O := OSh)) .v0
          (by simp [opsAll, Expr.v3]) (by simp [opsAll, Expr.v0])
          (fun _ _ ⟨⟨⟨⟨haux, hst, hq⟩, h1⟩, h2⟩, h3⟩ => by
            simp only [v0_eval, v1_eval] at h1 h2 h3; rw [← hq, h1, h2, h3] at hsq
            dsimp only [SmQOk] at hsq
            exact ⟨haux, by simpa [Expr.eval] using hst, by simpa [Expr.eval] using hsq,
              by simp [srcFitsW, Expr.v3], by simp [srcFitsW, Expr.v0]⟩)
    · refine hArm (B := Bij) (P1 := PDl) _ (by simp [opsAll, Expr.v0]) (fun _ _ hp => hp.1.1.1)
        (fun _ => by simp [srcFitsW, Expr.v0]) ?_
        (by dsimp [Bmax, smHandleBudget]; bound_solve)
        (fun _ _ _ ⟨⟨⟨_, _, hq⟩, h1⟩, h2⟩ hbd => by
          simp only [v0_eval, v1_eval] at h1 h2
          exact ⟨by rw [← hq, h1, h2]; exact hbd, rfl⟩)
      exact simInjectC_srcOK hc k st hreach (.v2 (O := OSh)) .v0
        (by simp [opsAll, Expr.v2]) (by simp [opsAll, Expr.v0])
        (fun _ _ ⟨⟨⟨haux, hst, hq⟩, h1⟩, h2⟩ => by
          simp only [v0_eval, v1_eval] at h1 h2; rw [← hq, h1, h2] at hsq
          dsimp only [SmQOk] at hsq
          exact ⟨haux, by simpa [Expr.eval] using hst, by simpa [Expr.eval] using hsq,
            by simp [srcFitsW, Expr.v2], by simp [srcFitsW, Expr.v0]⟩)
  · refine hArm (B := Bcr) (P1 := PCr) _ (by simp [opsAll, Expr.v0]) (fun _ _ hp => hp.1.1)
      (fun _ => by simp [srcFitsW, Expr.v0]) ?_
      (by dsimp [Bmax, smHandleBudget]; bound_solve)
      (fun _ _ _ ⟨⟨_, _, hq⟩, hsum⟩ hbd => by
        simp only [v1_eval] at hsum; exact ⟨by rw [← hq, hsum]; exact hbd, rfl⟩)
    exact (simCorrC_srcOK hc k st hreach (.v1 (O := OSh)) .v0
      (by simp [opsAll, Expr.v1]) (by simp [opsAll, Expr.v0])
      (fun _ _ ⟨⟨haux, hst, hq⟩, hsum⟩ => by
        simp only [v1_eval] at hsum; rw [← hq, hsum] at hsq
        dsimp only [SmQOk] at hsq
        exact ⟨haux, by simpa [Expr.eval] using hst, by simpa [Expr.eval] using hsq,
          by simp [srcFitsW, Expr.v1], by simp [srcFitsW, Expr.v0]⟩)).conseq (fun _ h => h)
      (fun _ _ _ ⟨aux, ρs, v, h1, h2, h3, ha, hb, hc'⟩ => ⟨aux, ρs, v, h1, h2, h3, ⟨ha, hb⟩, hc'⟩)
      le_rfl

/-- **`challSimProg.finish`** (`return b'`, budget `0`). -/
theorem challSim_finish_srcOK (hc : HC) :
    SOK (SINV (fun aux (_ : Env [mirrorTy, .bool]) => aux = (idOf .A, idOf .B)))
      (.ret (I := SIF) (.var (.succ .zero)))
      (SPOST (fun aux (_ : Env [mirrorTy, .bool]) => aux = (idOf .A, idOf .B))
        (fun _ _ _ => True)) 0 :=
  ret_src0 hc (by simp [opsAll]) (fun _ _ h => ⟨h, trivial⟩) (fun _ _ _ => trivial)

/-- **`privRedBProg.finish`** (`return boolEq (mB st) b'`, budget `0`). -/
theorem privRedB_finish_srcOK (hc : HC) :
    SOK (SINV (fun aux (_ : Env [mirrorTy, .bool]) => aux = (idOf .A, idOf .B)))
      (.ret (I := SIF) (boolEq (mB .v0) (.var (.succ .zero))))
      (SPOST (fun aux (_ : Env [mirrorTy, .bool]) => aux = (idOf .A, idOf .B))
        (fun _ _ _ => True)) 0 :=
  ret_src0 hc (by simp [boolEq, mB, opsAll, Expr.v0])
    (fun _ ρs h => ⟨h, by
      rcases ρs with _ | ⟨x, _⟩
      simp [boolEq, mB, srcFitsW, Expr.v0, Expr.eval]⟩)
    (fun _ _ _ => trivial)

end Handlers

end Computational.Proofs.WordRAM.Session.ChallSimHandlers

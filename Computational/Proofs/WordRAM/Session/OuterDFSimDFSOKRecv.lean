/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto  -- proof-setup: allow-public-import parseRecvAtomicC, knownSeedDecryptAtomicFastC, parseOutT, and kDecOutT appear in exported ParseRecvDFSpec, KnownSeedDFSpec, and theorem signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKRecvBase  -- proof-setup: allow-public-import dfStepHaltedC, dfRecvHookC, dfStepShp, dfStepShpAmb, WireSnapMkPubDFSessOK, and DFReach appear in exported theorem and spec signatures
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.Game.PromotedCostedReds.SimFig8Kept
import Computational.Proofs.Game.PromotedCostedReds.SimFig8State
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs
import Computational.Proofs.WordRAM.Session.Fig8CkaOpLift
import Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift
import Computational.Proofs.WordRAM.Session.OuterDFRegimeSimStep
import Computational.Proofs.WordRAM.Session.OuterDFSimBridge
import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift
import Computational.Proofs.WordRAM.Session.OuterDFSliceInst
import Computational.Proofs.WordRAM.Session.SessLiftSOK
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# `SessOK` for `simDeliverForge` Halted Receive Arm & Full `dfStepHaltedC` (`OuterDFSimDFSOKRecv`)

**Not trusted.** Completes per-step `SessOK` verification of
`(v1SessionRedsHaltedClamped …).simDeliverForge` within
`outerSessXS ℓ n q = 940 * n + 2 ^ 20 * ℓ + 2 ^ 42 * (q + 2)` at `spqrSiteD1600`, instantiating
shared target-polymorphic receive functors from `OuterDFRegimeSimStep` and
`AutoSessOuterdfSimRecv`.
-/

public section

set_option autoImplicit false

open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto GhostState IdentityKey PublicKey maxForwardJumps)
open CryptoGames.SM (pGet)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8DFG SessG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits RAMWidthOK)
open ReductionDsl (B BV256 Env Expr GhostStT PK PlainT PtT SMTagDF Ty U64 atomicSessionOps
  atomicSig bits e2eSessionCodec fig8CtT fig8HdrT fig8SmIfaceDF lctT lpubT recvResultT smQT
  smRT smRrT wireSaltCtT)

namespace Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKRecv

open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (renComp)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub (findRevHonestIdxE
  kemOnDeliverPostAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit (kemTrackT)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase (classifySmQEH
  dfHaltedT dfRecvArgTH dfSendArgTH dfStepHaltedC smRRecvPackEH wkTop1CompH)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwd (dfRecvHookC)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost (dfFwdEvictInT
  dfFwdInT dfRecvInT dfRecvNewInT dfRecvOutT dfRecvSameInT dfStepT fwdAccRrE fwdAmbCondE
  fwdAnswerC fwdEvalCKSC fwdEvictC fwdEvictedE fwdHonestCE fwdHookC fwdInTE fwdNoneOutE
  fwdOnAcceptC fwdOnAcceptFinishE fwdOrElseOptE fwdProbeC fwdRecvDispatchC fwdRecvNewC
  fwdRecvSameC fwdRefuseE fwdRejOutE fwdResyncC fwdScAcceptUpdateE fwdScAmbE singletonWk)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto (kDecOutT
  knownSeedDecryptAtomicFastC parseOutT parseRecvAtomicC)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Kept (defaultMcAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost (ghostChainT sentEntryT
  simBaseT simFullT simMirT snapT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (eLet findChainIdxE getChainDE
  ghostRejectsE mEpoch mSafeInjE scBase scKept scMk scSent scSnaps ssChains ssHonest ssMir ssPq)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat Shp sat_mono)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimPolyBase (dfQuerySuite_toPolyPrim
  exprFitsW_of_noGrowE exprWork_of_noOpE fits_of_le_outerSessXS len_le_of_sat_bytes32
  liftSessReC_caseSum_qFree_sessOK liftSessReC_ite_rel_sessOK liftSessReE_and_sessOK
  liftSessReE_findB_sessOK natCap_mono noGrowE noOpE_of_noGrowE sat_ex_mono sat_plain sat_pt768
  simBaseShpAmb simFullShpAmb singletonWk_renComp_sessOK wireFig8CtShp wkTop1CompH_sessOK)
open Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimRecv (findChainIdxE_sessOK
  getChainDE_sessOK ghostChainShp ghostRejectsE_sessOK isZeroPtOptAtomicE_poly_sessOK
  kemOnDeliverPostAtomicE_poly_sessOK mSafeInjE_sessOK sameWireFig8AtomicE_poly_sessOK)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat)
open Computational.Proofs.WordRAM.Session.Fig8CkaOpLift (bits_le_of_fits)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (dfTightChalWeight)
open Computational.Proofs.WordRAM.Session.OuterDFPhaseCap (smRTFitsTS)
open Computational.Proofs.WordRAM.Session.OuterDFRegimeSimStep (caseChalAns_poly_sessOK
  chalDom_dl_ij_weight_le dlIjChalSwitch_poly_sessOK eqCDelNotSafe_poly_sessOK evalCKSBody_poly_sessOK
  eval_v0 eval_v1 eval_v2 eval_v3 fig8Ct_wireAndHon_of_parts fits64 fits_hon400 fits_q_bounds
  fits_w100 ghostChainsAccept_poly_sessOK haltedRecvArm_poly_sessOK natCap_step_le
  nextEp_add1_poly_sessOK onAcceptBody_poly_sessOK rangeBadCore_poly_sessOK
  recvRefuseCore_poly_sessOK saltEqCore_poly_sessOK scAmbCore_poly_sessOK
  scKeptRecvPair_poly_sessOK wireFig8CtShp_mono)
open Computational.Proofs.WordRAM.Session.OuterDFSimBridge (Q_sess)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase (L_honest L_inj RawSnapsWF dfAnsShp
  honestBytesShp honestFig8CtShp listCap natCap outerPrimCap outerSessTS outerSessXS simBaseShp
  simFullShp simMirShp skCap spqrSiteD1600 tyDomBits)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit (DFQuerySuite DFReach dfReachShp
  dfReachShp_mono kemTrackReachShp liftSessReC_chalQuery_sessOK liftSessReE_caseOpt_sessOK
  liftSessReE_fst_sessOK liftSessReE_ite_sessOK liftSessReE_letE_sessOK liftSessReE_pair_sessOK
  liftSessReE_snd_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift (liftSessReC liftSessReC_bind
  liftSessReE liftSessReE_of_qFree)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKRecvBase (defaultMcPlain_df_sessOK
  dfStepShp dfStepShpAmb findRevHonestIdxE_df_sessOK fwdHonestCE_df_sessOK fwdMkCE_pred_sessOK
  noGrow_sessOK sat_dfStepShpAmb_of_dfStepShp sat_dfStepShp_succ_of_dfStepShpAmb)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKSend (WireSnapMkPubDFSessOK
  dfStepHaltedC_corr_sessOK dfStepHaltedC_send_sessOK liftSessReC_caseOpt_sessOK
  liftSessReC_ite_sessOK liftSessReE_not_sessOK)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length)

local notation:25 h:25 " <~ " hB:26 =>
  (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ hq => hq) hB)
local notation:25 h:25 " <~T " hB:26 =>
  (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ _ => trivial) hB)

private abbrev dfChalMax (w : ℕ) (capTag : SMTagDF → ℕ) : ℕ :=
  max (max (dfTightChalWeight w capTag .dl) (dfTightChalWeight w capTag .ij))
    (dfTightChalWeight w capTag .df)

private abbrev dfRecvPost {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (q j : ℕ)
    (out : (dfRecvOutT ℓ Pt).denote) : Prop :=
  Sat (aEnc ℓ Pt) (.opt (recvResultT (ℓ := ℓ) (Pt := Pt)))
    ((), (natCap (j + 1), (natCap (j + 1), (ℓ / 32 + 1, 8 * ℓ)))) out.1 ∧
  Sat (aEnc ℓ Pt) (dfStepT ℓ Pt) (dfStepShp ℓ q (j + 1)) out.2 ∧ RawSnapsWF out.2.1.2.2.2

private abbrev dfBranchCore {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (q j W_cap : ℕ)
    (st : (dfStepT ℓ Pt).denote) (wv : Bytes) (isDel : Bool)
    (par : (parseOutT ℓ Pt).denote)
    (hc? : Option (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  Sat (aEnc ℓ Pt) (dfStepT ℓ Pt) (dfStepShp ℓ q j) st ∧ RawSnapsWF st.1.2.2.2 ∧
  wv.length ≤ W_cap ∧ (isDel = true → wv.length ≤ L_honest ℓ) ∧
  Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) par.1 ∧
  par.2.1 ≤ 2 ^ 32 ∧ Sat (aEnc ℓ Pt) (.opt PtT) (1, 768) par.2.2.2.1 ∧
  par.2.2.2.2.1 ≤ 2 ^ 32 ∧ par.2.2.2.2.2.1.1.length ≤ wv.length ∧
  (∀ c, hc? = some c →
    Sat (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) c)

/-! ## §1. Crypto Interface Specifications & Helpers -/

@[expose] def ParseRecvDFSpec {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {hw0 : 0 < w}
    (A : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)))
    (qc : QueryCode
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)))
    (idA idB : IdentityKey) (W_cap Bparse : ℕ) : Prop :=
  ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (qBE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool)
    (pqE wE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (B 32)),
    noGrowE qBE = true → noGrowE pqE = true → noGrowE wE = true →
    (∀ ρ, P ρ → Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) (pqE.eval ρ) ∧
      (wE.eval ρ).length ≤ W_cap) →
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
        (parseRecvAtomicC (fig8SmIfaceDF ℓ Pt) idA idB (2 ^ 32) qBE pqE wE))
      (fun ρ y => ∀ parsed, y = some parsed →
        Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) parsed.1 ∧
        parsed.2.1 ≤ 2 ^ 32 ∧ Sat (aEnc ℓ Pt) (.opt PtT) (1, 768) parsed.2.2.2.1 ∧
        parsed.2.2.2.2.1 ≤ 2 ^ 32 ∧ parsed.2.2.2.2.2.1.1.length ≤ (wE.eval ρ).length)
      Bparse

@[expose] def KnownSeedDFSpec {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {hw0 : 0 < w}
    (A : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)))
    (qc : QueryCode
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)))
    (idA idB : IdentityKey) (Ls Kc B_cap q j Bkdec : ℕ) : Prop :=
  ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (snapsE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.list (snapT ℓ Pt)))
    (qBE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool)
    (tE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .nat)
    (wE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (B 32))
    (c'E : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))),
    noGrowE snapsE = true → noGrowE qBE = true → noGrowE tE = true →
    noGrowE wE = true → noGrowE c'E = true →
    (∀ ρ, P ρ → Sat (aEnc ℓ Pt) (.list (snapT ℓ Pt))
        (listCap q j, ((), (natCap j, (2 ^ 25, 2 ^ 25)))) (snapsE.eval ρ) ∧
      RawSnapsWF (snapsE.eval ρ) ∧
      (wE.eval ρ).length ≤ L_honest ℓ ∧ (c'E.eval ρ).2.2.1.1.length ≤ L_honest ℓ) →
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
        (knownSeedDecryptAtomicFastC idA idB Ls Kc B_cap (fig8SmIfaceDF ℓ Pt)
          snapsE qBE tE wE c'E))
      (fun _ y => ∀ decOpt out, y = some decOpt → decOpt = some out →
        out.1 ≤ B_cap ∧ out.2.1 ≤ B_cap)
      Bkdec

section DFRecvVars

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "dfBaseI" =>
  sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
local notation "dfReFn" =>
  sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w
local notation "lDFE" => liftSessReE C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
local notation "lDFC" => liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
local notation "SOKw" => SessOK w (aEnc ℓ Pt)
local notation "WD16" => spqrSiteD1600 (w := w)
local notation "aSessOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "SatE" => Sat (aEnc ℓ Pt)
local notation "sSig" => atomicSig ℓ Pt

private theorem ng {hw0 : 0 < w} {A : AnsPred (reSampI dfBaseI (dfReFn hw0))}
    {qc : QueryCode dfBaseI} {Γ : List (Ty sSig)} {t : Ty sSig} {P : Env Γ → Prop}
    {Q : Env Γ → t.denote → Prop} (e : Expr aSessOps Γ t) (he : noGrowE e = true := by rfl)
    (hpost : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ (e.eval ρ)) :
    SOKw A (WD16 hw0 qc) P (lDFE hw0 e) Q 0 :=
  noGrow_sessOK e he hpost

private theorem ngT {hw0 : 0 < w} {A : AnsPred (reSampI dfBaseI (dfReFn hw0))}
    {qc : QueryCode dfBaseI} {Γ : List (Ty sSig)} {t : Ty sSig} {P : Env Γ → Prop}
    (e : Expr aSessOps Γ t) (he : noGrowE e = true := by rfl) :
    SOKw A (WD16 hw0 qc) P (lDFE hw0 e) (fun _ _ => True) 0 :=
  noGrow_sessOK e he (fun _ _ _ => trivial)

private theorem ngRet {hw0 : 0 < w} {A : AnsPred (reSampI dfBaseI (dfReFn hw0))}
    {qc : QueryCode dfBaseI} {Γ : List (Ty sSig)} {t : Ty sSig} {P : Env Γ → Prop}
    {Q : Env Γ → t.denote → Prop} (e : Expr aSessOps Γ t) (he : noGrowE e = true := by rfl)
    (hpost : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ (e.eval ρ)) :
    SOKw A (WD16 hw0 qc) P (.ret e) Q 0 :=
  SessOK.ret A _ (fun ρ _ _ => exprFitsW_of_noGrowE w (aEnc ℓ Pt) _ he ρ) hpost
    (fun ρ _ _ => le_of_eq (exprWork_of_noOpE _ _ (noOpE_of_noGrowE e he) ρ))

private theorem dfRejAmb {hw0 : 0 < w} {q j B : ℕ}
    {A : AnsPred (reSampI dfBaseI (dfReFn hw0))} {qc : QueryCode dfBaseI}
    {Γ : List (Ty sSig)} {P : Env Γ → Prop} (stE : Expr aSessOps Γ (dfStepT ℓ Pt))
    (hng : noGrowE stE = true := by rfl)
    (hs : ∀ ρ, P ρ →
      SatE (dfStepT ℓ Pt) (dfStepShpAmb ℓ q j (natCap (j + 1))) (stE.eval ρ) ∧
      RawSnapsWF (stE.eval ρ).1.2.2.2) :
    SOKw A (WD16 hw0 qc) P (lDFE hw0 (fwdRejOutE C K Dh encPt encT decT lam stE))
      (fun _ out => dfRecvPost q j out) B :=
  (ng _ (by simp only [fwdRejOutE, noGrowE, hng, Bool.and_self]) fun ρ hp _ =>
    ⟨trivial, sat_dfStepShp_succ_of_dfStepShpAmb (hs ρ hp).1, (hs ρ hp).2⟩) <~ (Nat.zero_le B)

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
private theorem chalDom_df_probe_weight_le {nc₁ nc₂ : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hnc₁ : Fits w nc₁) (hnc₂ : Fits w nc₂) :
    97 * (24 + tyDomBits ((fig8SmIfaceDF ℓ Pt).dom .df)
      ((), (honestFig8CtShp ℓ nc₁, honestFig8CtShp ℓ nc₂))) ≤ 1746 * L_honest ℓ + 400000 := by
  have hb₁ : bits nc₁ ≤ 192 := (bits_le_of_fits (by omega) hnc₁).trans hw192
  have hb₂ : bits nc₂ ≤ 192 := (bits_le_of_fits (by omega) hnc₂).trans hw192
  dsimp only [fig8SmIfaceDF, fig8CtT, fig8HdrT, lctT, wireSaltCtT,
    honestFig8CtShp, honestBytesShp, PtT, B, U64, BV256, tyDomBits]
  linarith

private theorem rr_bounds_of_dfAnsShp_dl_ij {j : ℕ} (capTag : SMTagDF → ℕ) (g₀ : SMTagDF)
    (hg : g₀ = .dl ∨ g₀ = .ij) (y : ((fig8SmIfaceDF ℓ Pt).cod g₀).denote)
    (hs : SatE ((fig8SmIfaceDF ℓ Pt).cod g₀)
      (dfAnsShp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) (outerPrimCap ℓ) capTag fig8CapNat (.inr (.inr g₀))) y) :
    match g₀ with
    | .dl | .ij => ∀ rr, y = some (.inr rr) → rr.1 ≤ natCap (j + 1) ∧ rr.2.1 ≤ natCap (j + 1)
    | _ => True := by
  have hcap : fig8CapNat ≤ natCap (j + 1) := by dsimp only [fig8CapNat, natCap]; omega
  rcases hg with rfl | rfl <;>
    (intro rr hy; rw [hy] at hs; exact ⟨hs.1.trans hcap, hs.2.1.trans hcap⟩)

/-- `SessOK` for `fwdScAmbE`: increments `ssAmb` by at most `1` in `0` work. -/
theorem fwdScAmbE_sessOK (hw64 : 64 ≤ w)
    {A : AnsPred (reSampI dfBaseI (dfReFn (by omega)))} {qc : QueryCode dfBaseI}
    (q j : ℕ) (hncFit : Fits w (natCap (j + 1))) {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    {sCE : Expr aSessOps Γ (simFullT ℓ Pt)} {qBE : Expr aSessOps Γ .bool}
    (hsC : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) sCE)
      (fun _ sC => SatE (simFullT ℓ Pt) (simFullShp ℓ q j) sC ∧ RawSnapsWF sC.2.2.2) 0)
    (hqB : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) qBE) (fun _ _ => True) 0) :
    SOKw A (WD16 (by omega) qc) P
      (lDFE (by omega) (fwdScAmbE C K Dh encPt encT decT lam sCE qBE))
      (fun _ sC' => SatE (simFullT ℓ Pt) (simFullShpAmb ℓ q j (natCap (j + 1))) sC' ∧
        RawSnapsWF sC'.2.2.2) 0 := by
  dsimp only [fwdScAmbE, fwdAmbCondE]
  exact scAmbCore_poly_sessOK true hw64 hncFit hsC hqB

private theorem fwdEvictedE_sessOK (hw64 : 64 ≤ w)
    {A : AnsPred (reSampI dfBaseI (dfReFn (by omega)))} {qc : QueryCode dfBaseI}
    (q j : ℕ) (hnc1 : Fits w (natCap j + 1)) {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    {honestCE : Expr aSessOps Γ (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt)))}
    {sE : Expr aSessOps Γ (simBaseT ℓ Pt)} {qBE : Expr aSessOps Γ .bool}
    (hngH : noGrowE honestCE = true) (hngS : noGrowE sE = true) (hngQ : noGrowE qBE = true)
    (hmSat : ∀ ρ, P ρ → SatE (simMirT ℓ Pt) (simMirShp ℓ q j) (sE.eval ρ).1) :
    SOKw A (WD16 (by omega) qc) P
      (lDFE (by omega) (fwdEvictedE C K Dh encPt encT decT lam honestCE sE qBE))
      (fun _ _ => True) 0 := by
  have hw0 : 0 < w := by omega
  dsimp only [fwdEvictedE, eLet]
  let tupT := Ty.prod (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt))) (.prod (simBaseT ℓ Pt) .bool)
  let P1 : Env (tupT :: Γ) → Prop := fun ρ₁ =>
    P (envTl ρ₁) ∧ SatE (simMirT ℓ Pt) (simMirShp ℓ q j) (envHd ρ₁).2.1.1
  let bodyE : Expr aSessOps (tupT :: Γ) .bool :=
    .caseOpt (.fst .v0) (.bool false) (.not (.eqN (.fst (.fst .v0))
      (.add (pGet (mEpoch (ssMir (.fst (.snd .v1)))) (.snd (.snd .v1))) (.nat 1))))
  have hbody : SOKw A (WD16 hw0 qc) P1 (lDFE hw0 bodyE) (fun _ _ => True) 0 := by
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
    refine SessOK.ret A _ (fun ρ₁ hp₁ _ => ?_) (fun _ _ _ => trivial)
      (fun ρ₁ _ _ => le_of_eq (exprWork_of_noOpE _ bodyE rfl ρ₁))
    rcases ρ₁ with _ | ⟨⟨hc, sb, qb⟩, ρ₀⟩
    dsimp only [bodyE, exprFitsW, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero]
    refine ⟨trivial, ?_⟩
    cases hc with
    | none => trivial
    | some c0 =>
      have hfitP := exprFitsW_of_noGrowE w (aEnc ℓ Pt)
        (pGet (mEpoch (ssMir (.fst (.snd
          (.v1 : Expr aSessOps (fig8CtT (ℓ := ℓ) (Pt := Pt) :: tupT :: Γ) tupT)))))
          (.snd (.snd .v1))) rfl (.cons c0 (.cons (some c0, sb, qb) ρ₀))
      have hepLe : (if qb = true then sb.1.2.2.1.2 else sb.1.2.2.1.1) ≤ natCap j := by
        cases qb <;> [exact hp₁.2.2.2.1.1; exact hp₁.2.2.2.1.2]
      exact ⟨trivial, hfitP, fits64 hw64 (by norm_num),
        fits_mono (Nat.add_le_add_right hepLe 1) hnc1⟩
  exact (liftSessReE_letE_sessOK (Qb := fun _ _ => True)
    (ng (hw0 := hw0) (A := A) (qc := qc) (P := P)
      (Q := fun _ (x : tupT.denote) => SatE (simMirT ℓ Pt) (simMirShp ℓ q j) x.2.1.1)
      (.pair honestCE (.pair sE qBE)) (by simp only [noGrowE, hngH, hngS, hngQ, Bool.and_self])
      fun ρ hp _ => hmSat ρ hp) hbody) <~T (by omega)

private theorem fwdOnAcceptC_sessOK (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6)
    {A : AnsPred (reSampI dfBaseI (dfReFn (by omega)))} {qc : QueryCode dfBaseI}
    (qep Lq q j W_cap : ℕ) (hLq1 : Fits w (Lq + 1)) (hqep : Fits w (qep + 1))
    (hnc3 : Fits w (natCap (j + 1) + 3)) (hWio : Fits w (100 * W_cap + 2 ^ 30))
    {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    {sE : Expr aSessOps Γ (simBaseT ℓ Pt)} {ci?E : Expr aSessOps Γ (.opt .nat)}
    {pkE : Expr aSessOps Γ PK} {qBE : Expr aSessOps Γ .bool} {wE : Expr aSessOps Γ (B 32)}
    {isDelE : Expr aSessOps Γ .bool} {tE iE : Expr aSessOps Γ .nat}
    {mE : Expr aSessOps Γ (PlainT (ℓ := ℓ) (Pt := Pt))} {pq'E : Expr aSessOps Γ (B 32)} {Bm : ℕ}
    (hs : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) sE)
      (fun _ s => SatE (simBaseT ℓ Pt) (simBaseShpAmb ℓ q j (natCap (j + 1))) s) 0)
    (hci : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) ci?E) (fun _ _ => True) 0)
    (hpk : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) pkE) (fun _ _ => True) 0)
    (hqB : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) qBE) (fun _ _ => True) 0)
    (hw : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) wE) (fun _ w0 => w0.length ≤ W_cap) 0)
    (hd : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) isDelE) (fun _ _ => True) 0)
    (ht : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) tE) (fun _ t => t ≤ natCap (j + 1)) 0)
    (hi : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) iE) (fun _ i => i ≤ natCap (j + 1)) 0)
    (hm : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) mE)
      (fun _ m => SatE PlainT (ℓ / 32 + 1, 8 * ℓ) m) Bm)
    (hpq : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) pq'E)
      (fun _ pq => SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) pq) 0) :
    SOKw A (WD16 (by omega) qc) P
      (lDFC (by omega) (fwdOnAcceptC C K Dh encPt encT decT lam qep Lq
        sE ci?E pkE qBE wE isDelE tE iE mE pq'E))
      (fun _ out =>
        SatE (.opt (recvResultT (ℓ := ℓ) (Pt := Pt)))
          ((), (natCap (j + 1), (natCap (j + 1), (ℓ / 32 + 1, 8 * ℓ)))) out.1 ∧
        SatE (simBaseT ℓ Pt) (simBaseShp ℓ q (j + 1)) out.2)
      (Bm + Lq * (150 * ℓ + 2 ^ 27) + 2 ^ 20) := by
  have hnc1 : Fits w (natCap (j + 1) + 1) := fits_mono (by omega) hnc3
  dsimp only [fwdOnAcceptC, fwdOnAcceptFinishE, fwdAccRrE, eLet]
  rw [liftSessReC_bind, liftSessReC_bind]
  let tupT := Ty.prod (simBaseT ℓ Pt) (.prod (.opt .nat) (.prod PK (.prod .bool
    (.prod (B 32) (.prod .bool (.prod .nat (.prod .nat
      (.prod (PlainT (ℓ := ℓ) (Pt := Pt)) (B 32)))))))))
  let P0 : Env (tupT :: Γ) → Prop := fun ρ₀ =>
    P (envTl ρ₀) ∧ SatE (simBaseT ℓ Pt) (simBaseShpAmb ℓ q j (natCap (j + 1))) (envHd ρ₀).1 ∧
    True ∧ True ∧ True ∧ (envHd ρ₀).2.2.2.2.1.length ≤ W_cap ∧ True ∧
    (envHd ρ₀).2.2.2.2.2.2.1 ≤ natCap (j + 1) ∧ (envHd ρ₀).2.2.2.2.2.2.2.1 ≤ natCap (j + 1) ∧
    SatE PlainT (ℓ / 32 + 1, 8 * ℓ) (envHd ρ₀).2.2.2.2.2.2.2.2.1 ∧
    SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) (envHd ρ₀).2.2.2.2.2.2.2.2.2
  have hchains := ghostChainsAccept_poly_sessOK (j := j) (A := A) (qc := qc) hw64 hnc1 (P := P0)
    (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
    (.fst (.snd (.snd (.snd (.snd (.snd (.snd .v0)))))))
    (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v0))))))))
    (pGet (ssChains (.fst .v1)) (.fst (.snd (.snd (.snd .v1)))))
    (pGet (ssChains (.fst .v1)) (.fst (.snd (.snd (.snd .v1)))))
    (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v1))))))))
    rfl rfl rfl rfl rfl rfl rfl fun ρ₀ hp₀ => by
      rcases ρ₀ with _ | ⟨x, _⟩
      have hs1 := AutoSessOuterdfSimPolyBase.sat_simBaseShp_succ_of_simBaseShpAmb hp₀.2.1
      have hcs : SatE (.list (ghostChainT ℓ Pt)) (5, ghostChainShp (natCap (j + 1)))
          (if x.2.2.2.1 = true then x.1.2.2.2.2.2.1.2 else x.1.2.2.2.2.2.1.1) := by
        cases x.2.2.2.1 <;> [exact hs1.2.2.2.2.2.1.1; exact hs1.2.2.2.2.2.1.2]
      exact ⟨hp₀.2.2.2.2.2.2.2.1, hp₀.2.2.2.2.2.2.2.2.1, fun _ => hcs,
        fun _ => ⟨hcs, hp₀.2.2.2.2.2.2.2.2.1⟩⟩
  let P1 : Env (.list (ghostChainT ℓ Pt) :: tupT :: Γ) → Prop := fun ρ₁ =>
    P0 (envTl ρ₁) ∧ SatE (.list (ghostChainT ℓ Pt)) (5, ghostChainShp (natCap (j + 1))) (envHd ρ₁)
  let finT := Ty.prod (simBaseT ℓ Pt) (.prod (.list (ghostChainT ℓ Pt)) (.prod .bool
    (.prod (B 32) (.prod .bool (.prod .nat (.prod .nat
      (.prod (PlainT (ℓ := ℓ) (Pt := Pt)) (B 32))))))))
  let Qfin : finT.denote → Prop := fun x =>
    SatE (simBaseT ℓ Pt) (simBaseShpAmb ℓ q j (natCap (j + 1))) x.1 ∧
    SatE (.list (ghostChainT ℓ Pt)) (5, ghostChainShp (natCap (j + 1))) x.2.1 ∧
    x.2.2.2.1.length ≤ W_cap ∧ x.2.2.2.2.2.1 ≤ natCap (j + 1) ∧
    x.2.2.2.2.2.2.1 ≤ natCap (j + 1) ∧
    SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) x.2.2.2.2.2.2.2.2
  let P2 : Env (finT :: .list (ghostChainT ℓ Pt) :: tupT :: Γ) → Prop :=
    fun ρ₂ => P1 (envTl ρ₂) ∧ Qfin (envHd ρ₂)
  have hfin := liftSessReE_letE_sessOK
    (Qb := fun _ (out : (Ty.prod (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) (simBaseT ℓ Pt)).denote) =>
      SatE (.opt (recvResultT (ℓ := ℓ) (Pt := Pt)))
        ((), (natCap (j + 1), (natCap (j + 1), (ℓ / 32 + 1, 8 * ℓ)))) out.1 ∧
      SatE (simBaseT ℓ Pt) (simBaseShp ℓ q (j + 1)) out.2)
    (ng (P := P1) (Q := fun _ x => Qfin x)
      (.pair (.fst .v1) (.pair .v0 (.pair (.fst (.snd (.snd (.snd .v1))))
        (.pair (.fst (.snd (.snd (.snd (.snd .v1)))))
          (.pair (.fst (.snd (.snd (.snd (.snd (.snd .v1))))))
            (.pair (.fst (.snd (.snd (.snd (.snd (.snd (.snd .v1)))))))
              (.pair (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v1))))))))
                (.pair (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v1)))))))))
                  (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v1)))))))))))))))))
      rfl fun ρ₁ hp₁ _ => by
        simp only [Expr.eval, eval_v0, eval_v1]
        exact ⟨hp₁.1.2.1, hp₁.2, hp₁.1.2.2.2.2.2.1, hp₁.1.2.2.2.2.2.2.2.1,
          hp₁.1.2.2.2.2.2.2.2.2.1, hp₁.1.2.2.2.2.2.2.2.2.2.2⟩)
    (onAcceptBody_poly_sessOK (qep := qep) (L := Lq) (q := q) (j := j) (W_cap := W_cap)
      (A := A) (qc := qc) hw64 hw192 hℓ hLq1 hqep hnc3 hWio (P := P2)
      (.fst .v0) (.fst (.snd .v0)) (.fst (.snd (.snd .v0))) (.fst (.snd (.snd (.snd (.snd .v0)))))
      (.fst (.snd (.snd (.snd .v0)))) (.fst (.snd (.snd (.snd (.snd (.snd .v0))))))
      (.fst (.snd (.snd (.snd (.snd (.snd (.snd .v0)))))))
      (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v0))))))))
      (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v0))))))))
      (.fst .v1) (.fst (.snd .v1)) (.fst (.snd (.snd .v1)))
      (.fst (.snd (.snd (.snd (.snd (.snd .v1))))))
      (.fst (.snd (.snd (.snd (.snd (.snd (.snd .v1)))))))
      (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v1))))))))
      (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v1))))))))
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (fun ρ₂ hp₂ => by simp only [Expr.eval, eval_v0]; exact hp₂.2)
      (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩))
  exact (SessOK.bind (liftSessReE_pair_sessOK hs (liftSessReE_pair_sessOK hci
    (liftSessReE_pair_sessOK hpk (liftSessReE_pair_sessOK hqB (liftSessReE_pair_sessOK hw
      (liftSessReE_pair_sessOK hd (liftSessReE_pair_sessOK ht
        (liftSessReE_pair_sessOK hi (liftSessReE_pair_sessOK hm hpq)))))))))
    (SessOK.bind hchains hfin)) <~ (by linarith)

/-! ## §2. Forward-Secrecy / DeliverForge Sub-Computations (Shared Suite Section) -/

section PrivDFRecv

variable [Inhabited Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
  (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
  (idA idB : IdentityKey) (capTag : SMTagDF → ℕ)
  (A : AnsPred (reSampI
    (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
    (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w
      (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 63) hw64))))
  (qc : QueryCode
    (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)))
  (hSuite : DFQuerySuite C K Dh encPt encT decT lam w
    (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 63) hw64) capTag A qc)

include hw64 hw192 hPt hℓ idA idB capTag A qc hSuite

private theorem fwdScAcceptUpdateE_amb_sessOK (T q j wLen : ℕ)
    (hTMfjFit : Fits w (T + maxForwardJumps)) (hnc1 : Fits w (natCap (j + 1) + 1))
    (hTSk : T + maxForwardJumps ≤ skCap q) (hWio : Fits w (400 * wLen + 2 ^ 31))
    {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    {sCE : Expr aSessOps Γ (simFullT ℓ Pt)} {base'E : Expr aSessOps Γ (simBaseT ℓ Pt)}
    {qBE : Expr aSessOps Γ .bool} {cE : Expr aSessOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))}
    {BsC Bb' BqB Bc : ℕ}
    (hsC : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) sCE)
      (fun _ sC => SatE (simFullT ℓ Pt) (simFullShpAmb ℓ q j (natCap (j + 1))) sC ∧
        RawSnapsWF sC.2.2.2) BsC)
    (hb' : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) base'E)
      (fun _ b => SatE (simBaseT ℓ Pt) (simBaseShp ℓ q (j + 1)) b) Bb')
    (hqB : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) qBE) (fun _ _ => True) BqB)
    (hc : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) cE)
      (fun _ c => c.2.2.1.1.length ≤ wLen) Bc) :
    SOKw A (WD16 (by omega) qc) P
      (lDFE (by omega)
        (fwdScAcceptUpdateE C K idA idB Dh encPt encT decT lam T sCE base'E qBE cE))
      (fun _ sC' => SatE (simFullT ℓ Pt) (simFullShp ℓ q (j + 1)) sC' ∧ RawSnapsWF sC'.2.2.2)
      (BsC + Bb' + BqB + Bc + 2271 * wLen + 13000 * ℓ + 2 ^ 37) := by
  dsimp only [fwdScAcceptUpdateE, scMk, eLet]
  let tTop := Ty.prod (simFullT ℓ Pt)
    (.prod (simBaseT ℓ Pt) (.prod .bool (fig8CtT (ℓ := ℓ) (Pt := Pt))))
  let P1 : Env (tTop :: Γ) → Prop := fun ρ₁ =>
    P (envTl ρ₁) ∧ (SatE (simFullT ℓ Pt) (simFullShpAmb ℓ q j (natCap (j + 1))) (envHd ρ₁).1 ∧
      RawSnapsWF (envHd ρ₁).1.2.2.2) ∧
    SatE (simBaseT ℓ Pt) (simBaseShp ℓ q (j + 1)) (envHd ρ₁).2.1 ∧ True ∧
    (envHd ρ₁).2.2.2.2.2.1.1.length ≤ wLen
  have hkeptPair := scKeptRecvPair_poly_sessOK (T := T) (q := q) (j := j) (wLen := wLen)
    hw64 hw192 hPt hℓ idA idB A qc (dfQuerySuite_toPolyPrim hPt hSuite) hTMfjFit hnc1 hTSk hWio
    (P := P1) (sCE := .fst .v0) (qBE := .fst (.snd (.snd .v0))) (cE := .snd (.snd (.snd .v0)))
    rfl rfl rfl fun ρ₁ hp₁ => by simp only [Expr.eval, eval_v0]; exact ⟨hp₁.2.1.1.2.1, hp₁.2.2.2.2⟩
  exact (liftSessReE_letE_sessOK
    (Qb := fun _ sC' => SatE (simFullT ℓ Pt) (simFullShp ℓ q (j + 1)) sC' ∧ RawSnapsWF sC'.2.2.2)
    (liftSessReE_pair_sessOK hsC (liftSessReE_pair_sessOK hb' (liftSessReE_pair_sessOK hqB hc)))
    ((liftSessReE_pair_sessOK
      (ng (P := P1) (Q := fun _ b => SatE (simBaseT ℓ Pt) (simBaseShp ℓ q (j + 1)) b)
        (.fst (.snd .v0)) rfl fun ρ₁ hp₁ _ => by simp only [Expr.eval, eval_v0]; exact hp₁.2.2.1)
      (liftSessReE_pair_sessOK hkeptPair
        (ng (P := P1) (Q := fun _ tl =>
            SatE (.prod (.list (sentEntryT ℓ Pt)) (.list (snapT ℓ Pt)))
              (simFullShp ℓ q (j + 1)).2.2 tl ∧ RawSnapsWF tl.2)
          (.pair (scSent (.fst .v0)) (scSnaps (.fst .v0))) rfl fun ρ₁ hp₁ _ => by
          simp only [scSent, scSnaps, Expr.eval, eval_v0]
          exact ⟨(AutoSessOuterdfSimPolyBase.sat_simFullShp_succ_of_simFullShpAmb hp₁.2.1.1).2.2,
            hp₁.2.1.2⟩))).conseq
      (Q' := fun _ sC' => SatE (simFullT ℓ Pt) (simFullShp ℓ q (j + 1)) sC' ∧ RawSnapsWF sC'.2.2.2)
      (fun _ h => h) (fun _ _ _ ⟨hbS, hkS, htlS, hwf⟩ => ⟨⟨hbS, hkS, htlS⟩, hwf⟩) le_rfl))
    <~ (by linarith)

/-- Unified post-challenge handler for `fwdResyncC` and `fwdAnswerC`, built on
`caseChalAns_poly_sessOK`. -/
private theorem fwdAfterChal_sessOK (qep Lq T q j W_cap Bm : ℕ)
    (hLq1 : Fits w (Lq + 1)) (hqep : Fits w (qep + 1))
    (hTMfjFit : Fits w (T + maxForwardJumps)) (hTSk : T + maxForwardJumps ≤ skCap q)
    (hnc3 : Fits w (natCap (j + 1) + 3)) (hWio : Fits w (400 * W_cap + 2 ^ 31))
    {Γ0 : List (Ty sSig)}
    {Qrr : Env (.opt (smRrT (ℓ := ℓ) (Pt := Pt) (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)) :: Γ0) →
      (Ty.prod .nat (.prod .nat (.opt (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)))).denote → Prop}
    (P0 : Env (.opt (smRrT (ℓ := ℓ) (Pt := Pt) (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)) :: Γ0) →
      Prop)
    (st0 : Expr aSessOps
      (.opt (smRrT (ℓ := ℓ) (Pt := Pt) (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)) :: Γ0)
      (dfStepT ℓ Pt))
    (stL : Expr aSessOps (.unit :: smRrT (ℓ := ℓ) (Pt := Pt) (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT) ::
      .opt (smRrT (ℓ := ℓ) (Pt := Pt) (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)) :: Γ0)
      (dfStepT ℓ Pt))
    (stR : Expr aSessOps
      (Ty.prod .nat (.prod .nat (.opt (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT))) ::
      smRrT (ℓ := ℓ) (Pt := Pt) (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT) ::
      .opt (smRrT (ℓ := ℓ) (Pt := Pt) (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)) :: Γ0)
      (dfStepT ℓ Pt))
    (ciR : Expr aSessOps _ (.opt .nat)) (pkR : Expr aSessOps _ PK) (qR : Expr aSessOps _ .bool)
    (wR : Expr aSessOps _ (B 32)) (isDelR : Expr aSessOps _ .bool) (tR iR : Expr aSessOps _ .nat)
    (mR : Expr aSessOps _ (PlainT (ℓ := ℓ) (Pt := Pt))) (pqR : Expr aSessOps _ (B 32))
    (stP : Expr aSessOps (Ty.prod (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) (simBaseT ℓ Pt) ::
      Ty.prod .nat (.prod .nat (.opt (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT))) ::
      smRrT (ℓ := ℓ) (Pt := Pt) (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT) ::
      .opt (smRrT (ℓ := ℓ) (Pt := Pt) (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)) :: Γ0)
      (dfStepT ℓ Pt))
    (qP : Expr aSessOps _ .bool) (cP : Expr aSessOps _ (fig8CtT (ℓ := ℓ) (Pt := Pt)))
    (hng0 : noGrowE st0 = true) (hngL : noGrowE stL = true)
    (hngR : noGrowE stR = true ∧ noGrowE ciR = true ∧ noGrowE pkR = true ∧ noGrowE qR = true ∧
      noGrowE wR = true ∧ noGrowE isDelR = true ∧ noGrowE tR = true ∧ noGrowE iR = true ∧
      noGrowE pqR = true)
    (hngP : noGrowE stP = true ∧ noGrowE qP = true ∧ noGrowE cP = true)
    (hopt : ∀ ρ, P0 ρ → ∀ v, envHd ρ = some v → ∀ rr, v = .inr rr → Qrr ρ rr)
    (hpre0 : ∀ ρ, P0 ρ → SatE (dfStepT ℓ Pt) (dfStepShpAmb ℓ q j (natCap (j + 1))) (st0.eval ρ) ∧
      RawSnapsWF (st0.eval ρ).1.2.2.2)
    (hpreL : ∀ ρ, P0 (envTl (envTl ρ)) →
      SatE (dfStepT ℓ Pt) (dfStepShpAmb ℓ q j (natCap (j + 1))) (stL.eval ρ) ∧
      RawSnapsWF (stL.eval ρ).1.2.2.2)
    (hpreR : ∀ ρ, P0 (envTl (envTl ρ)) → Qrr (envTl (envTl ρ)) (envHd ρ) →
      SatE (dfStepT ℓ Pt) (dfStepShpAmb ℓ q j (natCap (j + 1))) (stR.eval ρ) ∧
      (wR.eval ρ).length ≤ W_cap ∧ tR.eval ρ ≤ natCap (j + 1) ∧ iR.eval ρ ≤ natCap (j + 1) ∧
      SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) (pqR.eval ρ))
    (hmR : SOKw A (WD16 (by omega) qc)
      (fun ρ => P0 (envTl (envTl ρ)) ∧ Qrr (envTl (envTl ρ)) (envHd ρ))
      (lDFE (by omega) mR) (fun _ m => SatE PlainT (ℓ / 32 + 1, 8 * ℓ) m) Bm)
    (hpreP : ∀ ρ, P0 (envTl (envTl (envTl ρ))) →
      SatE (dfStepT ℓ Pt) (dfStepShpAmb ℓ q j (natCap (j + 1))) (stP.eval ρ) ∧
      RawSnapsWF (stP.eval ρ).1.2.2.2 ∧ (cP.eval ρ).2.2.1.1.length ≤ W_cap) :
    SOKw A (WD16 (by omega) qc) P0
      (lDFC (by omega) (.caseOpt .v0 (.ret (fwdRejOutE C K Dh encPt encT decT lam st0))
        (.caseSum .v0 (.ret (fwdRejOutE C K Dh encPt encT decT lam stL))
          (.bind (fwdOnAcceptC C K Dh encPt encT decT lam qep Lq (scBase (.fst stR)) ciR pkR qR wR
              isDelR tR iR mR pqR)
            (.ret (.pair (.fst .v0) (.pair (fwdScAcceptUpdateE C K idA idB Dh encPt encT decT lam T
                (.fst stP) (.snd .v0) qP cP) (.snd stP))))))))
      (fun _ out => dfRecvPost q j out)
      (Bm + Lq * (150 * ℓ + 2 ^ 27) + 2271 * W_cap + 13000 * ℓ + 2 ^ 37 + 2 ^ 20) := by
  have hnc1 : Fits w (natCap (j + 1) + 1) := fits_mono (by omega) hnc3
  let Btot := Bm + Lq * (150 * ℓ + 2 ^ 27) + 2271 * W_cap + 13000 * ℓ + 2 ^ 37 + 2 ^ 20
  let chalRrT := smRrT (ℓ := ℓ) (Pt := Pt) (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)
  let accT := Ty.prod .nat (.prod .nat (.opt (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)))
  let Pinr : Env (accT :: chalRrT :: .opt chalRrT :: Γ0) → Prop :=
    fun ρr => P0 (envTl (envTl ρr)) ∧ Qrr (envTl (envTl ρr)) (envHd ρr)
  let Ppost : Env (Ty.prod (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) (simBaseT ℓ Pt) ::
      accT :: chalRrT :: .opt chalRrT :: Γ0) → Prop := fun ρp =>
    Pinr (envTl ρp) ∧
    SatE (.opt (recvResultT (ℓ := ℓ) (Pt := Pt)))
      ((), (natCap (j + 1), (natCap (j + 1), (ℓ / 32 + 1, 8 * ℓ)))) (envHd ρp).1 ∧
    SatE (simBaseT ℓ Pt) (simBaseShp ℓ q (j + 1)) (envHd ρp).2
  have hinrSum : SOKw A (WD16 (by omega) qc) Pinr (lDFC (by omega) (.bind
        (fwdOnAcceptC C K Dh encPt encT decT lam qep Lq (scBase (.fst stR)) ciR pkR qR wR
          isDelR tR iR mR pqR)
        (.ret (.pair (.fst .v0) (.pair (fwdScAcceptUpdateE C K idA idB Dh encPt encT decT lam T
          (.fst stP) (.snd .v0) qP cP) (.snd stP)))))) (fun _ out => dfRecvPost q j out) Btot := by
    rw [liftSessReC_bind]
    have honAcc := fwdOnAcceptC_sessOK (A := A) (qc := qc) hw64 hw192 hℓ qep Lq q j W_cap
      hLq1 hqep hnc3 (fits_w100 hWio) (P := Pinr) (Bm := Bm)
      (ng (scBase (.fst stR)) (by simp only [scBase, noGrowE, hngR.1])
        fun ρ hp _ => (hpreR ρ hp.1 hp.2).1.1.1)
      (ngT ciR hngR.2.1) (ngT pkR hngR.2.2.1) (ngT qR hngR.2.2.2.1)
      (ng wR hngR.2.2.2.2.1 fun ρ hp _ => (hpreR ρ hp.1 hp.2).2.1) (ngT isDelR hngR.2.2.2.2.2.1)
      (ng tR hngR.2.2.2.2.2.2.1 fun ρ hp _ => (hpreR ρ hp.1 hp.2).2.2.1)
      (ng iR hngR.2.2.2.2.2.2.2.1 fun ρ hp _ => (hpreR ρ hp.1 hp.2).2.2.2.1) hmR
      (ng pqR hngR.2.2.2.2.2.2.2.2 fun ρ hp _ => (hpreR ρ hp.1 hp.2).2.2.2.2)
    have hretPost := (liftSessReE_pair_sessOK
      (ng (P := Ppost) (Q := fun _ rr? => SatE (.opt (recvResultT (ℓ := ℓ) (Pt := Pt)))
          ((), (natCap (j + 1), (natCap (j + 1), (ℓ / 32 + 1, 8 * ℓ)))) rr?)
        (.fst .v0) rfl fun ρp hpp _ => by simp only [Expr.eval, eval_v0]; exact hpp.2.1)
      (liftSessReE_pair_sessOK
        (fwdScAcceptUpdateE_amb_sessOK hw64 hw192 hPt hℓ idA idB capTag A qc hSuite T q j W_cap
          hTMfjFit hnc1 hTSk hWio (P := Ppost)
          (sCE := .fst stP) (base'E := .snd .v0) (qBE := qP) (cE := cP)
          (ng _ (by dsimp only [noGrowE]; exact hngP.1)
            fun ρp hpp _ => ⟨(hpreP ρp hpp.1.1).1.1, (hpreP ρp hpp.1.1).2.1⟩)
          (ng _ rfl fun ρp hpp _ => by simp only [Expr.eval, eval_v0]; exact hpp.2.2)
          (ngT _ hngP.2.1) (ng _ hngP.2.2 fun ρp hpp _ => (hpreP ρp hpp.1.1).2.2))
        (ng (P := Ppost) (Q := fun _ ex => SatE (.list (fig8CtT (ℓ := ℓ) (Pt := Pt)))
            (listCap q (j + 1), honestFig8CtShp ℓ (natCap (j + 1))) ex)
          (.snd stP) (by dsimp only [noGrowE]; exact hngP.1) fun ρp hpp _ =>
            sat_ex_mono (Nat.le_succ j) (hpreP ρp hpp.1.1).1.2))).conseq
      (Q' := fun _ out => dfRecvPost q j out) (fun _ h => h)
      (fun _ _ _ ⟨hrrS, ⟨hsCS, hwf⟩, hexS⟩ => ⟨hrrS, ⟨hsCS, hexS⟩, hwf⟩) le_rfl
    exact (SessOK.bind honAcc hretPost) <~ (by dsimp only [Btot]; linarith)
  exact caseChalAns_poly_sessOK (B := Btot) (Qrr := Qrr) (Qout := dfRecvPost q j) .v0
    (fwdRejOutE C K Dh encPt encT decT lam st0) (fwdRejOutE C K Dh encPt encT decT lam stL) _
    (ng .v0 rfl fun ρ hp _ v hv rr hrr => by simp only [eval_v0] at hv; exact hopt ρ hp v hv rr hrr)
    (dfRejAmb st0 hng0 hpre0) (dfRejAmb stL hngL hpreL) hinrSum

omit idA idB in
private theorem fwdProbeThenRej_sessOK (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (q j : ℕ) (hqFit : Fits w q) (hncFit : Fits w (natCap (j + 1)))
    {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    {qBE : Expr aSessOps Γ .bool} {c'E : Expr aSessOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))}
    {exE : Expr aSessOps Γ (.list (fig8CtT (ℓ := ℓ) (Pt := Pt)))}
    {sCE1 : Expr aSessOps (.list (fig8CtT (ℓ := ℓ) (Pt := Pt)) :: Γ) (simFullT ℓ Pt)}
    (hngQ : noGrowE qBE = true) (hngC' : noGrowE c'E = true)
    (hngEx : noGrowE exE = true) (hngSC1 : noGrowE sCE1 = true)
    (hpre : ∀ ρ, P ρ →
      SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1))) (c'E.eval ρ) ∧
      SatE (.list (fig8CtT (ℓ := ℓ) (Pt := Pt))) (listCap q j, honestFig8CtShp ℓ (natCap j))
        (exE.eval ρ))
    (hpre1 : ∀ ρ, P (envTl ρ) →
      SatE (simFullT ℓ Pt) (simFullShpAmb ℓ q j (natCap (j + 1))) (sCE1.eval ρ) ∧
      RawSnapsWF (sCE1.eval ρ).2.2.2) :
    SOKw A (WD16 (by omega) qc) P
      (lDFC (by omega) (.bind (fwdProbeC C K Dh encPt encT decT lam q qBE c'E exE)
        (.ret (fwdRejOutE C K Dh encPt encT decT lam (.pair sCE1 .v0)))))
      (fun _ out => dfRecvPost q j out)
      (q * (150 * ℓ + 2 ^ 28) + 1746 * L_honest ℓ + dfTightChalWeight w capTag .df + 2 ^ 20) := by
  have hw0 : 0 < w := by omega
  have hncjFit : Fits w (natCap j) := fits_mono (natCap_mono (Nat.le_succ j)) hncFit
  have hHonIo : Fits w (100 * L_honest ℓ + 2 ^ 30) := fits_w100 (fits_hon400 hw64 hℓ)
  let tupT := Ty.prod .bool
    (.prod (fig8CtT (ℓ := ℓ) (Pt := Pt)) (.list (fig8CtT (ℓ := ℓ) (Pt := Pt))))
  let P1 : Env (tupT :: Γ) → Prop := fun ρ₁ =>
    P (envTl ρ₁) ∧ True ∧
    SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1))) (envHd ρ₁).2.1 ∧
    SatE (.list (fig8CtT (ℓ := ℓ) (Pt := Pt)))
      (listCap q j, honestFig8CtShp ℓ (natCap j)) (envHd ρ₁).2.2
  let Pfind : Env (fig8CtT (ℓ := ℓ) (Pt := Pt) :: tupT :: Γ) → Prop := fun ρf =>
    P1 (envTl ρf) ∧ SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) (envHd ρf)
  have hfind := (liftSessReE_findB_sessOK q q hqFit
    (ng (P := P1) (Q := fun _ (xs : List (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote) =>
        (xs.take q).length ≤ q ∧
        ∀ c0 ∈ xs.take q, SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) c0)
      (.snd (.snd .v0)) rfl fun ρ₁ hp₁ _ => by
        simp only [Expr.eval, eval_v0]
        exact ⟨List.length_take_le q _, fun c0 hc0 => hp₁.2.2.2.2 c0 (List.mem_of_mem_take hc0)⟩)
    ((sameWireFig8AtomicE_poly_sessOK hw64 hw192 hPt hℓ A qc (dfQuerySuite_toPolyPrim hPt hSuite)
      (L_honest ℓ) hHonIo (P := Pfind) (c1 := .v0) (c2 := .fst (.snd .v1))
      (ng _ rfl fun ρf hpf _ => by
        simp only [eval_v0]; exact len_le_of_sat_bytes32 hpf.2.2.2.1.1)
      (ng _ rfl fun ρf hpf _ => by
        simp only [Expr.eval, eval_v1]; exact len_le_of_sat_bytes32 hpf.1.2.2.1.2.2.1.1))
      <~ (by omega : _ ≤ 150 * ℓ + 2 ^ 28))).conseq
    (B' := q * (150 * ℓ + 2 ^ 28)) (Q' := fun _ res => ∀ c0, res = some c0 →
      SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) c0)
    (fun _ h => h) (fun _ _ _ h c0 hc0 => (h c0 hc0).1) (Nat.zero_add _).le
  let exShp0 : Shp (.list (fig8CtT (ℓ := ℓ) (Pt := Pt))) :=
    (listCap q j, honestFig8CtShp (Pt := Pt) ℓ (natCap j))
  let BqDf := 1746 * L_honest ℓ + dfTightChalWeight w capTag .df + 2 ^ 20
  have hsome : SOKw A (WD16 hw0 qc) Pfind (lDFC hw0
        (.bind (.query (I := fig8SmIfaceDF ℓ Pt) SMTagDF.df
            (.pair (.fst .v1) (.pair .v0 (.fst (.snd .v1)))))
          (.ret (.snd (.snd .v2))))) (fun _ ex' => SatE _ exShp0 ex') BqDf := by
    rw [liftSessReC_bind]
    have hdomLe := chalDom_df_probe_weight_le (ℓ := ℓ) (Pt := Pt) hw64 hw192 hncjFit hncFit
    exact (SessOK.bind ((liftSessReC_chalQuery_sessOK hw64 hPt hℓ capTag hcapTag A qc hSuite .df
        ((), (honestFig8CtShp ℓ (natCap j), honestFig8CtShp ℓ (natCap (j + 1)))) rfl
        (ngRet (P := Pfind) (.pair (.fst .v1) (.pair .v0 (.fst (.snd .v1)))) rfl fun ρ₂ hp₂ _ => by
          simp only [Expr.eval, eval_v0, eval_v1]; exact ⟨trivial, hp₂.2, hp₂.1.2.2.1⟩)) <~T le_rfl)
      (ng (P := fun ρ₃ : Env ((fig8SmIfaceDF ℓ Pt).cod .df :: fig8CtT (ℓ := ℓ) (Pt := Pt) ::
            tupT :: Γ) => Pfind (envTl ρ₃) ∧ True)
        (.snd (.snd .v2)) rfl fun ρ₃ hp₃ _ => by
          simp only [Expr.eval, eval_v2]; exact hp₃.1.1.2.2.2)) <~ (by dsimp only [BqDf]; linarith)
  have hprobe : SOKw A (WD16 hw0 qc) P
      (lDFC hw0 (fwdProbeC C K Dh encPt encT decT lam q qBE c'E exE))
      (fun _ ex' => SatE _ exShp0 ex') (q * (150 * ℓ + 2 ^ 28) + BqDf) := by
    dsimp only [fwdProbeC]; rw [liftSessReC_bind]
    exact (SessOK.bind (liftSessReE_pair_sessOK (ngT qBE hngQ) (liftSessReE_pair_sessOK
        (ng c'E hngC' fun ρ hp _ => (hpre ρ hp).1) (ng exE hngEx fun ρ hp _ => (hpre ρ hp).2)))
      (liftSessReC_caseOpt_sessOK (Bbody := BqDf)
        (Qa := fun _ c0 => SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) c0)
        (Q := fun _ ex' => SatE _ exShp0 ex') hfind
        ((ng (P := P1) (.snd (.snd .v0)) rfl fun ρ₁ hp₁ _ => by
          simp only [Expr.eval, eval_v0]; exact hp₁.2.2.2) <~ (Nat.zero_le BqDf))
        hsome)) <~ (Nat.zero_add _).le
  rw [liftSessReC_bind]
  exact (SessOK.bind hprobe (dfRejAmb (.pair sCE1 .v0)
    (by simp only [noGrowE, hngSC1, Expr.v0, Bool.and_self]) fun ρ₂ hp₂ => by
      simp only [Expr.eval, eval_v0]; exact ⟨⟨(hpre1 _ hp₂.1).1, hp₂.2⟩, (hpre1 _ hp₂.1).2⟩)) <~
    (by dsimp only [BqDf]; rw [Nat.add_zero, ← Nat.add_assoc, ← Nat.add_assoc])

private theorem fwdResyncC_sessOK (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (qep Lq T q j : ℕ) (hLq1 : Fits w (Lq + 1)) (hqep : Fits w (qep + 1))
    (hTMfjFit : Fits w (T + maxForwardJumps)) (hTSk : T + maxForwardJumps ≤ skCap q)
    (hnc3 : Fits w (natCap (j + 1) + 3)) {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    {stE : Expr aSessOps Γ (dfStepT ℓ Pt)} {qBE : Expr aSessOps Γ .bool}
    {wE : Expr aSessOps Γ (B 32)} {ci?E : Expr aSessOps Γ (.opt .nat)}
    {pkE : Expr aSessOps Γ PK} {pq'E : Expr aSessOps Γ (B 32)}
    {cE : Expr aSessOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))}
    {rE : Expr aSessOps Γ (.opt (kDecOutT ℓ Pt))}
    (hst : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) stE)
      (fun _ st => SatE (dfStepT ℓ Pt) (dfStepShpAmb ℓ q j (natCap (j + 1))) st ∧
        RawSnapsWF st.1.2.2.2) 0)
    (hqB : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) qBE) (fun _ _ => True) 0)
    (hw : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) wE) (fun _ w0 => w0.length ≤ L_honest ℓ) 0)
    (hci : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) ci?E) (fun _ _ => True) 0)
    (hpk : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) pkE) (fun _ _ => True) 0)
    (hpq : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) pq'E)
      (fun _ pq => SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) pq) 0)
    (hc : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) cE)
      (fun _ c => SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) c) 0)
    (hr : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) rE)
      (fun _ r? => ∀ r, r? = some r → r.1 ≤ natCap (j + 1) ∧ r.2.1 ≤ natCap (j + 1)) 0) :
    SOKw A (WD16 (by omega) qc) P
      (lDFC (by omega) (fwdResyncC C K idA idB Dh encPt encT decT lam qep Lq T
        stE qBE wE ci?E pkE pq'E cE rE))
      (fun _ out => dfRecvPost q j out)
      (Lq * (150 * ℓ + 2 ^ 27) + 50000 * ℓ + dfTightChalWeight w capTag .dl + 2 ^ 38 + 2 ^ 33) := by
  have hncjFit : Fits w (natCap j) :=
    fits_mono ((natCap_mono (Nat.le_add_right j 1)).trans (Nat.le_add_right _ 3)) hnc3
  dsimp only [fwdResyncC]; rw [liftSessReC_bind]
  let tupT := Ty.prod (dfStepT ℓ Pt) (.prod .bool (.prod (B 32) (.prod (.opt .nat)
    (.prod PK (.prod (B 32) (.prod (fig8CtT (ℓ := ℓ) (Pt := Pt)) (.opt (kDecOutT ℓ Pt))))))))
  let P1 : Env (tupT :: Γ) → Prop := fun ρ₁ =>
    P (envTl ρ₁) ∧ (SatE (dfStepT ℓ Pt) (dfStepShpAmb ℓ q j (natCap (j + 1))) (envHd ρ₁).1 ∧
      RawSnapsWF (envHd ρ₁).1.1.2.2.2) ∧
    True ∧ (envHd ρ₁).2.2.1.length ≤ L_honest ℓ ∧ True ∧ True ∧
    SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) (envHd ρ₁).2.2.2.2.2.1 ∧
    SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) (envHd ρ₁).2.2.2.2.2.2.1 ∧
    (∀ r, (envHd ρ₁).2.2.2.2.2.2.2 = some r → r.1 ≤ natCap (j + 1) ∧ r.2.1 ≤ natCap (j + 1))
  let Bres := Lq * (150 * ℓ + 2 ^ 27) + 50000 * ℓ + dfTightChalWeight w capTag .dl + 2 ^ 38 + 2 ^ 33
  let Pr : Env (kDecOutT ℓ Pt :: tupT :: Γ) → Prop := fun ρ₂ =>
    P1 (envTl ρ₂) ∧ ((envHd ρ₂).1 ≤ natCap (j + 1) ∧ (envHd ρ₂).2.1 ≤ natCap (j + 1))
  have hdomLe := chalDom_dl_ij_weight_le (ℓ := ℓ) (Pt := Pt) (W_cap := L_honest ℓ) hw64 hw192 hncjFit
  have hafter := fwdAfterChal_sessOK hw64 hw192 hPt hℓ idA idB capTag A qc hSuite
    qep Lq T q j (L_honest ℓ) 0 hLq1 hqep hTMfjFit hTSk hnc3 (fits_hon400 hw64 hℓ)
    (Qrr := fun _ _ => True) (fun ρd => Pr (envTl ρd) ∧ True)
    (.fst .v2) (.fst .v4) (.fst .v4)
    (.fst (.snd (.snd (.snd .v4)))) (.fst (.snd (.snd (.snd (.snd .v4))))) (.fst (.snd .v4))
    (.fst (.snd (.snd .v4))) (.bool true) (.fst .v3) (.fst (.snd .v3)) (.snd (.snd (.snd .v3)))
    (.fst (.snd (.snd (.snd (.snd (.snd .v4))))))
    (.fst .v5) (.fst (.snd .v5)) (.fst (.snd (.snd (.snd (.snd (.snd (.snd .v5)))))))
    rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩
    (fun _ _ _ _ _ _ => trivial)
    (fun ρd hpd => by simp only [Expr.eval, eval_v2]; exact hpd.1.1.2.1)
    (fun ρl hpl => by rcases ρl with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩; exact hpl.1.1.2.1)
    (fun ρr hpr _ => by
      rcases ρr with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩
      exact ⟨hpr.1.1.2.1.1, hpr.1.1.2.2.2.1, hpr.1.2.1, hpr.1.2.2, hpr.1.1.2.2.2.2.2.2.1⟩)
    (ng _ rfl fun ρr _ _ => by simp only [Expr.eval, eval_v3]; exact sat_plain _)
    (fun ρp hpp => by
      rcases ρp with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩
      exact ⟨hpp.1.1.2.1.1, hpp.1.1.2.1.2, len_le_of_sat_bytes32 hpp.1.1.2.2.2.2.2.2.2.1.2.2.1.1⟩)
  have hsomeR : SOKw A (WD16 (by omega) qc) Pr (lDFC (by omega) (.bind
        (.query (I := fig8SmIfaceDF ℓ Pt) SMTagDF.dl
          (.pair (.fst (.snd .v1)) (.fst (.snd (.snd (.snd (.snd (.snd (.snd .v1)))))))))
        (.caseOpt .v0 (.ret (fwdRejOutE C K Dh encPt encT decT lam (.fst .v2)))
          (.caseSum .v0 (.ret (fwdRejOutE C K Dh encPt encT decT lam (.fst .v4)))
            (.bind (fwdOnAcceptC C K Dh encPt encT decT lam qep Lq (scBase (.fst (.fst .v4)))
                (.fst (.snd (.snd (.snd .v4)))) (.fst (.snd (.snd (.snd (.snd .v4)))))
                (.fst (.snd .v4)) (.fst (.snd (.snd .v4))) (.bool true) (.fst .v3) (.fst (.snd .v3))
                (.snd (.snd (.snd .v3))) (.fst (.snd (.snd (.snd (.snd (.snd .v4)))))))
              (.ret (.pair (.fst .v0) (.pair (fwdScAcceptUpdateE C K idA idB Dh encPt encT decT lam T
                  (.fst (.fst .v5)) (.snd .v0) (.fst (.snd .v5))
                  (.fst (.snd (.snd (.snd (.snd (.snd (.snd .v5)))))))) (.snd (.fst .v5))))))))))
      (fun _ out => dfRecvPost q j out) Bres := by
    rw [liftSessReC_bind]
    exact (SessOK.bind ((liftSessReC_chalQuery_sessOK hw64 hPt hℓ capTag hcapTag A qc hSuite .dl
        ((), wireFig8CtShp (L_honest ℓ) (natCap j)) rfl
        (ngRet (P := Pr)
          (.pair (.fst (.snd .v1)) (.fst (.snd (.snd (.snd (.snd (.snd (.snd .v1)))))))) rfl
          fun ρ₂ hp₂ _ => by simp only [Expr.eval, eval_v1]; exact ⟨trivial, hp₂.1.2.2.2.2.2.2.2.1⟩))
      <~T le_rfl) hafter) <~ (by dsimp only [Bres, L_honest, fig8SmIfaceDF] at hdomLe ⊢; linarith)
  exact (SessOK.bind (liftSessReE_pair_sessOK hst (liftSessReE_pair_sessOK hqB
      (liftSessReE_pair_sessOK hw (liftSessReE_pair_sessOK hci (liftSessReE_pair_sessOK hpk
        (liftSessReE_pair_sessOK hpq (liftSessReE_pair_sessOK hc hr)))))))
    (liftSessReC_caseOpt_sessOK
      (Qa := fun _ (r : (kDecOutT ℓ Pt).denote) => r.1 ≤ natCap (j + 1) ∧ r.2.1 ≤ natCap (j + 1))
      (Q := fun _ out => dfRecvPost q j out)
      (ng (P := P1) (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v0))))))) rfl fun ρ₁ hp₁ _ => by
        simp only [Expr.eval, eval_v0]; exact hp₁.2.2.2.2.2.2.2.2)
      (dfRejAmb (.fst .v0) rfl fun ρ₁ hp₁ => by simp only [Expr.eval, eval_v0]; exact hp₁.2.1)
      hsomeR)) <~ (by dsimp only [Bres]; omega)

private theorem fwdAnswerC_sessOK (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (qep Lq T q j W_cap : ℕ) (hLq1 : Fits w (Lq + 1)) (hqep : Fits w (qep + 1))
    (hTMfjFit : Fits w (T + maxForwardJumps)) (hTSk : T + maxForwardJumps ≤ skCap q)
    (hnc3 : Fits w (natCap (j + 1) + 3)) (hWio : Fits w (400 * W_cap + 2 ^ 31))
    {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    {stE : Expr aSessOps Γ (dfStepT ℓ Pt)} {qBE : Expr aSessOps Γ .bool}
    {wE : Expr aSessOps Γ (B 32)} {isDelE : Expr aSessOps Γ .bool}
    {ci?E : Expr aSessOps Γ (.opt .nat)} {pkE : Expr aSessOps Γ PK}
    {pq'E : Expr aSessOps Γ (B 32)} {c'E : Expr aSessOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))}
    (hst : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) stE)
      (fun _ st => SatE (dfStepT ℓ Pt) (dfStepShpAmb ℓ q j (natCap (j + 1))) st ∧
        RawSnapsWF st.1.2.2.2) 0)
    (hqB : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) qBE) (fun _ _ => True) 0)
    (hw : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) wE) (fun _ w0 => w0.length ≤ W_cap) 0)
    (hd : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) isDelE) (fun _ _ => True) 0)
    (hci : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) ci?E) (fun _ _ => True) 0)
    (hpk : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) pkE) (fun _ _ => True) 0)
    (hpq : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) pq'E)
      (fun _ pq => SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) pq) 0)
    (hc' : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) c'E)
      (fun _ c' => SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap (j + 1))) c') 0) :
    SOKw A (WD16 (by omega) qc) P
      (lDFC (by omega) (fwdAnswerC C K idA idB Dh encPt encT decT lam qep Lq T
        stE qBE wE isDelE ci?E pkE pq'E c'E))
      (fun _ out => dfRecvPost q j out)
      (Lq * (450 * ℓ + 2 ^ 30) + 3244 * W_cap + 14000 * ℓ +
        max (dfTightChalWeight w capTag .dl) (dfTightChalWeight w capTag .ij) + 2 ^ 38) := by
  have hLq : Fits w Lq := fits_mono (Nat.le_succ Lq) hLq1
  have hncFit : Fits w (natCap (j + 1)) := fits_mono (by omega) hnc3
  dsimp only [fwdAnswerC, fwdInTE]; rw [liftSessReC_bind, liftSessReC_bind]
  let tupT := Ty.prod (dfStepT ℓ Pt) (.prod .bool (.prod (B 32) (.prod .bool
    (.prod (.opt .nat) (.prod PK (.prod (B 32) (fig8CtT (ℓ := ℓ) (Pt := Pt))))))))
  let P1 : Env (tupT :: Γ) → Prop := fun ρ₁ =>
    P (envTl ρ₁) ∧ (SatE (dfStepT ℓ Pt) (dfStepShpAmb ℓ q j (natCap (j + 1))) (envHd ρ₁).1 ∧
      RawSnapsWF (envHd ρ₁).1.1.2.2.2) ∧
    True ∧ (envHd ρ₁).2.2.1.length ≤ W_cap ∧ True ∧ True ∧ True ∧
    SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) (envHd ρ₁).2.2.2.2.2.2.1 ∧
    SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap (j + 1))) (envHd ρ₁).2.2.2.2.2.2.2
  have hdomLe := chalDom_dl_ij_weight_le (ℓ := ℓ) (Pt := Pt) (W_cap := W_cap) hw64 hw192 hncFit
  let chalB :=
    873 * W_cap + 200000 + max (dfTightChalWeight w capTag .dl) (dfTightChalWeight w capTag .ij)
  have hqArg : SOKw A (WD16 (by omega) qc) P1
      (.ret (.pair (.fst (.snd .v0)) (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v0)))))))))
      (fun _ ve => SatE ((fig8SmIfaceDF ℓ Pt).dom .dl)
        ((), wireFig8CtShp W_cap (natCap (j + 1))) ve) 0 :=
    ngRet (.pair (.fst (.snd .v0)) (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v0)))))))) rfl
      fun ρ₁ hp₁ _ => by simp only [Expr.eval, eval_v0]; exact ⟨trivial, hp₁.2.2.2.2.2.2.2.2⟩
  have hiteQ := dlIjChalSwitch_poly_sessOK (q := q) (j := j) (W_cap := W_cap) (Bchal := chalB)
    hw64 hw192 hPt hℓ A qc (dfQuerySuite_toPolyPrim hPt hSuite) Lq hLq hWio (.fst .v0) rfl
    (.query (I := fig8SmIfaceDF ℓ Pt) .dl
      (.pair (.fst (.snd .v0)) (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v0)))))))))
    (.query (I := fig8SmIfaceDF ℓ Pt) .ij
      (.pair (.fst (.snd .v0)) (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v0)))))))))
    (ng (P := P1) (scBase (.fst (.fst .v0))) rfl fun ρ₁ hp₁ _ => by
      simp only [scBase, Expr.eval, eval_v0]; exact hp₁.2.1.1.1.1)
    (ngT (.fst (.snd .v0)))
    (ng (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v0))))))) rfl fun ρ₁ hp₁ _ => by
      simp only [Expr.eval, eval_v0]; exact len_le_of_sat_bytes32 hp₁.2.2.2.2.2.2.2.2.2.2.1.1)
    (fun _ _ _ _ _ hs0 => hs0)
    ((liftSessReC_chalQuery_sessOK hw64 hPt hℓ capTag hcapTag A qc hSuite .dl
      ((), wireFig8CtShp W_cap (natCap (j + 1))) rfl hqArg).conseq (fun _ h => h)
      (fun _ y _ hy => rr_bounds_of_dfAnsShp_dl_ij (j := j) capTag .dl (Or.inl rfl) y hy)
      (by dsimp only [chalB, fig8SmIfaceDF] at hdomLe ⊢
          have := le_max_left (dfTightChalWeight w capTag .dl) (dfTightChalWeight w capTag .ij)
          linarith))
    ((liftSessReC_chalQuery_sessOK hw64 hPt hℓ capTag hcapTag A qc hSuite .ij
      ((), wireFig8CtShp W_cap (natCap (j + 1))) rfl hqArg).conseq (fun _ h => h)
      (fun _ y _ hy => rr_bounds_of_dfAnsShp_dl_ij (j := j) capTag .ij (Or.inr rfl) y hy)
      (by dsimp only [chalB, fig8SmIfaceDF] at hdomLe ⊢
          have := le_max_right (dfTightChalWeight w capTag .dl) (dfTightChalWeight w capTag .ij)
          linarith))
  let Pc : Env ((fig8SmIfaceDF ℓ Pt).cod .dl :: tupT :: Γ) → Prop := fun ρc =>
    P1 (envTl ρc) ∧
    (∀ rr, envHd ρc = some (.inr rr) → rr.1 ≤ natCap (j + 1) ∧ rr.2.1 ≤ natCap (j + 1))
  have hafter := fwdAfterChal_sessOK hw64 hw192 hPt hℓ idA idB capTag A qc hSuite
    qep Lq T q j W_cap (100 * ℓ + 100000) hLq1 hqep hTMfjFit hTSk hnc3 hWio
    (Qrr := fun _ rr => rr.1 ≤ natCap (j + 1) ∧ rr.2.1 ≤ natCap (j + 1)) Pc
    (.fst .v1) (.fst .v3) (.fst .v3)
    (.fst (.snd (.snd (.snd (.snd .v3))))) (.fst (.snd (.snd (.snd (.snd (.snd .v3))))))
    (.fst (.snd .v3)) (.fst (.snd (.snd .v3))) (.fst (.snd (.snd (.snd .v3))))
    (.fst .v0) (.fst (.snd .v0))
    (.caseOpt (.snd (.snd .v0)) (.snd (.fst (defaultMcAtomicE (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)))) (.snd .v0))
    (.fst (.snd (.snd (.snd (.snd (.snd (.snd .v3)))))))
    (.fst .v4) (.fst (.snd .v4)) (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v4)))))))
    rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩
    (fun _ hpc _ hv rr hrr => hpc.2 rr (hv.trans (congrArg some hrr)))
    (fun ρc hpc => by simp only [Expr.eval, eval_v1]; exact hpc.1.2.1)
    (fun ρl hpl => by simp only [Expr.eval, eval_v3]; exact hpl.1.2.1)
    (fun ρr hpr hrr => by
      simp only [Expr.eval, eval_v0, eval_v3]
      exact ⟨hpr.1.2.1.1, hpr.1.2.2.2.1, hrr.1, hrr.2, hpr.1.2.2.2.2.2.2.2.1⟩)
    ((liftSessReE_caseOpt_sessOK (t := PlainT (ℓ := ℓ) (Pt := Pt))
      (Qa := fun _ (_ : (Ty.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT).denote) => True)
      (Q := fun _ m => SatE PlainT (ℓ / 32 + 1, 8 * ℓ) m)
      (ng (.snd (.snd .v0)) rfl fun _ _ _ _ _ => trivial)
      (defaultMcPlain_df_sessOK hw64 hw192 hℓ)
      ((ng (.snd .v0) rfl fun ρm _ _ => by simp only [Expr.eval, eval_v0]; exact sat_plain _) <~
        (Nat.zero_le _))) <~ (Nat.zero_add _).le)
    (fun ρp hpp => by
      rcases ρp with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩
      exact ⟨hpp.1.2.1.1, hpp.1.2.1.2, len_le_of_sat_bytes32 hpp.1.2.2.2.2.2.2.2.2.2.2.1.1⟩)
  exact (SessOK.bind (liftSessReE_pair_sessOK hst (liftSessReE_pair_sessOK hqB
      (liftSessReE_pair_sessOK hw (liftSessReE_pair_sessOK hd (liftSessReE_pair_sessOK hci
        (liftSessReE_pair_sessOK hpk (liftSessReE_pair_sessOK hpq hc')))))))
    (SessOK.bind hiteQ hafter)) <~
    (by dsimp only [chalB]
        have : Lq * (300 * ℓ + 2 ^ 29) + Lq * (150 * ℓ + 2 ^ 27) ≤ Lq * (450 * ℓ + 2 ^ 30) := by
          rw [← Nat.mul_add]; exact Nat.mul_le_mul_left Lq (by omega)
        linarith)

private theorem fwdEvictC_sessOK (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (qep q j W_cap Bkdec : ℕ) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hj : j < q)
    (hqep : Fits w (qep + 1)) (hWio : Fits w (400 * W_cap + 2 ^ 31))
    {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    {stE : Expr aSessOps Γ (dfStepT ℓ Pt)} {qBE : Expr aSessOps Γ .bool}
    {wE : Expr aSessOps Γ (B 32)} {isDelE : Expr aSessOps Γ .bool}
    {pkE : Expr aSessOps Γ PK} {pq'E : Expr aSessOps Γ (B 32)}
    {c'E : Expr aSessOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))}
    (hst : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) stE)
      (fun _ st => SatE (dfStepT ℓ Pt) (dfStepShpAmb ℓ q j (natCap (j + 1))) st ∧
        RawSnapsWF st.1.2.2.2) 0)
    (hqB : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) qBE) (fun _ _ => True) 0)
    (hw : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) wE) (fun _ w0 => w0.length ≤ W_cap) 0)
    (hngD : noGrowE isDelE = true)
    (hpk : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) pkE) (fun _ _ => True) 0)
    (hpq : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) pq'E)
      (fun _ pq => SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) pq) 0)
    (hc' : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) c'E)
      (fun ρ c' => SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap (j + 1))) c' ∧
        (isDelE.eval ρ = true →
          SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1))) c')) 0) :
    SOKw A (WD16 (by omega) qc) P
      (lDFC (by omega) (fwdEvictC C K idA idB Dh encPt encT decT lam qep q
        stE qBE wE isDelE pkE pq'E c'E))
      (fun _ out => dfRecvPost q j out)
      (q * (450 * ℓ + 2 ^ 30) + 3244 * W_cap + 120000 * ℓ + dfChalMax w capTag + Bkdec + 2 ^ 40) := by
  have hw0 : 0 < w := by omega
  obtain ⟨hq1Fit, hnc3, hTMfjFit, hTSk, _⟩ := fits_q_bounds hw64 hq32 hj
  have hqFit : Fits w q := fits_mono (Nat.le_succ q) hq1Fit
  have hncFit : Fits w (natCap (j + 1)) := fits_mono (by omega) hnc3
  have hncj3 : Fits w (natCap j + 3) :=
    fits_mono (Nat.add_le_add_right (natCap_mono (Nat.le_succ j)) 3) hnc3
  dsimp only [fwdEvictC]; rw [liftSessReC_bind]
  let tupT := dfFwdEvictInT ℓ Pt
  let P1 : Env (tupT :: Γ) → Prop := fun ρ₁ =>
    P (envTl ρ₁) ∧ (SatE (dfStepT ℓ Pt) (dfStepShpAmb ℓ q j (natCap (j + 1))) (envHd ρ₁).1 ∧
      RawSnapsWF (envHd ρ₁).1.1.2.2.2) ∧
    True ∧ (envHd ρ₁).2.2.1.length ≤ W_cap ∧ (envHd ρ₁).2.2.2.1 = isDelE.eval (envTl ρ₁) ∧ True ∧
    SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) (envHd ρ₁).2.2.2.2.2.1 ∧
    (SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap (j + 1))) (envHd ρ₁).2.2.2.2.2.2 ∧
      (isDelE.eval (envTl ρ₁) = true →
        SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1)))
          (envHd ρ₁).2.2.2.2.2.2))
  let Btot :=
    q * (450 * ℓ + 2 ^ 30) + 3244 * W_cap + 120000 * ℓ + dfChalMax w capTag + Bkdec + 2 ^ 40
  have hcond : SOKw A (WD16 hw0 qc) P1 (lDFE hw0 (.and (.fst (.snd (.snd (.snd .v0))))
        (.not (mSafeInjE (ssMir (scBase (.fst (.fst .v0))))))))
      (fun ρ₁ v => v = true → (envHd ρ₁).2.2.2.1 = true) 0 :=
    (liftSessReE_and_sessOK
      (ng (Q := fun (ρ₁ : Env (tupT :: Γ)) b => b = (envHd ρ₁).2.2.2.1)
        (.fst (.snd (.snd (.snd .v0)))) rfl fun ρ₁ _ _ => by simp only [Expr.eval, eval_v0])
      (liftSessReE_not_sessOK (Q := fun _ _ => True)
        (mSafeInjE_sessOK (I := fig8SmIfaceDF ℓ Pt) (A := A) (WD := WD16 hw0 qc) q j hncj3
          (P := P1) (sE := ssMir (scBase (.fst (.fst .v0))))
          (ng _ rfl fun ρ₁ hp₁ _ => by
            simp only [ssMir, scBase, Expr.eval, eval_v0]; exact hp₁.2.1.1.1.1.1)))).conseq
      (fun _ h => h) (fun _ _ _ ⟨_, _, hvEq, hxEq, _⟩ hv => by
        rw [hvEq] at hv; exact hxEq.symm.trans ((Bool.and_eq_true _ _).mp hv).1) (by omega)
  have hthen := (fwdProbeThenRej_sessOK hw64 hw192 hPt hℓ capTag A qc hSuite hcapTag q j
      hqFit hncFit (P := fun ρ₁ => P1 ρ₁ ∧ (true = true → (envHd ρ₁).2.2.2.1 = true))
      (qBE := .fst (.snd .v0)) (c'E := .snd (.snd (.snd (.snd (.snd (.snd .v0))))))
      (exE := .snd (.fst .v0)) (sCE1 := .fst (.fst .v1)) rfl rfl rfl rfl
      (fun ρ₁ ⟨hp₁, hct⟩ => by
        simp only [Expr.eval, eval_v0]
        exact ⟨hp₁.2.2.2.2.2.2.2.2 (hp₁.2.2.2.2.1.symm.trans (hct rfl)), hp₁.2.1.1.2⟩)
      (fun ρ₂ hp₂ => by
        simp only [Expr.eval, eval_v1]; exact ⟨hp₂.1.2.1.1.1, hp₂.1.2.1.2⟩)).conseq
    (B' := Btot) (fun _ h => h) (fun _ _ _ h => h)
    (by dsimp only [Btot, dfChalMax, L_honest]
        have h1 : q * (150 * ℓ + 2 ^ 28) ≤ q * (450 * ℓ + 2 ^ 30) :=
          Nat.mul_le_mul_left q (by clear * -; linarith)
        have h2 := le_max_right (max (dfTightChalWeight w capTag .dl)
          (dfTightChalWeight w capTag .ij)) (dfTightChalWeight w capTag .df)
        linarith)
  have helse := (fwdAnswerC_sessOK hw64 hw192 hPt hℓ idA idB capTag A qc hSuite hcapTag qep q
      (50000 * q) q j W_cap hq1Fit hqep hTMfjFit hTSk hnc3 hWio
      (P := fun ρ₁ => P1 ρ₁ ∧ (false = true → (envHd ρ₁).2.2.2.1 = true))
    (ng (.fst .v0) rfl fun ρ₁ ⟨hp₁, _⟩ _ => by simp only [Expr.eval, eval_v0]; exact hp₁.2.1)
    (ngT (.fst (.snd .v0)))
    (ng (.fst (.snd (.snd .v0))) rfl fun ρ₁ ⟨hp₁, _⟩ _ => by
      simp only [Expr.eval, eval_v0]; exact hp₁.2.2.2.1)
    (ngT (.fst (.snd (.snd (.snd .v0))))) (ngT .none)
    (ngT (.fst (.snd (.snd (.snd (.snd .v0))))))
    (ng (.fst (.snd (.snd (.snd (.snd (.snd .v0)))))) rfl fun ρ₁ ⟨hp₁, _⟩ _ => by
      simp only [Expr.eval, eval_v0]; exact hp₁.2.2.2.2.2.2.1)
    (ng (.snd (.snd (.snd (.snd (.snd (.snd .v0)))))) rfl fun ρ₁ ⟨hp₁, _⟩ _ => by
      simp only [Expr.eval, eval_v0]; exact hp₁.2.2.2.2.2.2.2.1)).conseq
    (B' := Btot) (fun _ h => h) (fun _ _ _ h => h)
    (by dsimp only [Btot, dfChalMax]
        have := le_max_left (max (dfTightChalWeight w capTag .dl)
          (dfTightChalWeight w capTag .ij)) (dfTightChalWeight w capTag .df)
        linarith)
  exact (SessOK.bind (liftSessReE_pair_sessOK hst (liftSessReE_pair_sessOK hqB
      (liftSessReE_pair_sessOK hw
        (liftSessReE_pair_sessOK (ng (Q := fun ρ d => d = isDelE.eval ρ) isDelE hngD fun _ _ _ => rfl)
          (liftSessReE_pair_sessOK hpk (liftSessReE_pair_sessOK hpq hc'))))))
    (liftSessReC_ite_rel_sessOK hcond hthen helse)) <~ (by dsimp only [Btot]; exact le_of_eq (by ring))

private theorem fwdHookC_sessOK (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (qep q j W_cap Bkdec : ℕ) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hj : j < q)
    (hqep : Fits w (qep + 1)) (hWio : Fits w (400 * W_cap + 2 ^ 31))
    (hkdec : KnownSeedDFSpec (hw0 := by omega) A qc idA idB q (25001 * q + 25000) (2 ^ 32) q j Bkdec)
    {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    {stE : Expr aSessOps Γ (dfStepT ℓ Pt)} {qBE : Expr aSessOps Γ .bool}
    {wE : Expr aSessOps Γ (B 32)} {isDelE : Expr aSessOps Γ .bool}
    {ci?E : Expr aSessOps Γ (.opt .nat)} {pkE : Expr aSessOps Γ PK}
    {pq'E : Expr aSessOps Γ (B 32)}
    {honestCE : Expr aSessOps Γ (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt)))}
    {c'E : Expr aSessOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))} {Bc' : ℕ}
    (hst : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) stE)
      (fun _ st => SatE (dfStepT ℓ Pt) (dfStepShpAmb ℓ q j (natCap (j + 1))) st ∧
        RawSnapsWF st.1.2.2.2) 0)
    (hqB : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) qBE) (fun _ _ => True) 0)
    (hw : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) wE)
      (fun ρ w0 => w0.length ≤ W_cap ∧ (isDelE.eval ρ = true → w0.length ≤ L_honest ℓ)) 0)
    (hngD : noGrowE isDelE = true)
    (hci : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) ci?E) (fun _ _ => True) 0)
    (hpk : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) pkE) (fun _ _ => True) 0)
    (hpq : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) pq'E)
      (fun _ pq => SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) pq) 0)
    (hhon : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) honestCE)
      (fun _ hc? => ∀ c, hc? = some c →
        SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) c) 0)
    (hc' : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) c'E)
      (fun ρ c' => SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap (j + 1))) c' ∧
        (isDelE.eval ρ = true →
          SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1))) c')) Bc') :
    SOKw A (WD16 (by omega) qc) P
      (lDFC (by omega) (fwdHookC C K idA idB Dh encPt encT decT lam qep q
        stE qBE wE isDelE ci?E pkE pq'E honestCE c'E))
      (fun _ out => dfRecvPost q j out)
      (Bc' + q * (450 * ℓ + 2 ^ 30) + 3244 * W_cap + 120000 * ℓ +
        dfChalMax w capTag + Bkdec + 2 ^ 40) := by
  have hw0 : 0 < w := by omega
  obtain ⟨hq1Fit, hnc3, hTMfjFit, hTSk, h232Le⟩ := fits_q_bounds hw64 hq32 hj
  have hqFit : Fits w q := fits_mono (Nat.le_succ q) hq1Fit
  have h232Fit : Fits w (2 ^ 32) := fits64 hw64 (by norm_num)
  have hnc1 : Fits w (natCap (j + 1) + 1) := fits_mono (by omega) hnc3
  have hncFit : Fits w (natCap (j + 1)) := fits_mono (by omega) hnc3
  have hncj3 : Fits w (natCap j + 3) :=
    fits_mono (Nat.add_le_add_right (natCap_mono (Nat.le_succ j)) 3) hnc3
  dsimp only [fwdHookC]; rw [liftSessReC_bind]
  let tupT := dfFwdInT ℓ Pt
  let P1 : Env (tupT :: Γ) → Prop := fun ρ₁ =>
    P (envTl ρ₁) ∧ (SatE (dfStepT ℓ Pt) (dfStepShpAmb ℓ q j (natCap (j + 1))) (envHd ρ₁).1 ∧
      RawSnapsWF (envHd ρ₁).1.1.2.2.2) ∧
    True ∧ ((envHd ρ₁).2.2.1.length ≤ W_cap ∧
      (isDelE.eval (envTl ρ₁) = true → (envHd ρ₁).2.2.1.length ≤ L_honest ℓ)) ∧
    (envHd ρ₁).2.2.2.1 = isDelE.eval (envTl ρ₁) ∧ True ∧ True ∧
    SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) (envHd ρ₁).2.2.2.2.2.2.1 ∧
    (∀ c, (envHd ρ₁).2.2.2.2.2.2.2.1 = some c →
      SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) c) ∧
    (SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap (j + 1)))
        (envHd ρ₁).2.2.2.2.2.2.2.2 ∧
      (isDelE.eval (envTl ρ₁) = true →
        SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1)))
          (envHd ρ₁).2.2.2.2.2.2.2.2))
  let Btot :=
    q * (450 * ℓ + 2 ^ 30) + 3244 * W_cap + 120000 * ℓ + dfChalMax w capTag + Bkdec + 2 ^ 40
  let Bsub := q * (150 * ℓ + 2 ^ 28) + 50000 * ℓ + dfChalMax w capTag + 2 ^ 38 + 2 ^ 34
  let Bbody := q * (450 * ℓ + 2 ^ 30) + 3244 * W_cap + 119000 * ℓ + dfChalMax w capTag + Bkdec +
    (2 ^ 39 + 2 ^ 38 + 2 ^ 35)
  have mkAns : ∀ {Δ} {P' : Env Δ → Prop} (vT : Expr aSessOps Δ tupT) (B' : ℕ),
      noGrowE vT = true →
      (∀ ρ, P' ρ →
        (SatE (dfStepT ℓ Pt) (dfStepShpAmb ℓ q j (natCap (j + 1))) (vT.eval ρ).1 ∧
          RawSnapsWF (vT.eval ρ).1.1.2.2.2) ∧
        (vT.eval ρ).2.2.1.length ≤ W_cap ∧
        SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) (vT.eval ρ).2.2.2.2.2.2.1 ∧
        SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap (j + 1)))
          (vT.eval ρ).2.2.2.2.2.2.2.2) →
      q * (450 * ℓ + 2 ^ 30) + 3244 * W_cap + 14000 * ℓ +
        max (dfTightChalWeight w capTag .dl) (dfTightChalWeight w capTag .ij) + 2 ^ 38 ≤ B' →
      SOKw A (WD16 hw0 qc) P' (lDFC hw0 (fwdAnswerC C K idA idB Dh encPt encT decT lam qep q (50000 * q)
          (.fst vT) (.fst (.snd vT)) (.fst (.snd (.snd vT))) (.fst (.snd (.snd (.snd vT))))
          (.fst (.snd (.snd (.snd (.snd vT))))) (.fst (.snd (.snd (.snd (.snd (.snd vT))))))
          (.fst (.snd (.snd (.snd (.snd (.snd (.snd vT)))))))
          (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd vT))))))))))
        (fun _ out => dfRecvPost q j out) B' := fun vT B' hngV hP' hB' =>
    (fwdAnswerC_sessOK hw64 hw192 hPt hℓ idA idB capTag A qc hSuite hcapTag qep q (50000 * q)
      q j W_cap hq1Fit hqep hTMfjFit hTSk hnc3 hWio
      (ng (.fst vT) hngV fun ρ hp _ => (hP' ρ hp).1) (ngT (.fst (.snd vT)) hngV)
      (ng (.fst (.snd (.snd vT))) hngV fun ρ hp _ => (hP' ρ hp).2.1)
      (ngT (.fst (.snd (.snd (.snd vT)))) hngV) (ngT (.fst (.snd (.snd (.snd (.snd vT))))) hngV)
      (ngT (.fst (.snd (.snd (.snd (.snd (.snd vT)))))) hngV)
      (ng (.fst (.snd (.snd (.snd (.snd (.snd (.snd vT))))))) hngV fun ρ hp _ => (hP' ρ hp).2.2.1)
      (ng (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd vT)))))))) hngV
        fun ρ hp _ => (hP' ρ hp).2.2.2)).conseq (B' := B') (fun _ h => h) (fun _ _ _ h => h) hB'
  have hdlMax : max (dfTightChalWeight w capTag .dl) (dfTightChalWeight w capTag .ij) ≤
      dfChalMax w capTag :=
    le_max_left _ (dfTightChalWeight w capTag .df)
  have hnoneHc := mkAns (P' := P1) .v0 Btot rfl
    (fun ρ₁ hp₁ => by
      simp only [eval_v0]; exact ⟨hp₁.2.1, hp₁.2.2.2.1.1, hp₁.2.2.2.2.2.2.2.1, hp₁.2.2.2.2.2.2.2.2.2.1⟩)
    (by dsimp only [Btot]; linarith)
  let Psome : Env (fig8CtT (ℓ := ℓ) (Pt := Pt) :: tupT :: Γ) → Prop := fun ρ₂ =>
    P1 (envTl ρ₂) ∧ SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) (envHd ρ₂)
  let isDel1E : Expr aSessOps (fig8CtT (ℓ := ℓ) (Pt := Pt) :: tupT :: Γ) .bool :=
    .fst (.snd (.snd (.snd .v1)))
  have hcondSome := eqCDelNotSafe_poly_sessOK (q := q) (j := j) (W_cap := W_cap)
    hw64 hw192 hPt hℓ A qc (dfQuerySuite_toPolyPrim hPt hSuite) (fits_w100 hWio) hncj3
    (P := Psome) .v0 (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v1))))))))
    isDel1E (ssMir (scBase (.fst (.fst .v1)))) rfl rfl rfl rfl fun ρ₂ hp₂ => by
      simp only [ssMir, scBase, Expr.eval, eval_v0, eval_v1]
      exact ⟨len_le_of_sat_bytes32 hp₂.2.2.2.1.1,
        len_le_of_sat_bytes32 hp₂.1.2.2.2.2.2.2.2.2.2.1.2.2.1.1, hp₂.1.2.1.1.1.1.1⟩
  let Pthen : Env (fig8CtT (ℓ := ℓ) (Pt := Pt) :: tupT :: Γ) → Prop := fun ρ₂ =>
    Psome ρ₂ ∧ (true = true → isDel1E.eval ρ₂ = true)
  have hdThen : ∀ ρ₂, Pthen ρ₂ → isDelE.eval (envTl (envTl ρ₂)) = true := fun ρ₂ ⟨hp₂, hct⟩ => by
    have h1 := hct rfl; simp only [isDel1E, Expr.eval, eval_v1] at h1
    exact hp₂.1.2.2.2.2.1.symm.trans h1
  let Pkres : Env (.opt (.opt (kDecOutT ℓ Pt)) :: fig8CtT (ℓ := ℓ) (Pt := Pt) :: tupT :: Γ) → Prop :=
    fun ρ₃ => Pthen (envTl ρ₃) ∧
      (∀ inner r, envHd ρ₃ = some inner → inner = some r →
        r.1 ≤ natCap (j + 1) ∧ r.2.1 ≤ natCap (j + 1))
  have hprobeK := (fwdProbeThenRej_sessOK hw64 hw192 hPt hℓ capTag A qc hSuite hcapTag q j
      hqFit hncFit (P := Pkres) (qBE := .fst (.snd .v2))
      (c'E := .snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v2))))))))
      (exE := .snd (.fst .v2)) (sCE1 := .fst (.fst .v3)) rfl rfl rfl rfl
      (fun ρ₃ hp₃ => by
        have hdT := hdThen (envTl ρ₃) hp₃.1; simp only [Expr.eval, eval_v2]
        exact ⟨hp₃.1.1.1.2.2.2.2.2.2.2.2.2.2 hdT, hp₃.1.1.1.2.1.1.2⟩)
      (fun ρ₄ hp₄ => by
        simp only [Expr.eval, eval_v3]; exact ⟨hp₄.1.1.1.2.1.1.1, hp₄.1.1.1.2.1.2⟩)).conseq
    (B' := Bsub) (fun _ h => h) (fun _ _ _ h => h)
    (by dsimp only [Bsub, dfChalMax, L_honest]
        have := le_max_right (max (dfTightChalWeight w capTag .dl)
          (dfTightChalWeight w capTag .ij)) (dfTightChalWeight w capTag .df)
        linarith)
  have hresyncK := (fwdResyncC_sessOK hw64 hw192 hPt hℓ idA idB capTag A qc hSuite hcapTag qep q
      (50000 * q) q j hq1Fit hqep hTMfjFit hTSk hnc3
      (P := fun ρ₄ : Env (.opt (kDecOutT ℓ Pt) :: .opt (.opt (kDecOutT ℓ Pt)) ::
            fig8CtT (ℓ := ℓ) (Pt := Pt) :: tupT :: Γ) =>
        Pkres (envTl ρ₄) ∧ (∀ r, envHd ρ₄ = some r → r.1 ≤ natCap (j + 1) ∧ r.2.1 ≤ natCap (j + 1)))
    (ng (.fst .v3) rfl fun ρ₄ hp₄ _ => by simp only [Expr.eval, eval_v3]; exact hp₄.1.1.1.1.2.1)
    (ngT (.fst (.snd .v3)))
    (ng (.fst (.snd (.snd .v3))) rfl fun ρ₄ hp₄ _ => by
      have hdT := hdThen (envTl (envTl ρ₄)) hp₄.1.1
      simp only [Expr.eval, eval_v3]; exact hp₄.1.1.1.1.2.2.2.1.2 hdT)
    (ngT (.fst (.snd (.snd (.snd (.snd .v3))))))
    (ngT (.fst (.snd (.snd (.snd (.snd (.snd .v3)))))))
    (ng (.fst (.snd (.snd (.snd (.snd (.snd (.snd .v3))))))) rfl fun ρ₄ hp₄ _ => by
      simp only [Expr.eval, eval_v3]; exact hp₄.1.1.1.1.2.2.2.2.2.2.2.1)
    (ng .v2 rfl fun ρ₄ hp₄ _ => by simp only [eval_v2]; exact hp₄.1.1.1.2)
    (ng .v0 rfl fun ρ₄ hp₄ _ => by simp only [eval_v0]; exact hp₄.2)).conseq
    (B' := Bsub) (fun _ h => h) (fun _ _ _ h => h)
    (by dsimp only [Bsub, dfChalMax]
        have : q * (150 * ℓ + 2 ^ 27) ≤ q * (150 * ℓ + 2 ^ 28) :=
          Nat.mul_le_mul_left q (by clear * -; linarith)
        have := (le_max_left (dfTightChalWeight w capTag .dl) (dfTightChalWeight w capTag .ij)).trans
          (le_max_left _ (dfTightChalWeight w capTag .df))
        linarith)
  have hevalCK : SOKw A (WD16 hw0 qc) Pthen (lDFC hw0
        (fwdEvalCKSC C K idA idB Dh encPt encT decT lam q (50000 * q) (25001 * q + 25000) (2 ^ 32)
          (.fst (.fst .v1)) (.fst (.snd .v1)) (.fst (.snd (.snd .v1))) .v0
          (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v1))))))))))
      (fun _ res => ∀ inner r, res = some inner → inner = some r →
        r.1 ≤ natCap (j + 1) ∧ r.2.1 ≤ natCap (j + 1))
      (q * (150 * ℓ + 2 ^ 28) + 60000 * ℓ + 2 ^ 39 + Bkdec) := by
    dsimp only [fwdEvalCKSC, fwdOrElseOptE]; rw [liftSessReC_bind]
    let ckT := Ty.prod (simFullT ℓ Pt) (.prod .bool (.prod (B 32)
      (.prod (fig8CtT (ℓ := ℓ) (Pt := Pt)) (fig8CtT (ℓ := ℓ) (Pt := Pt)))))
    let Qck : ckT.denote → Prop := fun x =>
      (SatE (simFullT ℓ Pt) (simFullShpAmb ℓ q j (natCap (j + 1))) x.1 ∧ RawSnapsWF x.1.2.2.2) ∧
      x.2.2.1.length ≤ L_honest ℓ ∧ x.2.2.2.1.2.2.1.1.length ≤ L_honest ℓ ∧
      x.2.2.2.2.1.1 ≤ natCap (j + 1) ∧ x.2.2.2.2.2.2.1.1.length ≤ L_honest ℓ
    let Pck : Env (ckT :: fig8CtT (ℓ := ℓ) (Pt := Pt) :: tupT :: Γ) → Prop :=
      fun ρc => Pthen (envTl ρc) ∧ Qck (envHd ρc)
    exact (SessOK.bind
      (ng (P := Pthen) (Q := fun _ x => Qck x)
        (.pair (.fst (.fst .v1)) (.pair (.fst (.snd .v1)) (.pair (.fst (.snd (.snd .v1)))
          (.pair .v0 (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v1)))))))))))) rfl
        fun ρ₂ hp₂ _ => by
          have hdT := hdThen ρ₂ hp₂; simp only [Expr.eval, eval_v0, eval_v1]
          have hcHon := hp₂.1.1.2.2.2.2.2.2.2.2.2.2 hdT
          exact ⟨⟨hp₂.1.1.2.1.1.1, hp₂.1.1.2.1.2⟩, hp₂.1.1.2.2.2.1.2 hdT,
            len_le_of_sat_bytes32 hp₂.1.2.2.2.1.1, hcHon.1.1, len_le_of_sat_bytes32 hcHon.2.2.1.1⟩)
      (evalCKSBody_poly_sessOK true hw64 hw192 hPt hℓ idA idB A qc (dfQuerySuite_toPolyPrim hPt hSuite)
        hqFit h232Fit hTMfjFit hnc1 hTSk h232Le (P := Pck)
        (.fst .v0) (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
        (.fst (.snd (.snd (.snd .v0)))) (.snd (.snd (.snd (.snd .v0)))) rfl rfl rfl rfl
        (fun ρc hpc => by
          simp only [Expr.eval, eval_v0]; exact ⟨hpc.2.1.1, hpc.2.2.2.1, hpc.2.2.2.2.1, hpc.2.2.2.2.2⟩)
        (hkdec (P := Pck) (scSnaps (.fst .v0)) (.fst (.snd .v0))
          (.fst (.fst (.fst (.snd (.snd (.snd .v0)))))) (.fst (.snd (.snd .v0)))
          (.snd (.snd (.snd (.snd .v0)))) rfl rfl rfl rfl rfl fun ρc hpc => by
            simp only [scSnaps, Expr.eval, eval_v0]
            exact ⟨hpc.2.1.1.2.2.2, hpc.2.1.2, hpc.2.2.1, hpc.2.2.2.2.2⟩))) <~ (Nat.zero_add _).le
  have hthenSome : SOKw A (WD16 hw0 qc) Pthen (lDFC hw0 (.bind
        (fwdEvalCKSC C K idA idB Dh encPt encT decT lam q (50000 * q) (25001 * q + 25000) (2 ^ 32)
          (.fst (.fst .v1)) (.fst (.snd .v1)) (.fst (.snd (.snd .v1))) .v0
          (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v1)))))))))
        (.caseOpt .v0
          (.bind (fwdProbeC C K Dh encPt encT decT lam q (.fst (.snd .v2))
              (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v2)))))))) (.snd (.fst .v2)))
            (.ret (fwdRejOutE C K Dh encPt encT decT lam (.pair (.fst (.fst .v3)) .v0))))
          (fwdResyncC C K idA idB Dh encPt encT decT lam qep q (50000 * q) (.fst .v3)
            (.fst (.snd .v3)) (.fst (.snd (.snd .v3))) (.fst (.snd (.snd (.snd (.snd .v3)))))
            (.fst (.snd (.snd (.snd (.snd (.snd .v3))))))
            (.fst (.snd (.snd (.snd (.snd (.snd (.snd .v3))))))) .v2 .v0))))
      (fun _ out => dfRecvPost q j out) Bbody := by
    rw [liftSessReC_bind]
    exact (SessOK.bind hevalCK (liftSessReC_caseOpt_sessOK
      (Qa := fun _ (inner : (Ty.opt (kDecOutT ℓ Pt)).denote) =>
        ∀ r, inner = some r → r.1 ≤ natCap (j + 1) ∧ r.2.1 ≤ natCap (j + 1))
      (Q := fun _ out => dfRecvPost q j out)
      (ng (P := Pkres) .v0 rfl fun ρ₃ hp₃ _ inner hi r hr => by
        simp only [eval_v0] at hi; exact hp₃.2 inner r hi hr)
      hprobeK hresyncK)) <~ (by
        dsimp only [Bbody, Bsub]
        have : q * (150 * ℓ + 2 ^ 28) + q * (150 * ℓ + 2 ^ 28) ≤ q * (450 * ℓ + 2 ^ 30) := by
          rw [← Nat.mul_add]; exact Nat.mul_le_mul_left q (by clear * -; linarith)
        linarith)
  have helseSome := mkAns (P' := fun ρ₂ : Env (fig8CtT (ℓ := ℓ) (Pt := Pt) :: tupT :: Γ) =>
      Psome ρ₂ ∧ (false = true → isDel1E.eval ρ₂ = true)) .v1 Bbody rfl
    (fun ρ₂ ⟨hp₂, _⟩ => by
      simp only [eval_v1]
      exact ⟨hp₂.1.2.1, hp₂.1.2.2.2.1.1, hp₂.1.2.2.2.2.2.2.2.1, hp₂.1.2.2.2.2.2.2.2.2.2.1⟩)
    (by dsimp only [Bbody]; linarith)
  exact (SessOK.bind (liftSessReE_pair_sessOK hst (liftSessReE_pair_sessOK hqB
      (liftSessReE_pair_sessOK hw
        (liftSessReE_pair_sessOK (ng (Q := fun ρ d => d = isDelE.eval ρ) isDelE hngD fun _ _ _ => rfl)
          (liftSessReE_pair_sessOK hci (liftSessReE_pair_sessOK hpk
            (liftSessReE_pair_sessOK hpq (liftSessReE_pair_sessOK hhon hc'))))))))
    (liftSessReC_caseOpt_sessOK
      (Qa := fun _ (c : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote) =>
        SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) c)
      (Q := fun _ out => dfRecvPost q j out)
      (ng (P := P1) (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v0)))))))) rfl fun ρ₁ hp₁ _ => by
        simp only [Expr.eval, eval_v0]; exact hp₁.2.2.2.2.2.2.2.2.1)
      hnoneHc ((liftSessReC_ite_rel_sessOK hcondSome hthenSome helseSome) <~
        (by dsimp only [Btot, Bbody]; linarith)))) <~ (by dsimp only [Btot]; exact le_of_eq (by ring))

/-! ## §3. Existing/New Epoch Branches (`fwdRecvSameC`, `fwdRecvNewC`) & Halted Recv Arm -/

private theorem fwdRecvSameC_sessOK (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (qep q j W_cap Bkdec : ℕ) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hj : j < q)
    (hqep : Fits w (qep + 1)) (hLhLe : L_honest ℓ ≤ W_cap) (hWio : Fits w (400 * W_cap + 2 ^ 31))
    (hkdec : KnownSeedDFSpec (hw0 := by omega) A qc idA idB q (25001 * q + 25000) (2 ^ 32) q j Bkdec) :
    SOKw A (WD16 (by omega) qc)
      (fun ρ : Env [dfRecvSameInT ℓ Pt] =>
        let x := envHd ρ; dfBranchCore q j W_cap x.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1)
      (lDFC (by omega) (fwdRecvSameC C K idA idB Dh encPt encT decT lam qep q))
      (fun _ out => dfRecvPost q j out)
      (q * (450 * ℓ + 2 ^ 30) + 3244 * W_cap + 120000 * ℓ +
        dfChalMax w capTag + Bkdec + 2 ^ 40 + 2 ^ 22) := by
  have hncLe : natCap j ≤ natCap (j + 1) := natCap_mono (Nat.le_succ j)
  have h232Le : 2 ^ 32 ≤ natCap (j + 1) := by dsimp only [natCap]; omega
  let P0 : Env [dfRecvSameInT ℓ Pt] → Prop := fun ρ =>
    let x := envHd ρ; dfBranchCore q j W_cap x.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1
  let Bsame :=
    q * (450 * ℓ + 2 ^ 30) + 3244 * W_cap + 120000 * ℓ + dfChalMax w capTag + Bkdec + 2 ^ 40 + 2 ^ 22
  dsimp only [fwdRecvSameC]
  have hg0 := getChainDE_sessOK hw64 (natCap j) (P := P0)
    (ng (A := A) (qc := qc) (pGet (ssChains (scBase (.fst (.fst .v0)))) (.fst (.snd .v0))) rfl
      fun ρ hp _ => by
        rcases ρ with _ | ⟨x, _⟩; have hch := hp.1.1.1.2.2.2.2.2.1
        change SatE (.list (ghostChainT ℓ Pt)) (5, ghostChainShp (natCap j))
          (if (x.2.1 : Bool) = true then x.1.1.1.2.2.2.2.2.1.2 else x.1.1.1.2.2.2.2.2.1.1)
        cases x.2.1 <;> [exact hch.1; exact hch.2])
    (ngT (.snd (.snd (.snd (.snd (.snd (.snd .v0)))))))
  let isDelSameE : Expr aSessOps [dfRecvSameInT ℓ Pt] .bool := .fst (.snd (.snd (.snd .v0)))
  have hc'0 := fwdMkCE_pred_sessOK (A := A) (qc := qc) hw64 hw192 (P := P0)
    (Qc := fun ρ c' => SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap (j + 1))) c' ∧
      (isDelSameE.eval ρ = true →
        SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1))) c'))
    (Qt := fun _ t => t ≤ natCap (j + 1)) (QT := fun _ T? => SatE (.opt PtT) (1, 768) T?)
    (Qlct := fun ρ lct => lct.1 ≤ natCap (j + 1) ∧ lct.2.1.1.length ≤ (envHd ρ).2.2.1.length)
    (ng (.fst (.snd (.snd (.snd (.snd (.snd .v0)))))) rfl fun ρ hp _ c hc => by
      simp only [Expr.eval, eval_v0] at hc; have hcSat := hp.2.2.2.2.2.2.2.2.2 c hc
      exact ⟨wireFig8CtShp_mono hcSat hLhLe hncLe, fun _ => wireFig8CtShp_mono hcSat le_rfl hncLe⟩)
    ((liftSessReE_fst_sessOK (Q₁ := fun _ t => t ≤ natCap (j + 1))
      (liftSessReE_snd_sessOK (Q₂ := fun _ (p : (Ty.prod .nat (.prod .nat (.list .nat))).denote) =>
          p.1 ≤ natCap (j + 1))
        (hg0 <~ (by omega : _ ≤ 0)) fun _ _ hg => hg.2.1.trans hncLe) fun _ _ hp => hp) <~ le_rfl)
    (ng (.fst (.snd (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v0))))))))) rfl fun ρ hp _ => by
      simp only [Expr.eval, eval_v0]; exact hp.2.2.2.2.2.2.1)
    (ng (.snd (.snd (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v0))))))))) rfl fun ρ hp _ => by
      simp only [Expr.eval, eval_v0]; exact ⟨hp.2.2.2.2.2.2.2.1.trans h232Le, hp.2.2.2.2.2.2.2.2.1⟩)
    fun ρ _ _ _ hp ht hT ⟨hl1, hl2⟩ => by
      simp only [isDelSameE, Expr.eval, eval_v0]
      exact fig8Ct_wireAndHon_of_parts ht hT hl1 hl2 hp.2.2.1 hp.2.2.2.1
  have hhook := (fwdHookC_sessOK hw64 hw192 hPt hℓ idA idB capTag A qc hSuite hcapTag qep q j W_cap
      Bkdec hq32 hj hqep hWio hkdec (P := P0)
    (ng (.fst .v0) rfl fun ρ hp _ => by
      simp only [Expr.eval, eval_v0]; exact ⟨sat_dfStepShpAmb_of_dfStepShp hp.1, hp.2.1⟩)
    (ngT (.fst (.snd .v0)))
    (ng (.fst (.snd (.snd .v0))) rfl fun ρ hp _ => by
      simp only [isDelSameE, Expr.eval, eval_v0]; exact ⟨hp.2.2.1, hp.2.2.2.1⟩)
    rfl (ngT (.some (.snd (.snd (.snd (.snd (.snd (.snd .v0))))))))
    (ngT (.fst (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v0)))))))))
    (ng (.fst (.fst (.snd (.snd (.snd (.snd .v0)))))) rfl fun ρ hp _ => by
      simp only [Expr.eval, eval_v0]; exact hp.2.2.2.2.1)
    (ng (.fst (.snd (.snd (.snd (.snd (.snd .v0)))))) rfl fun ρ hp _ => by
      simp only [Expr.eval, eval_v0]; exact hp.2.2.2.2.2.2.2.2.2) hc'0).conseq
    (B' := Bsame) (fun _ h => h) (fun _ _ _ h => h) (by dsimp only [Bsame]; linarith)
  exact (liftSessReC_ite_sessOK
    ((ghostRejectsE_sessOK hw64 (hg0 <~T le_rfl) (ngT _)) <~ (by omega : _ ≤ 0))
    (dfRejAmb (.fst .v0) rfl fun ρ hp => by
      simp only [Expr.eval, eval_v0]; exact ⟨sat_dfStepShpAmb_of_dfStepShp hp.1, hp.2.1⟩)
    hhook) <~ (Nat.zero_add _).le

private theorem fwdRecvNewC_sessOK (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (qep q j W_cap Bkdec : ℕ) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hj : j < q)
    (hqep : Fits w (qep + 1)) (hLhLe : L_honest ℓ ≤ W_cap) (hWio : Fits w (400 * W_cap + 2 ^ 31))
    (hkdec : KnownSeedDFSpec (hw0 := by omega) A qc idA idB q (25001 * q + 25000) (2 ^ 32) q j Bkdec) :
    SOKw A (WD16 (by omega) qc)
      (fun ρ : Env [dfRecvNewInT ℓ Pt] =>
        let x := envHd ρ; dfBranchCore q j W_cap x.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
      (lDFC (by omega) (fwdRecvNewC C K idA idB Dh encPt encT decT lam qep q))
      (fun _ out => dfRecvPost q j out)
      (q * (450 * ℓ + 2 ^ 30) + 3244 * W_cap + 120000 * ℓ +
        dfChalMax w capTag + Bkdec + 2 ^ 40 + 2 ^ 22) := by
  obtain ⟨_, hnc3, _, _, h232Le⟩ := fits_q_bounds hw64 hq32 hj
  have hncLe : natCap j ≤ natCap (j + 1) := natCap_mono (Nat.le_succ j)
  have hncFit : Fits w (natCap (j + 1)) := fits_mono (by omega) hnc3
  have hncj1 : Fits w (natCap j + 1) := fits_mono natCap_step_le hncFit
  let P0 : Env [dfRecvNewInT ℓ Pt] → Prop := fun ρ =>
    let x := envHd ρ; dfBranchCore q j W_cap x.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2
  let Bcore :=
    q * (450 * ℓ + 2 ^ 30) + 3244 * W_cap + 120000 * ℓ + dfChalMax w capTag + Bkdec + 2 ^ 40 + 16000
  dsimp only [fwdRecvNewC]
  have hstAmb : ∀ {Δ} {P' : Env Δ → Prop} (xE : Expr aSessOps Δ (dfRecvNewInT ℓ Pt)),
      noGrowE xE = true →
      (∀ ρ', P' ρ' →
        SatE (dfStepT ℓ Pt) (dfStepShp ℓ q j) (xE.eval ρ').1 ∧ RawSnapsWF (xE.eval ρ').1.1.2.2.2) →
      SOKw A (WD16 (by omega) qc) P'
        (lDFE (by omega) (.pair (fwdScAmbE C K Dh encPt encT decT lam (.fst (.fst xE))
          (.fst (.snd xE))) (.snd (.fst xE))))
        (fun _ st' => SatE (dfStepT ℓ Pt) (dfStepShpAmb ℓ q j (natCap (j + 1))) st' ∧
          RawSnapsWF st'.1.2.2.2) 0 :=
    fun xE hngX hxSat => (liftSessReE_pair_sessOK
      (fwdScAmbE_sessOK (A := A) (qc := qc) hw64 q j hncFit (P := _)
        (ng (.fst (.fst xE)) hngX fun ρ' hp' _ => ⟨(hxSat ρ' hp').1.1, (hxSat ρ' hp').2⟩)
        (ngT (.fst (.snd xE)) hngX))
      (ng (Q := fun _ ex => SatE (.list (fig8CtT (ℓ := ℓ) (Pt := Pt)))
          (listCap q j, honestFig8CtShp ℓ (natCap j)) ex)
        (.snd (.fst xE)) hngX fun ρ' hp' _ => (hxSat ρ' hp').1.2)).conseq
      (fun _ h => h) (fun _ _ _ ⟨⟨hsC, hwf⟩, hexS⟩ => ⟨⟨hsC, hexS⟩, hwf⟩) (by omega)
  have hrejPlain : ∀ B', SOKw A (WD16 (by omega) qc) P0
      (lDFC (by omega) (.ret (fwdRejOutE C K Dh encPt encT decT lam (.fst .v0))))
      (fun _ out => dfRecvPost q j out) B' :=
    fun B' => dfRejAmb (B := B') (.fst .v0) rfl fun ρ hp => by
      simp only [Expr.eval, eval_v0]; exact ⟨sat_dfStepShpAmb_of_dfStepShp hp.1, hp.2.1⟩
  have hrejAmb : SOKw A (WD16 (by omega) qc) P0
      (lDFC (by omega) (.ret (fwdRejOutE C K Dh encPt encT decT lam
        (.pair (fwdScAmbE C K Dh encPt encT decT lam (.fst (.fst .v0)) (.fst (.snd .v0)))
          (.snd (.fst .v0))))))
      (fun _ out => dfRecvPost q j out) Bcore :=
    (liftSessReE_pair_sessOK (ng (P := P0) (.some (.inl .unit))
        (Q := fun _ rr? => SatE (.opt (recvResultT (ℓ := ℓ) (Pt := Pt)))
          ((), (natCap (j + 1), (natCap (j + 1), (ℓ / 32 + 1, 8 * ℓ)))) rr?) rfl
        fun _ _ _ => by dsimp only [Expr.eval, Sat])
      (hstAmb (P' := P0) .v0 rfl fun ρ hp => by simp only [eval_v0]; exact ⟨hp.1, hp.2.1⟩)).conseq
      (B' := Bcore) (fun _ h => h)
      (fun _ _ _ ⟨hrr, hstS, hwf⟩ => ⟨hrr, sat_dfStepShp_succ_of_dfStepShpAmb hstS, hwf⟩)
      (Nat.zero_le Bcore)
  let PsomeT : Env (PtT (ℓ := ℓ) (Pt := Pt) :: [dfRecvNewInT ℓ Pt]) → Prop :=
    fun ρT => P0 (envTl ρT) ∧ True
  have hnextEp := nextEp_add1_poly_sessOK (q := q) (j := j) (A := A) (qc := qc) hw64 hncFit
    (P := PsomeT) (scBase (.fst (.fst .v1))) (.fst (.snd .v1)) rfl rfl fun ρT hpT => by
      simp only [scBase, Expr.eval, eval_v1]; exact hpT.1.1.1.1.1
  let isDelNewE : Expr aSessOps (PtT (ℓ := ℓ) (Pt := Pt) :: [dfRecvNewInT ℓ Pt]) .bool :=
    .fst (.snd (.snd (.snd .v1)))
  have hT768 : SOKw A (WD16 (by omega) qc) PsomeT (lDFE (by omega) (.some .v0))
      (fun _ T? => SatE (.opt PtT) (1, 768) T?) 0 :=
    ng (.some .v0) rfl fun ρT _ _ => by simp only [Expr.eval, eval_v0]; exact sat_pt768 (ℓ := ℓ) hPt _
  have hlctS : SOKw A (WD16 (by omega) qc) PsomeT
      (lDFE (by omega) (.snd (.snd (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v1))))))))))
      (fun ρT lct => lct.1 ≤ natCap (j + 1) ∧ lct.2.1.1.length ≤ (envHd (envTl ρT)).2.2.1.length) 0 :=
    ng _ rfl fun ρT hpT _ => by
      simp only [Expr.eval, eval_v1]
      exact ⟨hpT.1.2.2.2.2.2.2.2.1.trans h232Le, hpT.1.2.2.2.2.2.2.2.2.1⟩
  have hmkCPost : ∀ ρT t T? lct, PsomeT ρT → t ≤ natCap (j + 1) →
      SatE (.opt PtT) (1, 768) T? →
      (lct.1 ≤ natCap (j + 1) ∧ lct.2.1.1.length ≤ (envHd (envTl ρT)).2.2.1.length) →
      SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap (j + 1))) ((t, T?), lct) ∧
      (isDelNewE.eval ρT = true →
        SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1))) ((t, T?), lct)) :=
    fun ρT _ _ _ hpT ht hT ⟨hl1, hl2⟩ => by
      simp only [isDelNewE, Expr.eval, eval_v1]
      exact fig8Ct_wireAndHon_of_parts ht hT hl1 hl2 hpT.1.2.2.1 hpT.1.2.2.2.1
  have hstAmb1 := hstAmb (P' := PsomeT) .v1 rfl fun ρT hpT => by
    simp only [eval_v1]; exact ⟨hpT.1.1, hpT.1.2.1⟩
  have hevict := (fwdEvictC_sessOK hw64 hw192 hPt hℓ idA idB capTag A qc hSuite hcapTag qep q j W_cap
      Bkdec hq32 hj hqep hWio (P := PsomeT) hstAmb1 (ngT (.fst (.snd .v1)))
    (ng (.fst (.snd (.snd .v1))) rfl fun ρT hpT _ => by simp only [Expr.eval, eval_v1]; exact hpT.1.2.2.1)
    rfl (ngT (.fst (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v1)))))))))
    (ng (.fst (.fst (.snd (.snd (.snd (.snd .v1)))))) rfl fun ρT hpT _ => by
      simp only [Expr.eval, eval_v1]; exact hpT.1.2.2.2.2.1)
    ((liftSessReE_pair_sessOK (liftSessReE_pair_sessOK hnextEp hT768) hlctS).conseq
      (fun _ h => h) (fun ρT _ hpT ⟨⟨hep, hT⟩, hl⟩ => hmkCPost ρT _ _ _ hpT hep hT hl) (by omega))).conseq
    (B' := Bcore) (fun _ h => h) (fun _ _ _ h => h) (by dsimp only [Bcore]; linarith)
  have hhook := (fwdHookC_sessOK hw64 hw192 hPt hℓ idA idB capTag A qc hSuite hcapTag qep q j W_cap
      Bkdec hq32 hj hqep hWio hkdec (P := PsomeT) hstAmb1 (ngT (.fst (.snd .v1)))
    (ng (.fst (.snd (.snd .v1))) rfl fun ρT hpT _ => by
      simp only [isDelNewE, Expr.eval, eval_v1]; exact ⟨hpT.1.2.2.1, hpT.1.2.2.2.1⟩)
    rfl (ngT .none) (ngT (.fst (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v1)))))))))
    (ng (.fst (.fst (.snd (.snd (.snd (.snd .v1)))))) rfl fun ρT hpT _ => by
      simp only [Expr.eval, eval_v1]; exact hpT.1.2.2.2.2.1)
    (ng (.snd (.snd (.snd (.snd (.snd .v1))))) rfl fun ρT hpT _ => by
      simp only [Expr.eval, eval_v1]; exact hpT.1.2.2.2.2.2.2.2.2.2)
    (fwdMkCE_pred_sessOK (A := A) (qc := qc) hw64 hw192 (P := PsomeT)
      (ng (.snd (.snd (.snd (.snd (.snd .v1))))) rfl fun ρT hpT _ c hc => by
        simp only [Expr.eval, eval_v1] at hc; have hcSat := hpT.1.2.2.2.2.2.2.2.2.2 c hc
        exact ⟨wireFig8CtShp_mono hcSat hLhLe hncLe, fun _ => wireFig8CtShp_mono hcSat le_rfl hncLe⟩)
      hnextEp hT768 hlctS hmkCPost)).conseq
    (B' := Bcore) (fun _ h => h) (fun _ _ _ h => h) (by dsimp only [Bcore]; linarith)
  have hcaseT := (liftSessReC_caseOpt_sessOK (a := PtT (ℓ := ℓ) (Pt := Pt))
    (Qa := fun (_ : Env [dfRecvNewInT ℓ Pt]) (_ : Pt) => True) (Q := fun _ out => dfRecvPost q j out)
    (ng (P := P0) (.fst (.snd (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v0))))))))) rfl
      fun _ _ _ _ _ => trivial) hrejAmb
    ((liftSessReC_ite_sessOK (fwdEvictedE_sessOK (A := A) (qc := qc) hw64 q j hncj1 (P := PsomeT)
        (honestCE := .snd (.snd (.snd (.snd (.snd .v1))))) (sE := scBase (.fst (.fst .v1)))
        (qBE := .fst (.snd .v1)) rfl rfl rfl fun ρT hpT => by
          simp only [scBase, Expr.eval, eval_v1]; exact hpT.1.1.1.1.1)
      hevict hhook) <~ (Nat.zero_add _).le)) <~ (Nat.zero_add _).le
  exact (liftSessReC_ite_sessOK
    ((liftSessReE_and_sessOK (fwdEvictedE_sessOK (A := A) (qc := qc) hw64 q j hncj1 (P := P0)
        (honestCE := .snd (.snd (.snd (.snd (.snd .v0))))) (sE := scBase (.fst (.fst .v0)))
        (qBE := .fst (.snd .v0)) rfl rfl rfl fun ρ hp => by
          simp only [scBase, Expr.eval, eval_v0]; exact hp.1.1.1.1)
      ((saltEqCore_poly_sessOK (A := A) (qc := qc) hw64 hw192 (P := P0) (ngT _) (ngT _))
        <~T (by omega : _ ≤ 16000))) <~T (by omega : _ ≤ 16000))
    (hrejPlain (2 ^ 20 + Bcore))
    (liftSessReC_ite_sessOK
      ((isZeroPtOptAtomicE_poly_sessOK hw64 hw192 hPt hℓ A qc
        (dfQuerySuite_toPolyPrim hPt hSuite) (P := P0) (ngT _)) <~T (by omega : _ ≤ 2 ^ 20))
      (hrejPlain Bcore)
      ((liftSessReC_ite_sessOK
        ((liftSessReE_letE_sessOK (Qb := fun _ _ => True)
          (ngT (P := P0) (.pair (scBase (.fst (.fst .v0))) (.pair (.fst (.snd .v0))
            (.fst (.snd (.fst (.snd (.snd (.snd (.snd .v0))))))))))
          (rangeBadCore_poly_sessOK (A := A) (qc := qc) hw64
            (ssMir (.fst .v0)) (.fst (.snd .v0)) (.snd (.snd .v0)) rfl rfl rfl)) <~T (by omega))
        hrejAmb hcaseT) <~ (Nat.zero_add _).le))) <~ (by dsimp only [Bcore]; linarith)

private theorem dfStepHaltedC_recv_sessOK {n qep₀ qep q k Bparse Bkdec : ℕ}
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hk0 : 0 < k) (hkq : k ≤ q)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep₀ q n) n)
    (hCapRecv : capTag .dl ≤ 2 * n + 48 * ℓ + 2 ^ 25 + 2 ^ 16 ∧
      capTag .ij ≤ 2 * n + 48 * ℓ + 2 ^ 25 + 2 ^ 16 ∧
      capTag .df ≤ 2 * n + 48 * ℓ + 2 ^ 25 + 2 ^ 16)
    (hCryptoBnd : Bparse + Bkdec ≤ 1800 * L_inj ℓ n + 2 ^ 40 * (q + 2))
    (hRecvHook : SOKw A (WD16 (by omega) qc)
      (fun ρ : Env [dfRecvInT ℓ Pt] =>
        SatE (dfStepT ℓ Pt) (dfStepShp ℓ q (q - k)) (envHd ρ).1 ∧
        RawSnapsWF (envHd ρ).1.1.2.2.2 ∧ (envHd ρ).2.2.1.length ≤ L_inj ℓ n)
      (lDFC (by omega) (dfRecvHookC C K idA idB Dh encPt encT decT lam qep q))
      (fun _ out => dfRecvPost q (q - k) out)
      (q * (900 * ℓ + 2 ^ 31) + 4117 * L_inj ℓ n + 120000 * ℓ +
        dfChalMax w capTag + Bparse + Bkdec + 2 ^ 40 + 2 ^ 24))
    (inp : (SessG ℓ).Domain) :
    let Γ_recv : List (Ty sSig) :=
      [dfRecvArgTH ℓ Pt, .sum (dfRecvArgTH ℓ Pt) .bool, dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
    SOKw A (WD16 (by omega) qc)
      (fun ρ : Env Γ_recv =>
        DFReach ℓ q k (envHd (envTl (envTl ρ))) ∧ (envHd ρ).2.1.length ≤ L_inj ℓ n)
      (lDFC (by omega)
        (.bind (.ret (findRevHonestIdxE q (ssHonest (scBase (.fst (.fst (.var (.succ (.succ .zero)))))))
            (.fst (.var .zero)) (.fst (.snd (.var .zero)))))
          (.bind (.bind (.ret (.pair (.fst (.var (.succ (.succ (.succ .zero))))) (.var (.succ .zero))))
              (wkTop1CompH (dfRecvHookC C K idA idB Dh encPt encT decT lam qep q)))
            (.ret (.pair (smRRecvPackEH (.fst (.var .zero))) (.pair (.snd (.var .zero))
              (.ite (.snd (.snd (.var (.succ (.succ .zero)))))
                (kemOnDeliverPostAtomicE q (.fst (.var (.succ (.succ .zero)))) (.var (.succ .zero))
                  (.fst (.var .zero)) (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))
                (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))))))))
      (fun _ v => DFReach ℓ q (k - 1) v.2 ∧ smRTFitsTS ℓ Pt (outerSessTS ℓ) inp v.1)
      (outerSessXS ℓ n q) := by
  intro Γ_recv
  let j := q - k
  have hjEq : q - (k - 1) = j + 1 := by omega
  have hq1Fit : Fits w (q + 1) := fits64 hw64 (by omega)
  have hWio : Fits w (400 * L_inj ℓ n + 2 ^ 31) := fits_of_le_outerSessXS hw64 hℓ hW (by
    dsimp only [L_inj, L_honest, outerSessXS]; have := Nat.div_le_self n 9; linarith)
  let P0 : Env Γ_recv → Prop := fun ρ =>
    DFReach ℓ q k (envHd (envTl (envTl ρ))) ∧ (envHd ρ).2.1.length ≤ L_inj ℓ n
  let P1 : Env (.opt .nat :: Γ_recv) → Prop := fun ρ₁ => P0 (envTl ρ₁) ∧ True
  let P2 : Env (dfRecvOutT ℓ Pt :: .opt .nat :: Γ_recv) → Prop := fun ρ₂ =>
    P1 (envTl ρ₂) ∧
    SatE (.opt (recvResultT (ℓ := ℓ) (Pt := Pt)))
      ((), (natCap (j + 1), (natCap (j + 1), (ℓ / 32 + 1, 8 * ℓ)))) (envHd ρ₂).1 ∧
    (SatE (dfStepT ℓ Pt) (dfStepShp ℓ q (j + 1)) (envHd ρ₂).2 ∧ RawSnapsWF (envHd ρ₂).2.1.2.2.2)
  let Bfind := q * (150 * ℓ + 2 ^ 27) + 2 ^ 20
  let Bhook := q * (900 * ℓ + 2 ^ 31) + 4117 * L_inj ℓ n + 120000 * ℓ +
    dfChalMax w capTag + Bparse + Bkdec + 2 ^ 40 + 2 ^ 24
  have hCallHook : SOKw A (WD16 (by omega) qc) P1
      (lDFC (by omega) (.bind (.ret (.pair (.fst (.var (.succ (.succ (.succ .zero))))) (.var (.succ .zero))))
        (wkTop1CompH (dfRecvHookC C K idA idB Dh encPt encT decT lam qep q))))
      (fun _ out => dfRecvPost q j out) Bhook := by
    rw [liftSessReC_bind]
    exact (SessOK.bind
      (ng (P := P1) (Q := fun _ (x : (dfRecvInT ℓ Pt).denote) =>
          SatE (dfStepT ℓ Pt) (dfStepShp ℓ q j) x.1 ∧ RawSnapsWF x.1.1.2.2.2 ∧
          x.2.2.1.length ≤ L_inj ℓ n)
        (.pair (.fst (.var (.succ (.succ (.succ .zero))))) (.var (.succ .zero))) rfl
        fun ρ₁ hp₁ _ => by
          dsimp only [P1, P0, Γ_recv] at ρ₁ hp₁
          rcases ρ₁ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩
          exact ⟨hp₁.1.1.1.1, hp₁.1.1.2, hp₁.1.2⟩)
      (wkTop1CompH_sessOK (W := Fig8DFG Pt ℓ) (I := fig8SmIfaceDF ℓ Pt)
        (a := dfRecvInT ℓ Pt) (t := dfRecvOutT ℓ Pt)
        (c := dfRecvHookC C K idA idB Dh encPt encT decT lam qep q)
        (Qa := fun _ out => dfRecvPost q j out)
        (Pa := fun x => SatE (dfStepT ℓ Pt) (dfStepShp ℓ q j) x.1 ∧
          RawSnapsWF x.1.1.2.2.2 ∧ x.2.2.1.length ≤ L_inj ℓ n)
        (P := fun ρh : Env (dfRecvInT ℓ Pt :: .opt .nat :: Γ_recv) => P1 (envTl ρh) ∧
          SatE (dfStepT ℓ Pt) (dfStepShp ℓ q j) (envHd ρh).1 ∧
          RawSnapsWF (envHd ρh).1.1.2.2.2 ∧ (envHd ρh).2.2.1.length ≤ L_inj ℓ n)
        hRecvHook fun _ h => h.2)) <~ (Nat.zero_add _).le
  dsimp only [smRRecvPackEH]
  refine haltedRecvArm_poly_sessOK (n := n) (q := q) (k := k)
    (Bfind := Bfind) (Bhook := Bhook)
    (Bchal := dfChalMax w capTag) (Bcrypto := Bparse + Bkdec)
    hw64 hw192 hℓ hq32 hk0 hkq A qc inp (P := P0)
    (StFPost := fun sf =>
      SatE (dfStepT ℓ Pt) (dfStepShp ℓ q (j + 1)) sf ∧ RawSnapsWF sf.1.2.2.2)
    (StHPost := DFReach ℓ q (k - 1))
    (fun sf tr ⟨hsf, hwf⟩ htr =>
      ⟨by dsimp only [dfReachShp]; rw [hjEq]; exact ⟨hsf, htr⟩, hwf⟩)
    _ _ _
    (findRevHonestIdxE_df_sessOK hw64 hw192 hℓ q q j (L_inj ℓ n) hq1Fit (fits_w100 hWio)
      (A := A) (qc := qc) (P := P0)
      (honestE := ssHonest (scBase (.fst (.fst (.var (.succ (.succ .zero)))))))
      (qBE := .fst (.var .zero)) (wE := .fst (.snd (.var .zero))) rfl rfl rfl fun ρ ⟨hR, hwL⟩ => by
        dsimp only [Γ_recv] at ρ hR hwL
        rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact ⟨hR.1.1.1.1.2.2.2.2.1, hwL⟩)
    hCallHook
    ((liftSessReE_ite_sessOK
      (Q := fun _ tr' => SatE (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q (j + 1)) tr')
      (ngT (P := P2) (.snd (.snd (.var (.succ (.succ .zero))))))
      ((kemOnDeliverPostAtomicE_poly_sessOK hw64 hw192 hPt hℓ A qc
        (dfQuerySuite_toPolyPrim hPt hSuite) q q j hq1Fit (P := P2)
        (qBE := .fst (.var (.succ (.succ .zero)))) (jOptE := .var (.succ .zero))
        (rrOptE := .fst (.var .zero)) (trE := .snd (.var (.succ (.succ (.succ (.succ .zero))))))
        (ngT _) (ngT _) (ngT _) (ng _ rfl fun ρ₂ hp₂ _ => by
          dsimp only [P2, P1, P0, Γ_recv] at ρ₂ hp₂
          rcases ρ₂ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩
          exact hp₂.1.1.1.1.2)) <~ (by omega : _ ≤ 2 ^ 34))
      ((ng (P := P2) (.snd (.var (.succ (.succ (.succ (.succ .zero)))))) rfl fun ρ₂ hp₂ _ => by
        dsimp only [P2, P1, P0, Γ_recv] at ρ₂ hp₂
        rcases ρ₂ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨hst, _⟩⟩⟩⟩⟩
        exact sat_mono (aEnc ℓ Pt) (kemTrackT ℓ Pt) _ _ hst.2
          (dfReachShp_mono (ℓ := ℓ) (q := q) (Pt := Pt) (Nat.le_succ j)).2 hp₂.1.1.1.1.2)
        <~ (Nat.zero_le _))) <~ (Nat.zero_add _).le)
    le_rfl (by dsimp only [Bhook]; exact le_of_eq (by ring))
    (max_le (max_le (by dsimp only [dfTightChalWeight]; omega)
      (by dsimp only [dfTightChalWeight]; omega)) (by dsimp only [dfTightChalWeight]; omega))
    hCryptoBnd

end PrivDFRecv

/-! ## §4. Public `dfRecvHookC_sessOK`, `classifySmQEH_df_sessOK`, & `dfStepHaltedC_sessOK_succ` -/

private theorem df_branch_budget_le (q ℓ W ch bk k1 k2 d1 d2 : ℕ) :
    q * (150 * ℓ + d1) + (q * (450 * ℓ + d2) + W + 120000 * ℓ + ch + bk + k1 + k2) ≤
    q * (600 * ℓ + d2 + d1) + W + 120000 * ℓ + ch + bk + k1 + k2 := by
  have h : q * (150 * ℓ + d1) + q * (450 * ℓ + d2) = q * (600 * ℓ + d2 + d1) := by ring
  omega

private theorem df_recvHook_budget_le (q ℓ W ch bp bk k21 k22 k24 k40 d27 d28 d30 d31 : ℕ)
    (hc1 : d28 + (d30 + d27) ≤ d31) (hc2 : k21 + (80000 + k22) ≤ k24) :
    q * (300 * ℓ + d28) + 873 * W + k21 +
      (bp + (80000 + (q * (600 * ℓ + d30 + d27) + 3244 * W + 120000 * ℓ + ch + bk + k40 + k22))) ≤
    q * (900 * ℓ + d31) + 4117 * W + 120000 * ℓ + ch + bp + bk + k40 + k24 := by
  have hq : q * (300 * ℓ + d28) + q * (600 * ℓ + d30 + d27) ≤ q * (900 * ℓ + d31) := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left q (by omega)
  omega

/-- `SessOK` for `dfRecvHookC C K idA idB Dh encPt encT decT lam qep q` (`fwdRecvDispatchC`). -/
theorem dfRecvHookC_sessOK [Inhabited Pt]
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    (idA idB : IdentityKey) (capTag : SMTagDF → ℕ) (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (A : AnsPred (reSampI dfBaseI (dfReFn (by omega)))) (qc : QueryCode dfBaseI)
    (hSuite : DFQuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
    (qep q j W_cap Bparse Bkdec : ℕ) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hj : j < q)
    (hqep : Fits w (qep + 1)) (hLhLe : L_honest ℓ ≤ W_cap) (hWio : Fits w (400 * W_cap + 2 ^ 31))
    (hparse : ParseRecvDFSpec (hw0 := by omega) A qc idA idB W_cap Bparse)
    (hkdec : KnownSeedDFSpec (hw0 := by omega) A qc idA idB q (25001 * q + 25000) (2 ^ 32) q j Bkdec) :
    SOKw A (WD16 (by omega) qc)
      (fun ρ : Env [dfRecvInT ℓ Pt] =>
        SatE (dfStepT ℓ Pt) (dfStepShp ℓ q j) (envHd ρ).1 ∧
        RawSnapsWF (envHd ρ).1.1.2.2.2 ∧ (envHd ρ).2.2.1.length ≤ W_cap)
      (lDFC (by omega) (dfRecvHookC C K idA idB Dh encPt encT decT lam qep q))
      (fun _ out =>
        SatE (.opt (recvResultT (ℓ := ℓ) (Pt := Pt)))
          ((), (natCap (j + 1), (natCap (j + 1), (ℓ / 32 + 1, 8 * ℓ)))) out.1 ∧
        SatE (dfStepT ℓ Pt) (dfStepShp ℓ q (j + 1)) out.2 ∧ RawSnapsWF out.2.1.2.2.2)
      (q * (900 * ℓ + 2 ^ 31) + 4117 * W_cap + 120000 * ℓ +
        max (max (dfTightChalWeight w capTag .dl) (dfTightChalWeight w capTag .ij))
          (dfTightChalWeight w capTag .df) + Bparse + Bkdec + 2 ^ 40 + 2 ^ 24) := by
  have hw0 : 0 < w := by omega
  obtain ⟨hq1Fit, hnc3, _, _, _⟩ := fits_q_bounds hw64 hq32 hj
  have hqFit : Fits w q := fits_mono (Nat.le_succ q) hq1Fit
  have hncj3 : Fits w (natCap j + 3) :=
    fits_mono (Nat.add_le_add_right (natCap_mono (Nat.le_succ j)) 3) hnc3
  have hW100 := fits_w100 hWio
  let P0 : Env [dfRecvInT ℓ Pt] → Prop := fun ρ =>
    SatE (dfStepT ℓ Pt) (dfStepShp ℓ q j) (envHd ρ).1 ∧
    RawSnapsWF (envHd ρ).1.1.2.2.2 ∧ (envHd ρ).2.2.1.length ≤ W_cap
  let Bbr := q * (600 * ℓ + 2 ^ 30 + 2 ^ 27) + 3244 * W_cap + 120000 * ℓ +
    dfChalMax w capTag + Bkdec + 2 ^ 40 + 2 ^ 22
  dsimp only [dfRecvHookC, fwdRecvDispatchC]
  let w0E : Expr aSessOps [dfRecvInT ℓ Pt] (B 32) := .fst (.snd (.snd .v0))
  let isDel0E : Expr aSessOps [dfRecvInT ℓ Pt] .bool := .snd (.snd (.snd .v0))
  let PrefFalse : Env [dfRecvInT ℓ Pt] → Prop := fun ρ =>
    P0 ρ ∧ ((envHd ρ).2.2.2 = true → (envHd ρ).2.2.1.length ≤ L_honest ℓ)
  let parsedP : Env [dfRecvInT ℓ Pt] → (parseOutT ℓ Pt).denote → Prop := fun ρ parsed =>
    SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) parsed.1 ∧ parsed.2.1 ≤ 2 ^ 32 ∧
    SatE (.opt PtT) (1, 768) parsed.2.2.2.1 ∧ parsed.2.2.2.2.1 ≤ 2 ^ 32 ∧
    parsed.2.2.2.2.2.1.1.length ≤ (envHd ρ).2.2.1.length
  have hparseCall : SOKw A (WD16 hw0 qc) PrefFalse
      (lDFC hw0 (parseRecvAtomicC (fig8SmIfaceDF ℓ Pt) idA idB (2 ^ 32) (.fst (.snd .v0))
        (pGet (ssPq (scBase (.fst (.fst .v0)))) (.fst (.snd .v0))) w0E))
      (fun ρ y => ∀ parsed, y = some parsed → parsedP ρ parsed) Bparse :=
    (hparse (P := PrefFalse) (.fst (.snd .v0)) (pGet (ssPq (scBase (.fst (.fst .v0)))) (.fst (.snd .v0)))
      w0E rfl rfl rfl fun ρ ⟨hp, _⟩ => by
        rcases ρ with _ | ⟨⟨_, qB, _, _⟩, _⟩
        exact ⟨by cases qB <;> [exact hp.1.1.1.2.1.1; exact hp.1.1.1.2.1.2], hp.2.2⟩).conseq
      (fun _ h => h) (fun ρ _ _ h parsed hp => by rcases ρ with _ | ⟨_, _⟩; exact h parsed hp) le_rfl
  let PparsedOpt : Env (.opt (parseOutT ℓ Pt) :: [dfRecvInT ℓ Pt]) → Prop := fun ρ₁ =>
    PrefFalse (envTl ρ₁) ∧ (∀ parsed, envHd ρ₁ = some parsed → parsedP (envTl ρ₁) parsed)
  let PsomeP : Env (parseOutT ℓ Pt :: .opt (parseOutT ℓ Pt) :: [dfRecvInT ℓ Pt]) → Prop := fun ρ₂ =>
    PparsedOpt (envTl ρ₂) ∧ parsedP (envTl (envTl ρ₂)) (envHd ρ₂)
  have mkBranchArg : ∀ {Δ} {tailT : Ty sSig} {P' : Env Δ → Prop}
      (vIn : Expr aSessOps Δ (dfRecvInT ℓ Pt)) (vPar : Expr aSessOps Δ (parseOutT ℓ Pt))
      (tailE : Expr aSessOps Δ tailT)
      (getHc : tailT.denote → Option (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote),
      noGrowE vIn = true → noGrowE vPar = true →
      (∀ ρ, P' ρ →
        (SatE (dfStepT ℓ Pt) (dfStepShp ℓ q j) (vIn.eval ρ).1 ∧ RawSnapsWF (vIn.eval ρ).1.1.2.2.2) ∧
        (vIn.eval ρ).2.2.1.length ≤ W_cap ∧
        ((vIn.eval ρ).2.2.2 = true → (vIn.eval ρ).2.2.1.length ≤ L_honest ℓ) ∧
        SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) (vPar.eval ρ).1 ∧
        (vPar.eval ρ).2.1 ≤ 2 ^ 32 ∧ SatE (.opt PtT) (1, 768) (vPar.eval ρ).2.2.2.1 ∧
        (vPar.eval ρ).2.2.2.2.1 ≤ 2 ^ 32 ∧
        (vPar.eval ρ).2.2.2.2.2.1.1.length ≤ (vIn.eval ρ).2.2.1.length) →
      SOKw A (WD16 hw0 qc) P' (lDFE hw0 tailE)
        (fun _ tl => ∀ c, getHc tl = some c →
          SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) c)
        (q * (150 * ℓ + 2 ^ 27)) →
      SOKw A (WD16 hw0 qc) P'
        (lDFE hw0 (.pair (.fst vIn) (.pair (.fst (.snd vIn))
          (.pair (.fst (.snd (.snd vIn))) (.pair (.snd (.snd (.snd vIn)))
            (.pair vPar tailE))))))
        (fun _ x => dfBranchCore q j W_cap x.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 (getHc x.2.2.2.2.2))
        (q * (150 * ℓ + 2 ^ 27)) := fun vIn vPar tailE getHc hngI hngP hP' htl =>
    (liftSessReE_pair_sessOK
      (ng (Q := fun _ (s : (dfStepT ℓ Pt).denote) =>
          SatE (dfStepT ℓ Pt) (dfStepShp ℓ q j) s ∧ RawSnapsWF s.1.2.2.2)
        (.fst vIn) hngI fun ρ hp _ => (hP' ρ hp).1)
      (liftSessReE_pair_sessOK (ngT (.fst (.snd vIn)) hngI)
        (liftSessReE_pair_sessOK
          (ng (Q := fun ρ (wv : Bytes) => wv.length ≤ W_cap ∧
              ((vIn.eval ρ).2.2.2 = true → wv.length ≤ L_honest ℓ) ∧ wv = (vIn.eval ρ).2.2.1)
            (.fst (.snd (.snd vIn))) hngI fun ρ hp _ =>
              ⟨(hP' ρ hp).2.1, (hP' ρ hp).2.2.1, rfl⟩)
          (liftSessReE_pair_sessOK
            (ng (Q := fun ρ d => d = (vIn.eval ρ).2.2.2) (.snd (.snd (.snd vIn))) hngI
              fun _ _ _ => rfl)
            (liftSessReE_pair_sessOK
              (ng (Q := fun ρ (par : (parseOutT ℓ Pt).denote) =>
                  SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) par.1 ∧ par.2.1 ≤ 2 ^ 32 ∧
                  SatE (.opt PtT) (1, 768) par.2.2.2.1 ∧ par.2.2.2.2.1 ≤ 2 ^ 32 ∧
                  par.2.2.2.2.2.1.1.length ≤ (vIn.eval ρ).2.2.1.length)
                vPar hngP fun ρ hp _ => (hP' ρ hp).2.2.2)
              htl))))).conseq (fun _ h => h) (fun _ _ _ h => by
        rcases h with ⟨⟨hstS, hwf⟩, _, ⟨hwL, hdHon, hwEq⟩, hdEq, hpar, hhc⟩
        exact ⟨hstS, hwf, hwL, fun hd => hdHon (hdEq.symm.trans hd),
          hpar.1, hpar.2.1, hpar.2.2.1, hpar.2.2.2.1, by rw [hwEq]; exact hpar.2.2.2.2, hhc⟩)
      (by repeat rw [Nat.zero_add])
  have hnewBranch : SOKw A (WD16 hw0 qc) PsomeP (lDFC hw0 (.bind (.ret (t := dfRecvNewInT ℓ Pt)
        (.pair (.fst .v2) (.pair (.fst (.snd .v2)) (.pair (.fst (.snd (.snd .v2)))
          (.pair (.snd (.snd (.snd .v2))) (.pair .v0 (fwdHonestCE C K Dh encPt encT decT lam q
            (scBase (.fst (.fst .v2))) (.fst (.snd .v2)) (.fst (.snd (.snd .v2))))))))))
      (renComp singletonWk (fwdRecvNewC C K idA idB Dh encPt encT decT lam qep q))))
      (fun _ out => dfRecvPost q j out) Bbr := by
    rw [liftSessReC_bind]
    have hnewArg := mkBranchArg (P' := PsomeP) .v2 .v0
      (fwdHonestCE C K Dh encPt encT decT lam q (scBase (.fst (.fst .v2))) (.fst (.snd .v2))
        (.fst (.snd (.snd .v2)))) (fun x => x) rfl rfl
      (fun ρ₂ hp₂ => by
        simp only [eval_v0, eval_v2]
        exact ⟨⟨hp₂.1.1.1.1, hp₂.1.1.1.2.1⟩, hp₂.1.1.1.2.2, hp₂.1.1.2, hp₂.2⟩)
      ((fwdHonestCE_df_sessOK (A := A) (qc := qc) hw64 hw192 hℓ q q j W_cap hqFit hW100 (P := PsomeP)
        (ng (scBase (.fst (.fst .v2))) rfl fun ρ₂ hp₂ _ => by
          simp only [scBase, Expr.eval, eval_v2]; exact hp₂.1.1.1.1.1.1)
        (ngT (.fst (.snd .v2))) (ng (.fst (.snd (.snd .v2))) rfl fun ρ₂ hp₂ _ => by
          simp only [Expr.eval, eval_v2]; exact hp₂.1.1.1.2.2)) <~
        (by simp only [Nat.zero_add]; exact le_rfl))
    exact (SessOK.bind hnewArg (singletonWk_renComp_sessOK
      (Pa := fun x : (dfRecvNewInT ℓ Pt).denote =>
        dfBranchCore q j W_cap x.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
      (Qa := fun _ out => dfRecvPost q j out)
      (P := fun ρn : Env (dfRecvNewInT ℓ Pt :: parseOutT ℓ Pt :: .opt (parseOutT ℓ Pt) ::
          [dfRecvInT ℓ Pt]) =>
        PsomeP (envTl ρn) ∧
        dfBranchCore q j W_cap (envHd ρn).1 (envHd ρn).2.2.1 (envHd ρn).2.2.2.1
          (envHd ρn).2.2.2.2.1 (envHd ρn).2.2.2.2.2)
      (fwdRecvNewC_sessOK hw64 hw192 hPt hℓ idA idB capTag A qc hSuite hcapTag
        qep q j W_cap Bkdec hq32 hj hqep hLhLe hWio hkdec)
      fun _ h => h.2)).conseq (B' := Bbr) (fun _ h => h) (fun _ _ _ h => h)
        (df_branch_budget_le q ℓ (3244 * W_cap) (dfChalMax w capTag) Bkdec (2 ^ 40) (2 ^ 22)
          (2 ^ 27) (2 ^ 30))
  let Psame0 : Env (.nat :: parseOutT ℓ Pt :: .opt (parseOutT ℓ Pt) :: [dfRecvInT ℓ Pt]) → Prop :=
    fun ρ₃ => PsomeP (envTl ρ₃) ∧ True
  have hsameBranch : SOKw A (WD16 hw0 qc) Psame0 (lDFC hw0 (.bind (.ret (t := dfRecvSameInT ℓ Pt)
        (.pair (.fst .v3) (.pair (.fst (.snd .v3)) (.pair (.fst (.snd (.snd .v3)))
          (.pair (.snd (.snd (.snd .v3))) (.pair .v1 (.pair (fwdHonestCE C K Dh encPt encT decT lam q
            (scBase (.fst (.fst .v3))) (.fst (.snd .v3)) (.fst (.snd (.snd .v3)))) .v0)))))))
      (renComp singletonWk (fwdRecvSameC C K idA idB Dh encPt encT decT lam qep q))))
      (fun _ out => dfRecvPost q j out) Bbr := by
    rw [liftSessReC_bind]
    have hsameArg := mkBranchArg (P' := Psame0) .v3 .v1
      (.pair (fwdHonestCE C K Dh encPt encT decT lam q (scBase (.fst (.fst .v3)))
        (.fst (.snd .v3)) (.fst (.snd (.snd .v3)))) .v0) Prod.fst rfl rfl
      (fun ρ₃ hp₃ => by
        simp only [eval_v1, eval_v3]
        exact ⟨⟨hp₃.1.1.1.1.1, hp₃.1.1.1.1.2.1⟩, hp₃.1.1.1.1.2.2, hp₃.1.1.1.2, hp₃.1.2⟩)
      ((liftSessReE_pair_sessOK
        (fwdHonestCE_df_sessOK (A := A) (qc := qc) hw64 hw192 hℓ q q j W_cap hqFit hW100 (P := Psame0)
          (ng (scBase (.fst (.fst .v3))) rfl fun ρ₃ hp₃ _ => by
            simp only [scBase, Expr.eval, eval_v3]; exact hp₃.1.1.1.1.1.1.1)
          (ngT (.fst (.snd .v3))) (ng (.fst (.snd (.snd .v3))) rfl fun ρ₃ hp₃ _ => by
            simp only [Expr.eval, eval_v3]; exact hp₃.1.1.1.1.2.2))
        (ngT .v0)).conseq (fun _ h => h) (fun _ _ _ h => h.1)
          (by repeat rw [Nat.zero_add]; exact (Nat.add_zero _).le))
    exact (SessOK.bind hsameArg (singletonWk_renComp_sessOK
      (Pa := fun x : (dfRecvSameInT ℓ Pt).denote =>
        dfBranchCore q j W_cap x.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1)
      (Qa := fun _ out => dfRecvPost q j out)
      (P := fun ρs : Env (dfRecvSameInT ℓ Pt :: .nat :: parseOutT ℓ Pt :: .opt (parseOutT ℓ Pt) ::
          [dfRecvInT ℓ Pt]) =>
        Psame0 (envTl ρs) ∧
        dfBranchCore q j W_cap (envHd ρs).1 (envHd ρs).2.2.1 (envHd ρs).2.2.2.1
          (envHd ρs).2.2.2.2.1 (envHd ρs).2.2.2.2.2.1)
      (fwdRecvSameC_sessOK hw64 hw192 hPt hℓ idA idB capTag A qc hSuite hcapTag
        qep q j W_cap Bkdec hq32 hj hqep hLhLe hWio hkdec)
      fun _ h => h.2)).conseq (B' := Bbr) (fun _ h => h) (fun _ _ _ h => h)
        (df_branch_budget_le q ℓ (3244 * W_cap) (dfChalMax w capTag) Bkdec (2 ^ 40) (2 ^ 22)
          (2 ^ 27) (2 ^ 30))
  have hrefElse : SOKw A (WD16 hw0 qc)
      (fun ρ => P0 ρ ∧ (false = false → isDel0E.eval ρ = true → (w0E.eval ρ).length ≤ L_honest ℓ))
      (lDFC hw0 (.bind (parseRecvAtomicC (fig8SmIfaceDF ℓ Pt) idA idB (2 ^ 32) (.fst (.snd .v0))
          (pGet (ssPq (scBase (.fst (.fst .v0)))) (.fst (.snd .v0))) w0E)
        (.caseOpt .v0 (.ret (fwdRejOutE C K Dh encPt encT decT lam (.fst .v1)))
          (.caseOpt (findChainIdxE (pGet (ssChains (scBase (.fst (.fst .v2)))) (.fst (.snd .v2)))
              (.fst (.snd (.snd .v0))))
            (.bind (.ret (t := dfRecvNewInT ℓ Pt) (.pair (.fst .v2) (.pair (.fst (.snd .v2))
                (.pair (.fst (.snd (.snd .v2))) (.pair (.snd (.snd (.snd .v2))) (.pair .v0
                  (fwdHonestCE C K Dh encPt encT decT lam q (scBase (.fst (.fst .v2)))
                    (.fst (.snd .v2)) (.fst (.snd (.snd .v2))))))))))
              (renComp singletonWk (fwdRecvNewC C K idA idB Dh encPt encT decT lam qep q)))
            (.bind (.ret (t := dfRecvSameInT ℓ Pt) (.pair (.fst .v3) (.pair (.fst (.snd .v3))
                (.pair (.fst (.snd (.snd .v3))) (.pair (.snd (.snd (.snd .v3))) (.pair .v1 (.pair
                  (fwdHonestCE C K Dh encPt encT decT lam q (scBase (.fst (.fst .v3)))
                    (.fst (.snd .v3)) (.fst (.snd (.snd .v3)))) .v0)))))))
              (renComp singletonWk (fwdRecvSameC C K idA idB Dh encPt encT decT lam qep q)))))))
      (fun _ out => dfRecvPost q j out) (Bparse + (80000 + Bbr)) := by
    rw [liftSessReC_bind]
    have hcaseP := (liftSessReC_caseOpt_sessOK (Qa := fun ρ₁ parsed => parsedP (envTl ρ₁) parsed)
      (Q := fun _ out => dfRecvPost q j out)
      (ng (P := PparsedOpt) .v0 rfl fun ρ₁ hp₁ _ parsed hp => by
        simp only [eval_v0] at hp; exact hp₁.2 parsed hp)
      (dfRejAmb (.fst .v1) rfl fun ρ₁ hp₁ => by
        simp only [Expr.eval, eval_v1]; exact ⟨sat_dfStepShpAmb_of_dfStepShp hp₁.1.1.1, hp₁.1.1.2.1⟩)
      (liftSessReC_caseOpt_sessOK (a := .nat) (Qa := fun _ (_ : ℕ) => True)
        (Q := fun _ out => dfRecvPost q j out)
        ((findChainIdxE_sessOK (I := fig8SmIfaceDF ℓ Pt) (A := A) (qc := qc) hw64 hw192 (P := PsomeP)
          (csE := pGet (ssChains (scBase (.fst (.fst .v2)))) (.fst (.snd .v2)))
          (rkE := .fst (.snd (.snd .v0))) (ngT _) (ngT _)).conseq
          (Q' := fun _ opt => ∀ ci : ℕ, opt = some ci → True)
          (B' := 80000) (fun _ h => h) (fun _ _ _ _ _ _ => trivial) (by omega))
        hnewBranch hsameBranch)) <~ (Nat.zero_add _).le
    exact (SessOK.bind hparseCall hcaseP).conseq
      (fun ρ ⟨hp, himp⟩ => by simp only [isDel0E, w0E, Expr.eval, eval_v0] at himp; exact ⟨hp, himp trivial⟩)
      (fun _ _ _ h => h) le_rfl
  have href : SOKw A (WD16 hw0 qc) P0 (lDFE hw0 (fwdRefuseE C K Dh encPt encT decT lam q
        (scBase (.fst (.fst .v0))) (.fst (.snd .v0)) w0E isDel0E))
      (fun ρ b => b = false → isDel0E.eval ρ = true → (w0E.eval ρ).length ≤ L_honest ℓ)
      (q * (300 * ℓ + 2 ^ 28) + 873 * W_cap + 2 ^ 21) := by
    dsimp only [fwdRefuseE]
    exact (recvRefuseCore_poly_sessOK false hw64 hw192 hPt hℓ A qc
      (dfQuerySuite_toPolyPrim hPt hSuite) q q j W_cap hqFit hncj3 hW100
      (scBase (.fst (.fst .v0))) (.fst (.snd .v0)) w0E isDel0E id
      (fun _ h => h) rfl rfl rfl rfl
      (fun ρ hp => by simp only [id, scBase, w0E, Expr.eval, eval_v0]; exact ⟨hp.1.1.1.1, hp.2.2⟩)
      (fun x ρ hx => by dsimp only [id, Expr.eval, Expr.v0, Env.get_cons_zero]; exact hx)
      (fun _ x ρ hx => by
        dsimp only [id, Expr.eval, Expr.v1, Env.get_cons_zero, Env.get_cons_succ]; exact hx)).conseq
      (B' := q * (300 * ℓ + 2 ^ 28) + 873 * W_cap + 2 ^ 21) (fun _ h => h) (fun _ _ _ h => h)
      (by simp only [Bool.false_eq_true, ↓reduceIte]; exact le_rfl)
  exact (liftSessReC_ite_rel_sessOK href
    ((ng (P := fun ρ => P0 ρ ∧ (true = false → isDel0E.eval ρ = true → (w0E.eval ρ).length ≤ L_honest ℓ))
      (fwdNoneOutE C K Dh encPt encT decT lam (.fst .v0)) rfl fun ρ ⟨hp, _⟩ _ => by
        simp only [fwdNoneOutE, Expr.eval, eval_v0]
        exact ⟨trivial, sat_dfStepShp_succ_of_dfStepShpAmb (sat_dfStepShpAmb_of_dfStepShp hp.1),
          hp.2.1⟩) <~ (Nat.zero_le _))
    hrefElse) <~ (df_recvHook_budget_le q ℓ W_cap (dfChalMax w capTag) Bparse Bkdec
      (2 ^ 21) (2 ^ 22) (2 ^ 24) (2 ^ 40) (2 ^ 27) (2 ^ 28) (2 ^ 30) (2 ^ 31)
      (by norm_num) (by norm_num))

/-- `SessOK` for `classifySmQEH (.var (.succ .zero))` on `Env [dfHaltedT ℓ Pt, smQT ℓ Pt]`. -/
theorem classifySmQEH_df_sessOK {n : ℕ} (hw0 : 0 < w)
    {A : AnsPred (reSampI dfBaseI (dfReFn hw0))} {qc : QueryCode dfBaseI}
    {P : Env [dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)] → Prop}
    (inp : (SessG ℓ).Domain) (hqIn : Q_sess ℓ n inp)
    (hqEq : ∀ ρ, P ρ → envHd (envTl ρ) = (e2eSessionCodec ℓ Pt).qenc inp) :
    SOKw A (WD16 hw0 qc) P (lDFE hw0 (classifySmQEH (.var (.succ .zero))))
      (fun _ cls =>
        (∀ sarg, cls = .inl sarg → True) ∧
        (∀ rhs, cls = .inr rhs →
          (∀ rarg : (dfRecvArgTH ℓ Pt).denote, rhs = .inl rarg → rarg.2.1.length ≤ L_inj ℓ n) ∧
          (∀ b : Bool, rhs = .inr b → True))) 0 :=
  noGrow_sessOK (classifySmQEH (.var (.succ .zero))) rfl fun ρ hp _ => by
    refine ⟨fun _ _ => trivial, fun rhs hrhs => ⟨fun rarg hrarg => ?_, fun _ _ => trivial⟩⟩
    have hq := hqEq ρ hp; rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩
    dsimp only [envHd, envTl, e2eSessionCodec] at hq; subst hq; dsimp only [Q_sess] at hqIn
    rcases inp with ((((⟨_, _, _⟩ | ⟨_, _, _, _⟩) | ⟨p, c⟩) | ⟨p, c⟩) | _)
    · cases hrhs
    · cases hrhs
    · cases hrhs; cases hrarg
      have henc : (false :: false :: true :: (BitCodec.encode p ++ BitCodec.encode c)).length ≤ n := hqIn
      have hcLen : (BitCodec.encode c).length = 9 * c.length + 1 := aEnc_bytes_length ℓ Pt 32 c
      simp only [List.length_cons, List.length_append] at henc
      dsimp only [Expr.eval, Env.get_cons_zero]
      exact ((Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)).trans (Nat.le_add_right _ _)
    · cases hrhs; cases hrarg
      have henc : (false :: true :: (BitCodec.encode p ++ BitCodec.encode c)).length ≤ n := hqIn
      have hcLen : (BitCodec.encode c).length = 9 * c.length + 1 := aEnc_bytes_length ℓ Pt 32 c
      simp only [List.length_cons, List.length_append] at henc
      dsimp only [Expr.eval, Env.get_cons_zero]
      exact ((Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)).trans (Nat.le_add_right _ _)
    · cases hrhs; cases hrarg

/-- Master `k < q` (`k + 1 → k`) per-step `SessOK` certificate for `dfStepHaltedC`. -/
theorem dfStepHaltedC_sessOK_succ [Inhabited Pt] {n qep₀ qep q k Bparse Bkdec : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hk : k < q)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep₀ q n) n) (hqep : Fits w (qep + 1))
    (idA idB : IdentityKey) (capTag : SMTagDF → ℕ) (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (hCapSend : capTag .tr ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16 ∧ capTag .ch ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16)
    (hCapRecv : capTag .dl ≤ 2 * n + 48 * ℓ + 2 ^ 25 + 2 ^ 16 ∧
      capTag .ij ≤ 2 * n + 48 * ℓ + 2 ^ 25 + 2 ^ 16 ∧
      capTag .df ≤ 2 * n + 48 * ℓ + 2 ^ 25 + 2 ^ 16)
    (hCapCr : capTag .cr ≤ 2 ^ 28 * (q + 2))
    (A : AnsPred (reSampI dfBaseI (dfReFn (by omega)))) (qc : QueryCode dfBaseI)
    (hSuite : DFQuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
    (hMkPub : WireSnapMkPubDFSessOK C K Dh encPt encT decT lam w (by omega) A qc)
    (hparse : ParseRecvDFSpec (hw0 := by omega) A qc idA idB (L_inj ℓ n) Bparse)
    (hkdec : KnownSeedDFSpec (hw0 := by omega) A qc idA idB q (25001 * q + 25000) (2 ^ 32)
      q (q - (k + 1)) Bkdec)
    (hCryptoBnd : Bparse + Bkdec ≤ 1800 * L_inj ℓ n + 2 ^ 40 * (q + 2))
    (inp : (SessG ℓ).Domain) (hqIn : Q_sess ℓ n inp) :
    SOKw A (WD16 (by omega) qc)
      (fun ρ : Env [dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)] =>
        DFReach ℓ q (k + 1) (envHd ρ) ∧ envHd (envTl ρ) = (e2eSessionCodec ℓ Pt).qenc inp)
      (lDFC (by omega) (dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam qep q))
      (fun _ v => DFReach ℓ q k v.2 ∧ smRTFitsTS ℓ Pt (outerSessTS ℓ) inp v.1)
      (outerSessXS ℓ n q) := by
  have hw0 : 0 < w := by omega
  have hWio : Fits w (400 * L_inj ℓ n + 2 ^ 31) := fits_of_le_outerSessXS hw64 hℓ hW (by
    dsimp only [L_inj, L_honest, outerSessXS]; have := Nat.div_le_self n 9; linarith)
  let Ptop : Env [dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)] → Prop := fun ρ =>
    DFReach ℓ q (k + 1) (envHd ρ) ∧ envHd (envTl ρ) = (e2eSessionCodec ℓ Pt).qenc inp
  let Qout : (Ty.prod (smRT (ℓ := ℓ) (Pt := Pt) (GhostStT (ℓ := ℓ) (Pt := Pt)))
      (dfHaltedT ℓ Pt)).denote → Prop :=
    fun v => DFReach ℓ q k v.2 ∧ smRTFitsTS ℓ Pt (outerSessTS ℓ) inp v.1
  dsimp only [dfStepHaltedC]
  let Prhs : Env [.sum (dfRecvArgTH ℓ Pt) .bool, dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)] → Prop :=
    fun ρ₁ => Ptop (envTl ρ₁) ∧
      ((∀ rarg : (dfRecvArgTH ℓ Pt).denote, envHd ρ₁ = .inl rarg → rarg.2.1.length ≤ L_inj ℓ n) ∧
        (∀ b : Bool, envHd ρ₁ = .inr b → True))
  have hRecvHook := dfRecvHookC_sessOK hw64 hw192 hPt hℓ idA idB capTag hcapTag A qc hSuite
    qep q (q - (k + 1)) (L_inj ℓ n) Bparse Bkdec hq32 (by omega) hqep
    (Nat.le_add_left _ _) hWio hparse hkdec
  have hrhs := (liftSessReC_caseSum_qFree_sessOK (a := dfRecvArgTH ℓ Pt) (b := .bool)
    (Qa := fun _ (rarg : (dfRecvArgTH ℓ Pt).denote) => rarg.2.1.length ≤ L_inj ℓ n)
    (Qb := fun _ (_ : Bool) => True) (Q := fun _ v => Qout v) rfl
    (ng (P := Prhs) (.var .zero) rfl fun ρ₁ hp₁ _ => by rcases ρ₁ with _ | ⟨_, _⟩; exact hp₁.2)
    ((dfStepHaltedC_recv_sessOK (k := k + 1) hw64 hw192 hPt hℓ idA idB capTag A qc hSuite hq32
      (Nat.succ_pos k) (Nat.succ_le_of_lt hk) hW hCapRecv hCryptoBnd hRecvHook inp).conseq
      (P' := fun ρ₂ : Env [dfRecvArgTH ℓ Pt, .sum (dfRecvArgTH ℓ Pt) .bool,
          dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)] =>
        Prhs (envTl ρ₂) ∧ (envHd ρ₂).2.1.length ≤ L_inj ℓ n)
      (fun ρ₂ hp₂ => by rcases ρ₂ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact ⟨hp₂.1.1.1, hp₂.2⟩)
      (fun _ _ _ h => h) le_rfl)
    ((dfStepHaltedC_corr_sessOK (k := k + 1) hw64 hw192 hPt hℓ hq32 (Nat.succ_pos k)
      (Nat.succ_le_of_lt hk) idA idB qep capTag hcapTag hCapCr A qc hSuite inp).conseq
      (P' := fun ρ₂ : Env [.bool, .sum (dfRecvArgTH ℓ Pt) .bool,
          dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)] => Prhs (envTl ρ₂) ∧ True)
      (B' := outerSessXS ℓ n q)
      (fun ρ₂ hp₂ => by rcases ρ₂ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact hp₂.1.1.1)
      (fun _ _ _ h => h) (by dsimp only [outerSessXS]; linarith))) <~ (Nat.zero_add _).le
  exact (liftSessReC_caseSum_qFree_sessOK (a := dfSendArgTH ℓ Pt)
    (b := .sum (dfRecvArgTH ℓ Pt) .bool)
    (Qa := fun _ (_ : (dfSendArgTH ℓ Pt).denote) => True)
    (Qb := fun _ rhs =>
      (∀ rarg : (dfRecvArgTH ℓ Pt).denote, rhs = .inl rarg → rarg.2.1.length ≤ L_inj ℓ n) ∧
      (∀ b : Bool, rhs = .inr b → True)) (Q := fun _ v => Qout v) rfl
    (classifySmQEH_df_sessOK (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (A := A) (qc := qc) hw0 inp hqIn (P := Ptop) fun _ h => h.2)
    ((dfStepHaltedC_send_sessOK (k := k + 1) hw64 hw192 hPt hℓ hq32 (Nat.succ_pos k)
      (Nat.succ_le_of_lt hk) (fits_mono (Nat.le_succ qep) hqep) idA idB capTag hcapTag hCapSend
      A qc hSuite hMkPub inp).conseq
      (P' := fun ρ₁ : Env [dfSendArgTH ℓ Pt, dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)] =>
        Ptop (envTl ρ₁) ∧ True) (B' := outerSessXS ℓ n q)
      (fun ρ₁ hp₁ => by rcases ρ₁ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hp₁.1.1)
      (fun _ _ _ h => h) (by dsimp only [outerSessXS]; linarith))
    hrhs) <~ (Nat.zero_add _).le

end DFRecvVars

end Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKRecv

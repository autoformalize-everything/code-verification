/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SessionCostedFig8.DFProgBucketBounds -- proof-setup: allow-public-import exported bucket defs
public import Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters -- proof-setup: allow-public-import exported adapters
public import Computational.Proofs.WordRAM.Session.OuterDFCkaQueryCerts -- proof-setup: allow-public-import exported ckaSrcSig
public import Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK -- proof-setup: allow-public-import exported GsOK
public import Computational.Proofs.WordRAM.Session.OuterDFEngineRecvSOK -- proof-setup: allow-public-import RecvHooksSOK and RecvOpSOK
public import Computational.Proofs.WordRAM.Session.OuterDFEngineSendSOK -- proof-setup: allow-public-import SendHooksSOK
public import Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap -- proof-setup: allow-public-import prngChalAnsA_opCap and sessOpByteCap
public import Computational.Proofs.WordRAM.Session.OuterDFPrngOpsRecv -- proof-setup: allow-public-import exported op certs
public import Computational.Proofs.WordRAM.Session.OuterDFRegimeShiftedPkg -- proof-setup: allow-public-import shared vrSkippedSum and wire bounds
import Computational.Proofs.WordRAM.Session.OuterDFCkaUBucket

/-!
# `PRNG` Hook, `init`, `finish`, and `ConfigEC` `SessOK` Certificates (`OuterDFPrngHooksSOK`)

**Not trusted.** Shared `SessOK` certificate layer for **`#55` (`SESS-ODF-5`, `B_prng`)** and
**`#58` (`SESS-ODF-8`, `B_prng_u`)**, factored via `PrngBaseCerts` / `PrngOpCerts`, shared hook
combinators, and `OuterDFCkaQueryCerts.dfSimPkg_clamped_of_kitTriple`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKAOp CKASamp DHFun ckaHdrTy ckaPsTy)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.PRFPRNG (prngIface)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.SM (admissibleLastLeakGuesses isSomeE leN maxN orE partyEnc)
open CryptoGames.SM.Engine (cAuthOKE cGsInitE cGsTy cRecTy esH esMk mkPartiesE optNatLit
  realPartyE vpId vpMk vpRoot vpTcur vpTcurNat vpVR vpVS vpΓ)
open CryptoGames.SM.Construction (Mode abortedPartiesE bucketParPaperAuthCfgEC fsTableEntryTy
  healEpoch hooksPRNGBucketSplitPaperC hooksPRNGC initPRNGBucketHybridEStateC initPRNGEStateC
  isHonestHdrPRNGBucketE lookupPRNGBucketFC postLeakBucketE prngBucketHsCache prngBucketHsCorrRoot
  prngBucketHsEmptyE prngBucketHsFTbl prngBucketHsLc prngBucketHsSetCache prngBucketHsSetCorrRoot
  prngBucketHsSetFTblAt prngBucketHsSetLc prngBucketHsTy prngBucketEsTy prngBucketRedEsTy
  prngBucketRevealC prngBucketRevealForgedHdrC prngBucketRevealSplitC prngBucketStartRecvC
  prngBucketStartRecvMainC prngBucketStartRecvSplitC prngBucketStartSendC prngEsTy prngHsTy
  prngProcessCorrC prngRevealC prngStartRecvC prngStartSendC prngVpTy
  redPRNGAuthDFPaperBucketSplitProg redPRNGAuthDFPaperBucketSplitProgGen
  redPRNGAuthDFShiftedPaperGenProg resolveCorrRootE rootPRNGBucketHybridC rootPRNGC tableLookupE)
open CryptoVerification.E2E (Bytes idsOf v1SessionRedsHaltedClamped v1SessionRedsHaltedRaw_eq
  v1SessionRedsPaper)
open CryptoVerification.E2E.RAM (Fig8DFG PrngG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits RAMMacros RAMWordWindow)
open ReductionDsl (AtomicBaseUnif Comp Env Expr IdKey Iface PRNGTag Sig Ty UniformSamplerTag Var
  atomicSessionOps atomicSig ckaStT fig8SmCodecDF fsRecvStT fsSendStT lctT lpubT prngTargetIface)

namespace Computational.Proofs.WordRAM.Session.OuterDFPrngHooksSOK

open Computational.Proofs.ReductionDsl.CostAlg.Work (ExprOps)
open Computational.Proofs.ReductionDsl.MacroLift (auxVar guardRed_pos mapCtx mapTy mapVarAux)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (compilePureAuxComp compilePureAuxExpr
  compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.Bundles (ckaDFToFig8Adapters ckaOpMacro
  compilePrngDFAtomic fSortCKA fig8CkaOpsShallow fig8SrcRDFT prngPureAuxBundle)
open Computational.Proofs.SessionCostedFig8.DFProgBucketBounds (dummyPrngDFShallowProg
  dummyPrngStage2AtomicProg redPRNGAuthDFPaperBucketHybridAtomicProg)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8DFRMatch)
open Computational.Proofs.WordRAM.Session.KitLiftRe (kitLiftC)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReE)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessQueryMaxF8 sessQueryMaxSlot
  sessSendMaxF8)
open Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters (adaptQDFVal
  fig8AdaptRDF_match_and_outBound idKey_valFitsW sessReI)
open Computational.Proofs.WordRAM.Session.OuterDFCkaQueryCerts (aEnc_bv256_len ckaSrcSig
  dfSimPkg_clamped_of_kitTriple)
open Computational.Proofs.WordRAM.Session.OuterDFCkaUBucket (validGuessBucketParPaperE_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (DFSimPkg Fig8DFROutBound)
open Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK (GsOK authOutE_sessOK gsOK_init)
open Computational.Proofs.WordRAM.Session.OuterDFEngineRecvSOK (RecvHooksSOK RecvHooksStepSOK
  RecvOpSOK)
open Computational.Proofs.WordRAM.Session.OuterDFEngineSendSOK (SendHooksSOK SendHooksStepSOK)
open Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE (liftReC_query liftReE_caseOpt
  liftReE_fst liftReE_ite liftReE_letE liftReE_pair liftReE_snd liftReE_some liftReE_tset
  liftReE_var)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOps (FitsBytesHead PrimQueryBnd
  ckaInitAExpr_ok ckaInitBExpr_ok ckaRecvExpr_ok ckaSendExpr_ok defaultEExpr_ok eqEExpr_ok
  eqMExpr_ok eqPtExpr_ok fsInitRecvExpr_ok fsInitSendExpr_ok fsRecv_n_slope_exact fsSendExpr_ok
  lamIExpr_ok optBytesLen prngUpExpr_ok)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap (primAnsOk_prng_opCap
  primQueryBnd_of_sessDynKit_opCap primQueryBnd_prng_opCap prngChalBnd_of_opCap sessOpByteCap
  sessOpByteCap_eq shiftedBfsRecvOpCap shiftedBfsSendOpCap shiftedFsRecvPost shiftedFsRecvPre
  shiftedFsSendPost shiftedFsSendPre shiftedRsInitPost shiftedSsInitPost)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOpsRecv (ckaOpMacro_fsReceive_ok)
open Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK (prngSampMacro_bv256_ok pureAux_bind
  pureAux_caseOptC pureAux_iteC pureAux_of_noOps pureAux_op pureAux_query pureAux_ret
  pureAux_sample)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFOps
  (v1SessionRedsHaltedClamped_B_prng_u_redOps)
open Computational.Proofs.WordRAM.Session.OuterDFRegimeShiftedPkg (ckaDF_finish_true_of_core
  ckaDF_kitSessTriple_of fitsBytesHead_of_slotHeadroom fits_of_lt64 sessOK_conseq_env vrSkippedAt
  vrSkippedSum vrSkippedSum_step_new vrSkippedSum_succ_of_none vrSkippedSum_update_le
  vrSkippedSum_zero_init)
open Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst (outerDFQinOf)
open Computational.Proofs.WordRAM.Session.SessKitSOK (KitSessTriple)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (ckaPrngAnsCap prngChalAnsA_opCap
  prngSessQueryCode_opCap sessOpAnsCap)

local notation:25 h:25 " <~ " hB:26 =>
  SessOK.conseq h (fun _ hp => hp) (fun _ _ _ hq => hq) hB
local notation:25 h:25 " <~T " hB:26 =>
  SessOK.conseq h (fun _ hp => hp) (fun _ _ _ _ => trivial) hB

local notation "pVpT[" ℓ "," Pt "]" => (prngVpTy : Ty (ckaSrcSig ℓ Pt))
local notation "pHsT[" ℓ "," Pt "]" => (prngHsTy : Ty (ckaSrcSig ℓ Pt))
local notation "prngBHsT[" ℓ "," Pt "]" => (prngBucketHsTy : Ty (ckaSrcSig ℓ Pt))
local notation "pRecT[" ℓ "," Pt "]" => (cRecTy : Ty (ckaSrcSig ℓ Pt))
local notation "pPsT[" ℓ "," Pt "]" => (ckaPsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
  (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256))
  (RatchetReceiverState (BitVec 256) (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ)
  (ℕ × LibsignalCiphertextWithSalt32))
local notation "pHdrT[" ℓ "," Pt "]" => (ckaHdrTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
  (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256))
  (RatchetReceiverState (BitVec 256) (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ)
  (ℕ × LibsignalCiphertextWithSalt32))
local notation "pFsEntT[" ℓ "," Pt "]" => (fsTableEntryTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
  (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256))
  (RatchetReceiverState (BitVec 256) (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ)
  (ℕ × LibsignalCiphertextWithSalt32))

/-! ## §1. Invariants, Caps, `PRNGTag` Query Certs, & `PrngOpCerts` -/

section PrngInvariantsAndCaps

@[expose] def prngPqB (ℓ : ℕ) : ℕ := sessSendMaxF8 ℓ / 9
@[expose] def prngAddrB (ℓ : ℕ) : ℕ := sessSendMaxF8 ℓ / 9
@[expose] def prngSerB (ℓ n : ℕ) : ℕ := sessQueryMaxF8 ℓ n / 9
@[expose] def prngDefaultEPost {ℓ : ℕ} {Pt : Type} (e : (lctT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  e.1 = 0 ∧ e.2.1.1 = []
@[expose] def prngSendMsgOK (ℓ : ℕ) {Pt : Type}
    (m : (lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ) : Prop :=
  m.1.2.1.length ≤ prngPqB ℓ ∧ optBytesLen m.1.2.2.2 ≤ prngAddrB ℓ
@[expose] def prngSendCtOK (ℓ epCap : ℕ) {Pt : Type}
    (hc : (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  hc.1.1 ≤ epCap + 1 ∧ hc.2.1 < 2 ^ 60 ∧ hc.2.2.1.1.length ≤ sessOpByteCap ℓ
@[expose] def prngRecOK (ℓ epCap : ℕ) {Pt : Type}
    (r : (Bool × ℕ × ℕ) × ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ) ×
      ((ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote)) : Prop :=
  prngSendMsgOK ℓ r.2.1 ∧ prngSendCtOK ℓ epCap r.2.2
abbrev prngHdrCtOK := @OuterDFRegimeShiftedPkg.ShiftedHdrCtOK
@[expose] def prngOutMsgOK (ℓ n : ℕ) {Pt : Type} (_t' idx : ℕ)
    (m : (lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ) : Prop :=
  idx < 2 ^ 60 ∧ m.1.2.1.length + optBytesLen m.1.2.2.2 ≤ prngSerB ℓ n + 8
@[expose] def prngEqMPre (ℓ n : ℕ) {Pt : Type}
    (x : ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ) ×
      ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ)) : Prop :=
  min x.1.1.2.1.length x.2.1.2.1.length + min (optBytesLen x.1.1.2.2.2) (optBytesLen x.2.1.2.2.2) ≤
    prngPqB ℓ + prngAddrB ℓ ∧
  x.1.1.2.1.length ≤ prngSerB ℓ n + prngPqB ℓ + prngAddrB ℓ + 8 ∧
  x.2.1.2.1.length ≤ prngSerB ℓ n + prngPqB ℓ + prngAddrB ℓ + 8 ∧
  optBytesLen x.1.1.2.2.2 ≤ prngSerB ℓ n + prngPqB ℓ + prngAddrB ℓ + 8 ∧
  optBytesLen x.2.1.2.2.2 ≤ prngSerB ℓ n + prngPqB ℓ + prngAddrB ℓ + 8
@[expose] def prngEqEPre (ℓ n : ℕ) {Pt : Type}
    (x : (lctT (ℓ := ℓ) (Pt := Pt)).denote × (lctT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  min x.1.2.1.1.length x.2.2.1.1.length ≤ sessOpByteCap ℓ ∧
  x.1.2.1.1.length ≤ sessOpByteCap ℓ + prngSerB ℓ n ∧
  x.2.2.1.1.length ≤ sessOpByteCap ℓ + prngSerB ℓ n
@[expose] def prngSkippedSum {ℓ : ℕ} {Pt : Type} (tc : ℕ)
    (vrTbl : ℕ → Option (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) : ℕ :=
  vrSkippedSum vrTbl (tc + 1)

@[expose] def prngBeqMOpCap (ℓ : ℕ) : ℕ := 302 * ℓ + 5300000
@[expose] def prngBeqEOpCap (ℓ : ℕ) : ℕ := 44 * ℓ + 160000
@[expose] def prngBfsSendOpCap (ℓ : ℕ) : ℕ := shiftedBfsSendOpCap ℓ (prngPqB ℓ) (prngAddrB ℓ)
@[expose] def prngBfsRecvOpCap (ℓ w n : ℕ) : ℕ := shiftedBfsRecvOpCap ℓ w (prngSerB ℓ n)
@[expose] def prngShiftedBstartSend : ℕ := 51000000
@[expose] def prngShiftedBstartRecv : ℕ := 14000000
@[expose] def prngBucketBstartSend (L : ℕ) : ℕ := 3250000 * L + 55000000
@[expose] def prngBucketBstartRecv (L : ℕ) : ℕ := 3250000 * L + 26000000

theorem prngBfsSendOpCap_le (ℓ : ℕ) : prngBfsSendOpCap ℓ ≤ 120000 * ℓ + 330000000 :=
  OuterDFRegimeShiftedPkg.shiftedBfsSendOpCap_sendMsgCap_le ℓ

theorem prngBeqEOpCap_le {ℓ : ℕ} (hℓ : ℓ < 10 ^ 6) : prngBeqEOpCap ℓ ≤ 45000000 := by
  dsimp only [prngBeqEOpCap]; omega

theorem prngBfsRecvOpCap_le_489n {ℓ w n : ℕ} (hw64 : 64 ≤ w) :
    prngBfsRecvOpCap ℓ w n ≤ 489 * n + 64000 * ℓ + 158100000000 := by
  have hser : 9 * prngSerB ℓ n ≤ 2 * (n + 18 * ℓ + 2 ^ 21) := by
    have hd := Nat.div_mul_le_self (sessQueryMaxF8 ℓ n) 9
    dsimp only [prngSerB, sessQueryMaxF8] at hd ⊢; omega
  have hN := fsRecv_n_slope_exact hw64 hser
  dsimp only [prngBfsRecvOpCap, shiftedBfsRecvOpCap]; omega

/-- Discharges all 4 `FitsBytesHead` hypotheses of `prngOpCerts_opCap` directly from `hSlot`. -/
theorem prngFitsBytesHeads_of_slotHeadroom {ℓ w n : ℕ}
    (hSlot : 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) < 2 ^ w) :
    FitsBytesHead w ℓ (max (sessOpByteCap ℓ + prngPqB ℓ + prngAddrB ℓ) (sessOpByteCap ℓ)) ∧
    FitsBytesHead w ℓ (2 * prngSerB ℓ n + 80) ∧
    FitsBytesHead w ℓ (2 * (prngSerB ℓ n + prngPqB ℓ + prngAddrB ℓ + 8)) ∧
    FitsBytesHead w ℓ (2 * (sessOpByteCap ℓ + prngSerB ℓ n)) := by
  have hbc : sessOpByteCap ℓ = 2 * ℓ + 1820 := sessOpByteCap_eq ℓ
  refine ⟨fitsBytesHead_of_slotHeadroom hSlot ?_, fitsBytesHead_of_slotHeadroom hSlot ?_,
    fitsBytesHead_of_slotHeadroom hSlot ?_, fitsBytesHead_of_slotHeadroom hSlot ?_⟩ <;>
    (dsimp only [prngPqB, prngAddrB, prngSerB, sessSendMaxF8, sessQueryMaxF8]
     try rw [hbc]
     omega)

local notation "vpDen" ℓ:arg Pt:arg => Ty.denote (mapTy (fSortCKA ℓ Pt) pVpT[ℓ, Pt])
local notation "bHsDen" ℓ:arg Pt:arg => Ty.denote (mapTy (fSortCKA ℓ Pt) prngBHsT[ℓ, Pt])

structure PrngVpInv {ℓ : ℕ} {Pt : Type} [SampleableType Pt] (tcCap sendCap skCap : ℕ)
    (vp : vpDen ℓ Pt) : Prop where
  vs_le : ∀ ss, vp.2.2.1 = some ss → ss.2 ≤ sendCap
  vr_ok : ∀ k rs, vp.2.2.2.1 k = some rs →
    rs.2.1 < 2 ^ 60 ∧ rs.2.2.length ≤ skCap ∧ ∀ e ∈ rs.2.2, e.1 < 2 ^ 60
  vr_above : ∀ k > vp.2.2.2.2.2.2, vp.2.2.2.1 k = none
  tcur_le : vp.2.2.2.2.2.2 ≤ tcCap
  sk_le : prngSkippedSum vp.2.2.2.2.2.2 vp.2.2.2.1 ≤ skCap

theorem PrngVpInv.mono {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {tcCap tcCap' sendCap sendCap' skCap skCap' : ℕ} {vp : vpDen ℓ Pt}
    (h : PrngVpInv tcCap sendCap skCap vp)
    (htc : tcCap ≤ tcCap') (hsend : sendCap ≤ sendCap') (hsk : skCap ≤ skCap') :
    PrngVpInv tcCap' sendCap' skCap' vp :=
  ⟨fun ss hss => (h.vs_le ss hss).trans hsend,
   fun k rs hrs => let ⟨h1, h2, h3⟩ := h.vr_ok k rs hrs; ⟨h1, h2.trans hsk, h3⟩,
   h.vr_above, h.tcur_le.trans htc, h.sk_le.trans hsk⟩

private theorem PrngVpInv.stepStartSend {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {tcCap sendCap skCap : ℕ} {s0 : vpDen ℓ Pt} (hs0 : PrngVpInv tcCap sendCap skCap s0)
    (γ' : (ckaStT (ℓ := ℓ) (Pt := Pt)).denote) (T' : Pt) (σ' : Option (BitVec 256))
    {ss : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote} (hss : ss.2 = 0) :
    PrngVpInv (tcCap + 1) sendCap skCap
      (s0.1, σ', some ss, s0.2.2.2.1, γ', some T', s0.2.2.2.2.2.2 + 1) :=
  ⟨fun _ h' => by cases Option.some.inj h'; rw [hss]; exact Nat.zero_le _, hs0.vr_ok,
   fun k hk => hs0.vr_above k (Nat.lt_of_succ_lt hk), Nat.succ_le_succ hs0.tcur_le,
   by dsimp only [prngSkippedSum]
      rw [vrSkippedSum_succ_of_none _ _ (hs0.vr_above _ (Nat.lt_succ_self _))]; exact hs0.sk_le⟩

private theorem PrngVpInv.stepFsSend {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {tcCap sendCap skCap : ℕ} {s1 : vpDen ℓ Pt} (hs1 : PrngVpInv (tcCap + 1) sendCap skCap s1)
    {ss v' : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote} (hss : s1.2.2.1 = some ss)
    (hv' : v'.2 = ss.2 + 1) :
    PrngVpInv (tcCap + 1) (sendCap + 1) skCap
      (s1.1, s1.2.1, some v', s1.2.2.2.1, s1.2.2.2.2.1, s1.2.2.2.2.2.1, s1.2.2.2.2.2.2) :=
  ⟨fun _ h' => by cases Option.some.inj h'; rw [hv']; exact Nat.succ_le_succ (hs1.vs_le ss hss),
   hs1.vr_ok, hs1.vr_above, hs1.tcur_le, hs1.sk_le⟩

private theorem PrngVpInv.stepStartRecv {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {tcCap sendCap skCap : ℕ} {s0 : vpDen ℓ Pt} (hs0 : PrngVpInv tcCap sendCap skCap s0)
    {ep : ℕ} (hctEq : ep = s0.2.2.2.2.2.2 + 1) (γ' : (ckaStT (ℓ := ℓ) (Pt := Pt)).denote)
    (σ' : Option (BitVec 256)) {rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote}
    (hrs : rs.2.1 = 0 ∧ rs.2.2 = []) :
    PrngVpInv (tcCap + 1) sendCap skCap
      (s0.1, σ', s0.2.2.1, (fun k => if k = ep then some rs else s0.2.2.2.1 k), γ',
        s0.2.2.2.2.2.1, ep) where
  vs_le := hs0.vs_le
  vr_ok k rs' hk := by
    by_cases hkc : k = ep
    · simp only [hkc, ↓reduceIte] at hk; cases Option.some.inj hk
      exact ⟨by rw [hrs.1]; norm_num, by rw [hrs.2]; exact Nat.zero_le _,
        fun _ he => by rw [hrs.2] at he; nomatch he⟩
    · simp only [hkc, ↓reduceIte] at hk; exact hs0.vr_ok k rs' hk
  vr_above k hk := by
    change (if k = ep then some rs else s0.2.2.2.1 k) = none
    simp only [Nat.ne_of_gt hk, ↓reduceIte]; rw [hctEq] at hk
    exact hs0.vr_above k (Nat.lt_of_succ_lt hk)
  tcur_le := by rw [hctEq]; exact Nat.succ_le_succ hs0.tcur_le
  sk_le := by
    subst hctEq
    have hupd : (fun k => if k = s0.2.2.2.2.2.2 + 1 then some rs else s0.2.2.2.1 k) =
        Function.update s0.2.2.2.1 (s0.2.2.2.2.2.2 + 1) (some rs) := by
      funext k; by_cases h : k = s0.2.2.2.2.2.2 + 1 <;> simp [Function.update, h]
    dsimp only [prngSkippedSum]; rw [hupd]
    rw [show s0.2.2.2.2.2.2 + 1 + 1 = s0.2.2.2.2.2.2 + 2 from rfl,
      vrSkippedSum_step_new _ _ rs (hs0.vr_above _ (Nat.lt_succ_self _)) hrs.2]; exact hs0.sk_le

private theorem PrngVpInv.stepFsRecv {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {tcCap sendCap skCap : ℕ} {s1 : vpDen ℓ Pt} (hs1 : PrngVpInv (tcCap + 1) sendCap skCap s1)
    {ep : ℕ} (hle : ep ≤ s1.2.2.2.2.2.2) {rs v' : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote}
    (hrs : s1.2.2.2.1 ep = some rs) (hv1 : v'.2.1 < 2 ^ 60) (hv2 : ∀ e ∈ v'.2.2, e.1 < 2 ^ 60)
    (hgrow : v'.2.2.length ≤ rs.2.2.length + maxForwardJumps) :
    PrngVpInv (tcCap + 1) sendCap (skCap + maxForwardJumps)
      (s1.1, s1.2.1, s1.2.2.1, (fun k => if k = ep then some v' else s1.2.2.2.1 k),
        s1.2.2.2.2.1, s1.2.2.2.2.2.1, s1.2.2.2.2.2.2) where
  vs_le := hs1.vs_le
  vr_ok k rs' hk := by
    by_cases hkc : k = ep
    · simp only [hkc, ↓reduceIte] at hk; cases Option.some.inj hk
      exact ⟨hv1, hgrow.trans (Nat.add_le_add_right (hs1.vr_ok _ rs hrs).2.1 _), hv2⟩
    · simp only [hkc, ↓reduceIte] at hk
      have h0 := hs1.vr_ok k rs' hk; exact ⟨h0.1, h0.2.1.trans (Nat.le_add_right _ _), h0.2.2⟩
  vr_above k hk := by
    change (if k = ep then some v' else s1.2.2.2.1 k) = none
    simp only [Nat.ne_of_gt (Nat.lt_of_le_of_lt hle hk), ↓reduceIte]; exact hs1.vr_above k hk
  tcur_le := hs1.tcur_le
  sk_le := (vrSkippedSum_update_le s1.2.2.2.1 (s1.2.2.2.2.2.2 + 1) ep maxForwardJumps v'
    (by simpa [vrSkippedAt, hrs] using hgrow)).trans (Nat.add_le_add_right hs1.sk_le _)

structure BucketHsOK {ℓ : ℕ} {Pt : Type} [SampleableType Pt] (epCap fCap : ℕ)
    (h : bHsDen ℓ Pt) : Prop where
  ftbl_len : ∀ ep, (h.2.1 ep).length ≤ fCap
  cr_le : ∀ eC σ, h.2.2.1 = some (eC, σ) → eC ≤ epCap
  lc_le : ∀ eL, h.2.2.2 = some eL → eL ≤ epCap

theorem BucketHsOK.mono {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {epCap epCap' fCap fCap' : ℕ} {h : bHsDen ℓ Pt}
    (hh : BucketHsOK (ℓ := ℓ) (Pt := Pt) epCap fCap h) (hep : epCap ≤ epCap') (hf : fCap ≤ fCap') :
    BucketHsOK (ℓ := ℓ) (Pt := Pt) epCap' fCap' h :=
  ⟨fun ep => (hh.ftbl_len ep).trans hf, fun eC σ hcr => (hh.cr_le eC σ hcr).trans hep,
   fun eL hlc => (hh.lc_le eL hlc).trans hep⟩

private theorem BucketHsOK.empty {ℓ : ℕ} {Pt : Type} [SampleableType Pt] (epCap : ℕ) :
    BucketHsOK (ℓ := ℓ) (Pt := Pt) epCap 0 ((fun _ => none), ((fun _ => []), (none, none))) :=
  ⟨(fun _ => le_rfl), (fun _ _ h => nomatch h), (fun _ h => nomatch h)⟩

private theorem BucketHsOK.setFTblCons {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {epCap fCap : ℕ} {h : bHsDen ℓ Pt} (t0 : ℕ) (entry : Pt × BitVec 256)
    (hh : BucketHsOK (ℓ := ℓ) (Pt := Pt) epCap fCap h) :
    BucketHsOK (ℓ := ℓ) (Pt := Pt) epCap (fCap + 1)
      (h.1, ((fun ep => if ep = t0 then entry :: h.2.1 t0 else h.2.1 ep), (h.2.2.1, h.2.2.2))) :=
  ⟨fun ep => by
    by_cases he : ep = t0 <;> simp only [he, ↓reduceIte, List.length_cons]
    · exact Nat.succ_le_succ (hh.ftbl_len t0)
    · exact (hh.ftbl_len ep).trans (Nat.le_succ _), hh.cr_le, hh.lc_le⟩

private theorem BucketHsOK.setCorrRoot {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {epCap fCap : ℕ} {h : bHsDen ℓ Pt} {e : ℕ} (σ : BitVec 256) (he : e ≤ epCap)
    (hh : BucketHsOK (ℓ := ℓ) (Pt := Pt) epCap fCap h) :
    BucketHsOK (ℓ := ℓ) (Pt := Pt) epCap fCap (h.1, (h.2.1, (some (e, σ), h.2.2.2))) :=
  ⟨hh.ftbl_len, (fun _ _ hcr => by cases Option.some.inj hcr; exact he), hh.lc_le⟩

private theorem BucketHsOK.setLc {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {epCap fCap : ℕ} {h : bHsDen ℓ Pt} {e : ℕ} (he : e ≤ epCap)
    (hh : BucketHsOK (ℓ := ℓ) (Pt := Pt) epCap fCap h) :
    BucketHsOK (ℓ := ℓ) (Pt := Pt) epCap fCap (h.1, (h.2.1, (h.2.2.1, some e))) :=
  ⟨hh.ftbl_len, hh.cr_le, (fun _ hlc => by cases Option.some.inj hlc; exact he)⟩

end PrngInvariantsAndCaps

private theorem bv256_fitsW {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw : 64 ≤ w) (x : BitVec 256) :
    Fits w (aEnc ℓ Pt .bv256 x).length := by
  rw [aEnc_bv256_len]; exact fits_of_lt64 hw (by decide)

private theorem pt_fitsW {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw : 64 ≤ w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) (p : Pt) :
    Fits w (aEnc ℓ Pt .pt p).length :=
  fits_of_lt64 hw (lt_of_le_of_lt (hPt p) (by decide))

section PrngQueryAndOps

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

omit [DecidableEq Pt] [Zero Pt] in
/-- Source `Iface` of `compilePrngDFAtomic` (reducible abbreviation). -/
@[expose, reducible] def prngSrcIface (ℓ : ℕ) (Pt : Type) [SampleableType Pt] :=
  prngIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
    ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))

@[expose] def toTargetPRNGTag : CryptoGames.PRFPRNG.PRNGTag → PRNGTag
  | .process => .process | .challPrng => .challPrng | .challPrf => .challPrf | .corr => .corr

private theorem prngMacroQuery_ok {hw0 : 0 < w} (hw64 : 64 ≤ w)
    {A : AnsPred (sessReI ℓ w Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0)}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessReI ℓ w Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0)}
    (idOf : Party → IdentityKey) (B0 : ℕ) (sampBV : ProbComp (BitVec 256))
    (g : CryptoGames.PRFPRNG.PRNGTag) {Bq : ℕ}
    (hWq : ∀ x, Wd.q (.inr (.inr (toTargetPRNGTag g))) x ≤ Bq) :
    SessOK w (aEnc ℓ Pt) A Wd (fun _ => True)
      (liftReC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0
        ((prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV).queryMacro g))
      (fun _ _ => True) Bq := by
  have hCod : ∀ gt (y : ((prngTargetIface ℓ Pt).cod gt).denote),
      ValFitsW w (aEnc ℓ Pt) ((prngTargetIface ℓ Pt).cod gt) y := fun gt y => by
    cases gt <;> cases y with
    | none => trivial
    | some v => first | exact bv256_fitsW hw64 v | exact ⟨bv256_fitsW hw64 v.1, bv256_fitsW hw64 v.2⟩
  have hAux (gt : PRNGTag) (hW : ∀ x, Wd.q (.inr (.inr gt)) x ≤ Bq) :
      SessOK w (aEnc ℓ Pt) A Wd (fun _ => True)
        (liftReC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0
          (Γ := [(prngTargetIface ℓ Pt).dom gt, .prod IdKey IdKey]) (.query gt (.var .zero)))
        (fun _ _ => True) Bq :=
    (liftReC_query (hw0 := hw0) (I := prngTargetIface ℓ Pt)
      (Γ := [(prngTargetIface ℓ Pt).dom gt, .prod IdKey IdKey]) gt
      (liftReE_var (hw0 := hw0) (fun _ => True) .zero) (Bq := Bq) (fun _ x _ _ _ => hW x)
      (fun _ _ y _ _ _ _ => ⟨hCod gt y, trivial⟩)) <~T (Nat.zero_add _).le
  cases g <;> exact hAux _ hWq

variable {hw0 : 0 < w}
  {A : AnsPred (sessReI ℓ w Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0)}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (sessReI ℓ w Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0)}

local notation "OpSOK" idOf:arg B0:arg op:arg P:arg Q:arg B:arg =>
  SessOK w (aEnc ℓ Pt) A Wd P (liftReE C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0
    (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 op)) Q B
local notation "AuxOp" idOf:arg B0:arg op:arg Q:arg B:arg =>
  OpSOK idOf B0 op (fun ρ => envHd (envTl ρ) = (idOf Party.A, idOf Party.B)) Q B

/-- Concrete `opCap` base op + sampler + query certificate bundle shared by all PRNG hooks. -/
structure PrngBaseCerts (idOf : Party → IdentityKey) (B0 : ℕ) : Prop where
  hw64 : 64 ≤ w
  hWSamp : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ 6
  hWq : ∀ g x, Wd.q (.inr (.inr g)) x ≤ 4200000
  ckaInitA : AuxOp idOf B0 .ckaInitA (fun _ _ => True) 6300000
  ckaInitB : AuxOp idOf B0 .ckaInitB (fun _ _ => True) 0
  ckaSend : AuxOp idOf B0 .ckaSend (fun _ _ => True) 9500000
  ckaReceive : AuxOp idOf B0 .ckaReceive (fun _ _ => True) 3200000
  prngUp : AuxOp idOf B0 .prngUp (fun _ _ => True) 6350000
  fsInitSender : AuxOp idOf B0 .fsInitSender (fun _ ss => shiftedSsInitPost ss) 0
  fsInitReceiver : AuxOp idOf B0 .fsInitReceiver (fun _ rs => shiftedRsInitPost rs) 0
  eqT : AuxOp idOf B0 .eqT (fun _ _ => True) 3250000
  eqI : AuxOp idOf B0 .eqI (fun _ _ => True) 3250000
  lamI : AuxOp idOf B0 .lamI (fun _ _ => True) 3100000

/-- Full `opCap` op-certificate bundle extending `PrngBaseCerts` with `fsSend`, `fsReceive`, `eqM`,
`eqE`, and `defaultE`. -/
structure PrngOpCerts (idOf : Party → IdentityKey) (B0 B n : ℕ) : Prop
    extends PrngBaseCerts (A := A) (Wd := Wd) idOf B0 where
  fsSend : OpSOK idOf B0 .fsSend
    (fun ρ => shiftedFsSendPre (prngPqB ℓ) (prngAddrB ℓ) (envHd ρ) ∧
      envHd (envTl ρ) = (idOf .A, idOf .B))
    (fun ρ y => shiftedFsSendPost (sessOpByteCap ℓ) (envHd ρ) y) (prngBfsSendOpCap ℓ)
  fsReceive : OpSOK idOf B0 (.fsReceive B)
    (fun ρ => shiftedFsRecvPre (prngSerB ℓ n) (envHd ρ) ∧ envHd (envTl ρ) = (idOf .A, idOf .B))
    (fun ρ y => shiftedFsRecvPost B0 B (prngSerB ℓ n) (envHd ρ) y) (prngBfsRecvOpCap ℓ w n)
  eqM : OpSOK idOf B0 .eqM
    (fun ρ => prngEqMPre ℓ n (envHd ρ) ∧ envHd (envTl ρ) = (idOf .A, idOf .B))
    (fun _ _ => True) (prngBeqMOpCap ℓ)
  eqE : OpSOK idOf B0 .eqE
    (fun ρ => prngEqEPre ℓ n (envHd ρ) ∧ envHd (envTl ρ) = (idOf .A, idOf .B))
    (fun _ _ => True) (prngBeqEOpCap ℓ)
  defaultE : AuxOp idOf B0 .defaultE (fun _ e => prngDefaultEPost e) 65000

end PrngQueryAndOps

/-! ## §2. Shared PRNG Combinators, Shifted (`#55`) & Bucket (`#58`) Hooks -/

section PrngValFits

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [SampleableType Pt]

local notation "pTy" t:arg => Ty.denote (mapTy (fSortCKA ℓ Pt) t)
local notation "pVpT" => pVpT[ℓ, Pt]
local notation "pPsT" => pPsT[ℓ, Pt]
local notation "pHsT" => pHsT[ℓ, Pt]
local notation "prngBHsT" => prngBHsT[ℓ, Pt]

omit [BitCodec Pt] [SampleableType Pt] in
/-- Revealed `ps : psTy` vs `vp : prngVpTy`: identical `id` and `(vS, vR, γ, curCkaMsg, tcur)` tail. -/
@[expose] def psSameShapeAsPrngVp (ps : pTy pPsT) (vp : pTy pVpT) : Prop :=
  ps.1 = vp.1 ∧ ps.2.2 = vp.2.2

omit [SampleableType Pt] in
theorem prngHs_valFitsW (hw : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (h : pTy pHsT) : ValFitsW w (aEnc ℓ Pt) (mapTy (fSortCKA ℓ Pt) pHsT) h := by
  intro k _
  cases h k with
  | none => trivial
  | some ent =>
    refine ⟨pt_fitsW hw hPt ent.1, ?_, bv256_fitsW hw ent.2.2⟩
    cases ent.2.1 with | none => trivial | some σ => exact bv256_fitsW hw σ

theorem prngVp_valFitsW (hw : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    {tcCap sendCap skCap : ℕ} (hTc : Fits w tcCap) (hSend : Fits w sendCap) (hSk : Fits w skCap)
    (vp : pTy pVpT) (hvp : PrngVpInv tcCap sendCap skCap vp) :
    ValFitsW w (aEnc ℓ Pt) (mapTy (fSortCKA ℓ Pt) pVpT) vp := by
  refine ⟨trivial, ?_, ?_, ?_, ?_, ?_, lt_of_le_of_lt hvp.tcur_le hTc⟩
  · cases vp.2.1 with | none => trivial | some σ => exact bv256_fitsW hw σ
  · cases hvs : vp.2.2.1 with
    | none => trivial
    | some ss => exact ⟨bv256_fitsW hw ss.1, lt_of_le_of_lt (hvp.vs_le ss hvs) hSend⟩
  · intro k _; cases hvr : vp.2.2.2.1 k with
    | none => trivial
    | some rs =>
      obtain ⟨hri, hlen, hmem⟩ := hvp.vr_ok k rs hvr
      exact ⟨bv256_fitsW hw rs.1, fits_of_lt64 hw (lt_trans hri (by norm_num)),
        lt_of_le_of_lt hlen hSk, fun e he =>
          ⟨fits_of_lt64 hw (lt_trans (hmem e he) (by norm_num)), bv256_fitsW hw e.2⟩⟩
  · cases vp.2.2.2.2.1 with | inl p => exact pt_fitsW hw hPt p | inr x => exact bv256_fitsW hw x
  · cases vp.2.2.2.2.2.1 with | none => trivial | some p => exact pt_fitsW hw hPt p

theorem bucketHs_valFitsW (hw : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    {epCap fCap : ℕ} (hEp : Fits w epCap) (hFCap : Fits w fCap) (h : pTy prngBHsT)
    (hh : BucketHsOK epCap fCap h) :
    ValFitsW w (aEnc ℓ Pt) (mapTy (fSortCKA ℓ Pt) prngBHsT) h := by
  refine ⟨prngHs_valFitsW hw hPt h.1, fun ep _ => ⟨lt_of_le_of_lt (hh.ftbl_len ep) hFCap,
      fun e _ => ⟨pt_fitsW hw hPt e.1, bv256_fitsW hw e.2⟩⟩, ?_, ?_⟩
  · cases hcr : h.2.2.1 with
    | none => trivial
    | some p => exact ⟨lt_of_le_of_lt (hh.cr_le p.1 p.2 hcr) hEp, bv256_fitsW hw p.2⟩
  · cases hlc : h.2.2.2 with
    | none => trivial | some eL => exact lt_of_le_of_lt (hh.lc_le eL hlc) hEp

end PrngValFits

@[simp] private theorem get_auxVar_cons {ℓ : ℕ} {Pt : Type} {S₁ : Sig}
    (f : S₁.Base → Ty (atomicSig ℓ Pt)) (auxT : Ty (atomicSig ℓ Pt)) {Γ : List (Ty S₁)}
    {t : Ty S₁} (ρ : Env (mapCtx f auxT (t :: Γ))) :
    ρ.get (auxVar f auxT (t :: Γ)) = (envTl ρ).get (auxVar f auxT Γ) := by cases ρ; rfl

abbrev AuxEqFn {ℓ : ℕ} {Pt : Type} (idOf : Party → IdentityKey)
    (Γ : List (Ty (ckaSrcSig ℓ Pt))) : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop :=
  fun ρ => ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B)

section PrngHooks

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {hw0 : 0 < w}
  {A : AnsPred (sessReI ℓ w Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0)}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (sessReI ℓ w Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0)}
  {idOf : Party → IdentityKey} {B0 : ℕ}

local notation "lRE0" e:arg => liftReE C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0 e
local notation "lRC0" c:arg => liftReC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0 c
local notation "SrcS" => ckaSrcSig ℓ Pt
local notation "SrcOO" => fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0
local notation "SrcII" => prngSrcIface ℓ Pt
local notation "PrngM" => prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
local notation "pCtx" Γ:arg => mapCtx (fSortCKA ℓ Pt) (Ty.prod IdKey IdKey) Γ
local notation "pTy" t:arg => Ty.denote (mapTy (fSortCKA ℓ Pt) t)
local notation "fsS_den" => Ty.denote (fsSendStT (ℓ := ℓ) (Pt := Pt))
local notation "fsR_den" => Ty.denote (fsRecvStT (ℓ := ℓ) (Pt := Pt))
local notation "pVpT" => pVpT[ℓ, Pt]
local notation "pPsT" => pPsT[ℓ, Pt]
local notation "pHdrT" => pHdrT[ℓ, Pt]
local notation "pHsT" => pHsT[ℓ, Pt]
local notation "prngBHsT" => prngBHsT[ℓ, Pt]
local notation "pRecT" => pRecT[ℓ, Pt]
local notation "pFsEntT" => pFsEntT[ℓ, Pt]
local notation "SOK_E" P:arg e:arg Q:arg B:arg =>
  SessOK w (aEnc ℓ Pt) A Wd P (lRE0 (compilePureAuxExpr PrngM e)) Q B
local notation "SOK_C" P:arg c:arg Q:arg B:arg =>
  SessOK w (aEnc ℓ Pt) A Wd P (lRC0 (compilePureAuxComp PrngM c)) Q B
local notation "OpSOK" op:arg P:arg Q:arg B:arg =>
  SessOK w (aEnc ℓ Pt) A Wd P (lRE0 (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 op)) Q B
local notation "AuxOp" op:arg Q:arg B:arg =>
  OpSOK op (fun ρ => envHd (envTl ρ) = (idOf Party.A, idOf Party.B)) Q B
local notation "AuxEq" => AuxEqFn (ℓ := ℓ) (Pt := Pt) idOf

private theorem ite_both {α : Sort _} {P : α → Prop} (c : Prop) [dc : Decidable c] {a b : α}
    (ha : P a) (hb : P b) : P (if c then a else b) := by
  cases dc with | isTrue _ => exact ha | isFalse _ => exact hb

local macro "aux_cons" h:term : tactic =>
  `(tactic| (have _ha := $h; simp +zetaDelta only [AuxEqFn, get_auxVar_cons] at _ha ⊢; exact _ha))

local macro "bhs_noops" : tactic =>
  `(tactic| simp [prngBucketHsSetFTblAt, prngBucketHsSetCorrRoot, prngBucketHsSetLc,
    prngBucketHsCache, prngBucketHsFTbl, prngBucketHsCorrRoot, prngBucketHsLc, isSomeE,
    vpTcurNat, ExprOps, Expr.v0, Expr.v1, Expr.v2, Expr.v3])

local macro "bhs_fits" : tactic =>
  `(tactic| simp [prngBucketHsSetFTblAt, prngBucketHsSetCorrRoot, prngBucketHsSetLc,
    prngBucketHsCache, prngBucketHsFTbl, prngBucketHsCorrRoot, prngBucketHsLc, isSomeE,
    vpTcurNat, compilePureAuxExpr, exprFitsW, Expr.v0, Expr.v1, Expr.v2, Expr.v3])

local macro "bhs_fits1 " e:term : tactic =>
  `(tactic| (have _hf := $e; simp [prngBucketHsSetFTblAt, prngBucketHsSetCorrRoot, prngBucketHsSetLc,
    prngBucketHsCache, prngBucketHsFTbl, prngBucketHsCorrRoot, prngBucketHsLc, isSomeE,
    vpTcurNat, compilePureAuxExpr, exprFitsW, Expr.v0, Expr.v1, Expr.v2, Expr.v3, _hf]))

local notation "pEnv" Γ:arg => Env (pCtx Γ) → Prop

private theorem pNoOps {Γ : List (Ty SrcS)} {P : pEnv Γ} {t : Ty SrcS} (e : Expr SrcOO Γ t)
    {Q : Env (pCtx Γ) → pTy t → Prop} (hno : ExprOps (fun _ => False) e)
    (hfit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr PrngM e) ρ)
    (hpost : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ ((compilePureAuxExpr PrngM e).eval ρ)) :
    SOK_E P e Q 0 :=
  pureAux_of_noOps (I := prngTargetIface ℓ Pt) (hw0 := hw0) PrngM e hno hfit hpost

private theorem pPure {Γ : List (Ty SrcS)} {P : pEnv Γ} {t : Ty SrcS} (e : Expr SrcOO Γ t)
    (hno : ExprOps (fun _ => False) e := by simp [vpRoot, ExprOps, Expr.v0, Expr.v1, Expr.v2, Expr.v3])
    (hfit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr PrngM e) ρ := by
      intro _ _ _; simp [vpRoot, compilePureAuxExpr, exprFitsW, Expr.v0, Expr.v1, Expr.v2, Expr.v3]) :
    SOK_E P e (fun _ _ => True) 0 := pNoOps e hno hfit (fun _ _ _ => trivial)

private theorem pRet {Γ : List (Ty SrcS)} {P : pEnv Γ} {t : Ty SrcS} {e : Expr SrcOO Γ t}
    {Q : Env (pCtx Γ) → pTy t → Prop} {B : ℕ} (he : SOK_E P e Q B) : SOK_C P (.ret e) Q B := he

private theorem pRetPure {Γ : List (Ty SrcS)} {P : pEnv Γ} {t : Ty SrcS} (e : Expr SrcOO Γ t) {B : ℕ}
    (hno : ExprOps (fun _ => False) e := by simp [vpRoot, ExprOps, Expr.v0, Expr.v1, Expr.v2, Expr.v3])
    (hfit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr PrngM e) ρ := by
      intro _ _ _; simp [vpRoot, compilePureAuxExpr, exprFitsW, Expr.v0, Expr.v1, Expr.v2, Expr.v3]) :
    SOK_C P (.ret e) (fun _ _ => True) B := (pRet (pPure e hno hfit)) <~ (Nat.zero_le B)

private theorem pRetNone {Γ : List (Ty SrcS)} {P : pEnv Γ} {t : Ty SrcS} {B : ℕ} :
    SOK_C P (.ret (.none : Expr SrcOO Γ (.opt t))) (fun _ _ => True) B := pRetPure .none

private theorem pUnit {Γ : List (Ty SrcS)} {P : pEnv Γ} : SOK_E P .unit (fun _ _ => True) 0 := pPure .unit
private theorem pNat {Γ : List (Ty SrcS)} {P : pEnv Γ} (k : ℕ) (hk : Fits w k) :
    SOK_E P (.nat k) (fun _ y => y = k) 0 := pNoOps (.nat k) trivial (fun _ _ _ => hk) (fun _ _ _ => rfl)
private theorem pNone {Γ : List (Ty SrcS)} {P : pEnv Γ} {t : Ty SrcS} :
    SOK_E P (.none : Expr SrcOO Γ (.opt t)) (fun _ y => y = none) 0 :=
  pNoOps .none trivial (fun _ _ _ => trivial) (fun _ _ _ => rfl)
private theorem pTconstNone {Γ : List (Ty SrcS)} {P : pEnv Γ} {t : Ty SrcS} :
    SOK_E P (.tconst .none : Expr SrcOO Γ (.tbl (.opt t))) (fun _ y => y = fun _ => none) 0 :=
  pNoOps (.tconst .none) trivial (fun _ _ _ => trivial) (fun _ _ _ => rfl)
private theorem pPair {Γ : List (Ty SrcS)} {P : pEnv Γ} {a b : Ty SrcS} {e₁ : Expr SrcOO Γ a}
    {e₂ : Expr SrcOO Γ b} {Q₁ : Env (pCtx Γ) → pTy a → Prop} {Q₂ : Env (pCtx Γ) → pTy b → Prop}
    {B₁ B₂ : ℕ} (h₁ : SOK_E P e₁ Q₁ B₁) (h₂ : SOK_E P e₂ Q₂ B₂) :
    SOK_E P (.pair e₁ e₂) (fun ρ (y : pTy a × pTy b) => Q₁ ρ y.1 ∧ Q₂ ρ y.2) (B₁ + B₂) :=
  liftReE_pair h₁ h₂
private theorem pFst {Γ : List (Ty SrcS)} {P : pEnv Γ} {a b : Ty SrcS} {e : Expr SrcOO Γ (.prod a b)}
    {Q : Env (pCtx Γ) → pTy a × pTy b → Prop} {B : ℕ} (h : SOK_E P e Q B) :
    SOK_E P (.fst e) (fun ρ y => ∃ p, Q ρ p ∧ y = p.1) B := liftReE_fst h
private theorem pSnd {Γ : List (Ty SrcS)} {P : pEnv Γ} {a b : Ty SrcS} {e : Expr SrcOO Γ (.prod a b)}
    {Q : Env (pCtx Γ) → pTy a × pTy b → Prop} {B : ℕ} (h : SOK_E P e Q B) :
    SOK_E P (.snd e) (fun ρ y => ∃ p, Q ρ p ∧ y = p.2) B := liftReE_snd h
private theorem pSome {Γ : List (Ty SrcS)} {P : pEnv Γ} {a : Ty SrcS} {e : Expr SrcOO Γ a}
    {Q : Env (pCtx Γ) → pTy a → Prop} {B : ℕ} (h : SOK_E P e Q B) :
    SOK_E P (.some e) (fun ρ y => ∃ v, Q ρ v ∧ y = some v) B := liftReE_some h
private theorem pTset {Γ : List (Ty SrcS)} {P : pEnv Γ} {a : Ty SrcS} {tE : Expr SrcOO Γ (.tbl a)}
    {kE : Expr SrcOO Γ .nat} {vE : Expr SrcOO Γ a} {Qt : Env (pCtx Γ) → (ℕ → pTy a) → Prop}
    {Qk : Env (pCtx Γ) → ℕ → Prop} {Qv : Env (pCtx Γ) → pTy a → Prop} {Bt Bk Bv : ℕ}
    (ht : SOK_E P tE Qt Bt) (hk : SOK_E P kE Qk Bk) (hv : SOK_E P vE Qv Bv) :
    SOK_E P (.tset tE kE vE) (fun _ _ => True) (Bt + (Bk + Bv)) := (liftReE_tset ht hk hv) <~T le_rfl

private theorem pFstV {Γ : List (Ty SrcS)} {P : pEnv Γ} {a b : Ty SrcS} (v : Var Γ (.prod a b))
    {Q : Env (pCtx Γ) → pTy a → Prop}
    (hq : ∀ ρ, P ρ → Q ρ (ρ.get (mapVarAux (fSortCKA ℓ Pt) (.prod IdKey IdKey) v) : pTy a × pTy b).1) :
    SOK_E P (.fst (.var v)) Q 0 := pNoOps (.fst (.var v)) trivial (fun _ _ _ => trivial) (fun ρ hp _ => hq ρ hp)

private theorem pSndV {Γ : List (Ty SrcS)} {P : pEnv Γ} {a b : Ty SrcS} (v : Var Γ (.prod a b))
    {Q : Env (pCtx Γ) → pTy b → Prop}
    (hq : ∀ ρ, P ρ → Q ρ (ρ.get (mapVarAux (fSortCKA ℓ Pt) (.prod IdKey IdKey) v) : pTy a × pTy b).2) :
    SOK_E P (.snd (.var v)) Q 0 := pNoOps (.snd (.var v)) trivial (fun _ _ _ => trivial) (fun ρ hp _ => hq ρ hp)

private theorem exprFitsW_isSomeE {Γ : List (Ty SrcS)} {a : Ty SrcS} (e : Expr SrcOO Γ (.opt a))
    (ρ : Env (pCtx Γ)) (he : exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr PrngM e) ρ) :
    exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr PrngM (isSomeE e)) ρ := by
  dsimp only [isSomeE, compilePureAuxExpr, exprFitsW]; exact ⟨he, by split <;> trivial⟩

private theorem pRetNoneH {Γ : List (Ty SrcS)} {P : pEnv Γ} {a hsT : Ty SrcS} {hE : Expr SrcOO Γ hsT}
    {Qhs : Env (pCtx Γ) → pTy hsT → Prop} {Qsome : Env (pCtx Γ) → pTy a → Prop} {B : ℕ}
    (hh : SOK_E P hE Qhs 0) :
    SOK_C P (.ret (.pair (.none : Expr SrcOO Γ (.opt a)) hE))
      (fun ρ (y : Option (pTy a) × pTy hsT) => (∀ v, y.1 = some v → Qsome ρ v) ∧ Qhs ρ y.2) B :=
  (pRet (pPair pNone hh)).conseq (fun _ h => h)
    (fun _ _ _ ⟨hn, hh'⟩ => ⟨(fun _ h => by rw [hn] at h; cases h), hh'⟩) (Nat.zero_le B)

private theorem pRetNoneH2 {Γ : List (Ty SrcS)} {P : pEnv Γ} {a hsT : Ty SrcS} {hE : Expr SrcOO Γ hsT}
    {Qhs : Env (pCtx Γ) → pTy hsT → Prop} {Qsome : pTy a → Prop} {B : ℕ} (hh : SOK_E P hE Qhs 0) :
    SOK_C P (.ret (.pair (.none : Expr SrcOO Γ (.opt (.opt a))) hE))
      (fun ρ (y : Option (Option (pTy a)) × pTy hsT) =>
        (∀ v, y.1 = some (some v) → Qsome v) ∧ Qhs ρ y.2) B :=
  (pRetNoneH (a := .opt a) (Qsome := fun _ o => ∀ v, o = some v → Qsome v) (B := B) hh).conseq
    (fun _ h => h) (fun _ _ _ ⟨h1, h2⟩ => ⟨fun v hv => h1 (some v) hv v rfl, h2⟩) le_rfl

private theorem pRetSomeNoneH {Γ : List (Ty SrcS)} {P : pEnv Γ} {a hsT : Ty SrcS}
    {hE : Expr SrcOO Γ hsT} {Qhs : Env (pCtx Γ) → pTy hsT → Prop} {Qsome : pTy a → Prop} {B : ℕ}
    (hh : SOK_E P hE Qhs 0) :
    SOK_C P (.ret (.pair (.some (.none : Expr SrcOO Γ (.opt a))) hE))
      (fun ρ (y : Option (Option (pTy a)) × pTy hsT) =>
        (∀ v, y.1 = some (some v) → Qsome v) ∧ Qhs ρ y.2) B :=
  (pRet (pPair (pSome pNone) hh)).conseq (fun _ h => h)
    (fun _ _ _ ⟨⟨_, hv, hl⟩, hh'⟩ => ⟨(fun _ h => by rw [hl, hv] at h; cases h), hh'⟩) (Nat.zero_le B)

private theorem pCaseOpt {Γ : List (Ty SrcS)} {P : pEnv Γ} {a t : Ty SrcS} {e : Expr SrcOO Γ (.opt a)}
    {cn : Comp SrcOO SrcII Γ t} {cs : Comp SrcOO SrcII (a :: Γ) t} {Q : Env (pCtx Γ) → pTy t → Prop}
    {Be Bbody : ℕ} (he : SOK_E P e (fun _ _ => True) Be) (hn : SOK_C P cn Q Bbody)
    (hs : SOK_C (fun ρ' => P (envTl ρ')) cs (fun ρ' y => Q (envTl ρ') y) Bbody) :
    SOK_C P (.caseOpt e cn cs) Q (Be + Bbody) :=
  pureAux_caseOptC (w := w) (enc := aEnc ℓ Pt) (I := prngTargetIface ℓ Pt) (hw0 := hw0) (A := A)
    (Wd := Wd) PrngM (Q := Q) (Bbody := Bbody) he (fun _ _ _ _ => trivial)
    (hn.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
    (hs.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)

private theorem pBind {Γ : List (Ty SrcS)} {P : pEnv Γ} {t₁ t₂ : Ty SrcS} {c : Comp SrcOO SrcII Γ t₁}
    {Qc : Env (pCtx Γ) → pTy t₁ → Prop} {Bc Bk : ℕ} {k : Comp SrcOO SrcII (t₁ :: Γ) t₂}
    {Q : Env (pCtx Γ) → pTy t₂ → Prop} (hc : SOK_C P c Qc Bc)
    (hk : SOK_C (fun ρ' => P (envTl ρ') ∧ Qc (envTl ρ') (envHd ρ')) k (fun ρ' y => Q (envTl ρ') y) Bk) :
    SOK_C P (.bind c k) Q (Bc + Bk) :=
  pureAux_bind (w := w) (enc := aEnc ℓ Pt) (I := prngTargetIface ℓ Pt) (hw0 := hw0) (A := A)
    (Wd := Wd) PrngM hc hk

private theorem pOpAux {Γ : List (Ty SrcS)} (o : CKAOp) {a : Expr SrcOO Γ ((SrcOO).dom o)}
    {Qa : Env (pCtx Γ) → pTy ((SrcOO).dom o) → Prop}
    {Qm : Env [mapTy (fSortCKA ℓ Pt) ((SrcOO).dom o), .prod IdKey IdKey] → pTy ((SrcOO).cod o) → Prop}
    {Ba Bm : ℕ} (ha : SOK_E (AuxEq Γ) a Qa Ba) (hm : AuxOp o Qm Bm) :
    SOK_E (AuxEq Γ) (.op o a)
      (fun ρ y => ∃ x, Qa ρ x ∧
        Qm (.cons x (.cons (ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ)) .nil)) y)
      (Ba + Bm) :=
  pureAux_op (w := w) (enc := aEnc ℓ Pt) (I := prngTargetIface ℓ Pt) (hw0 := hw0) (A := A)
    (Wd := Wd) PrngM o ha (fun _ _ hp _ => hp) hm

private theorem pOpAuxT {Γ : List (Ty SrcS)} (o : CKAOp) {a : Expr SrcOO Γ ((SrcOO).dom o)}
    {Qa : Env (pCtx Γ) → pTy ((SrcOO).dom o) → Prop}
    {Qm : Env [mapTy (fSortCKA ℓ Pt) ((SrcOO).dom o), .prod IdKey IdKey] → pTy ((SrcOO).cod o) → Prop}
    {Ba Bm : ℕ} (ha : SOK_E (AuxEq Γ) a Qa Ba) (hm : AuxOp o Qm Bm) :
    SOK_E (AuxEq Γ) (.op o a) (fun _ _ => True) (Ba + Bm) := (pOpAux o ha hm) <~T le_rfl

private theorem pIte0 {Γ : List (Ty SrcS)} {P : pEnv Γ} {t : Ty SrcS} {b : Expr SrcOO Γ .bool}
    {c₁ c₂ : Comp SrcOO SrcII Γ t} {Q : Env (pCtx Γ) → pTy t → Prop} {Bbody : ℕ}
    (hb : SOK_E P b (fun _ _ => True) 0) (h₁ : SOK_C P c₁ Q Bbody) (h₂ : SOK_C P c₂ Q Bbody) :
    SOK_C P (.ite b c₁ c₂) Q Bbody :=
  (pureAux_iteC (w := w) (enc := aEnc ℓ Pt) (I := prngTargetIface ℓ Pt) (hw0 := hw0) (A := A)
    (Wd := Wd) PrngM (Q := Q) (Bbody := Bbody) hb
    (h₁.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
    (h₂.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)) <~ (Nat.zero_add _).le

private theorem pCaseOpt0 {Γ : List (Ty SrcS)} {P : pEnv Γ} {a t : Ty SrcS} {e : Expr SrcOO Γ (.opt a)}
    {cn : Comp SrcOO SrcII Γ t} {cs : Comp SrcOO SrcII (a :: Γ) t} {Q : Env (pCtx Γ) → pTy t → Prop}
    {Bbody : ℕ} (he : SOK_E P e (fun _ _ => True) 0) (hn : SOK_C P cn Q Bbody)
    (hs : SOK_C (fun ρ' => P (envTl ρ')) cs (fun ρ' y => Q (envTl ρ') y) Bbody) :
    SOK_C P (.caseOpt e cn cs) Q Bbody := (pCaseOpt he hn hs) <~ (Nat.zero_add _).le

private theorem pQuery {Γ : List (Ty SrcS)} {P : pEnv Γ} (hw64 : 64 ≤ w)
    (g : CryptoGames.PRFPRNG.PRNGTag) {argE : Expr SrcOO Γ ((SrcII).dom g)} {Barg Bq : ℕ}
    (harg : SOK_E P argE (fun _ _ => True) Barg) (hWq : ∀ g' x, Wd.q (.inr (.inr g')) x ≤ Bq) :
    SOK_C P (.query g argE) (fun _ _ => True) (Barg + Bq) :=
  (pureAux_query (w := w) (enc := aEnc ℓ Pt) (I := prngTargetIface ℓ Pt) (hw0 := hw0) (A := A)
    (Wd := Wd) PrngM g harg (fun _ _ _ _ => trivial)
    (prngMacroQuery_ok hw64 idOf B0 _ g (hWq (toTargetPRNGTag g)))) <~T le_rfl

private theorem pSampBV {Γ : List (Ty SrcS)} {P : pEnv Γ} (hw64 : 64 ≤ w) (s : CKASamp)
    (hs : s = .kr ∨ s = .kc ∨ s = .ccoins ∨ s = .k) {Bs : ℕ}
    (hWS : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ Bs) :
    SOK_C P (.sample (I := SrcII) s .unit) (fun _ _ => True) Bs :=
  (pureAux_sample (w := w) (enc := aEnc ℓ Pt) (I := prngTargetIface ℓ Pt) (hw0 := hw0) (A := A)
    (Wd := Wd) PrngM s pUnit (fun _ _ _ _ => trivial)
    (prngSampMacro_bv256_ok _ hWS (bv256_fitsW hw64) s hs)) <~T (Nat.zero_add _).le

private theorem pBindOpt {Γ : List (Ty SrcS)} {P : pEnv Γ} {a t : Ty SrcS}
    {c : Comp SrcOO SrcII Γ (.opt a)} {cn : Comp SrcOO SrcII (.opt a :: Γ) t}
    {cs : Comp SrcOO SrcII (a :: .opt a :: Γ) t} {Q : Env (pCtx Γ) → pTy t → Prop} {Bc Bbody B : ℕ}
    (hc : SOK_C P c (fun _ _ => True) Bc)
    (hn : SOK_C (fun ρ => P (envTl ρ)) cn (fun ρ y => Q (envTl ρ) y) Bbody)
    (hs : SOK_C (fun ρ' => P (envTl (envTl ρ'))) cs (fun ρ' y => Q (envTl (envTl ρ')) y) Bbody)
    (hB : Bc + Bbody ≤ B := by omega) : SOK_C P (.bind c (.caseOpt .v0 cn cs)) Q B :=
  (pBind hc (pCaseOpt0 (pPure .v0) (hn.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
    (hs.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl))) <~ hB

private theorem pBindOptN {Γ : List (Ty SrcS)} {P : pEnv Γ} {a t : Ty SrcS}
    {c : Comp SrcOO SrcII Γ (.opt a)} {cs : Comp SrcOO SrcII (a :: .opt a :: Γ) (.opt t)}
    {Bc Bbody B : ℕ} (hc : SOK_C P c (fun _ _ => True) Bc)
    (hs : SOK_C (fun ρ' => P (envTl (envTl ρ'))) cs (fun _ _ => True) Bbody)
    (hB : Bc + Bbody ≤ B := by omega) :
    SOK_C P (.bind c (.caseOpt .v0 (.ret .none) cs)) (fun _ _ => True) B :=
  pBindOpt hc (pRetNone (Γ := .opt a :: Γ)) hs hB

private theorem pBindOptRet {Γ : List (Ty SrcS)} {P : pEnv Γ} {a t : Ty SrcS}
    {c : Comp SrcOO SrcII Γ (.opt a)} {Bc B : ℕ} (hc : SOK_C P c (fun _ _ => True) Bc)
    (e : Expr SrcOO (a :: .opt a :: Γ) (.opt t)) (hB : Bc ≤ B := by omega)
    (hno : ExprOps (fun _ => False) e := by simp [ExprOps, Expr.v0, Expr.v1, Expr.v2])
    (hfit : ∀ ρ, P (envTl (envTl ρ)) → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr PrngM e) ρ := by
      intro _ _ _; simp [compilePureAuxExpr, exprFitsW, Expr.v0, Expr.v1, Expr.v2]) :
    SOK_C P (.bind c (.caseOpt .v0 (.ret .none) (.ret e))) (fun _ _ => True) B :=
  pBindOptN (Bbody := 0) hc (pRet (pPure e hno hfit)) (by omega)

local macro "pf " e:term "," h:term : term =>
  `(pPure $e (hfit := fun _ _ _ => by have _hf := $h; simp [compilePureAuxExpr, exprFitsW, Expr.v0, _hf]))

private theorem pFst0 {Γ : List (Ty SrcS)} {a b : Ty SrcS} {P : Env (pCtx (.prod a b :: Γ)) → Prop}
    {Q : Env (pCtx (.prod a b :: Γ)) → pTy a → Prop} (hq : ∀ ρ, P ρ → Q ρ (envHd ρ).1) :
    SOK_E P (.fst .v0) Q 0 := pFstV .zero fun ρ hp => by rcases ρ with _ | ⟨⟨_, _⟩, _⟩; exact hq _ hp

private theorem pFst1 {Γ : List (Ty SrcS)} {c a b : Ty SrcS}
    {P : Env (pCtx (c :: .prod a b :: Γ)) → Prop} {Q : Env (pCtx (c :: .prod a b :: Γ)) → pTy a → Prop}
    (hq : ∀ ρ, P ρ → Q ρ (envHd (envTl ρ)).1) : SOK_E P (.fst .v1) Q 0 :=
  pFstV (.succ .zero) fun ρ hp => by rcases ρ with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; exact hq _ hp

private theorem pFst2 {Γ : List (Ty SrcS)} {c d a b : Ty SrcS}
    {P : Env (pCtx (c :: d :: .prod a b :: Γ)) → Prop}
    {Q : Env (pCtx (c :: d :: .prod a b :: Γ)) → pTy a → Prop}
    (hq : ∀ ρ, P ρ → Q ρ (envHd (envTl (envTl ρ))).1) : SOK_E P (.fst .v2) Q 0 :=
  pFstV (.succ (.succ .zero)) fun ρ hp => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩; exact hq _ hp

private theorem pFst3 {Γ : List (Ty SrcS)} {c d e a b : Ty SrcS}
    {P : Env (pCtx (c :: d :: e :: .prod a b :: Γ)) → Prop}
    {Q : Env (pCtx (c :: d :: e :: .prod a b :: Γ)) → pTy a → Prop}
    (hq : ∀ ρ, P ρ → Q ρ (envHd (envTl (envTl (envTl ρ)))).1) : SOK_E P (.fst .v3) Q 0 :=
  pFstV (.succ (.succ (.succ .zero))) fun ρ hp => by
    rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩; exact hq _ hp

private theorem pFst4 {Γ : List (Ty SrcS)} {c d e f a b : Ty SrcS}
    {P : Env (pCtx (c :: d :: e :: f :: .prod a b :: Γ)) → Prop}
    {Q : Env (pCtx (c :: d :: e :: f :: .prod a b :: Γ)) → pTy a → Prop}
    (hq : ∀ ρ, P ρ → Q ρ (envHd (envTl (envTl (envTl (envTl ρ))))).1) : SOK_E P (.fst .v4) Q 0 :=
  pFstV (.succ (.succ (.succ (.succ .zero)))) fun ρ hp => by
    rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩⟩; exact hq _ hp

private theorem pSnd0 {Γ : List (Ty SrcS)} {a b : Ty SrcS} {P : Env (pCtx (.prod a b :: Γ)) → Prop}
    {Q : Env (pCtx (.prod a b :: Γ)) → pTy b → Prop} (hq : ∀ ρ, P ρ → Q ρ (envHd ρ).2) :
    SOK_E P (.snd .v0) Q 0 := pSndV .zero fun ρ hp => by rcases ρ with _ | ⟨⟨_, _⟩, _⟩; exact hq _ hp

private theorem pSnd1 {Γ : List (Ty SrcS)} {c a b : Ty SrcS}
    {P : Env (pCtx (c :: .prod a b :: Γ)) → Prop} {Q : Env (pCtx (c :: .prod a b :: Γ)) → pTy b → Prop}
    (hq : ∀ ρ, P ρ → Q ρ (envHd (envTl ρ)).2) : SOK_E P (.snd .v1) Q 0 :=
  pSndV (.succ .zero) fun ρ hp => by rcases ρ with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; exact hq _ hp

private theorem pHonestCache {Γ : List (Ty SrcS)} {P : Env (pCtx Γ) → Prop}
    {tblE : Expr SrcOO Γ (.tbl (.opt (.prod (.base .t) (.prod (.opt (.base .sig)) (.base .k)))))}
    {tE : Expr SrcOO Γ .nat}
    {tnE : Expr SrcOO (.prod (.base .t) (.prod (.opt (.base .sig)) (.base .k)) :: Γ) (.base .t)}
    (hAux : ∀ ρ, P ρ → AuxEq Γ ρ) (htbl : SOK_E P (.tget tblE tE) (fun _ _ => True) 0)
    (htn : SOK_E (AuxEq (.prod (.base .t) (.prod (.opt (.base .sig)) (.base .k)) :: Γ)) tnE
      (fun _ _ => True) 0)
    (hEqT : AuxOp .eqT (fun _ _ => True) 3250000) :
    SOK_E P (Expr.caseOpt (.tget tblE tE) .none
      (.ite (Expr.op (O := SrcOO) CKAOp.eqT (.pair (.fst .v0) tnE)) (.some (.snd .v0)) .none))
      (fun _ _ => True) 3250000 := by
  let EntT : Ty SrcS := .prod (.base .t) (.prod (.opt (.base .sig)) (.base .k))
  refine (liftReE_caseOpt (Qa := fun _ _ => True) (Q := fun _ _ => True) (Bbody := 3250000) htbl
    (fun _ _ _ _ => trivial) ((pPure (Γ := Γ) .none) <~T (Nat.zero_le _)) ?_) <~T (Nat.zero_add _).le
  have hEq := pOpAux (Γ := EntT :: Γ) .eqT (pPair (pPure (Γ := EntT :: Γ) (.fst .v0)) htn) hEqT
  exact (liftReE_ite (Bbody := 0) (Q := fun _ _ => True) hEq
    (pPure (Γ := EntT :: Γ) (.some (.snd .v0))) (pPure (Γ := EntT :: Γ) .none)).conseq
    (fun ρ hp => by simp +zetaDelta only [AuxEqFn, get_auxVar_cons]; exact hAux _ hp.1)
    (fun _ _ _ _ => trivial) (by omega)

private theorem pRealPartyE {Γ : List (Ty SrcS)} {P : Env (pCtx Γ) → Prop}
    {Qvp : Env (pCtx Γ) → pTy pVpT → Prop} {vpE : Expr SrcOO Γ pVpT} {σE : Expr SrcOO Γ (.base .sig)}
    (hvpNo : ExprOps (fun _ => False) vpE) (hσNo : ExprOps (fun _ => False) σE)
    (hvpFit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr PrngM vpE) ρ)
    (hσFit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr PrngM σE) ρ)
    (hvpQ : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Qvp ρ ((compilePureAuxExpr PrngM vpE).eval ρ)) :
    SOK_E P (realPartyE vpE (vpΓ vpE) σE (vpVS vpE) (vpVR vpE))
      (fun ρ ps => ∃ vp0, Qvp ρ vp0 ∧ psSameShapeAsPrngVp ps vp0) 0 :=
  pNoOps _ (by simp [realPartyE, vpMk, vpId, vpVS, vpVR, vpΓ, vpTcur, vpTcurNat, ExprOps, Expr.v0, hvpNo, hσNo])
    (fun ρ hp hρ => by
      simp [realPartyE, vpMk, vpId, vpVS, vpVR, vpΓ, vpTcur, vpTcurNat, compilePureAuxExpr,
        exprFitsW, Expr.v0, hvpFit ρ hp hρ, hσFit ρ hp hρ])
    (fun ρ hp hρ => ⟨(compilePureAuxExpr PrngM vpE).eval ρ, hvpQ ρ hp hρ, rfl, rfl⟩)

private theorem pRevealRetSome {Γ : List (Ty SrcS)} {hsT : Ty SrcS} {P : Env (pCtx Γ) → Prop}
    {Qvp : Env (pCtx Γ) → pTy pVpT → Prop} {Qhs : Env (pCtx Γ) → pTy hsT → Prop}
    {vpE : Expr SrcOO Γ pVpT} {σE : Expr SrcOO Γ (.base .sig)} {hE : Expr SrcOO Γ hsT}
    (hvpNo : ExprOps (fun _ => False) vpE) (hσNo : ExprOps (fun _ => False) σE)
    (hvpFit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr PrngM vpE) ρ)
    (hσFit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr PrngM σE) ρ)
    (hvpQ : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Qvp ρ ((compilePureAuxExpr PrngM vpE).eval ρ))
    (hh : SOK_E P hE Qhs 0) :
    SOK_C P (.ret (.pair (.some (realPartyE vpE (vpΓ vpE) σE (vpVS vpE) (vpVR vpE))) hE))
      (fun ρ (y : Option (pTy pPsT) × pTy hsT) =>
        (∀ ps, y.1 = some ps → ∃ vp0, Qvp ρ vp0 ∧ psSameShapeAsPrngVp ps vp0) ∧ Qhs ρ y.2) 0 :=
  (pRet (pPair (pSome (pRealPartyE (vpE := vpE) (σE := σE) hvpNo hσNo hvpFit hσFit hvpQ)) hh)).conseq
    (fun _ h => h) (fun _ _ _ ⟨⟨_, hps, hl⟩, hh'⟩ =>
      ⟨fun _ h => by rw [hl] at h; cases Option.some.inj h; exact hps, hh'⟩) le_rfl

private theorem pRecvRetSome {Γ : List (Ty SrcS)} {hsT : Ty SrcS} {P : Env (pCtx Γ) → Prop}
    {Qγ : Env (pCtx Γ) → pTy (.base .γ : Ty SrcS) → Prop}
    {Qσ : Env (pCtx Γ) → pTy (.opt (.base .sig) : Ty SrcS) → Prop}
    {Qhs : Env (pCtx Γ) → pTy hsT → Prop} {γE : Expr SrcOO Γ (.base .γ)}
    {σE : Expr SrcOO Γ (.opt (.base .sig))} {rsE : Expr SrcOO Γ (.base .rs)} {hE : Expr SrcOO Γ hsT}
    {Bγ Bσ Brs Bh : ℕ} (hγ : SOK_E P γE Qγ Bγ) (hσ : SOK_E P σE Qσ Bσ)
    (hrs : SOK_E P rsE (fun _ rs => shiftedRsInitPost rs) Brs) (hh : SOK_E P hE Qhs Bh) :
    SOK_C P (.ret (.pair (.some (.some (.pair γE (.pair σE rsE)))) hE))
      (fun ρ (y : Option (Option ((ckaStT (ℓ := ℓ) (Pt := Pt)).denote × Option (BitVec 256) ×
          fsR_den)) × pTy hsT) => (∀ res, y.1 = some (some res) → shiftedRsInitPost res.2.2) ∧ Qhs ρ y.2)
      (Bγ + (Bσ + Brs) + Bh) :=
  (pRet (pPair (pSome (pSome (pPair hγ (pPair hσ hrs)))) hh)).conseq
    (fun _ h => h)
    (fun _ _ _ ⟨⟨_, ⟨_, ⟨_, _, hrs'⟩, rfl⟩, hl⟩, hh'⟩ =>
      ⟨fun _ hres => by rw [hl] at hres; cases Option.some.inj (Option.some.inj hres); exact hrs', hh'⟩)
    le_rfl

private theorem pCkaRecvInit {Γ : List (Ty SrcS)} {hsT : Ty SrcS} {P : Env (pCtx Γ) → Prop}
    {Qhs : Env (pCtx Γ) → pTy hsT → Prop} (bc : PrngBaseCerts (A := A) (Wd := Wd) idOf B0)
    (hAux : ∀ ρ, P ρ → AuxEq Γ ρ) {γtE : Expr SrcOO Γ (.prod (.base .γ) (.base .t))}
    {σE : Expr SrcOO Γ (.opt (.base .sig))} {kE : Expr SrcOO Γ (.base .k)} {hE : Expr SrcOO Γ hsT}
    {Bγt Bσ Bk Bh : ℕ} (hγt : SOK_E P γtE (fun _ _ => True) Bγt)
    (hσ : SOK_E P σE (fun _ _ => True) Bσ) (hk : SOK_E P kE (fun _ _ => True) Bk)
    (hh : SOK_E P hE Qhs Bh) :
    SOK_C P (.ret (.pair (.some (.some (.pair (.fst (Expr.op (O := SrcOO) .ckaReceive γtE))
      (.pair σE (Expr.op (O := SrcOO) .fsInitReceiver kE))))) hE))
      (fun ρ (y : Option (Option ((ckaStT (ℓ := ℓ) (Pt := Pt)).denote × Option (BitVec 256) ×
          fsR_den)) × pTy hsT) => (∀ res, y.1 = some (some res) → shiftedRsInitPost res.2.2) ∧ Qhs ρ y.2)
      (Bγt + 3200000 + (Bσ + Bk) + Bh) := by
  have hR := pureAux_op (w := w) (enc := aEnc ℓ Pt) (I := prngTargetIface ℓ Pt) (hw0 := hw0)
    (A := A) (Wd := Wd) PrngM .ckaReceive hγt (fun ρ _ hp _ => hAux ρ hp) bc.ckaReceive
  have hFR := (pureAux_op (w := w) (enc := aEnc ℓ Pt) (I := prngTargetIface ℓ Pt) (hw0 := hw0)
    (A := A) (Wd := Wd) PrngM .fsInitReceiver hk (fun ρ _ hp _ => hAux ρ hp) bc.fsInitReceiver).conseq
    (fun _ h => h) (fun _ _ _ ⟨_, _, hy⟩ => hy) le_rfl
  exact (pRecvRetSome (pFst hR) hσ hFR hh) <~ (by omega)

private theorem pRecvChallPrf {Γ : List (Ty SrcS)} {hsT : Ty SrcS} {P : Env (pCtx Γ) → Prop}
    {Qhs : pTy hsT → Prop} (bc : PrngBaseCerts (A := A) (Wd := Wd) idOf B0)
    (hAux : ∀ ρ, P ρ → AuxEq Γ ρ) (γtE : Expr SrcOO Γ (.prod (.base .γ) (.base .t)))
    (γtE2 : Expr SrcOO (.prod (.base .sig) (.base .k) :: .opt (.prod (.base .sig) (.base .k)) :: Γ)
      (.prod (.base .γ) (.base .t)))
    (hE1 : Expr SrcOO (.opt (.prod (.base .sig) (.base .k)) :: Γ) hsT)
    (hE2 : Expr SrcOO (.prod (.base .sig) (.base .k) :: .opt (.prod (.base .sig) (.base .k)) :: Γ) hsT)
    (hγt : SOK_E (AuxEq Γ) γtE (fun _ _ => True) 0)
    (hγt2 : SOK_E (AuxEq (.prod (.base .sig) (.base .k) :: .opt (.prod (.base .sig) (.base .k)) :: Γ))
      γtE2 (fun _ _ => True) 0)
    (hh1 : SOK_E (fun ρ => P (envTl ρ)) hE1 (fun _ h => Qhs h) 0)
    (hh2 : SOK_E (fun ρ => P (envTl (envTl ρ))) hE2 (fun _ h => Qhs h) 0) :
    SOK_C P
      (.bind (.query (I := SrcII) .challPrf (.snd (Expr.op (O := SrcOO) .ckaReceive γtE)))
        (.caseOpt .v0 (.ret (.pair .none hE1))
          (.ret (.pair (.some (.some (.pair (.fst (Expr.op (O := SrcOO) .ckaReceive γtE2))
            (.pair (.some (.fst .v0)) (Expr.op (O := SrcOO) .fsInitReceiver (.snd .v0))))))
            hE2))))
      (fun _ (y : Option (Option ((ckaStT (ℓ := ℓ) (Pt := Pt)).denote × Option (BitVec 256) ×
          fsR_den)) × pTy hsT) =>
        (∀ res, y.1 = some (some res) → shiftedRsInitPost res.2.2) ∧ Qhs y.2)
      10600000 := by
  have hR1 := pOpAuxT .ckaReceive hγt bc.ckaReceive
  let Qr : Env (pCtx Γ) → pTy (.prod (.opt (.opt (.prod (.base .γ) (.prod (.opt (.base .sig))
      (.base .rs))))) hsT : Ty SrcS) → Prop :=
    fun _ y => (∀ res, y.1 = some (some res) → shiftedRsInitPost res.2.2) ∧ Qhs y.2
  have hNone : SOK_C (fun ρ => P (envTl ρ)) (.ret (.pair .none hE1)) (fun ρ y => Qr (envTl ρ) y) 3200000 := by
    dsimp only [Qr]
    exact pRetNoneH2 (Γ := .opt (.prod (.base .sig) (.base .k)) :: Γ) (hE := hE1) hh1
  refine pBindOpt (Q := Qr) (Bbody := 3200000)
    ((pQuery (Barg := 3200000) (Bq := 4200000) bc.hw64 .challPrf ((pSnd hR1) <~T (by omega))
      bc.hWq).conseq hAux (fun _ _ _ h => h) le_rfl) hNone ?_ (by omega)
  let G2 : List (Ty SrcS) :=
    .prod (.base .sig) (.base .k) :: .opt (.prod (.base .sig) (.base .k)) :: Γ
  dsimp only [Qr]
  exact (pCkaRecvInit (Γ := G2) (P := fun ρ' => P (envTl (envTl ρ'))) bc
    (fun ρ hp => by rcases ρ with _ | ⟨_, _ | ⟨_, r⟩⟩; exact hAux r hp)
    (hγt2.conseq (fun ρ hp => by rcases ρ with _ | ⟨_, _ | ⟨_, r⟩⟩; exact hAux r hp) (fun _ _ _ h => h) le_rfl)
    (pPure (Γ := G2) (.some (.fst .v0))) (pPure (Γ := G2) (.snd .v0)) hh2) <~ (by omega)

private theorem prngProcessCorrC_ok (hw64 : 64 ≤ w) {Γ : List (Ty SrcS)} {P : Env (pCtx Γ) → Prop}
    {ikOptE : Expr SrcOO Γ (.opt (.base .i))} {Bik : ℕ} (hik : SOK_E P ikOptE (fun _ _ => True) Bik)
    (hWq : ∀ g x, Wd.q (.inr (.inr g)) x ≤ 4200000) :
    SOK_C P (prngProcessCorrC ikOptE) (fun _ _ => True) (Bik + 8400000) := by
  let G1 : List (Ty SrcS) := (.base .k : Ty SrcS) :: .opt (.base .k) :: Γ
  dsimp only [prngProcessCorrC]
  refine pBindOptN (Bbody := 4200000) (pQuery hw64 .process hik hWq) ?_ (by omega)
  exact pBindOptRet (Γ := G1) (pQuery hw64 .corr (pUnit (Γ := G1)) hWq)
    (.some (.pair (.some .v0) .v2)) (by omega)

private theorem rootPRNGC_ok (mo : Mode) (htStar : Fits w mo.tStar) (htH : Fits w mo.tH)
    (bc : PrngBaseCerts (A := A) (Wd := Wd) idOf B0) {Γ : List (Ty SrcS)} {P : Env (pCtx Γ) → Prop}
    {tE : Expr SrcOO Γ .nat} {ikE : Expr SrcOO Γ (.base .i)} {σvE : Expr SrcOO Γ (.opt (.base .sig))}
    {Bik : ℕ} (ht : SOK_E P tE (fun _ _ => True) 0) (hik : SOK_E P ikE (fun _ _ => True) Bik)
    (hσ : SOK_E P σvE (fun _ _ => True) 0) (hAux : ∀ ρ, P ρ → AuxEq Γ ρ) :
    SOK_C P (rootPRNGC mo tE ikE σvE) (fun _ _ => True) (Bik + 12700000) := by
  let S3 : Ty SrcS := .prod .nat (.prod (.base .i) (.opt (.base .sig)))
  dsimp only [rootPRNGC]
  refine (pBind (Bk := 12700000) (pRet (pPair ht (pPair hik hσ))) ?_) <~ (by omega)
  refine pIte0 (Bbody := 12700000) (pf (.lt (.nat mo.tStar) (.fst .v0)), htStar) ?_ ?_
  · refine pCaseOpt0 (Bbody := 12700000) (pPure (Γ := S3 :: Γ) (.snd (.snd .v0))) (pRetNone (Γ := S3 :: Γ)) ?_
    have hUp := pOpAux (Γ := .base .sig :: S3 :: Γ) .prngUp
      (pPure (Γ := .base .sig :: S3 :: Γ) (.pair .v0 (.fst (.snd .v1)))) bc.prngUp
    exact (pRet (pSome (pPair (pSome (pFst hUp)) (pSnd hUp)))).conseq
      (fun _ hp => by aux_cons hAux _ hp.1) (fun _ _ _ _ => trivial) (by omega)
  · refine pIte0 (Bbody := 12700000) (pf (.eqN (.fst .v0) (.nat mo.tStar)), htStar) ?_ ?_
    · refine pIte0 (Bbody := 12700000) (pf (.and (.bool mo.tL.isSome) (.eqN (.fst .v0) (.nat mo.tH))), htH) ?_ ?_
      · refine pBindOptN (Bbody := 4200000) (B := 12700000)
          (pQuery bc.hw64 .challPrng (pPure (Γ := S3 :: Γ) .none) bc.hWq) ?_ (by omega)
        let Gk := (.base .k : Ty SrcS) :: .opt (.base .k) :: S3 :: Γ
        exact pBindOptRet (B := 4200000) (pQuery bc.hw64 .corr (pUnit (Γ := Gk)) bc.hWq)
          (.some (.pair (.some .v0) .v2)) (by omega)
      · exact pBindOptRet (B := 12700000)
          (pQuery bc.hw64 .challPrf (pPure (Γ := S3 :: Γ) (.fst (.snd .v0))) bc.hWq)
          (.some (.pair (.some (.fst .v0)) (.snd .v0))) (by omega)
    · refine pIte0 (Bbody := 12700000) (pf (.and (.bool mo.tL.isSome) (.eqN (.fst .v0) (.nat mo.tH))), htH) ?_ ?_
      · exact pBindOptRet (B := 12700000)
          (pQuery bc.hw64 .process (pPure (Γ := S3 :: Γ) .none) bc.hWq)
          (.some (.pair .none .v0)) (by omega)
      · exact pIte0 (Bbody := 12700000) (pf (.and (.bool mo.tL.isSome) (.lt (.fst .v0) (.nat mo.tH))), htH)
          ((prngProcessCorrC_ok bc.hw64 (pPure (Γ := S3 :: Γ) (.some (.fst (.snd .v0)))) bc.hWq) <~
            (by omega))
          (pBindOptRet (B := 12700000)
            (pQuery bc.hw64 .process (pPure (Γ := S3 :: Γ) (.some (.fst (.snd .v0)))) bc.hWq)
            (.some (.pair .none .v0)) (by omega))

private theorem abortedPartiesE_ok {Γ : List (Ty SrcS)} {P : Env (pCtx Γ) → Prop}
    {γAE γBE : Expr SrcOO Γ (.base .γ)} {BγA BγB : ℕ}
    (hγA : SOK_E P γAE (fun _ _ => True) BγA) (hγB : SOK_E P γBE (fun _ _ => True) BγB) :
    SOK_E P (abortedPartiesE γAE γBE)
      (fun _ (p : pTy pVpT × pTy pVpT) => PrngVpInv 0 0 0 p.1 ∧ PrngVpInv 0 0 0 p.2) (BγA + BγB) := by
  have mk : ∀ (p : Party) {γE : Expr SrcOO Γ (.base .γ)} {Bγ : ℕ},
      SOK_E P γE (fun _ _ => True) Bγ →
      SOK_E P (vpMk (.bool (partyEnc p)) .none .none (.tconst .none) γE .none (.nat 0))
        (fun _ vp => PrngVpInv 0 0 0 vp) Bγ := fun p {_ _} hγ =>
    (pPair (pPure (Γ := Γ) (.bool (partyEnc p)))
      (pPair (pPure (Γ := Γ) .none) (pPair pNone
        (pPair pTconstNone (pPair hγ (pPair (pPure (Γ := Γ) .none)
          (pNat 0 (Nat.two_pow_pos w)))))))).conseq (fun _ h => h)
      (fun _ vp _ ⟨_, _, hvs, hvr, _, _, htc⟩ =>
        ⟨(fun _ h => by rw [hvs] at h; cases h),
         (fun k _ hk => by have hn := congrFun hvr k; rw [hn] at hk; cases hk),
         (fun k _ => congrFun hvr k), by rw [htc],
         by rw [htc, hvr]; exact le_rfl⟩) (by omega)
  exact pPair (mk .A hγA) (mk .B hγB)

private theorem mkPartiesE_ok {Γ : List (Ty SrcS)} {P : Env (pCtx Γ) → Prop}
    {γAE γBE : Expr SrcOO Γ (.base .γ)} {σE : Expr SrcOO Γ (.opt (.base .sig))}
    {ssE : Expr SrcOO Γ (.base .ss)} {rsE : Expr SrcOO Γ (.base .rs)} {BγA BγB Bσ Bss Brs : ℕ}
    (hγA : SOK_E P γAE (fun _ _ => True) BγA) (hγB : SOK_E P γBE (fun _ _ => True) BγB)
    (hσ : SOK_E P σE (fun _ _ => True) Bσ)
    (hss : SOK_E P ssE (fun _ ss => shiftedSsInitPost ss) Bss)
    (hrs : SOK_E P rsE (fun _ rs => shiftedRsInitPost rs) Brs) :
    SOK_E P (mkPartiesE γAE γBE σE ssE rsE)
      (fun _ (p : pTy pVpT × pTy pVpT) => PrngVpInv 0 0 0 p.1 ∧ PrngVpInv 0 0 0 p.2)
      (BγA + BγB + Bσ + Bss + Brs) := by
  have h0fit : Fits w 0 := Nat.two_pow_pos w
  let S5 : Ty SrcS := .prod (.base .γ) (.prod (.base .γ) (.prod (.opt (.base .sig)) (.prod (.base .ss) (.base .rs))))
  dsimp only [mkPartiesE]
  refine (liftReE_letE (w := w) (enc := aEnc ℓ Pt) (I := prngTargetIface ℓ Pt) (hw0 := hw0) (A := A)
    (Wd := Wd) (Bb := 0)
    (pPair hγA (pPair hγB (pPair hσ (pPair hss hrs)))) ?_) <~ (by omega)
  refine pNoOps (A := A) (Wd := Wd) (idOf := idOf) (B0 := B0) (Γ := S5 :: Γ) (t := .prod pVpT pVpT)
    (Q := fun _ (p : pTy pVpT × pTy pVpT) => PrngVpInv 0 0 0 p.1 ∧ PrngVpInv 0 0 0 p.2) _ ?_ ?_ ?_
  · simp [vpMk, ExprOps, Expr.v0]
  · intro _ _ _; simp [vpMk, compilePureAuxExpr, exprFitsW, Expr.v0, h0fit]
  · intro ρ hp _
    rcases ρ with _ | ⟨⟨_, _, _, ss0, rs0⟩, _⟩; rcases hp with ⟨_, _, _, _, hss0, hrs0⟩
    dsimp only [envHd] at hss0 hrs0
    simp only [vpMk, compilePureAuxExpr, Expr.eval, Expr.v0, ReductionDsl.MacroLift.mapVarAux,
      Env.get_cons_zero] at hss0 hrs0 ⊢
    refine ⟨⟨(fun _ h => nomatch h), (fun k rs hk => by
        dsimp only [Function.update] at hk; by_cases hk0 : k = 0 <;> simp [hk0] at hk
        subst hk0; cases hk; exact ⟨by rw [hrs0.1]; norm_num, by rw [hrs0.2]; exact le_rfl,
          fun _ h => by rw [hrs0.2] at h; nomatch h⟩),
      (fun k hk => by dsimp only; simp [Nat.ne_of_gt (show k > 0 from hk)]), le_rfl,
      by exact (vrSkippedSum_zero_init _ fun _ h => by
          simp only [↓reduceIte, Option.some.injEq] at h; exact h ▸ hrs0.2).le⟩,
      ⟨(fun ss h => by cases Option.some.inj h; exact Nat.le_of_eq hss0),
       (fun _ _ h => nomatch h), (fun _ _ => rfl), le_rfl, le_rfl⟩⟩

private theorem cGsInitPair_ok {RecOK : pTy pRecT → Prop} (maxAccCap : ℕ) {Γ : List (Ty SrcS)}
    {P : Env (pCtx Γ) → Prop} {pE : Expr SrcOO Γ (.prod pVpT pVpT)} {bE : Expr SrcOO Γ .bool}
    {Bp Bb : ℕ} (hp : SOK_E P pE (fun _ (p : pTy pVpT × pTy pVpT) => PrngVpInv 0 0 0 p.1 ∧ PrngVpInv 0 0 0 p.2) Bp)
    (hb : SOK_E P bE (fun _ _ => True) Bb) :
    SOK_E P (cGsInitE (.fst pE) (.snd pE) bE)
      (fun _ g => GsOK (fSortCKA ℓ Pt) 0 0 maxAccCap 0 (PrngVpInv 0 0 0) RecOK g)
      (Bp + Bp + Bb) := by
  have h0fit : Fits w 0 := Nat.two_pow_pos w
  dsimp only [cGsInitE, CryptoGames.SM.Engine.cGsMk]
  refine (pPair (pPair ((pFst hp).conseq (fun _ h => h) (fun _ _ _ ⟨_, h, he⟩ => he ▸ h.1) le_rfl)
      ((pSnd hp).conseq (fun _ h => h) (fun _ _ _ ⟨_, h, he⟩ => he ▸ h.2) le_rfl))
    (pPair hb (pNoOps _ (Q := fun _ t => t = ((false : Bool), ((0 : ℕ), (0 : ℕ)), ((0 : ℕ), (0 : ℕ)),
        (none : Option ℕ), ([] : List (pTy pRecT)), ([] : List (Bool × ℕ × ℕ)),
        ((fun (_ : ℕ) (_ : ℕ) => false), (fun (_ : ℕ) (_ : ℕ) => false)),
        ((fun (_ : ℕ) => (0 : ℕ)), (fun (_ : ℕ) => (0 : ℕ))), ([] : List ℕ),
        ([] : List (Bool × ℕ))))
      (by simp [ExprOps]) (fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, h0fit])
      (fun _ _ _ => by simp [compilePureAuxExpr, Expr.eval])))).conseq
    (fun _ h => h) (fun _ g _ ⟨⟨hA, hB⟩, _, ht⟩ => by
      have hge : g = ((g.1.1, g.1.2), g.2.1, false, (0, 0), (0, 0), none, [], [],
        (fun _ _ => false, fun _ _ => false), (fun _ => 0, fun _ => 0), [], []) :=
        Prod.ext (Prod.ext rfl rfl) (Prod.ext rfl ht)
      rw [hge]; exact gsOK_init g.1.1 g.1.2 g.2.1 hA hB) (by omega)

private theorem initPrngArms_none {Γ : List (Ty SrcS)} {t0 : Ty SrcS} {RecOK : pTy pRecT → Prop}
    (maxAccCap : ℕ) (bc : PrngBaseCerts (A := A) (Wd := Wd) idOf B0) :
    let G := t0 :: .base .kc :: .bool :: Γ
    SOK_E (AuxEq G)
      (cGsInitE (vpT := pVpT)
        (.fst (abortedPartiesE (Expr.op (O := SrcOO) .ckaInitA .v1)
          (Expr.op (O := SrcOO) .ckaInitB .v1)))
        (.snd (abortedPartiesE (Expr.op (O := SrcOO) .ckaInitA .v1)
          (Expr.op (O := SrcOO) .ckaInitB .v1))) .v2)
      (fun _ g => GsOK (fSortCKA ℓ Pt) 0 0 maxAccCap 0 (PrngVpInv 0 0 0) RecOK g) 12600000 := by
  intro G
  have hAb := abortedPartiesE_ok
    ((pOpAuxT (Γ := G) .ckaInitA (pPure .v1) bc.ckaInitA) <~T (Nat.zero_add _).le)
    ((pOpAuxT (Γ := G) .ckaInitB (pPure .v1) bc.ckaInitB) <~T (Nat.zero_add _).le)
  exact (cGsInitPair_ok (RecOK := RecOK) maxAccCap hAb (pPure .v2)) <~ (by omega)

private theorem initPrngArms_some {Γ : List (Ty SrcS)} {t0 : Ty SrcS} {RecOK : pTy pRecT → Prop}
    (maxAccCap : ℕ) (bc : PrngBaseCerts (A := A) (Wd := Wd) idOf B0) :
    let G := (.prod (.opt (.base .sig)) (.base .k) : Ty SrcS) :: t0 :: .base .kc :: .bool :: Γ
    SOK_E (AuxEq G)
      (cGsInitE (vpT := pVpT)
        (.fst (mkPartiesE (Expr.op (O := SrcOO) .ckaInitA .v2) (Expr.op (O := SrcOO) .ckaInitB .v2)
          (.fst .v0) (Expr.op (O := SrcOO) .fsInitSender (.snd .v0))
          (Expr.op (O := SrcOO) .fsInitReceiver (.snd .v0))))
        (.snd (mkPartiesE (Expr.op (O := SrcOO) .ckaInitA .v2) (Expr.op (O := SrcOO) .ckaInitB .v2)
          (.fst .v0) (Expr.op (O := SrcOO) .fsInitSender (.snd .v0))
          (Expr.op (O := SrcOO) .fsInitReceiver (.snd .v0)))) .v3)
      (fun _ g => GsOK (fSortCKA ℓ Pt) 0 0 maxAccCap 0 (PrngVpInv 0 0 0) RecOK g) 12600000 := by
  intro G
  have hMk := mkPartiesE_ok
    (pOpAuxT (Γ := G) .ckaInitA (pPure .v2) bc.ckaInitA)
    (pOpAuxT (Γ := G) .ckaInitB (pPure .v2) bc.ckaInitB)
    (pPure (.fst .v0))
    ((pOpAux (Γ := G) .fsInitSender (pPure (.snd .v0)) bc.fsInitSender).conseq
      (fun _ h => h) (fun _ _ _ ⟨_, _, hy⟩ => hy) le_rfl)
    ((pOpAux (Γ := G) .fsInitReceiver (pPure (.snd .v0)) bc.fsInitReceiver).conseq
      (fun _ h => h) (fun _ _ _ ⟨_, _, hy⟩ => hy) le_rfl)
  exact (cGsInitPair_ok (RecOK := RecOK) maxAccCap hMk (pPure .v3)) <~ (by omega)

/-- **`initPRNGEStateC` `SessOK` certificate** (`28,400,006` work). -/
theorem initPRNGEStateC_sessOK (mo : Mode) (htStar : Fits w mo.tStar) (htH : Fits w mo.tH)
    {RecOK : pTy pRecT → Prop} (maxAccCap : ℕ) (bc : PrngBaseCerts (A := A) (Wd := Wd) idOf B0)
    {Γ : List (Ty SrcS)} {P : Env (pCtx Γ) → Prop} {bE : Expr SrcOO Γ .bool}
    (hAux : ∀ ρ, P ρ → AuxEq Γ ρ) (hb : SOK_E P bE (fun _ _ => True) 0) :
    SOK_C P (initPRNGEStateC mo bE)
      (fun _ (es : pTy prngEsTy) => GsOK (fSortCKA ℓ Pt) 0 0 maxAccCap 0 (PrngVpInv 0 0 0) RecOK es.1)
      28400006 := by
  let GK : List (Ty SrcS) := (.base .kc : Ty SrcS) :: .bool :: Γ
  dsimp only [initPRNGEStateC, esMk]
  refine (pBind (Bk := 28400006) (pRet hb) (pBind (Bk := 28400000)
    (pSampBV bc.hw64 .kc (.inr (.inl rfl)) bc.hWSamp)
    (pBind (Bk := 12600000)
      ((rootPRNGC_ok mo htStar htH bc
        ((pNat (Γ := GK) 0 (Nat.two_pow_pos w)) <~T le_rfl)
        ((pOpAuxT (Γ := GK) .lamI (pUnit (Γ := GK)) bc.lamI) <~T (Nat.zero_add _).le)
        (pPure (Γ := GK) .none) (fun _ h => h)).conseq
        (fun ρ hp => by simp +zetaDelta only [AuxEqFn, get_auxVar_cons]; exact hAux _ hp.1.1)
        (fun _ _ _ h => h) le_rfl)
      (pCaseOpt0 (Bbody := 12600000) (pPure .v0)
        ((pRet (pPair (initPrngArms_none (RecOK := RecOK) maxAccCap bc)
          (pPure (.pair (.tconst .none) (.bool true))))).conseq
          (fun ρ hp => by simp +zetaDelta only [AuxEqFn, get_auxVar_cons]; exact hAux _ hp.1.1.1)
          (fun _ _ _ h => h.1) (by omega))
        ((pRet (pPair (initPrngArms_some (RecOK := RecOK) maxAccCap bc)
          (pPure (.pair (.tconst .none) (.bool false))))).conseq
          (fun ρ hp => by simp +zetaDelta only [AuxEqFn, get_auxVar_cons]; exact hAux _ hp.1.1.1)
          (fun _ _ _ h => h.1) (by omega)))))) <~ (by omega)

private theorem prngStartSendC_ok (mo : Mode) (htStar : Fits w mo.tStar) (htH : Fits w mo.tH)
    (bc : PrngBaseCerts (A := A) (Wd := Wd) idOf B0) {Γ : List (Ty SrcS)} {P : Env (pCtx Γ) → Prop}
    {hE : Expr SrcOO Γ pHsT} {ctxE : Expr SrcOO Γ (cGsTy pVpT)} {pE : Expr SrcOO Γ .bool}
    {tE : Expr SrcOO Γ .nat} {γE : Expr SrcOO Γ (.base .γ)} {σvE : Expr SrcOO Γ (.opt (.base .sig))}
    {rE : Expr SrcOO Γ (.opt (.base .ccoins))}
    (hAux : ∀ ρ, P ρ → AuxEq Γ ρ) (hh : SOK_E P hE (fun _ _ => True) 0)
    (ht : SOK_E P tE (fun _ _ => True) 0) (hγ : SOK_E P γE (fun _ _ => True) 0)
    (hσ : SOK_E P σvE (fun _ _ => True) 0) (hr : SOK_E P rE (fun _ _ => True) 0) :
    SOK_C P (prngStartSendC mo hE ctxE pE tE γE σvE rE)
      (fun _ (y : Option ((ckaStT (ℓ := ℓ) (Pt := Pt)).denote × Pt × Option (BitVec 256) ×
          fsS_den) × pTy pHsT) => ∀ res, y.1 = some res → shiftedSsInitPost res.2.2.2) 50700006 := by
  let S5 : Ty SrcS := .prod pHsT (.prod .nat (.prod (.base .γ) (.prod (.opt (.base .sig)) (.opt (.base .ccoins)))))
  let Stp : Ty SrcS := .prod (.opt (.base .sig)) (.base .k)
  dsimp only [prngStartSendC]
  refine (pBind (Bk := 50700006) (pRet (pPair hh (pPair ht (pPair hγ (pPair hσ hr)))))
    (pBind (Bk := 50700000) (pCaseOpt0 (Bbody := 6) (pPure (Γ := S5 :: Γ) (.snd (.snd (.snd (.snd .v0)))))
        (pSampBV bc.hw64 .ccoins (.inr (.inr (.inl rfl))) bc.hWSamp) (pRetPure .v0)) ?_)) <~ (by omega)
  have hSend1 := pOpAuxT (Γ := .base .ccoins :: S5 :: Γ) .ckaSend
    (pPure (.pair (.fst (.snd (.snd .v1))) .v0)) bc.ckaSend
  refine pBind (Bk := 28500000)
    ((rootPRNGC_ok mo htStar htH bc (pPure (.fst (.snd .v1))) ((pSnd (pSnd hSend1)) <~T le_rfl)
      (pPure (.fst (.snd (.snd (.snd .v1))))) (fun _ h => h)).conseq
      (fun ρ hp => by simp +zetaDelta only [AuxEqFn, get_auxVar_cons]; exact hAux _ hp.1.1) (fun _ _ _ h => h) le_rfl)
    (pCaseOpt0 (Bbody := 28500000) (pPure .v0)
      ((pRet (pPair pNone (pPure (.fst .v2)))).conseq (fun _ h => h)
        (fun _ _ _ hy _ hres => by rw [hy.1] at hres; cases hres) (Nat.zero_le _)) ?_)
  have hSend2 := pOpAuxT (Γ := Stp :: .opt Stp :: .base .ccoins :: S5 :: Γ) .ckaSend
    (pPure (.pair (.fst (.snd (.snd .v3))) .v2)) bc.ckaSend
  have hFS := (pOpAux (Γ := Stp :: .opt Stp :: .base .ccoins :: S5 :: Γ) .fsInitSender
    (pPure (.snd .v0)) bc.fsInitSender).conseq (fun _ h => h) (fun _ _ _ ⟨_, _, hy⟩ => hy) le_rfl
  exact (pRet (pPair (pSome (pPair (pFst hSend2)
      (pPair (pFst (pSnd hSend2)) (pPair (pPure (.fst .v0)) hFS))))
    (pTset (pPure (.fst .v3)) (pPure (.fst (.snd .v3)))
      (pSome (pPair (pFst (pSnd hSend2))
        (pPair (pPure (.fst .v0)) (pPure (.snd .v0)))))))).conseq
    (fun ρ hp => by simp +zetaDelta only [AuxEqFn, get_auxVar_cons]; exact hAux _ hp.1.1.1)
    (fun _ _ _ ⟨⟨_, ⟨_, _, _, hss⟩, hl⟩, _⟩ _ hres => by
      rw [hl] at hres; cases Option.some.inj hres; exact hss) (by omega)

private theorem prngStartRecvC_ok (mo : Mode) (htStar : Fits w mo.tStar)
    (bc : PrngBaseCerts (A := A) (Wd := Wd) idOf B0) {Γ : List (Ty SrcS)} {P : Env (pCtx Γ) → Prop}
    {hE : Expr SrcOO Γ pHsT} {ctxE : Expr SrcOO Γ (cGsTy pVpT)} {pE : Expr SrcOO Γ .bool}
    {tE : Expr SrcOO Γ .nat} {γE : Expr SrcOO Γ (.base .γ)} {σvE : Expr SrcOO Γ (.opt (.base .sig))}
    {tnE : Expr SrcOO Γ (.base .t)} (hAux : ∀ ρ, P ρ → AuxEq Γ ρ)
    (hh : SOK_E P hE (fun _ _ => True) 0) (ht : SOK_E P tE (fun _ _ => True) 0)
    (hγ : SOK_E P γE (fun _ _ => True) 0) (htn : SOK_E P tnE (fun _ _ => True) 0) :
    SOK_C P (prngStartRecvC mo hE ctxE pE tE γE σvE tnE)
      (fun _ (y : Option (Option ((ckaStT (ℓ := ℓ) (Pt := Pt)).denote × Option (BitVec 256) ×
          fsR_den)) × pTy pHsT) => ∀ res, y.1 = some (some res) → shiftedRsInitPost res.2.2)
      13850000 := by
  let S4 : Ty SrcS := .prod pHsT (.prod .nat (.prod (.base .γ) (.base .t)))
  let CEnt : Ty SrcS := .prod (.opt (.base .sig)) (.base .k)
  dsimp only [prngStartRecvC]
  refine (pBind (Bk := 13850000) (pRet (pPair hh (pPair ht (pPair hγ htn)))) ?_) <~
    (by omega)
  have hHon := pHonestCache (Γ := S4 :: Γ) (P := fun ρ' => P (envTl ρ') ∧ (True ∧ (True ∧ (True ∧ True))))
    (fun _ hp => by aux_cons hAux _ hp.1)
    (pPure (.tget (.fst .v0) (.fst (.snd .v0)))) (pPure (.snd (.snd (.snd .v1)))) bc.eqT
  refine (pCaseOpt (Bbody := 10600000) hHon ?_ ?_) <~ (by omega)
  · refine pIte0 (Bbody := 10600000)
      (pPure (.and (.bool mo.auth) (.eqN (.fst (.snd .v0)) (.nat mo.tStar)))
        (hfit := fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, Expr.v0, htStar])) ?_
      ((pRetSomeNoneH (pPure (.fst .v0))).conseq (fun _ h => h) (fun _ _ _ h => h.1) le_rfl)
    exact (pRecvChallPrf (Qhs := fun _ => True) bc (fun _ hp => by aux_cons hAux _ hp.1)
      (.pair (.fst (.snd (.snd .v0))) (.snd (.snd (.snd .v0))))
      (.pair (.fst (.snd (.snd .v2))) (.snd (.snd (.snd .v2)))) (.fst .v1) (.fst .v2)
      (pPure _) (pPure _) (pPure (.fst .v1)) (pPure (.fst .v2))).conseq
      (fun _ h => h) (fun _ _ _ h => h.1) le_rfl
  · exact (pCkaRecvInit bc (fun _ hp => by aux_cons hAux _ hp.1)
      (pPure (Γ := CEnt :: S4 :: Γ) (.pair (.fst (.snd (.snd .v1))) (.snd (.snd (.snd .v1)))))
      (pPure (Γ := CEnt :: S4 :: Γ) (.fst .v0)) (pPure (Γ := CEnt :: S4 :: Γ) (.snd .v0))
      (pPure (Γ := CEnt :: S4 :: Γ) (.fst .v1))).conseq (fun _ h => h) (fun _ _ _ h => h.1) (by omega)

private theorem prngFsOp_gen (o : CKAOp) {Pre : pTy ((SrcOO).dom o) → Prop}
    {Post : pTy ((SrcOO).dom o) → pTy ((SrcOO).cod o) → Prop} {hsT : Ty SrcS} {Γ : List (Ty SrcS)}
    {P : Env (pCtx Γ) → Prop} {hE : Expr SrcOO Γ hsT} {argE : Expr SrcOO Γ ((SrcOO).dom o)}
    {Qh : Env (pCtx Γ) → pTy hsT → Prop} {Qarg : Env (pCtx Γ) → pTy ((SrcOO).dom o) → Prop} {Bop : ℕ}
    (hAux : ∀ ρ, P ρ → AuxEq Γ ρ) (hh : SOK_E P hE Qh 0) (harg : SOK_E P argE Qarg 0)
    (hPre : ∀ ρ x, P ρ → Qarg ρ x → Pre x)
    (hOp : OpSOK o (fun ρ => Pre (envHd ρ) ∧ envHd (envTl ρ) = (idOf .A, idOf .B))
      (fun ρ y => Post (envHd ρ) y) Bop) :
    SOK_C P (.ret (.pair (.some (Expr.op (O := SrcOO) o argE)) hE) :
        Comp SrcOO SrcII Γ (.prod (.opt ((SrcOO).cod o)) hsT))
      (fun ρ (y : Option (pTy ((SrcOO).cod o)) × pTy hsT) =>
        (∀ res, y.1 = some res → ∃ x, Qarg ρ x ∧ Post x res) ∧ Qh ρ y.2) Bop := by
  have hCall := pureAux_op (w := w) (enc := aEnc ℓ Pt) (I := prngTargetIface ℓ Pt) (hw0 := hw0)
    (A := A) (Wd := Wd) PrngM o harg (fun ρ x hp hq => ⟨hPre ρ x hp hq, hAux ρ hp⟩) hOp
  exact (pRet (pPair (pSome hCall) hh)).conseq (fun _ h => h)
    (fun _ _ _ ⟨⟨_, hv, hl⟩, hh'⟩ =>
      ⟨fun _ hres => by rw [hl] at hres; cases Option.some.inj hres; exact hv, hh'⟩) (by omega)

/-- Polymorphic `commit` `SessOK` certificate (`0` work, shared by `#55` & `#58`). -/
theorem prngCommitGen_sessOK {hsT vpT : Ty SrcS} {Γ : List (Ty SrcS)} {P : Env (pCtx Γ) → Prop}
    {hE : Expr SrcOO Γ hsT} {newE : Expr SrcOO Γ vpT}
    {Qh : Env (pCtx Γ) → pTy hsT → Prop} {Qnew : Env (pCtx Γ) → pTy vpT → Prop}
    (hh : SOK_E P hE Qh 0) (hnew : SOK_E P newE Qnew 0) :
    SOK_C P (.ret (.pair (.some newE) hE))
      (fun ρ (y : Option (pTy vpT) × pTy hsT) =>
        (∀ v, y.1 = some v → Qnew ρ v) ∧ Qh ρ y.2) 0 :=
  (pRet (pPair (pSome hnew) hh)).conseq (fun _ h => h)
    (fun _ _ _ ⟨⟨_, hv, hl⟩, hh'⟩ =>
      ⟨fun _ h => by rw [hl] at h; cases Option.some.inj h; exact hv, hh'⟩) le_rfl

/-- **`prngRevealC` `SessOK` certificate** (`0` work). -/
theorem prngRevealC_sessOK {Γ : List (Ty SrcS)} {P : Env (pCtx Γ) → Prop} {hE : Expr SrcOO Γ pHsT}
    {ctxE : Expr SrcOO Γ (cGsTy pVpT)} {pE : Expr SrcOO Γ .bool} {vpE : Expr SrcOO Γ pVpT}
    {Qh : Env (pCtx Γ) → pTy pHsT → Prop} {Qvp : Env (pCtx Γ) → pTy pVpT → Prop}
    (hh : SOK_E P hE Qh 0) (hvp : SOK_E P vpE Qvp 0) :
    SOK_C P (prngRevealC hE ctxE pE vpE)
      (fun ρ (y : Option (pTy pPsT) × pTy pHsT) =>
        (∀ ps, y.1 = some ps → ∃ vp0, Qvp ρ vp0 ∧ psSameShapeAsPrngVp ps vp0) ∧ Qh ρ y.2) 0 := by
  let S2 : Ty SrcS := .prod pHsT pVpT
  dsimp only [prngRevealC]
  refine (pBind (Bk := 0) (pRet (pPair hh hvp)) ?_) <~ le_rfl
  refine pCaseOpt0 (Bbody := 0) (pPure (Γ := S2 :: Γ) (vpRoot (.snd .v0)))
    (pRetNoneH (pFst0 fun _ hp => hp.2.1)) ?_
  exact pRevealRetSome (A := A) (Wd := Wd) (idOf := idOf) (B0 := B0) (Γ := .base .sig :: S2 :: Γ)
    (vpE := .snd .v1) (σE := .v0) (by simp [ExprOps, Expr.v1]) trivial (fun _ _ _ => trivial)
    (fun _ _ _ => trivial) (fun ρ' hp _ => by rcases ρ' with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; exact hp.2.2)
    (pFst1 fun _ hp => hp.2.1)

/-- **`redPRNGAuthDFShiftedPaperGenProg.finish` `SessOK` certificate** (`0` work). -/
theorem redPRNGShifted_finish_sessOK (L B Δcka qep maxSkip l tStar : ℕ) (authH : Bool)
    (h2 : Fits w 2) (hL : Fits w L) (htStar : Fits w tStar)
    (hsum : Fits w (2 + Δcka) ∧ Fits w ((l - 1) + (2 + Δcka))) :
    SOK_C (fun _ => True)
      (redPRNGAuthDFShiftedPaperGenProg (ckaInitA := _) (ckaInitB := _) (ckaSend := _)
        (ckaReceive := _) (prngInit := _) (prngUp := _) (fsInitSender := _) (fsInitReceiver := _)
        (fsSend := _) (fsReceive := _) (eqT := _) (eqI := _) (eqM := _) (eqE := _) (lam := _)
        (defaultE := _) (sampKR := _) (sampKC := _) (sampCCoins := _) (sampI := _) (sampK := _)
        L B Δcka qep maxSkip l tStar authH).finish (fun _ _ => True) 0 :=
  pRet (authOutE_sessOK (w := w) (enc := aEnc ℓ Pt) (I := prngTargetIface ℓ Pt) (hw0 := hw0)
    (A := A) (Wd := Wd) PrngM (vpT := pVpT) (hsT := pHsT) (Γ := [prngEsTy, .bool]) L (2 + Δcka)
    (⟨true, some (l - 1), tStar⟩ : Mode).policy .v0 (fun _ => True) h2 hL htStar
    (fun _ hx => by cases Option.some.inj hx; exact ⟨lt_of_le_of_lt (Nat.le_add_right _ _) hsum.2, hsum.1, hsum.2⟩)
    (by simp [ExprOps, Expr.v0]) (fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, Expr.v0]))

/-! ### `#58` (`B_prng_u`) Bucket Hooks, `initPRNGBucketHybridEStateC`, & Finish -/

private theorem exprFitsW_optNatLit (tL : Option ℕ) (htL : ∀ x, tL = some x → Fits w x)
    {Γ : List (Ty SrcS)} (ρ : Env (pCtx Γ)) :
    exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr PrngM (optNatLit tL)) ρ := by
  cases tL with | none => trivial | some x => exact htL x rfl

private theorem exprFitsW_postLeakBucketE (tL : Option ℕ) (htL : ∀ x, tL = some x → Fits w x)
    {vpT : Ty SrcS} {Γ : List (Ty SrcS)} (ctxE : Expr SrcOO Γ (cGsTy vpT)) (ρ : Env (pCtx Γ))
    (hctx : exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr PrngM ctxE) ρ) :
    exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr PrngM (postLeakBucketE tL ctxE)) ρ := by
  refine ⟨hctx, ?_⟩
  cases ((compilePureAuxExpr PrngM (CryptoGames.SM.Engine.cGsTL ctxE)).eval ρ) with
  | none => trivial
  | some _ => exact OuterDFEnginePureSOK.exprFitsW_ltOptE (exprFitsW_optNatLit tL htL _) trivial

private theorem postLeakBucketE_ok (tL : Option ℕ) (htL : ∀ x, tL = some x → Fits w x)
    {vpT : Ty SrcS} {Γ : List (Ty SrcS)} {P : Env (pCtx Γ) → Prop}
    {ctxE : Expr SrcOO Γ (cGsTy vpT)} (hctx : SOK_E P ctxE (fun _ _ => True) 0) :
    SOK_E P (postLeakBucketE tL ctxE) (fun _ _ => True) 0 := by
  dsimp only [postLeakBucketE, CryptoGames.SM.Engine.cGsTL]
  exact (liftReE_caseOpt (Qa := fun _ _ => True) (Q := fun _ _ => True) (Bbody := 0)
    (pFst (pSnd (pSnd (pSnd (pSnd (pSnd hctx))))))
    (fun _ _ _ _ => trivial) (pPure (.bool false))
    (pPure (CryptoGames.SM.ltOptE (optNatLit tL) .v0)
      (by cases tL <;> simp [CryptoGames.SM.ltOptE, optNatLit, ExprOps, Expr.v0, Expr.v1])
      (fun _ _ _ => OuterDFEnginePureSOK.exprFitsW_ltOptE (exprFitsW_optNatLit tL htL _) trivial))) <~T
    le_rfl

/-- **`validGuessBucketParPaperE` / `bucketParPaperAuthCfgEC.injectFullE` `SessOK` (`0` work)**. -/
theorem bucketParPaperAuthCfgEC_injectFullE_sessOK (Δbucket : ℕ) (tL : Option ℕ) (par : Bool)
    (h2 : Fits w 2) (htL : ∀ x, tL = some x → Fits w x ∧ Fits w Δbucket ∧ Fits w (x + Δbucket))
    {Γ : List (Ty SrcS)} {P : Env (pCtx Γ) → Prop} {tE : Expr SrcOO Γ .nat}
    (ht : SOK_E P tE (fun _ _ => True) 0) :
    SOK_E P ((bucketParPaperAuthCfgEC Δbucket tL par :
        CryptoGames.SM.Engine.ConfigEC SrcOO).injectFullE tE) (fun _ _ => True) 0 :=
  validGuessBucketParPaperE_sessOK (I := prngTargetIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd)
    PrngM h2 Δbucket tL htL par ht

private theorem resolveCorrRootE_ok {Γ : List (Ty SrcS)} {P : Env (pCtx Γ) → Prop}
    {hE : Expr SrcOO Γ prngBHsT} {epE : Expr SrcOO Γ .nat} {σvE : Expr SrcOO Γ (.opt (.base .sig))}
    (hh : SOK_E P hE (fun _ _ => True) 0) (hep : SOK_E P epE (fun _ _ => True) 0)
    (hσ : SOK_E P σvE (fun _ _ => True) 0) :
    SOK_E P (resolveCorrRootE hE epE σvE) (fun _ _ => True) 0 := by
  dsimp only [resolveCorrRootE, prngBucketHsCorrRoot]
  exact (liftReE_letE (Qb := fun _ _ => True) (Bb := 0) (pPair hh (pPair hep hσ))
    (pPure (Γ := .prod prngBHsT (.prod .nat (.opt (.base .sig))) :: Γ) _
      (by simp [ExprOps, Expr.v0, Expr.v1]) (fun ρ' _ _ => by
      rcases ρ' with _ | ⟨⟨⟨_, _, cr0, _⟩, _, σv0⟩, _⟩
      cases σv0 <;> cases cr0 <;>
        simp [compilePureAuxExpr, exprFitsW, Expr.eval, Expr.v0, Expr.v1,
          ReductionDsl.MacroLift.mapVarAux]
      exact ite_both (P := fun x => x) _ trivial trivial))) <~ le_rfl

private theorem lookupPRNGBucketFC_ok (L epCap fCap : ℕ) (hL : Fits w L) (hf1 : Fits w (fCap + 1))
    (bc : PrngBaseCerts (A := A) (Wd := Wd) idOf B0) {Γ : List (Ty SrcS)} {P : Env (pCtx Γ) → Prop}
    {hE : Expr SrcOO Γ prngBHsT} {tE : Expr SrcOO Γ .nat} {ikE : Expr SrcOO Γ (.base .i)} {Bik : ℕ}
    (hh : SOK_E P hE (fun _ h => BucketHsOK epCap fCap h) 0) (ht : SOK_E P tE (fun _ _ => True) 0)
    (hik : SOK_E P ikE (fun _ _ => True) Bik) (hAux : ∀ ρ, P ρ → AuxEq Γ ρ) :
    SOK_C P (lookupPRNGBucketFC L hE tE ikE) (fun _ y => BucketHsOK epCap (fCap + 1) y.2)
      (Bik + 3250000 * L + 6) := by
  let S3 : Ty SrcS := .prod prngBHsT (.prod .nat (.base .i))
  let Gf := pFsEntT :: .opt (.base .k) :: .prod (.list pFsEntT) (.base .i) :: S3 :: Γ
  dsimp only [lookupPRNGBucketFC, tableLookupE]
  refine (pBind (Bk := 3250000 * L + 6) (pRet (pPair hh (pPair ht hik))) ?_) <~ (by omega)
  have hLook : SOK_E (fun ρ' : Env (pCtx (S3 :: Γ)) =>
      P (envTl ρ') ∧ (BucketHsOK epCap fCap (envHd ρ').1 ∧ (True ∧ True)))
      (.letE (.pair (.tget (prngBucketHsFTbl (.fst .v0)) (.fst (.snd .v0))) (.snd (.snd .v0)))
        (.foldrB L (.fst .v0) .none
          (.ite (Expr.op (O := SrcOO) .eqI (.pair (.snd .v2) (.fst .v0)))
            (.some (.snd .v0)) .v1))) (fun _ _ => True) (L * 3250000) := by
    refine (liftReE_letE (Qb := fun _ _ => True) (Bb := L * 3250000)
      (pPair (pPure _ (by bhs_noops) (fun _ _ _ => by bhs_fits)) (pPure (.snd (.snd .v0)))) ?_) <~T (by omega)
    refine (OuterDFPureAuxSOK.liftReE_foldrB L (ElemOK := fun _ _ => True) (Inv := fun _ _ _ => True)
      (Bf := 3250000) hL (fun _ hj => lt_of_le_of_lt hj hL)
      ((pPure (.fst .v0)).conseq (fun _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl)
      (pPure .none) fun _ _ => ?_) <~T (by omega)
    have hEq := pOpAux (Γ := Gf) CKAOp.eqI (pPure (.pair (.snd .v2) (.fst .v0))) bc.eqI
    exact (liftReE_ite (Bbody := 0) hEq (pPure (Γ := Gf) (.some (.snd .v0)))
      (pPure (Γ := Gf) .v1)).conseq (fun _ hp => by aux_cons hAux _ hp.1.1.1)
      (fun _ _ _ _ => trivial) (by omega)
  refine (pCaseOpt (Bbody := 6) hLook ?_ ?_) <~ (by omega)
  · refine (pBind (Bk := 0) (pSampBV bc.hw64 .k (.inr (.inr (.inr rfl))) bc.hWSamp)
      (pRet (pNoOps (.pair .v0 (prngBucketHsSetFTblAt (.fst .v1) (.fst (.snd .v1))
          (.cons (.pair (.snd (.snd .v1)) .v0) (.tget (prngBucketHsFTbl (.fst .v1)) (.fst (.snd .v1))))))
        (by bhs_noops)
        (fun ρ' hp _ => by
          rcases ρ' with _ | ⟨_, _ | ⟨⟨h0, t0, _⟩, _⟩⟩
          have hfl : Fits w ((h0.2.1 t0).length + 1) :=
            lt_of_le_of_lt (Nat.succ_le_succ (hp.1.2.1.ftbl_len t0)) hf1
          simp [prngBucketHsSetFTblAt, prngBucketHsCache, prngBucketHsFTbl, prngBucketHsCorrRoot,
            prngBucketHsLc, compilePureAuxExpr, exprFitsW, Expr.eval, Expr.v0, Expr.v1,
            ReductionDsl.MacroLift.mapVarAux, Env.get_cons_zero, Env.get_cons_succ, hfl])
        (fun ρ' hp _ => by
          rcases ρ' with _ | ⟨kNew, _ | ⟨⟨_, t0, ik0⟩, _⟩⟩
          exact BucketHsOK.setFTblCons t0 (ik0, kNew) hp.1.2.1)))) <~ (by omega)
  · exact (pRet (pPair (pPure .v0) (pFst1 fun _ hp => hp.2.1.mono le_rfl (Nat.le_succ _)))).conseq
      (fun _ h => h) (fun _ _ _ hy => hy.2) (Nat.zero_le _)

private theorem bHsRet {Γ₀ : List (Ty SrcS)} {epCap fCap B : ℕ} {t : Ty SrcS}
    {P₀ : Env (pCtx Γ₀) → Prop} (e1 : Expr SrcOO Γ₀ t) {e2 : Expr SrcOO Γ₀ prngBHsT}
    (h2 : SOK_E P₀ e2 (fun _ h => BucketHsOK epCap fCap h) 0)
    (hno : ExprOps (fun _ => False) e1 := by simp [ExprOps, Expr.v0, Expr.v1, Expr.v2, Expr.v3])
    (hfit : ∀ ρ, P₀ ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr PrngM e1) ρ := by
      intro _ _ _; simp [compilePureAuxExpr, exprFitsW, Expr.v0, Expr.v1, Expr.v2, Expr.v3]) :
    SOK_C P₀ (.ret (.pair e1 e2)) (fun _ (y : pTy t × pTy prngBHsT) => BucketHsOK epCap fCap y.2) B :=
  (pRet (pPair (pPure e1 hno hfit) h2)).conseq (fun _ h => h) (fun _ _ _ hy => hy.2) (Nat.zero_le B)

private theorem rootPRNGBucketHybridC_ok (L Δbucket epCap fCap : ℕ) (tL : Option ℕ) (par : Bool)
    (t : ℕ) (h2 : Fits w 2) (hL : Fits w L) (hf1 : Fits w (fCap + 1)) (ht : Fits w t)
    (htH : Fits w (healEpoch tL))
    (htL : ∀ x, tL = some x → Fits w x ∧ Fits w Δbucket ∧ Fits w (x + Δbucket))
    (bc : PrngBaseCerts (A := A) (Wd := Wd) idOf B0) {Γ : List (Ty SrcS)} {P : Env (pCtx Γ) → Prop}
    {hE : Expr SrcOO Γ prngBHsT} {tE : Expr SrcOO Γ .nat} {plE : Expr SrcOO Γ .bool}
    {ikE : Expr SrcOO Γ (.base .i)} {σvE : Expr SrcOO Γ (.opt (.base .sig))} {Bik : ℕ}
    (hh : SOK_E P hE (fun _ h => BucketHsOK epCap fCap h) 0)
    (htE : SOK_E P tE (fun _ t0 => t0 ≤ epCap + 1) 0) (hpl : SOK_E P plE (fun _ _ => True) 0)
    (hik : SOK_E P ikE (fun _ _ => True) Bik) (hσ : SOK_E P σvE (fun _ _ => True) 0)
    (hAux : ∀ ρ, P ρ → AuxEq Γ ρ) :
    SOK_C P (rootPRNGBucketHybridC L Δbucket tL par t hE tE plE ikE σvE)
      (fun _ y => BucketHsOK epCap (fCap + 1) y.2) (Bik + (3250000 * L + 16900000)) := by
  let Bmax := 3250000 * L + 16900000
  have h1 : Fits w 1 := lt_of_le_of_lt (by decide : 1 ≤ 2) h2
  let S5 : Ty SrcS := .prod prngBHsT (.prod .nat (.prod .bool (.prod (.base .i) (.opt (.base .sig)))))
  let Ps : Env (pCtx (S5 :: Γ)) → Prop := fun ρ =>
    BucketHsOK epCap fCap (envHd ρ).1 ∧ (envHd ρ).2.1 ≤ epCap + 1 ∧ AuxEq (S5 :: Γ) ρ
  let Qout : Env (pCtx (S5 :: Γ)) →
      pTy (.prod (.opt (.prod (.opt (.base .sig)) (.base .k))) prngBHsT : Ty SrcS) → Prop :=
    fun _ y => BucketHsOK epCap (fCap + 1) y.2
  have hNone0 : SOK_C Ps (.ret (.pair .none (.fst .v0))) Qout Bmax :=
    bHsRet .none (pFst0 fun _ hp => hp.1.mono le_rfl (Nat.le_succ _))
  have hNone1 : ∀ {a : Ty SrcS} {B : ℕ}, SOK_C (fun ρ : Env (pCtx (a :: S5 :: Γ)) => Ps (envTl ρ))
      (.ret (.pair .none (.fst .v1))) (fun ρ' y => Qout (envTl ρ') y) B := fun {_ _} =>
    bHsRet .none (pFst1 fun _ hp => hp.1.mono le_rfl (Nat.le_succ _))
  have hUpRet : SOK_C (fun ρ : Env (pCtx ((.base .sig : Ty SrcS) :: S5 :: Γ)) => Ps (envTl ρ))
      (.ret (.pair (.some (.pair
        (.some (.fst (Expr.op (O := SrcOO) .prngUp (.pair .v0 (.fst (.snd (.snd (.snd .v1))))))))
        (.snd (Expr.op (O := SrcOO) .prngUp (.pair .v0 (.fst (.snd (.snd (.snd .v1)))))))))
        (.fst .v1))) (fun ρ' y => Qout (envTl ρ') y) Bmax := by
    have hUp := pOpAux (Γ := (.base .sig : Ty SrcS) :: S5 :: Γ) .prngUp
      (pPure (.pair .v0 (.fst (.snd (.snd (.snd .v1)))))) bc.prngUp
    exact (pRet (pPair (pSome (pPair (pSome (pFst hUp)) (pSnd hUp)))
        (pFst1 (P := AuxEq ((.base .sig : Ty SrcS) :: S5 :: Γ)) (fun _ _ => rfl)))).conseq
      (fun _ hp => by aux_cons hp.2.2)
      (fun _ _ hp hy => by dsimp only [Qout]; rw [← hy.2]; exact hp.1.mono le_rfl (Nat.le_succ _))
      (by dsimp only [Bmax]; omega)
  have hRes : SOK_E Ps (resolveCorrRootE (.fst .v0) (.sub (.fst (.snd .v0)) (.nat 1))
      (.snd (.snd (.snd (.snd .v0))))) (fun _ _ => True) 0 :=
    resolveCorrRootE_ok (pPure (.fst .v0)) (pf (.sub (.fst (.snd .v0)) (.nat 1)), h1)
      (pPure (.snd (.snd (.snd (.snd .v0)))))
  have hProcCorr : SOK_C Ps (.bind (prngProcessCorrC (.some (.fst (.snd (.snd (.snd .v0))))))
      (.ret (.pair .v0 (.fst .v1)))) Qout Bmax :=
    (pBind (Bk := 0) (prngProcessCorrC_ok bc.hw64 (pPure (.some (.fst (.snd (.snd (.snd .v0)))))) bc.hWq)
      (bHsRet .v0 (B := 0) (pFst1 fun _ hp => hp.1.1.mono le_rfl (Nat.le_succ _)))) <~
      (by dsimp only [Bmax]; omega)
  have bBindQ : ∀ {a : Ty SrcS} {c : Comp SrcOO SrcII (S5 :: Γ) (.opt a)}
      {cs : Comp SrcOO SrcII (a :: .opt a :: S5 :: Γ)
        (.prod (.opt (.prod (.opt (.base .sig)) (.base .k))) prngBHsT)} {Bc Bbody : ℕ},
      SOK_C Ps c (fun _ _ => True) Bc →
      SOK_C (fun ρ' => Ps (envTl (envTl ρ'))) cs (fun ρ' y => Qout (envTl (envTl ρ')) y) Bbody →
      Bc + Bbody ≤ Bmax →
      SOK_C Ps (.bind c (.caseOpt .v0 (.ret (.pair .none (.fst .v1))) cs)) Qout Bmax :=
    fun hc hcs hB => pBindOpt (Q := Qout) hc hNone1 hcs hB
  dsimp only [rootPRNGBucketHybridC]
  refine (pBind (Bk := Bmax) (pRet (pPair hh (pPair htE (pPair hpl (pPair hik hσ)))))
    (SessOK.conseq (P := Ps) ?_ (fun _ hp => ⟨hp.2.1, hp.2.2.1, by aux_cons hAux _ hp.1⟩)
      (fun _ _ _ h => h) le_rfl)) <~ (by dsimp only [Bmax]; omega)
  refine pIte0 (Q := Qout) (Bbody := Bmax) (pf (.lt (.nat t) (.fst (.snd .v0))), ht)
    (pCaseOpt0 (Q := Qout) (Bbody := Bmax) hRes hNone0 hUpRet) ?_
  refine pIte0 (Q := Qout) (Bbody := Bmax)
    (pPure (orE (.fst (.snd (.snd .v0))) (isSomeE (prngBucketHsCorrRoot (.fst .v0))))
      (hno := by simp [orE]; bhs_noops)
      (hfit := fun ρ _ _ => OuterDFEnginePureSOK.exprFitsW_orE trivial
        (exprFitsW_isSomeE (prngBucketHsCorrRoot (.fst .v0)) ρ trivial))) ?_ ?_
  · refine pCaseOpt0 (Q := Qout) (Bbody := Bmax) hRes ?_ hUpRet
    refine bBindQ (Bbody := 12700000) (pQuery bc.hw64 .corr pUnit bc.hWq) ?_ (by dsimp only [Bmax]; omega)
    let Gc := (.base .sig : Ty SrcS) :: .opt (.base .sig) :: S5 :: Γ
    have hUp := pOpAux (Γ := Gc) .prngUp (pPure (.pair .v0 (.fst (.snd (.snd (.snd .v2)))))) bc.prngUp
    have hH1 : SOK_E (AuxEq Gc)
        (prngBucketHsSetCorrRoot (.fst .v2) (.some (.pair (.sub (.fst (.snd .v2)) (.nat 1)) .v0)))
        (fun ρ' y => let s5 := envHd (envTl (envTl ρ'));
          y = (s5.1.1, (s5.1.2.1, (some (s5.2.1 - 1, envHd ρ'), s5.1.2.2.2)))) 0 :=
      pNoOps _ (by bhs_noops) (fun _ _ _ => by bhs_fits1 h1)
        (fun ρ' _ _ => by rcases ρ' with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _, _⟩, _⟩⟩⟩; rfl)
    exact (pRet (pPair (pSome (pPair (pSome (pFst hUp)) (pSnd hUp))) hH1)).conseq
      (fun _ hp => by aux_cons hp.2.2)
      (fun ρ _ hp hy => by
        rcases ρ with _ | ⟨σOut, _ | ⟨_, _ | ⟨⟨_, t0, _⟩, _⟩⟩⟩; dsimp only [Qout]; rw [hy.2]
        exact (BucketHsOK.setCorrRoot σOut (Nat.sub_le_of_le_add hp.2.1) hp.1).mono
          le_rfl (Nat.le_succ _)) (by omega)
  · refine pIte0 (Q := Qout) (Bbody := Bmax) (pf (.eqN (.fst (.snd .v0)) (.nat t)), ht) ?_ ?_
    · refine pIte0 (Q := Qout) (Bbody := Bmax)
        (pf (.and (.bool tL.isSome) (.eqN (.fst (.snd .v0)) (.nat (healEpoch tL)))), htH) ?_ ?_
      · refine bBindQ (Bbody := 4200000) (pQuery bc.hw64 .challPrng (pPure .none) bc.hWq) ?_
          (by dsimp only [Bmax]; omega)
        let Gk5 : List (Ty SrcS) := (.base .k : Ty SrcS) :: .opt (.base .k) :: S5 :: Γ
        exact pBindOpt (Γ := Gk5) (Bbody := 0) (B := 4200000)
          (pQuery (Γ := Gk5) (A := A) (idOf := idOf) (B0 := B0) bc.hw64 .corr (pUnit (Γ := Gk5)) bc.hWq)
          (bHsRet .none (pFst3 fun _ hp => hp.1.mono le_rfl (Nat.le_succ _)))
          (bHsRet (.some (.pair (.some .v0) .v2)) (pFst4 fun _ hp => hp.1.mono le_rfl (Nat.le_succ _)))
          (by omega)
      · exact pIte0 (Q := Qout) (Bbody := Bmax)
          (bucketParPaperAuthCfgEC_injectFullE_sessOK Δbucket tL par h2 htL (pPure (.fst (.snd .v0))))
          (bBindQ (Bbody := 0) (pQuery bc.hw64 .challPrf (pPure (.fst (.snd (.snd (.snd .v0))))) bc.hWq)
            (bHsRet (.some (.pair (.some (.fst .v0)) (.snd .v0)))
              (pFst2 fun _ hp => hp.1.mono le_rfl (Nat.le_succ _))) (by dsimp only [Bmax]; omega))
          hProcCorr
    · refine pIte0 (Q := Qout) (Bbody := Bmax)
        (pf (.not (.lt (.fst (.snd .v0)) (.nat (healEpoch tL)))), htH) ?_ hProcCorr
      refine pIte0 (Q := Qout) (Bbody := Bmax)
        (pf (.and (.bool tL.isSome) (.eqN (.fst (.snd .v0)) (.nat (healEpoch tL)))), htH) ?_ ?_
      · refine bBindQ (Bbody := 6) (pQuery bc.hw64 .process (pPure .none) bc.hWq) ?_
          (by dsimp only [Bmax]; omega)
        let Gk5 : List (Ty SrcS) := (.base .k : Ty SrcS) :: .opt (.base .k) :: S5 :: Γ
        exact (pBind (Γ := Gk5) (Bk := 0)
          (pSampBV (Γ := Gk5) (Bs := 6) (A := A) (idOf := idOf) (B0 := B0) bc.hw64 .k
            (.inr (.inr (.inr rfl))) bc.hWSamp)
          (bHsRet (.some (.pair .none .v0)) (pFst3 fun _ hp => hp.1.1.mono le_rfl (Nat.le_succ _)))) <~
          (by omega)
      · refine pIte0 (Q := Qout) (Bbody := Bmax)
          (bucketParPaperAuthCfgEC_injectFullE_sessOK Δbucket tL par h2 htL (pPure (.fst (.snd .v0)))) ?_
          (bBindQ (Bbody := 0) (pQuery bc.hw64 .process (pPure (.some (.fst (.snd (.snd (.snd .v0)))))) bc.hWq)
            (bHsRet (.some (.pair .none .v0)) (pFst2 fun _ hp => hp.1.mono le_rfl (Nat.le_succ _)))
            (by dsimp only [Bmax]; omega))
        refine bBindQ (Bbody := 3250000 * L + 6)
          (pQuery bc.hw64 .process (pPure (.some (.fst (.snd (.snd (.snd .v0)))))) bc.hWq) ?_
          (by dsimp only [Bmax]; omega)
        exact (pBind (Bk := 0) (lookupPRNGBucketFC_ok L epCap fCap hL hf1 bc (pFst2 fun _ hp => hp.1)
            (pPure (.fst (.snd .v2))) (pPure (.fst (.snd (.snd (.snd .v2)))))
            (fun _ hp => by aux_cons hp.2.2))
          (bHsRet (.some (.pair .none (.fst .v0))) (B := 0) (pSnd0 fun _ hp => hp.2))) <~ (by omega)

/-- **`initPRNGBucketHybridEStateC` `SessOK` certificate** (`3,250,000 * L + 32,600,006`). -/
theorem initPRNGBucketHybridEStateC_sessOK (L Δbucket : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ)
    (h2 : Fits w 2) (hL : Fits w L) (ht : Fits w t) (htH : Fits w (healEpoch tL))
    (htL : ∀ x, tL = some x → Fits w x ∧ Fits w Δbucket ∧ Fits w (x + Δbucket))
    {RecOK : pTy pRecT → Prop} (epCap maxAccCap : ℕ)
    (bc : PrngBaseCerts (A := A) (Wd := Wd) idOf B0)
    {Γ : List (Ty SrcS)} {P : Env (pCtx Γ) → Prop} {bE : Expr SrcOO Γ .bool}
    (hAux : ∀ ρ, P ρ → AuxEq Γ ρ) (hb : SOK_E P bE (fun _ _ => True) 0) :
    SOK_C P (initPRNGBucketHybridEStateC L Δbucket tL par t bE)
      (fun _ (es : pTy prngBucketEsTy) =>
        GsOK (fSortCKA ℓ Pt) 0 0 maxAccCap 0 (PrngVpInv 0 0 0) RecOK es.1 ∧
        BucketHsOK epCap 1 es.2.1) (3250000 * L + 32600006) := by
  let GK : List (Ty SrcS) := (.base .kc : Ty SrcS) :: .bool :: Γ
  let Stp : Ty SrcS := .prod (.opt (.base .sig)) (.base .k)
  let ROut : Ty SrcS := .prod (.opt Stp) prngBHsT
  dsimp only [initPRNGBucketHybridEStateC, esMk]
  refine (pBind (Bk := 6 + (3250000 * L + 32600000)) (pRet hb) (pBind (Γ := .bool :: Γ)
    (Bk := 3250000 * L + 32600000)
    (pSampBV (Γ := .bool :: Γ) (Bs := 6) (A := A) (idOf := idOf) (B0 := B0) bc.hw64 .kc
      (.inr (.inl rfl)) bc.hWSamp) ?_)) <~ (by omega)
  have hEmpty : SOK_E (AuxEq GK) prngBucketHsEmptyE (fun _ h => BucketHsOK epCap 0 h) 0 :=
    pNoOps prngBucketHsEmptyE (by simp [prngBucketHsEmptyE, ExprOps])
      (fun _ _ _ => by simp [prngBucketHsEmptyE, compilePureAuxExpr, exprFitsW])
      (fun _ _ _ => BucketHsOK.empty epCap)
  refine (pBind (Bk := 12600000)
    ((rootPRNGBucketHybridC_ok L Δbucket epCap 0 tL par t h2 hL
        (lt_of_le_of_lt (by decide : 1 ≤ 2) h2) ht htH htL bc hEmpty
        (pNoOps (.nat 0) trivial (fun _ _ _ => Nat.two_pow_pos w) (fun _ _ _ => Nat.zero_le _))
        (pPure (.bool false))
        ((pOpAuxT (Γ := GK) .lamI pUnit bc.lamI) <~T (Nat.zero_add _).le)
        (pPure .none) (fun _ h => h)).conseq
      (fun _ hp => by aux_cons hAux _ hp.1.1) (fun _ _ _ h => h) le_rfl)
    (pCaseOpt0 (a := Stp) (Bbody := 12600000) (pPure (Γ := ROut :: GK) (.fst .v0)) ?_ ?_)) <~ (by omega)
  · exact (pRet (pPair (initPrngArms_none (RecOK := RecOK) maxAccCap bc)
      (pPair (pSnd0 (P := AuxEq (ROut :: GK)) fun _ _ => rfl) (pPure (.bool true))))).conseq
      (fun _ hp => by aux_cons hAux _ hp.1.1.1) (fun _ _ hp hes => ⟨hes.1, hes.2.1 ▸ hp.2⟩) (by omega)
  · exact (pRet (pPair (initPrngArms_some (RecOK := RecOK) maxAccCap bc)
      (pPair (pSnd1 (P := AuxEq (Stp :: ROut :: GK)) fun _ _ => rfl) (pPure (.bool false))))).conseq
      (fun _ hp => by aux_cons hAux _ hp.1.1.1) (fun _ _ hp hes => ⟨hes.1, hes.2.1 ▸ hp.2⟩) (by omega)

private theorem prngBucketStartSendC_ok (L Δbucket epCap fCap : ℕ) (tL : Option ℕ) (par : Bool)
    (t : ℕ) (h2 : Fits w 2) (hL : Fits w L) (hf1 : Fits w (fCap + 1)) (ht : Fits w t)
    (htH : Fits w (healEpoch tL))
    (htL : ∀ x, tL = some x → Fits w x ∧ Fits w Δbucket ∧ Fits w (x + Δbucket))
    (bc : PrngBaseCerts (A := A) (Wd := Wd) idOf B0) {Γ : List (Ty SrcS)} {P : Env (pCtx Γ) → Prop}
    {hE : Expr SrcOO Γ prngBHsT} {ctxE : Expr SrcOO Γ (cGsTy pVpT)} {pE : Expr SrcOO Γ .bool}
    {tE : Expr SrcOO Γ .nat} {γE : Expr SrcOO Γ (.base .γ)} {σvE : Expr SrcOO Γ (.opt (.base .sig))}
    {rE : Expr SrcOO Γ (.opt (.base .ccoins))}
    (hAux : ∀ ρ, P ρ → AuxEq Γ ρ) (hh : SOK_E P hE (fun _ h => BucketHsOK epCap fCap h) 0)
    (hctx : SOK_E P ctxE (fun _ _ => True) 0) (htE : SOK_E P tE (fun _ t0 => t0 ≤ epCap + 1) 0)
    (hγ : SOK_E P γE (fun _ _ => True) 0) (hσ : SOK_E P σvE (fun _ _ => True) 0)
    (hr : SOK_E P rE (fun _ _ => True) 0) :
    SOK_C P (prngBucketStartSendC L Δbucket tL par t hE ctxE pE tE γE σvE rE)
      (fun _ (y : Option ((ckaStT (ℓ := ℓ) (Pt := Pt)).denote × Pt × Option (BitVec 256) ×
          fsS_den) × pTy prngBHsT) =>
        (∀ res, y.1 = some res → shiftedSsInitPost res.2.2.2) ∧ BucketHsOK epCap (fCap + 1) y.2)
      (3250000 * L + 54900006) := by
  have h1 : Fits w 1 := lt_of_le_of_lt (by decide : 1 ≤ 2) h2
  let S6 : Ty SrcS := .prod prngBHsT (.prod (cGsTy pVpT) (.prod .nat
    (.prod (.base .γ) (.prod (.opt (.base .sig)) (.opt (.base .ccoins))))))
  let GC := (.base .ccoins : Ty SrcS) :: S6 :: Γ
  let Stp : Ty SrcS := .prod (.opt (.base .sig)) (.base .k)
  let ROut : Ty SrcS := .prod (.opt Stp) prngBHsT
  let P_GC : Env (pCtx GC) → Prop := fun ρ =>
    BucketHsOK epCap fCap (envHd (envTl ρ)).1 ∧ (envHd (envTl ρ)).2.2.1 ≤ epCap + 1 ∧ AuxEq GC ρ
  dsimp only [prngBucketStartSendC, prngBucketHsSetCache]
  refine (pBind (Bk := 3250000 * L + 54900006)
    (pRet (pPair hh (pPair hctx (pPair htE (pPair hγ (pPair hσ hr)))))) ?_) <~ (by omega)
  refine (pBind (Bk := 3250000 * L + 54900000)
    (pCaseOpt0 (Bbody := 6) (pPure (Γ := S6 :: Γ) (.snd (.snd (.snd (.snd (.snd .v0))))))
      (pSampBV bc.hw64 .ccoins (.inr (.inr (.inl rfl))) bc.hWSamp) (pRetPure .v0)) ?_) <~ (by omega)
  have hLc : SOK_E P_GC
      (.ite (.and (.and (postLeakBucketE tL (.fst (.snd .v1))) (.not (isSomeE (prngBucketHsLc (.fst .v1)))))
          (.lt (.nat (healEpoch tL)) (.fst (.snd (.snd .v1)))))
        (prngBucketHsSetLc (.fst .v1) (.some (.sub (.fst (.snd (.snd .v1))) (.nat 1)))) (.fst .v1))
      (fun _ h => BucketHsOK epCap fCap h) 0 :=
    (liftReE_ite (Bbody := 0) (pPure (Γ := GC) _
        (by cases tL <;> simp [postLeakBucketE, CryptoGames.SM.Engine.cGsTL, CryptoGames.SM.ltOptE,
          optNatLit, isSomeE, prngBucketHsLc, ExprOps, Expr.v0, Expr.v1])
        (fun ρ _ _ => ⟨⟨exprFitsW_postLeakBucketE tL (fun x hx => (htL x hx).1) (.fst (.snd .v1)) ρ trivial,
          exprFitsW_isSomeE (prngBucketHsLc (.fst .v1)) ρ trivial⟩, htH, trivial⟩))
      (pNoOps _ (by bhs_noops) (fun _ _ _ => by bhs_fits1 h1)
        (fun ρ hp _ => by
          rcases ρ with _ | ⟨_, _ | ⟨⟨_, _, t0, _⟩, _⟩⟩
          exact BucketHsOK.setLc (Nat.sub_le_of_le_add hp.2.1) hp.1))
      (pFst1 fun _ hp => hp.1)) <~ le_rfl
  have hSend1 := (pOpAuxT (Γ := GC) .ckaSend
    (pPure (.pair (.fst (.snd (.snd (.snd .v1)))) .v0)) bc.ckaSend).conseq
    (P' := P_GC) (fun _ hp => hp.2.2) (fun _ _ _ h => h) le_rfl
  refine (pBind (Bk := 28500000) ((rootPRNGBucketHybridC_ok L Δbucket epCap fCap tL par t h2 hL hf1
      ht htH htL bc hLc
      (pNoOps (.fst (.snd (.snd .v1))) (by simp [ExprOps, Expr.v1]) (fun _ _ _ => trivial)
        (fun ρ hp _ => by rcases ρ with _ | ⟨_, _ | ⟨⟨_, _, _, _⟩, _⟩⟩; exact hp.2.1))
      (postLeakBucketE_ok tL (fun x hx => (htL x hx).1) (pPure (.fst (.snd .v1))))
      ((pSnd (pSnd hSend1)) <~T le_rfl)
      (pPure (.fst (.snd (.snd (.snd (.snd .v1)))))) (fun _ hp => hp.2.2)).conseq
      (fun _ hp => ⟨hp.1.2.1, hp.1.2.2.2.1, by aux_cons hAux _ hp.1.1⟩) (fun _ _ _ h => h) le_rfl)
    (pCaseOpt0 (a := Stp) (Bbody := 28500000) (pPure (Γ := ROut :: GC) (.fst .v0))
      (pRetNoneH (pSnd0 fun _ hp => hp.2)) ?_)) <~ (by omega)
  let GS := Stp :: ROut :: GC
  have hSend2 := pOpAuxT (Γ := GS) .ckaSend
    (pPure (.pair (.fst (.snd (.snd (.snd .v3)))) .v2)) bc.ckaSend
  have hFS := (pOpAux (Γ := GS) .fsInitSender (pPure (.snd .v0)) bc.fsInitSender).conseq
    (fun _ h => h) (fun _ _ _ ⟨_, _, hy⟩ => hy) le_rfl
  have hTail : SOK_E (AuxEq GS) (.snd (.snd .v1)) (fun ρ' y => y = (envHd (envTl ρ')).2.2) 0 :=
    pNoOps (.snd (.snd .v1)) (by simp [ExprOps, Expr.v1]) (fun _ _ _ => trivial)
      (fun ρ' _ _ => by rcases ρ' with _ | ⟨_, _ | ⟨_, _⟩⟩; rfl)
  exact (pRet (pPair (pSome (pPair (pFst hSend2)
      (pPair (pFst (pSnd hSend2)) (pPair (pPure (.fst .v0)) hFS))))
    (pPair (pTset (pPure (Γ := GS) (prngBucketHsCache (.snd .v1)) (by bhs_noops) (fun _ _ _ => by bhs_fits))
      (pPure (.fst (.snd (.snd .v3))))
      (pSome (pPair (pFst (pSnd hSend2)) (pPair (pPure (.fst .v0)) (pPure (.snd .v0)))))) hTail))).conseq
    (fun _ hp => by aux_cons hAux _ hp.1.1.1)
    (fun ρ y hp hy => ⟨fun _ hres => by
      rcases hy.1 with ⟨_, ⟨_, _, _, hss⟩, hl⟩; rw [hl] at hres; cases Option.some.inj hres; exact hss,
      by have hy2 : y.2 = (y.2.1, (envHd (envTl ρ)).2.2) := Prod.ext rfl hy.2.2
         rw [hy2]; exact ⟨hp.2.ftbl_len, hp.2.cr_le, hp.2.lc_le⟩⟩) (by omega)

private theorem pBucketHonestSome {Γ : List (Ty SrcS)} {P : Env (pCtx Γ) → Prop}
    {epCap fCap : ℕ} (bc : PrngBaseCerts (A := A) (Wd := Wd) idOf B0)
    {hE : Expr SrcOO Γ prngBHsT} {tE : Expr SrcOO Γ .nat} {γE : Expr SrcOO Γ (.base .γ)}
    {tnE : Expr SrcOO Γ (.base .t)} {σvE : Expr SrcOO Γ (.opt (.base .sig))}
    {kE : Expr SrcOO Γ (.base .k)}
    (hAux : ∀ ρ, P ρ → AuxEq Γ ρ) (hh : SOK_E P hE (fun _ h => BucketHsOK epCap fCap h) 0)
    (ht : SOK_E P tE (fun _ _ => True) 0) (hγ : SOK_E P γE (fun _ _ => True) 0)
    (htn : SOK_E P tnE (fun _ _ => True) 0) (hσ : SOK_E P σvE (fun _ _ => True) 0)
    (hk : SOK_E P kE (fun _ _ => True) 0) :
    SOK_C P (.ret (.pair (.some (.some (.pair
        (.fst (Expr.op (O := SrcOO) .ckaReceive (.pair γE tnE)))
        (.pair (resolveCorrRootE hE tE σvE) (Expr.op (O := SrcOO) .fsInitReceiver kE))))) hE))
      (fun _ (y : Option (Option ((ckaStT (ℓ := ℓ) (Pt := Pt)).denote × Option (BitVec 256) ×
          fsR_den)) × pTy prngBHsT) =>
        (∀ res, y.1 = some (some res) → shiftedRsInitPost res.2.2) ∧ BucketHsOK epCap fCap y.2)
      3200000 :=
  (pCkaRecvInit bc hAux ((pPair hγ htn) <~T le_rfl) (resolveCorrRootE_ok (hh <~T le_rfl) ht hσ) hk hh) <~
    (by omega)

private theorem prngBucketStartRecvSplitC_ok (L Δbucket qep epCap fCap : ℕ) (tL : Option ℕ)
    (par gMain : Bool) (t0 : ℕ) (h2 : Fits w 2) (hL : Fits w L) (hf1 : Fits w (fCap + 1))
    (hqep1 : Fits w (qep + 1)) (ht0 : Fits w t0) (htH : Fits w (healEpoch tL))
    (htL : ∀ x, tL = some x → Fits w x ∧ Fits w Δbucket ∧ Fits w (x + Δbucket))
    (bc : PrngBaseCerts (A := A) (Wd := Wd) idOf B0) {Γ : List (Ty SrcS)} {P : Env (pCtx Γ) → Prop}
    {hE : Expr SrcOO Γ prngBHsT} {ctxE : Expr SrcOO Γ (cGsTy pVpT)} {pE : Expr SrcOO Γ .bool}
    {tE : Expr SrcOO Γ .nat} {γE : Expr SrcOO Γ (.base .γ)} {σvE : Expr SrcOO Γ (.opt (.base .sig))}
    {tnE : Expr SrcOO Γ (.base .t)} (hAux : ∀ ρ, P ρ → AuxEq Γ ρ)
    (hh : SOK_E P hE (fun _ h => BucketHsOK epCap fCap h) 0)
    (hctx : SOK_E P ctxE (fun _ _ => True) 0) (htE : SOK_E P tE (fun _ _ => True) 0)
    (hγ : SOK_E P γE (fun _ _ => True) 0) (hσ : SOK_E P σvE (fun _ _ => True) 0)
    (htn : SOK_E P tnE (fun _ _ => True) 0) :
    SOK_C P (prngBucketStartRecvSplitC L Δbucket qep tL par gMain t0 hE ctxE pE tE γE σvE tnE)
      (fun _ (y : Option (Option ((ckaStT (ℓ := ℓ) (Pt := Pt)).denote × Option (BitVec 256) ×
          fsR_den)) × pTy prngBHsT) =>
        (∀ res, y.1 = some (some res) → shiftedRsInitPost res.2.2) ∧ BucketHsOK epCap (fCap + 1) y.2)
      (3250000 * L + 25550000) := by
  let CEnt : Ty SrcS := .prod (.opt (.base .sig)) (.base .k)
  dsimp only [prngBucketStartRecvSplitC]
  cases gMain
  · dsimp only [prngBucketStartRecvC]
    let Bbody := 3250000 * L + 22300000
    have h1 : Fits w 1 := lt_of_le_of_lt (by decide : 1 ≤ 2) h2
    let S6 : Ty SrcS := .prod prngBHsT (.prod (cGsTy pVpT) (.prod .nat
      (.prod (.base .γ) (.prod (.opt (.base .sig)) (.base .t)))))
    let P6 : Env (pCtx (S6 :: Γ)) → Prop := fun ρ => BucketHsOK epCap fCap (envHd ρ).1 ∧ AuxEq (S6 :: Γ) ρ
    let Qout : Env (pCtx (S6 :: Γ)) →
        pTy (.prod (.opt (.opt (.prod (.base .γ) (.prod (.opt (.base .sig)) (.base .rs))))) prngBHsT : Ty SrcS) →
        Prop := fun _ y =>
      (∀ res, y.1 = some (some res) → shiftedRsInitPost res.2.2) ∧ BucketHsOK epCap (fCap + 1) y.2
    have hH0s : SOK_E P6 (.fst .v0) (fun _ h => BucketHsOK epCap (fCap + 1) h) 0 :=
      pFst0 fun _ hp => hp.1.mono le_rfl (Nat.le_succ _)
    have hNone0 : SOK_C P6 (.ret (.pair .none (.fst .v0))) Qout Bbody := pRetNoneH2 hH0s
    have hSomeNone0 : SOK_C P6 (.ret (.pair (.some .none) (.fst .v0))) Qout Bbody := pRetSomeNoneH hH0s
    refine (pBind (Bk := 3250000 * L + 25550000)
      (pRet (pPair hh (pPair hctx (pPair htE (pPair hγ (pPair hσ htn))))))
      (SessOK.conseq (P := P6) ?_ (fun _ hp => ⟨hp.2.1, by aux_cons hAux _ hp.1⟩)
        (fun _ _ _ h => h) le_rfl)) <~ (by omega)
    have hHon := pHonestCache (Γ := S6 :: Γ) (P := P6) (fun _ hp => hp.2)
      (pPure (.tget (prngBucketHsCache (.fst .v0)) (.fst (.snd (.snd .v0)))) (by bhs_noops)
        (fun _ _ _ => by bhs_fits)) (pPure (.snd (.snd (.snd (.snd (.snd .v1)))))) bc.eqT
    refine (pCaseOpt (Bbody := Bbody) hHon ?_ ?_) <~ (by dsimp only [Bbody]; omega)
    · refine pIte0 (Q := Qout) (Bbody := Bbody)
        ((OuterDFPrngLiftE.liftReE_and (pf (.not (.lt (.nat (qep + 1)) (.fst (.snd (.snd .v0))))), hqep1)
          (bucketParPaperAuthCfgEC_injectFullE_sessOK Δbucket tL par h2 htL
            (pPure (.fst (.snd (.snd .v0)))))) <~T le_rfl) ?_ hSomeNone0
      refine pIte0 (Q := Qout) (Bbody := Bbody)
        (pf (.and (.bool tL.isSome) (.eqN (.fst (.snd (.snd .v0))) (.nat (healEpoch tL)))), htH) hNone0 ?_
      have hOrCond : SOK_E P6 (orE (postLeakBucketE tL (.fst (.snd .v0)))
          (orE (isSomeE (prngBucketHsCorrRoot (.fst .v0))) (.lt (.nat t0) (.fst (.snd (.snd .v0))))))
          (fun _ _ => True) 0 := by
        dsimp only [orE]
        exact liftReE_ite (Bbody := 0) (postLeakBucketE_ok tL (fun x hx => (htL x hx).1)
            (pPure (.fst (.snd .v0)))) (pPure (.bool true))
          (pPure _ (by bhs_noops) (fun ρ _ _ =>
            OuterDFEnginePureSOK.exprFitsW_orE (exprFitsW_isSomeE (prngBucketHsCorrRoot (.fst .v0)) ρ trivial)
              ⟨ht0, trivial⟩))
      refine pIte0 (Q := Qout) (Bbody := Bbody) hOrCond ?_ ?_
      · refine pCaseOpt0 (Q := Qout) (Bbody := Bbody)
          (resolveCorrRootE_ok (pPure (.fst .v0)) (pf (.sub (.fst (.snd (.snd .v0))) (.nat 1)), h1)
            (pPure (.fst (.snd (.snd (.snd (.snd .v0))))))) hNone0 ?_
        let GSig := (.base .sig : Ty SrcS) :: S6 :: Γ
        have hKK := pOpAuxT (Γ := GSig) .ckaReceive
          (pPure (.pair (.fst (.snd (.snd (.snd .v1)))) (.snd (.snd (.snd (.snd (.snd .v1))))))) bc.ckaReceive
        have hP := pOpAuxT (Γ := GSig) .prngUp (pPair (pPure .v0) (pSnd hKK)) bc.prngUp
        have hRS := (pOpAux (Γ := GSig) .fsInitReceiver (pSnd hP) bc.fsInitReceiver).conseq
          (fun _ h => h) (fun _ _ _ ⟨_, _, hy⟩ => hy) le_rfl
        exact (pRecvRetSome (pFst hKK) (pSome (pFst hP)) hRS (pFst1 (P := AuxEq GSig) fun _ _ => rfl)).conseq
          (fun _ hp => by aux_cons hp.2)
          (fun _ _ hp hy => ⟨hy.1, hy.2 ▸ hp.1.mono le_rfl (Nat.le_succ _)⟩) (by dsimp only [Bbody]; omega)
      · refine pIte0 (Q := Qout) (Bbody := Bbody) (pf (.eqN (.fst (.snd (.snd .v0))) (.nat t0)), ht0) ?_ ?_
        · exact (pRecvChallPrf (Qhs := BucketHsOK epCap (fCap + 1)) bc (fun _ hp => hp.2)
            (.pair (.fst (.snd (.snd (.snd .v0)))) (.snd (.snd (.snd (.snd (.snd .v0))))))
            (.pair (.fst (.snd (.snd (.snd .v2)))) (.snd (.snd (.snd (.snd (.snd .v2))))))
            (.fst .v1) (.fst .v2) (pPure _) (pPure _)
            (pFst1 fun _ hp => hp.1.mono le_rfl (Nat.le_succ _))
            (pFst2 fun _ hp => hp.1.mono le_rfl (Nat.le_succ _))) <~ (by dsimp only [Bbody]; omega)
        · refine pIte0 (Q := Qout) (Bbody := Bbody)
            (pf (.not (.lt (.fst (.snd (.snd .v0))) (.nat (healEpoch tL)))), htH) ?_ hSomeNone0
          let GLk : List (Ty SrcS) := .prod (.base .k) prngBHsT :: S6 :: Γ
          have hKK1 := (pOpAuxT (Γ := S6 :: Γ) .ckaReceive
            (pPure (.pair (.fst (.snd (.snd (.snd .v0)))) (.snd (.snd (.snd (.snd (.snd .v0)))))))
            bc.ckaReceive).conseq (P' := P6) (fun _ hp => hp.2) (fun _ _ _ h => h) le_rfl
          refine (pBind (Bk := 3200000) (lookupPRNGBucketFC_ok L epCap fCap hL hf1 bc (pFst0 fun _ hp => hp.1)
              (pPure (.fst (.snd (.snd .v0)))) ((pSnd hKK1) <~T le_rfl) (fun _ hp => hp.2)) ?_) <~
            (by dsimp only [Bbody]; omega)
          exact (pCkaRecvInit bc (fun _ hp => by aux_cons hp.1.2)
            (pPure (Γ := GLk) (.pair (.fst (.snd (.snd (.snd .v1)))) (.snd (.snd (.snd (.snd (.snd .v1)))))))
            (pPure (Γ := GLk) .none) (pPure (Γ := GLk) (.fst .v0))
            (pSnd0 fun _ hp => hp.2)) <~ (by omega)
    · exact (pBucketHonestSome (Γ := CEnt :: S6 :: Γ) (fCap := fCap + 1) bc (fun _ hp => by aux_cons hp.2)
        (pFst1 fun _ hp => hp.1.mono le_rfl (Nat.le_succ _)) (pPure (.fst (.snd (.snd .v1))))
        (pPure (.fst (.snd (.snd (.snd .v1))))) (pPure (.snd (.snd (.snd (.snd (.snd .v1))))))
        (pPure (.fst .v0)) (pPure (.snd .v0))) <~ (by dsimp only [Bbody]; omega)
  · dsimp only [prngBucketStartRecvMainC]
    let S4 : Ty SrcS := .prod prngBHsT (.prod .nat (.prod (.base .γ) (.base .t)))
    refine (pBind (Bk := 6450000) (pRet (pPair hh (pPair htE (pPair hγ htn)))) ?_) <~ (by omega)
    have hHon := pHonestCache (Γ := S4 :: Γ)
      (P := fun ρ' => P (envTl ρ') ∧ (BucketHsOK epCap fCap (envHd ρ').1 ∧ (True ∧ (True ∧ True))))
      (fun _ hp => by aux_cons hAux _ hp.1)
      (pPure (.tget (prngBucketHsCache (.fst .v0)) (.fst (.snd .v0))) (by bhs_noops)
        (fun _ _ _ => by bhs_fits)) (pPure (.snd (.snd (.snd .v1)))) bc.eqT
    refine (pCaseOpt (Bbody := 3200000) hHon ?_ ?_) <~ (by omega)
    · have hH0 : SOK_E (fun ρ' : Env (pCtx (S4 :: Γ)) =>
          P (envTl ρ') ∧ (BucketHsOK epCap fCap (envHd ρ').1 ∧ (True ∧ (True ∧ True))))
          (.fst .v0) (fun _ h => BucketHsOK epCap (fCap + 1) h) 0 :=
        pFst0 fun _ hp => hp.2.1.mono le_rfl (Nat.le_succ _)
      exact (pIte0 (Bbody := 0)
        ((OuterDFPrngLiftE.liftReE_and (OuterDFPrngLiftE.liftReE_and
            (pf (.not (.lt (.nat (qep + 1)) (.fst (.snd .v0)))), hqep1)
            (bucketParPaperAuthCfgEC_injectFullE_sessOK Δbucket tL par h2 htL (pPure (.fst (.snd .v0)))))
          (pf (.and (.bool tL.isSome) (.eqN (.fst (.snd .v0)) (.nat (healEpoch tL)))), htH)) <~T le_rfl)
        (pRetNoneH2 hH0) (pRetSomeNoneH hH0)) <~ (Nat.zero_le _)
    · exact pBucketHonestSome (Γ := CEnt :: S4 :: Γ) (fCap := fCap + 1) bc
        (fun _ hp => by aux_cons hAux _ hp.1) (pFst1 fun _ hp => hp.2.1.mono le_rfl (Nat.le_succ _))
        (pPure (.fst (.snd .v1))) (pPure (.fst (.snd (.snd .v1)))) (pPure (.snd (.snd (.snd .v1))))
        (pPure (.fst .v0)) (pPure (.snd .v0))

/-- **`prngBucketRevealSplitC` `SessOK` certificate** (`≤ 4,200,000`). -/
theorem prngBucketRevealSplitC_sessOK (hw64 : 64 ≤ w) (epCap fCap : ℕ) (tL : Option ℕ)
    (par gMain : Bool) (htH : Fits w (healEpoch tL)) (htL : ∀ x, tL = some x → Fits w x)
    {Γ : List (Ty SrcS)} {P : Env (pCtx Γ) → Prop} {hE : Expr SrcOO Γ prngBHsT}
    {ctxE : Expr SrcOO Γ (cGsTy pVpT)} {pE : Expr SrcOO Γ .bool} {vpE : Expr SrcOO Γ pVpT}
    {Qvp : Env (pCtx Γ) → pTy pVpT → Prop} (hvple : ∀ ρ vp0, Qvp ρ vp0 → vp0.2.2.2.2.2.2 ≤ epCap)
    (hh : SOK_E P hE (fun _ h => BucketHsOK epCap fCap h) 0)
    (hctx : SOK_E P ctxE (fun _ _ => True) 0) (hvp : SOK_E P vpE Qvp 0)
    (hWq : ∀ g x, Wd.q (.inr (.inr g)) x ≤ 4200000) :
    SOK_C P (prngBucketRevealSplitC tL par gMain hE ctxE pE vpE)
      (fun ρ (y : Option (pTy pPsT) × pTy prngBHsT) =>
        (∀ ps, y.1 = some ps → ∃ vp0, Qvp ρ vp0 ∧ psSameShapeAsPrngVp ps vp0) ∧
        BucketHsOK epCap fCap y.2) 4200000 := by
  let S3 : Ty SrcS := .prod prngBHsT (.prod (cGsTy pVpT) pVpT)
  let P3 : Env (pCtx (S3 :: Γ)) → Prop := fun ρ =>
    BucketHsOK epCap fCap (envHd ρ).1 ∧ Qvp (envTl ρ) (envHd ρ).2.2
  let Qout : Env (pCtx (S3 :: Γ)) → pTy (.prod (.opt pPsT) prngBHsT : Ty SrcS) → Prop := fun ρ y =>
    (∀ ps, y.1 = some ps → ∃ vp0, Qvp (envTl ρ) vp0 ∧ psSameShapeAsPrngVp ps vp0) ∧
    BucketHsOK epCap fCap y.2
  have hNone0 : ∀ {B : ℕ}, SOK_C P3 (.ret (.pair .none (.fst .v0))) Qout B := fun {_} =>
    pRetNoneH (pFst0 fun _ hp => hp.1)
  let Gr1 : List (Ty SrcS) := (.base .sig : Ty SrcS) :: S3 :: Γ
  have mkRev1 {h1E : Expr SrcOO Gr1 prngBHsT}
      (hh1 : SOK_E (fun ρ => P3 (envTl ρ)) h1E (fun _ h => BucketHsOK epCap fCap h) 0) :
      SOK_C (fun ρ => P3 (envTl ρ))
        (.ret (.pair (.some (realPartyE (.snd (.snd .v1)) (vpΓ (.snd (.snd .v1))) .v0
          (vpVS (.snd (.snd .v1))) (vpVR (.snd (.snd .v1))))) h1E))
        (fun ρ' y => Qout (envTl ρ') y) 0 :=
    pRevealRetSome (A := A) (Wd := Wd) (idOf := idOf) (B0 := B0) (Γ := Gr1)
      (vpE := .snd (.snd .v1)) (σE := .v0) (by simp [ExprOps, Expr.v1]) trivial (fun _ _ _ => trivial)
      (fun _ _ _ => trivial) (fun ρ' hp _ => by rcases ρ' with _ | ⟨_, _ | ⟨⟨_, _, _⟩, _⟩⟩; exact hp.2) hh1
  dsimp only [prngBucketRevealSplitC]
  cases gMain
  · dsimp only [prngBucketRevealForgedHdrC]
    refine (pBind (Bk := 0) (pRet (pPair hh (pPair hctx hvp)))
      (SessOK.conseq (P := P3) ?_ (fun _ hp => ⟨hp.2.1, hp.2.2.2⟩) (fun _ _ _ h => h) le_rfl)) <~ (by omega)
    exact pIte0 (Q := Qout) (Bbody := 0) (pPure (Γ := S3 :: Γ) _
        (by simp [orE, maxN, leN, vpTcurNat, CryptoGames.SM.Engine.cGsEpoch, ExprOps, Expr.v0])
        (fun _ _ _ => OuterDFEnginePureSOK.exprFitsW_orE ⟨trivial, htH⟩
          ⟨OuterDFEnginePureSOK.exprFitsW_maxN trivial trivial, htH⟩)) hNone0
      (pCaseOpt0 (Q := Qout) (Bbody := 0) (pPure (vpRoot (.snd (.snd .v0)))) hNone0
        (mkRev1 (pFst1 fun _ hp => hp.1)))
  · dsimp only [prngBucketRevealC]
    refine (pBind (Bk := 4200000) (pRet (pPair hh (pPair hctx hvp)))
      (SessOK.conseq (P := P3) ?_ (fun _ hp => ⟨hp.2.1, hp.2.2.2⟩) (fun _ _ _ h => h) le_rfl)) <~ (by omega)
    refine pCaseOpt0 (Q := Qout) (Bbody := 4200000)
      (resolveCorrRootE_ok (pPure (Γ := S3 :: Γ) (.fst .v0))
        (pPure (Γ := S3 :: Γ) (vpTcurNat (.snd (.snd .v0))) (by bhs_noops) (fun _ _ _ => by bhs_fits))
        (pPure (Γ := S3 :: Γ) (vpRoot (.snd (.snd .v0))))) ?_ ?_
    · refine pIte0 (Q := Qout) (Bbody := 4200000) (pPure (Γ := S3 :: Γ) _
          (by cases tL <;> simp [postLeakBucketE, CryptoGames.SM.Engine.cGsTL, CryptoGames.SM.ltOptE,
            optNatLit, maxN, leN, CryptoGames.SM.Engine.cGsEpoch]; all_goals bhs_noops)
          (fun ρ _ _ => ⟨⟨⟨exprFitsW_postLeakBucketE tL htL (.fst (.snd .v0)) ρ trivial,
            exprFitsW_isSomeE (prngBucketHsCorrRoot (.fst .v0)) ρ trivial⟩,
            trivial, htH⟩, trivial, OuterDFEnginePureSOK.exprFitsW_maxN trivial trivial⟩)) ?_ hNone0
      refine pBindOpt (Q := Qout) (Bbody := 0) (B := 4200000)
        (pQuery (Γ := S3 :: Γ) (A := A) (idOf := idOf) (B0 := B0) hw64 .corr (pUnit (Γ := S3 :: Γ)) hWq)
        (pRetNoneH (pFst1 fun _ hp => hp.1)) ?_ (by omega)
      let Gr2 : List (Ty SrcS) := (.base .sig : Ty SrcS) :: .opt (.base .sig) :: S3 :: Γ
      exact pRevealRetSome (A := A) (Wd := Wd) (idOf := idOf) (B0 := B0) (Γ := Gr2)
        (vpE := .snd (.snd .v2)) (σE := .v0) (by simp [ExprOps, Expr.v2]) trivial
        (fun _ _ _ => trivial) (fun _ _ _ => trivial)
        (fun ρ' hp _ => by rcases ρ' with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _, _⟩, _⟩⟩⟩; exact hp.2)
        (pNoOps (A := A) (Wd := Wd) (idOf := idOf) (B0 := B0) (Γ := Gr2) _ (by bhs_noops)
          (fun ρ' _ _ => ⟨exprFitsW_isSomeE (prngBucketHsLc (.fst .v2)) ρ' trivial, by split <;> bhs_fits⟩)
          (fun ρ' hp _ => by
            rcases ρ' with _ | ⟨σOut, _ | ⟨_, _ | ⟨⟨h0, _, vp0⟩, r⟩⟩⟩
            have he := hvple r vp0 hp.2; have hh1 := BucketHsOK.setCorrRoot σOut he hp.1
            dsimp only [prngBucketHsSetLc, prngBucketHsSetCorrRoot, prngBucketHsCache, prngBucketHsFTbl,
              prngBucketHsCorrRoot, prngBucketHsLc, vpTcurNat, compilePureAuxExpr, Expr.eval, Expr.v0,
              Expr.v2, ReductionDsl.MacroLift.mapVarAux, Env.get_cons_zero, Env.get_cons_succ]
            exact ite_both _ (BucketHsOK.setLc he hh1) hh1))
    · let h1E : Expr SrcOO Gr1 prngBHsT :=
        .ite (.and (.not (.lt (vpTcurNat (.snd (.snd .v1))) (.nat (healEpoch tL))))
            (.not (isSomeE (prngBucketHsCorrRoot (.fst .v1)))))
          (prngBucketHsSetCorrRoot (.fst .v1) (.some (.pair (vpTcurNat (.snd (.snd .v1))) .v0)))
          (.fst .v1)
      have hh1No : ExprOps (fun _ => False) h1E := by dsimp only [h1E]; bhs_noops
      exact (mkRev1 (pNoOps (A := A) (Wd := Wd) (idOf := idOf) (B0 := B0) (Γ := Gr1) _
        (by refine ⟨⟨by cases tL <;> simp [postLeakBucketE, CryptoGames.SM.Engine.cGsTL,
            CryptoGames.SM.ltOptE, optNatLit, ExprOps, Expr.v0, Expr.v1],
          by bhs_noops⟩, by bhs_noops⟩ |> fun hc => ⟨hc, ⟨hh1No, hh1No, hh1No, by bhs_noops⟩, hh1No⟩)
        (fun ρ' _ _ => by
          have hh1F : exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr PrngM h1E) ρ' :=
            ⟨⟨⟨trivial, htH⟩, exprFitsW_isSomeE (prngBucketHsCorrRoot (.fst .v1)) ρ' trivial⟩,
              by split <;> bhs_fits⟩
          refine ⟨⟨⟨exprFitsW_postLeakBucketE tL htL (.fst (.snd .v1)) ρ' trivial,
            exprFitsW_isSomeE (prngBucketHsLc (.fst .v1)) ρ' trivial⟩, trivial, htH⟩, ?_⟩
          split
          · exact ⟨hh1F, hh1F, hh1F, trivial⟩
          · exact hh1F)
        (fun ρ' hp _ => by
          rcases ρ' with _ | ⟨σ, _ | ⟨⟨h0, ctx0, vp0⟩, r⟩⟩
          have he := hvple r vp0 hp.2
          have hv1 : BucketHsOK epCap fCap
              ((compilePureAuxExpr PrngM h1E).eval (.cons σ (.cons (h0, ctx0, vp0) r))) := by
            simp only [h1E, prngBucketHsSetCorrRoot, prngBucketHsCache, prngBucketHsFTbl,
              prngBucketHsLc, vpTcurNat, compilePureAuxExpr, Expr.eval, Expr.v0, Expr.v1,
              ReductionDsl.MacroLift.mapVarAux, Env.get_cons_zero, Env.get_cons_succ]
            exact ite_both _ (BucketHsOK.setCorrRoot σ he hp.1) hp.1
          dsimp only [prngBucketHsSetLc, prngBucketHsCache, prngBucketHsFTbl,
            prngBucketHsCorrRoot, vpTcurNat, compilePureAuxExpr, Expr.eval, Expr.v1,
            ReductionDsl.MacroLift.mapVarAux, Env.get]
          exact ite_both _ (BucketHsOK.setLc he hv1) hv1))) <~ (Nat.zero_le _)

/-- **`isHonestHdrPRNGBucketE` `SessOK` certificate**: `≤ 3,250,000`. -/
theorem isHonestHdrPRNGBucketE_sessOK {Γ : List (Ty SrcS)} {P : Env (pCtx Γ) → Prop}
    {hE : Expr SrcOO Γ prngBHsT} {hdrE : Expr SrcOO Γ pHdrT} (hAux : ∀ ρ, P ρ → AuxEq Γ ρ)
    (hh : SOK_E P hE (fun _ _ => True) 0) (hhdr : SOK_E P hdrE (fun _ _ => True) 0)
    (hEqT : AuxOp .eqT (fun _ _ => True) 3250000) :
    SOK_E P (isHonestHdrPRNGBucketE hE hdrE) (fun _ _ => True) 3250000 := by
  let SH : Ty SrcS := .prod prngBHsT pHdrT
  let CEnt : Ty SrcS := .prod (.base .t) (.prod (.opt (.base .sig)) (.base .k))
  dsimp only [isHonestHdrPRNGBucketE]
  refine (liftReE_letE (Qb := fun _ _ => True) (Bb := 3250000) (pPair hh hhdr) ?_) <~T (by omega)
  refine (liftReE_caseOpt (Qa := fun _ _ => True) (Q := fun _ _ => True) (Bbody := 3250000)
    (pPure (Γ := SH :: Γ) (.snd (.snd .v0))) (fun _ _ _ _ => trivial)
    ((pPure (Γ := SH :: Γ) (.bool false)) <~T (Nat.zero_le _)) ?_) <~T (Nat.zero_add _).le
  refine (liftReE_caseOpt (Qa := fun _ _ => True) (Q := fun _ _ => True) (Bbody := 3250000)
    (pPure (Γ := .base .t :: SH :: Γ) (.tget (prngBucketHsCache (.fst .v1)) (.fst (.snd .v1)))
      (by bhs_noops) (fun _ _ _ => by bhs_fits))
    (fun _ _ _ _ => trivial) ((pPure (Γ := .base .t :: SH :: Γ) (.bool false)) <~T (Nat.zero_le _)) ?_) <~T
    (Nat.zero_add _).le
  exact (pOpAux (Γ := CEnt :: .base .t :: SH :: Γ) .eqT
      (pPure (Γ := CEnt :: .base .t :: SH :: Γ) (.pair (.fst .v0) .v1)) hEqT).conseq
    (fun _ hp => by aux_cons hAux _ hp.1.1.1) (fun _ _ _ _ => trivial) (by omega)

/-- **`redPRNGAuthDFPaperBucketSplitProgGen.finish` `SessOK` certificate** (`0` work). -/
theorem redPRNGBucketSplit_finish_sessOK (L B Δcka Δbucket qep maxSkip t0 : ℕ) (tL : Option ℕ)
    (par gMain : Bool) (h2 : Fits w 2) (hL : Fits w L) (ht0 : Fits w t0)
    (htL : ∀ x, tL = some x → Fits w x ∧ Fits w (2 + Δcka) ∧ Fits w (x + (2 + Δcka))) :
    SOK_C (fun _ => True)
      (redPRNGAuthDFPaperBucketSplitProgGen (ckaInitA := _) (ckaInitB := _) (ckaSend := _)
        (ckaReceive := _) (prngInit := _) (prngUp := _) (fsInitSender := _) (fsInitReceiver := _)
        (fsSend := _) (fsReceive := _) (eqT := _) (eqI := _) (eqM := _) (eqE := _) (lam := _)
        (defaultE := _) (sampKR := _) (sampKC := _) (sampCCoins := _) (sampI := _) (sampK := _)
        L B Δcka Δbucket qep maxSkip tL par gMain t0).finish (fun _ _ => True) 0 := by
  let stT : Ty SrcS := prngBucketRedEsTy
  let pT : Ty SrcS := .prod prngBucketEsTy (.opt .nat)
  dsimp only [redPRNGAuthDFPaperBucketSplitProgGen]
  refine (pBind (Bk := 0) (pRet (pPure (Γ := [stT, .bool]) (.pair (.fst .v0) (.snd .v0)))) ?_) <~ le_rfl
  refine pCaseOpt0 (Bbody := 0) (pPure (Γ := pT :: [stT, .bool]) (.snd .v0)) ?_
    (pRet (pPure (Γ := .nat :: pT :: [stT, .bool]) _ ?_ ?_))
  · exact pRetPure (Γ := pT :: [stT, .bool]) (A := A) (Wd := Wd) (idOf := idOf) (B0 := B0) (.bool false)
  · exact ⟨⟨⟨trivial, trivial⟩, OuterDFEnginePureSOK.exprOps_false_cAuthOKE L (2 + Δcka)
      (by cases tL <;> simp [optNatLit, ExprOps]) trivial trivial⟩,
      by cases gMain <;> simp [prngBucketHsLc, esH, ExprOps, Expr.v0, Expr.v1]⟩
  · intro ρ _ _
    refine ⟨⟨⟨trivial, trivial⟩, OuterDFEnginePureSOK.exprFitsW_cAuthOKE PrngM L (2 + Δcka)
        h2 hL (optNatLit tL) .v0 (CryptoGames.SM.Engine.esG (.fst .v1)) ρ
        (exprFitsW_optNatLit tL (fun x hx => (htL x hx).1) ρ) trivial trivial fun x hx => ?_⟩,
      ⟨trivial, ?_⟩⟩
    · cases h : tL with
      | none => simp [optNatLit, compilePureAuxExpr, Expr.eval, h] at hx
      | some y =>
        simp only [optNatLit, compilePureAuxExpr, Expr.eval, h, Option.some.injEq] at hx
        subst hx; exact (htL y h).2
    · cases gMain
      · exact trivial
      · change exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr PrngM
          (.caseOpt (prngBucketHsLc (esH (.fst .v1))) (.bool true) (.not (.lt .v0 (.nat t0))))) ρ
        refine ⟨trivial, ?_⟩
        cases ((compilePureAuxExpr PrngM (prngBucketHsLc (esH (.fst .v1)))).eval ρ) with
        | none => exact trivial | some _ => exact ⟨trivial, ht0⟩

end PrngHooks

/-! ## §3. `dummyPrngDFShallowProg` `KitSessTriple` & Clamped Reducers -/

section DummyAndClamped

/-- Complete **`KitSessTriple` for unguarded `dummyPrngDFShallowProg`**. -/
theorem dummyPrngDFShallowProg_kitSessTriple {ℓ w n q : ℕ}
    {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (idOf : Party → IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Ans : AnsPred (sessReI ℓ w Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (by omega))}
    (hfin : GsuppFiniteAll (sessReI ℓ w Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (by omega)) Ans)
    (qc : QueryCode (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt))) :
    KitSessTriple hw64 hw192 hfin qc
      (compilePureAuxRed (prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam 0 ($ᵗ (BitVec 256)))
        (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam)
        (dummyPrngDFShallowProg Dh encPt C ℓ encT idOf lam))
      (fun _ (s : Unit × (IdentityKey × IdentityKey)) => s.2 = (idOf .A, idOf .B))
      (outerDFQinOf Pt ℓ w n)
      (fun qt r => Fig8DFRMatch qt r ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q r)
      q 560000 0 0 := by
  have hw0 : 0 < w := by omega
  let M := prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam 0 ($ᵗ (BitVec 256))
  let R := dummyPrngDFShallowProg Dh encPt C ℓ encT idOf lam
  let NoneOut : (fig8SrcRDFT ℓ Pt).denote → Prop := fun r =>
    (∀ ct, r ≠ .inl (.inl (.inl (.inl (.inl (some ct)))))) ∧
    (∀ ct, r ≠ .inl (.inl (.inl (.inl (.inr (some ct)))))) ∧
    (∀ rr, r ≠ .inl (.inl (.inl (.inr (some rr))))) ∧ (∀ rr, r ≠ .inl (.inl (.inr (some rr)))) ∧
    (∀ st, r ≠ .inl (.inr (some st))) ∧ (∀ rr, r ≠ .inr (some rr))
  exact ckaDF_kitSessTriple_of (n := n) (q := q) hw64 hw192 hfin qc idOf
    M.opMacro M.sampMacro M.queryMacro R
    (fun _ s => s.2 = (idOf .A, idOf .B)) (fun _ => True) (fun _ _ => True) (fun _ y => NoneOut y.1)
    (fun _ s _ _ => ⟨trivial, idKey_valFitsW (ℓ := ℓ) (Pt := Pt) hw64 s.2.1,
      idKey_valFitsW (ℓ := ℓ) (Pt := Pt) hw64 s.2.2⟩)
    (pureAux_ret (I := prngTargetIface ℓ Pt) M (Γ := [.unit])
      (pureAux_of_noOps (I := prngTargetIface ℓ Pt) M (Γ := [.unit]) (.pair .unit .unit)
        (Q := fun _ _ => True) (by simp [ExprOps]) (fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW])
        (fun _ _ _ => trivial)))
    (fun _ _ _ => rfl) (by omega) (fun _ _ _ _ h => ⟨trivial, h⟩)
    (fun _ _ _ _ => by
      change SessOK w (aEnc ℓ Pt) Ans _ _
        (liftReC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0 (compilePureAuxComp M R.handle)) _ 0
      dsimp only [M, R, dummyPrngDFShallowProg, compilePureAuxComp, compilePureAuxExpr, Expr.v0,
        Expr.v1, ReductionDsl.MacroLift.mapVarAux, ReductionDsl.liftRen]
      iterate 5
        refine OuterDFPrngLiftE.liftReC_caseSum (W := PrngG Pt) (Qa := fun _ _ => True)
          (Qb := fun _ _ => True) (Bbody := 0) (liftReE_var _ _) (fun _ _ _ _ => trivial)
          (fun _ _ _ _ => trivial) ?_
          (OuterDFPureAuxSOK.liftReE_of_noOps (W := PrngG Pt) _ (by simp [ExprOps])
            (fun _ _ _ => by simp [exprFitsW]) (fun _ _ _ => by simp [NoneOut, Expr.eval]))
      exact OuterDFPureAuxSOK.liftReE_of_noOps (W := PrngG Pt) _ (by simp [ExprOps])
        (fun _ _ _ => by simp [exprFitsW]) (fun _ _ _ => by simp [NoneOut, Expr.eval]))
    (fun _ _ qt r _ hr _ => ⟨rfl, fig8AdaptRDF_match_and_outBound qt r (fun _ h => (hr.1 _ h).elim)
      (fun _ h => (hr.2.1 _ h).elim) (fun _ h => (hr.2.2.1 _ h).elim)
      (fun _ h => (hr.2.2.2.1 _ h).elim) (fun _ h => (hr.2.2.2.2.1 _ h).elim)
      (fun _ h => (hr.2.2.2.2.2 _ h).elim)⟩) le_rfl
    (fun _ _ => ckaDF_finish_true_of_core hw64 idOf M.opMacro M.sampMacro M.queryMacro R
      (fun _ h => h)
      (pureAux_ret (I := prngTargetIface ℓ Pt) M (Γ := [.unit, .bool])
        (pureAux_of_noOps (I := prngTargetIface ℓ Pt) M (Γ := [.unit, .bool]) (.bool false)
          (by simp [ExprOps]) (fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW])
          (fun _ _ _ => trivial))) le_rfl)

/-- **Generic `DFSimPkg` for clamped `B_prng_u` at `(tL, par, t)` (`#58`)**. -/
noncomputable def dfSimPkg_B_prng_u_of_kitTriple {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hQMax : Fits w (sessQueryMaxF8 ℓ n))
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt))
      (sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w
        (pos_of_ramWordWindow hWin)))}
    (hfin : GsuppFiniteAll _ Ans)
    (qc : QueryCode (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)))
    {xDI xDS xDF : ℕ} (hxDI : 560000 ≤ xDI) (tL : Option ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1)) (par : Bool) (t : ℕ)
    (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2))
    (hCore : ∀ qep_c : ℕ, qep_c ≤ q + 4 → tL ∈ admissibleLastLeakGuesses 4 (qep_c + 1 + 1) →
      t ∈ Finset.Ico (healEpoch tL) (qep_c + 1 + 2) → ∀ (gMain : Bool) (t0 : ℕ),
      t0 ≤ t → healEpoch tL ≤ t0 →
      ∃ Reach, KitSessTriple hWin.1 hWin.2 hfin qc
        (compilePureAuxRed
          (prngPureAuxBundle ℓ Pt C Dh encPt encT (idsOf idA idB) lam ((q + 1) * (maxForwardJumps + 1))
            ($ᵗ (BitVec 256)))
          (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT (idsOf idA idB) lam)
          (redPRNGAuthDFPaperBucketSplitProg (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1
            (qep_c + 1) maxForwardJumps tL par gMain t0))
        Reach (outerDFQinOf Pt ℓ w n)
        (fun qt r => Fig8DFRMatch qt r ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q r)
        q xDI xDS xDF) :
    DFSimPkg C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w (pos_of_ramWordWindow hWin) n q
      Ans qc (outerDFQinOf Pt ℓ w n) q xDI xDS xDF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_prng_u
        tL par t) :=
  dfSimPkg_clamped_of_kitTriple C K idA idB Dh encPt encT decT lam (prngTargetIface ℓ Pt)
    hWin hQMax hfin qc (fun r => r.B_prng_u tL par t)
    (fun k => tL ∈ admissibleLastLeakGuesses 4 (k + 1 + 1) ∧ t ∈ Finset.Ico (healEpoch tL) (k + 1 + 2))
    ⟨htL, ht⟩ (fun _ => by rw [v1SessionRedsHaltedRaw_eq]) (fun _ => rfl)
    (fun qep_c _ _ => v1SessionRedsHaltedClamped_B_prng_u_redOps (Pt := Pt) (ℓ := ℓ)
      C K idA idB Dh encPt encT decT lam qep_c q tL par t) fun qep_c hqep ⟨htLc, htc⟩ => by
    have htIco := Finset.mem_Ico.1 htc
    by_cases h1 : CryptoGames.SM.Construction.DeliverForge.isActiveBucketEpoch (3 + 1) tL par t = true
    · have heqR : (v1SessionRedsPaper (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep_c q).B_prng_u
          tL par t = compilePureAuxRed
          (prngPureAuxBundle ℓ Pt C Dh encPt encT (idsOf idA idB) lam ((q + 1) * (maxForwardJumps + 1))
            ($ᵗ (BitVec 256))) (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT (idsOf idA idB) lam)
          (redPRNGAuthDFPaperBucketSplitProg (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 (qep_c + 1)
            maxForwardJumps tL par false t) := by
        dsimp only [v1SessionRedsPaper, redPRNGAuthDFPaperBucketHybridAtomicProg]
        simp only [h1, ↓reduceIte]; unfold compilePrngDFAtomic; exact guardRed_pos hℓ _ _ _ _
      rw [heqR]; exact hCore qep_c hqep htLc htc false t le_rfl htIco.1
    · by_cases h2 : (decide (healEpoch tL < t) &&
          CryptoGames.SM.Construction.DeliverForge.isActiveBucketEpoch (3 + 1) tL par (t - 1)) = true
      · have heqR : (v1SessionRedsPaper (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep_c q).B_prng_u
            tL par t = compilePureAuxRed
            (prngPureAuxBundle ℓ Pt C Dh encPt encT (idsOf idA idB) lam ((q + 1) * (maxForwardJumps + 1))
              ($ᵗ (BitVec 256))) (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT (idsOf idA idB) lam)
            (redPRNGAuthDFPaperBucketSplitProg (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 (qep_c + 1)
              maxForwardJumps tL par true (t - 1)) := by
          dsimp only [v1SessionRedsPaper, redPRNGAuthDFPaperBucketHybridAtomicProg]
          simp only [h1, h2, ↓reduceIte]; unfold compilePrngDFAtomic; exact guardRed_pos hℓ _ _ _ _
        have htHlt : healEpoch tL < t := by simp only [Bool.and_eq_true, decide_eq_true_eq] at h2; exact h2.1
        rw [heqR]; exact hCore qep_c hqep htLc htc true (t - 1) (Nat.sub_le _ _) (by omega)
      · have heqR : (v1SessionRedsPaper (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep_c q).B_prng_u
            tL par t = compilePureAuxRed
            (prngPureAuxBundle ℓ Pt C Dh encPt encT (idsOf idA idB) lam 0 ($ᵗ (BitVec 256)))
            (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT (idsOf idA idB) lam)
            (dummyPrngDFShallowProg Dh encPt C ℓ encT (idsOf idA idB) lam) := by
          dsimp only [v1SessionRedsPaper, redPRNGAuthDFPaperBucketHybridAtomicProg]
          simp only [h1, h2]; unfold dummyPrngStage2AtomicProg compilePrngDFAtomic
          exact guardRed_pos hℓ _ _ _ _
        rw [heqR]
        have hd := dummyPrngDFShallowProg_kitSessTriple (n := n) (q := q) C K (idsOf idA idB) Dh
          encPt encT decT lam hWin.1 hWin.2 hfin qc
        exact ⟨_, ⟨hd.reachVal, hd.init <~ hxDI,
          fun k hk qt hqt => (hd.handle k hk qt hqt) <~ (Nat.zero_le _),
          fun k hk => (hd.fin k hk) <~ (Nat.zero_le _)⟩⟩

end DummyAndClamped

/-! ## §4. Concrete `sessOpAnsCap` `PrngOpCerts` & Shared Step-Hook Witnesses -/

section ConcreteOpCapAndWitnesses

variable {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "sEnc" => aEnc ℓ Pt
local notation "opCapReI" hw0:max =>
  sessReI ℓ w Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0
local notation "opCapA" =>
  prngChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap
local notation "opCapW" hw0:max hw64:max hw192:max hfin:max =>
  Computational.Proofs.WordRAM.Session.AtomicT1.DynKit.W
    (sessDynKit hw64 hw192 RAMMacros.none hfin
      (prngSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap))
local notation "pOps" idOf:arg B0:arg => fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0
local notation "pM" idOf:arg B0:arg => prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
local notation "pVpT" => pVpT[ℓ, Pt]
local notation "pHdrT" => pHdrT[ℓ, Pt]
local notation "pCtx" Γ:arg => mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (Ty.prod IdKey IdKey) Γ
local notation "SlotH" => 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) < 2 ^ w
local notation "OpSOK[" hw0 "," hw64 "," hw192 "," hfin "]" =>
  SessOK (I := opCapReI hw0) w sEnc opCapA (opCapW hw0 hw64 hw192 hfin)
local notation "OpE[" hw0 "]" => liftReE C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0
local notation "OpC[" hw0 "]" => liftReC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0

local macro "qb_omega" : tactic =>
  `(tactic| (dsimp only [primQueryBnd_prng_opCap, primQueryBnd_of_sessDynKit_opCap,
    sessOpAnsCap]; omega))

/-- Uniform `4,200,000` oracle query bound for all `PRNGTag`s under `sessOpAnsCap`. -/
theorem prngChalBnd_4200000 (hw0 : 0 < w) (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hfin : GsuppFiniteAll (opCapReI hw0) opCapA) (g : PRNGTag)
    (x : ((prngTargetIface ℓ Pt).dom g).denote) :
    (opCapW hw0 hw64 hw192 hfin).q (.inr (.inr g)) x ≤ 4200000 :=
  ((prngChalBnd_of_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
    (lam := lam) (capChal := ckaPrngAnsCap) hw0 hw64 hw192 (sessOpAnsCap ℓ) hfin
    (fun p => (hPt p).trans (by decide))).ok g x).trans
    (by dsimp only [prngChalBnd_of_opCap, ckaPrngAnsCap]; omega)

/-- Complete `PrngOpCerts` instance under `sessOpAnsCap` from `hSlot`. -/
theorem prngOpCerts_opCap (hw0 : 0 < w) (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hfin : GsuppFiniteAll (opCapReI hw0) opCapA) (idOf : Party → IdentityKey) (B0 B : ℕ)
    (hB0 : Fits w (B0 + maxForwardJumps)) (hB : Fits w B) (hSlot : SlotH) :
    PrngOpCerts (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (hw0 := hw0) (A := opCapA)
      (Wd := opCapW hw0 hw64 hw192 hfin) idOf B0 B n := by
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 := fun p => (hPt p).trans (by decide)
  have hHeads := prngFitsBytesHeads_of_slotHeadroom hSlot
  let pa := primAnsOk_prng_opCap (ℓ := ℓ) (capChal := ckaPrngAnsCap) C K Dh encPt encT decT lam hw0
  let qb := primQueryBnd_prng_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) hw0 hw64 hw192 hfin hPt768
  have hqb : qb.qPtEnc = 3164048 + w ∧ qb.qHmac1 = 3114048 + w ∧ qb.qDerive = 3144048 + w ∧
      qb.qAesEnc = 54812 * ℓ + 49234768 + w ∧ qb.qSigEncBase = 54036 * ℓ + 49314768 + w ∧
      qb.qSigEncSlope = 873 ∧ qb.qMacBase = 3164048 + w ∧ qb.qMacSlope = 873 ∧
      qb.qAesDecBase = 54036 * ℓ + 49234768 + w ∧ qb.qAesDecSlope = 873 ∧
      qb.qPtBase = 3089048 + w ∧ qb.qPtLam = 3089048 + w ∧ qb.qPtDh = 3189048 + w ∧
      qb.qExtractPrf = 3189048 + w ∧ qb.qRootExpand = 3114048 + w ∧
      qb.qPtEq = 3239048 + w ∧ qb.qSamplePt = 3089048 + w :=
    Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap.primQueryBnd_opCap_eqs
      (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      _ hw0 _ hw64 hw192 hfin hPt768
  obtain ⟨hqPtEnc, hqHmac1, hqDerive, hqAesEnc, hqSigEncBase, hqSigEncSlope, hqMacBase,
    hqMacSlope, hqAesDecBase, hqAesDecSlope, hqPtBase, hqPtLam, hqPtDh, hqExtractPrf,
    hqRootExpand, hqPtEq, _⟩ := hqb
  have hbc : sessOpByteCap ℓ = 2 * ℓ + 1820 := sessOpByteCap_eq ℓ
  have hdivM : (prngPqB ℓ + prngAddrB ℓ) / w ≤ (prngPqB ℓ + prngAddrB ℓ) / 64 :=
    Nat.div_le_div_left hw64 (by decide)
  have hdivE : sessOpByteCap ℓ / w ≤ sessOpByteCap ℓ / 64 := Nat.div_le_div_left hw64 (by decide)
  refine
    { hw64 := hw64, hWSamp := le_rfl, hWq := prngChalBnd_4200000 hw0 hw64 hw192 hPt hfin
      ckaInitA := (ckaInitAExpr_ok hw64 hPt768 qb _) <~
        (by rw [hqPtBase, hqPtDh]; clear * - hw192; omega)
      ckaInitB := ckaInitBExpr_ok _
      ckaSend := (ckaSendExpr_ok hw64 hPt768 qb _) <~
        (by rw [hqPtBase, hqPtDh]; clear * - hw192; omega)
      ckaReceive := (ckaRecvExpr_ok hw64 hPt768 qb _) <~
        (by rw [hqPtBase, hqPtDh]; clear * - hw192; omega)
      prngUp := (prngUpExpr_ok hw64 qb _) <~
        (by rw [hqExtractPrf, hqRootExpand]; clear * - hw192; omega)
      fsInitSender := fsInitSendExpr_ok hw64 _, fsInitReceiver := fsInitRecvExpr_ok hw64 _
      eqT := (eqPtExpr_ok qb _) <~ (by rw [hqPtEq]; clear * - hw192; omega)
      eqI := (eqPtExpr_ok qb _) <~ (by rw [hqPtEq]; clear * - hw192; omega)
      lamI := (lamIExpr_ok hw64 hPt768 qb _) <~ (by rw [hqPtLam]; clear * - hw192; omega)
      fsSend := (fsSendExpr_ok hw64 qb pa (fun _ h => h.1.1) (fun _ h => h.1.2) hHeads.1).conseq
        (fun _ h => h) (fun _ _ _ h => ⟨h.1, h.2.1, h.2.2⟩)
        (by
          dsimp only [prngBfsSendOpCap, shiftedBfsSendOpCap]
          rw [hbc, hqHmac1, hqDerive, hqAesEnc, hqPtEnc, hqSigEncSlope, hqSigEncBase]
          clear * - hw192; omega)
      fsReceive := ckaOpMacro_fsReceive_ok hw64 idOf qb B0 B (prngSerB ℓ n) (prngBfsRecvOpCap ℓ w n)
        hB0 hB hHeads.2.1 (fun _ h => h) (fun _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 => ⟨h1, h2, h3, h4, h5, h6⟩)
        (fun _ _ => trivial)
        (by
          dsimp only [prngBfsRecvOpCap, shiftedBfsRecvOpCap]
          rw [hqMacSlope, hqAesDecSlope, hqHmac1, hqDerive, hqPtEnc, hqMacBase, hqAesDecBase]
          clear * - hw64 hw192; omega)
      eqM := (eqMExpr_ok hw64 qb (fun ρ h => h.1) hHeads.2.2.1) <~
        (by dsimp only [prngBeqMOpCap, prngPqB, prngAddrB, sessSendMaxF8] at hdivM ⊢; clear * - hdivM; omega)
      eqE := (eqEExpr_ok hw64 qb (fun ρ h => h.1) hHeads.2.2.2) <~
        (by rw [hbc] at hdivE ⊢; dsimp only [prngBeqEOpCap]; clear * - hdivE; omega)
      defaultE := defaultEExpr_ok hw64 qb _ }

end ConcreteOpCapAndWitnesses

section OpCapHooks

variable {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {hw0 : 0 < w} {hw64 : 64 ≤ w} {hw192 : w ≤ 192}
  {hfin : GsuppFiniteAll (sessReI ℓ w Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0)
    (prngChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap)}
  {idOf : Party → IdentityKey} {B0 B : ℕ}

local notation "sEnc" => aEnc ℓ Pt
local notation "opCapReI" hw0_:max =>
  sessReI ℓ w Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0_
local notation "opCapA" =>
  prngChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap
local notation "opCapW" hw0_:max hw64_:max hw192_:max hfin_:max =>
  Computational.Proofs.WordRAM.Session.AtomicT1.DynKit.W
    (sessDynKit hw64_ hw192_ RAMMacros.none hfin_
      (prngSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w hw0_ (sessOpAnsCap ℓ) ckaPrngAnsCap))
local notation "pOps" idOf_:arg B0_:arg => fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf_ lam B0_
local notation "pM" idOf_:arg B0_:arg => prngPureAuxBundle ℓ Pt C Dh encPt encT idOf_ lam B0_ ($ᵗ (BitVec 256))
local notation "pVpT" => pVpT[ℓ, Pt]
local notation "pCtx" Γ:arg => mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (Ty.prod IdKey IdKey) Γ
local notation "OpSOK[" hw0_ "," hw64_ "," hw192_ "," hfin_ "]" =>
  SessOK (I := opCapReI hw0_) w sEnc opCapA (opCapW hw0_ hw64_ hw192_ hfin_)
local notation "OpE[" hw0_ "]" => liftReE C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0_
local notation "OpC[" hw0_ "]" => liftReC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0_

/-- Concrete `RecvOpSOK` under `sessOpAnsCap` with `B_eqE = 45,000,000` (`ℓ < 10 ^ 6`). -/
theorem prngRecvOpSOK_opCap (hℓ : ℓ < 10 ^ 6) (epCap maxAccCap : ℕ)
    (hops : PrngOpCerts (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (hw0 := hw0) (A := opCapA)
      (Wd := opCapW hw0 hw64 hw192 hfin) idOf B0 B n) :
    RecvOpSOK (I := prngTargetIface ℓ Pt) (hw0 := hw0) (enc := sEnc) (A := opCapA)
      (Wd := opCapW hw0 hw64 hw192 hfin) (pM idOf B0) epCap maxAccCap
      (fun aux => aux = (idOf .A, idOf .B)) (prngRecOK ℓ epCap) (prngHdrCtOK ℓ n) (prngOutMsgOK ℓ n)
      (fun _ _ aux => aux = (idOf .A, idOf .B))
      (fun c1 c2 aux => prngEqEPre ℓ n (c1, c2) ∧ aux = (idOf .A, idOf .B))
      (fun m1 m2 aux => prngEqMPre ℓ n (m1, m2) ∧ aux = (idOf .A, idOf .B))
      3250000 45000000 (prngBeqMOpCap ℓ) :=
  { eqT_rec := fun _ _ _ _ _ haux _ _ _ _ => haux, eqT_hdr := fun _ _ _ _ _ haux _ _ _ _ => haux
    eqE_rec := fun _ _ _ haux hr hc =>
      ⟨⟨(Nat.min_le_left _ _).trans hr.2.2.2,
        by have := hr.2.2.2; dsimp only [prngEqEPre] at *; omega,
        by have := hc.2.2
           dsimp only [prngEqEPre, prngSerB, OuterDFRegimeShiftedPkg.serCap, sessQueryMaxF8] at *
           omega⟩, haux⟩
    eqM_out := fun _ _ m' r _ haux _ _ hm hr =>
      ⟨⟨by have := Nat.min_le_right m'.1.2.1.length r.2.1.1.2.1.length
           have := Nat.min_le_right (optBytesLen m'.1.2.2.2) (optBytesLen r.2.1.1.2.2.2)
           dsimp only [prngEqMPre, prngOutMsgOK, prngRecOK, prngSendMsgOK] at hm hr ⊢; omega,
        by dsimp only [prngEqMPre, prngOutMsgOK, prngRecOK, prngSendMsgOK] at hm hr ⊢; omega,
        by dsimp only [prngEqMPre, prngOutMsgOK, prngRecOK, prngSendMsgOK] at hm hr ⊢; omega,
        by dsimp only [prngEqMPre, prngOutMsgOK, prngRecOK, prngSendMsgOK] at hm hr ⊢; omega,
        by dsimp only [prngEqMPre, prngOutMsgOK, prngRecOK, prngSendMsgOK] at hm hr ⊢; omega⟩, haux⟩
    heqT := hops.eqT, heqE := hops.eqE <~ (prngBeqEOpCap_le hℓ), heqM := hops.eqM }

private theorem opPure {Γ : List (Ty (ckaSrcSig ℓ Pt))} {t : Ty (ckaSrcSig ℓ Pt)}
    {P : Env (pCtx Γ) → Prop} {Q : Env (pCtx Γ) → (mapTy (fSortCKA ℓ Pt) t).denote → Prop}
    (e : Expr (pOps idOf B0) Γ t) (hno : ExprOps (fun _ => False) e)
    (hfit : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → exprFitsW w sEnc (compilePureAuxExpr (pM idOf B0) e) ρ)
    (hpost : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → Q ρ ((compilePureAuxExpr (pM idOf B0) e).eval ρ)) :
    OpSOK[hw0, hw64, hw192, hfin] P (OpE[hw0] (compilePureAuxExpr (pM idOf B0) e)) Q 0 :=
  pureAux_of_noOps (I := prngTargetIface ℓ Pt) (enc := sEnc) (pM idOf B0) e hno hfit hpost

-- Needed because SendHooksStepSOK.defaultE_ok unfolds prngPureAuxBundle.opMacro AST (> 8000 depth).
set_option maxRecDepth 100000 in
/-- Generic PRNG `SendHooksStepSOK` constructor shared by Shifted (`#55`) and Bucket (`#58`). -/
private theorem prngSendStepHooks_of {hsT : Ty (ckaSrcSig ℓ Pt)}
    (hk : CryptoGames.SM.Engine.HooksC (pOps idOf B0) (prngSrcIface ℓ Pt) (.base .γ)
      (.opt (.base .sig)) (.base .ss) (.base .rs) hsT)
    {HsPre HsPost : (mapTy (fSortCKA ℓ Pt) hsT).denote → Prop}
    {CtxOK : (mapTy (fSortCKA ℓ Pt) (cGsTy pVpT)).denote → Prop}
    {tcCap sendCap skCap skPost epCap Bss : ℕ}
    (hHsMono : ∀ h, HsPre h → HsPost h) (htcEp : tcCap ≤ epCap)
    (hsend60 : sendCap + 1 < 2 ^ 60) (hskLe : skCap ≤ skPost)
    (hops : PrngOpCerts (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (hw0 := hw0) (A := opCapA)
      (Wd := opCapW hw0 hw64 hw192 hfin) idOf B0 B n)
    (hFsSendEq : ∀ {Γ} (hE : Expr (pOps idOf B0) Γ hsT) ctxE pE tE ssE hdrE mE pairE,
      hk.fsSend hE ctxE pE tE ssE hdrE mE pairE =
        (.ret (.pair (.some (Expr.op (O := pOps idOf B0) .fsSend (.pair ssE (.pair hdrE mE)))) hE) :
          Comp (pOps idOf B0) (prngSrcIface ℓ Pt) Γ (.prod (.opt (.prod (.base .ss) (.base .ct))) hsT)))
    (hStartSend : ∀ {Γ : List (Ty (ckaSrcSig ℓ Pt))} (hE : Expr (pOps idOf B0) Γ hsT) ctxE pE tE γvE σE rE
      {P : Env (pCtx Γ) → Prop},
      (∀ ρ, P ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B)) →
      OpSOK[hw0, hw64, hw192, hfin] P (OpE[hw0] (compilePureAuxExpr (pM idOf B0) hE)) (fun _ h => HsPre h) 0 →
      OpSOK[hw0, hw64, hw192, hfin] P (OpE[hw0] (compilePureAuxExpr (pM idOf B0) ctxE)) (fun _ _ => True) 0 →
      OpSOK[hw0, hw64, hw192, hfin] P (OpE[hw0] (compilePureAuxExpr (pM idOf B0) tE)) (fun _ t => t ≤ epCap + 1) 0 →
      OpSOK[hw0, hw64, hw192, hfin] P (OpE[hw0] (compilePureAuxExpr (pM idOf B0) γvE)) (fun _ _ => True) 0 →
      OpSOK[hw0, hw64, hw192, hfin] P (OpE[hw0] (compilePureAuxExpr (pM idOf B0) σE)) (fun _ _ => True) 0 →
      OpSOK[hw0, hw64, hw192, hfin] P (OpE[hw0] (compilePureAuxExpr (pM idOf B0) rE)) (fun _ _ => True) 0 →
      OpSOK[hw0, hw64, hw192, hfin] P (OpC[hw0] (compilePureAuxComp (pM idOf B0)
          (hk.startSend hE ctxE pE tE γvE σE rE)))
        (fun _ y => (∀ res, y.1 = some res → shiftedSsInitPost res.2.2.2) ∧ HsPost y.2) Bss) :
    SendHooksStepSOK (I := prngTargetIface ℓ Pt) (hw0 := hw0) (enc := sEnc) (A := opCapA)
      (Wd := opCapW hw0 hw64 hw192 hfin) (pM idOf B0) hk (fun aux => aux = (idOf .A, idOf .B))
      HsPre HsPost CtxOK (PrngVpInv tcCap sendCap skCap) (PrngVpInv (tcCap + 1) sendCap skCap)
      (PrngVpInv (tcCap + 1) (sendCap + 1) skPost) (prngSendMsgOK ℓ) (prngSendCtOK ℓ epCap)
      epCap Bss (120000 * ℓ + 330000000) 65000 := by
  refine
    { hs_mono := hHsMono
      vpPre_mid := fun _ hv => hv.mono (Nat.le_succ _) le_rfl le_rfl
      vpMid_post := fun _ hv => hv.mono le_rfl (Nat.le_succ _) hskLe
      vpPre_tcur := fun _ hv => hv.tcur_le.trans htcEp
      vpMid_tcur := fun _ hv => hv.tcur_le.trans (Nat.succ_le_succ htcEp)
      startSend_ok := ?_, fsSend_ok := ?_
      defaultE_ok := hops.defaultE.conseq (fun _ h => h)
        (fun _ _ _ hct _ hep _ => ⟨hep, by rw [hct.1]; norm_num, by rw [hct.2]; simp⟩) le_rfl }
  · intro Γ hE ctxE pE tE γvE σE rE s0E P hNo hPre
    let P' : Env (pCtx Γ) → Prop := fun ρ => P ρ ∧ EnvFitsW w sEnc ρ
    have pT {t : Ty (ckaSrcSig ℓ Pt)} (e : Expr (pOps idOf B0) Γ t) (hno : ExprOps (fun _ => False) e)
        (hfit : ∀ ρ, P' ρ → EnvFitsW w sEnc ρ → exprFitsW w sEnc (compilePureAuxExpr (pM idOf B0) e) ρ) :=
      pureAux_of_noOps (I := prngTargetIface ℓ Pt) (hw0 := hw0) (A := opCapA)
        (Wd := opCapW hw0 hw64 hw192 hfin) (enc := sEnc) (P := P') (Q := fun _ _ => True)
        (pM idOf B0) e hno hfit (fun _ _ _ => trivial)
    exact sessOK_conseq_env (hStartSend hE ctxE pE tE γvE σE rE (P := P')
        (fun ρ hp => (hPre ρ hp.1 hp.2).1)
        (opPure hE hNo.1 (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.1) (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.1))
        (pT ctxE hNo.2.1 fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.2.1)
        (opPure tE hNo.2.2.2.1 (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.2.2.2.1)
          (fun ρ hp _ => by
            have h := hPre ρ hp.1 hp.2; rw [h.2.2.2.2.2.2.1]
            exact Nat.succ_le_succ (h.2.2.2.1.tcur_le.trans htcEp)))
        (pT γvE hNo.2.2.2.2.1 fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.2.2.2.2.1)
        (pT σE hNo.2.2.2.2.2.1 fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.2.2.2.2.2.1)
        (pT rE hNo.2.2.2.2.2.2 fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.2.2.2.2.2.2))
      (fun ρ _ hp hρ hy => ⟨hy.2, fun γ' T' σ' ss hEq =>
        (hPre ρ hp hρ).2.2.2.1.stepStartSend γ' T' σ' (hy.1 _ hEq)⟩) le_rfl
  · intro Γ hE ctxE pE tE ssE hdrE mE pairE s1E P hNo hPre
    rw [hFsSendEq]
    let P' : Env (pCtx Γ) → Prop := fun ρ => P ρ ∧ EnvFitsW w sEnc ρ
    have hCall := prngFsOp_gen (hw0 := hw0) (A := opCapA) (Wd := opCapW hw0 hw64 hw192 hfin)
      (idOf := idOf) (B0 := B0) (P := P') .fsSend (argE := .pair ssE (.pair hdrE mE))
      (fun ρ hp => (hPre ρ hp.1 hp.2).1)
      (opPure hE hNo.1 (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.2.1) (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.1))
      ((liftReE_pair
          (opPure ssE hNo.2.2.2.2.1 (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.2.2.2.2.2.1) (fun _ _ _ => rfl))
          (liftReE_pair
            (opPure hdrE hNo.2.2.2.2.2.1 (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.2.2.2.2.2.2.1) (fun _ _ _ => rfl))
            (opPure mE hNo.2.2.2.2.2.2.1 (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (fun _ _ _ => rfl)))) <~ le_rfl)
      (fun ρ ⟨ss, _, m⟩ hp ⟨hss, _, hm⟩ => by
        have h := hPre ρ hp.1 hp.2; have hmOK := hm ▸ h.2.2.2.2.2.2.2.1
        exact ⟨Nat.lt_of_le_of_lt (Nat.succ_le_succ
          (h.2.2.2.1.vs_le ss (h.2.2.2.2.1.trans (congrArg some hss)))) hsend60, hmOK.1, hmOK.2⟩)
      hops.fsSend
    exact sessOK_conseq_env hCall (fun ρ _ hp hρ hy => ⟨hy.2, fun v' ct hEq => by
      obtain ⟨⟨_, _, _⟩, ⟨rfl, rfl, rfl⟩, hpost⟩ := hy.1 (v', ct) hEq
      have h := hPre ρ hp hρ; have hs1 := h.2.2.2.1
      have hlt : ct.1 < 2 ^ 60 := by
        rw [hpost.2.1]; exact Nat.lt_of_le_of_lt (Nat.succ_le_succ (hs1.vs_le _ h.2.2.2.2.1)) hsend60
      exact ⟨(hs1.stepFsSend h.2.2.2.2.1 hpost.1).mono le_rfl le_rfl hskLe,
        ⟨hs1.tcur_le.trans (Nat.succ_le_succ htcEp), hlt, hpost.2.2⟩⟩⟩) (prngBfsSendOpCap_le ℓ)

/-- Generic PRNG `RecvHooksStepSOK` constructor shared by Shifted (`#55`) and Bucket (`#58`). -/
private theorem prngRecvStepHooks_of {hsT : Ty (ckaSrcSig ℓ Pt)}
    (hk : CryptoGames.SM.Engine.HooksC (pOps idOf B0) (prngSrcIface ℓ Pt) (.base .γ)
      (.opt (.base .sig)) (.base .ss) (.base .rs) hsT)
    {HsPre HsPost : (mapTy (fSortCKA ℓ Pt) hsT).denote → Prop}
    {tcCap sendCap sendPost skCap epCap idxCap maxAccCap used Bsr : ℕ}
    (hHsMono : ∀ h, HsPre h → HsPost h) (htc1Ep : tcCap + 1 ≤ epCap)
    (hsendLe : sendCap ≤ sendPost) (hBma : B ≤ maxAccCap)
    (hops : PrngOpCerts (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (hw0 := hw0) (A := opCapA)
      (Wd := opCapW hw0 hw64 hw192 hfin) idOf B0 B n)
    (hFsRecvEq : ∀ {Γ} (hE : Expr (pOps idOf B0) Γ hsT) ctxE pE tE vE hdrE ctE recE,
      hk.fsRecv hE ctxE pE tE vE hdrE ctE recE =
        (.ret (.pair (.some (Expr.op (O := pOps idOf B0) (.fsReceive B) (.pair vE (.pair hdrE ctE)))) hE) :
          Comp (pOps idOf B0) (prngSrcIface ℓ Pt) Γ
            (.prod (.opt (.opt (.prod (.base .rs) (.prod .nat (.base .msg))))) hsT)))
    (hCommitEq : ∀ {Γ} (hE : Expr (pOps idOf B0) Γ hsT) s1E pE oldE newE,
      hk.commit hE s1E pE oldE newE = (.ret (.pair (.some newE) hE) :
        Comp (pOps idOf B0) (prngSrcIface ℓ Pt) Γ (.prod (.opt pVpT) hsT)))
    (hStartRecv : ∀ {Γ' : List (Ty (ckaSrcSig ℓ Pt))} (hE : Expr (pOps idOf B0) Γ' hsT)
      ctxE pE tE γE σE tnE {P : Env (pCtx Γ') → Prop},
      (∀ ρ, P ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') = (idOf .A, idOf .B)) →
      OpSOK[hw0, hw64, hw192, hfin] P (OpE[hw0] (compilePureAuxExpr (pM idOf B0) hE)) (fun _ h => HsPre h) 0 →
      OpSOK[hw0, hw64, hw192, hfin] P (OpE[hw0] (compilePureAuxExpr (pM idOf B0) ctxE)) (fun _ _ => True) 0 →
      OpSOK[hw0, hw64, hw192, hfin] P (OpE[hw0] (compilePureAuxExpr (pM idOf B0) tE)) (fun _ _ => True) 0 →
      OpSOK[hw0, hw64, hw192, hfin] P (OpE[hw0] (compilePureAuxExpr (pM idOf B0) γE)) (fun _ _ => True) 0 →
      OpSOK[hw0, hw64, hw192, hfin] P (OpE[hw0] (compilePureAuxExpr (pM idOf B0) σE)) (fun _ _ => True) 0 →
      OpSOK[hw0, hw64, hw192, hfin] P (OpE[hw0] (compilePureAuxExpr (pM idOf B0) tnE)) (fun _ _ => True) 0 →
      OpSOK[hw0, hw64, hw192, hfin] P (OpC[hw0] (compilePureAuxComp (pM idOf B0)
          (hk.startRecv hE ctxE pE tE γE σE tnE)))
        (fun _ y => (∀ res, y.1 = some (some res) → shiftedRsInitPost res.2.2) ∧ HsPost y.2) Bsr) :
    RecvHooksStepSOK (I := prngTargetIface ℓ Pt) (hw0 := hw0) (enc := sEnc) (A := opCapA)
      (Wd := opCapW hw0 hw64 hw192 hfin) (pM idOf B0) hk epCap idxCap maxAccCap used
      (fun aux => aux = (idOf .A, idOf .B))
      (PrngVpInv tcCap sendCap skCap) (PrngVpInv (tcCap + 1) sendCap skCap)
      (PrngVpInv (tcCap + 1) sendPost (skCap + maxForwardJumps)) HsPre HsPost
      (prngRecOK ℓ epCap) (prngHdrCtOK ℓ n) (prngOutMsgOK ℓ n)
      Bsr (489 * n + 64000 * ℓ + 158100000000) 0 :=
  { hs_mono := hHsMono
    vp_pre_mid := fun _ hv => hv.mono (Nat.le_succ _) le_rfl le_rfl
    vp_mid_post := fun _ hv => hv.mono le_rfl hsendLe (Nat.le_add_right _ _)
    tcur_succ_le := fun _ hv => (Nat.succ_le_succ hv.tcur_le).trans htc1Ep
    startRecv_ok := fun {_} hE ctxE pE tE γE σE tnE {_ _ _} hAux hh hctx _ ht hγ hσ htn hInv =>
      (hStartRecv hE ctxE pE tE γE σE tnE hAux hh (hctx <~T le_rfl) (ht <~T le_rfl)
        (hγ <~T le_rfl) (hσ <~T le_rfl) (htn <~T le_rfl)).conseq (fun _ h => h)
        (fun ρ _ hp hy => ⟨hy.2, fun γ' σ' rs hEq =>
          let ⟨hs0, _, hctEq⟩ := hInv ρ hp; hs0.stepStartRecv hctEq γ' σ' (hy.1 _ hEq)⟩) le_rfl
    fsRecv_ok := fun {_} hE ctxE pE tE vE hdrE ctE recE {_ _ _} hAux hh _ _ _ hv hhdr hct _ hInv => by
      rw [hFsRecvEq]
      exact (prngFsOp_gen (hw0 := hw0) (A := opCapA) (Wd := opCapW hw0 hw64 hw192 hfin)
        (idOf := idOf) (B0 := B0) (.fsReceive B) (argE := .pair vE (.pair hdrE ctE)) hAux hh
        ((liftReE_pair hv (liftReE_pair hhdr hct)) <~ le_rfl)
        (fun ρ ⟨rs, _, _⟩ hp ⟨hrs, _, hctv⟩ => by
          obtain ⟨hs1, hcOK, _⟩ := hInv ρ hp; obtain ⟨hri, _, hsk⟩ := hs1.vr_ok _ rs hrs
          subst hctv; exact ⟨hcOK.2.2, hcOK.2.1, hri, hsk⟩) hops.fsReceive).conseq (fun _ h => h)
        (fun ρ _ hp hy => ⟨hy.2, fun v' idx ⟨pub, plain⟩ hEq => by
          obtain ⟨⟨rs, _, _⟩, ⟨hrs, _, rfl⟩, hpost⟩ := hy.1 _ hEq; obtain ⟨hs1, _, hle⟩ := hInv ρ hp
          dsimp only [shiftedFsRecvPost] at hpost
          exact ⟨hpost.2.2.2.1.trans hBma, ⟨hpost.2.2.2.2.1, hpost.2.2.2.2.2⟩,
            (hs1.stepFsRecv hle hrs hpost.1 hpost.2.1
              (hpost.2.2.1.trans (Nat.add_le_add_right (Nat.min_le_right _ _) _))).mono
              le_rfl hsendLe le_rfl⟩⟩) (prngBfsRecvOpCap_le_489n hw64)
    commit_ok := fun {_} hE s1E pE oldE newE {_} _ hh _ _ _ hnew => by
      rw [hCommitEq]
      exact (prngCommitGen_sessOK (idOf := idOf) (B0 := B0) hh hnew).conseq (fun _ h => h)
        (fun _ _ _ hy => ⟨hy.2, hy.1⟩) le_rfl }

/-- **Zero-residual `SendHooksSOK` instance** on `hooksPRNGC B mo` (`#55`). -/
theorem prngSendHooksSOK_opCap (mo : Mode) {tcCap sendCap skCap skPost epCap : ℕ}
    {CtxOK : (mapTy (fSortCKA ℓ Pt) (cGsTy pVpT)).denote → Prop}
    (htStar : Fits w mo.tStar) (htH : Fits w mo.tH) (htcEp : tcCap ≤ epCap)
    (hsend60 : sendCap + 1 < 2 ^ 60) (hskLe : skCap ≤ skPost)
    (hops : PrngOpCerts (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (hw0 := hw0) (A := opCapA)
      (Wd := opCapW hw0 hw64 hw192 hfin) idOf B0 B n) :
    SendHooksSOK (I := prngTargetIface ℓ Pt) (hw0 := hw0) (enc := sEnc) (A := opCapA)
      (Wd := opCapW hw0 hw64 hw192 hfin) (pM idOf B0) (hooksPRNGC B mo)
      (fun aux => aux = (idOf .A, idOf .B)) (fun _ => True) CtxOK
      (PrngVpInv tcCap sendCap skCap) (PrngVpInv (tcCap + 1) sendCap skCap)
      (PrngVpInv (tcCap + 1) (sendCap + 1) skPost) (prngSendMsgOK ℓ) (prngSendCtOK ℓ epCap) epCap
      prngShiftedBstartSend (120000 * ℓ + 330000000) 65000 :=
  let h := prngSendStepHooks_of (hooksPRNGC B mo) (HsPre := fun _ => True) (HsPost := fun _ => True)
    (CtxOK := CtxOK) (tcCap := tcCap) (sendCap := sendCap) (skCap := skCap) (skPost := skPost)
    (epCap := epCap) (Bss := prngShiftedBstartSend) (fun _ _ => trivial) htcEp hsend60 hskLe hops
    (fun _ _ _ _ _ _ _ _ => rfl) fun {_} hE ctxE pE tE γvE σE rE {_} hAux hh _ ht hγ hσ hr =>
      (prngStartSendC_ok (idOf := idOf) (B0 := B0) mo htStar htH hops.toPrngBaseCerts
        (ctxE := ctxE) (pE := pE) hAux hh (ht <~T le_rfl) hγ hσ hr).conseq (fun _ h => h)
        (fun _ _ _ hy => ⟨hy, trivial⟩) (by dsimp only [prngShiftedBstartSend]; omega)
  ⟨h.vpPre_mid, h.vpMid_post, h.vpPre_tcur, h.vpMid_tcur,
    fun {_} hE ctxE pE tE γvE σE rE s0E {_} hNo hPre => h.startSend_ok hE ctxE pE tE γvE σE rE s0E hNo
      fun ρ hp hρ => let ⟨a, b, c, d, ht, hγ, hσ, r⟩ := hPre ρ hp hρ; ⟨a, b, c, d, hγ, hσ, ht, r⟩,
    h.fsSend_ok, h.defaultE_ok⟩

/-- **Zero-residual `RecvHooksSOK` instance** on `hooksPRNGC B mo` (`#55`). -/
theorem prngRecvHooksSOK_opCap (mo : Mode)
    {tcCap sendCap sendPost skCap epCap idxCap maxAccCap used : ℕ}
    (htStar : Fits w mo.tStar) (htc1Ep : tcCap + 1 ≤ epCap)
    (hsendLe : sendCap ≤ sendPost) (hBma : B ≤ maxAccCap)
    (hops : PrngOpCerts (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (hw0 := hw0) (A := opCapA)
      (Wd := opCapW hw0 hw64 hw192 hfin) idOf B0 B n) :
    RecvHooksSOK (I := prngTargetIface ℓ Pt) (hw0 := hw0) (enc := sEnc) (A := opCapA)
      (Wd := opCapW hw0 hw64 hw192 hfin) (pM idOf B0) (hooksPRNGC B mo)
      epCap idxCap maxAccCap used (fun aux => aux = (idOf .A, idOf .B))
      (PrngVpInv tcCap sendCap skCap) (PrngVpInv (tcCap + 1) sendCap skCap)
      (PrngVpInv (tcCap + 1) sendPost (skCap + maxForwardJumps)) (fun _ => True)
      (prngRecOK ℓ epCap) (prngHdrCtOK ℓ n) (prngOutMsgOK ℓ n) prngShiftedBstartRecv
      (489 * n + 64000 * ℓ + 158100000000) 0 :=
  let h := prngRecvStepHooks_of (hooksPRNGC B mo) (HsPre := fun _ => True) (HsPost := fun _ => True)
    (tcCap := tcCap) (sendCap := sendCap) (sendPost := sendPost) (skCap := skCap) (epCap := epCap)
    (idxCap := idxCap) (maxAccCap := maxAccCap) (used := used) (Bsr := prngShiftedBstartRecv)
    (fun _ _ => trivial) htc1Ep hsendLe hBma hops (fun _ _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    fun {_} hE ctxE pE tE γE σE tnE {_} hAux hh _ ht hγ _ htn =>
      (prngStartRecvC_ok (idOf := idOf) (B0 := B0) mo htStar hops.toPrngBaseCerts
        (ctxE := ctxE) (pE := pE) (σvE := σE) hAux hh ht hγ htn).conseq (fun _ h => h)
        (fun _ _ _ hy => ⟨hy, trivial⟩) (by dsimp only [prngShiftedBstartRecv]; omega)
  ⟨h.vp_pre_mid, h.vp_mid_post, h.tcur_succ_le, h.startRecv_ok, h.fsRecv_ok, h.commit_ok⟩

/-- **Direct `SendHooksStepSOK` instance** on `hooksPRNGBucketSplitPaperC` (`#58`). -/
theorem prngBucketSplitSendHooksStepSOK_opCap (L Δbucket qep epCap fCap tcCap sendCap skCap : ℕ)
    (tL : Option ℕ) (par gMain : Bool) (t0 : ℕ)
    {CtxOK : (mapTy (fSortCKA ℓ Pt) (cGsTy pVpT)).denote → Prop}
    (h2 : Fits w 2) (hL : Fits w L) (hf1 : Fits w (fCap + 1)) (ht0 : Fits w t0)
    (htH : Fits w (healEpoch tL))
    (htL : ∀ x, tL = some x → Fits w x ∧ Fits w Δbucket ∧ Fits w (x + Δbucket))
    (htcEp : tcCap ≤ epCap) (hsend60 : sendCap + 1 < 2 ^ 60)
    (hops : PrngOpCerts (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (hw0 := hw0) (A := opCapA)
      (Wd := opCapW hw0 hw64 hw192 hfin) idOf B0 B n) :
    SendHooksStepSOK (I := prngTargetIface ℓ Pt) (hw0 := hw0) (enc := sEnc) (A := opCapA)
      (Wd := opCapW hw0 hw64 hw192 hfin) (pM idOf B0)
      (hooksPRNGBucketSplitPaperC L B Δbucket qep tL par gMain t0)
      (fun aux => aux = (idOf .A, idOf .B))
      (BucketHsOK epCap fCap) (BucketHsOK epCap (fCap + 1)) CtxOK
      (PrngVpInv tcCap sendCap skCap) (PrngVpInv (tcCap + 1) sendCap skCap)
      (PrngVpInv (tcCap + 1) (sendCap + 1) (skCap + maxForwardJumps))
      (prngSendMsgOK ℓ) (prngSendCtOK ℓ epCap) epCap (prngBucketBstartSend L)
      (120000 * ℓ + 330000000) 65000 :=
  prngSendStepHooks_of (hooksPRNGBucketSplitPaperC L B Δbucket qep tL par gMain t0)
    (HsPre := BucketHsOK epCap fCap) (HsPost := BucketHsOK epCap (fCap + 1)) (CtxOK := CtxOK)
    (tcCap := tcCap) (sendCap := sendCap) (skCap := skCap) (skPost := skCap + maxForwardJumps)
    (epCap := epCap) (Bss := prngBucketBstartSend L) (fun _ hh => hh.mono le_rfl (Nat.le_succ _))
    htcEp hsend60 (Nat.le_add_right _ _) hops (fun _ _ _ _ _ _ _ _ => rfl)
    fun {_} hE ctxE pE tE γvE σE rE {_} hAux hh hctx ht hγ hσ hr =>
      (prngBucketStartSendC_ok (idOf := idOf) (B0 := B0) L Δbucket epCap fCap tL par t0 h2 hL hf1
        ht0 htH htL hops.toPrngBaseCerts (pE := pE) hAux hh hctx ht hγ hσ hr) <~
        (by dsimp only [prngBucketBstartSend]; omega)

/-- **Direct `RecvHooksStepSOK` instance** on `hooksPRNGBucketSplitPaperC` (`#58`). -/
theorem prngBucketSplitRecvHooksStepSOK_opCap (L Δbucket qep epCap idxCap maxAccCap used fCap
    tcCap sendCap skCap : ℕ) (tL : Option ℕ) (par gMain : Bool) (t0 : ℕ)
    (h2 : Fits w 2) (hL : Fits w L) (hf1 : Fits w (fCap + 1)) (hqep1 : Fits w (qep + 1))
    (ht0 : Fits w t0) (htH : Fits w (healEpoch tL))
    (htL : ∀ x, tL = some x → Fits w x ∧ Fits w Δbucket ∧ Fits w (x + Δbucket))
    (htc1Ep : tcCap + 1 ≤ epCap) (hBma : B ≤ maxAccCap)
    (hops : PrngOpCerts (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (hw0 := hw0) (A := opCapA)
      (Wd := opCapW hw0 hw64 hw192 hfin) idOf B0 B n) :
    RecvHooksStepSOK (I := prngTargetIface ℓ Pt) (hw0 := hw0) (enc := sEnc) (A := opCapA)
      (Wd := opCapW hw0 hw64 hw192 hfin) (pM idOf B0)
      (hooksPRNGBucketSplitPaperC L B Δbucket qep tL par gMain t0)
      epCap idxCap maxAccCap used (fun aux => aux = (idOf .A, idOf .B))
      (PrngVpInv tcCap sendCap skCap) (PrngVpInv (tcCap + 1) sendCap skCap)
      (PrngVpInv (tcCap + 1) (sendCap + 1) (skCap + maxForwardJumps))
      (BucketHsOK epCap fCap) (BucketHsOK epCap (fCap + 1))
      (prngRecOK ℓ epCap) (prngHdrCtOK ℓ n) (prngOutMsgOK ℓ n)
      (prngBucketBstartRecv L) (489 * n + 64000 * ℓ + 158100000000) 0 :=
  prngRecvStepHooks_of (hooksPRNGBucketSplitPaperC L B Δbucket qep tL par gMain t0)
    (HsPre := BucketHsOK epCap fCap) (HsPost := BucketHsOK epCap (fCap + 1))
    (tcCap := tcCap) (sendCap := sendCap) (sendPost := sendCap + 1) (skCap := skCap) (epCap := epCap)
    (idxCap := idxCap) (maxAccCap := maxAccCap) (used := used) (Bsr := prngBucketBstartRecv L)
    (fun _ hh => hh.mono le_rfl (Nat.le_succ _)) htc1Ep (Nat.le_succ _) hBma hops
    (fun _ _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    fun {_} hE ctxE pE tE γE σE tnE {_} hAux hh hctx ht hγ hσ htn =>
      (prngBucketStartRecvSplitC_ok (idOf := idOf) (B0 := B0) L Δbucket qep epCap fCap tL par gMain
        t0 h2 hL hf1 hqep1 ht0 htH htL hops.toPrngBaseCerts (pE := pE) hAux hh hctx ht hγ hσ htn) <~
        (by dsimp only [prngBucketBstartRecv]; omega)

end OpCapHooks

end Computational.Proofs.WordRAM.Session.OuterDFPrngHooksSOK

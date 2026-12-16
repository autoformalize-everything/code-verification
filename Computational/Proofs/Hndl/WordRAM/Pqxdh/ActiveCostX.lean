/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveFitsQueries  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompXBExact  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.NativeAnsFinite  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.PqMFTightNoQHM
import Computational.Proofs.WordRAM.Form1.KindBudgetRAM
import Computational.Proofs.WordRAM.Form1.KindFuel
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp

/-!
# Quadratic Hybrid Finish, `CompXB`, `Comp.cost`/`costAtS`, & Static Fuel Closure (`ActiveCostX`)

Untrusted, proof-side only (`std3` axioms only). Prepares all static compilation, finiteness, cost,
and fuel obligations shared by `CompileKemCca` and `CompileHkdfPrf`:
1. Quadratic `hndlFinishQuadC` & `hndlKemCcaRunRed` / `hndlHkdfPrfRunRed` (§1).
2. Direct `CompXB` for `reSampC (pqBaseSampFn w hw0)` at `hndl*NativeAns keyIndAnsCap` (§2).
3. Uniform `Comp.cost` & `.roQuery` `costAtS` bounds (§3).
4. Canonical `hndlRC`, `hndlKs`, static fuels, `hp ≤ pqCanonHm`, `RSer` time, & `HndlTightCert1` (§4).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveCostX

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMKindBudget RAMWidthOK RAMWordWindow stepFuel)
open _root_.ReductionDsl (AtomicPureOp Comp CostedReduction Env Expr Iface Ops PB Sig Ty Var
  atomicBaseSamplers bits drKeyT foldML iterM keyIndQT keyIndRT
  pqAtomicOps pqAtomicSamplers pqAtomicSig pqKeyIndCodec unifSamplers)
open _root_.SignalPqxdh (Bytes KeyIndQuery QueryBudget Setup SetupFits32 keyIndSpec kyberCtLen
  kyberPkLen)
open _root_.SignalPqxdh.Costed (ChallengerOracle pqAuthChalIface)
open _root_.SignalPqxdh.Security (keyIndKindCounts stepCostBudgetRAM stepCostBudgetSplitRAM)
open _root_.SignalPqxdh.Security.RAM (keyIndGame)
open _root_.SignalPqxdh.Hndl (hndlHkdfPrfQueryBudget hndlKemDecQueryBudget hndlKeyIndAnsBound
  hndlKeyIndIOBound)
open Computational.Proofs.WordRAM.Compile.CodeSize (compLitW)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (compOpsB redOpsB)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode RedCode)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB compileRedB_tFin
  compileRedB_tInit compileRedB_tStep)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_bind_subset gsupp_pure_subset
  gsupp_query_inr_subset)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred exprFitsW gsupp opFitsK
  wireCoins wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.NativeAnsFinite (nativeAnsA_finite)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF pqMFOpB)
open Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd (KStats NatPhaseOK compKSB
  compKS_bounds_of_ksb compLen_pqECNatReSamp_le compNodes_reSampC compQueries_reSampC
  compReq_pqECNatReSamp_le_nodes pqTightCompLen_reSampC)
open Computational.Proofs.WordRAM.Compile.PqMFTightNoQHM (QuerySerNoQHM
  noQHM_boolSer noQHM_natFinishPC noQHM_natInitPC noQHM_unitSer)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn cost_reSampC pureEval?_reSampC_apply
  queriesIn_reSampC reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS costAtS_le_cost)
open Computational.Proofs.WordRAM.Form1.KindBudgetRAM (ramKindIO_le)
open Computational.Proofs.WordRAM.Form1.KindFuel (le_stepFuel ramKindBudget_two withKindFuels
  withKindFuels_tFin withKindFuels_tInit withKindFuels_tStep)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (ansBridgeReSamp tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (pqECNatReSamp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (ArmSplitNums pqCanonKindList
  stepCostBudgetRAM_decomp_full stepCostBudgetRAM_lin_lb stepCostBudgetSplitRAM_decomp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (canonSpace)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (pqCanonTSplit pqCanonTUnif)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (keyIndAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (
  canonSpace_lt_two_pow_w_of_ramWidthOK pqCanonDelta pqCanonFB pqCanonHB
  pqCanonTSMax pqCanon_overhead_slack_4x q_total_le_two_pow_192_of_ramWidthOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (pqxdhRAMTimeMin)
open Computational.Proofs.WordRAM.Native.Des (LayW)
open Computational.Proofs.WordRAM.Native.Layout (Lay)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (PqIfaceAnsBridge)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (layW_bool layW_keyIndQ layW_unit
  natFinishPC natInitPC)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (boolLay boolSer keyIndQLay unitLay unitSer)
open Computational.Proofs.WordRAM.Native.PqQuerySer (PqIfaceQuerySer)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename exprRename exprRename_eval liftRen)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (dispatchKeyIndQ)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire (hkdfPrfOracle kemCcaOracle pqHkdfPrfAnsBridge
  pqHkdfPrfIface pqKemCcaAnsBridge pqKemCcaIface)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.DhRespSer (hndlHandlePC hndlKeyIndRSer
  hndlKeyIndRSer_bits hndlKeyIndRSer_time_le)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileShared (HndlHkdfPrfQueryTag HndlKemCcaQueryTag
  hndlHkdfPrfNativeAns hndlKemCcaNativeAns)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveProgs (HExt acceptCoreC activeMDh activeMId
  activeMOn activeMOpk activeMRecv activeMSend activeMSess activeMSpk bindV buIkB buOpkB?
  buPqspkB buPqspkId buPqspkSig buSpkB buSpkId buSpkSig caseOptV compConstsLe
  compLitW_le_of_constsLe corruptIKArm deriveRealHkdfC eAllTestedClean eAllTestedCleanMode
  eBoolEq eBuildSecrets3 eBuildSecrets4 eCheckBundleProv eEmptyPb eEncodeEC1569
  eEncodeKEM1569 eFX25519 eFinVal eFindHonestPrin eFindPrfCache eFirstSlot eFirstSlotBelow
  eIsAdvReg eIsHonestUncorrupted eIsSpkRevealed eKoskBundleOk eKoskSenderOk eNat2Eq eNat3Eq
  eOptPb32Eq eOptU32Eq eOr ePartnerKeysEq ePbEq ePbLen eResolveSigPk eSidEq eU32Eq eU32OfNat
  eZero32 evalSlotKdfPrfC exprConstsLe genChalSlotsC genNormalSlotsC genOPKArm genSpkArm
  guardOnline hdEkAPk hdIkAPk hdKemCt hdOpkId? hdPqspkId hdSpkId hkdfPrfDecPlug
  hkdfPrfInitPlug hndlFinishC hndlHkdfPrfActiveRed hndlHkdfPrfActiveRed_constsLe
  hndlHkdfPrfActiveRed_handle_ksb hndlHkdfPrfActiveRed_init_ksb hndlHkdfPrfActiveRed_opsB
  hndlHkdfPrfHandleC hndlHkdfPrfInitC hndlKemCcaHandleC hndlMaxConst hndlStateT hv incOnCtrl
  incOnState initPrinArm initSessT initiateCoreC isDkRand isDkReal isEkSk isFresh isOpkHon
  isPKeys isPqHon isRev isSid isSpkHon isTested kemCcaDecPlug kemCcaInitPlug kemChalInT ksCt
  ksRandSs ksSIdx ksSs0 letV mkState oeCons oeOpkPk oeOpkPkP8 oeOpkSk partnerKeysT peCorr
  peIk peIkP8 peSec pkEkA pkIkAP8 pkKemCt pkOpkP8? pkPeerIkP8 pkPqspk pkSpkP8 pqOp
  prfCacheEntryT qPrim rAcceptFresh rBundle rCorr rDhSecrets rDrKey rHdr rInitPrin
  rInitUnfresh rNone rPk rSpkSk registerKeyArm respSessT revealDhSecretsArm
  revealSessionKeyArm revealSpkSkArm roQueryArm rsDkRand rsDkReal rsPKeys rsRev rsSenderHon
  rsSid rsTested sampBool sampBytes32 sampDRKey96 sampIndex sampRandom64 seBIdx sePqPk
  sePqSk seRev seSlots seSpkPkP8 seSpkSk spkEntryT stAdv stBStar stChalIn stCtrl stCtrs
  stInitSess stKeys stOnCnt stOpks stPrfCache stPrins stRecvCnt stRemChal stReplay
  stRespSess stSStar stSecb stSeenTriples stSendCnt stSess stSpkCnt stSpks stUsedNoOpk
  stUsedOpk testSessionArm wkE wkV)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveStateBounds (DrKeyLenLe HndlRespInv HndlStateInv
  PartnerKeysLenLe bits_hndlMaxConst_le_194 hndlHkdfPrfActiveRed_hndlQueryTag
  hndlKemCcaClampedInitC hndlKemCcaClampedRed hndlKemCcaClampedRed_constsLe
  hndlKemCcaClampedRed_handle_ksb hndlKemCcaClampedRed_hndlQueryTag hndlKemCcaClampedRed_init_ksb
  hndlKemCcaClampedRed_opsB hndlRespBitBound hndlRespInv_to_bounds rdec_encode_len_le_of_bounds
  vInitSess)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveFitsQueries (hndlHkdfPrfFinishC_compFitsW
  hndlKemCcaFinishC_compFitsW)

/-! ## §1. Quadratic Hybrid Finish (`hndlFinishQuadC`) & Run Reductions -/

section QuadFinish

abbrev eClassicalCorrClause {Γ : List (Ty pqAtomicSig)} (S : Setup) (b : QueryBudget)
    (st' : Expr pqAtomicOps Γ (hndlStateT S)) (s : Expr pqAtomicOps Γ (initSessT S)) :
    Expr pqAtomicOps Γ .bool :=
  .and (isFresh s)
    (eOr (eIsHonestUncorrupted (activeMId S b) (stPrins st') (pkPeerIkP8 (isPKeys s)))
      (eOr (.and (isSpkHon s) (.not (eIsSpkRevealed (activeMSpk S b) (stSpks st') (pkSpkP8 (isPKeys s)))))
           (isOpkHon s)))

/-- Precompute `(isPKeys s, !isRev s && classicalCorrClause s)` over the first `activeMSend S b`
initiator sessions (`O(M_send * (M_id + M_spk)) = O(mOn^2)`). -/
@[expose] def eInitClassicalSummary {Γ : List (Ty pqAtomicSig)} (S : Setup) (b : QueryBudget)
    (st : Expr pqAtomicOps Γ (hndlStateT S)) :
    Expr pqAtomicOps Γ (.list (.prod partnerKeysT .bool)) :=
  Expr.mapB (activeMSend S b) (stInitSess st)
    (.letE (wkE st) <|
      let s : Expr pqAtomicOps _ (initSessT S) := .var (.succ .zero)
      let st' : Expr pqAtomicOps _ (hndlStateT S) := .var .zero
      .pair (isPKeys s) (.and (.not (isRev s)) (eClassicalCorrClause S b st' s)))

/-- Strictly quadratic (`O(mOn^2)`) classical freshness check, observationally identical to
`eAllTestedCleanMode S b true`. -/
@[expose] def eAllTestedCleanClassicalQuad {Γ : List (Ty pqAtomicSig)} (S : Setup) (b : QueryBudget)
    (st : Expr pqAtomicOps Γ (hndlStateT S)) : Expr pqAtomicOps Γ .bool :=
  let M_id := activeMId S b; let M_spk := activeMSpk S b
  let M_send := activeMSend S b; let M_recv := activeMRecv S b
  let initOk := .not (.anyB M_send (stInitSess st)
    (.and (isTested (.var .zero))
      (.not (.letE (wkE st) <|
        let s : Expr pqAtomicOps _ (initSessT S) := .var (.succ .zero)
        let st' : Expr pqAtomicOps _ (hndlStateT S) := .var .zero
        .and (eClassicalCorrClause S b st' s)
          (.and (.not (isRev s))
            (.not (.anyB M_recv (stRespSess st')
              (.and (ePartnerKeysEq (isPKeys (wkE s)) (rsPKeys (.var .zero)))
                (.not (.and (rsSenderHon (.var .zero)) (.not (rsRev (.var .zero)))))))))))))
  let respOk := .letE (eInitClassicalSummary S b st) <|
    let st0 := wkE st
    let sumL : Expr pqAtomicOps _ (.list (.prod partnerKeysT .bool)) := .var .zero
    .not (.anyB M_recv (stRespSess st0)
      (.and (rsTested (.var .zero))
        (.not (.letE (wkE st0) <|
          let r : Expr pqAtomicOps _ (respSessT S) := .var (.succ .zero)
          let st' : Expr pqAtomicOps _ (hndlStateT S) := .var .zero
          let sumL' : Expr pqAtomicOps _ (.list (.prod partnerKeysT .bool)) := wkE (wkE sumL)
          let hasPart := .anyB M_send sumL' (ePartnerKeysEq (.fst (.var .zero)) (rsPKeys (wkE r)))
          let allPartOk := .not (.anyB M_send sumL'
            (.and (ePartnerKeysEq (.fst (.var .zero)) (rsPKeys (wkE r))) (.not (.snd (.var .zero)))))
          let unpartOk := .and (eIsHonestUncorrupted M_id (stPrins st') (pkIkAP8 (rsPKeys r)))
            (.not (eIsSpkRevealed M_spk (stSpks st') (pkSpkP8 (rsPKeys r))))
          .and (.not (rsRev r)) (.and (rsSenderHon r) (.ite hasPart allPartOk unpartOk))))))
  .and initOk respOk

/-- Quadratic combined post-game freshness check (`hybridCheck = false` ⇒ HNDL only;
`hybridCheck = true` ⇒ classical quadratic ∧ HNDL). -/
@[expose] def eAllTestedCleanQuad {Γ : List (Ty pqAtomicSig)} (S : Setup) (b : QueryBudget)
    (hybridCheck : Bool) (st : Expr pqAtomicOps Γ (hndlStateT S)) : Expr pqAtomicOps Γ .bool :=
  if hybridCheck then
    .and (eAllTestedCleanClassicalQuad S b st) (eAllTestedCleanMode S b false st)
  else
    eAllTestedCleanMode S b false st

/-- Quadratic `finish` phase (exact `.eval` identity with `hndlFinishC`). -/
@[expose] def hndlFinishQuadC {C : ChallengerOracle} (S : Setup) (b : QueryBudget)
    (hybridCheck : Bool) :
    Comp pqAtomicOps (pqAuthChalIface C) [hndlStateT S, .bool] .bool :=
  .ite (eAllTestedCleanQuad S b hybridCheck (.var .zero))
    (.ret (eBoolEq (.var (.succ .zero)) (stSecb (.var .zero))))
    sampBool

/-- Compiled-ready `KemIndCca` reduction (`clampedInit` + `handle` + `hndlFinishQuadC`). -/
@[expose] def hndlKemCcaRunRed (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) :
    CostedReduction pqAtomicOps pqKemCcaIface (keyIndSpec S) (pqKeyIndCodec S)
      ActiveProgs.kemChalInT .unit .bool .bool where
  σ := hndlStateT S
  init := hndlKemCcaClampedInitC S b
  handle := hndlKemCcaHandleC S b roMode allowRevealDh
  finish := hndlFinishQuadC S b hybridCheck

/-- Compiled-ready `HkdfPrf` reduction (`init` + `handle` + `hndlFinishQuadC`). -/
@[expose] def hndlHkdfPrfRunRed (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) :
    CostedReduction pqAtomicOps pqHkdfPrfIface (keyIndSpec S) (pqKeyIndCodec S)
      .unit .unit .bool .bool where
  σ := hndlStateT S
  init := hndlHkdfPrfInitC S b
  handle := hndlHkdfPrfHandleC S b roMode allowRevealDh
  finish := hndlFinishQuadC S b hybridCheck

private theorem expr_eval_wkE {Γ : List (Ty pqAtomicSig)} {t u : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) (x : u.denote) (ρ : Env Γ) :
    (wkE e).eval (.cons x ρ) = e.eval ρ :=
  exprRename_eval e (fun {_} v => Var.succ v) ρ (.cons x ρ) (fun _ => rfl)

private theorem ePartnerKeysEq_eval_congr {Γ₁ Γ₂ : List (Ty pqAtomicSig)}
    (a₁ b₁ : Expr pqAtomicOps Γ₁ partnerKeysT) (a₂ b₂ : Expr pqAtomicOps Γ₂ partnerKeysT)
    (ρ₁ : Env Γ₁) (ρ₂ : Env Γ₂)
    (ha : a₁.eval ρ₁ = a₂.eval ρ₂) (hb : b₁.eval ρ₁ = b₂.eval ρ₂) :
    (ePartnerKeysEq a₁ b₁).eval ρ₁ = (ePartnerKeysEq a₂ b₂).eval ρ₂ := by
  simp only [ePartnerKeysEq, ePbEq, eOptPb32Eq, pqOp, pkIkAP8, pkPeerIkP8, pkSpkP8,
    pkOpkP8?, pkEkA, pkPqspk, pkKemCt, Expr.eval, ha, hb]
  congr 4
  cases (a₂.eval ρ₂).2.2.2.1 with
  | none => rfl
  | some v => simp only [expr_eval_wkE, Expr.eval, hb]; cases (b₂.eval ρ₂).2.2.2.1 <;> rfl

private theorem eIsHonestUncorrupted_eval_congr {S : Setup} {b : QueryBudget}
    {Γ₁ Γ₂ : List (Ty pqAtomicSig)}
    (st₁ : Expr pqAtomicOps Γ₁ (hndlStateT S)) (p₁ : Expr pqAtomicOps Γ₁ (PB 32))
    (st₂ : Expr pqAtomicOps Γ₂ (hndlStateT S)) (p₂ : Expr pqAtomicOps Γ₂ (PB 32))
    (ρ₁ : Env Γ₁) (ρ₂ : Env Γ₂) (hs : st₁.eval ρ₁ = st₂.eval ρ₂) (hp : p₁.eval ρ₁ = p₂.eval ρ₂) :
    (eIsHonestUncorrupted (activeMId S b) (stPrins st₁) p₁).eval ρ₁ =
      (eIsHonestUncorrupted (activeMId S b) (stPrins st₂) p₂).eval ρ₂ := by
  have hFind : (eFindHonestPrin (activeMId S b) (stPrins st₁) p₁).eval ρ₁ =
      (eFindHonestPrin (activeMId S b) (stPrins st₂) p₂).eval ρ₂ := by
    simp only [eFindHonestPrin, stPrins, ActiveProgs.stKeys, Expr.eval, hs]
    refine congrArg (fun f => List.find? f ((st₂.eval ρ₂).1.1.1.take (activeMId S b))) (funext fun _ => ?_)
    simp only [ePbEq, pqOp, ActiveProgs.peIkP8, Expr.eval, expr_eval_wkE, Env.get, hp]
  unfold eIsHonestUncorrupted
  simp only [Expr.eval, hFind]
  cases (eFindHonestPrin (activeMId S b) (stPrins st₂) p₂).eval ρ₂ <;> rfl

private theorem eIsSpkRevealed_eval_congr {S : Setup} {b : QueryBudget}
    {Γ₁ Γ₂ : List (Ty pqAtomicSig)}
    (st₁ : Expr pqAtomicOps Γ₁ (hndlStateT S)) (p₁ : Expr pqAtomicOps Γ₁ (PB 32))
    (st₂ : Expr pqAtomicOps Γ₂ (hndlStateT S)) (p₂ : Expr pqAtomicOps Γ₂ (PB 32))
    (ρ₁ : Env Γ₁) (ρ₂ : Env Γ₂) (hs : st₁.eval ρ₁ = st₂.eval ρ₂) (hp : p₁.eval ρ₁ = p₂.eval ρ₂) :
    (eIsSpkRevealed (activeMSpk S b) (stSpks st₁) p₁).eval ρ₁ =
      (eIsSpkRevealed (activeMSpk S b) (stSpks st₂) p₂).eval ρ₂ := by
  simp only [eIsSpkRevealed, stSpks, stKeys, Expr.eval, hs]
  refine congrArg (List.any _) (funext fun _ => ?_)
  simp only [ePbEq, pqOp, seRev, seSpkPkP8, Expr.eval, expr_eval_wkE, Env.get, hp]

theorem eAllTestedCleanClassicalQuad_eval {Γ : List (Ty pqAtomicSig)} (S : Setup) (b : QueryBudget)
    (st : Expr pqAtomicOps Γ (hndlStateT S)) (ρ : Env Γ) :
    (eAllTestedCleanClassicalQuad S b st).eval ρ = (eAllTestedCleanMode S b true st).eval ρ := by
  unfold eAllTestedCleanClassicalQuad eAllTestedCleanMode
  simp only [↓reduceIte, Expr.eval]; congr 2
  have hRespL : (stRespSess (wkE st)).eval (.cons ((eInitClassicalSummary S b st).eval ρ) ρ) =
      (stRespSess st).eval ρ := by simp only [stRespSess, stSess, Expr.eval, expr_eval_wkE]
  rw [hRespL]; congr 1; funext r
  simp only [rsTested, rsRev, rsSenderHon, Expr.eval, Env.get, expr_eval_wkE]; congr 4
  have hTakeId : ((eInitClassicalSummary S b st).eval ρ).take (activeMSend S b) =
      (eInitClassicalSummary S b st).eval ρ :=
    List.take_of_length_le (by simp only [eInitClassicalSummary, Expr.eval, List.length_map, List.length_take]; exact Nat.min_le_left _ _)
  let ρ₁ := Env.cons (st.eval ρ) (.cons r (.cons ((eInitClassicalSummary S b st).eval ρ) ρ))
  let ρ₂ := Env.cons (st.eval ρ) (.cons r ρ)
  have hPK (s : (initSessT S).denote) (b0 : Bool) :
      (ePartnerKeysEq (.fst (.var .zero)) (rsPKeys (wkE (.var (.succ .zero))))).eval
          (.cons (t := .prod partnerKeysT .bool) ((isPKeys (.var .zero : Expr pqAtomicOps [initSessT S] (initSessT S))).eval (.cons s .nil), b0) ρ₁) =
        (ePartnerKeysEq (isPKeys (.var .zero)) (rsPKeys (wkE (.var (.succ .zero))))).eval (.cons (t := initSessT S) s ρ₂) :=
    ePartnerKeysEq_eval_congr _ _ _ _ _ _ rfl (by simp only [rsPKeys, Expr.eval, expr_eval_wkE, Env.get, ρ₁, ρ₂])
  dsimp only [stInitSess, stSess, Expr.eval]; simp only [Env.get]
  have hHas : (List.any (((eInitClassicalSummary S b st).eval ρ).take (activeMSend S b)) fun x =>
      (ePartnerKeysEq (.fst (.var .zero)) (rsPKeys (wkE (.var (.succ .zero))))).eval (.cons x ρ₁)) =
      (List.any ((st.eval ρ).1.2.1.take (activeMSend S b)) fun x =>
      (ePartnerKeysEq (isPKeys (.var .zero)) (rsPKeys (wkE (.var (.succ .zero))))).eval (.cons x ρ₂)) := by
    rw [hTakeId]; simp only [eInitClassicalSummary, Expr.eval, List.any_map]
    exact congrArg (List.any _) (funext fun s => hPK s _)
  rw [hHas]; split_ifs
  · refine congrArg (!·) ?_; rw [hTakeId]; simp only [eInitClassicalSummary, Expr.eval, List.any_map]
    refine congrArg (List.any _) (funext fun s => congrArg₂ (· && ·) (hPK s _) (congrArg (!·) ?_))
    have h2 := eIsHonestUncorrupted_eval_congr (b := b) (.var .zero) (pkPeerIkP8 (isPKeys (.var (.succ .zero))))
      (wkE (.var .zero)) (pkPeerIkP8 (isPKeys (.var .zero)))
      (.cons (st.eval ρ) (.cons s ρ)) (.cons s ρ₂) (by simp [Expr.eval, expr_eval_wkE, ρ₂]) (by simp [pkPeerIkP8, isPKeys, Expr.eval])
    have h3 := eIsSpkRevealed_eval_congr (b := b) (.var .zero) (pkSpkP8 (isPKeys (.var (.succ .zero))))
      (wkE (.var .zero)) (pkSpkP8 (isPKeys (.var .zero)))
      (.cons (st.eval ρ) (.cons s ρ)) (.cons s ρ₂) (by simp [Expr.eval, expr_eval_wkE, ρ₂]) (by simp [pkSpkP8, isPKeys, Expr.eval])
    simp only [Expr.eval, expr_eval_wkE, eOr, isRev, isFresh, isSpkHon, isOpkHon, Env.get]; rw [h2, h3]
  · exact congrArg₂ (· && ·) (eIsHonestUncorrupted_eval_congr (b := b) _ _ _ _ ρ₁ ρ₂ rfl rfl)
      (congrArg (!·) (eIsSpkRevealed_eval_congr (b := b) _ _ _ _ ρ₁ ρ₂ rfl rfl))

theorem eAllTestedCleanQuad_eval {Γ : List (Ty pqAtomicSig)} (S : Setup) (b : QueryBudget)
    (hybridCheck : Bool) (st : Expr pqAtomicOps Γ (hndlStateT S)) (ρ : Env Γ) :
    (eAllTestedCleanQuad S b hybridCheck st).eval ρ = (eAllTestedClean S b hybridCheck st).eval ρ := by
  cases hybridCheck
  · rfl
  · simp only [eAllTestedCleanQuad, eAllTestedClean, ↓reduceIte, Expr.eval, eAllTestedCleanClassicalQuad_eval]

theorem hndlFinishQuadC_eval {C : ChallengerOracle} (S : Setup) (b : QueryBudget)
    (hybridCheck : Bool) (ρ : Env [hndlStateT S, .bool]) :
    (hndlFinishQuadC (C := C) S b hybridCheck).eval ρ = (hndlFinishC (C := C) S b hybridCheck).eval ρ := by
  simp only [hndlFinishQuadC, hndlFinishC, Comp.eval, eAllTestedCleanQuad_eval]

private theorem runRed_eval_of_finish {C : ChallengerOracle} {rIn : Ty pqAtomicSig}
    {S : Setup} {b : QueryBudget} (hybridCheck : Bool)
    {init : Comp pqAtomicOps (pqAuthChalIface C) [rIn] (.prod .unit (hndlStateT S))}
    {handle : Comp pqAtomicOps (pqAuthChalIface C) [hndlStateT S, keyIndQT S] (.prod keyIndRT (hndlStateT S))}
    (Adv : Unit → OracleComp (unifSpec + keyIndSpec S) Bool) (x : rIn.denote) :
    ({ σ := hndlStateT S, init := init, handle := handle, finish := hndlFinishQuadC S b hybridCheck :
        CostedReduction pqAtomicOps (pqAuthChalIface C) (keyIndSpec S) (pqKeyIndCodec S) rIn .unit .bool .bool }).eval Adv x =
      ({ σ := hndlStateT S, init := init, handle := handle, finish := hndlFinishC S b hybridCheck :
        CostedReduction pqAtomicOps (pqAuthChalIface C) (keyIndSpec S) (pqKeyIndCodec S) rIn .unit .bool .bool }).eval Adv x := by
  unfold CostedReduction.eval CostedReduction.impl
  congr 1; funext ⟨_, _⟩; dsimp only; congr 1; funext ⟨_, _⟩; exact hndlFinishQuadC_eval S b hybridCheck _

theorem hndlKemCcaRunRed_eval (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool)
    (Adv : Unit → OracleComp (unifSpec + keyIndSpec S) Bool) (x : Bytes × Bytes × Bytes) :
    (hndlKemCcaRunRed S b roMode allowRevealDh hybridCheck).eval Adv x =
      (hndlKemCcaClampedRed S b roMode allowRevealDh hybridCheck).eval Adv x := by
  dsimp only [hndlKemCcaRunRed, hndlKemCcaClampedRed]
  exact runRed_eval_of_finish (rIn := kemChalInT) hybridCheck Adv x

theorem hndlHkdfPrfRunRed_eval (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool)
    (Adv : Unit → OracleComp (unifSpec + keyIndSpec S) Bool) :
    (hndlHkdfPrfRunRed S b roMode allowRevealDh hybridCheck).eval Adv () =
      (hndlHkdfPrfActiveRed S b roMode allowRevealDh hybridCheck).eval Adv () := by
  dsimp only [hndlHkdfPrfRunRed, hndlHkdfPrfActiveRed]
  exact runRed_eval_of_finish (rIn := .unit) hybridCheck Adv ()

/-! ### 1.1. Static Certificates (`opsB`, `queriesIn`, `queries_zero`, `ksb`, `litW`, `compFitsW`) -/

private theorem hndlFinishQuadC_opsB {C : ChallengerOracle} (S : Setup) (b : QueryBudget)
    (hybridCheck : Bool) : compOpsB pqMFOpB (hndlFinishQuadC (C := C) S b hybridCheck) = true := by
  cases hybridCheck <;> as_aux_lemma => kernel_rfl

theorem hndlKemCcaRunRed_opsB (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) :
    redOpsB pqMFOpB (hndlKemCcaRunRed S b roMode allowRevealDh hybridCheck) = true := by
  have h := hndlKemCcaClampedRed_opsB S b roMode allowRevealDh hybridCheck
  simp only [redOpsB, hndlKemCcaClampedRed, hndlKemCcaRunRed, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, h.2.1, hndlFinishQuadC_opsB S b hybridCheck⟩

theorem hndlHkdfPrfRunRed_opsB (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) :
    redOpsB pqMFOpB (hndlHkdfPrfRunRed S b roMode allowRevealDh hybridCheck) = true := by
  have h := hndlHkdfPrfActiveRed_opsB S b roMode allowRevealDh hybridCheck
  simp only [redOpsB, hndlHkdfPrfActiveRed, hndlHkdfPrfRunRed, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, h.2.1, hndlFinishQuadC_opsB S b hybridCheck⟩

theorem hndlFinishQuadC_queriesIn {C : ChallengerOracle} (U : (pqAuthChalIface C).Tag → Prop)
    (S : Setup) (b : QueryBudget) (hybridCheck : Bool) :
    QueriesIn U (hndlFinishQuadC (C := C) S b hybridCheck) := ⟨trivial, trivial⟩

theorem hndlKemCcaRunRed_hndlQueryTag (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) :
    RedQueriesIn (HndlKemCcaQueryTag tightWidths)
      (hndlKemCcaRunRed S b roMode allowRevealDh hybridCheck) where
  init := (hndlKemCcaClampedRed_hndlQueryTag S b roMode allowRevealDh hybridCheck).init
  handle := (hndlKemCcaClampedRed_hndlQueryTag S b roMode allowRevealDh hybridCheck).handle
  finish := hndlFinishQuadC_queriesIn _ S b hybridCheck

theorem hndlHkdfPrfRunRed_hndlQueryTag (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) :
    RedQueriesIn (HndlHkdfPrfQueryTag tightWidths)
      (hndlHkdfPrfRunRed S b roMode allowRevealDh hybridCheck) where
  init := (hndlHkdfPrfActiveRed_hndlQueryTag S b roMode allowRevealDh hybridCheck).init
  handle := (hndlHkdfPrfActiveRed_hndlQueryTag S b roMode allowRevealDh hybridCheck).handle
  finish := hndlFinishQuadC_queriesIn _ S b hybridCheck

theorem hndlFinishQuadC_queries_zero {C : ChallengerOracle} (S : Setup) (b : QueryBudget)
    (hybridCheck : Bool) :
    (hndlFinishQuadC (C := C) S b hybridCheck).queries (fun _ => 1) (fun _ => 0) = 0 := rfl

theorem hndlFinishQuadC_ksb {C : ChallengerOracle} (S : Setup) (b : QueryBudget)
    (hybridCheck : Bool) :
    compKSB ⟨1500, 18000, 1, 0, 110000⟩ (hndlFinishQuadC (C := C) S b hybridCheck) = true := by
  cases hybridCheck <;> as_aux_lemma => kernel_rfl

private theorem exprConstsLe_rename_loc (M : ℕ) {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ξ : ∀ {u}, Var Γ u → Var Δ u) (e : Expr pqAtomicOps Γ t) :
    exprConstsLe M (exprRename ξ e) ↔ exprConstsLe M e := by
  induction e generalizing Δ <;> simp only [exprRename, exprConstsLe, *]

theorem hndlFinishQuadC_constsLe {C : ChallengerOracle} (S : Setup) (b : QueryBudget)
    (hybridCheck : Bool) :
    compConstsLe (hndlMaxConst S b) (hndlFinishQuadC (C := C) S b hybridCheck) := by
  have hle : activeMId S b ≤ hndlMaxConst S b ∧ activeMSpk S b ≤ hndlMaxConst S b ∧
      activeMSend S b ≤ hndlMaxConst S b ∧ activeMRecv S b ≤ hndlMaxConst S b := by
    simp only [hndlMaxConst, activeMId, activeMSpk, activeMSend, activeMRecv]; omega
  cases hybridCheck
  · exact (hndlKemCcaClampedRed_constsLe S b false false false).2.2
  · simp only [hndlFinishQuadC, eAllTestedCleanQuad, ↓reduceIte, eAllTestedCleanClassicalQuad,
      eInitClassicalSummary, eClassicalCorrClause, eAllTestedCleanMode, Bool.false_eq_true, eBoolEq, sampBool,
      eOr, eIsHonestUncorrupted, eFindHonestPrin, eIsSpkRevealed, ePartnerKeysEq, ePbEq,
      eOptPb32Eq, pqOp, wkE, stInitSess, stRespSess, stPrins, stSpks, stSecb, ActiveProgs.stCtrl,
      ActiveProgs.stKeys, ActiveProgs.stSess, isTested, isFresh, isSpkHon, isOpkHon, isPqHon,
      isRev, isPKeys, rsTested, rsRev, rsSenderHon, rsPKeys, pkIkAP8, pkPeerIkP8, pkSpkP8,
      pkOpkP8?, pkEkA, pkPqspk, pkKemCt, ActiveProgs.peCorr, ActiveProgs.peIkP8, ActiveProgs.seRev,
      ActiveProgs.seSpkPkP8, compConstsLe, exprConstsLe, exprConstsLe_rename_loc, hle, and_self]

private theorem runRed_litW_le_generic {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {rIn : Ty pqAtomicSig} (S : Setup) {b : QueryBudget} (hq : b.q_total ≤ 2 ^ 192)
    (R : CostedReduction pqAtomicOps I (keyIndSpec S) (pqKeyIndCodec S) rIn .unit .bool .bool)
    {K1 K2 K3 : KStats} {lim : ℕ}
    (hc1 : compConstsLe (hndlMaxConst S b) R.init) (hc2 : compConstsLe (hndlMaxConst S b) R.handle)
    (hc3 : compConstsLe (hndlMaxConst S b) R.finish)
    (hk1 : compKSB K1 R.init = true) (hk2 : compKSB K2 R.handle = true) (hk3 : compKSB K3 R.finish = true)
    (hLim : (K1.nodes + K2.nodes + K3.nodes) * 390 ≤ lim) :
    compLitW R.init + compLitW R.handle + compLitW R.finish ≤ lim := by
  have hb := bits_hndlMaxConst_le_194 S hq
  have hl1 := (compLitW_le_of_constsLe _ hc1).trans (Nat.mul_le_mul (compKS_bounds_of_ksb hk1).1 (by omega : 2 * bits (hndlMaxConst S b) + 2 ≤ 390))
  have hl2 := (compLitW_le_of_constsLe _ hc2).trans (Nat.mul_le_mul (compKS_bounds_of_ksb hk2).1 (by omega : 2 * bits (hndlMaxConst S b) + 2 ≤ 390))
  have hl3 := (compLitW_le_of_constsLe _ hc3).trans (Nat.mul_le_mul (compKS_bounds_of_ksb hk3).1 (by omega : 2 * bits (hndlMaxConst S b) + 2 ≤ 390))
  omega

theorem hndlKemCcaRunRed_litW_le (S : Setup) {b : QueryBudget} (hq : b.q_total ≤ 2 ^ 192)
    (roMode allowRevealDh hybridCheck : Bool) :
    let R := hndlKemCcaRunRed S b roMode allowRevealDh hybridCheck
    compLitW R.init + compLitW R.handle + compLitW R.finish ≤ 5112900 := by
  obtain ⟨hc1, hc2, -⟩ := hndlKemCcaClampedRed_constsLe S b roMode allowRevealDh hybridCheck
  exact runRed_litW_le_generic S hq _ hc1 hc2 (hndlFinishQuadC_constsLe S b hybridCheck)
    (hndlKemCcaClampedRed_init_ksb S b roMode allowRevealDh hybridCheck)
    (hndlKemCcaClampedRed_handle_ksb S b roMode allowRevealDh hybridCheck)
    (hndlFinishQuadC_ksb S b hybridCheck) (by decide)

theorem hndlHkdfPrfRunRed_litW_le (S : Setup) {b : QueryBudget} (hq : b.q_total ≤ 2 ^ 192)
    (roMode allowRevealDh hybridCheck : Bool) :
    let R := hndlHkdfPrfRunRed S b roMode allowRevealDh hybridCheck
    compLitW R.init + compLitW R.handle + compLitW R.finish ≤ 5487300 := by
  obtain ⟨hc1, hc2, -⟩ := hndlHkdfPrfActiveRed_constsLe S b roMode allowRevealDh hybridCheck
  exact runRed_litW_le_generic S hq _ hc1 hc2 (hndlFinishQuadC_constsLe S b hybridCheck)
    (hndlHkdfPrfActiveRed_init_ksb S b roMode allowRevealDh hybridCheck)
    (hndlHkdfPrfActiveRed_handle_ksb S b roMode allowRevealDh hybridCheck)
    (hndlFinishQuadC_ksb S b hybridCheck) (by decide)

private theorem fits_pbytesEq_ioW {w : ℕ} (hWin : RAMWordWindow w) {m k : ℕ+}
    {a b : Bytes} (ha : a.length ≤ 14563) (hb : b.length ≤ 14563) :
    Fits w (opFitsK * w * (pqAtomicOps.ioW (.pbytesEq m k) (a, b) + 1)) := by
  have hio : pqAtomicOps.ioW (.pbytesEq m k) (a, b) ≤ 1000 := by
    change 1 + ((a.length + 31) / 32 + 1) + ((b.length + 31) / 32 + 1) + 1 ≤ 1000; omega
  have hpow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hWin.1
  have hopK : opFitsK ≤ 2 ^ 20 := by unfold opFitsK; decide
  have hmul : opFitsK * w * (pqAtomicOps.ioW (.pbytesEq m k) (a, b) + 1) ≤ 2 ^ 20 * 192 * 1001 :=
    Nat.mul_le_mul (Nat.mul_le_mul hopK hWin.2) (by omega)
  have h64 : 2 ^ 20 * 192 * 1001 < 2 ^ 64 := by decide
  unfold Fits; omega

private theorem exprFitsW_ePbEq {Γ : List (Ty pqAtomicSig)} {w : ℕ} (hWin : RAMWordWindow w)
    {m k : ℕ+} {a : Expr pqAtomicOps Γ (PB m)} {b : Expr pqAtomicOps Γ (PB k)} {ρ : Env Γ}
    (haF : exprFitsW w sEnc a ρ) (hbF : exprFitsW w sEnc b ρ)
    (haL : (a.eval ρ).length ≤ 14563) (hbL : (b.eval ρ).length ≤ 14563) :
    exprFitsW w sEnc (ePbEq m k a b) ρ :=
  ⟨⟨haF, hbF⟩, trivial, fits_pbytesEq_ioW hWin haL hbL⟩

private theorem get_liftRen {Γ Δ : List (Ty pqAtomicSig)}
    (ξ : ∀ {u}, Var Γ u → Var Δ u) {ρ : Env Γ} {ρ' : Env Δ}
    (hρ : ∀ {u} (v : Var Γ u), ρ'.get (ξ v) = ρ.get v)
    {u : Ty pqAtomicSig} (x : u.denote) {a : Ty pqAtomicSig} (v : Var (u :: Γ) a) :
    (Env.cons x ρ').get (liftRen ξ v) = (Env.cons x ρ).get v := by
  cases v <;> simp [liftRen, hρ]

private theorem exprFitsW_exprRename {w : ℕ} {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) (ξ : ∀ {u}, Var Γ u → Var Δ u) (ρ : Env Γ) (ρ' : Env Δ)
    (hρ : ∀ {u} (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) :
    exprFitsW w sEnc (exprRename ξ e) ρ' ↔ exprFitsW w sEnc e ρ := by
  induction e generalizing Δ with
  | var _ | unit | bool _ | nat _ | none | nil => simp [exprRename, exprFitsW]
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | tget a b iha ihb =>
      simp only [exprRename, exprFitsW, iha ξ ρ ρ' hρ, ihb ξ ρ ρ' hρ]
      try rw [exprRename_eval a ξ ρ ρ' hρ]
      try rw [exprRename_eval b ξ ρ ρ' hρ]
  | mulK _ a iha | divK _ a iha | modK _ a iha | not a iha | fst a iha | snd a iha
  | inl a iha | inr a iha | some a iha | len a iha | tconst a iha | op _ a iha =>
      simp only [exprRename, exprFitsW, iha ξ ρ ρ' hρ]
      try rw [exprRename_eval a ξ ρ ρ' hρ]
  | ite c a b ihc iha ihb | tset c a b ihc iha ihb =>
      simp only [exprRename, exprFitsW, ihc ξ ρ ρ' hρ, iha ξ ρ ρ' hρ, ihb ξ ρ ρ' hρ]
      try rw [exprRename_eval c ξ ρ ρ' hρ]
  | letE x b ihx ihb =>
      simp only [exprRename, exprFitsW, ihx ξ ρ ρ' hρ, exprRename_eval x ξ ρ ρ' hρ]
      exact and_congr_right fun _ => ihb (liftRen ξ) _ _ (get_liftRen ξ hρ _)
  | caseOpt e n s ihe ihn ihs =>
      simp only [exprRename, exprFitsW, ihe ξ ρ ρ' hρ, exprRename_eval e ξ ρ ρ' hρ]
      refine and_congr_right fun _ => ?_
      cases e.eval ρ with
      | none => exact ihn ξ ρ ρ' hρ
      | some v => exact ihs (liftRen ξ) _ _ (get_liftRen ξ hρ v)
  | caseSum e l r ihe ihl ihr =>
      simp only [exprRename, exprFitsW, ihe ξ ρ ρ' hρ, exprRename_eval e ξ ρ ρ' hρ]
      refine and_congr_right fun _ => ?_
      cases e.eval ρ with
      | inl v => exact ihl (liftRen ξ) _ _ (get_liftRen ξ hρ v)
      | inr v => exact ihr (liftRen ξ) _ _ (get_liftRen ξ hρ v)
  | findB K l q ihl ihq | anyB K l q ihl ihq | mapB K l q ihl ihq =>
      simp only [exprRename, exprFitsW, ihl ξ ρ ρ' hρ, exprRename_eval l ξ ρ ρ' hρ]
      exact and_congr_right fun _ => and_congr_right fun _ =>
        forall₂_congr fun x _ => ihq (liftRen ξ) _ _ (get_liftRen ξ hρ x)
  | foldrB K l z f ihl ihz ihf =>
      simp only [exprRename, exprFitsW, ihl ξ ρ ρ' hρ, ihz ξ ρ ρ' hρ,
        exprRename_eval l ξ ρ ρ' hρ, exprRename_eval z ξ ρ ρ' hρ]
      refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
        forall_congr' fun j => forall_congr' fun x => imp_congr_right fun _ => ?_
      have hFold : ((((l.eval ρ).take K).drop (j + 1)).foldr (fun y acc => (exprRename (liftRen (liftRen ξ)) f).eval (.cons y (.cons acc ρ'))) (z.eval ρ)) =
          (((l.eval ρ).take K).drop (j + 1)).foldr (fun y acc => f.eval (.cons y (.cons acc ρ))) (z.eval ρ) :=
        congrArg (fun g => List.foldr g (z.eval ρ) (((l.eval ρ).take K).drop (j + 1)))
          (funext fun y => funext fun acc => exprRename_eval f _ _ _ (get_liftRen (liftRen ξ) (get_liftRen ξ hρ acc) y))
      rw [hFold]; exact ihf _ _ _ (get_liftRen (liftRen ξ) (get_liftRen ξ hρ _) x)

private theorem exprFitsW_wkE {w : ℕ} {Γ : List (Ty pqAtomicSig)} {t u : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) (x : u.denote) (ρ : Env Γ) :
    exprFitsW w sEnc (wkE e) (.cons x ρ) ↔ exprFitsW w sEnc e ρ :=
  exprFitsW_exprRename e (fun {_} v => Var.succ v) ρ (.cons x ρ) (fun _ => rfl)

private theorem exprFitsW_ePartnerKeysEq {Γ : List (Ty pqAtomicSig)} {w : ℕ} (hWin : RAMWordWindow w)
    {a b : Expr pqAtomicOps Γ partnerKeysT} {ρ : Env Γ}
    (haF : exprFitsW w sEnc a ρ) (hbF : exprFitsW w sEnc b ρ)
    (haL : PartnerKeysLenLe 14563 (a.eval ρ))
    (hbL : PartnerKeysLenLe 14563 (b.eval ρ)) :
    exprFitsW w sEnc (ePartnerKeysEq a b) ρ := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := haL
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hbL
  refine ⟨exprFitsW_ePbEq hWin haF hbF a1 b1, exprFitsW_ePbEq hWin haF hbF a2 b2,
    exprFitsW_ePbEq hWin haF hbF a3 b3, ⟨haF, ?_⟩, exprFitsW_ePbEq hWin haF hbF a5 b5,
    exprFitsW_ePbEq hWin haF hbF a6 b6, exprFitsW_ePbEq hWin haF hbF a7 b7⟩
  rcases ha4 : (pkOpkP8? a).eval ρ with _ | x
  · exact ⟨hbF, by cases (pkOpkP8? b).eval ρ <;> trivial⟩
  · refine ⟨(exprFitsW_wkE (pkOpkP8? b) x ρ).mpr hbF, ?_⟩
    rw [expr_eval_wkE]
    rcases hb4 : (pkOpkP8? b).eval ρ with _ | y
    · trivial
    · exact exprFitsW_ePbEq hWin trivial trivial (a4 x ha4) (b4 y hb4)

private theorem exprFitsW_eIsHonestUncorrupted {Γ : List (Ty pqAtomicSig)} {S : Setup}
    {b : QueryBudget} {maxChal w : ℕ} (hWin : RAMWordWindow w) (hFitOn : Fits w (activeMOn S b))
    {st : Expr pqAtomicOps Γ (hndlStateT S)} {p8 : Expr pqAtomicOps Γ (PB 32)} {ρ : Env Γ}
    (hStF : exprFitsW w sEnc st ρ) (hp8F : exprFitsW w sEnc p8 ρ)
    (hSt : HndlStateInv S b maxChal 14563 (st.eval ρ)) (hp8L : (p8.eval ρ).length ≤ 14563) :
    exprFitsW w sEnc (eIsHonestUncorrupted (activeMId S b) (stPrins st) p8) ρ := by
  refine ⟨⟨Nat.lt_of_le_of_lt (Nat.min_le_left _ _) hFitOn, hStF, fun x hx => ?_⟩, ?_⟩
  · exact exprFitsW_ePbEq hWin ((exprFitsW_wkE p8 x ρ).mpr hp8F) trivial
      (by rw [expr_eval_wkE]; exact hp8L) (hSt.prinsWf x (List.mem_of_mem_take hx)).2.2.2
  · cases (eFindHonestPrin (activeMId S b) (stPrins st) p8).eval ρ <;> trivial

private theorem exprFitsW_eIsSpkRevealed {Γ : List (Ty pqAtomicSig)} {S : Setup}
    {b : QueryBudget} {maxChal w : ℕ} (hWin : RAMWordWindow w) (hFitOn : Fits w (activeMOn S b))
    {st : Expr pqAtomicOps Γ (hndlStateT S)} {p8 : Expr pqAtomicOps Γ (PB 32)} {ρ : Env Γ}
    (hStF : exprFitsW w sEnc st ρ) (hp8F : exprFitsW w sEnc p8 ρ)
    (hSt : HndlStateInv S b maxChal 14563 (st.eval ρ)) (hp8L : (p8.eval ρ).length ≤ 14563) :
    exprFitsW w sEnc (eIsSpkRevealed (activeMSpk S b) (stSpks st) p8) ρ :=
  ⟨Nat.lt_of_le_of_lt (Nat.min_le_left _ _) hFitOn, hStF, fun x hx =>
    ⟨trivial, exprFitsW_ePbEq hWin ((exprFitsW_wkE p8 x ρ).mpr hp8F) trivial
      (by rw [expr_eval_wkE]; exact hp8L) (hSt.spksWf x (List.mem_of_mem_take hx)).2.2.2.2.2.1⟩⟩

private theorem exprFitsW_eAllTestedCleanClassicalQuad {S : Setup} {b : QueryBudget}
    {maxChal w : ℕ} (hWin : RAMWordWindow w) (hFitOn : Fits w (activeMOn S b))
    {st : (hndlStateT S).denote} (hSt : HndlStateInv S b maxChal 14563 st) (b' : Bool) :
    exprFitsW w sEnc (eAllTestedCleanClassicalQuad S b (.var .zero))
      (.cons st (.cons (t := .bool) b' .nil)) := by
  have hMSend : Fits w (activeMSend S b) := Nat.lt_of_le_of_lt (Nat.min_le_left _ _) hFitOn
  have hMRecv : Fits w (activeMRecv S b) := Nat.lt_of_le_of_lt (Nat.min_le_left _ _) hFitOn
  have hCorr : ∀ s ∈ vInitSess st,
      exprFitsW w sEnc (eClassicalCorrClause S b (.var .zero) (.var (.succ .zero)))
        (.cons st (.cons s (.cons st (.cons (t := .bool) b' .nil)))) := by
    intro s hsMem; have hsP := (hSt.initWf s hsMem).1
    refine ⟨trivial, exprFitsW_eIsHonestUncorrupted hWin hFitOn (st := .var .zero)
        (p8 := pkPeerIkP8 (isPKeys (.var (.succ .zero)))) trivial trivial hSt hsP.2.1, ?_⟩
    split_ifs
    · trivial
    · exact ⟨⟨trivial, exprFitsW_eIsSpkRevealed hWin hFitOn (st := .var .zero)
        (p8 := pkSpkP8 (isPKeys (.var (.succ .zero)))) trivial trivial hSt hsP.2.2.1⟩,
        by split_ifs <;> trivial⟩
  refine ⟨⟨hMSend, trivial, fun s hs => ?_⟩, ⟨hMSend, trivial, fun s hs =>
    ⟨trivial, trivial, trivial, hCorr s (List.mem_of_mem_take hs)⟩⟩,
    ⟨hMRecv, trivial, fun r hr => ?_⟩⟩
  · have hsMem := List.mem_of_mem_take hs
    refine ⟨trivial, trivial, hCorr s hsMem, trivial, hMRecv, trivial, fun r hr =>
      ⟨exprFitsW_ePartnerKeysEq hWin trivial trivial (hSt.initWf s hsMem).1 (hSt.respWf r (List.mem_of_mem_take hr)).1,
        trivial, trivial⟩⟩
  · have hrP := (hSt.respWf r (List.mem_of_mem_take hr)).1
    have hSumP : ∀ e ∈ (eInitClassicalSummary S b (.var .zero)).eval (.cons st (.cons (t := .bool) b' .nil)),
        PartnerKeysLenLe 14563 e.1 := by
      intro e he; simp only [eInitClassicalSummary, Expr.eval, List.mem_map] at he
      obtain ⟨s, hs, rfl⟩ := he; exact (hSt.initWf s (List.mem_of_mem_take hs)).1
    refine ⟨trivial, trivial, trivial, trivial, ⟨hMSend, trivial, fun e he =>
      exprFitsW_ePartnerKeysEq hWin trivial trivial (hSumP e (List.mem_of_mem_take he)) hrP⟩, ?_⟩
    split_ifs
    · exact ⟨hMSend, trivial, fun e he =>
        ⟨exprFitsW_ePartnerKeysEq hWin trivial trivial (hSumP e (List.mem_of_mem_take he)) hrP, trivial⟩⟩
    · exact ⟨exprFitsW_eIsHonestUncorrupted hWin hFitOn (st := .var .zero)
          (p8 := pkIkAP8 (rsPKeys (.var (.succ .zero)))) trivial trivial hSt hrP.1,
        exprFitsW_eIsSpkRevealed hWin hFitOn (st := .var .zero)
          (p8 := pkSpkP8 (rsPKeys (.var (.succ .zero)))) trivial trivial hSt hrP.2.2.1⟩

private theorem hndlFinishQuadC_compFitsW_generic {C : ChallengerOracle} {A : AnsPred (pqAuthChalIface C)}
    {S : Setup} {b : QueryBudget} {maxChal w q_off nIO : ℕ} (hybridCheck : Bool)
    (hWin : RAMWordWindow w) (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b q_off nIO) nIO)
    {st : (hndlStateT S).denote} (hSt : HndlStateInv S b maxChal 14563 st) (b' : Bool)
    (hBase : compFitsW w sEnc A (hndlFinishC (C := C) S b hybridCheck) (.cons st (.cons b' .nil))) :
    compFitsW w sEnc A (hndlFinishQuadC (C := C) S b hybridCheck) (.cons st (.cons b' .nil)) := by
  have hOnFit : Fits w (activeMOn S b) := by
    have hq := canonSpace_lt_two_pow_w_of_ramWidthOK hOK
    have hfl := stepCostBudgetRAM_decomp_full S b
    have hflS := stepCostBudgetSplitRAM_decomp S b q_off
    have h1 : b.q_total ≤ canonSpace S b q_off nIO := by
      unfold canonSpace pqCanonTUnif pqCanonTSplit
      have hm1 : b.q_total + 1 ≤ (b.q_total + 1) * (nIO + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      omega
    unfold Fits activeMOn; omega
  cases hybridCheck
  · exact hBase
  · simp only [hndlFinishQuadC, hndlFinishC, compFitsW] at hBase ⊢
    refine ⟨⟨exprFitsW_eAllTestedCleanClassicalQuad hWin hOnFit hSt b', hBase.1.2⟩, ?_⟩
    rw [eAllTestedCleanQuad_eval]; exact hBase.2

theorem hndlKemCcaFinishQuadC_compFitsW {S : Setup} {b : QueryBudget} {w q_off nIO : ℕ}
    (hybridCheck : Bool) (hS : SetupFits32 S) (hWin : RAMWordWindow w)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b q_off nIO) nIO)
    {st : (hndlStateT S).denote} (hSt : HndlStateInv S b (hndlKemDecQueryBudget S b) 14563 st) (b' : Bool) :
    compFitsW w sEnc (hndlKemCcaNativeAns keyIndAnsCap)
      (hndlFinishQuadC (C := kemCcaOracle) S b hybridCheck) (.cons st (.cons b' .nil)) :=
  hndlFinishQuadC_compFitsW_generic hybridCheck hWin hOK hSt b'
    (hndlKemCcaFinishC_compFitsW hybridCheck hS hWin hOK hSt b')

theorem hndlHkdfPrfFinishQuadC_compFitsW {S : Setup} {b : QueryBudget} {w q_off nIO : ℕ}
    (hybridCheck : Bool) (hS : SetupFits32 S) (hWin : RAMWordWindow w)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b q_off nIO) nIO)
    {st : (hndlStateT S).denote} (hSt : HndlStateInv S b (hndlHkdfPrfQueryBudget S b) 14563 st) (b' : Bool) :
    compFitsW w sEnc (hndlHkdfPrfNativeAns keyIndAnsCap)
      (hndlFinishQuadC (C := hkdfPrfOracle) S b hybridCheck) (.cons st (.cons b' .nil)) :=
  hndlFinishQuadC_compFitsW_generic hybridCheck hWin hOK hSt b'
    (hndlHkdfPrfFinishC_compFitsW hybridCheck hS hWin hOK hSt b')

end QuadFinish

/-! ## §2. Direct `CompXB` via `QueriesIn`-Scoped Answer Finiteness -/

section DirectCompXB

private def WireOnlyIn {S : Sig} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    (Q : I.Tag → Prop) {α : Type} (oa : OracleComp (unifSpec + wireSpec I) α) : Prop :=
  OracleComp.construct (fun _ => True)
    (fun q _ ih => match q with | .inl _ => ∀ u, ih u | .inr ⟨g, _⟩ => Q g ∧ ∀ y, ih y) oa

private theorem wireOnlyIn_pure {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Q : I.Tag → Prop} {α : Type} (a : α) : WireOnlyIn I Q (pure a) := by simp [WireOnlyIn]

private theorem wireOnlyIn_bind {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Q : I.Tag → Prop} {α β : Type} {c : OracleComp (unifSpec + wireSpec I) α}
    {k : α → OracleComp (unifSpec + wireSpec I) β}
    (hc : WireOnlyIn I Q c) (hk : ∀ a, WireOnlyIn I Q (k a)) : WireOnlyIn I Q (c >>= k) := by
  induction c using OracleComp.inductionOn with
  | pure a => simpa using hk a
  | query_bind t _ ih =>
      simp only [WireOnlyIn, bind_assoc, OracleComp.construct_query_bind] at hc ⊢
      rcases t with _ | ⟨_, _⟩
      · exact fun r => ih r (hc r)
      · exact ⟨hc.1, fun y => ih y (hc.2 y)⟩

private theorem wireOnlyIn_coins {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Q : I.Tag → Prop} {α : Type} (p : ProbComp α) :
    WireOnlyIn I Q (simulateQ (wireCoins I) p) := by
  induction p using OracleComp.inductionOn with
  | pure _ => exact wireOnlyIn_pure _
  | query_bind u _ ih =>
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, wireCoins]
      change WireOnlyIn I Q ((liftM ((unifSpec + wireSpec I).query (.inl u)) : OracleComp _ _) >>= _)
      simp only [WireOnlyIn, OracleComp.construct_query_bind]; exact ih

private theorem wireOnlyIn_iterM {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Q : I.Tag → Prop} {α : Type} (f : α → OracleComp (unifSpec + wireSpec I) α)
    (hf : ∀ a, WireOnlyIn I Q (f a)) : ∀ n a, WireOnlyIn I Q (iterM f n a)
  | 0, _ => wireOnlyIn_pure _
  | n + 1, a => wireOnlyIn_bind (hf a) fun a' => wireOnlyIn_iterM f hf n a'

private theorem wireOnlyIn_foldML {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Q : I.Tag → Prop} {α β : Type} (f : α → β → OracleComp (unifSpec + wireSpec I) β)
    (hf : ∀ a acc, WireOnlyIn I Q (f a acc)) :
    ∀ l z, WireOnlyIn I Q (foldML f z l)
  | [], _ => wireOnlyIn_pure _
  | a :: xs, z => wireOnlyIn_bind (hf a z) fun z' => wireOnlyIn_foldML f hf xs z'

private theorem wireOnlyIn_wireEval {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (Q : I.Tag → Prop) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      QueriesIn Q cm → ∀ ρ, WireOnlyIn I Q (wireEval cm ρ)
  | _, _, .ret _, _, _ => wireOnlyIn_pure _
  | _, _, .bind c k, hQ, ρ =>
      wireOnlyIn_bind (wireOnlyIn_wireEval Q c hQ.1 ρ) fun x => wireOnlyIn_wireEval Q k hQ.2 (.cons x ρ)
  | _, _, .ite b c d, hQ, ρ => by
      dsimp only [wireEval]; split_ifs
      · exact wireOnlyIn_wireEval Q c hQ.1 ρ
      · exact wireOnlyIn_wireEval Q d hQ.2 ρ
  | _, _, .caseOpt e n s, hQ, ρ => by
      dsimp only [wireEval]; cases e.eval ρ
      · exact wireOnlyIn_wireEval Q n hQ.1 ρ
      · exact wireOnlyIn_wireEval Q s hQ.2 _
  | _, _, .caseSum e l r, hQ, ρ => by
      dsimp only [wireEval]; cases e.eval ρ
      · exact wireOnlyIn_wireEval Q l hQ.1 _
      · exact wireOnlyIn_wireEval Q r hQ.2 _
  | _, _, .sample _ _, _, _ => wireOnlyIn_coins _
  | _, _, .query g _, hg, _ => by
      change WireOnlyIn I Q ((liftM ((unifSpec + wireSpec I).query (.inr ⟨g, _⟩)) : OracleComp _ _) >>= pure)
      simp only [WireOnlyIn, OracleComp.construct_query_bind, OracleComp.construct_pure]
      exact ⟨hg, fun _ => trivial⟩
  | _, _, .iter n e body, hB, ρ =>
      wireOnlyIn_iterM _ (fun a => wireOnlyIn_wireEval Q body hB (.cons a ρ)) n (e.eval ρ)
  | _, _, .findM K l p, hp, ρ | _, _, .anyM K l p, hp, ρ => by
      dsimp only [wireEval]; induction (l.eval ρ).take K with
      | nil => exact wireOnlyIn_pure _
      | cons a xs ih => exact wireOnlyIn_bind (wireOnlyIn_wireEval Q p hp (.cons a ρ)) fun b => by cases b; exact ih; exact wireOnlyIn_pure _
  | _, _, .mapM K l f, hf, ρ => by
      dsimp only [wireEval]; induction (l.eval ρ).take K with
      | nil => exact wireOnlyIn_pure _
      | cons a xs ih => exact wireOnlyIn_bind (wireOnlyIn_wireEval Q f hf (.cons a ρ)) fun _ => wireOnlyIn_bind ih fun _ => wireOnlyIn_pure _
  | _, _, .consumeFirstM K l p mk, hp, ρ => by
      dsimp only [wireEval]; induction (l.eval ρ).take K with
      | nil => exact wireOnlyIn_pure _
      | cons a xs ih =>
          exact wireOnlyIn_bind (wireOnlyIn_wireEval Q p hp (.cons a ρ)) fun b => by
            cases b; exact wireOnlyIn_bind ih fun _ => wireOnlyIn_pure _; exact wireOnlyIn_pure _
  | _, _, .foldM K l z f, hf, ρ =>
      wireOnlyIn_foldML _ (fun a acc => wireOnlyIn_wireEval Q f hf (.cons a (.cons acc ρ)))
        ((l.eval ρ).take K) (z.eval ρ)

private theorem gsupp_finite_of_wireOnlyIn {S : Sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) (Q : I.Tag → Prop)
    (hFin : ∀ g, Q g → ∀ x, {y | A g x y}.Finite)
    {α : Type} {oa : OracleComp (unifSpec + wireSpec I) α} (hQ : WireOnlyIn I Q oa) :
    (gsupp I A oa).Finite := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact (Set.finite_singleton a).subset (gsupp_pure_subset A a)
  | query_bind t _ ih =>
      simp only [WireOnlyIn, OracleComp.construct_query_bind] at hQ
      refine Set.Finite.subset ?_ (gsupp_bind_subset A _ _)
      rcases t with n | ⟨g, x⟩
      · exact Set.Finite.biUnion ((Set.finite_univ (α := Fin (n + 1))).subset (Set.subset_univ _))
          fun u _ => ih u (hQ u)
      · exact Set.Finite.biUnion ((hFin g hQ.1 x).subset (gsupp_query_inr_subset A g x))
          fun y _ => ih y (hQ.2 y)

private theorem bdd_iter_loc {α : Type} (n : Nat) (U : Nat → Set α) (g : α → Nat)
    (hU : ∀ k, (U k).Finite) : BddAbove {v | ∃ k < n, ∃ a ∈ U k, v = g a} := by
  refine Set.Finite.bddAbove ((Set.finite_Iio n).biUnion fun k _ => (hU k).image g) |>.mono ?_
  rintro v ⟨k, hk, a, ha, rfl⟩; exact Set.mem_biUnion (x := k) hk ⟨a, ha, rfl⟩

private theorem bdd_fold_loc {α β : Type} (K : Nat) (L : List α) (U : Nat → Set β) (g : α → β → Nat)
    (hU : ∀ k, (U k).Finite) : BddAbove {v | ∃ k < K, ∃ x ∈ L, ∃ acc ∈ U k, v = g x acc} := by
  refine Set.Finite.bddAbove ((Set.finite_Iio K).biUnion fun k _ =>
    (List.finite_toSet L).biUnion fun x _ => (hU k).image (g x)) |>.mono ?_
  rintro v ⟨k, hk, x, hx, acc, ha, rfl⟩
  exact Set.mem_biUnion (x := k) hk (Set.mem_biUnion (x := x) hx ⟨acc, ha, rfl⟩)

/-- **Direct `QueriesIn`-scoped `CompXB`:** whenever every queried tag in `cm` has finitely many
`A`-accepted answers, `CompXB A E EC cm (exactX A E EC cm)` holds directly. -/
theorem compXB_exactX_of_queriesIn {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    (Q : I.Tag → Prop) (hFin : ∀ g, Q g → ∀ x, {y | A g x y}.Finite)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (hQ : QueriesIn Q cm) :
    CompXB A E EC cm (exactX A E EC cm) := by
  induction cm with
  | ret e => exact .ret e _ fun _ => le_rfl
  | sample s e => exact .sample s e _ fun _ => le_rfl
  | query g e => exact .query g e _ fun _ => le_rfl
  | bind c k ihc ihk =>
      exact .bind c k _ _ _ (ihc hQ.1) (ihk hQ.2) fun ρ => ⟨Nat.le_add_right _ _, fun x hx => by
        simp only [exactX]
        have hF := gsupp_finite_of_wireOnlyIn A Q hFin (wireOnlyIn_wireEval Q c hQ.1 ρ)
        exact Nat.add_le_add_left (le_csSup ((hF.image (fun x => exactX A E EC k (.cons x ρ))).bddAbove) ⟨x, hx, rfl⟩) _⟩
  | ite b c d ihc ihd => exact .ite b c d _ _ _ (ihc hQ.1) (ihd hQ.2) fun _ => le_rfl
  | caseOpt e n s ihn ihs => exact .caseOpt e n s _ _ _ (ihn hQ.1) (ihs hQ.2) fun _ => le_rfl
  | caseSum e l r ihl ihr => exact .caseSum e l r _ _ _ (ihl hQ.1) (ihr hQ.2) fun _ => le_rfl
  | iter n e body ihb =>
      exact .iter n e body _ _ _ (ihb hQ) (fun ρ k hk a ha =>
        le_csSup (bdd_iter_loc n _ _ fun j =>
          gsupp_finite_of_wireOnlyIn A Q hFin (wireOnlyIn_iterM _ (fun v => wireOnlyIn_wireEval Q body hQ (.cons v ρ)) j (e.eval ρ)))
          ⟨k, hk, a, ha, rfl⟩) fun _ => le_rfl
  | findM K l p ihp => exact .findM K l p _ _ (ihp hQ) fun _ => le_rfl
  | anyM K l p ihp => exact .anyM K l p _ _ (ihp hQ) fun _ => le_rfl
  | mapM K l f ihf => exact .mapM K l f _ _ (ihf hQ) fun _ => le_rfl
  | consumeFirstM K l p mk ihp => exact .consumeFirstM K l p mk _ _ (ihp hQ) fun _ => le_rfl
  | foldM K l z f ihf =>
      exact .foldM K l z f _ _ _ (ihf hQ) (fun ρ k hk x hx acc ha =>
        le_csSup (bdd_fold_loc K _ _ _ fun j =>
          gsupp_finite_of_wireOnlyIn A Q hFin (wireOnlyIn_foldML _ (fun u v => wireOnlyIn_wireEval Q f hQ (.cons u (.cons v ρ)))
            ((l.eval ρ).take j) (z.eval ρ)))
          ⟨k, hk, x, hx, acc, ha, rfl⟩) fun _ => le_rfl

private theorem runRed_compXB_generic {C : ChallengerOracle} {rIn : Ty pqAtomicSig}
    {S : Setup} {w : ℕ} (hw0 : 0 < w)
    (A : AnsPred (reSampI (pqAuthChalIface C) (pqBaseSampFn w hw0)))
    (EC : ExtCodeC pqAtomicOps (reSampI (pqAuthChalIface C) (pqBaseSampFn w hw0)))
    (Q : (pqAuthChalIface C).Tag → Prop) (hFin : ∀ g, Q g → ∀ x, {y | A g x y}.Finite)
    (R₀ : CostedReduction pqAtomicOps (pqAuthChalIface C) (keyIndSpec S) (pqKeyIndCodec S) rIn .unit .bool .bool)
    (hQ : RedQueriesIn Q R₀) :
    let R := reSampR (pqBaseSampFn w hw0) R₀
    CompXB A (pqEMF w) EC R.init (exactX A (pqEMF w) EC R.init) ∧
    CompXB A (pqEMF w) EC R.handle (exactX A (pqEMF w) EC R.handle) ∧
    CompXB A (pqEMF w) EC R.finish (exactX A (pqEMF w) EC R.finish) := by
  dsimp only [reSampR]
  exact ⟨compXB_exactX_of_queriesIn A (pqEMF w) EC Q hFin _ ((queriesIn_reSampC (pqBaseSampFn w hw0) Q R₀.init).mpr hQ.init),
   compXB_exactX_of_queriesIn A (pqEMF w) EC Q hFin _ ((queriesIn_reSampC (pqBaseSampFn w hw0) Q R₀.handle).mpr hQ.handle),
   compXB_exactX_of_queriesIn A (pqEMF w) EC Q hFin _ ((queriesIn_reSampC (pqBaseSampFn w hw0) Q R₀.finish).mpr hQ.finish)⟩

theorem hndlKemCcaRunRed_compXB (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w cap : ℕ} (hw0 : 0 < w)
    (EC : ExtCodeC pqAtomicOps (reSampI pqKemCcaIface (pqBaseSampFn w hw0))) :
    let I' := reSampI pqKemCcaIface (pqBaseSampFn w hw0)
    let A : AnsPred I' := hndlKemCcaNativeAns cap
    let R := reSampR (pqBaseSampFn w hw0) (hndlKemCcaRunRed S b roMode allowRevealDh hybridCheck)
    CompXB A (pqEMF w) EC R.init (exactX A (pqEMF w) EC R.init) ∧
    CompXB A (pqEMF w) EC R.handle (exactX A (pqEMF w) EC R.handle) ∧
    CompXB A (pqEMF w) EC R.finish (exactX A (pqEMF w) EC R.finish) :=
  runRed_compXB_generic hw0 (hndlKemCcaNativeAns cap) EC (HndlKemCcaQueryTag tightWidths)
    (fun g hg => match g with
      | .inl (.inl t) => nativeAnsA_finite (ansBridgeReSamp pqKemCcaAnsBridge (pqBaseSampFn w hw0)) cap (.inl (.inl t))
      | .inl (.inr _) => hg.elim
      | .inr () => nativeAnsA_finite (ansBridgeReSamp pqKemCcaAnsBridge (pqBaseSampFn w hw0)) cap (.inr ()))
    _ (hndlKemCcaRunRed_hndlQueryTag S b roMode allowRevealDh hybridCheck)

theorem hndlHkdfPrfRunRed_compXB (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w cap : ℕ} (hw0 : 0 < w)
    (EC : ExtCodeC pqAtomicOps (reSampI pqHkdfPrfIface (pqBaseSampFn w hw0))) :
    let I' := reSampI pqHkdfPrfIface (pqBaseSampFn w hw0)
    let A : AnsPred I' := hndlHkdfPrfNativeAns cap
    let R := reSampR (pqBaseSampFn w hw0) (hndlHkdfPrfRunRed S b roMode allowRevealDh hybridCheck)
    CompXB A (pqEMF w) EC R.init (exactX A (pqEMF w) EC R.init) ∧
    CompXB A (pqEMF w) EC R.handle (exactX A (pqEMF w) EC R.handle) ∧
    CompXB A (pqEMF w) EC R.finish (exactX A (pqEMF w) EC R.finish) :=
  runRed_compXB_generic hw0 (hndlHkdfPrfNativeAns cap) EC (HndlHkdfPrfQueryTag tightWidths)
    (fun g hg => match g with
      | .inl (.inl t) => nativeAnsA_finite (ansBridgeReSamp pqHkdfPrfAnsBridge (pqBaseSampFn w hw0)) cap (.inl (.inl t))
      | .inl (.inr _) => hg.elim
      | .inr c => nativeAnsA_finite (ansBridgeReSamp pqHkdfPrfAnsBridge (pqBaseSampFn w hw0)) cap (.inr c))
    _ (hndlHkdfPrfRunRed_hndlQueryTag S b roMode allowRevealDh hybridCheck)

end DirectCompXB

/-! ## §3. Uniform `Comp.cost` & `.roQuery` `costAtS` Bounds -/

section CostBounds

private theorem bits_le_succ_self (n : ℕ) : bits n ≤ n + 1 :=
  Nat.add_le_add_right (Nat.log_le_self 2 n) 1

private theorem pqOp_cost_eq {Γ : List (Ty pqAtomicSig)} (o : AtomicPureOp)
    (e : Expr pqAtomicOps Γ (o.dom 0 Empty)) : (pqOp o e).cost = e.cost + o.cost 0 := rfl

private theorem expr_cost_rename {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ξ : ∀ {u}, Var Γ u → Var Δ u) (e : Expr pqAtomicOps Γ t) : (exprRename ξ e).cost = e.cost := by
  induction e generalizing Δ <;> simp [exprRename, Expr.cost, *]

private theorem comp_cost_rename {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ξ : ∀ {u}, Var Γ u → Var Δ u) (c : Comp pqAtomicOps I Γ t) : (compRename ξ c).cost = c.cost := by
  induction c generalizing Δ <;> simp only [compRename, Comp.cost, expr_cost_rename, *]

private theorem init_bits_bounds (S : Setup) (b : QueryBudget) :
    bits (max (activeMSpk S b) 1) ≤ activeMOn S b + 2 ∧
    bits (max (activeMSend S b) 1) ≤ activeMOn S b + 2 ∧
    bits (hndlKemDecQueryBudget S b) ≤ activeMOn S b + 1 ∧
    bits (hndlHkdfPrfQueryBudget S b) ≤ activeMOn S b + 2 := by
  have h1 := bits_le_succ_self (max (activeMSpk S b) 1)
  have h2 := bits_le_succ_self (max (activeMSend S b) 1)
  have h3 := bits_le_succ_self (hndlKemDecQueryBudget S b)
  have h4 := bits_le_succ_self (hndlHkdfPrfQueryBudget S b)
  have m1 : activeMSpk S b ≤ activeMOn S b := Nat.min_le_left _ _
  have m2 : activeMSend S b ≤ activeMOn S b := Nat.min_le_left _ _
  have m3 : hndlKemDecQueryBudget S b ≤ activeMOn S b := Nat.min_le_left _ _
  have m4 : hndlHkdfPrfQueryBudget S b ≤ activeMOn S b + 1 := by unfold hndlHkdfPrfQueryBudget activeMOn; omega
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem hndlKemCcaClampedInitC_cost_le (S : Setup) (b : QueryBudget) :
    (hndlKemCcaClampedInitC S b).cost ≤ 3 * activeMOn S b + 5000 := by
  obtain ⟨hB1, hB2, hB3, -⟩ := init_bits_bounds S b
  simp only [hndlKemCcaClampedInitC, letV, bindV, sampBool, sampIndex, hv, ePbLen, eEmptyPb,
    pqOp_cost_eq, mkState, kyberPkLen, kyberCtLen, Comp.cost, Expr.cost, AtomicPureOp.cost,
    pqKemCcaIface, pqAuthChalIface, pqAtomicSamplers, atomicBaseSamplers, unifSamplers, List.length_nil]
  have hBits32 : bits 32 = 6 := by decide
  have hBits1568 : bits 1568 = 11 := by decide
  have hBits0 : bits 0 = 1 := by decide
  change _ ≤ _; simp only [show ((32 : ℕ+) : ℕ) = 32 from rfl, show ((1568 : ℕ+) : ℕ) = 1568 from rfl,
    hBits32, hBits1568, hBits0]; omega

theorem hndlHkdfPrfInitC_cost_le (S : Setup) (b : QueryBudget) :
    (hndlHkdfPrfInitC S b).cost ≤ 3 * activeMOn S b + 5000 := by
  obtain ⟨hB1, hB2, -, hB3⟩ := init_bits_bounds S b
  simp only [hndlHkdfPrfInitC, bindV, sampBool, sampIndex, hv, eEmptyPb, pqOp_cost_eq, mkState,
    Comp.cost, Expr.cost, AtomicPureOp.cost, pqHkdfPrfIface, pqAuthChalIface,
    pqAtomicSamplers, atomicBaseSamplers, unifSamplers, List.length_nil]
  have hBits0 : bits 0 = 1 := by decide
  simp only [show ((32 : ℕ+) : ℕ) = 32 from rfl, show ((1568 : ℕ+) : ℕ) = 1568 from rfl, hBits0]; omega

/-! ### 3.0. Syntactic Polynomial `Comp.cost` Decider & `CompLoopLe` -/

/-- Structural predicate: every loop bound in `e` is `≤ M`. Reused in `ActiveExactX`. -/
@[expose] def exprLoopLe {S : Sig} {O : Ops S} (M : ℕ) :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Prop
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => True
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .op _ a
  | _, _, .len a | _, _, .tconst a => exprLoopLe M a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b =>
      exprLoopLe M a ∧ exprLoopLe M b
  | _, _, .appendL K a b | _, _, .findB K a b | _, _, .anyB K a b | _, _, .mapB K a b =>
      K ≤ M ∧ exprLoopLe M a ∧ exprLoopLe M b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .tset a b c =>
      exprLoopLe M a ∧ exprLoopLe M b ∧ exprLoopLe M c
  | _, _, .foldrB K a b c => K ≤ M ∧ exprLoopLe M a ∧ exprLoopLe M b ∧ exprLoopLe M c

/-- Structural predicate: every loop bound in `c` is `≤ M`. Reused in `ActiveExactX`. -/
@[expose] def compLoopLe {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (M : ℕ) : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Prop
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => exprLoopLe M e
  | _, _, .bind c k => compLoopLe M c ∧ compLoopLe M k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      exprLoopLe M b ∧ compLoopLe M c ∧ compLoopLe M d
  | _, _, .iter K e body | _, _, .findM K e body | _, _, .anyM K e body | _, _, .mapM K e body =>
      K ≤ M ∧ exprLoopLe M e ∧ compLoopLe M body
  | _, _, .consumeFirstM K l p mk => K ≤ M ∧ exprLoopLe M l ∧ compLoopLe M p ∧ exprLoopLe M mk
  | _, _, .foldM K l z f => K ≤ M ∧ exprLoopLe M l ∧ exprLoopLe M z ∧ compLoopLe M f

private def exprLoopFree {S : Sig} {O : Ops S} : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .op _ a
  | _, _, .len a | _, _, .tconst a => exprLoopFree a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b =>
      exprLoopFree a && exprLoopFree b
  | _, _, .appendL _ _ _ | _, _, .findB _ _ _ | _, _, .anyB _ _ _ | _, _, .mapB _ _ _
  | _, _, .foldrB _ _ _ _ => false
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .tset a b c =>
      exprLoopFree a && exprLoopFree b && exprLoopFree c

private def compLoopFree {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Bool
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => exprLoopFree e
  | _, _, .bind c k => compLoopFree c && compLoopFree k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      exprLoopFree b && compLoopFree c && compLoopFree d
  | _, _, .iter _ _ _ | _, _, .findM _ _ _ | _, _, .anyM _ _ _ | _, _, .mapM _ _ _
  | _, _, .consumeFirstM _ _ _ _ | _, _, .foldM _ _ _ _ => false

private theorem exprLoopLe_of_loopFree {S : Sig} {O : Ops S} {M : ℕ}
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (h : exprLoopFree e = true) : exprLoopLe M e := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => trivial
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | op _ _ ih | len _ ih | tconst _ ih => exact ih h
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | letE _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb
  | tget _ _ iha ihb => simp only [exprLoopFree, Bool.and_eq_true] at h; exact ⟨iha h.1, ihb h.2⟩
  | appendL _ _ _ | findB _ _ _ | anyB _ _ _ | mapB _ _ _ | foldrB _ _ _ _ => simp [exprLoopFree] at h
  | ite _ _ _ iha ihb ihc | caseOpt _ _ _ iha ihb ihc | caseSum _ _ _ iha ihb ihc
  | tset _ _ _ iha ihb ihc =>
      simp only [exprLoopFree, Bool.and_eq_true] at h; exact ⟨iha h.1.1, ihb h.1.2, ihc h.2⟩

private theorem compLoopLe_of_loopFree {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {M : ℕ} {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t)
    (h : compLoopFree c = true) : compLoopLe M c := by
  induction c with
  | ret _ | sample _ _ | query _ _ => exact exprLoopLe_of_loopFree _ h
  | bind _ _ ihc ihk => simp only [compLoopFree, Bool.and_eq_true] at h; exact ⟨ihc h.1, ihk h.2⟩
  | ite _ _ _ ihc ihd | caseOpt _ _ _ ihc ihd | caseSum _ _ _ ihc ihd =>
      simp only [compLoopFree, Bool.and_eq_true] at h; exact ⟨exprLoopLe_of_loopFree _ h.1.1, ihc h.1.2, ihd h.2⟩
  | iter _ _ _ | findM _ _ _ | anyM _ _ _ | mapM _ _ _ | consumeFirstM _ _ _ _ | foldM _ _ _ _ =>
      simp [compLoopFree] at h

private theorem exprLoopLe_rename (M : ℕ) {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ξ : ∀ {u}, Var Γ u → Var Δ u) (e : Expr pqAtomicOps Γ t) :
    exprLoopLe M (exprRename ξ e) ↔ exprLoopLe M e := by
  induction e generalizing Δ <;> simp [exprRename, exprLoopLe, *]

private theorem compLoopLe_rename {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (M : ℕ) {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ξ : ∀ {u}, Var Γ u → Var Δ u) (c : Comp pqAtomicOps I Γ t) :
    compLoopLe M (compRename ξ c) ↔ compLoopLe M c := by
  induction c generalizing Δ <;> simp [compRename, compLoopLe, exprLoopLe_rename, *]

private theorem compLoopLe_dispatchKeyIndQ {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (M : ℕ) (S : Setup) {Γ : List (Ty pqAtomicSig)} {R : Ty pqAtomicSig}
    {qE : Expr pqAtomicOps Γ (pqKeyIndCodec S).Q}
    {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14}
    (hq : exprLoopLe M qE)
    (h1 : compLoopLe M a1) (h2 : compLoopLe M a2) (h3 : compLoopLe M a3) (h4 : compLoopLe M a4)
    (h5 : compLoopLe M a5) (h6 : compLoopLe M a6) (h7 : compLoopLe M a7) (h8 : compLoopLe M a8)
    (h9 : compLoopLe M a9) (h10 : compLoopLe M a10) (h11 : compLoopLe M a11)
    (h12 : compLoopLe M a12) (h13 : compLoopLe M a13) (h14 : compLoopLe M a14) :
    compLoopLe M (dispatchKeyIndQ (I := I) (R := R) S qE
      a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14) := by
  simp only [dispatchKeyIndQ, compLoopLe, exprLoopLe, Expr.v0, compLoopLe_rename]
  exact ⟨hq, h1, trivial, h2, trivial, h3, trivial, h4, trivial, h5, trivial, h6, trivial, h7,
    trivial, h8, trivial, h9, trivial, h10, trivial, h11, trivial, h12, trivial, h13, h14⟩

private def compNoIndex {C : ChallengerOracle} :
    {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
      Comp pqAtomicOps (pqAuthChalIface C) Γ t → Bool
  | _, _, .ret _ | _, _, .query _ _ => true
  | _, _, .sample s _ => match s with | .index _ => false | _ => true
  | _, _, .bind c k => compNoIndex c && compNoIndex k
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d => compNoIndex c && compNoIndex d
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => compNoIndex b

private def exprNoNatLit {S : Sig} {O : Ops S} : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil => true
  | _, _, .nat _ | _, _, .mulK _ _ | _, _, .divK _ _ | _, _, .modK _ _ => false
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .op _ a | _, _, .len a | _, _, .tconst a => exprNoNatLit a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b
  | _, _, .appendL _ a b | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b =>
      exprNoNatLit a && exprNoNatLit b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .tset a b c
  | _, _, .foldrB _ a b c => exprNoNatLit a && exprNoNatLit b && exprNoNatLit c

private def compNoNatLit {C : ChallengerOracle} :
    {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
      Comp pqAtomicOps (pqAuthChalIface C) Γ t → Bool
  | _, _, .ret e | _, _, .query _ e => exprNoNatLit e
  | _, _, .sample s e => exprNoNatLit e && match s with | .index _ => false | _ => true
  | _, _, .bind c k => compNoNatLit c && compNoNatLit k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      exprNoNatLit b && compNoNatLit c && compNoNatLit d
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b =>
      exprNoNatLit e && compNoNatLit b
  | _, _, .consumeFirstM _ l p mk => exprNoNatLit l && compNoNatLit p && exprNoNatLit mk
  | _, _, .foldM _ l z f => exprNoNatLit l && exprNoNatLit z && compNoNatLit f

private structure CostPoly where
  q : ℕ
  l : ℕ
  c : ℕ
  ok : Bool := true

private def CostPoly.eval (M : ℕ) (p : CostPoly) : ℕ := p.q * (M * M) + p.l * M + p.c
private def CostPoly.add (a b : CostPoly) : CostPoly := ⟨a.q + b.q, a.l + b.l, a.c + b.c, a.ok && b.ok⟩
private def CostPoly.max (a b : CostPoly) : CostPoly := ⟨Nat.max a.q b.q, Nat.max a.l b.l, Nat.max a.c b.c, a.ok && b.ok⟩
private def CostPoly.addC (a : CostPoly) (k : ℕ) : CostPoly := ⟨a.q, a.l, a.c + k, a.ok⟩
private def CostPoly.mulM (a : CostPoly) : CostPoly := ⟨a.l, a.c, 0, a.ok && decide (a.q = 0)⟩
private def CostPoly.check (Q L Cst : ℕ) (p : CostPoly) : Bool :=
  p.ok && decide (p.q ≤ Q) && decide (p.l ≤ L) && decide (p.c ≤ Cst)

private theorem CostPoly.eval_add (M : ℕ) (a b : CostPoly) : (a.add b).eval M = a.eval M + b.eval M := by
  dsimp only [CostPoly.eval, CostPoly.add]; ring
private theorem CostPoly.eval_addC (M : ℕ) (a : CostPoly) (k : ℕ) : (a.addC k).eval M = a.eval M + k := by
  dsimp only [CostPoly.eval, CostPoly.addC]; omega
private theorem CostPoly.eval_max_ge (M : ℕ) (a b : CostPoly) : Nat.max (a.eval M) (b.eval M) ≤ (a.max b).eval M := by
  dsimp only [CostPoly.eval, CostPoly.max]
  refine max_le
    (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_max_left _ _)) (Nat.mul_le_mul_right _ (Nat.le_max_left _ _))) (Nat.le_max_left _ _))
    (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_max_right _ _)) (Nat.mul_le_mul_right _ (Nat.le_max_right _ _))) (Nat.le_max_right _ _))
private theorem CostPoly.eval_mulM_ge {M K : ℕ} {a : CostPoly} (hq : a.q = 0) (hK : K ≤ M) :
    K * a.eval M ≤ a.mulM.eval M := by
  dsimp only [CostPoly.eval, CostPoly.mulM]; rw [hq, Nat.zero_mul, Nat.zero_add]
  have h1 : K * (a.l * M + a.c) ≤ M * (a.l * M + a.c) := Nat.mul_le_mul_right _ hK
  have h2 : M * (a.l * M + a.c) = a.l * (M * M) + a.c * M + 0 := by ring
  omega

private theorem CostPoly.ok_add {a b : CostPoly} : (a.add b).ok = (a.ok && b.ok) := rfl
private theorem CostPoly.ok_addC {a : CostPoly} {k : ℕ} : (a.addC k).ok = a.ok := rfl
private theorem CostPoly.ok_max {a b : CostPoly} : (a.max b).ok = (a.ok && b.ok) := rfl
private theorem CostPoly.ok_mulM {a : CostPoly} : (a.mulM).ok = (a.ok && decide (a.q = 0)) := rfl

private theorem CostPoly.check_caseSum {Q L C1 C2 : ℕ} {a b : CostPoly}
    (h12 : C1 ≤ C2) (ha : a.check Q L C1 = true) (hb : b.check Q L C2 = true) :
    (((⟨0, 0, 1, true⟩ : CostPoly).add (a.max b)).addC 1).check Q L (C2 + 2) = true := by
  simp only [CostPoly.check, CostPoly.addC, CostPoly.add, CostPoly.max, Bool.and_eq_true,
    decide_eq_true_eq, Nat.zero_add, Nat.max_le] at ha hb ⊢
  refine ⟨⟨⟨⟨trivial, ha.1.1.1, hb.1.1.1⟩, ha.1.1.2, hb.1.1.2⟩, ha.1.2, hb.1.2⟩, ?_⟩
  have hm : Nat.max a.c b.c ≤ C2 := Nat.max_le.mpr ⟨by omega, hb.2⟩; omega

private def exprCostPoly (B : ℕ) :
    {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} → Expr pqAtomicOps Γ t → CostPoly
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil => ⟨0, 0, 1, true⟩
  | _, _, .nat _ => ⟨0, 0, B, true⟩
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a => (exprCostPoly B a).addC B
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .len a | _, _, .tconst a => (exprCostPoly B a).addC 1
  | _, _, .op o a => (exprCostPoly B a).addC (o.cost 0)
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .take a b =>
      ((exprCostPoly B a).add (exprCostPoly B b)).addC 1
  | _, _, .tget a b => ((exprCostPoly B a).add (exprCostPoly B b)).addC 64
  | _, _, .tset a b c => (((exprCostPoly B a).add (exprCostPoly B b)).add (exprCostPoly B c)).addC 128
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b =>
      ((exprCostPoly B c).add ((exprCostPoly B a).max (exprCostPoly B b))).addC 1
  | _, _, .appendL _ a b => (((exprCostPoly B a).add (exprCostPoly B b)).add ⟨0, 1, 1, true⟩)
  | _, _, .findB _ l p | _, _, .anyB _ l p | _, _, .mapB _ l p =>
      ((exprCostPoly B l).add (((exprCostPoly B p).addC 1).mulM)).addC 1
  | _, _, .foldrB _ l z f =>
      (((exprCostPoly B l).add (exprCostPoly B z)).add (((exprCostPoly B f).addC 1).mulM)).addC 1

private def compCostPoly {C : ChallengerOracle} (B : ℕ) :
    {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
      Comp pqAtomicOps (pqAuthChalIface C) Γ t → CostPoly
  | _, _, .ret e => (exprCostPoly B e).addC 1
  | _, _, .bind c k => ((compCostPoly B c).add (compCostPoly B k)).addC 1
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      ((exprCostPoly B b).add ((compCostPoly B c).max (compCostPoly B d))).addC 1
  | _, _, .sample s e =>
      (exprCostPoly B e).addC (match s with
        | .bool => 1 | .index _ => B + 1 | .base b => pqAtomicSamplers.sCost (.base b))
  | _, _, .query g e => (exprCostPoly B e).addC ((pqAuthChalIface C).qCost g)
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b =>
      ((exprCostPoly B e).add (((compCostPoly B b).addC 1).mulM)).addC 1
  | _, _, .consumeFirstM _ l p mk =>
      ((exprCostPoly B l).add ((((compCostPoly B p).add (exprCostPoly B mk)).addC 1).mulM)).addC 1
  | _, _, .foldM _ l z f =>
      (((exprCostPoly B l).add (exprCostPoly B z)).add (((compCostPoly B f).addC 1).mulM)).addC 1

private theorem exprCostPoly_rename (B : ℕ) {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ξ : ∀ {u}, Var Γ u → Var Δ u) (e : Expr pqAtomicOps Γ t) :
    exprCostPoly B (exprRename ξ e) = exprCostPoly B e := by
  induction e generalizing Δ <;> simp [exprRename, exprCostPoly, *]

private theorem compCostPoly_rename {C : ChallengerOracle} (B : ℕ)
    {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ξ : ∀ {u}, Var Γ u → Var Δ u) (c : Comp pqAtomicOps (pqAuthChalIface C) Γ t) :
    compCostPoly B (compRename ξ c) = compCostPoly B c := by
  induction c generalizing Δ with
  | sample s _ => cases s <;> simp [compRename, compCostPoly, exprCostPoly_rename]
  | _ => simp [compRename, compCostPoly, exprCostPoly_rename, *]

private theorem or_split2 {a b : Bool} {P Q : Prop} (h : (a && b) = true ∨ (P ∧ Q)) :
    (a = true ∨ P) ∧ (b = true ∨ Q) := by
  rcases h with hB | ⟨hp, hq⟩
  · simp only [Bool.and_eq_true] at hB; exact ⟨.inl hB.1, .inl hB.2⟩
  · exact ⟨.inr hp, .inr hq⟩

private theorem or_split3 {a b c : Bool} {P Q R : Prop} (h : (a && b && c) = true ∨ (P ∧ Q ∧ R)) :
    (a = true ∨ P) ∧ (b = true ∨ Q) ∧ (c = true ∨ R) := by
  rcases h with hB | ⟨hp, hq, hr⟩
  · simp only [Bool.and_eq_true] at hB; exact ⟨.inl hB.1.1, .inl hB.1.2, .inl hB.2⟩
  · exact ⟨.inr hp, .inr hq, .inr hr⟩

private theorem mul_succ_le_mulM {M k x : ℕ} {p : CostPoly} (hx : x ≤ p.eval M) (hq : p.q = 0)
    (hk : k ≤ M) : k * (x + 1) ≤ (p.addC 1).mulM.eval M :=
  (Nat.mul_le_mul_left k (by rw [CostPoly.eval_addC]; omega)).trans (CostPoly.eval_mulM_ge hq hk)

local macro "ep_ev" : tactic =>
  `(tactic| (simp only [Expr.cost, exprCostPoly, CostPoly.eval_addC, CostPoly.eval_add]; omega))

local macro "cp_ok" hO:ident hC:ident : tactic =>
  `(tactic| (
    simp only [compCostPoly, CostPoly.ok_addC, CostPoly.ok_add, CostPoly.ok_max,
      CostPoly.ok_mulM, Bool.and_eq_true, decide_eq_true_eq] at $hO:ident
    simp only [compNoNatLit, compNoIndex, compConstsLe, Bool.and_eq_true] at $hC:ident))

local macro "cp_ev" : tactic =>
  `(tactic| (simp only [Comp.cost, compCostPoly, CostPoly.eval_addC, CostPoly.eval_add]; omega))

private theorem expr_cost_le_costPoly {B K M : ℕ} (hB : bits K ≤ B)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ t)
    (hC : exprNoNatLit e = true ∨ exprConstsLe K e) (hL : exprLoopLe M e)
    (hOk : (exprCostPoly B e).ok = true) :
    e.cost ≤ (exprCostPoly B e).eval M := by
  induction e with
  | var _ | unit | bool _ | none | nil => simp [Expr.cost, exprCostPoly, CostPoly.eval]
  | nat k =>
      rcases hC with hN | hK; · simp [exprNoNatLit] at hN
      have := (_root_.ReductionDsl.bits_mono hK).trans hB
      simp only [Expr.cost, exprCostPoly, CostPoly.eval]; omega
  | mulK k a ih | divK k a ih | modK k a ih =>
      rcases hC with hN | hK; · simp [exprNoNatLit] at hN
      have hk := (_root_.ReductionDsl.bits_mono hK.1).trans hB
      have ha := ih (.inr hK.2) hL hOk; ep_ev
  | not a ih | fst a ih | snd a ih | inl a ih | inr a ih | some a ih | len a ih | tconst a ih | op _ a ih =>
      have ha := ih hC hL hOk
      simp only [Expr.cost, exprCostPoly, CostPoly.eval_addC]; try change a.cost + _ ≤ _
      omega
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | letE a b iha ihb | cons a b iha ihb | take a b iha ihb | tget a b iha ihb =>
      simp only [exprCostPoly, CostPoly.ok_addC, CostPoly.ok_add, Bool.and_eq_true] at hOk
      obtain ⟨hCa, hCb⟩ := or_split2 hC
      have ha := iha hCa hL.1 hOk.1; have hb := ihb hCb hL.2 hOk.2; ep_ev
  | tset a b c iha ihb ihc =>
      simp only [exprCostPoly, CostPoly.ok_addC, CostPoly.ok_add, Bool.and_eq_true] at hOk
      obtain ⟨hCa, hCb, hCc⟩ := or_split3 hC
      have ha := iha hCa hL.1 hOk.1.1; have hb := ihb hCb hL.2.1 hOk.1.2; have hc := ihc hCc hL.2.2 hOk.2; ep_ev
  | ite c a b ihc iha ihb | caseOpt c a b ihc iha ihb | caseSum c a b ihc iha ihb =>
      simp only [exprCostPoly, CostPoly.ok_addC, CostPoly.ok_add, CostPoly.ok_max, Bool.and_eq_true] at hOk
      obtain ⟨hCc, hCa, hCb⟩ := or_split3 hC
      have hc := ihc hCc hL.1 hOk.1; have ha := iha hCa hL.2.1 hOk.2.1; have hb := ihb hCb hL.2.2 hOk.2.2
      have hm := (max_le_max ha hb).trans (CostPoly.eval_max_ge M _ _); ep_ev
  | appendL k a b iha ihb =>
      simp only [exprCostPoly, CostPoly.ok_add, Bool.and_eq_true] at hOk
      obtain ⟨hCa, hCb⟩ := or_split2 (hC.imp id And.right)
      have ha := iha hCa hL.2.1 hOk.1.1; have hb := ihb hCb hL.2.2 hOk.1.2; have hk := hL.1
      have he1 : CostPoly.eval M ⟨0, 1, 1, true⟩ = M + 1 := by simp [CostPoly.eval]
      simp only [Expr.cost, exprCostPoly, CostPoly.eval_add, he1]; omega
  | findB k l p ihl ihp | anyB k l p ihl ihp | mapB k l p ihl ihp =>
      simp only [exprCostPoly, CostPoly.ok_addC, CostPoly.ok_add, CostPoly.ok_mulM, Bool.and_eq_true, decide_eq_true_eq] at hOk
      obtain ⟨hCl, hCp⟩ := or_split2 (hC.imp id And.right)
      have hl := ihl hCl hL.2.1 hOk.1; have hp := ihp hCp hL.2.2 hOk.2.1
      have hmul := mul_succ_le_mulM hp hOk.2.2 hL.1; ep_ev
  | foldrB k l z f ihl ihz ihf =>
      simp only [exprCostPoly, CostPoly.ok_addC, CostPoly.ok_add, CostPoly.ok_mulM, Bool.and_eq_true, decide_eq_true_eq] at hOk
      obtain ⟨hCl, hCz, hCf⟩ := or_split3 (hC.imp id And.right)
      have hl := ihl hCl hL.2.1 hOk.1.1; have hz := ihz hCz hL.2.2.1 hOk.1.2; have hf := ihf hCf hL.2.2.2 hOk.2.1
      have hmul := mul_succ_le_mulM hf hOk.2.2 hL.1; ep_ev

private theorem comp_cost_le_costPoly {C : ChallengerOracle} {B K M : ℕ} (hB : bits K ≤ B)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps (pqAuthChalIface C) Γ t)
    (hC : compNoNatLit c = true ∨ (compConstsLe K c ∧ compNoIndex c = true))
    (hL : compLoopLe M c) (hOk : (compCostPoly B c).ok = true) :
    c.cost ≤ (compCostPoly B c).eval M := by
  induction c with
  | ret e | query _ e =>
      have he := expr_cost_le_costPoly hB e (hC.imp id And.left) hL hOk; cp_ev
  | sample s e =>
      have he := expr_cost_le_costPoly hB e (hC.imp (fun h => (Bool.and_eq_true _ _ |>.mp h).1) And.left) hL hOk
      cases s with
      | bool => simp only [Comp.cost, compCostPoly, CostPoly.eval_addC, pqAuthChalIface, pqAtomicSamplers, atomicBaseSamplers, unifSamplers]; omega
      | index _ =>
          rcases hC with hN | ⟨-, hI⟩
          · simp [compNoNatLit] at hN
          · simp [compNoIndex] at hI
      | base _ => simp only [Comp.cost, compCostPoly, CostPoly.eval_addC, pqAuthChalIface]; omega
  | bind c k ihc ihk =>
      cp_ok hOk hC
      have hc := ihc (hC.imp And.left fun ⟨hK, hI⟩ => ⟨hK.1, hI.1⟩) hL.1 hOk.1
      have hk := ihk (hC.imp And.right fun ⟨hK, hI⟩ => ⟨hK.2, hI.2⟩) hL.2 hOk.2; cp_ev
  | ite b c d ihc ihd | caseOpt b c d ihc ihd | caseSum b c d ihc ihd =>
      cp_ok hOk hC
      have hb := expr_cost_le_costPoly hB b (hC.imp (fun h => h.1.1) fun ⟨hK, _⟩ => hK.1) hL.1 hOk.1
      have hc := ihc (hC.imp (fun h => h.1.2) fun ⟨hK, hI⟩ => ⟨hK.2.1, hI.1⟩) hL.2.1 hOk.2.1
      have hd := ihd (hC.imp And.right fun ⟨hK, hI⟩ => ⟨hK.2.2, hI.2⟩) hL.2.2 hOk.2.2
      have hm := (max_le_max hc hd).trans (CostPoly.eval_max_ge M _ _); cp_ev
  | iter k e b ihb | findM k e b ihb | anyM k e b ihb | mapM k e b ihb =>
      cp_ok hOk hC
      have he := expr_cost_le_costPoly hB e (hC.imp And.left fun ⟨hK, _⟩ => hK.2.1) hL.2.1 hOk.1
      have hb := ihb (hC.imp And.right fun ⟨hK, hI⟩ => ⟨hK.2.2, hI⟩) hL.2.2 hOk.2.1
      have hm := mul_succ_le_mulM hb hOk.2.2 hL.1; cp_ev
  | consumeFirstM k l p mk ihp =>
      cp_ok hOk hC
      have hl := expr_cost_le_costPoly hB l (hC.imp (fun h => h.1.1) fun ⟨hK, _⟩ => hK.2.1) hL.2.1 hOk.1
      have hp := ihp (hC.imp (fun h => h.1.2) fun ⟨hK, hI⟩ => ⟨hK.2.2.1, hI⟩) hL.2.2.1 hOk.2.1.1
      have hm := expr_cost_le_costPoly hB mk (hC.imp And.right fun ⟨hK, _⟩ => hK.2.2.2) hL.2.2.2 hOk.2.1.2
      have hmul := mul_succ_le_mulM (x := p.cost + mk.cost) (p := (compCostPoly B p).add (exprCostPoly B mk))
        (by rw [CostPoly.eval_add]; omega) hOk.2.2 hL.1; cp_ev
  | foldM k l z f ihf =>
      cp_ok hOk hC
      have hl := expr_cost_le_costPoly hB l (hC.imp (fun h => h.1.1) fun ⟨hK, _⟩ => hK.2.1) hL.2.1 hOk.1.1
      have hz := expr_cost_le_costPoly hB z (hC.imp (fun h => h.1.2) fun ⟨hK, _⟩ => hK.2.2.1) hL.2.2.1 hOk.1.2
      have hf := ihf (hC.imp And.right fun ⟨hK, hI⟩ => ⟨hK.2.2.2, hI⟩) hL.2.2.2 hOk.2.1
      have hmul := mul_succ_le_mulM hf hOk.2.2 hL.1; cp_ev

private theorem comp_cost_le_of_check {C : ChallengerOracle} {B K M Q L Cst : ℕ} (hB : bits K ≤ B)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps (pqAuthChalIface C) Γ t)
    (hC : compNoNatLit c = true ∨ (compConstsLe K c ∧ compNoIndex c = true))
    (hL : compLoopLe M c) (hChk : (compCostPoly B c).check Q L Cst = true) :
    c.cost ≤ Q * (M * M) + L * M + Cst := by
  simp only [CostPoly.check, Bool.and_eq_true, decide_eq_true_eq] at hChk
  have hc := comp_cost_le_costPoly hB c hC hL hChk.1.1.1
  dsimp only [CostPoly.eval] at hc
  exact hc.trans (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ hChk.1.1.2) (Nat.mul_le_mul_right _ hChk.1.2)) hChk.2)

private theorem costPoly_check_dispatchKeyIndQ {C : ChallengerOracle} {B Q L Cst : ℕ} (S : Setup)
    {Γ : List (Ty pqAtomicSig)} {R : Ty pqAtomicSig}
    {qE : Expr pqAtomicOps Γ (pqKeyIndCodec S).Q}
    {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14}
    (hq : exprCostPoly B qE = ⟨0, 0, 1, true⟩)
    (h1 : (compCostPoly B a1).check Q L Cst = true) (h2 : (compCostPoly B a2).check Q L Cst = true)
    (h3 : (compCostPoly B a3).check Q L Cst = true) (h4 : (compCostPoly B a4).check Q L Cst = true)
    (h5 : (compCostPoly B a5).check Q L Cst = true) (h6 : (compCostPoly B a6).check Q L Cst = true)
    (h7 : (compCostPoly B a7).check Q L Cst = true) (h8 : (compCostPoly B a8).check Q L Cst = true)
    (h9 : (compCostPoly B a9).check Q L Cst = true) (h10 : (compCostPoly B a10).check Q L Cst = true)
    (h11 : (compCostPoly B a11).check Q L Cst = true) (h12 : (compCostPoly B a12).check Q L Cst = true)
    (h13 : (compCostPoly B a13).check Q L Cst = true) (h14 : (compCostPoly B a14).check Q L Cst = true) :
    (compCostPoly B (dispatchKeyIndQ (I := pqAuthChalIface C) (R := R) S qE
      a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14)).check Q L (Cst + 40) = true := by
  simp only [dispatchKeyIndQ, compCostPoly, compCostPoly_rename, exprCostPoly, Expr.v0, hq]
  have s1 :=
    CostPoly.check_caseSum (by omega) h1 (CostPoly.check_caseSum (by omega) h2
      (CostPoly.check_caseSum (by omega) h3 (CostPoly.check_caseSum (by omega) h4
        (CostPoly.check_caseSum (by omega) h5 (CostPoly.check_caseSum (by omega) h6
          (CostPoly.check_caseSum (by omega) h7 (CostPoly.check_caseSum (by omega) h8
            (CostPoly.check_caseSum (by omega) h9 (CostPoly.check_caseSum (by omega) h10
              (CostPoly.check_caseSum (by omega) h11 (CostPoly.check_caseSum (by omega) h12
                (CostPoly.check_caseSum (by omega) h13 h14))))))))))))
  simp only [CostPoly.check, Bool.and_eq_true, decide_eq_true_eq] at s1 ⊢
  exact ⟨s1.1, by omega⟩

private theorem activeM_le_mOn (S : Setup) (b : QueryBudget) :
    activeMId S b ≤ activeMOn S b ∧ activeMSpk S b ≤ activeMOn S b ∧
    activeMOpk S b ≤ activeMOn S b ∧ activeMSend S b ≤ activeMOn S b ∧
    activeMRecv S b ≤ activeMOn S b ∧ activeMSess S b ≤ activeMOn S b :=
  ⟨Nat.min_le_left _ _, Nat.min_le_left _ _, Nat.min_le_left _ _,
    Nat.min_le_left _ _, Nat.min_le_left _ _, Nat.min_le_left _ _⟩

theorem hndlFinishQuadC_loopLe {C : ChallengerOracle} (S : Setup) (b : QueryBudget)
    (hybridCheck : Bool) : compLoopLe (activeMOn S b) (hndlFinishQuadC (C := C) S b hybridCheck) := by
  have hm := activeM_le_mOn S b
  cases hybridCheck <;>
    simp only [hndlFinishQuadC, eAllTestedCleanQuad, eAllTestedCleanClassicalQuad,
      eInitClassicalSummary, eClassicalCorrClause, eAllTestedCleanMode, Bool.false_eq_true, ↓reduceIte,
      eBoolEq, sampBool, eOr, eIsHonestUncorrupted, eFindHonestPrin, eIsSpkRevealed,
      ePartnerKeysEq, ePbEq, eOptPb32Eq, pqOp, wkE, stInitSess, stRespSess, stPrins, stSpks, stSecb,
      ActiveProgs.stCtrl, ActiveProgs.stKeys, ActiveProgs.stSess, isTested, isFresh, isSpkHon,
      isOpkHon, isPqHon, isRev, isPKeys, rsTested, rsRev, rsSenderHon, rsPKeys, pkIkAP8, pkPeerIkP8,
      pkSpkP8, pkOpkP8?, pkEkA, pkPqspk, pkKemCt, ActiveProgs.peCorr, ActiveProgs.peIkP8,
      ActiveProgs.seRev, ActiveProgs.seSpkPkP8, compLoopLe, exprLoopLe, exprLoopLe_rename, hm, and_self]

theorem hndlFinishQuadC_cost_le {C : ChallengerOracle} (S : Setup) (b : QueryBudget)
    (hybridCheck : Bool) :
    (hndlFinishQuadC (C := C) S b hybridCheck).cost ≤
      50000 * (activeMOn S b * (activeMOn S b + 1)) + 10000 := by
  have hNo : compNoNatLit (hndlFinishQuadC (C := C) S b hybridCheck) = true := by
    cases hybridCheck <;> as_aux_lemma => kernel_rfl
  have hChk : (compCostPoly 1 (hndlFinishQuadC (C := C) S b hybridCheck)).check 50000 50000 10000 = true := by
    cases hybridCheck <;> as_aux_lemma => kernel_rfl
  have h := comp_cost_le_of_check (B := 1) (K := 0) (M := activeMOn S b) (by decide)
    _ (.inl hNo) (hndlFinishQuadC_loopLe S b hybridCheck) hChk
  have e : 50000 * (activeMOn S b * (activeMOn S b + 1)) + 10000 =
      50000 * (activeMOn S b * activeMOn S b) + 50000 * activeMOn S b + 10000 := by ring
  omega

section HandleLoopAndCost

private abbrev InitPlugT (C : ChallengerOracle) (S : Setup) :=
  ∀ {Δ}, Var Δ (hndlStateT S) → Var Δ _root_.ReductionDsl.bundleT → Var Δ (PB 32) →
    Var Δ (PB 32) → Var Δ (PB 32) → Var Δ (.opt (PB 32)) →
    Comp pqAtomicOps (pqAuthChalIface C) Δ (.opt (.prod (PB 1568) (.prod drKeyT (.prod .nat (.list prfCacheEntryT)))))

private abbrev DecPlugT (C : ChallengerOracle) (S : Setup) :=
  ∀ {Δ}, Var Δ (hndlStateT S) → Var Δ spkEntryT → Var Δ _root_.ReductionDsl.hdrT → Var Δ (PB 32) →
    Var Δ (PB 32) → Var Δ (PB 32) → Var Δ (.opt (PB 32)) →
    Comp pqAtomicOps (pqAuthChalIface C) Δ (.prod (.opt drKeyT) (.prod .nat (.list prfCacheEntryT)))

private abbrev initOpkArm {C : ChallengerOracle} (S : Setup) (b : QueryBudget) (p : InitPlugT C S) :=
  initiateCoreC S b true (fun q => .inl (.pair (.fst q) (.fst (.snd q)))) (fun q => .fst q) (fun q => .snd (.snd q)) p

private abbrev initNoOpkArm {C : ChallengerOracle} (S : Setup) (b : QueryBudget) (p : InitPlugT C S) :=
  initiateCoreC S b false (fun q => .inr (.inl (.pair (.fst q) (.fst (.snd q))))) (fun q => .fst q) (fun q => .snd (.snd q)) p

private abbrev accOpkArm {C : ChallengerOracle} (S : Setup) (b : QueryBudget) (p : DecPlugT C S) :=
  acceptCoreC S b true
    (fun q => .inr (.inr (.inl (.pair (.fst q) (.pair (.fst (.snd q)) (.fst (.snd (.snd q))))))))
    (fun q => .fst q) (fun q => .fst (.snd q)) (fun q => eFinVal (.fst (.snd (.snd q)))) (fun q => .snd (.snd (.snd q))) p

private abbrev accNoOpkArm {C : ChallengerOracle} (S : Setup) (b : QueryBudget) (p : DecPlugT C S) :=
  acceptCoreC S b false
    (fun q => .inr (.inr (.inr (.pair (.fst q) (.pair (.fst (.snd q)) (.fst (.snd (.snd q))))))))
    (fun q => .fst q) (fun q => .fst (.snd q)) (fun q => eFinVal (.fst (.snd (.snd q)))) (fun q => .snd (.snd (.snd q))) p

private abbrev hndlHandleGeneric {C : ChallengerOracle} (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh embedChal : Bool) (initPlug : InitPlugT C S) (decPlug : DecPlugT C S) :
    Comp pqAtomicOps (pqAuthChalIface C) [hndlStateT S, keyIndQT S] (.prod keyIndRT (hndlStateT S)) :=
  dispatchKeyIndQ S (.var (.succ .zero))
    (initPrinArm S b) (corruptIKArm S b) (genSpkArm S b embedChal) (genOPKArm S b)
    (initOpkArm S b initPlug) (initNoOpkArm S b initPlug)
    (accOpkArm S b decPlug) (accNoOpkArm S b decPlug)
    (testSessionArm S b) (roQueryArm S roMode) (revealDhSecretsArm S b allowRevealDh)
    (revealSessionKeyArm S b) (registerKeyArm S b) (revealSpkSkArm S b)

private theorem exprLoopLe_incOnState {S : Setup} {Γ : List (Ty pqAtomicSig)} {M : ℕ}
    (st : Expr pqAtomicOps Γ (hndlStateT S)) : exprLoopLe M (incOnState st) ↔ exprLoopLe M st := by
  simp only [incOnState, incOnCtrl, stReplay, stCtrl, exprLoopLe, and_true, and_self]

private theorem exprLoopLe_mkState {S : Setup} {Γ : List (Ty pqAtomicSig)} {M : ℕ}
    (pr sp op ad is rs uo un st' sb bs ss ci oc sc snc rc rem pc) :
    exprLoopLe M (mkState (S := S) (Γ := Γ) pr sp op ad is rs uo un st' sb bs ss ci oc sc snc rc rem pc) ↔
      exprLoopLe M pr ∧ exprLoopLe M sp ∧ exprLoopLe M op ∧ exprLoopLe M ad ∧
      exprLoopLe M is ∧ exprLoopLe M rs ∧ exprLoopLe M uo ∧ exprLoopLe M un ∧
      exprLoopLe M st' ∧ exprLoopLe M sb ∧ exprLoopLe M bs ∧ exprLoopLe M ss ∧
      exprLoopLe M ci ∧ exprLoopLe M oc ∧ exprLoopLe M sc ∧ exprLoopLe M snc ∧
      exprLoopLe M rc ∧ exprLoopLe M rem ∧ exprLoopLe M pc := by
  simp only [mkState, exprLoopLe, and_assoc]

private theorem exprLoopLe_eSidEq {S : Setup} {Γ : List (Ty pqAtomicSig)} {M : ℕ}
    (a b : Expr pqAtomicOps Γ (_root_.ReductionDsl.sidT S)) :
    exprLoopLe M (eSidEq S a b) ↔ exprLoopLe M a ∧ exprLoopLe M b := by
  simp only [eSidEq, pqOp, wkE, exprLoopLe, exprLoopLe_rename, and_true, true_and, and_self]

private theorem exprLoopLe_ePartnerKeysEq {Γ : List (Ty pqAtomicSig)} {M : ℕ}
    (a b : Expr pqAtomicOps Γ partnerKeysT) :
    exprLoopLe M (ePartnerKeysEq a b) ↔ exprLoopLe M a ∧ exprLoopLe M b := by
  simp only [ePartnerKeysEq, ePbEq, eOptPb32Eq, pqOp, pkIkAP8, pkPeerIkP8, pkSpkP8, pkOpkP8?,
    pkEkA, pkPqspk, pkKemCt, wkE, exprLoopLe, exprLoopLe_rename, and_true, and_self]

private theorem exprLoopLe_eFindHonestPrin {Γ : List (Ty pqAtomicSig)} {M M_id : ℕ} (prins pkP8) :
    exprLoopLe M (eFindHonestPrin (Γ := Γ) M_id prins pkP8) ↔
      M_id ≤ M ∧ exprLoopLe M prins ∧ exprLoopLe M pkP8 := by
  simp only [eFindHonestPrin, ePbEq, pqOp, peIkP8, wkE, exprLoopLe, exprLoopLe_rename, and_true]

private theorem exprLoopLe_eIsHonestUncorrupted {Γ : List (Ty pqAtomicSig)} {M M_id : ℕ} (prins pkP8) :
    exprLoopLe M (eIsHonestUncorrupted (Γ := Γ) M_id prins pkP8) ↔
      M_id ≤ M ∧ exprLoopLe M prins ∧ exprLoopLe M pkP8 := by
  simp only [eIsHonestUncorrupted, peCorr, exprLoopLe, exprLoopLe_eFindHonestPrin, and_true]

private theorem exprLoopLe_eIsAdvReg {Γ : List (Ty pqAtomicSig)} {M M_on : ℕ} (adv pkP8) :
    exprLoopLe M (eIsAdvReg (Γ := Γ) M_on adv pkP8) ↔ M_on ≤ M ∧ exprLoopLe M adv ∧ exprLoopLe M pkP8 := by
  simp only [eIsAdvReg, ePbEq, pqOp, wkE, exprLoopLe, exprLoopLe_rename, and_true]

private theorem exprLoopLe_eResolveSigPk {Γ : List (Ty pqAtomicSig)} {M M_id : ℕ} (prins ikB pkP8) :
    exprLoopLe M (eResolveSigPk (Γ := Γ) M_id prins ikB pkP8) ↔
      (M_id ≤ M ∧ exprLoopLe M prins ∧ exprLoopLe M pkP8) ∧ exprLoopLe M ikB := by
  simp only [eResolveSigPk, peIk, exprLoopLe, exprLoopLe_eFindHonestPrin, and_true]

private theorem exprLoopLe_eKoskBundleOk {Γ : List (Ty pqAtomicSig)} {M M_id M_spk M_opk M_on : ℕ}
    (prins spks opks adv ikBP8 spkBP8 opkBP8?) :
    exprLoopLe M (eKoskBundleOk (Γ := Γ) M_id M_spk M_opk M_on prins spks opks adv ikBP8 spkBP8 opkBP8?) ↔
      M_id ≤ M ∧ M_spk ≤ M ∧ M_opk ≤ M ∧ M_on ≤ M ∧
      exprLoopLe M prins ∧ exprLoopLe M spks ∧ exprLoopLe M opks ∧ exprLoopLe M adv ∧
      exprLoopLe M ikBP8 ∧ exprLoopLe M spkBP8 ∧ exprLoopLe M opkBP8? := by
  simp only [eKoskBundleOk, eOr, ePbEq, pqOp, seSpkPkP8, oeOpkPkP8, wkE, exprLoopLe,
    exprLoopLe_rename, exprLoopLe_eFindHonestPrin, exprLoopLe_eIsAdvReg, and_true, true_and]; tauto

private theorem exprLoopLe_eKoskSenderOk {Γ : List (Ty pqAtomicSig)} {M M_id M_on : ℕ}
    (prins adv ikAP8) :
    exprLoopLe M (eKoskSenderOk (Γ := Γ) M_id M_on prins adv ikAP8) ↔
      M_id ≤ M ∧ M_on ≤ M ∧ exprLoopLe M prins ∧ exprLoopLe M adv ∧ exprLoopLe M ikAP8 := by
  simp only [eKoskSenderOk, eOr, exprLoopLe, exprLoopLe_eFindHonestPrin, exprLoopLe_eIsAdvReg, and_true, true_and]; tauto

private theorem exprLoopLe_eCheckBundleProv {Γ : List (Ty pqAtomicSig)} {M M_id M_spk M_opk : ℕ}
    (prins spks opks ikBP8 spkBP8 opkBP8? pqspkB) :
    exprLoopLe M (eCheckBundleProv (Γ := Γ) M_id M_spk M_opk prins spks opks ikBP8 spkBP8 opkBP8? pqspkB) ↔
      M_id ≤ M ∧ M_spk ≤ M ∧ M_opk ≤ M ∧ exprLoopLe M prins ∧ exprLoopLe M spks ∧ exprLoopLe M opks ∧
      exprLoopLe M ikBP8 ∧ exprLoopLe M spkBP8 ∧ exprLoopLe M opkBP8? ∧ exprLoopLe M pqspkB := by
  simp only [eCheckBundleProv, ePbEq, pqOp, seSpkPkP8, sePqPk, oeOpkPkP8, wkE, exprLoopLe,
    exprLoopLe_rename, exprLoopLe_eFindHonestPrin, and_true, true_and]; tauto

private theorem compLoopLe_sampBytes32 {C : ChallengerOracle} {Γ : List (Ty pqAtomicSig)} (M : ℕ) :
    compLoopLe M (sampBytes32 (C := C) (Γ := Γ)) := compLoopLe_of_loopFree _ (by kernel_rfl)
private theorem compLoopLe_sampRandom64 {C : ChallengerOracle} {Γ : List (Ty pqAtomicSig)} (M : ℕ) :
    compLoopLe M (sampRandom64 (C := C) (Γ := Γ)) := compLoopLe_of_loopFree _ (by kernel_rfl)
private theorem compLoopLe_sampDRKey96 {C : ChallengerOracle} {Γ : List (Ty pqAtomicSig)} (M : ℕ) :
    compLoopLe M (sampDRKey96 (C := C) (Γ := Γ)) := compLoopLe_of_loopFree _ (by kernel_rfl)

local macro "loople_simp" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [$xs,*, guardOnline, bindV, letV, caseOptV, qPrim, hv, wkE, wkV, pqOp,
    Bool.false_eq_true, ↓reduceIte, stKeys, stSess, stReplay, stCtrl, stPrins, stSpks, stOpks,
    stAdv, stInitSess, stRespSess, stUsedOpk, stUsedNoOpk, stSeenTriples, stSecb, stBStar,
    stSStar, stChalIn, stCtrs, stPrfCache, stOnCnt, stSpkCnt, stSendCnt, stRecvCnt, stRemChal,
    compLoopLe, exprLoopLe, exprLoopLe_rename, exprLoopLe_incOnState, exprLoopLe_mkState,
    le_rfl, and_self, true_and, and_true])

private theorem compLoopLe_handle_generic {C : ChallengerOracle} (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh embedChal : Bool) {initPlug decPlug}
    (hInit : ∀ {Δ} stv buv d1 d2 d3 d4?, compLoopLe (activeMOn S b) (initPlug (Δ := Δ) stv buv d1 d2 d3 d4?))
    (hDec : ∀ {Δ} stv bv hv0 d1 d2 d3 d4?, compLoopLe (activeMOn S b) (decPlug (Δ := Δ) stv bv hv0 d1 d2 d3 d4?)) :
    compLoopLe (activeMOn S b) (hndlHandleGeneric (C := C) S b roMode allowRevealDh embedChal initPlug decPlug) := by
  have hm := activeM_le_mOn S b
  refine compLoopLe_dispatchKeyIndQ (activeMOn S b) S trivial ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · loople_simp [initPrinArm, eOr, eFinVal, rNone, rInitPrin, compLoopLe_sampBytes32, hm]
  · loople_simp [corruptIKArm, eFinVal, rNone, rCorr, peSec, peIk, peIkP8, hm]
  · cases embedChal <;> loople_simp [genSpkArm, genNormalSlotsC, genChalSlotsC, eOr, eNat2Eq,
      eFinVal, eU32OfNat, eEmptyPb, eEncodeEC1569, eEncodeKEM1569, rNone, rBundle, peSec, peIk,
      compLoopLe_sampBytes32, compLoopLe_sampRandom64, hm]
  · loople_simp [genOPKArm, eOr, eNat3Eq, eNat2Eq, eFinVal, rNone, rPk, compLoopLe_sampBytes32, hm]
  case refine_5 | refine_6 =>
    loople_simp [initOpkArm, initNoOpkArm, initiateCoreC, eFinVal, ePbLen, eEncodeEC1569, eEncodeKEM1569,
      buIkB, buSpkId, buSpkB, buSpkSig, buOpkB?, buPqspkId, buPqspkB, buPqspkSig, rNone, rHdr,
      rInitUnfresh, peSec, peIk, peIkP8, isSid, rsPKeys, rsDkRand, compLoopLe_sampBytes32,
      compLoopLe_sampDRKey96, exprLoopLe_eSidEq, exprLoopLe_ePartnerKeysEq, exprLoopLe_eKoskBundleOk,
      exprLoopLe_eResolveSigPk, exprLoopLe_eIsHonestUncorrupted, exprLoopLe_eFindHonestPrin,
      exprLoopLe_eCheckBundleProv, hInit, hm]
  case refine_7 | refine_8 =>
    loople_simp [accOpkArm, accNoOpkArm, acceptCoreC, eNat2Eq, eNat3Eq, eFinVal, ePbLen, ePbEq, eU32Eq,
      eU32OfNat, eOptU32Eq, eZero32, eEmptyPb, hdIkAPk, hdEkAPk, hdSpkId, hdOpkId?, hdPqspkId,
      hdKemCt, rNone, rAcceptFresh, rDrKey, peSec, peIkP8, seSpkSk, seSpkPkP8, sePqPk, oeOpkSk,
      oeOpkPk, oeOpkPkP8, oeCons, isPKeys, isDkRand, compLoopLe_sampDRKey96,
      exprLoopLe_ePartnerKeysEq, exprLoopLe_eKoskSenderOk, exprLoopLe_eFindHonestPrin, hDec, hm]
  case refine_9 | refine_12 =>
    loople_simp [testSessionArm, revealSessionKeyArm, rNone, rDrKey, isSid, isFresh, isSpkHon, isOpkHon,
      isPqHon, isRev, isTested, isDkReal, isDkRand, rsSid, rsSenderHon, rsTested, rsRev, rsDkReal,
      rsDkRand, exprLoopLe_eSidEq, hm]
  · cases roMode <;> exact compLoopLe_of_loopFree _ (by kernel_rfl)
  · cases allowRevealDh <;> loople_simp [revealDhSecretsArm, rNone, rDhSecrets, peSec, seSpkSk, oeOpkSk, isEkSk, hm]
  · exact compLoopLe_of_loopFree _ (by kernel_rfl)
  · loople_simp [revealSpkSkArm, eNat2Eq, eFinVal, rNone, rSpkSk, seSpkSk, sePqSk, sePqPk, seSlots, hm]

theorem hndlKemCcaHandleC_loopLe (S : Setup) (b : QueryBudget) (roMode allowRevealDh : Bool) :
    compLoopLe (activeMOn S b) (hndlKemCcaHandleC S b roMode allowRevealDh) := by
  have hm := activeM_le_mOn S b
  refine compLoopLe_handle_generic S b roMode allowRevealDh true (fun _ _ _ _ _ _ => ?_) (fun _ _ _ _ _ _ _ => ?_)
  · loople_simp [kemCcaInitPlug, sampBytes32, deriveRealHkdfC, eBuildSecrets3, eBuildSecrets4,
      eFX25519, eFirstSlotBelow, ePbEq, buPqspkB, sePqPk, seBIdx, seSlots, ksCt, ksSs0, ksRandSs, ksSIdx, hm]
  · loople_simp [kemCcaDecPlug, deriveRealHkdfC, eBuildSecrets3, eBuildSecrets4, eFX25519,
      eFirstSlotBelow, ePbEq, hdKemCt, seBIdx, sePqSk, seSlots, ksSIdx, ksCt, ksRandSs, hm]

theorem hndlHkdfPrfHandleC_loopLe (S : Setup) (b : QueryBudget) (roMode allowRevealDh : Bool) :
    compLoopLe (activeMOn S b) (hndlHkdfPrfHandleC S b roMode allowRevealDh) := by
  have hm := activeM_le_mOn S b
  have hEvalSlot : ∀ {Δ} stv bIdx sMin randSs d1 d2 d3 d4?,
      compLoopLe (activeMOn S b) (evalSlotKdfPrfC S b (Δ := Δ) stv bIdx sMin randSs d1 d2 d3 d4?) := by
    intro _ _ _ _ _ _ _ _ _
    loople_simp [evalSlotKdfPrfC, sampDRKey96, sampBytes32, deriveRealHkdfC, eBuildSecrets3,
      eBuildSecrets4, eFX25519, eFindPrfCache, eNat2Eq, ePbEq, eOptPb32Eq, hm]
  refine compLoopLe_handle_generic S b roMode allowRevealDh false (fun _ _ _ _ _ _ => ?_) (fun _ _ _ _ _ _ _ => ?_)
  · loople_simp [hkdfPrfInitPlug, sampBytes32, deriveRealHkdfC, eBuildSecrets3, eBuildSecrets4,
      eFX25519, eFirstSlot, ePbEq, buPqspkB, sePqPk, seBIdx, seSlots, ksCt, ksSIdx, ksRandSs, hm]
    exact hEvalSlot _ _ _ _ _ _ _ _
  · loople_simp [hkdfPrfDecPlug, deriveRealHkdfC, eBuildSecrets3, eBuildSecrets4, eFX25519,
      eFirstSlot, ePbEq, hdKemCt, seBIdx, sePqSk, seSlots, ksSIdx, ksCt, ksRandSs, hm]
    exact hEvalSlot _ _ _ _ _ _ _ _

private theorem cp_shared {C : ChallengerOracle} (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh : Bool) :
    (compCostPoly 194 (initPrinArm (C := C) S b)).check 0 50000 49900 = true ∧
    (compCostPoly 194 (corruptIKArm (C := C) S b)).check 0 50000 49900 = true ∧
    (compCostPoly 194 (genOPKArm (C := C) S b)).check 0 50000 49900 = true ∧
    (compCostPoly 194 (testSessionArm (C := C) S b)).check 0 50000 49900 = true ∧
    (compCostPoly 194 (roQueryArm (C := C) S roMode)).check 0 50000 49900 = true ∧
    (compCostPoly 194 (revealDhSecretsArm (C := C) S b allowRevealDh)).check 0 50000 49900 = true ∧
    (compCostPoly 194 (revealSessionKeyArm (C := C) S b)).check 0 50000 49900 = true ∧
    (compCostPoly 194 (registerKeyArm (C := C) S b)).check 0 50000 49900 = true ∧
    (compCostPoly 194 (revealSpkSkArm (C := C) S b)).check 0 50000 49900 = true :=
  ⟨by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl,
   by as_aux_lemma => kernel_rfl, by cases roMode <;> as_aux_lemma => kernel_rfl,
   by cases allowRevealDh <;> as_aux_lemma => kernel_rfl,
   by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl⟩

private theorem cp_cca (S : Setup) (b : QueryBudget) :
    (compCostPoly 194 (genSpkArm (C := kemCcaOracle) S b true)).check 0 50000 49900 = true ∧
    (compCostPoly 194 (initOpkArm S b (kemCcaInitPlug S b))).check 0 50000 49900 = true ∧
    (compCostPoly 194 (initNoOpkArm S b (kemCcaInitPlug S b))).check 0 50000 49900 = true ∧
    (compCostPoly 194 (accOpkArm S b (kemCcaDecPlug S b))).check 0 50000 49900 = true ∧
    (compCostPoly 194 (accNoOpkArm S b (kemCcaDecPlug S b))).check 0 50000 49900 = true :=
  ⟨by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl,
   by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl⟩

private theorem cp_prf (S : Setup) (b : QueryBudget) :
    (compCostPoly 194 (genSpkArm (C := hkdfPrfOracle) S b false)).check 0 50000 49900 = true ∧
    (compCostPoly 194 (initOpkArm S b (hkdfPrfInitPlug S b))).check 0 50000 49900 = true ∧
    (compCostPoly 194 (initNoOpkArm S b (hkdfPrfInitPlug S b))).check 0 50000 49900 = true ∧
    (compCostPoly 194 (accOpkArm S b (hkdfPrfDecPlug S b))).check 0 50000 49900 = true ∧
    (compCostPoly 194 (accNoOpkArm S b (hkdfPrfDecPlug S b))).check 0 50000 49900 = true :=
  ⟨by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl,
   by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl⟩

private theorem handleC_cost_le_generic {C : ChallengerOracle} (S : Setup) {b : QueryBudget}
    (hq : b.q_total ≤ 2 ^ 192) (roMode allowRevealDh embedChal : Bool) {initPlug decPlug}
    (hCp : (compCostPoly 194 (genSpkArm (C := C) S b embedChal)).check 0 50000 49900 = true ∧
      (compCostPoly 194 (initOpkArm (C := C) S b initPlug)).check 0 50000 49900 = true ∧
      (compCostPoly 194 (initNoOpkArm (C := C) S b initPlug)).check 0 50000 49900 = true ∧
      (compCostPoly 194 (accOpkArm (C := C) S b decPlug)).check 0 50000 49900 = true ∧
      (compCostPoly 194 (accNoOpkArm (C := C) S b decPlug)).check 0 50000 49900 = true)
    (hNo : compNoIndex (hndlHandleGeneric (C := C) S b roMode allowRevealDh embedChal initPlug decPlug) = true)
    (hCst : compConstsLe (hndlMaxConst S b) (hndlHandleGeneric (C := C) S b roMode allowRevealDh embedChal initPlug decPlug))
    (hLp : compLoopLe (activeMOn S b) (hndlHandleGeneric (C := C) S b roMode allowRevealDh embedChal initPlug decPlug)) :
    (hndlHandleGeneric (C := C) S b roMode allowRevealDh embedChal initPlug decPlug).cost ≤
      50000 * (activeMOn S b + 1) := by
  obtain ⟨s0, s1, s3, s8, s9, s10, s11, s12, s13⟩ := cp_shared (C := C) S b roMode allowRevealDh
  obtain ⟨c2, c4, c5, c6, c7⟩ := hCp
  have h := comp_cost_le_of_check (B := 194) (K := hndlMaxConst S b) (M := activeMOn S b)
    (bits_hndlMaxConst_le_194 S hq) _ (.inr ⟨hCst, hNo⟩) hLp
    (costPoly_check_dispatchKeyIndQ (C := C) (B := 194) S rfl s0 s1 c2 s3 c4 c5 c6 c7 s8 s9 s10 s11 s12 s13)
  exact h.trans (by omega)

theorem hndlKemCcaHandleC_cost_le (S : Setup) {b : QueryBudget} (hq : b.q_total ≤ 2 ^ 192)
    (roMode allowRevealDh : Bool) :
    (hndlKemCcaHandleC S b roMode allowRevealDh).cost ≤ 50000 * (activeMOn S b + 1) :=
  handleC_cost_le_generic S hq roMode allowRevealDh true (cp_cca S b)
    (by cases roMode <;> cases allowRevealDh <;> as_aux_lemma => kernel_rfl)
    (hndlKemCcaClampedRed_constsLe S b roMode allowRevealDh false).2.1
    (hndlKemCcaHandleC_loopLe S b roMode allowRevealDh)

theorem hndlHkdfPrfHandleC_cost_le (S : Setup) {b : QueryBudget} (hq : b.q_total ≤ 2 ^ 192)
    (roMode allowRevealDh : Bool) :
    (hndlHkdfPrfHandleC S b roMode allowRevealDh).cost ≤ 50000 * (activeMOn S b + 1) :=
  handleC_cost_le_generic S hq roMode allowRevealDh false (cp_prf S b)
    (by cases roMode <;> cases allowRevealDh <;> as_aux_lemma => kernel_rfl)
    (hndlHkdfPrfActiveRed_constsLe S b roMode allowRevealDh false).2.1
    (hndlHkdfPrfHandleC_loopLe S b roMode allowRevealDh)

private theorem cost_roQueryArm_le {C : ChallengerOracle} (S : Setup) (roMode : Bool) :
    (roQueryArm (C := C) S roMode).cost ≤ 400 := by
  cases roMode <;>
    simp only [roQueryArm, bindV, qPrim, hv, rNone, rDrKey, Bool.false_eq_true, ↓reduceIte,
      Comp.cost, Expr.cost, pqAuthChalIface] <;> decide

end HandleLoopAndCost

/-! ### 3.1. Per-Query `costAtS` Bound on `.roQuery sec` (`≤ 500`) -/

theorem costAtS_reSampC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} (f : SampFn I) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t) (ρ : Env Γ),
      costAtS (reSampC f c) ρ = costAtS c ρ
  | _, _, .ret _, _ => rfl
  | _, _, .bind c k, ρ => by
      simp only [reSampC, costAtS, costAtS_reSampC f c, cost_reSampC, pureEval?_reSampC_apply]
      cases c.pureEval? ρ <;> simp [costAtS_reSampC f k]
  | _, _, .ite _ c d, _ => by simp only [reSampC, costAtS, costAtS_reSampC f c, costAtS_reSampC f d]
  | _, _, .caseOpt e n s, ρ => by
      simp only [reSampC, costAtS]; cases e.eval ρ <;> simp [costAtS_reSampC f n, costAtS_reSampC f s]
  | _, _, .caseSum e l r, ρ => by
      simp only [reSampC, costAtS]; cases e.eval ρ <;> simp [costAtS_reSampC f l, costAtS_reSampC f r]
  | _, _, .sample s e, _ => cost_reSampC f (.sample s e)
  | _, _, .query g e, _ => cost_reSampC f (.query g e)
  | _, _, .iter n e b, _ => cost_reSampC f (.iter n e b)
  | _, _, .findM K l p, _ => cost_reSampC f (.findM K l p)
  | _, _, .anyM K l p, _ => cost_reSampC f (.anyM K l p)
  | _, _, .mapM K l g, _ => cost_reSampC f (.mapM K l g)
  | _, _, .consumeFirstM K l p mk, _ => cost_reSampC f (.consumeFirstM K l p mk)
  | _, _, .foldM K l z g, _ => cost_reSampC f (.foldM K l z g)

private theorem costAtS_dispatchKeyIndQ_ro_le {C : ChallengerOracle} (S : Setup)
    {Γ : List (Ty pqAtomicSig)} {R : Ty pqAtomicSig}
    {qE : Expr pqAtomicOps Γ (pqKeyIndCodec S).Q}
    {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14}
    (ρ : Env Γ) (sec : Bytes) (hq : qE.eval ρ = (pqKeyIndCodec S).qenc (.roQuery sec)) :
    costAtS (dispatchKeyIndQ (I := pqAuthChalIface C) (R := R) S qE
        a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14) ρ ≤ qE.cost + a10.cost + 40 := by
  have hInl : ∀ {Δ a b rT} {e : Expr pqAtomicOps Δ (.sum a b)}
      {l : Comp pqAtomicOps (pqAuthChalIface C) (a :: Δ) rT} {r : Comp pqAtomicOps (pqAuthChalIface C) (b :: Δ) rT}
      {ρ' : Env Δ} {x : a.denote},
      e.eval ρ' = .inl x → costAtS (.caseSum e l r) ρ' = e.cost + costAtS l (.cons x ρ') + 1 :=
    fun hx => by simp only [costAtS, hx]
  have hInr : ∀ {Δ a b rT} {e : Expr pqAtomicOps Δ (.sum a b)}
      {l : Comp pqAtomicOps (pqAuthChalIface C) (a :: Δ) rT} {r : Comp pqAtomicOps (pqAuthChalIface C) (b :: Δ) rT}
      {ρ' : Env Δ} {y : b.denote},
      e.eval ρ' = .inr y → costAtS (.caseSum e l r) ρ' = e.cost + costAtS r (.cons y ρ') + 1 :=
    fun hy => by simp only [costAtS, hy]
  unfold dispatchKeyIndQ
  rw [hInr hq, hInr rfl, hInr rfl, hInr rfl, hInr rfl, hInr rfl, hInr rfl, hInr rfl, hInr rfl, hInl rfl]
  have hv0 : ∀ {Δ u}, (Expr.v0 : Expr pqAtomicOps (u :: Δ) u).cost = 1 := fun {_ _} => rfl
  rw [hv0, hv0, hv0, hv0, hv0, hv0, hv0, hv0, hv0]
  have hstep : ∀ {k a b : ℕ}, a ≤ b → k + a + 1 ≤ k + b + 1 := fun h => by omega
  refine le_trans ?_ (by omega : qE.cost + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + a10.cost + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 ≤ qE.cost + a10.cost + 40)
  refine hstep (hstep (hstep (hstep (hstep (hstep (hstep (hstep (hstep (hstep ?_)))))))))
  exact (costAtS_le_cost _ _).trans (by simp only [comp_cost_rename, le_refl])

private theorem costAtS_reSampC_handle_ro_le {C : ChallengerOracle} (S : Setup) (roMode : Bool)
    {w : ℕ} (hw0 : 0 < w) {a1 a2 a3 a4 a5 a6 a7 a8 a9 a11 a12 a13 a14}
    (st : (hndlStateT S).denote) (sec : Bytes) :
    costAtS (reSampC (pqBaseSampFn w hw0) (dispatchKeyIndQ (I := pqAuthChalIface C)
        (R := .prod keyIndRT (hndlStateT S)) S (.var (.succ .zero))
        a1 a2 a3 a4 a5 a6 a7 a8 a9 (roQueryArm S roMode) a11 a12 a13 a14))
      (.cons st (.cons ((pqKeyIndCodec S).qenc (.roQuery sec)) .nil)) ≤ 500 := by
  rw [costAtS_reSampC]
  have hRo := cost_roQueryArm_le (C := C) S roMode
  have hqC : (Expr.var (.succ .zero) : Expr pqAtomicOps [hndlStateT S, keyIndQT S] (keyIndQT S)).cost = 1 := rfl
  exact (costAtS_dispatchKeyIndQ_ro_le (C := C) S _ sec rfl).trans (by omega)

theorem costAtS_reSampC_kemCcaHandle_ro_le (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh : Bool) {w : ℕ} (hw0 : 0 < w) (st : (hndlStateT S).denote) (sec : Bytes) :
    costAtS (reSampC (pqBaseSampFn w hw0) (hndlKemCcaHandleC S b roMode allowRevealDh))
      (.cons st (.cons ((pqKeyIndCodec S).qenc (.roQuery sec)) .nil)) ≤ 500 :=
  costAtS_reSampC_handle_ro_le (C := kemCcaOracle) S roMode hw0 st sec

theorem costAtS_reSampC_hkdfPrfHandle_ro_le (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh : Bool) {w : ℕ} (hw0 : 0 < w) (st : (hndlStateT S).denote) (sec : Bytes) :
    costAtS (reSampC (pqBaseSampFn w hw0) (hndlHkdfPrfHandleC S b roMode allowRevealDh))
      (.cons st (.cons ((pqKeyIndCodec S).qenc (.roQuery sec)) .nil)) ≤ 500 :=
  costAtS_reSampC_handle_ro_le (C := hkdfPrfOracle) S roMode hw0 st sec

end CostBounds

/-! ## §4. Canonical `hndlRC`, `hndlKs`, Static Fuels, `hp ≤ pqCanonHm`, `RSer` Time, & `HndlTightCert1` -/

section StaticFuelsAndCert

/-- Split-cost certificate for HNDL `KemIndCca` and `HkdfPrf` active reductions. -/
@[expose] def hndlArmSplitNums (S : Setup) (b : QueryBudget) : ArmSplitNums :=
  let mOn := activeMOn S b
  ⟨1000 * (mOn * (mOn + 1)) + 1000, 1000 * (mOn + 1), 1000⟩

theorem hndlArmSplitNums_split_le (S : Setup) (b : QueryBudget) :
    let s := hndlArmSplitNums S b
    s.cFix + keyIndKindCounts b 0 * s.cOn + keyIndKindCounts b 1 * s.cOff ≤
      stepCostBudgetSplitRAM S b b.q_ro := by
  have hDec := stepCostBudgetSplitRAM_decomp S b b.q_ro
  dsimp only [hndlArmSplitNums, activeMOn, keyIndKindCounts] at hDec ⊢
  set M_on := min b.q_on b.q_total
  set M_off := min b.q_ro b.q_total
  have h1 : 1000 * (M_on * (M_on + 1)) + 1000 + M_on * (1000 * (M_on + 1)) + M_off * 1000 =
      2000 * (M_on * (M_on + 1)) + 1000 + 1000 * M_off := by ring
  rw [h1]
  have hA : 2000 * (M_on * (M_on + 1)) ≤ 587776 * (M_on * (M_on + 1)) := Nat.mul_le_mul_right _ (by decide)
  have hB : 1000 * M_off ≤ 40960 * M_off := Nat.mul_le_mul_right _ (by decide)
  omega

/-- Canonical `finish` `xMax` bound for `hndlFinishQuadC`. -/
@[expose] def hndlXFin (S : Setup) (b : QueryBudget) : ℕ :=
  1000000000 + 500000000 * (activeMOn S b * (activeMOn S b + 1))

/-- Canonical per-kind fuel list `[k₀, k₁]`. -/
@[expose] def hndlKs (S : Setup) (b : QueryBudget) (n : ℕ) : List ℕ :=
  pqCanonKindList 8000 (activeMOn S b) n 250 150 6800050000 (hndlArmSplitNums S b)

/-- Concrete 1-stage `RedCode` instantiation for HNDL `KeyInd` reductions. -/
@[expose] def hndlCanonRC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {rIn : Ty pqAtomicSig} {S : Setup} {w : ℕ} (hw : 0 < w) (hw64 : 64 ≤ w)
    (E : ExtCode pqAtomicOps) (EC : ExtCodeC pqAtomicOps I)
    (R : CostedReduction pqAtomicOps I (keyIndSpec S) (pqKeyIndCodec S) rIn .unit .bool .bool)
    (LX : Lay rIn) (hLX : LayW w LX) (b : QueryBudget) (n nIO : ℕ) : RedCode where
  init := natInitPC hw (pqCanonFB w nIO) (pqCanonHB w nIO) (compReq E EC R.init)
    1000000000 (compLen E EC R.init) (70 * (nIO + 1) + 30000) 10000 LX hLX (unitSer w []) 3
  step := hndlHandlePC hw (pqCanonFB w nIO) (compReq E EC R.handle)
    (4000000000 * (b.q_total + 1) + 150 * (n + 1)) (compLen E EC R.handle)
    (70 * (n + 1) + 30000) (26 * (n + 1) + 50000000)
    (keyIndQLay S) (layW_keyIndQ S hw64) (hndlKeyIndRSer w []) 3
  fin := natFinishPC hw (pqCanonFB w nIO) (compReq E EC R.finish)
    (hndlXFin S b) (compLen E EC R.finish) (70 * (nIO + 1) + 30000) (100 * (nIO + 1) + 40000000)
    boolLay (layW_bool w) (boolSer w []) 3

/-- Canonical per-kind heap delta schedule shared by HNDL `KemIndCca` and `HkdfPrf` reductions. -/
@[expose] def hndlDelta (S : Setup) (b : QueryBudget) (n : ℕ) : Fin 2 → ℕ :=
  pqCanonDelta 8000 (activeMOn S b) n 250 150 6800050000 (hndlArmSplitNums S b)

theorem hndlCanonRC_step_def {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {rIn : Ty pqAtomicSig} {S : Setup} {w : ℕ} (hw0 : 0 < w) (hw64 : 64 ≤ w)
    (E : ExtCode pqAtomicOps) (EC : ExtCodeC pqAtomicOps I)
    (R : CostedReduction pqAtomicOps I (keyIndSpec S) (pqKeyIndCodec S) rIn .unit .bool .bool)
    (LX : Lay rIn) (hLX : LayW w LX) (b : QueryBudget) (n nIO : ℕ) :
    (hndlCanonRC hw0 hw64 E EC R LX hLX b n nIO).step =
      hndlHandlePC hw0 (pqCanonFB w nIO) (compReq E EC R.handle)
        (4000000000 * (b.q_total + 1) + 150 * (n + 1)) (compLen E EC R.handle)
        (70 * (n + 1) + 30000) (26 * (n + 1) + 50000000)
        (keyIndQLay S) (layW_keyIndQ S hw64) (hndlKeyIndRSer w []) 3 := rfl

theorem hndlCanonRC_step_parts {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {rIn : Ty pqAtomicSig} {S : Setup} {w : ℕ} (hw0 : 0 < w) (hw64 : 64 ≤ w)
    (E : ExtCode pqAtomicOps) (EC : ExtCodeC pqAtomicOps I)
    (R : CostedReduction pqAtomicOps I (keyIndSpec S) (pqKeyIndCodec S) rIn .unit .bool .bool)
    (LX : Lay rIn) (hLX : LayW w LX) (b : QueryBudget) (n nIO : ℕ) :
    let stp := (hndlCanonRC hw0 hw64 E EC R LX hLX b n nIO).step
    stp.tPre = (70 * (n + 1) + 30000) + 5 ∧
    stp.xMax = 4000000000 * (b.q_total + 1) + 150 * (n + 1) ∧
    stp.tSuf = 7 + (2 + 2 * (26 * (n + 1) + 50000000)) := ⟨rfl, rfl, rfl⟩

theorem hndlKs_getD_0 (S : Setup) (b : QueryBudget) (n d : ℕ) :
    (hndlKs S b n).getD 0 d =
      8000 * (1000 * (activeMOn S b + 1)) + 4000000000 * (activeMOn S b + 1) +
        250 * (n + 1) + 6800050000 := by
  simp only [hndlKs, hndlArmSplitNums, pqCanonKindList, List.getD_cons_zero]

theorem hndlKs_getD_1 (S : Setup) (b : QueryBudget) (n d : ℕ) :
    (hndlKs S b n).getD 1 d = 8000 * 1000 + 400000000 + 150 * (n + 1) + 400000 := by
  simp only [hndlKs, hndlArmSplitNums, pqCanonKindList, List.getD_cons_succ, List.getD_cons_zero]

theorem stepFuel_kind0_le {S : Setup} {b : QueryBudget} {w n mOn mDh cHdl tB0 : ℕ}
    (rcStep : PhaseCode)
    (hPre : rcStep.tPre = (70 * (n + 1) + 30000) + 5)
    (hXMax : rcStep.xMax = 4000000000 * (b.q_total + 1) + 150 * (n + 1))
    (hSuf : rcStep.tSuf = 7 + (2 + 2 * (26 * (n + 1) + 50000000)))
    (t : KeyIndQuery S) (hkind : (keyIndGame S).kind t = (0 : Fin 2).val)
    (hHdl : cHdl ≤ 50000 * (mOn + 1)) (hmOn : mOn = activeMOn S b) (hmDh : mDh = activeMDh S b)
    (htB0 : tB0 = 35 * cHdl + (3999000000 * (mOn + 1) + 150 * (n + 1))) :
    ((70 * (n + 1) + 30000) + 5) + tB0 + (7 + (2 + 2 * (10000 * mDh + 50000000))) + 1 ≤
      stepFuel w (rcStep.tPre + (35 * cHdl + rcStep.xMax) + rcStep.tSuf + 1)
        (hndlKs S b n) (keyIndGame S) t := by
  subst hmOn hmDh htB0; rw [hPre, hXMax, hSuf]
  have hMleQ : activeMOn S b ≤ b.q_total := Nat.min_le_right _ _
  have hDhLeM : activeMDh S b ≤ activeMOn S b := Nat.min_le_left _ _
  refine le_stepFuel (by omega) ?_
  rw [hkind, show ((0 : Fin 2).val) = 0 from rfl, hndlKs_getD_0]; omega

theorem stepFuel_kind1_le {S : Setup} {b : QueryBudget} {w n cHdl : ℕ}
    (rcStep : PhaseCode)
    (hPre : rcStep.tPre = (70 * (n + 1) + 30000) + 5)
    (hXMax : rcStep.xMax = 4000000000 * (b.q_total + 1) + 150 * (n + 1))
    (hSuf : rcStep.tSuf = 7 + (2 + 2 * (26 * (n + 1) + 50000000)))
    (t : KeyIndQuery S) (hkind : (keyIndGame S).kind t = (1 : Fin 2).val) :
    ((70 * (n + 1) + 30000) + 5) + (35 * 500 + (49 * (n + 1) + 9100000)) +
      (7 + (2 + 2 * 15000000)) + 1 ≤
      stepFuel w (rcStep.tPre + (35 * cHdl + rcStep.xMax) + rcStep.tSuf + 1)
        (hndlKs S b n) (keyIndGame S) t := by
  rw [hPre, hXMax, hSuf]
  refine le_stepFuel (by omega) ?_
  rw [hkind, show ((1 : Fin 2).val) = 1 from rfl, hndlKs_getD_1]; omega

private theorem quad_mono_loc {a c : ℕ} (h : a ≤ c) : a * (a + 1) ≤ c * (c + 1) :=
  Nat.mul_le_mul h (Nat.add_le_add_right h 1)

private theorem ex_quad_bound (k C : ℕ) (hC : C ≤ 7255520000) :
    k * (4000000000 * (k + 1) + C) + 500000000 * (k * (k + 1)) ≤ 11755520000 * (k * (k + 1)) := by
  have h1 : 4000000000 * (k + 1) + C ≤ 11255520000 * (k + 1) := by
    have hc : C ≤ 7255520000 * (k + 1) := le_trans hC (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    have e : 4000000000 * (k + 1) + 7255520000 * (k + 1) = 11255520000 * (k + 1) := by ring
    rw [← e]; exact Nat.add_le_add_left hc _
  have hm := Nat.mul_le_mul_left k h1
  have e2 : k * (11255520000 * (k + 1)) + 500000000 * (k * (k + 1)) = 11755520000 * (k * (k + 1)) := by ring
  rw [← e2]; exact Nat.add_le_add_right hm _

private theorem io_split_bound_loc {q c0 c1 n nIO k0 k1 kF : ℕ}
    (hn : n ≤ nIO) (hc0 : c0 ≤ q) (hc1 : c1 ≤ q) (hk01 : k0 + k1 ≤ 500) (hkF : kF ≤ 500) :
    kF * (nIO + 1) + c0 * (k0 * (n + 1)) + c1 * (k1 * (n + 1)) ≤ 500 * ((q + 1) * (nIO + 1)) := by
  have hF : kF * (nIO + 1) ≤ 500 * (nIO + 1) := Nat.mul_le_mul_right _ hkF
  have h0 : c0 * (k0 * (n + 1)) ≤ q * (k0 * (nIO + 1)) :=
    Nat.mul_le_mul hc0 (Nat.mul_le_mul_left k0 (Nat.add_le_add_right hn 1))
  have h1 : c1 * (k1 * (n + 1)) ≤ q * (k1 * (nIO + 1)) :=
    Nat.mul_le_mul hc1 (Nat.mul_le_mul_left k1 (Nat.add_le_add_right hn 1))
  have h01 : q * (k0 * (nIO + 1)) + q * (k1 * (nIO + 1)) ≤ q * (500 * (nIO + 1)) := by
    have e : q * (k0 * (nIO + 1)) + q * (k1 * (nIO + 1)) = q * ((k0 + k1) * (nIO + 1)) := by ring
    rw [e]; exact Nat.mul_le_mul_left q (Nat.mul_le_mul_right _ hk01)
  have e : 500 * ((q + 1) * (nIO + 1)) = 500 * (nIO + 1) + q * (500 * (nIO + 1)) := by ring
  rw [e]; exact le_trans (by omega : _ ≤ 500 * (nIO + 1) + (q * (k0 * (nIO + 1)) + q * (k1 * (nIO + 1))))
    (Nat.add_le_add_left h01 _)

/-- **All 3 static transducer fuel obligations for `hndlCanonRC` + `hndlKs`**. -/
theorem hndlCanonRC_all_fuels_ok {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {rIn : Ty pqAtomicSig} (S : Setup) (b : QueryBudget) {w n nIO : ℕ}
    (hw64 : 64 ≤ w) (hn512 : 512 ≤ n) (hn : n ≤ nIO)
    (E : ExtCode pqAtomicOps) (EC : ExtCodeC pqAtomicOps I)
    (R : CostedReduction pqAtomicOps I (keyIndSpec S) (pqKeyIndCodec S) rIn .unit .bool .bool)
    (LX : Lay rIn) (hLX : LayW w LX)
    (hInitC : R.init.cost ≤ 3 * activeMOn S b + 5000)
    (hHdlC : R.handle.cost ≤ 50000 * (activeMOn S b + 1))
    (hFinC : R.finish.cost ≤ 50000 * (activeMOn S b * (activeMOn S b + 1)) + 10000) :
    let P := withKindFuels
      (compileRedB 35 w E EC R (hndlCanonRC (by omega) hw64 E EC R LX hLX b n nIO)) (hndlKs S b n)
    P.tStep ≤ pqCanonTUnif S b nIO ∧
    P.tInit + b.q_total * P.tStep + P.tFin ≤ pqCanonTUnif S b nIO ∧
    RAMKindBudget P w n 2 (keyIndKindCounts b) (pqCanonTSplit S b b.q_ro nIO) := by
  set M := activeMOn S b; set Q := b.q_total; set c0 := keyIndKindCounts b 0; set c1 := keyIndKindCounts b 1
  set K := stepCostBudgetRAM S b; set KS := stepCostBudgetSplitRAM S b b.q_ro; set s := hndlArmSplitNums S b
  set rc := hndlCanonRC (by omega) hw64 E EC R LX hLX b n nIO
  set qQ := Q * (Q + 1); set cQ := c0 * (c0 + 1); set n1 := n + 1; set nI := nIO + 1
  set cI := R.init.cost; set cH := R.handle.cost; set cF := R.finish.cost
  have hc0 : c0 ≤ Q := Nat.min_le_right _ _
  have hc1 : c1 ≤ Q := Nat.min_le_right _ _
  have hMleQ : M ≤ Q := Nat.min_le_right _ _
  have htI : (compileRedB 35 w E EC R rc).tInit = 35 * cI + 70 * nI + 1000050016 := by
    rw [compileRedB_tInit]; change (1 + (70 * nI + 30000 + 5)) + (35 * cI + 1000000000) + (7 + (2 + 2 * 10000)) + 1 = _; ring
  have htS : (compileRedB 35 w E EC R rc).tStep = 35 * cH + 4000000000 * (Q + 1) + 272 * n1 + 100030015 := by
    rw [compileRedB_tStep]; change ((70 * n1 + 30000) + 5) + (35 * cH + (4000000000 * (Q + 1) + 150 * n1)) +
      (7 + (2 + 2 * (26 * n1 + 50000000))) + 1 = _; ring
  have htF : (compileRedB 35 w E EC R rc).tFin = 35 * cF + hndlXFin S b + 270 * nI + 80030011 := by
    rw [compileRedB_tFin]; change (70 * nI + 30000 + 5) + (35 * cF + hndlXFin S b) +
      (3 + (2 + 2 * (100 * nI + 40000000))) + 1 = _; ring
  have hAdd32 : ∀ {a b' Z : ℕ}, a ≤ 12000 * Z → b' ≤ 20000 * Z → a + b' ≤ 32000 * Z :=
    fun ha hb => (Nat.add_le_add ha hb).trans (le_of_eq (by ring))
  have hHdl : 35 * cH ≤ 12000 * K := by
    have h1 : 35 * cH ≤ 1750000 * (Q + 1) := by omega
    have h2 : 1750000 * (Q + 1) ≤ 12000 * (587776 * (Q + 1)) := by
      rw [show 12000 * (587776 * (Q + 1)) = 7053312000 * (Q + 1) by ring]; exact Nat.mul_le_mul_right _ (by decide)
    exact h1.trans (h2.trans (Nat.mul_le_mul_left 12000 (stepCostBudgetRAM_lin_lb S b)))
  have hTot : 35 * (cI + Q * cH + cF) ≤ 12000 * K := by
    have hMH : Q * cH ≤ 50000 * qQ := by
      have hm := Nat.mul_le_mul_left Q (hHdlC.trans (by omega : 50000 * (M + 1) ≤ 50000 * (Q + 1)))
      rwa [show Q * (50000 * (Q + 1)) = 50000 * qQ by ring] at hm
    have hFQ : cF ≤ 50000 * qQ + 10000 :=
      hFinC.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 50000 (quad_mono_loc hc0)) 10000)
    have h1 : 35 * (cI + Q * cH + cF) ≤ 3500000 * qQ + 105 * Q + 525000 := by omega
    have h2 : 3500000 * qQ + 105 * Q + 525000 ≤ 12000 * (587776 * qQ + 587776 * Q + 587776) := by
      rw [show 12000 * (587776 * qQ + 587776 * Q + 587776) = 7053312000 * qQ + 7053312000 * Q + 7053312000 by ring]
      have := Nat.mul_le_mul_right qQ (by decide : 3500000 ≤ 7053312000)
      have := Nat.mul_le_mul_right Q (by decide : 105 ≤ 7053312000); omega
    exact h1.trans (h2.trans (Nat.mul_le_mul_left 12000 (stepCostBudgetRAM_decomp_full S b)))
  have hFix : 35 * (cI + cF) ≤ 8000 * s.cFix + 200000000 := by
    have : M ≤ M * (M + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos M)
    change 35 * (cI + cF) ≤ 8000 * (1000 * (M * (M + 1)) + 1000) + 200000000; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [withKindFuels_tStep, htS]; unfold pqCanonTUnif
    have hEx : 4000000000 * (Q + 1) + 100030015 ≤ 20000 * K := by
      have h1 : 100030015 ≤ 7755520000 * (Q + 1) :=
        le_trans (by decide : 100030015 ≤ 7755520000) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      have e : 4000000000 * (Q + 1) + 7755520000 * (Q + 1) = 20000 * (587776 * (Q + 1)) := by ring
      exact ((Nat.add_le_add_left h1 _).trans (le_of_eq e)).trans (Nat.mul_le_mul_left 20000 (stepCostBudgetRAM_lin_lb S b))
    have hIO : 272 * n1 ≤ 500 * ((Q + 1) * nI) := by
      have := io_split_bound_loc (q := Q) (c0 := 0) (c1 := 0) (k0 := 0) (k1 := 0) (kF := 272)
        hn (Nat.zero_le _) (Nat.zero_le _) (by decide) (by decide)
      have := Nat.mul_le_mul_left 272 (by omega : n1 ≤ nI); dsimp only [n1, nI] at *; omega
    rw [show 35 * cH + 4000000000 * (Q + 1) + 272 * n1 + 100030015 =
      (35 * cH + (4000000000 * (Q + 1) + 100030015)) + 272 * n1 by ring]
    exact Nat.add_le_add (hAdd32 hHdl hEx) hIO
  · rw [withKindFuels_tInit, withKindFuels_tStep, withKindFuels_tFin, htI, htS, htF]; unfold pqCanonTUnif
    have hxFin_q : hndlXFin S b ≤ 1000000000 + 500000000 * qQ :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (quad_mono_loc hc0)) _
    have hEx : (Q * (4000000000 * (Q + 1) + 100030015) + 500000000 * qQ) + 2080080027 ≤ 20000 * K := by
      refine (Nat.add_le_add (ex_quad_bound Q 100030015 (by decide)) (by decide : 2080080027 ≤ 20000 * 587776)).trans ?_
      have e1 : 20000 * (587776 * qQ + 587776 * Q + 587776) = 11755520000 * qQ + 11755520000 * Q + 20000 * 587776 := by ring
      exact (by omega : _ ≤ 20000 * (587776 * qQ + 587776 * Q + 587776)).trans
        (Nat.mul_le_mul_left 20000 (stepCostBudgetRAM_decomp_full S b))
    have hIO : 340 * nI + Q * (272 * n1) ≤ 500 * ((Q + 1) * nI) := by
      have := io_split_bound_loc (q := Q) (c0 := Q) (c1 := 0) (k0 := 272) (k1 := 0) (kF := 340)
        hn le_rfl (Nat.zero_le _) (by decide) (by decide); dsimp only [n1, nI]; omega
    have hB := Nat.add_le_add (hAdd32 hTot hEx) hIO
    have hEq : (35 * cI + 70 * nI + 1000050016) + Q * (35 * cH + 4000000000 * (Q + 1) + 272 * n1 + 100030015) +
        (35 * cF + (1000000000 + 500000000 * qQ) + 270 * nI + 80030011) =
        (35 * (cI + Q * cH + cF) + ((Q * (4000000000 * (Q + 1) + 100030015) + 500000000 * qQ) + 2080080027)) +
        (340 * nI + Q * (272 * n1)) := by ring
    rw [← hEq] at hB
    exact (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left hxFin_q _) _) _) _).trans hB
  · refine ramKindBudget_two (compileRedB 35 w E EC R rc) _ _ w n (keyIndKindCounts b) _ ?_
    rw [htI, htF]; unfold pqCanonTSplit
    have hio := ramKindIO_le w n hw64 hn512
    have h0_io := Nat.mul_le_mul_left c0 (Nat.add_le_add_left hio (8000 * s.cOn + 4000000000 * (M + 1) + 250 * n1 + 6800050000))
    have h1_io := Nat.mul_le_mul_left c1 (Nat.add_le_add_left hio (8000 * s.cOff + 400000000 + 150 * n1 + 400000))
    have hDec : 587776 * cQ + 587776 + 40960 * c1 ≤ KS := stepCostBudgetSplitRAM_decomp S b b.q_ro
    have hCostPart : 35 * (cI + cF) + c0 * (8000 * s.cOn) + c1 * (8000 * s.cOff) ≤ 12000 * KS := by
      have hA : 35 * (cI + cF) + c0 * (8000 * s.cOn) + c1 * (8000 * s.cOff) ≤
          8000 * (s.cFix + c0 * s.cOn + c1 * s.cOff) + 200000000 := by
        rw [show 8000 * (s.cFix + c0 * s.cOn + c1 * s.cOff) + 200000000 =
          (8000 * s.cFix + 200000000) + (c0 * (8000 * s.cOn) + c1 * (8000 * s.cOff)) by ring, Nat.add_assoc]
        exact Nat.add_le_add_right hFix _
      have hSlack : 200000000 ≤ 4000 * KS :=
        le_trans (by decide : 200000000 ≤ 4000 * 587776) (Nat.mul_le_mul_left 4000 (by omega))
      exact hA.trans ((Nat.add_le_add (Nat.mul_le_mul_left 8000 (hndlArmSplitNums_split_le S b)) hSlack).trans (le_of_eq (by ring)))
    have hExPart : (c0 * (4000000000 * (c0 + 1) + 6800050000) + 500000000 * cQ) + 2080080027 + c1 * 400400000 ≤ 20000 * KS := by
      have hEx1 : c1 * 400400000 ≤ 819200000 * c1 := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by decide)
      refine (Nat.add_le_add (Nat.add_le_add (ex_quad_bound c0 6800050000 (by decide))
        (by decide : 2080080027 ≤ 20000 * 587776)) hEx1).trans ?_
      rw [show 11755520000 * cQ + 20000 * 587776 + 819200000 * c1 = 20000 * (587776 * cQ + 587776 + 40960 * c1) by ring]
      exact Nat.mul_le_mul_left 20000 hDec
    have hIOPart := io_split_bound_loc (q := Q) (k0 := 250 + 18) (k1 := 150 + 18) (kF := 340) hn hc0 hc1 (by decide) (by decide)
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left h0_io _) h1_io) _) ?_
    have lhs_eq : (35 * cI + 70 * nI + 1000050016) +
        c0 * ((8000 * s.cOn + 4000000000 * (M + 1) + 250 * n1 + 6800050000) + 18 * n1) +
        c1 * ((8000 * s.cOff + 400000000 + 150 * n1 + 400000) + 18 * n1) +
        (35 * cF + hndlXFin S b + 270 * nI + 80030011) =
        ((35 * (cI + cF) + c0 * (8000 * s.cOn) + c1 * (8000 * s.cOff)) +
          ((c0 * (4000000000 * (c0 + 1) + 6800050000) + 500000000 * cQ) + 2080080027 + c1 * 400400000)) +
        (340 * nI + c0 * ((250 + 18) * n1) + c1 * ((150 + 18) * n1)) := by
      have hMeq : M = c0 := rfl; have hMeq' : activeMOn S b = c0 := rfl
      dsimp only [hndlXFin]; rw [hMeq, hMeq']; ring
    rw [lhs_eq]; exact Nat.add_le_add (hAdd32 hCostPart hExPart) hIOPart

/-! ### 4.1. Tight Per-Kind `hndlKeyIndRSer` Serializer Time Bounds (`tS₀`, `tS₁`) -/

/-- Tight bit-length bound for `HndlRespInv S b 14563`: `≤ 290 * activeMDh S b + 787000`. -/
theorem hndlRespInv_bits_len_tight_le {S : Setup} {b : QueryBudget} {w : ℕ}
    {r : (keyIndRT : Ty pqAtomicSig).denote} (hr : HndlRespInv S b 14563 r) :
    ((hndlKeyIndRSer w []).bits r).length ≤ 290 * activeMDh S b + 787000 := by
  rw [hndlKeyIndRSer_bits w [] (KeyIndQuery.roQuery (S := S) []) r]
  have hb := rdec_encode_len_le_of_bounds (KeyIndQuery.roQuery (S := S) []) (hndlRespInv_to_bounds hr)
  dsimp only [pqKeyIndCodec] at hb ⊢
  rcases r with ⟨⟩ | ⟨_, _⟩ | _ | ⟨_, _⟩ | _ | _ | ⟨_, _⟩ | ⟨⟩ | _ | ⟨_, _, _, _⟩ | _ <;>
    (dsimp only [hndlRespBitBound] at hb; omega)

/-- Per-kind-0 (online) serializer time bound `tS₀ := 10000 * activeMDh S b + 50000000`. -/
theorem hndlKeyIndRSer_time_kind0_le {S : Setup} {b : QueryBudget} {w n : ℕ}
    {r : (keyIndRT : Ty pqAtomicSig).denote} (hr : HndlRespInv S b 14563 r) :
    5 + (hndlKeyIndRSer w []).time r + 5 ≤ 10000 * activeMDh S b + 50000000 ∧
    10000 * activeMDh S b + 50000000 ≤ pqCanonTSMax (hndlKeyIndIOBound S b n) := by
  have ht := hndlKeyIndRSer_time_le w (S := S) (by decide : ([] : List Bool).length ≤ 2)
    (KeyIndQuery.roQuery (S := S) []) r
  rw [← hndlKeyIndRSer_bits w [] (KeyIndQuery.roQuery (S := S) []) r] at ht
  have hb := hndlRespInv_bits_len_tight_le (w := w) hr
  dsimp only [pqCanonTSMax, hndlKeyIndIOBound, hndlKeyIndAnsBound, activeMDh, activeMOn] at hb ⊢
  exact ⟨by omega, by omega⟩

/-- Per-kind-1 (`.roQuery`) serializer time bound `tS₁ := 15000000`. -/
theorem hndlKeyIndRSer_time_kind1_le {S : Setup} {b : QueryBudget} {w n : ℕ}
    {r : (keyIndRT : Ty pqAtomicSig).denote}
    (hr : r = .inl () ∨ ∃ dk, r = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl dk)))))))) ∧
      DrKeyLenLe 14563 dk) :
    5 + (hndlKeyIndRSer w []).time r + 5 ≤ 15000000 ∧
    15000000 ≤ pqCanonTSMax (hndlKeyIndIOBound S b n) := by
  have ht := hndlKeyIndRSer_time_le w (S := S) (by decide : ([] : List Bool).length ≤ 2)
    (KeyIndQuery.roQuery (S := S) []) r
  have hbits : (BitCodec.encode ((pqKeyIndCodec S).rdec (KeyIndQuery.roQuery (S := S) []) r)).length ≤ 400000 := by
    dsimp only [pqKeyIndCodec]
    rcases hr with rfl | ⟨dk, rfl, hdk⟩
    · have hb := rdec_encode_len_le_of_bounds (S := S) (b := b) (b32 := 14563) (b64 := 14563)
        (bPk := 14563) (bCt := 14563) (.roQuery []) (r := .inl ()) trivial
      dsimp only [pqKeyIndCodec, hndlRespBitBound] at hb; omega
    · have hb := rdec_encode_len_le_of_bounds (S := S) (b := b) (b32 := 14563) (b64 := 14563)
        (bPk := 14563) (bCt := 14563) (.roQuery [])
        (r := .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl dk))))))))) hdk
      dsimp only [pqKeyIndCodec, hndlRespBitBound] at hb; omega
  dsimp only [pqCanonTSMax]; exact ⟨by omega, by omega⟩

/-! ### 4.2. Closed `HndlTightCert1 (2 ^ 27)` & `compReq ≤ 2000000` for Both Active Reductions -/

private theorem pqCanonFB_HB_le_two_pow_192 {S : Setup} {b : QueryBudget} {w q_off nIO : ℕ}
    (hWin : RAMWordWindow w) (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b q_off nIO) nIO) :
    pqCanonFB w nIO ≤ 2 ^ 192 ∧ pqCanonHB w nIO ≤ 2 ^ 192 := by
  have hsp := canonSpace_lt_two_pow_w_of_ramWidthOK hOK
  have h4 := pqCanon_overhead_slack_4x S b (w := w) (q_off := q_off) (nIO := nIO) (by have := hWin.1; omega)
  have hpow : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hWin.2
  dsimp only [canonSpace, pqCanonHB] at hsp h4 ⊢; omega

private theorem compLen_reSamp_of_ksb {C : ChallengerOracle} {ιW : Type} {Wspec : OracleSpec ιW}
    [BitCodec Wspec.Domain] [BitCodec (Σ q : Wspec.Domain, Wspec.Range q)]
    {B : PqIfaceAnsBridge (pqAuthChalIface C) Wspec}
    {w : ℕ} (hw64 : 64 ≤ w) (hw0 : 0 < w) (Sr : PqIfaceQuerySer B w)
    {Γ t} (c : Comp pqAtomicOps (pqAuthChalIface C) Γ t) {K : KStats}
    (hk : compKSB K c = true) (hK : K.len + 420 * K.qrys ≤ 905000) :
    compLen (pqEMF w) (pqECNatReSamp w hw0 (pqBaseSampFn w hw0) rfl Sr keyIndAnsCap)
      (reSampC (pqBaseSampFn w hw0) c) ≤ 905000 := by
  have hcl := compLen_pqECNatReSamp_le (cap := keyIndAnsCap) hw64 (pqBaseSampFn w hw0) rfl Sr
    (reSampC (pqBaseSampFn w hw0) c)
  rw [pqTightCompLen_reSampC, compQueries_reSampC] at hcl
  obtain ⟨-, hL, -, hQ, -⟩ := compKS_bounds_of_ksb hk
  have hq420 := Nat.mul_le_mul_left 420 hQ
  exact hcl.trans (by omega)

private theorem hndlTightCert1_generic {C : ChallengerOracle} {ιW : Type} {Wspec : OracleSpec ιW}
    [BitCodec Wspec.Domain] [BitCodec (Σ q : Wspec.Domain, Wspec.Range q)]
    {B : PqIfaceAnsBridge (pqAuthChalIface C) Wspec} {rIn : Ty pqAtomicSig}
    (S : Setup) (b : QueryBudget) {w n nIO : ℕ}
    (hWin : RAMWordWindow w) (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro nIO) nIO)
    (Sr : PqIfaceQuerySer B w) (hSr : QuerySerNoQHM Sr)
    (R₀ : CostedReduction pqAtomicOps (pqAuthChalIface C) (keyIndSpec S) (pqKeyIndCodec S) rIn .unit .bool .bool)
    (LX : Lay rIn) (hLX : LayW w LX)
    {K1 K2 K3 : KStats} {litW L1 L2 L3 W_sum Q_cnt H_cnt : ℕ}
    (hk1 : compKSB K1 R₀.init = true) (hk2 : compKSB K2 R₀.handle = true) (hk3 : compKSB K3 R₀.finish = true)
    (hLit : compLitW R₀.init + compLitW R₀.handle + compLitW R₀.finish ≤ litW)
    (hInitPh : ∀ room xMax len tD tS, pqCanonFB w nIO ≤ 2 ^ 192 → pqCanonHB w nIO ≤ 2 ^ 192 → len ≤ 905000 →
      NatPhaseOK (2 ^ 20) 12000 776 3
        (natInitPC (by have := hWin.1; omega) (pqCanonFB w nIO) (pqCanonHB w nIO) room xMax len tD tS LX hLX (unitSer w []) 3))
    (hArith : K1.len + 420 * K1.qrys ≤ 905000 ∧ K2.len + 420 * K2.qrys ≤ 905000 ∧ K3.len + 420 * K3.qrys ≤ 905000 ∧
      K1.len + 420 * K1.qrys + 12001 ≤ L1 ∧ K2.len + 420 * K2.qrys + 12001 ≤ L2 ∧ K3.len + 420 * K3.qrys + 12001 ≤ L3 ∧
      L1 ≤ 2 ^ 20 ∧ L2 ≤ 2 ^ 20 ∧ L3 ≤ 2 ^ 20 ∧
      3 + 7 * K1.nodes ≤ 2 ^ 20 ∧ 3 + 7 * K2.nodes ≤ 2 ^ 20 ∧ 3 + 7 * K3.nodes ≤ 2 ^ 20 ∧
      1552 + litW + (K1.opW + K2.opW + K3.opW) + (K1.samps + K2.samps + K3.samps) * (47 * 386) +
        (K1.qrys + K2.qrys + K3.qrys) * (5 * 386) ≤ W_sum ∧
      K1.qrys + K2.qrys + K3.qrys ≤ Q_cnt ∧ Q_cnt + 3 ≤ H_cnt ∧
      2 * (L1 + L2 + L3) + 32 * Q_cnt + 3 * H_cnt + 221 < 2 ^ 20 ∧
      max (max 76 (18 + 42)) (33 + (2 * 20 + 2)) * (L1 + L2 + L3) + W_sum +
        (1500 + 2 * 192 + 15 * (2 * 20 + 2)) * Q_cnt + (140 + 2 * (2 * 20 + 2)) * H_cnt ≤ 2 ^ 27) :
    let hw0 : 0 < w := by have := hWin.1; omega
    let EC := pqECNatReSamp w hw0 (pqBaseSampFn w hw0) rfl Sr keyIndAnsCap
    let rc := hndlCanonRC hw0 hWin.1 (pqEMF w) EC (reSampR (pqBaseSampFn w hw0) R₀) LX hLX b n nIO
    Link1.HndlTightCert1 (2 ^ 27)
      (withKindFuels (compileRedB 35 w (pqEMF w) EC (reSampR (pqBaseSampFn w hw0) R₀) rc) (hndlKs S b n)) := by
  have hw0 : 0 < w := by have := hWin.1; omega
  obtain ⟨hL1B, hL2B, hL3B, hL1, hL2, hL3, hL120, hL220, hL320, hR1, hR2, hR3, hW, hQ, hH, hReloc, hDTight⟩ := hArith
  set EC := pqECNatReSamp w hw0 (pqBaseSampFn w hw0) rfl Sr keyIndAnsCap
  set rc := hndlCanonRC hw0 hWin.1 (pqEMF w) EC (reSampR (pqBaseSampFn w hw0) R₀) LX hLX b n nIO
  obtain ⟨hFB, hHB⟩ := pqCanonFB_HB_le_two_pow_192 hWin hOK
  exact CompileShared.hndlTightCert1_of_ksb (cap := keyIndAnsCap) (L1 := L1) (L2 := L2) (L3 := L3)
    (W_sum := W_sum) (Q_cnt := Q_cnt) (H_cnt := H_cnt)
    hWin.1 hWin.2 (by unfold keyIndAnsCap; decide) (pqBaseSampFn w hw0) rfl Sr hSr R₀ rc (hndlKs S b n)
    (hInitPh _ _ _ _ _ hFB hHB (compLen_reSamp_of_ksb hWin.1 hw0 Sr R₀.init hk1 hL1B))
    (CompileShared.hndlHandlePC_phaseOK20 S (room := compReq (pqEMF w) EC (reSampR (pqBaseSampFn w hw0) R₀).handle)
      (xMax := 4000000000 * (b.q_total + 1) + 150 * (n + 1)) (tD := 70 * (n + 1) + 30000)
      (tS := 26 * (n + 1) + 50000000) (dst := 3) hWin.1 hWin.2 hFB (by decide)
      (compLen_reSamp_of_ksb hWin.1 hw0 Sr R₀.handle hk2 hL2B))
    (CompileShared.natFinishPC_phaseOK20_bool (room := compReq (pqEMF w) EC (reSampR (pqBaseSampFn w hw0) R₀).finish)
      (xMax := hndlXFin S b) (tD := 70 * (nIO + 1) + 30000) (tS := 100 * (nIO + 1) + 40000000) (dst := 3)
      hWin.1 hWin.2 hFB (by decide) (compLen_reSamp_of_ksb hWin.1 hw0 Sr R₀.finish hk3 hL3B))
    (noQHM_natInitPC _ _ _ _ _ _ _ _ _ _ (noQHM_unitSer w []) _)
    (DhRespSer.noQHM_hndlHandlePC _ _ _ _ _ _ _ _ _ (DhRespSer.noQHM_hndlKeyIndRSer w []) _)
    (noQHM_natFinishPC _ _ _ _ _ _ _ _ _ (noQHM_boolSer w []) _) hk1 hk2 hk3
    hLit hL1 hL2 hL3 ⟨hL120, hL220, hL320⟩ hR1 hR2 hR3 hW hQ hH hReloc hDTight

/-- Closed `HndlTightCert1 (2 ^ 27)` for the compiled `KemIndCca` active reduction. -/
theorem hndlTightCert1_kemCca (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w n nIO : ℕ}
    (hWin : RAMWordWindow w) (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro nIO) nIO) :
    let hw0 : 0 < w := by have := hWin.1; omega
    let R₀ := hndlKemCcaRunRed S b roMode allowRevealDh hybridCheck
    let EC := CompileBase.pqECNatKemCca w hw0 keyIndAnsCap
    let rc := hndlCanonRC hw0 hWin.1 (pqEMF w) EC (reSampR (pqBaseSampFn w hw0) R₀)
      DhRespSer.kemInLay (DhRespSer.layW_kemIn (by have := hWin.1; omega)) b n nIO
    Link1.HndlTightCert1 (2 ^ 27)
      (withKindFuels (compileRedB 35 w (pqEMF w) EC (reSampR (pqBaseSampFn w hw0) R₀) rc) (hndlKs S b n)) :=
  hndlTightCert1_generic S b hWin hOK (Wire.pqKemCcaQuerySer (by have := hWin.1; omega))
    (Wire.noQHM_pqKemCcaQuerySer (by have := hWin.1; omega))
    (hndlKemCcaRunRed S b roMode allowRevealDh hybridCheck)
    DhRespSer.kemInLay (DhRespSer.layW_kemIn (by have := hWin.1; omega))
    (L1 := 14000) (L2 := 245000) (L3 := 31000) (W_sum := 7500000) (Q_cnt := 75) (H_cnt := 78)
    (hndlKemCcaClampedRed_init_ksb S b roMode allowRevealDh hybridCheck)
    (hndlKemCcaClampedRed_handle_ksb S b roMode allowRevealDh hybridCheck)
    (hndlFinishQuadC_ksb (C := kemCcaOracle) S b hybridCheck)
    (hndlKemCcaRunRed_litW_le S (q_total_le_two_pow_192_of_ramWidthOK hWin hOK) roMode allowRevealDh hybridCheck)
    (fun room xMax len tD tS hFB hHB hL =>
      CompileShared.natInitPC_phaseOK20_kem (room := room) (xMax := xMax) (tD := tD) (tS := tS) (dst := 3)
        hWin.1 hWin.2 hFB hHB (by decide) hL) (by decide)

/-- Closed `HndlTightCert1 (2 ^ 27)` for the compiled `HkdfPrf` active reduction. -/
theorem hndlTightCert1_hkdfPrf (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w n nIO : ℕ}
    (hWin : RAMWordWindow w) (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro nIO) nIO) :
    let hw0 : 0 < w := by have := hWin.1; omega
    let R₀ := hndlHkdfPrfRunRed S b roMode allowRevealDh hybridCheck
    let EC := CompileBase.pqECNatHkdfPrf w hw0 keyIndAnsCap
    let rc := hndlCanonRC hw0 hWin.1 (pqEMF w) EC (reSampR (pqBaseSampFn w hw0) R₀)
      unitLay (layW_unit w) b n nIO
    Link1.HndlTightCert1 (2 ^ 27)
      (withKindFuels (compileRedB 35 w (pqEMF w) EC (reSampR (pqBaseSampFn w hw0) R₀) rc) (hndlKs S b n)) :=
  hndlTightCert1_generic S b hWin hOK (Wire.pqHkdfPrfQuerySer (by have := hWin.1; omega))
    (Wire.noQHM_pqHkdfPrfQuerySer (by have := hWin.1; omega))
    (hndlHkdfPrfRunRed S b roMode allowRevealDh hybridCheck) unitLay (layW_unit w)
    (L1 := 14000) (L2 := 268000) (L3 := 31000) (W_sum := 7800000) (Q_cnt := 84) (H_cnt := 87)
    (hndlHkdfPrfActiveRed_init_ksb S b roMode allowRevealDh hybridCheck)
    (hndlHkdfPrfActiveRed_handle_ksb S b roMode allowRevealDh hybridCheck)
    (hndlFinishQuadC_ksb (C := hkdfPrfOracle) S b hybridCheck)
    (hndlHkdfPrfRunRed_litW_le S (q_total_le_two_pow_192_of_ramWidthOK hWin hOK) roMode allowRevealDh hybridCheck)
    (fun room xMax len tD tS hFB hHB hL =>
      CompileShared.natInitPC_phaseOK20_unit (room := room) (xMax := xMax) (tD := tD) (tS := tS) (dst := 3)
        hWin.1 hWin.2 hFB hHB (by decide) hL) (by decide)

private theorem runRed_compReq_le_generic {C : ChallengerOracle} {ιW : Type} {Wspec : OracleSpec ιW}
    [BitCodec Wspec.Domain] [BitCodec (Σ q : Wspec.Domain, Wspec.Range q)]
    {B : PqIfaceAnsBridge (pqAuthChalIface C) Wspec} {rIn : Ty pqAtomicSig}
    {S : Setup} {w : ℕ} (hw64 : 64 ≤ w) (hw0 : 0 < w) (Sr : PqIfaceQuerySer B w)
    (R₀ : CostedReduction pqAtomicOps (pqAuthChalIface C) (keyIndSpec S) (pqKeyIndCodec S) rIn .unit .bool .bool)
    {K1 K2 K3 : KStats}
    (hk1 : compKSB K1 R₀.init = true) (hk2 : compKSB K2 R₀.handle = true) (hk3 : compKSB K3 R₀.finish = true)
    (h123 : 3 + 7 * K1.nodes ≤ 2000000 ∧ 3 + 7 * K2.nodes ≤ 2000000 ∧ 3 + 7 * K3.nodes ≤ 2000000) :
    let R := reSampR (pqBaseSampFn w hw0) R₀
    let EC := pqECNatReSamp w hw0 (pqBaseSampFn w hw0) rfl Sr keyIndAnsCap
    compReq (pqEMF w) EC R.init ≤ 2000000 ∧
    compReq (pqEMF w) EC R.handle ≤ 2000000 ∧
    compReq (pqEMF w) EC R.finish ≤ 2000000 := by
  have hreq : ∀ {Γ t} (c : Comp pqAtomicOps (pqAuthChalIface C) Γ t) {K : KStats},
      compKSB K c = true → 3 + 7 * K.nodes ≤ 2000000 →
      compReq (pqEMF w) (pqECNatReSamp w hw0 (pqBaseSampFn w hw0) rfl Sr keyIndAnsCap)
        (reSampC (pqBaseSampFn w hw0) c) ≤ 2000000 := fun c _ hk hK => by
    have hcr := compReq_pqECNatReSamp_le_nodes (cap := keyIndAnsCap) hw64 (pqBaseSampFn w hw0) rfl Sr (reSampC (pqBaseSampFn w hw0) c)
    rw [compNodes_reSampC] at hcr; have hN := (compKS_bounds_of_ksb hk).1; omega
  exact ⟨hreq _ hk1 h123.1, hreq _ hk2 h123.2.1, hreq _ hk3 h123.2.2⟩

theorem hndlKemCcaRunRed_compReq_le (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w : ℕ} (hw64 : 64 ≤ w) :
    let hw0 : 0 < w := by omega
    let R := reSampR (pqBaseSampFn w hw0) (hndlKemCcaRunRed S b roMode allowRevealDh hybridCheck)
    let EC := CompileBase.pqECNatKemCca w hw0 keyIndAnsCap
    compReq (pqEMF w) EC R.init ≤ 2000000 ∧
    compReq (pqEMF w) EC R.handle ≤ 2000000 ∧
    compReq (pqEMF w) EC R.finish ≤ 2000000 :=
  runRed_compReq_le_generic hw64 (by omega) (Wire.pqKemCcaQuerySer (by omega))
    (hndlKemCcaRunRed S b roMode allowRevealDh hybridCheck)
    (hndlKemCcaClampedRed_init_ksb S b roMode allowRevealDh hybridCheck)
    (hndlKemCcaClampedRed_handle_ksb S b roMode allowRevealDh hybridCheck)
    (hndlFinishQuadC_ksb (C := kemCcaOracle) S b hybridCheck) (by decide)

theorem hndlHkdfPrfRunRed_compReq_le (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w : ℕ} (hw64 : 64 ≤ w) :
    let hw0 : 0 < w := by omega
    let R := reSampR (pqBaseSampFn w hw0) (hndlHkdfPrfRunRed S b roMode allowRevealDh hybridCheck)
    let EC := CompileBase.pqECNatHkdfPrf w hw0 keyIndAnsCap
    compReq (pqEMF w) EC R.init ≤ 2000000 ∧
    compReq (pqEMF w) EC R.handle ≤ 2000000 ∧
    compReq (pqEMF w) EC R.finish ≤ 2000000 :=
  runRed_compReq_le_generic hw64 (by omega) (Wire.pqHkdfPrfQuerySer (by omega))
    (hndlHkdfPrfRunRed S b roMode allowRevealDh hybridCheck)
    (hndlHkdfPrfActiveRed_init_ksb S b roMode allowRevealDh hybridCheck)
    (hndlHkdfPrfActiveRed_handle_ksb S b roMode allowRevealDh hybridCheck)
    (hndlFinishQuadC_ksb (C := hkdfPrfOracle) S b hybridCheck) (by decide)

end StaticFuelsAndCert

end Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveCostX

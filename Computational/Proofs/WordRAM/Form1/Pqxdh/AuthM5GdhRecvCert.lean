/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WInterface  -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.SignalPqxdh.AtomicLift
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSiggdhEq
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecv
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvHChalBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvHCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvHRefine
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.Auto.AbsDomain
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.PqAuthMFTable
import Computational.Proofs.WordRAM.Compile.PqMFAuthM5GdhRecv
import Computational.Proofs.WordRAM.Compile.PqMFTightAuth
import Computational.Proofs.WordRAM.Compile.PqMFTightLink
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhReach2
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WBase
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfCore
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigV2Reach
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp
import Computational.Proofs.WordRAM.Form1.Pqxdh.Desc
import Computational.Proofs.WordRAM.Form1.Pqxdh.Link
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeArms
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeComp
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeDomain
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeExpr
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimePrim
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG
import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer

/-!
# Closed Audit-M5 Word-RAM Certificate for `Auth.gdhRecv` (`AuthM5GdhRecvCert`)

Untrusted, proofs only (`Computational/Proofs/WordRAM/Form1/Pqxdh/`, `std3` axioms only).
Closes **Audit-M5 Arm 4 / 10 (`gdhRecv`)**: `authM5GdhRecvCert_closed (S : Setup) : AuthM5GdhRecvCert S`.

Instantiates `SigGdhCoreInst` (`AuthSigV2Reach`) by reusing all 8 non-send/recv arms of
`AuthGdhReach2` via `a1g2Dispatch_{dom,short,hon}` and `a1gRecvLiftA1gArm`, plus reflective
certificates for `a1g2RecvKindInit`, `fgM5RecvSendShadowLegCH`, `fgM5RecvShadowBH`, and `fgExtractM5RecvK`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5GdhRecvCert

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec OracleRAMTransducer)
open _root_.ReductionDsl (Comp CostedReduction Env Expr PB Ty Var pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthAdversary AuthQuery BoundedAdv Bytes PreKeyMsg QueryBudget Setup
  SetupFits32 gdhPrimQueryBudget)
open _root_.SignalPqxdh.Costed (authCodec pqAuthSigAndDdhIface)
open _root_.SignalPqxdh.Security (authGdhQueryBudget authKindCounts authQueryKind)
open _root_.SignalPqxdh.Security.RAM (authGame authWireMin gdhWire)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (bindV emptyAuthStE emptySimE fgSimTy gs2Ty
  letV sampleSpkPair2C sendQTy)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (idealAuthSessionTy)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename compRename_queries embedEnv embedTy
  embedVal embedVal_projVal mapComp mapExpr projVal tlAuthSigDdh)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSiggdhEq
  (pqxdhAuth1KeyKind_gdhRecv_bounded)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  aNoneAtomicE authQueryAtomicTy authRecvQAtomicTy authRespAtomicTy authSendQAtomicTy dispatchAuthQ wk1)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1g2ShadowStTy
  a1gArm_corrupt a1gArm_genOPK a1gArm_initPrin a1gArm_registerKey a1gArm_revealDh a1gArm_roQuery
  a1gHaltGuard2E auxFgRoAvlE auxFgRootRoAvlE auxPutSessSliceE auxRawAvlE auxSessSliceE
  emptyFgAuthShadowAuxE fgAuxMkE sessAuxLegTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (a1gArm_genSPKH
  a1gArm_roRootQueryH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecv
  (a1g2RecvInitDsl a1g2RecvKindFinish a1g2RecvKindInit a1g2RecvKindProg a1g2RecvShadowStTy
   a1gRecvLiftA1gArm fgExtractM5RecvK fgInitRecv2Dsl liftA1gArmRen m5RecvExtraTy sampleRoleRecv2C)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvH
  (a1g2RecvKindHandleH a1g2RecvKindProgH a1gRecvArm_recvH a1gRecvArm_sendH fgM5RecvSendShadowCH
   fgM5RecvSendShadowLegCH fgM5RecvShadowBH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvHChalBounds
  (a1g2RecvKindProgH_ddhBounded a1g2RecvKindProgH_sigBounded)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvHCost
  (a1g2RecvKindProgH_primBounded)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvHRefine
  (a1g2RecvKindProgH_elim)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bytes_len encode_nat_len_le)
open Computational.Proofs.WordRAM.Compile.Auto.AbsDomain (AbsVal)
open Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.RelAbsDomain (pullEnv wireEval_renameM)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim (GuardedQueriesWithin compQFit)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  wireEval)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5GdhRecv (a1g2RecvH_finish_nb a1g2RecvH_finish_pb
  a1g2RecvH_handle_nb a1g2RecvH_handle_pb a1g2RecvH_inRange a1g2RecvH_init_nb a1g2RecvH_init_pb
  a1g2RecvH_pqAuthMFOpB a1g2RecvH_totalCost_le_RAM a1g2RecvKindProgH_splitCert au_gdhRecv_fuels_okT
  authM5GdhRecvRedOf auth_gdhRecv_rawStats canonAuTGdhRecvNatRCG gdhRecvFuels gdhRecvSplitNums
  gdhRecvSplitNums_cOff gdhRecvSplitNums_cOn)
open Computational.Proofs.WordRAM.Compile.PqMFTightAuth (authPhaseB_clampPhase1 compNB_clampPhase1)
open Computational.Proofs.WordRAM.Compile.PqMFTightLink (TightCert1)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (pbSer_t)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhReach2
  (A1gLiftArms FgCapPat SigDdhDomPlus a1g2Dispatch_dom a1g2Dispatch_gdh58 a1g2Dispatch_hon
   a1g2Dispatch_short a1gHaltGuard2E_ok a1g_handle_guardedQ_of_lift absEnvSat_singleton
   auxPutSessSliceE_cancel auxPutSessSlice_ok auxSessSlice_ok certSD_dom1Q certSD_dom2 certSD_hon2
   certSD_short checkWp1Q compOkAt_ite dispatchAuthQ_kind1_short envFitsW_cons envFitsW_singleton
   fgA1gStH_leShift fgA1gStH_le_W fgA1gStH_nNext_noM fgA1gStH_noM fgA1gStShpH fgA1gStShpW
   fgA1gStW_leShift fgA1gStW_nNext_noM fgAuxShpW fgAux_to_nNext fgCapPatTag fgCapPatVal fgCapsOk_of_patEq
   fgCtx fgN0 fgN0_ge_2p32 fgN0_step fgOffCap fgOnCap fgParams2Shp fgRespOnMax fgSessAuxShp
   fgSimShpH fgSimShpW fgTagsSmall_of_pat fg_q_fits mkGdhClosed sat_a1gStW_to_fits sat_noM_mono
   sat_noM_step sat_of_le valFitsW_of_sat_rshp wl_ite wl_letC wl_ret)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WBase (authM5_gdh_adv_eq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WInterface (AuthM5GdhRecvCert authM5_res1_of_raw)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfCore (pos64)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigV2Reach
  (AqTy ArTy AtExpr EfW EwF HonestSigDdhAnsR SatR SdComp SdDomOk SdF SdHonA SdHonOk SdI SdOpX
   SdPQE SdQEnv SdReS SdShOk SdShReS SdShTr SdT SdTrA SigDdhDomQ VfW compOkAt_of_checkWp1F
   compReq_reSamp_canonAuTrunc_le compTagsAllB compTagsAllB_compRename compTagsAllB_mono
   gdh58InRangeB isVarSigDdhTagB pb32_valFitsW pqSigDdhHooksDom pqSigDdhHooksDom_sound_plus
   pqSigDdhHooksHonest pqSigDdhHooksHonest_sound pqSigDdhHooksShort pqSigDdhRawSiteDPlus
   pqSigDdhShortReSampAns pqSigDdhShortTruncAns pqSigDdhTruncAns pqSigDdhZeroSiteD
   queries_zero_of_noQ sameNats toAbsVal_mono_M)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT (authPqMFRedsT canonAuTruncC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Desc (natFieldBits_two_pow_22_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeArms
  (CompOkAt b1568 b32 bC checkHon2 checkShort checkWp1 checkWp2 compLitsLeBI compOkAt_bind
   compOkAt_clampPhase1_pbPair32 compOkAt_compRename_eq compOkAt_mono compOkAt_ret drKeyShpW
   msgKeysShpH msgKeysShpW n0N nNext pullEnv_of_get recvSh3 recvShH recvShShortH recvShW
   respOffOutW respOffOutW_noDh_and_len respOnOutW respOnOutW_noDh_and_len sendShH sendShW sidShp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeComp (CompNatLitsOk compLoopCaps
  evalCompR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeDomain (LinB NatB RShp pqBaseAbs sat_pbDom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeExpr (RegimeCtx)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimePrim
  (authQueryRecvShpH_sat authQueryRecvShortKemShpH_sat authQuerySendShpH_sat auth_recvQ_ct_le
   auth_sendQ_len_le bMaxM encode_rdec_le_of_respFitR encode_rdec_le_of_respRecvOutH linOfM
   respBaseOutH_to_respFitR respRecvOutH respRecvShortKemOutH respRecvShortKemOutH_to_respFitR
   respSendOutH)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampPhase1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (canonAuthHeadlineFuels)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (pqCanonQKind)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (GdhInHonest UnboundedAuthSide
  gdhChalPreds)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth)

/-! ## §1. Transducer, Query-Poly Checker, & Shapes -/

private def authM5GdhRecvRed (S : Setup) (b : QueryBudget) (w n : ℕ) : OracleRAMTransducer :=
  if hw : 64 ≤ w then
    authM5GdhRecvRedOf S b hw n (gdhRecvFuels S b n)
  else
    (authPqMFRedsT S (fun b' _ n' => canonAuthHeadlineFuels S b' n') b w n).gdh

private theorem authM5GdhRecvRed_of_ge64 (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (n : ℕ) :
    authM5GdhRecvRed S b w n = authM5GdhRecvRedOf S b hw n (gdhRecvFuels S b n) := by
  simp only [authM5GdhRecvRed, hw, ↓reduceDIte]

private theorem compTagsAllB_a1gRecvLiftA1gArm (p : SdI.Tag → Bool)
    {qTy : SdT}
    (arm : SdComp [qTy, a1g2ShadowStTy, AqTy]
      (.prod ArTy a1g2ShadowStTy)) :
    compTagsAllB p (a1gRecvLiftA1gArm arm) = compTagsAllB p arm := by
  dsimp only [a1gRecvLiftA1gArm, compTagsAllB]; rw [compTagsAllB_compRename]; simp

private structure QPoly where
  c0 : ℕ
  cOn : ℕ
  cRo : ℕ
  cDh : ℕ
  cSess : ℕ

private def QPoly.zero : QPoly := ⟨0, 0, 0, 0, 0⟩
private def QPoly.one : QPoly := ⟨1, 0, 0, 0, 0⟩
private def QPoly.add (a b : QPoly) : QPoly :=
  ⟨a.c0 + b.c0, a.cOn + b.cOn, a.cRo + b.cRo, a.cDh + b.cDh, a.cSess + b.cSess⟩
private def QPoly.maxP (a b : QPoly) : QPoly :=
  ⟨max a.c0 b.c0, max a.cOn b.cOn, max a.cRo b.cRo, max a.cDh b.cDh, max a.cSess b.cSess⟩
private def QPoly.eval (S : Setup) (F : AuthKindFuels) (q : QPoly) : ℕ :=
  q.c0 + q.cOn * F.K_on + q.cRo * F.K_ro + q.cDh * min F.K_on S.N_dh + q.cSess * F.M_sess
private def QPoly.scalePat (p : FgCapPat) (q : QPoly) : Option QPoly :=
  if q.cOn = 0 ∧ q.cRo = 0 ∧ q.cDh = 0 ∧ q.cSess = 0 then
    match p with
    | .o1 => some ⟨0, q.c0, 0, 0, 0⟩
    | .r1 => some ⟨0, 0, q.c0, 0, 0⟩
    | .minOnNdh | .mDh => some ⟨0, 0, 0, q.c0, 0⟩
    | .minOnSend | .mSess => some ⟨0, 0, 0, 0, q.c0⟩
    | _ => if q.c0 = 0 then some QPoly.zero else none
  else none

private def dropCaps : ℕ → List FgCapPat → Option (List FgCapPat)
  | 0, ts => some ts
  | _ + 1, [] => none
  | n + 1, _ :: ts => dropCaps n ts

private theorem dropCaps_sound {S : Setup} {F : AuthKindFuels} :
    ∀ (xs : List ℕ) (ts rem : List FgCapPat) (tail : List ℕ),
      dropCaps xs.length ts = some rem → xs ++ tail = ts.map (fgCapPatVal S F) →
      tail = rem.map (fgCapPatVal S F)
  | [], ts, rem, tail, h, hT => by
      simp only [List.length_nil, dropCaps, Option.some.injEq] at h; subst h; exact hT
  | _ :: _, [], _, _, h, _ => by simp [dropCaps] at h
  | _ :: xs, _ :: ts, rem, tail, h, hT =>
      dropCaps_sound xs ts rem tail h (List.cons.inj hT).2

private def compQPoly :
    ∀ {Γ t}, List FgCapPat → Comp pqAtomicOps pqAuthSigAndDdhIface Γ t → Option (QPoly × List FgCapPat)
  | _, _, ts, .ret e | _, _, ts, .sample _ e => do
      let ts1 ← dropCaps (PqAuthRegimeExpr.exprLoopCaps e).length ts; some (QPoly.zero, ts1)
  | _, _, ts, .query _ e => do
      let ts1 ← dropCaps (PqAuthRegimeExpr.exprLoopCaps e).length ts; some (QPoly.one, ts1)
  | _, _, ts, .bind c k => do
      let (qc, ts1) ← compQPoly ts c; let (qk, ts2) ← compQPoly ts1 k; some (QPoly.add qc qk, ts2)
  | _, _, ts, .ite e c d | _, _, ts, .caseOpt e c d | _, _, ts, .caseSum e c d => do
      let ts0 ← dropCaps (PqAuthRegimeExpr.exprLoopCaps e).length ts
      let (qc, ts1) ← compQPoly ts0 c; let (qd, ts2) ← compQPoly ts1 d; some (QPoly.maxP qc qd, ts2)
  | _, _, [], .iter _ _ _ | _, _, [], .findM _ _ _ | _, _, [], .anyM _ _ _ | _, _, [], .mapM _ _ _
  | _, _, [], .consumeFirstM _ _ _ _ | _, _, [], .foldM _ _ _ _ => none
  | _, _, p :: ts', .iter _ e b | _, _, p :: ts', .findM _ e b | _, _, p :: ts', .anyM _ e b
  | _, _, p :: ts', .mapM _ e b => do
      let ts0 ← dropCaps (PqAuthRegimeExpr.exprLoopCaps e).length ts'
      let (qb, ts1) ← compQPoly ts0 b; let qs ← QPoly.scalePat p qb; some (qs, ts1)
  | _, _, p :: ts', .consumeFirstM _ l b mk => do
      let ts0 ← dropCaps (PqAuthRegimeExpr.exprLoopCaps l).length ts'
      let (qb, ts1) ← compQPoly ts0 b
      let ts2 ← dropCaps (PqAuthRegimeExpr.exprLoopCaps mk).length ts1
      let qs ← QPoly.scalePat p qb; some (qs, ts2)
  | _, _, p :: ts', .foldM _ l z b => do
      let ts0 ← dropCaps (PqAuthRegimeExpr.exprLoopCaps l).length ts'
      let ts1 ← dropCaps (PqAuthRegimeExpr.exprLoopCaps z).length ts0
      let (qb, ts2) ← compQPoly ts1 b; let qs ← QPoly.scalePat p qb; some (qs, ts2)

private def checkQPoly (c0 cOn cRo cDh cSess : ℕ) : Option (QPoly × List FgCapPat) → Bool
  | some (q, []) =>
      decide (q.c0 ≤ c0) && decide (q.cOn ≤ cOn) && decide (q.cRo ≤ cRo) &&
      decide (q.cDh ≤ cDh) && decide (q.cSess ≤ cSess)
  | _ => false

private theorem qPoly_scalePat_ok (S : Setup) (b : QueryBudget) (p : FgCapPat) (q qs : QPoly)
    (hs : QPoly.scalePat p q = some qs) :
    let F := SdF S b
    fgCapPatVal S F p * q.eval S F ≤ qs.eval S F := by
  by_cases hz : q.cOn = 0 ∧ q.cRo = 0 ∧ q.cDh = 0 ∧ q.cSess = 0
  · rcases hz with ⟨h1, h2, h3, h4⟩
    simp only [QPoly.scalePat, h1, h2, h3, h4, and_self, ↓reduceIte] at hs
    have hEv : q.eval S (AuthKindFuels.ofBudget S b) = q.c0 := by simp [QPoly.eval, h1, h2, h3, h4]
    dsimp only; rw [hEv]
    have hMdh := (AuthKindFuels.min_K_on_N_dh S b).symm
    have hSend : min (SdF S b).K_on S.N_send_tot ≤
        (SdF S b).M_sess := by
      have hK := AuthKindFuels.K_on_eq_M_on S b
      have hS : S.N_send_tot ≤ S.N_sess_tot := by unfold Setup.N_sess_tot; omega
      change min (SdF S b).K_on S.N_send_tot ≤
        min (SdF S b).M_on S.N_sess_tot
      dsimp only [SdF] at *; omega
    cases p with
    | o1 | r1 | minOnNdh | mSess =>
        cases hs; simp [QPoly.eval, fgCapPatVal, Nat.mul_comm]
    | mDh => cases hs; simp [QPoly.eval, fgCapPatVal, hMdh, Nat.mul_comm]
    | minOnSend =>
        cases hs; simpa [QPoly.eval, fgCapPatVal, Nat.mul_comm] using Nat.mul_le_mul_right q.c0 hSend
    | cK | mOff =>
        by_cases h0 : q.c0 = 0
        · simp only [h0, ↓reduceIte, Option.some.injEq] at hs; subst hs; simp [h0, QPoly.eval, QPoly.zero]
        · simp [h0] at hs
  · simp [QPoly.scalePat, hz] at hs

private theorem compQPoly_sound (S : Setup) (b : QueryBudget) :
    ∀ {Γ t} (c : SdComp Γ t) (ts rem : List FgCapPat) (q : QPoly),
      compQPoly ts c = some (q, rem) →
      ∀ tail, compLoopCaps SdI c ++ tail = ts.map (fgCapPatVal S (SdF S b)) →
      c.queries (fun _ => 1) (fun _ => 0) ≤ q.eval S (SdF S b) ∧
      tail = rem.map (fgCapPatVal S (SdF S b)) := by
  have hLe : ∀ x y : QPoly, x.c0 ≤ y.c0 → x.cOn ≤ y.cOn → x.cRo ≤ y.cRo → x.cDh ≤ y.cDh →
      x.cSess ≤ y.cSess → x.eval S (SdF S b) ≤ y.eval S (SdF S b) :=
    fun _ _ h0 h1 h2 h3 h4 => Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h0
      (Nat.mul_le_mul_right _ h1)) (Nat.mul_le_mul_right _ h2)) (Nat.mul_le_mul_right _ h3)) (Nat.mul_le_mul_right _ h4)
  intro Γ t c; induction c with
  | ret e | sample _ e =>
      intro ts rem q h tail hT; simp only [compQPoly, bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨ts1, h1, rfl, rfl⟩ := h; exact ⟨Nat.zero_le _, dropCaps_sound _ ts ts1 tail h1 hT⟩
  | query _ e =>
      intro ts rem q h tail hT; simp only [compQPoly, bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨ts1, h1, rfl, rfl⟩ := h; exact ⟨by simp [Comp.queries, QPoly.eval, QPoly.one], dropCaps_sound _ ts ts1 tail h1 hT⟩
  | bind c k ihc ihk =>
      intro ts rem q h tail hT; simp only [compQPoly, bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨qc, ts1⟩, h1, ⟨qk, ts2⟩, h2, rfl, rfl⟩ := h; dsimp only [compLoopCaps] at hT; rw [List.append_assoc] at hT
      obtain ⟨hc, hts1⟩ := ihc ts ts1 qc h1 _ hT; obtain ⟨hk, hts2⟩ := ihk ts1 ts2 qk h2 _ hts1
      dsimp only [QPoly.eval] at hc hk
      exact ⟨by dsimp only [Comp.queries, QPoly.eval, QPoly.add]; rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]; omega, hts2⟩
  | ite e c d ihc ihd | caseOpt e c d ihc ihd | caseSum e c d ihc ihd =>
      intro ts rem q h tail hT; simp only [compQPoly, bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨ts0, h0, ⟨qc, ts1⟩, h1, ⟨qd, ts2⟩, h2, rfl, rfl⟩ := h; dsimp only [compLoopCaps] at hT; rw [List.append_assoc, List.append_assoc] at hT
      obtain ⟨hc, hts1⟩ := ihc ts0 ts1 qc h1 _ (dropCaps_sound _ ts ts0 _ h0 hT); obtain ⟨hd, hts2⟩ := ihd ts1 ts2 qd h2 _ hts1
      exact ⟨max_le (hc.trans (hLe _ _ (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)))
        (hd.trans (hLe _ _ (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _))), hts2⟩
  | iter n e bd ih | findM n e bd ih | anyM n e bd ih | mapM n e bd ih =>
      rintro (_ | ⟨p, ts'⟩) rem q h tail hT; · simp [compQPoly] at h
      simp only [compQPoly, bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨ts0, h0, ⟨qb, ts1⟩, h1, qs, h2, rfl, rfl⟩ := h
      simp only [compLoopCaps, List.cons_append, List.map_cons, List.cons.injEq, List.append_assoc] at hT
      obtain ⟨hb, hrem⟩ := ih ts0 ts1 qb h1 tail (dropCaps_sound _ ts' ts0 _ h0 hT.2)
      exact ⟨by dsimp only [Comp.queries]; rw [hT.1]; exact (Nat.mul_le_mul_left _ hb).trans (qPoly_scalePat_ok S b p qb qs h2), hrem⟩
  | consumeFirstM n l bd mk ih =>
      rintro (_ | ⟨p, ts'⟩) rem q h tail hT; · simp [compQPoly] at h
      simp only [compQPoly, bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨ts0, h0, ⟨qb, ts1⟩, h1, ts2, h2, qs, h3, rfl, rfl⟩ := h
      simp only [compLoopCaps, List.cons_append, List.map_cons, List.cons.injEq, List.append_assoc] at hT
      obtain ⟨hb, hts1⟩ := ih ts0 ts1 qb h1 _ (dropCaps_sound _ ts' ts0 _ h0 hT.2)
      exact ⟨by dsimp only [Comp.queries]; rw [hT.1]; exact (Nat.mul_le_mul_left _ hb).trans (qPoly_scalePat_ok S b p qb qs h3),
        dropCaps_sound _ ts1 ts2 tail h2 hts1⟩
  | foldM n l z bd ih =>
      rintro (_ | ⟨p, ts'⟩) rem q h tail hT; · simp [compQPoly] at h
      simp only [compQPoly, bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨ts0, h0, ts1, h1, ⟨qb, ts2⟩, h2, qs, h3, rfl, rfl⟩ := h
      simp only [compLoopCaps, List.cons_append, List.map_cons, List.cons.injEq, List.append_assoc] at hT
      obtain ⟨hb, hrem⟩ := ih ts1 ts2 qb h2 tail (dropCaps_sound _ ts0 ts1 _ h1 (dropCaps_sound _ ts' ts0 _ h0 hT.2))
      exact ⟨by dsimp only [Comp.queries]; rw [hT.1]; exact (Nat.mul_le_mul_left _ hb).trans (qPoly_scalePat_ok S b p qb qs h3), hrem⟩

private theorem queries_unit_of_checkQPoly {S : Setup} {b : QueryBudget} {Γ t}
    {c : SdComp Γ t} {ts : List FgCapPat} {c0 cOn cRo cDh cSess : ℕ}
    (hCaps : compLoopCaps SdI c = ts.map (fgCapPatVal S (SdF S b)))
    (hChk : checkQPoly c0 cOn cRo cDh cSess (compQPoly ts c) = true) :
    let F := SdF S b
    c.queries (fun _ => 1) (fun _ => 0) ≤
      c0 + cOn * F.K_on + cRo * F.K_ro + cDh * min F.K_on S.N_dh + cSess * F.M_sess := by
  rcases he : compQPoly ts c with _ | ⟨q, _ | _⟩
  · simp [checkQPoly, he] at hChk
  · simp only [checkQPoly, he, Bool.and_eq_true, decide_eq_true_eq] at hChk
    have hS := (compQPoly_sound S b c ts [] q he [] (by simpa using hCaps)).1
    dsimp only [QPoly.eval] at hS
    exact hS.trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hChk.1.1.1.1
      (Nat.mul_le_mul_right _ hChk.1.1.1.2)) (Nat.mul_le_mul_right _ hChk.1.1.2))
      (Nat.mul_le_mul_right _ hChk.1.2)) (Nat.mul_le_mul_right _ hChk.2))
  · simp [checkQPoly, he] at hChk

private abbrev m5IasShpW : RShp (embedTy idealAuthSessionTy) :=
  (sidShp, (bC 14563, (b32, (b32, ((.any, b32), (b32, (b1568, (b1568, (b32, ((.any, bC 1080000),
    (bC 1080000, (bC 1080000, (bC 1080000, (bMaxM, (drKeyShpW,
      (b32, (b32, (b32, (b32, msgKeysShpW)))))))))))))))))))

private abbrev m5IasShpH : RShp (embedTy idealAuthSessionTy) :=
  (sidShp, (b32, (b32, (b32, ((.any, b32), (b32, (b1568, (b1568, (b32, ((.any, b32),
    (bC 8192, (bC 8684, (⟨24, 1⟩, (linOfM, (drKeyShpW,
      (b32, (b32, (b32, (b32, msgKeysShpH)))))))))))))))))))

private abbrev m5ExtraShpW (nL : NatB) : RShp (embedTy m5RecvExtraTy) := ((nL, m5IasShpW), (nL, (n0N, b32)))
private abbrev m5ExtraShpH (nL : NatB) : RShp (embedTy m5RecvExtraTy) := ((nL, m5IasShpH), (nL, (n0N, b32)))
private abbrev fgA1gRecvStShpW (nL : NatB) : RShp a1g2RecvShadowStTy := (fgA1gStShpW nL, m5ExtraShpW nL)
private abbrev fgA1gRecvStShpH (nL : NatB) : RShp a1g2RecvShadowStTy := (fgA1gStShpH nL, m5ExtraShpH nL)

private theorem a1gRecvSt_sameNats :
    sameNats a1g2RecvShadowStTy (fgA1gRecvStShpH n0N) (fgA1gRecvStShpW n0N) = true := by kernel_rfl
private theorem m5ExtraW_capsOk : RShp.capsOk (embedTy m5RecvExtraTy) (m5ExtraShpW n0N) = true := by kernel_rfl
private theorem m5ExtraW_nNext_noM : RShp.noM (embedTy m5RecvExtraTy) (m5ExtraShpW nNext) = true := by kernel_rfl
private theorem m5ExtraW_leShift : RShp.leShift 1560 (embedTy m5RecvExtraTy) (m5ExtraShpW nNext) (m5ExtraShpW n0N) = true := by kernel_rfl
private theorem m5ExtraH_leShift : RShp.leShift 1560 (embedTy m5RecvExtraTy) (m5ExtraShpH nNext) (m5ExtraShpH n0N) = true := by kernel_rfl
private theorem m5ExtraH_capsOk : RShp.capsOk (embedTy m5RecvExtraTy) (m5ExtraShpH n0N) = true := by kernel_rfl

private theorem m5Extra_to_nNext_W {w M N0 : ℕ} {e : (embedTy m5RecvExtraTy).denote}
    (h : SatR w M N0 (m5ExtraShpW n0N) e) :
    SatR w M N0 (m5ExtraShpW nNext) e := sat_of_le (by kernel_rfl) h

private theorem m5Extra_to_nNext_H {w M N0 : ℕ} {e : (embedTy m5RecvExtraTy).denote}
    (h : SatR w M N0 (m5ExtraShpH n0N) e) :
    SatR w M N0 (m5ExtraShpH nNext) e := sat_of_le (by kernel_rfl) h

private theorem sat_a1gRecvStW_to_fits {w M N0 : ℕ} {F : AuthKindFuels} (hc : RegimeCtx w M N0 F)
    {s : a1g2RecvShadowStTy.denote}
    (h : SatR w M N0 (fgA1gRecvStShpW n0N) s) :
    VfW w a1g2RecvShadowStTy s :=
  ⟨sat_a1gStW_to_fits hc h.1, valFitsW_of_sat_rshp hc m5ExtraW_capsOk h.2⟩

private theorem m5ExtraH_step {w M k : ℕ} {b : QueryBudget} {e : (embedTy m5RecvExtraTy).denote}
    (h : SatR w M (fgN0 b k) (m5ExtraShpH nNext) e) :
    AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal M 0 (fgN0 b (k + 1)) _ (m5ExtraShpH n0N)) e :=
  AbsVal.sat_mono pqBaseAbs w _ _ _ e (RShp.toAbsVal_mono_N0 (fgN0_step b k) _ _)
    (AbsVal.sat_mono pqBaseAbs w _ _ _ e (RShp.toAbsVal_leShift (k := 1560) _ _ _ m5ExtraH_leShift) h)

/-! ## §2. `a1g2RecvKindInit` Certs & `a1gRecvLiftA1gArm` Lift Combinator -/

private theorem a1g2RecvKindInit_noQ (S : Setup) (b : QueryBudget) :
    compTagsAllB (fun _ => false) (a1g2RecvKindInit S b) = true := by
  unfold a1g2RecvKindInit a1g2RecvInitDsl fgInitRecv2Dsl sampleRoleRecv2C
    sampleSpkPair2C
  simp only [bindV]
  repeat' split
  all_goals as_aux_lemma => krfl

private theorem a1g2RecvKindInit_caps (S : Setup) (b : QueryBudget) :
    compLoopCaps SdI (a1g2RecvKindInit S b) = [] := by
  unfold a1g2RecvKindInit a1g2RecvInitDsl fgInitRecv2Dsl sampleRoleRecv2C
    sampleSpkPair2C
  simp only [bindV]
  repeat' split
  all_goals as_aux_lemma => krfl

private theorem a1g2RecvKindInit_dom_cert (S : Setup) (b : QueryBudget) :
    checkWp1 ((), fgA1gRecvStShpW n0N) 15000000 0 0 0
      (evalCompR SdI pqSigDdhHooksDom false []
        (.cons (b32, b32) .nil) (a1g2RecvKindInit S b)) = true := by
  unfold a1g2RecvKindInit a1g2RecvInitDsl fgInitRecv2Dsl sampleRoleRecv2C
    sampleSpkPair2C
  simp only [bindV]
  repeat' split
  all_goals as_aux_lemma => krfl

private theorem a1g2RecvKindInit_hon_cert (S : Setup) (b : QueryBudget) :
    checkWp1 ((), fgA1gRecvStShpH n0N) 15000000 0 0 0
      (evalCompR SdI pqSigDdhHooksHonest false []
        (.cons (b32, b32) .nil) (a1g2RecvKindInit S b)) = true := by
  unfold a1g2RecvKindInit a1g2RecvInitDsl fgInitRecv2Dsl sampleRoleRecv2C
    sampleSpkPair2C
  simp only [bindV]
  repeat' split
  all_goals as_aux_lemma => krfl

private theorem a1g2RecvKindInit_lits {S : Setup} {b : QueryBudget} {N0 : ℕ}
    (hS : SetupFits32 S) (hN : 2 ^ 32 ≤ N0) :
    CompNatLitsOk SdI N0 (PqAuthRegimePrim.AuthAtomicSmpOk N0)
      (a1g2RecvKindInit S b) := by
  have h1 : S.N_id ≤ N0 := hS.1.trans hN
  have h2 : S.N_recv ≤ N0 := hS.2.1.trans hN
  have h3 : min b.q_total (min S.N_spk_tot S.N_recv) ≤ N0 :=
    (Nat.min_le_right _ _).trans ((Nat.min_le_right _ _).trans h2)
  have h0 : 0 ≤ N0 := Nat.zero_le _
  have hAux : ∀ {Γ}, PqAuthRegimeExpr.ExprNatLitsOk N0
      (@emptyFgAuthShadowAuxE Γ) :=
    fun {Γ} => PqAuthRegimeArms.compNatLitsOk_of_leBI SdI rfl hN
      (.ret (@emptyFgAuthShadowAuxE Γ))
      (by kernel_rfl)
  unfold a1g2RecvKindInit a1g2RecvInitDsl fgInitRecv2Dsl sampleRoleRecv2C
    sampleSpkPair2C
  repeat' split_ifs
  all_goals
    simp only [CompNatLitsOk, PqAuthRegimeExpr.ExprNatLitsOk,
      bindV,
      emptySimE,
      emptyAuthStE,
      liftGdhComp, mapComp, mapExpr,
      Comp.sampleIndexC, Comp.sampleBoolC]
    repeat' first | exact True.intro | constructor | exact h0 | exact h1 | exact h2 | exact h3

private theorem a1g2RecvInit_noVar (S : Setup) (b : QueryBudget) :
    compTagsAllB (fun g => !isVarSigDdhTagB g) (clampPhase1 (a1g2RecvKindInit S b)) = true := by
  change compTagsAllB (fun g => !isVarSigDdhTagB g)
    (.bind (.ret (PqCanonClampIn.clampFixedE (.prod (PB 32) (PB 32)) (.var .zero)))
      (compRename PqCanonClampIn.renClamp1 (a1g2RecvKindInit S b))) = true
  dsimp only [compTagsAllB]; rw [compTagsAllB_compRename]
  exact compTagsAllB_mono (fun _ h => by cases h) _ (a1g2RecvKindInit_noQ S b)

private theorem a1g2RecvKindInit_gen {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n)
    {H : PqAuthRegimeComp.RIfHooks SdI} {A : AnsPred SdI}
    {Q : ∀ g : SdI.Tag, (SdI.dom g).denote → Prop}
    {W : SiteD pqAtomicOps SdI}
    (hWf : W.f = SdOpX w)
    (hH : PqAuthRegimeComp.RIfHooksSound SdI H w 0 (fgN0 b 0)
      (SdF S b) A Q W (PqAuthRegimePrim.AuthAtomicSmpOk (fgN0 b 0)))
    (stS : RShp a1g2RecvShadowStTy)
    (hCert : checkWp1 ((), stS) 15000000 0 0 0
      (evalCompR SdI H false [] (.cons (b32, b32) .nil)
        (a1g2RecvKindInit S b)) = true)
    {uv : Bytes × Bytes} (h1 : uv.1.length ≤ 2 ^ 20) (h2 : uv.2.length ≤ 2 ^ 20) :
    CompOkAt SdI w A Q W (clampPhase1 (a1g2RecvKindInit S b)) (.cons uv .nil)
      (fun v => SatR w 0 (fgN0 b 0) stS v.2) 100000000 := by
  have hc := fgCtx hs (M := 0) (Nat.zero_le _) (Nat.zero_le _)
  have hN := fgN0_ge_2p32 b 0
  refine compOkAt_mono (compOkAt_clampPhase1_pbPair32 (cap := 15000000) hs.1.1 hs.1.2 hWf
    (a1g2RecvKindInit S b) uv h1 h2 ?_) (fun _ h => h) (by omega)
  let uv' : Bytes × Bytes := (uv.1.take 32, uv.2.take 32)
  have hU : uv'.1.length ≤ 32 := by rw [List.length_take]; exact Nat.min_le_left _ _
  have hV : uv'.2.length ≤ 32 := by rw [List.length_take]; exact Nat.min_le_left _ _
  exact compOkAt_of_checkWp1F hWf hc hH hCert (by rw [a1g2RecvKindInit_caps]; trivial) trivial
    (a1g2RecvKindInit_lits hs.2.2.2.1 hN) _
    (envFitsW_singleton ⟨pb32_valFitsW hs.1.1 (by omega), pb32_valFitsW hs.1.1 (by omega)⟩)
    (absEnvSat_singleton ⟨sat_pbDom hU, sat_pbDom hV⟩) (fun _ hy => hy.2) (by omega)

/-- Polymorphic `CompOkAt` lift across `a1gRecvLiftA1gArm`. -/
private theorem compOkAt_a1gRecvLiftA1gArm {w : ℕ}
    {A : AnsPred SdI}
    {Q : ∀ g : SdI.Tag, (SdI.dom g).denote → Prop}
    {W : SiteD pqAtomicOps SdI}
    {qTy : SdT}
    (arm : SdComp [qTy, a1g2ShadowStTy, AqTy]
      (.prod ArTy a1g2ShadowStTy))
    {qv : qTy.denote} {s : a1g2ShadowStTy.denote} {e : (embedTy m5RecvExtraTy).denote}
    {q : AqTy.denote}
    (hEnv : EfW w (.cons qv (.cons (t := a1g2RecvShadowStTy) (s, e) (.cons q .nil))))
    {P : (ArTy.denote × a1g2ShadowStTy.denote) → Prop} {cap : ℕ}
    (hArm : CompOkAt SdI w A Q W arm (.cons qv (.cons s (.cons q .nil))) P cap) :
    CompOkAt SdI w A Q W (a1gRecvLiftA1gArm arm)
      (.cons qv (.cons (t := a1g2RecvShadowStTy) (s, e) (.cons q .nil)))
      (fun o => P (o.1, o.2.1) ∧ o.2.2 = e) cap := by
  have hPull : pullEnv
      (.cons s (.cons qv (.cons (t := a1g2RecvShadowStTy) (s, e) (.cons q .nil))))
      (fun {_} => liftA1gArmRen) = .cons qv (.cons s (.cons q .nil)) :=
    pullEnv_of_get _ _ _ fun _ v => by
      cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v
  unfold a1gRecvLiftA1gArm
  exact compOkAt_mono (compOkAt_bind hEnv
    (compOkAt_ret (cap := 0) (P := fun v => v = s) trivial rfl (by rfl)) fun s' hs'F hEq => by
      subst hEq
      exact compOkAt_bind (envFitsW_cons hs'F hEnv) (compOkAt_compRename_eq liftA1gArmRen hPull hArm)
        fun _ _ ho => compOkAt_ret (cap := 0) ⟨trivial, trivial, trivial⟩ ⟨ho, rfl⟩ (by rfl))
    (fun _ h => h) (by omega)

/-! ## §3. Reflective Certs & Unified Wrapper for `a1gRecvArm_{sendH,recvH}` & `a1g2RecvKindFinish` -/

private abbrev patM5RecvSend : List FgCapPat :=
  [.o1, .o1, .minOnNdh, .minOnNdh, .o1, .minOnNdh, .o1, .minOnNdh, .o1, .minOnNdh, .minOnNdh,
   .o1, .o1, .mDh, .minOnNdh, .mDh, .minOnNdh, .o1, .r1, .r1]

private abbrev patM5Recv (opk : Bool) : List FgCapPat :=
  if opk then [.o1, .minOnNdh, .o1, .o1, .o1, .o1, .o1, .minOnSend, .r1, .r1, .minOnNdh, .o1, .minOnNdh, .o1]
  else [.o1, .minOnNdh, .o1, .o1, .o1, .o1, .minOnSend, .r1, .r1, .minOnNdh, .minOnNdh]

private abbrev patExtractM5RecvK : List FgCapPat :=
  [.o1, .mOff, .mOff, .mDh, .mDh, .mDh, .o1, .o1, .mSess, .minOnNdh]

private abbrev m5ArgTy (qTy : Ty pqAtomicSig) : Ty pqAtomicSig :=
  .prod (embedTy fgSimTy)
    (.prod (embedTy sessAuxLegTy)
      (.prod (embedTy m5RecvExtraTy) qTy))

section PqEvalDirect
open _root_.SignalPqxdh.LegacyCosted (PSamp PTag pqGapDhIface pqSig pqxdhOps)
open Computational.Proofs.WordRAM.Compile.Auto.AbsDomain (BoolAbs)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeDomain (FuelTag REnv WorkP pqOpEval)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeExpr (evalExprR exprLoopCaps popTag)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeArms (exprLitsLeB)

private def exprLoopCapsPq : ∀ {Γ t}, Expr pqxdhOps Γ t → List ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => []
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .op _ a
  | _, _, .len a | _, _, .tconst a => exprLoopCapsPq a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b =>
      exprLoopCapsPq a ++ exprLoopCapsPq b
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b =>
      exprLoopCapsPq c ++ exprLoopCapsPq a ++ exprLoopCapsPq b
  | _, _, .appendL K a b | _, _, .findB K a b | _, _, .anyB K a b | _, _, .mapB K a b =>
      K :: (exprLoopCapsPq a ++ exprLoopCapsPq b)
  | _, _, .foldrB K l z f => K :: (exprLoopCapsPq l ++ exprLoopCapsPq z ++ exprLoopCapsPq f)

private theorem exprLoopCaps_mapOpExpr {Γ} : (o : pqxdhOps.Op) →
    (e' : Expr pqAtomicOps Γ (embedTy (pqxdhOps.dom o))) →
    exprLoopCaps (Computational.Proofs.SignalPqxdh.AtomicLift.mapOpExpr o e') = exprLoopCaps e'
  | .inl (.lit _ _), _ | .inl (.cat _ _), _ | .inl (.cons _ _), _ | .inl (.widen _ _), _
  | .inl (.takeK _ _), _ | .inl (.take _), _ | .inl (.drop _), _ | .inl (.len _), _
  | .inl (.eq _ _), _ | .inl .varint, _ | .inr (.lit _), _ | .inr .ofNat, _
  | .inr .toNat, _ | .inr .eq, _ => rfl

private theorem exprLoopCaps_mapExpr : ∀ {Γ t} (e : Expr pqxdhOps Γ t),
    exprLoopCaps (mapExpr e) = exprLoopCapsPq e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a =>
      exprLoopCaps_mapExpr a
  | _, _, .op o a => (exprLoopCaps_mapOpExpr o (mapExpr a)).trans (exprLoopCaps_mapExpr a)
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b => by
      simp only [mapExpr, exprLoopCaps, exprLoopCapsPq, exprLoopCaps_mapExpr a, exprLoopCaps_mapExpr b]
  | _, _, .appendL _ a b | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b => by
      simp only [mapExpr, exprLoopCaps, exprLoopCapsPq, exprLoopCaps_mapExpr a, exprLoopCaps_mapExpr b]
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b
  | _, _, .foldrB _ c a b => by
      simp only [mapExpr, exprLoopCaps, exprLoopCapsPq, exprLoopCaps_mapExpr c,
        exprLoopCaps_mapExpr a, exprLoopCaps_mapExpr b]

private def compLoopCapsGdh : ∀ {Γ t}, Comp pqxdhOps pqGapDhIface Γ t → List ℕ
  | _, _, .ret e | _, _, .query _ e => exprLoopCapsPq e
  | _, _, .sample _ _ => []
  | _, _, .bind c k => compLoopCapsGdh c ++ compLoopCapsGdh k
  | _, _, .ite e c d | _, _, .caseOpt e c d | _, _, .caseSum e c d =>
      exprLoopCapsPq e ++ compLoopCapsGdh c ++ compLoopCapsGdh d
  | _, _, .iter K e bd | _, _, .findM K e bd | _, _, .anyM K e bd | _, _, .mapM K e bd =>
      K :: (exprLoopCapsPq e ++ compLoopCapsGdh bd)
  | _, _, .consumeFirstM K l p mk => K :: (exprLoopCapsPq l ++ compLoopCapsGdh p ++ exprLoopCapsPq mk)
  | _, _, .foldM K l z f => K :: (exprLoopCapsPq l ++ exprLoopCapsPq z ++ compLoopCapsGdh f)

private theorem compLoopCaps_mapGdh : ∀ {Γ t} (c : Comp pqxdhOps pqGapDhIface Γ t),
    compLoopCaps SdI (mapComp tlAuthSigDdh (liftGdhComp c)) = compLoopCapsGdh c
  | _, _, .ret e => exprLoopCaps_mapExpr e
  | _, _, .sample s _ => by cases s <;> rfl
  | _, _, .query g e => by
      rcases g with t | ⟨⟩
      · cases t <;> exact exprLoopCaps_mapExpr e
      · exact exprLoopCaps_mapExpr e
  | _, _, .bind c k => by
      simp only [liftGdhComp, mapComp, compLoopCaps, compLoopCapsGdh,
        compLoopCaps_mapGdh c, compLoopCaps_mapGdh k]
  | _, _, .ite e c d | _, _, .caseOpt e c d | _, _, .caseSum e c d => by
      simp only [liftGdhComp, mapComp, compLoopCaps, compLoopCapsGdh,
        exprLoopCaps_mapExpr e, compLoopCaps_mapGdh c, compLoopCaps_mapGdh d]
  | _, _, .iter _ e bd | _, _, .findM _ e bd | _, _, .anyM _ e bd | _, _, .mapM _ e bd => by
      simp only [liftGdhComp, mapComp, compLoopCaps, compLoopCapsGdh,
        exprLoopCaps_mapExpr e, compLoopCaps_mapGdh bd]
  | _, _, .consumeFirstM _ l p mk => by
      simp only [liftGdhComp, mapComp, compLoopCaps, compLoopCapsGdh,
        exprLoopCaps_mapExpr l, compLoopCaps_mapGdh p, exprLoopCaps_mapExpr mk]
  | _, _, .foldM _ l z f => by
      simp only [liftGdhComp, mapComp, compLoopCaps, compLoopCapsGdh,
        exprLoopCaps_mapExpr l, exprLoopCaps_mapExpr z, compLoopCaps_mapGdh f]

private def exprLitsLeBPq (B : ℕ) : ∀ {Γ t}, Expr pqxdhOps Γ t → Bool
  | _, _, .nat n => decide (n ≤ B)
  | _, _, .mulK k a => decide (k ≤ 1024) && exprLitsLeBPq B a
  | _, _, .divK k a | _, _, .modK k a => decide (k ≤ B) && exprLitsLeBPq B a
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil => true
  | _, _, .not a | _, _, .some a | _, _, .inl a | _, _, .inr a | _, _, .fst a | _, _, .snd a
  | _, _, .len a | _, _, .op _ a | _, _, .tconst a => exprLitsLeBPq B a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b
  | _, _, .appendL _ a b | _, _, .findB _ a b | _, _, .anyB _ a b
  | _, _, .mapB _ a b => exprLitsLeBPq B a && exprLitsLeBPq B b
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b
  | _, _, .foldrB _ c a b => exprLitsLeBPq B c && exprLitsLeBPq B a && exprLitsLeBPq B b

private theorem exprLitsLeB_mapOpExpr (B : ℕ) {Γ} : (o : pqxdhOps.Op) →
    (e' : Expr pqAtomicOps Γ (embedTy (pqxdhOps.dom o))) →
    exprLitsLeB B (Computational.Proofs.SignalPqxdh.AtomicLift.mapOpExpr o e') = exprLitsLeB B e'
  | .inl (.lit _ _), _ | .inl (.cat _ _), _ | .inl (.cons _ _), _ | .inl (.widen _ _), _
  | .inl (.takeK _ _), _ | .inl (.take _), _ | .inl (.drop _), _ | .inl (.len _), _
  | .inl (.eq _ _), _ | .inl .varint, _ | .inr (.lit _), _ | .inr .ofNat, _
  | .inr .toNat, _ | .inr .eq, _ => rfl

private theorem exprLitsLeB_mapExpr (B : ℕ) : ∀ {Γ t} (e : Expr pqxdhOps Γ t),
    exprLitsLeB B (mapExpr e) = exprLitsLeBPq B e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .not a | _, _, .some a | _, _, .inl a | _, _, .inr a | _, _, .fst a | _, _, .snd a
  | _, _, .len a | _, _, .tconst a => exprLitsLeB_mapExpr B a
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a => by
      simp only [mapExpr, exprLitsLeB, exprLitsLeBPq, exprLitsLeB_mapExpr B a]
  | _, _, .op o a => (exprLitsLeB_mapOpExpr B o (mapExpr a)).trans (exprLitsLeB_mapExpr B a)
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b
  | _, _, .appendL _ a b | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b => by
      simp only [mapExpr, exprLitsLeB, exprLitsLeBPq, exprLitsLeB_mapExpr B a, exprLitsLeB_mapExpr B b]
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b
  | _, _, .foldrB _ c a b => by
      simp only [mapExpr, exprLitsLeB, exprLitsLeBPq, exprLitsLeB_mapExpr B c,
        exprLitsLeB_mapExpr B a, exprLitsLeB_mapExpr B b]

private def compLitsLeBGdh (B : ℕ) : ∀ {Γ t}, Comp pqxdhOps pqGapDhIface Γ t → Bool
  | _, _, .ret e | _, _, .query _ e => exprLitsLeBPq B e
  | _, _, .sample s _ => match s with | .index n => decide (n ≤ B) | _ => true
  | _, _, .bind c k => compLitsLeBGdh B c && compLitsLeBGdh B k
  | _, _, .ite e c d | _, _, .caseOpt e c d | _, _, .caseSum e c d =>
      exprLitsLeBPq B e && compLitsLeBGdh B c && compLitsLeBGdh B d
  | _, _, .iter _ e bd | _, _, .findM _ e bd | _, _, .anyM _ e bd | _, _, .mapM _ e bd =>
      exprLitsLeBPq B e && compLitsLeBGdh B bd
  | _, _, .consumeFirstM _ l p mk => exprLitsLeBPq B l && compLitsLeBGdh B p && exprLitsLeBPq B mk
  | _, _, .foldM _ l z f => exprLitsLeBPq B l && exprLitsLeBPq B z && compLitsLeBGdh B f

private theorem compLitsLeBI_mapGdh (B : ℕ) : ∀ {Γ t} (c : Comp pqxdhOps pqGapDhIface Γ t),
    compLitsLeBI SdI rfl B (mapComp tlAuthSigDdh (liftGdhComp c)) = compLitsLeBGdh B c
  | _, _, .ret e => exprLitsLeB_mapExpr B e
  | _, _, .sample s _ => by cases s with | index n => exact Bool.and_true (decide (n ≤ B)) | _ => rfl
  | _, _, .query g e => by
      rcases g with t | ⟨⟩
      · cases t <;> exact exprLitsLeB_mapExpr B e
      · exact exprLitsLeB_mapExpr B e
  | _, _, .bind c k => by
      simp only [liftGdhComp, mapComp, compLitsLeBI, compLitsLeBGdh,
        compLitsLeBI_mapGdh B c, compLitsLeBI_mapGdh B k]
  | _, _, .ite e c d | _, _, .caseOpt e c d | _, _, .caseSum e c d => by
      simp only [liftGdhComp, mapComp, compLitsLeBI, compLitsLeBGdh,
        exprLitsLeB_mapExpr B e, compLitsLeBI_mapGdh B c, compLitsLeBI_mapGdh B d]
  | _, _, .iter _ e bd | _, _, .findM _ e bd | _, _, .anyM _ e bd | _, _, .mapM _ e bd => by
      simp only [liftGdhComp, mapComp, compLitsLeBI, compLitsLeBGdh,
        exprLitsLeB_mapExpr B e, compLitsLeBI_mapGdh B bd]
  | _, _, .consumeFirstM _ l p mk => by
      simp only [liftGdhComp, mapComp, compLitsLeBI, compLitsLeBGdh,
        exprLitsLeB_mapExpr B l, compLitsLeBI_mapGdh B p, exprLitsLeB_mapExpr B mk]
  | _, _, .foldM _ l z f => by
      simp only [liftGdhComp, mapComp, compLitsLeBI, compLitsLeBGdh,
        exprLitsLeB_mapExpr B l, exprLitsLeB_mapExpr B z, compLitsLeBI_mapGdh B f]

private def compQPolyGdh :
    ∀ {Γ t}, List FgCapPat → Comp pqxdhOps pqGapDhIface Γ t → Option (QPoly × List FgCapPat)
  | _, _, ts, .ret e => do let ts1 ← dropCaps (exprLoopCapsPq e).length ts; some (QPoly.zero, ts1)
  | _, _, ts, .sample _ _ => some (QPoly.zero, ts)
  | _, _, ts, .query _ e => do let ts1 ← dropCaps (exprLoopCapsPq e).length ts; some (QPoly.one, ts1)
  | _, _, ts, .bind c k => do
      let (qc, ts1) ← compQPolyGdh ts c; let (qk, ts2) ← compQPolyGdh ts1 k; some (QPoly.add qc qk, ts2)
  | _, _, ts, .ite e c d | _, _, ts, .caseOpt e c d | _, _, ts, .caseSum e c d => do
      let ts0 ← dropCaps (exprLoopCapsPq e).length ts
      let (qc, ts1) ← compQPolyGdh ts0 c; let (qd, ts2) ← compQPolyGdh ts1 d; some (QPoly.maxP qc qd, ts2)
  | _, _, [], .iter _ _ _ | _, _, [], .findM _ _ _ | _, _, [], .anyM _ _ _ | _, _, [], .mapM _ _ _
  | _, _, [], .consumeFirstM _ _ _ _ | _, _, [], .foldM _ _ _ _ => none
  | _, _, p :: ts', .iter _ e b | _, _, p :: ts', .findM _ e b | _, _, p :: ts', .anyM _ e b
  | _, _, p :: ts', .mapM _ e b => do
      let ts0 ← dropCaps (exprLoopCapsPq e).length ts'
      let (qb, ts1) ← compQPolyGdh ts0 b; let qs ← QPoly.scalePat p qb; some (qs, ts1)
  | _, _, p :: ts', .consumeFirstM _ l b mk => do
      let ts0 ← dropCaps (exprLoopCapsPq l).length ts'
      let (qb, ts1) ← compQPolyGdh ts0 b
      let ts2 ← dropCaps (exprLoopCapsPq mk).length ts1
      let qs ← QPoly.scalePat p qb; some (qs, ts2)
  | _, _, p :: ts', .foldM _ l z b => do
      let ts0 ← dropCaps (exprLoopCapsPq l).length ts'
      let ts1 ← dropCaps (exprLoopCapsPq z).length ts0
      let (qb, ts2) ← compQPolyGdh ts1 b; let qs ← QPoly.scalePat p qb; some (qs, ts2)

private theorem compQPoly_mapGdh : ∀ {Γ t} (ts : List FgCapPat) (c : Comp pqxdhOps pqGapDhIface Γ t),
    compQPoly ts (mapComp tlAuthSigDdh (liftGdhComp c)) = compQPolyGdh ts c
  | _, _, ts, .ret e => by simp only [liftGdhComp, mapComp, compQPoly, compQPolyGdh, exprLoopCaps_mapExpr]
  | _, _, ts, .sample s _ => by cases s <;> rfl
  | _, _, ts, .query g e => by
      rcases g with t | ⟨⟩
      · cases t <;>
          exact congrArg (fun l => do let ts1 ← dropCaps l.length ts; some (QPoly.one, ts1)) (exprLoopCaps_mapExpr e)
      · exact congrArg (fun l => do let ts1 ← dropCaps l.length ts; some (QPoly.one, ts1)) (exprLoopCaps_mapExpr e)
  | _, _, ts, .bind c k => by
      simp only [liftGdhComp, mapComp, compQPoly, compQPolyGdh, compQPoly_mapGdh _ c]
      cases compQPolyGdh ts c with
      | none => rfl
      | some p => simp only [bind, Option.bind_some, compQPoly_mapGdh _ k]
  | _, _, ts, .ite e c d | _, _, ts, .caseOpt e c d | _, _, ts, .caseSum e c d => by
      simp only [liftGdhComp, mapComp, compQPoly, compQPolyGdh, exprLoopCaps_mapExpr]
      cases dropCaps (exprLoopCapsPq e).length ts with
      | none => rfl
      | some ts0 =>
          simp only [bind, Option.bind_some, compQPoly_mapGdh _ c]
          cases compQPolyGdh ts0 c with
          | none => rfl
          | some p => simp only [Option.bind_some, compQPoly_mapGdh _ d]
  | _, _, [], .iter _ _ _ | _, _, [], .findM _ _ _ | _, _, [], .anyM _ _ _ | _, _, [], .mapM _ _ _
  | _, _, [], .consumeFirstM _ _ _ _ | _, _, [], .foldM _ _ _ _ => rfl
  | _, _, p :: ts', .iter _ e b | _, _, p :: ts', .findM _ e b | _, _, p :: ts', .anyM _ e b
  | _, _, p :: ts', .mapM _ e b => by
      simp only [liftGdhComp, mapComp, compQPoly, compQPolyGdh, exprLoopCaps_mapExpr]
      cases dropCaps (exprLoopCapsPq e).length ts' with
      | none => rfl
      | some ts0 => simp only [bind, Option.bind_some, compQPoly_mapGdh _ b]
  | _, _, p :: ts', .consumeFirstM _ l b mk => by
      simp only [liftGdhComp, mapComp, compQPoly, compQPolyGdh, exprLoopCaps_mapExpr]
      cases dropCaps (exprLoopCapsPq l).length ts' with
      | none => rfl
      | some ts0 => simp only [bind, Option.bind_some, compQPoly_mapGdh _ b]
  | _, _, p :: ts', .foldM _ l z b => by
      simp only [liftGdhComp, mapComp, compQPoly, compQPolyGdh, exprLoopCaps_mapExpr]
      cases dropCaps (exprLoopCapsPq l).length ts' with
      | none => rfl
      | some ts0 =>
          simp only [bind, Option.bind_some]
          cases dropCaps (exprLoopCapsPq z).length ts0 with
          | none => rfl
          | some ts1 => simp only [Option.bind_some, compQPoly_mapGdh _ b]

private inductive REnvP : List (Ty pqSig) → Type
  | nil : REnvP []
  | cons {t Γ} : RShp (embedTy t) → REnvP Γ → REnvP (t :: Γ)

private def REnvP.get : ∀ {Γ t}, REnvP Γ → Var Γ t → RShp (embedTy t)
  | _, _, .cons a _, .zero => a
  | _, _, .cons _ ε, .succ v => ε.get v

private def REnvP.toREnv : ∀ {Γ}, REnvP Γ → REnv (Computational.Proofs.SignalPqxdh.AtomicLift.embedCtx Γ)
  | _, .nil => .nil
  | _, .cons a ε => .cons a ε.toREnv

private def REnvP.noI : ∀ {Γ}, REnvP Γ → Bool
  | _, .nil => true
  | t :: _, .cons a ε => RShp.le (embedTy t) a (RShp.collapseI (.const 0) (embedTy t) a) && ε.noI

private theorem REnvP.get_toREnv : ∀ {Γ t} (ε : REnvP Γ) (v : Var Γ t),
    ε.toREnv.get (Computational.Proofs.SignalPqxdh.AtomicLift.embedVar v) = ε.get v
  | _, _, .cons _ _, .zero => rfl
  | _, _, .cons _ ε, .succ v => REnvP.get_toREnv ε v

private theorem REnvP.noI_toREnv : ∀ {Γ} (ε : REnvP Γ), ε.toREnv.noI = ε.noI
  | _, .nil => rfl
  | _ :: _, .cons a ε => by simp only [REnvP.toREnv, REnv.noI, REnvP.noI, REnvP.noI_toREnv ε]

private def evalPqOp (o : pqxdhOps.Op) (sa : RShp (embedTy (pqxdhOps.dom o))) :
    Option (RShp (embedTy (pqxdhOps.cod o)) × WorkP) :=
  match o with
  | .inl (.lit w v) => pqOpEval (.pbytesLit w v) sa
  | .inl (.cat m n) => pqOpEval (.pbytesCat m n) sa
  | .inl (.cons b w) => pqOpEval (.pbytesCons b w) sa
  | .inl (.widen w d) => pqOpEval (.pbytesWiden w d) sa
  | .inl (.takeK w k) => pqOpEval (.pbytesTakeK w k) sa
  | .inl (.take w) => pqOpEval (.pbytesTake w) sa
  | .inl (.drop w) => pqOpEval (.pbytesDrop w) sa
  | .inl (.len w) => pqOpEval (.pbytesLen w) sa
  | .inl (.eq m n) => pqOpEval (.pbytesEq m n) sa
  | .inl .varint => pqOpEval .pbVarint sa
  | .inr (.lit k) => pqOpEval (.pu32Lit k) sa
  | .inr .ofNat => pqOpEval .pu32OfNat sa
  | .inr .toNat => pqOpEval .pu32ToNat sa
  | .inr .eq => pqOpEval .pu32Eq sa

private def evalExprRPq (litNat : Bool := true) : ∀ {Γ t}, List FuelTag → REnvP Γ →
    Expr pqxdhOps Γ t → Option (RShp (embedTy t) × WorkP × List FuelTag)
  | _, _, ts, ε, .var v => some (ε.get v, WorkP.zero, ts)
  | _, _, ts, _, .unit => some ((), WorkP.zero, ts)
  | _, _, ts, _, .bool b => some (BoolAbs.ofBool b, WorkP.zero, ts)
  | _, _, ts, _, .nat k =>
      some (if litNat then (if k ≤ 1024 then NatB.const k else NatB.ofN) else NatB.ofN, WorkP.zero, ts)
  | _, _, ts, ε, .add a b => do
      let (sa, wa, ts1) ← evalExprRPq litNat ts ε a
      let (sb, wb, ts2) ← evalExprRPq litNat ts1 ε b
      let s := sa.add sb
      if s.fitsOk then some (s, wa.add wb, ts2) else none
  | _, _, ts, ε, .sub a b => do
      let (sa, wa, ts1) ← evalExprRPq litNat ts ε a
      let (_, wb, ts2) ← evalExprRPq litNat ts1 ε b
      some (sa, wa.add wb, ts2)
  | _, _, ts, ε, .mulK _ a => do
      let (sa, wa, ts1) ← evalExprRPq litNat ts ε a
      let s := sa.smul 1024
      if s.fitsOk then some (s, wa, ts1) else none
  | _, _, ts, ε, .divK _ a | _, _, ts, ε, .modK _ a => evalExprRPq litNat ts ε a
  | _, .tbl t, ts, ε, .tconst a => evalExprRPq (t := t) litNat ts ε a
  | _, _, ts, ε, .lt a b | _, _, ts, ε, .eqN a b => do
      let (_, wa, ts1) ← evalExprRPq litNat ts ε a
      let (_, wb, ts2) ← evalExprRPq litNat ts1 ε b
      some (.top, wa.add wb, ts2)
  | _, _, ts, ε, .not a => do
      let (sa, wa, ts1) ← evalExprRPq litNat ts ε a; some (BoolAbs.not sa, wa, ts1)
  | _, _, ts, ε, .and a b => do
      let (sa, wa, ts1) ← evalExprRPq litNat ts ε a
      let (sb, wb, ts2) ← evalExprRPq litNat ts1 ε b
      some (BoolAbs.and sa sb, wa.add wb, ts2)
  | _, _, ts, ε, .ite c a b => do
      let (sc, wc, ts1) ← evalExprRPq litNat ts ε c
      let (sa, wa, ts2) ← evalExprRPq litNat ts1 ε a
      let (sb, wb, ts3) ← evalExprRPq litNat ts2 ε b
      match sc with
      | BoolAbs.bot => some (RShp.bot _, wc, ts3)
      | _ => some (RShp.join _ sa sb, wc.add (wa.join wb), ts3)
  | _, _, ts, ε, .pair a b => do
      let (sa, wa, ts1) ← evalExprRPq litNat ts ε a
      let (sb, wb, ts2) ← evalExprRPq litNat ts1 ε b
      some ((sa, sb), wa.add wb, ts2)
  | _, _, ts, ε, .fst a => do
      let (sa, wa, ts1) ← evalExprRPq litNat ts ε a; some (sa.1, wa, ts1)
  | _, _, ts, ε, .snd a => do
      let (sa, wa, ts1) ← evalExprRPq litNat ts ε a; some (sa.2, wa, ts1)
  | _, _, ts, ε, .inl a => do
      let (sa, wa, ts1) ← evalExprRPq litNat ts ε a; some ((.inl, sa, RShp.bot _), wa, ts1)
  | _, _, ts, ε, .inr a => do
      let (sa, wa, ts1) ← evalExprRPq litNat ts ε a; some ((.inr, RShp.bot _, sa), wa, ts1)
  | _, _, ts, _, .none => some ((.none, RShp.bot _), WorkP.zero, ts)
  | _, _, ts, ε, .some a => do
      let (sa, wa, ts1) ← evalExprRPq litNat ts ε a; some ((.some, sa), wa, ts1)
  | _, _, ts, ε, .caseOpt e n s => do
      let ((tg, ae), we, ts1) ← evalExprRPq litNat ts ε e
      let (sn, wn, ts2) ← evalExprRPq litNat ts1 ε n
      let (ss, ws, ts3) ← evalExprRPq litNat ts2 (.cons ae ε) s
      match tg with
      | .bot => some (RShp.bot _, we, ts3)
      | .none => some (sn, we.add wn, ts3)
      | .some => some (ss, we.add ws, ts3)
      | .any => some (RShp.join _ sn ss, we.add (wn.join ws), ts3)
  | _, _, ts, ε, .caseSum e l r => do
      let ((tg, al, ar), we, ts1) ← evalExprRPq litNat ts ε e
      let (sl, wl, ts2) ← evalExprRPq litNat ts1 (.cons al ε) l
      let (sr, wr, ts3) ← evalExprRPq litNat ts2 (.cons ar ε) r
      match tg with
      | .bot => some (RShp.bot _, we, ts3)
      | .inl => some (sl, we.add wl, ts3)
      | .inr => some (sr, we.add wr, ts3)
      | .any => some (RShp.join _ sl sr, we.add (wl.join wr), ts3)
  | _, _, ts, ε, .letE a b => do
      let (sa, wa, ts1) ← evalExprRPq litNat ts ε a
      let (sb, wb, ts2) ← evalExprRPq litNat ts1 (.cons sa ε) b
      some (sb, wa.add wb, ts2)
  | _, _, ts, ε, .op o a => do
      let (sa, wa, ts1) ← evalExprRPq litNat ts ε a
      let (s', wo) ← evalPqOp o sa
      some (s', wa.add wo, ts1)
  | _, _, ts, _, .nil => some ((NatB.const 0, RShp.bot _), WorkP.zero, ts)
  | _, _, ts, ε, .cons x l => do
      let (sx, wx, ts1) ← evalExprRPq litNat ts ε x
      let ((ll, sl), wl, ts2) ← evalExprRPq litNat ts1 ε l
      let ll' := ll.add (NatB.const 1)
      if ll'.fitsOk then some ((ll', RShp.join _ sx sl), wx.add wl, ts2) else none
  | _, _, ts, ε, .len l => do
      let ((ll, _), wl, ts1) ← evalExprRPq litNat ts ε l; some (ll, wl, ts1)
  | _, _, ts, ε, .take n l => do
      let (_, wn, ts1) ← evalExprRPq litNat ts ε n
      let ((ll, sl), wl, ts2) ← evalExprRPq litNat ts1 ε l
      some ((ll, sl), wn.add wl, ts2)
  | _, _, ts, ε, .appendL _ a b => do
      let (tg, ts0) ← popTag ts
      let ((_, sa), wa, ts1) ← evalExprRPq litNat ts0 ε a
      let ((_, sb), wb, ts2) ← evalExprRPq litNat ts1 ε b
      some ((tg.toNatB, RShp.join _ sa sb), wa.add wb, ts2)
  | _, _, ts, ε, .findB _ l p => do
      let (tg, ts0) ← popTag ts
      let ((_, sl), wl, ts1) ← evalExprRPq litNat ts0 ε l
      let (_, wp, ts2) ← evalExprRPq litNat ts1 (.cons sl ε) p
      let wt ← WorkP.mulTag tg wp
      some ((.any, sl), wl.add wt, ts2)
  | _, _, ts, ε, .anyB _ l p => do
      let (tg, ts0) ← popTag ts
      let ((_, sl), wl, ts1) ← evalExprRPq litNat ts0 ε l
      let (_, wp, ts2) ← evalExprRPq litNat ts1 (.cons sl ε) p
      let wt ← WorkP.mulTag tg wp
      some (.top, wl.add wt, ts2)
  | _, _, ts, ε, .mapB _ l f => do
      let (tg, ts0) ← popTag ts
      let ((ll, sl), wl, ts1) ← evalExprRPq litNat ts0 ε l
      let (sf, wf, ts2) ← evalExprRPq litNat ts1 (.cons sl ε) f
      let wt ← WorkP.mulTag tg wf
      some ((ll, sf), wl.add wt, ts2)
  | _, _, ts, ε, .foldrB _ l z f => do
      let (tg, ts0) ← popTag ts
      let ((_, sl), wl, ts1) ← evalExprRPq litNat ts0 ε l
      let (sz, wz, ts2) ← evalExprRPq litNat ts1 ε z
      let (sf1, wf1, ts3) ← evalExprRPq litNat ts2 (.cons sl (.cons sz ε)) f
      if RShp.le _ sf1 sz then
        let wt ← WorkP.mulTag tg wf1; some (sz, (wl.add wz).add wt, ts3)
      else
        let inv0 := RShp.join _ sz sf1
        let (sf2, wf2, _) ← evalExprRPq litNat ts2 (.cons sl (.cons inv0 ε)) f
        if RShp.le _ sf2 inv0 then
          let wt ← WorkP.mulTag tg wf2; some (inv0, (wl.add wz).add wt, ts3)
        else if (REnvP.cons sl ε).noI then
          let invI := RShp.bumpDiff _ sf2 inv0
          let (sf3, wf3, _) ← evalExprRPq litNat ts2 (.cons sl (.cons invI ε)) f
          if RShp.leStep _ sf3 invI then
            let wt ← WorkP.mulTag tg wf3
            some (RShp.collapseI tg _ invI, (wl.add wz).add wt, ts3)
          else none
        else none
  | _, _, ts, ε, .tget m i => do
      let (sm, wm, ts1) ← evalExprRPq litNat ts ε m
      let (_, wi, ts2) ← evalExprRPq litNat ts1 ε i
      some (sm, wm.add wi, ts2)
  | _, _, ts, ε, .tset m i v => do
      let (sm, wm, ts1) ← evalExprRPq litNat ts ε m
      let (_, wi, ts2) ← evalExprRPq litNat ts1 ε i
      let (sv, wv, ts3) ← evalExprRPq litNat ts2 ε v
      some (RShp.join _ sm sv, (wm.add wi).add wv, ts3)

private theorem evalExprR_mapOpExpr (litNat : Bool) {Γ} (ts : List FuelTag) (ε : REnv Γ) :
    (o : pqxdhOps.Op) → (e' : Expr pqAtomicOps Γ (embedTy (pqxdhOps.dom o))) →
    evalExprR litNat ts ε (Computational.Proofs.SignalPqxdh.AtomicLift.mapOpExpr o e') =
      (do let (sa, wa, ts1) ← evalExprR litNat ts ε e'
          let (s', wo) ← evalPqOp o sa; some (s', wa.add wo, ts1))
  | .inl (.lit _ _), _ | .inl (.cat _ _), _ | .inl (.cons _ _), _ | .inl (.widen _ _), _
  | .inl (.takeK _ _), _ | .inl (.take _), _ | .inl (.drop _), _ | .inl (.len _), _
  | .inl (.eq _ _), _ | .inl .varint, _ | .inr (.lit _), _ | .inr .ofNat, _
  | .inr .toNat, _ | .inr .eq, _ => rfl

private theorem evalExprR_mapExpr (litNat : Bool) : ∀ {Γ t} (ts : List FuelTag) (ε : REnvP Γ)
    (e : Expr pqxdhOps Γ t),
    evalExprR litNat ts ε.toREnv (mapExpr e) = evalExprRPq litNat ts ε e
  | _, _, ts, ε, .var v => by simp only [mapExpr, evalExprR, evalExprRPq, REnvP.get_toREnv]
  | _, _, _, _, .unit | _, _, _, _, .bool _ | _, _, _, _, .nat _
  | _, _, _, _, .none | _, _, _, _, .nil => rfl
  | _, _, ts, ε, .divK _ a | _, _, ts, ε, .modK _ a | _, _, ts, ε, .tconst a =>
      evalExprR_mapExpr litNat ts ε a
  | _, _, ts, ε, .mulK _ a | _, _, ts, ε, .not a | _, _, ts, ε, .fst a | _, _, ts, ε, .snd a
  | _, _, ts, ε, .inl a | _, _, ts, ε, .inr a | _, _, ts, ε, .some a | _, _, ts, ε, .len a => by
      simp only [mapExpr, evalExprR, evalExprRPq, evalExprR_mapExpr litNat ts ε a]
  | _, _, ts, ε, .op o a => by
      rw [mapExpr, evalExprR_mapOpExpr, evalExprR_mapExpr litNat ts ε a]; rfl
  | _, _, ts, ε, .add a b | _, _, ts, ε, .sub a b | _, _, ts, ε, .lt a b | _, _, ts, ε, .eqN a b
  | _, _, ts, ε, .and a b | _, _, ts, ε, .pair a b | _, _, ts, ε, .cons a b | _, _, ts, ε, .take a b
  | _, _, ts, ε, .tget a b => by
      simp only [mapExpr, evalExprR, evalExprRPq, evalExprR_mapExpr litNat ts ε a]
      cases evalExprRPq litNat ts ε a with
      | none => rfl
      | some p => simp only [bind, Option.bind_some, evalExprR_mapExpr litNat _ ε b]
  | _, _, ts, ε, .letE a b => by
      dsimp only [mapExpr, evalExprR, evalExprRPq, bind, Option.bind]
      rw [evalExprR_mapExpr litNat ts ε a]
      cases evalExprRPq litNat ts ε a with
      | none => rfl
      | some p =>
          rcases p with ⟨sa, wa, ts1⟩
          dsimp only [Option.bind]
          rw [show REnv.cons sa ε.toREnv = (REnvP.cons sa ε).toREnv from rfl,
            evalExprR_mapExpr litNat ts1 (.cons sa ε) b]
  | _, _, ts, ε, .ite c a b => by
      dsimp only [mapExpr, evalExprR, evalExprRPq, bind, Option.bind]
      rw [evalExprR_mapExpr litNat ts ε c]
      cases evalExprRPq litNat ts ε c with
      | none => rfl
      | some p =>
          rcases p with ⟨sc, wc, ts1⟩
          dsimp only [Option.bind]
          rw [evalExprR_mapExpr litNat ts1 ε a]
          cases evalExprRPq litNat ts1 ε a with
          | none => rfl
          | some q =>
              rcases q with ⟨sa, wa, ts2⟩
              dsimp only [Option.bind]
              rw [evalExprR_mapExpr litNat ts2 ε b]
              cases sc <;> rfl
  | _, _, ts, ε, .tset c a b => by
      dsimp only [mapExpr, evalExprR, evalExprRPq, bind, Option.bind]
      rw [evalExprR_mapExpr litNat ts ε c]
      cases evalExprRPq litNat ts ε c with
      | none => rfl
      | some p =>
          rcases p with ⟨sc, wc, ts1⟩
          dsimp only [Option.bind]
          rw [evalExprR_mapExpr litNat ts1 ε a]
          cases evalExprRPq litNat ts1 ε a with
          | none => rfl
          | some q =>
              rcases q with ⟨sa, wa, ts2⟩
              dsimp only [Option.bind]
              rw [evalExprR_mapExpr litNat ts2 ε b]
  | _, _, ts, ε, .caseOpt e n s => by
      dsimp only [mapExpr, evalExprR, evalExprRPq, bind, Option.bind]
      rw [evalExprR_mapExpr litNat ts ε e]
      cases evalExprRPq litNat ts ε e with
      | none => rfl
      | some p =>
          rcases p with ⟨⟨tg, ae⟩, we, ts1⟩
          dsimp only [Option.bind]
          rw [evalExprR_mapExpr litNat ts1 ε n]
          cases evalExprRPq litNat ts1 ε n with
          | none => rfl
          | some q =>
              rcases q with ⟨sn, wn, ts2⟩
              dsimp only [Option.bind]
              rw [show REnv.cons ae ε.toREnv = (REnvP.cons ae ε).toREnv from rfl,
                evalExprR_mapExpr litNat ts2 (.cons ae ε) s]
              cases tg <;> rfl
  | _, _, ts, ε, .caseSum e l r => by
      dsimp only [mapExpr, evalExprR, evalExprRPq, bind, Option.bind]
      rw [evalExprR_mapExpr litNat ts ε e]
      cases evalExprRPq litNat ts ε e with
      | none => rfl
      | some p =>
          rcases p with ⟨⟨tg, al, ar⟩, we, ts1⟩
          dsimp only [Option.bind]
          rw [show REnv.cons al ε.toREnv = (REnvP.cons al ε).toREnv from rfl,
            evalExprR_mapExpr litNat ts1 (.cons al ε) l]
          cases evalExprRPq litNat ts1 (.cons al ε) l with
          | none => rfl
          | some q =>
              rcases q with ⟨sl, wl, ts2⟩
              dsimp only [Option.bind]
              rw [show REnv.cons ar ε.toREnv = (REnvP.cons ar ε).toREnv from rfl,
                evalExprR_mapExpr litNat ts2 (.cons ar ε) r]
              cases tg <;> rfl
  | _, _, ts, ε, .appendL _ a b => by
      dsimp only [mapExpr, evalExprR, evalExprRPq, bind, Option.bind]
      cases popTag ts with
      | none => rfl
      | some p =>
          rcases p with ⟨tg, ts0⟩
          dsimp only [Option.bind]
          rw [evalExprR_mapExpr litNat ts0 ε a]
          cases evalExprRPq litNat ts0 ε a with
          | none => rfl
          | some q =>
              rcases q with ⟨⟨la, sa⟩, wa, ts1⟩
              dsimp only [Option.bind]
              rw [evalExprR_mapExpr litNat ts1 ε b]
  | _, _, ts, ε, .findB _ l p | _, _, ts, ε, .anyB _ l p | _, _, ts, ε, .mapB _ l p => by
      dsimp only [mapExpr, evalExprR, evalExprRPq, bind, Option.bind]
      cases popTag ts with
      | none => rfl
      | some pt =>
          rcases pt with ⟨tg, ts0⟩
          dsimp only [Option.bind]
          rw [evalExprR_mapExpr litNat ts0 ε l]
          cases evalExprRPq litNat ts0 ε l with
          | none => rfl
          | some pl =>
              rcases pl with ⟨⟨ll, sl⟩, wl, ts1⟩
              dsimp only [Option.bind]
              rw [show REnv.cons sl ε.toREnv = (REnvP.cons sl ε).toREnv from rfl,
                evalExprR_mapExpr litNat ts1 (.cons sl ε) p]
  | _, _, ts, ε, .foldrB _ l z f => by
      dsimp only [mapExpr, evalExprR, evalExprRPq, bind, Option.bind]
      cases popTag ts with
      | none => rfl
      | some pt =>
          rcases pt with ⟨tg, ts0⟩
          dsimp only [Option.bind]
          rw [evalExprR_mapExpr litNat ts0 ε l]
          cases evalExprRPq litNat ts0 ε l with
          | none => rfl
          | some pl =>
              rcases pl with ⟨⟨ll, sl⟩, wl, ts1⟩
              dsimp only [Option.bind]
              rw [evalExprR_mapExpr litNat ts1 ε z]
              cases evalExprRPq litNat ts1 ε z with
              | none => rfl
              | some pz =>
                  rcases pz with ⟨sz, wz, ts2⟩
                  dsimp only [Option.bind]
                  have hF : ∀ x, evalExprR litNat ts2 (.cons sl (.cons x ε.toREnv)) (mapExpr f) =
                      evalExprRPq litNat ts2 (.cons sl (.cons x ε)) f := fun x =>
                    evalExprR_mapExpr litNat ts2 (.cons sl (.cons x ε)) f
                  rw [hF sz]
                  cases evalExprRPq litNat ts2 (.cons sl (.cons sz ε)) f with
                  | none => rfl
                  | some pf1 =>
                      rcases pf1 with ⟨sf1, wf1, ts3⟩
                      dsimp only [Option.bind]
                      by_cases h1 : RShp.le _ sf1 sz = true
                      · simp only [h1, ↓reduceIte]
                      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
                        rw [hF (RShp.join _ sz sf1)]
                        cases evalExprRPq litNat ts2 (.cons sl (.cons (RShp.join _ sz sf1) ε)) f with
                        | none => rfl
                        | some pf2 =>
                            rcases pf2 with ⟨sf2, wf2, ts4⟩
                            dsimp only [Option.bind]
                            by_cases h2 : RShp.le _ sf2 (RShp.join _ sz sf1) = true
                            · simp only [h2, ↓reduceIte]
                            · simp only [h2, Bool.false_eq_true, ↓reduceIte]
                              rw [show (REnv.cons sl ε.toREnv).noI = (REnvP.cons sl ε).noI from
                                REnvP.noI_toREnv (.cons sl ε)]
                              cases (REnvP.cons sl ε).noI with
                              | false => rfl
                              | true =>
                                  simp only [↓reduceIte]
                                  rw [hF (RShp.bumpDiff _ sf2 (RShp.join _ sz sf1))]

private def evalSampGdh (H : PqAuthRegimeComp.RIfHooks SdI) :
    (s : PSamp) → Option (RShp (embedTy s.ty) × WorkP)
  | .bool => H.smpEval .bool ()
  | .index N => H.smpEval (.index N) ()
  | .bytes32 => do
      let (s0, w0) ← H.smpEval (.base .bv256) ()
      let (s1, w1) ← pqOpEval .bv256ToPbytes32 s0
      some (s1, w0.add w1)
  | .random64 => do
      let (s0, w0) ← H.smpEval (.base .bv256) ()
      let (s1, w1) ← H.smpEval (.base .bv256) ()
      let (a0, wa0) ← pqOpEval .bv256ToPbytes32 s0
      let (a1, wa1) ← pqOpEval .bv256ToPbytes32 s1
      let (sc, wc) ← pqOpEval (.pbytesCat 32 32) (a0, a1)
      some (sc, w0.add (w1.add ((wa0.add wa1).add wc)))
  | .drKey96 => do
      let (s0, w0) ← H.smpEval (.base .bv256) ()
      let (s1, w1) ← H.smpEval (.base .bv256) ()
      let (s2, w2) ← H.smpEval (.base .bv256) ()
      let (a0, wa0) ← pqOpEval .bv256ToPbytes32 s0
      let (a1, wa1) ← pqOpEval .bv256ToPbytes32 s1
      let (a2, wa2) ← pqOpEval .bv256ToPbytes32 s2
      some ((a0, (a1, a2)), w0.add (w1.add (w2.add (wa0.add (wa1.add wa2)))))
  | .msgKeys80 => do
      let (s0, w0) ← H.smpEval (.base .bv256) ()
      let (s1, w1) ← H.smpEval (.base .bv256) ()
      let (s2, w2) ← H.smpEval (.base .bv128) ()
      let (a0, wa0) ← pqOpEval .bv256ToPbytes32 s0
      let (a1, wa1) ← pqOpEval .bv256ToPbytes32 s1
      let (b2, wb2) ← pqOpEval .bv128ToBytes16 s2
      let (a2, wa2) ← pqOpEval (.bytesToPbytes 16) b2
      some ((a0, (a1, a2)), w0.add (w1.add (w2.add (wa0.add (wa1.add (wb2.add wa2))))))

private theorem evalCompR_mapSamp (H : PqAuthRegimeComp.RIfHooks SdI) (litNat : Bool)
    {Γ : List (Ty pqAtomicSig)} (ts : List FuelTag) (ε : REnv Γ) (s : PSamp) :
    evalCompR SdI H litNat ts ε (Computational.Proofs.SignalPqxdh.AtomicLift.mapSamp Computational.Proofs.SignalPqxdh.AtomicLift.aiAuthSigDdh s) =
      (do let (so, ws) ← evalSampGdh H s; some (so, ws, ts)) := by
  have hZero : ∀ w : WorkP, WorkP.zero.add w = w := fun ⟨_, _, _, _, _, _, _, _, _⟩ => by
    simp [WorkP.zero, WorkP.add]
  have hZeroR : ∀ w : WorkP, w.add WorkP.zero = w := fun ⟨_, _, _, _, _, _, _, _, _⟩ => by
    simp [WorkP.zero, WorkP.add]
  have hAssoc : ∀ a b c : WorkP, (a.add b).add c = a.add (b.add c) :=
    fun ⟨_, _, _, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _, _, _⟩ => by
      simp [WorkP.add, Nat.add_assoc]
  cases s with
  | bool =>
      dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.mapSamp, evalSampGdh, evalCompR, evalExprR, bind, Option.bind]
      cases H.smpEval .bool () with | none => rfl | some p => rcases p with ⟨s0, w0⟩; dsimp only [Option.bind]; simp [hZero]
  | index N =>
      dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.mapSamp, evalSampGdh, evalCompR, evalExprR, bind, Option.bind]
      cases H.smpEval (.index N) () with | none => rfl | some p => rcases p with ⟨s0, w0⟩; dsimp only [Option.bind]; simp [hZero]
  | bytes32 =>
      dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.mapSamp, Computational.Proofs.SignalPqxdh.AtomicLift.aop,
        evalSampGdh, evalCompR, evalExprR, Expr.v0, bind, Option.bind]
      cases H.smpEval (.base .bv256) () with
      | none => rfl
      | some p0 =>
          rcases p0 with ⟨s0, w0⟩
          change RShp (.base .bv256) at s0
          dsimp only [Option.bind, REnv.get]
          cases pqOpEval .bv256ToPbytes32 s0 with
          | none => rfl | some pa => rcases pa with ⟨a0, wa0⟩; dsimp only [Option.bind]; simp [hZero]
  | random64 =>
      dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.mapSamp, Computational.Proofs.SignalPqxdh.AtomicLift.aop,
        evalSampGdh, evalCompR, evalExprR, Expr.v0, Expr.v1, bind, Option.bind]
      cases H.smpEval (.base .bv256) () with
      | none => rfl
      | some p0 =>
          rcases p0 with ⟨s0, w0⟩
          change RShp (.base .bv256) at s0
          dsimp only [Option.bind, REnv.get]
          cases pqOpEval .bv256ToPbytes32 s0 with
          | none => rfl
          | some pa =>
              rcases pa with ⟨a0, wa0⟩
              dsimp only [Option.bind]
              cases pqOpEval (.pbytesCat 32 32) (a0, a0) with
              | none => rfl | some pc => rcases pc with ⟨c0, wc0⟩; dsimp only [Option.bind]; simp [hZero, hAssoc]
  | drKey96 =>
      dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.mapSamp, Computational.Proofs.SignalPqxdh.AtomicLift.aop,
        evalSampGdh, evalCompR, evalExprR, Expr.v0, Expr.v1, Expr.v2, bind, Option.bind]
      cases H.smpEval (.base .bv256) () with
      | none => rfl
      | some p0 =>
          rcases p0 with ⟨s0, w0⟩
          change RShp (.base .bv256) at s0
          dsimp only [Option.bind, REnv.get]
          cases pqOpEval .bv256ToPbytes32 s0 with
          | none => rfl | some pa => rcases pa with ⟨a0, wa0⟩; dsimp only [Option.bind]; simp [hZero]
  | msgKeys80 =>
      dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.mapSamp, Computational.Proofs.SignalPqxdh.AtomicLift.aop,
        evalSampGdh, evalCompR, evalExprR, Expr.v0, Expr.v1, Expr.v2, bind, Option.bind]
      cases H.smpEval (.base .bv256) () with
      | none => rfl
      | some p0 =>
          rcases p0 with ⟨s0, w0⟩
          change RShp (.base .bv256) at s0
          dsimp only [Option.bind, REnv.get]
          cases H.smpEval (.base .bv128) () with
          | none => rfl
          | some p2 =>
              rcases p2 with ⟨s2, w2⟩
              change RShp (.base .bv128) at s2
              dsimp only [Option.bind, REnv.get]
              cases pqOpEval .bv256ToPbytes32 s0 with
              | none => rfl
              | some pa =>
                  rcases pa with ⟨a0, wa0⟩
                  dsimp only [Option.bind]
                  cases pqOpEval .bv128ToBytes16 s2 with
                  | none => rfl
                  | some pb =>
                      rcases pb with ⟨b2, wb2⟩
                      dsimp only [Option.bind]
                      cases pqOpEval (.bytesToPbytes 16) b2 with
                      | none => rfl | some pc => rcases pc with ⟨c2, wc2⟩; dsimp only [Option.bind]; simp [hZero]

private def evalQryGdh (H : PqAuthRegimeComp.RIfHooks SdI) :
    (g : pqGapDhIface.Tag) → RShp (embedTy (pqGapDhIface.dom g)) →
      Option (RShp (embedTy (pqGapDhIface.cod g)) × WorkP)
  | .inl .x25519, sa => H.qryEval (.inl (.inl .x25519)) sa
  | .inl .x25519Base, sa => H.qryEval (.inl (.inl .x25519Base)) sa
  | .inl .isCanonical, sa => H.qryEval (.inl (.inl .isCanonical)) sa
  | .inl .pow8, sa => H.qryEval (.inl (.inl .pow8)) sa
  | .inl .sigPkGen, sa => H.qryEval (.inl (.inl .sigPkGen)) sa
  | .inl (.sigSign m), sa => H.qryEval (.inl (.inl (.sigSign m))) sa
  | .inl (.sigVerify m), sa => H.qryEval (.inl (.inl (.sigVerify m))) sa
  | .inl .kemKeyGen, sa => H.qryEval (.inl (.inl .kemKeyGen)) sa
  | .inl .kemEncaps, sa => H.qryEval (.inl (.inl .kemEncaps)) sa
  | .inl .kemDecaps, sa => H.qryEval (.inl (.inl .kemDecaps)) sa
  | .inl (.hkdfDerive96 w), sa => H.qryEval (.inl (.inl (.hkdfDerive96 w))) sa
  | .inl .rootCreateChain, sa => H.qryEval (.inl (.inr .rootCreateChain)) sa
  | .inl .chainKdfSeed, sa => H.qryEval (.inl (.inr .chainKdfSeed)) sa
  | .inl .chainKdfNext, sa => H.qryEval (.inl (.inr .chainKdfNext)) sa
  | .inl (.spqrInitSend p c), sa => H.qryEval (.inl (.inr (.spqrInitSend p c))) sa
  | .inl (.spqrInitRecv p c), sa => H.qryEval (.inl (.inr (.spqrInitRecv p c))) sa
  | .inl (.deriveMsgKeys s), sa => H.qryEval (.inl (.inr (.deriveMsgKeys s))) sa
  | .inl (.aeadEnc a m c), sa => H.qryEval (.inl (.inr (.aeadEnc a m c))) sa
  | .inl (.aeadDec a c m), sa => H.qryEval (.inl (.inr (.aeadDec a c m))) sa
  | .inr (), sa => H.qryEval (.inr (.inr ())) sa

private def evalCompRGdh (H : PqAuthRegimeComp.RIfHooks SdI) (litNat : Bool := true) :
    ∀ {Γ t}, List FuelTag → REnvP Γ → Comp pqxdhOps pqGapDhIface Γ t →
      Option (RShp (embedTy t) × WorkP × List FuelTag)
  | _, _, ts, ε, .ret e => evalExprRPq litNat ts ε e
  | _, _, ts, ε, .bind c k => do
      let (sc, wc, ts1) ← evalCompRGdh H litNat ts ε c
      let (sk, wk, ts2) ← evalCompRGdh H litNat ts1 (.cons sc ε) k
      some (sk, wc.add wk, ts2)
  | _, _, ts, ε, .ite b c d => do
      let (sb, wb, ts1) ← evalExprRPq litNat ts ε b
      let (sc, wc, ts2) ← evalCompRGdh H litNat ts1 ε c
      let (sd, wd, ts3) ← evalCompRGdh H litNat ts2 ε d
      match sb with
      | BoolAbs.bot => some (RShp.bot _, wb, ts3)
      | BoolAbs.tt => some (sc, wb.add wc, ts3)
      | BoolAbs.ff => some (sd, wb.add wd, ts3)
      | BoolAbs.top => some (RShp.join _ sc sd, wb.add (wc.join wd), ts3)
  | _, _, ts, ε, .caseOpt e n s => do
      let ((tg, ae), we, ts1) ← evalExprRPq litNat ts ε e
      let (sn, wn, ts2) ← evalCompRGdh H litNat ts1 ε n
      let (ss, ws, ts3) ← evalCompRGdh H litNat ts2 (.cons ae ε) s
      match tg with
      | .bot => some (RShp.bot _, we, ts3)
      | .none => some (sn, we.add wn, ts3)
      | .some => some (ss, we.add ws, ts3)
      | .any => some (RShp.join _ sn ss, we.add (wn.join ws), ts3)
  | _, _, ts, ε, .caseSum e l r => do
      let ((tg, al, ar), we, ts1) ← evalExprRPq litNat ts ε e
      let (sl, wl, ts2) ← evalCompRGdh H litNat ts1 (.cons al ε) l
      let (sr, wr, ts3) ← evalCompRGdh H litNat ts2 (.cons ar ε) r
      match tg with
      | .bot => some (RShp.bot _, we, ts3)
      | .inl => some (sl, we.add wl, ts3)
      | .inr => some (sr, we.add wr, ts3)
      | .any => some (RShp.join _ sl sr, we.add (wl.join wr), ts3)
  | _, _, ts, _, .sample s _ => do
      let (so, ws) ← evalSampGdh H s
      some (so, ws, ts)
  | _, _, ts, ε, .query g e => do
      let (se, we, ts1) ← evalExprRPq litNat ts ε e
      let (so, wq) ← evalQryGdh H g se
      some (so, we.add wq, ts1)
  | _, _, ts, ε, .iter _ e bd => do
      let (tg, ts0) ← popTag ts
      let (se, we, ts1) ← evalExprRPq litNat ts0 ε e
      let (sb1, wb1, ts2) ← evalCompRGdh H litNat ts1 (.cons se ε) bd
      if RShp.le _ sb1 se then
        let wt ← WorkP.mulTag tg wb1; some (se, we.add wt, ts2)
      else
        let inv0 := RShp.join _ se sb1
        let (sb2, wb2, _) ← evalCompRGdh H litNat ts1 (.cons inv0 ε) bd
        if RShp.le _ sb2 inv0 then
          let wt ← WorkP.mulTag tg wb2; some (inv0, we.add wt, ts2)
        else if ε.noI then
          let invI := RShp.bumpI 2 _ inv0
          let (sb3, wb3, _) ← evalCompRGdh H litNat ts1 (.cons invI ε) bd
          if RShp.leStep _ sb3 invI then
            let wt ← WorkP.mulTag tg wb3; some (RShp.collapseI tg _ invI, we.add wt, ts2)
          else none
        else none
  | _, _, ts, ε, .findM _ l p => do
      let (tg, ts0) ← popTag ts
      let ((_, sl), wl, ts1) ← evalExprRPq litNat ts0 ε l
      let (_, wp, ts2) ← evalCompRGdh H litNat ts1 (.cons sl ε) p
      let wt ← WorkP.mulTag tg wp
      some ((.any, sl), wl.add wt, ts2)
  | _, _, ts, ε, .anyM _ l p => do
      let (tg, ts0) ← popTag ts
      let ((_, sl), wl, ts1) ← evalExprRPq litNat ts0 ε l
      let (_, wp, ts2) ← evalCompRGdh H litNat ts1 (.cons sl ε) p
      let wt ← WorkP.mulTag tg wp
      some (.top, wl.add wt, ts2)
  | _, _, ts, ε, .mapM _ l f => do
      let (tg, ts0) ← popTag ts
      let ((ll, sl), wl, ts1) ← evalExprRPq litNat ts0 ε l
      let (sf, wf, ts2) ← evalCompRGdh H litNat ts1 (.cons sl ε) f
      let wt ← WorkP.mulTag tg wf
      some ((ll, sf), wl.add wt, ts2)
  | _, _, ts, ε, .consumeFirstM _ l p mk => do
      let (tg, ts0) ← popTag ts
      let ((ll, sl), wl, ts1) ← evalExprRPq litNat ts0 ε l
      let (_, wp, ts2) ← evalCompRGdh H litNat ts1 (.cons sl ε) p
      let (sm, wm, ts3) ← evalExprRPq litNat ts2 (.cons sl ε) mk
      if RShp.le _ sm sl then
        let wt ← WorkP.mulTag tg (wp.add wm); some ((.top, (ll, sl)), wl.add wt, ts3)
      else
        let sj := RShp.join _ sl sm
        let (_, wp2, _) ← evalCompRGdh H litNat ts1 (.cons sj ε) p
        let (sm2, wm2, _) ← evalExprRPq litNat ts2 (.cons sj ε) mk
        if RShp.le _ sm2 sj then
          let wt ← WorkP.mulTag tg (wp2.add wm2); some ((.top, (ll, sj)), wl.add wt, ts3)
        else none
  | _, _, ts, ε, .foldM _ l z f => do
      let (tg, ts0) ← popTag ts
      let ((_, sl), wl, ts1) ← evalExprRPq litNat ts0 ε l
      let (sz, wz, ts2) ← evalExprRPq litNat ts1 ε z
      let (sf1, wf1, ts3) ← evalCompRGdh H litNat ts2 (.cons sl (.cons sz ε)) f
      if RShp.le _ sf1 sz then
        let wt ← WorkP.mulTag tg wf1; some (sz, (wl.add wz).add wt, ts3)
      else
        let inv0 := RShp.join _ sz sf1
        let (sf2, wf2, _) ← evalCompRGdh H litNat ts2 (.cons sl (.cons inv0 ε)) f
        if RShp.le _ sf2 inv0 then
          let wt ← WorkP.mulTag tg wf2; some (inv0, (wl.add wz).add wt, ts3)
        else if (REnvP.cons sl ε).noI then
          let invI := RShp.bumpI 2 _ inv0
          let (sf3, wf3, _) ← evalCompRGdh H litNat ts2 (.cons sl (.cons invI ε)) f
          if RShp.leStep _ sf3 invI then
            let wt ← WorkP.mulTag tg wf3
            some (RShp.collapseI tg _ invI, (wl.add wz).add wt, ts3)
          else none
        else none

private theorem evalCompR_mapQryGdh (H : PqAuthRegimeComp.RIfHooks SdI) (litNat : Bool)
    {Γ} (ts : List FuelTag) (ε : REnvP Γ)
    (g : pqGapDhIface.Tag) (e : Expr pqxdhOps Γ (pqGapDhIface.dom g)) :
    evalCompR SdI H litNat ts ε.toREnv (mapComp tlAuthSigDdh (liftGdhComp (.query g e))) =
      evalCompRGdh H litNat ts ε (.query g e) := by
  have hQ : evalCompR SdI H litNat ts ε.toREnv (mapComp tlAuthSigDdh (liftGdhComp (.query g e))) =
      (do let (se, we, ts1) ← evalExprR litNat ts ε.toREnv (mapExpr e);
          let (so, wq) ← evalQryGdh H g se; some (so, we.add wq, ts1)) := by
    cases g with
    | inl t => cases t <;> rfl
    | inr u => cases u; rfl
  exact hQ.trans (congrArg
    (fun r => do let (se, we, ts1) ← r; let (so, wq) ← evalQryGdh H g se; some (so, we.add wq, ts1))
    (evalExprR_mapExpr litNat ts ε e))

private theorem evalCompR_mapGdh (H : PqAuthRegimeComp.RIfHooks SdI) (litNat : Bool) :
    ∀ {Γ t} (ts : List FuelTag) (ε : REnvP Γ) (c : Comp pqxdhOps pqGapDhIface Γ t),
      evalCompR SdI H litNat ts ε.toREnv (mapComp tlAuthSigDdh (liftGdhComp c)) =
        evalCompRGdh H litNat ts ε c
  | _, _, ts, ε, .ret e => evalExprR_mapExpr litNat ts ε e
  | _, _, ts, ε, .sample s _ => evalCompR_mapSamp H litNat ts ε.toREnv s
  | _, _, ts, ε, .query g e => evalCompR_mapQryGdh H litNat ts ε g e
  | _, _, ts, ε, .bind c k => by
      dsimp only [liftGdhComp, mapComp, evalCompR, evalCompRGdh, bind, Option.bind]
      rw [evalCompR_mapGdh H litNat ts ε c]
      cases evalCompRGdh H litNat ts ε c with
      | none => rfl
      | some p =>
          rcases p with ⟨sc, wc, ts1⟩
          dsimp only [Option.bind]
          rw [show REnv.cons sc ε.toREnv = (REnvP.cons sc ε).toREnv from rfl,
            evalCompR_mapGdh H litNat ts1 (.cons sc ε) k]
  | _, _, ts, ε, .ite b c d => by
      dsimp only [liftGdhComp, mapComp, evalCompR, evalCompRGdh, bind, Option.bind]
      rw [evalExprR_mapExpr litNat ts ε b]
      cases evalExprRPq litNat ts ε b with
      | none => rfl
      | some pb =>
          rcases pb with ⟨sb, wb, ts1⟩
          dsimp only [Option.bind]
          rw [evalCompR_mapGdh H litNat ts1 ε c]
          cases evalCompRGdh H litNat ts1 ε c with
          | none => rfl
          | some pc =>
              rcases pc with ⟨sc, wc, ts2⟩
              dsimp only [Option.bind]
              rw [evalCompR_mapGdh H litNat ts2 ε d]
              cases evalCompRGdh H litNat ts2 ε d with
              | none => rfl
              | some pd => rcases pd with ⟨sd, wd, ts3⟩; cases sb <;> rfl
  | _, _, ts, ε, .caseOpt e n s => by
      dsimp only [liftGdhComp, mapComp, evalCompR, evalCompRGdh, bind, Option.bind]
      rw [evalExprR_mapExpr litNat ts ε e]
      cases evalExprRPq litNat ts ε e with
      | none => rfl
      | some pe =>
          rcases pe with ⟨⟨tg, ae⟩, we, ts1⟩
          dsimp only [Option.bind]
          rw [evalCompR_mapGdh H litNat ts1 ε n]
          cases evalCompRGdh H litNat ts1 ε n with
          | none => rfl
          | some pn =>
              rcases pn with ⟨sn, wn, ts2⟩
              dsimp only [Option.bind]
              rw [show REnv.cons ae ε.toREnv = (REnvP.cons ae ε).toREnv from rfl,
                evalCompR_mapGdh H litNat ts2 (.cons ae ε) s]
              cases evalCompRGdh H litNat ts2 (.cons ae ε) s with
              | none => rfl
              | some ps => rcases ps with ⟨ss, ws, ts3⟩; cases tg <;> rfl
  | _, _, ts, ε, .caseSum e l r => by
      dsimp only [liftGdhComp, mapComp, evalCompR, evalCompRGdh, bind, Option.bind]
      rw [evalExprR_mapExpr litNat ts ε e]
      cases evalExprRPq litNat ts ε e with
      | none => rfl
      | some pe =>
          rcases pe with ⟨⟨tg, al, ar⟩, we, ts1⟩
          dsimp only [Option.bind]
          rw [show REnv.cons al ε.toREnv = (REnvP.cons al ε).toREnv from rfl,
            evalCompR_mapGdh H litNat ts1 (.cons al ε) l]
          cases evalCompRGdh H litNat ts1 (.cons al ε) l with
          | none => rfl
          | some pl =>
              rcases pl with ⟨sl, wl, ts2⟩
              dsimp only [Option.bind]
              rw [show REnv.cons ar ε.toREnv = (REnvP.cons ar ε).toREnv from rfl,
                evalCompR_mapGdh H litNat ts2 (.cons ar ε) r]
              cases evalCompRGdh H litNat ts2 (.cons ar ε) r with
              | none => rfl
              | some pr => rcases pr with ⟨sr, wr, ts3⟩; cases tg <;> rfl
  | _, _, ts, ε, .iter _ e bd => by
      dsimp only [liftGdhComp, mapComp, evalCompR, evalCompRGdh, bind, Option.bind]
      cases popTag ts with
      | none => rfl
      | some pt =>
          rcases pt with ⟨tg, ts0⟩
          dsimp only [Option.bind]
          rw [evalExprR_mapExpr litNat ts0 ε e]
          cases evalExprRPq litNat ts0 ε e with
          | none => rfl
          | some pe =>
              rcases pe with ⟨se, we, ts1⟩
              dsimp only [Option.bind]
              have hB : ∀ x, evalCompR SdI H litNat ts1 (.cons x ε.toREnv)
                  (mapComp tlAuthSigDdh (liftGdhComp bd)) =
                  evalCompRGdh H litNat ts1 (.cons x ε) bd := fun x =>
                evalCompR_mapGdh H litNat ts1 (.cons x ε) bd
              rw [hB se]
              cases evalCompRGdh H litNat ts1 (.cons se ε) bd with
              | none => rfl
              | some pb1 =>
                  rcases pb1 with ⟨sb1, wb1, ts2⟩
                  dsimp only [Option.bind]
                  by_cases h1 : RShp.le _ sb1 se = true
                  · simp only [h1, ↓reduceIte]
                  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
                    rw [hB (RShp.join _ se sb1)]
                    cases evalCompRGdh H litNat ts1 (.cons (RShp.join _ se sb1) ε) bd with
                    | none => rfl
                    | some pb2 =>
                        rcases pb2 with ⟨sb2, wb2, ts3⟩
                        dsimp only [Option.bind]
                        by_cases h2 : RShp.le _ sb2 (RShp.join _ se sb1) = true
                        · simp only [h2, ↓reduceIte]
                        · simp only [h2, Bool.false_eq_true, ↓reduceIte, REnvP.noI_toREnv]
                          cases ε.noI with
                          | false => rfl
                          | true =>
                              simp only [↓reduceIte]
                              rw [hB (RShp.bumpI 2 _ (RShp.join _ se sb1))]
  | _, _, ts, ε, .findM _ l p | _, _, ts, ε, .anyM _ l p | _, _, ts, ε, .mapM _ l p => by
      dsimp only [liftGdhComp, mapComp, evalCompR, evalCompRGdh, bind, Option.bind]
      cases popTag ts with
      | none => rfl
      | some pt =>
          rcases pt with ⟨tg, ts0⟩
          dsimp only [Option.bind]
          rw [evalExprR_mapExpr litNat ts0 ε l]
          cases evalExprRPq litNat ts0 ε l with
          | none => rfl
          | some pl =>
              rcases pl with ⟨⟨ll, sl⟩, wl, ts1⟩
              dsimp only [Option.bind]
              rw [show REnv.cons sl ε.toREnv = (REnvP.cons sl ε).toREnv from rfl,
                evalCompR_mapGdh H litNat ts1 (.cons sl ε) p]
  | _, _, ts, ε, .consumeFirstM _ l p mk => by
      dsimp only [liftGdhComp, mapComp, evalCompR, evalCompRGdh, bind, Option.bind]
      cases popTag ts with
      | none => rfl
      | some pt =>
          rcases pt with ⟨tg, ts0⟩
          dsimp only [Option.bind]
          rw [evalExprR_mapExpr litNat ts0 ε l]
          cases evalExprRPq litNat ts0 ε l with
          | none => rfl
          | some pl =>
              rcases pl with ⟨⟨ll, sl⟩, wl, ts1⟩
              dsimp only [Option.bind]
              have hP : ∀ x, evalCompR SdI H litNat ts1 (.cons x ε.toREnv)
                  (mapComp tlAuthSigDdh (liftGdhComp p)) =
                  evalCompRGdh H litNat ts1 (.cons x ε) p := fun x =>
                evalCompR_mapGdh H litNat ts1 (.cons x ε) p
              rw [hP sl]
              cases evalCompRGdh H litNat ts1 (.cons sl ε) p with
              | none => rfl
              | some pp =>
                  rcases pp with ⟨sp, wp, ts2⟩
                  dsimp only [Option.bind]
                  have hM : ∀ x, evalExprR litNat ts2 (.cons x ε.toREnv) (mapExpr mk) =
                      evalExprRPq litNat ts2 (.cons x ε) mk := fun x =>
                    evalExprR_mapExpr litNat ts2 (.cons x ε) mk
                  rw [hM sl]
                  cases evalExprRPq litNat ts2 (.cons sl ε) mk with
                  | none => rfl
                  | some pm =>
                      rcases pm with ⟨sm, wm, ts3⟩
                      dsimp only [Option.bind]
                      by_cases h1 : RShp.le _ sm sl = true
                      · simp only [h1, ↓reduceIte]
                      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
                        rw [hP (RShp.join _ sl sm)]
                        cases evalCompRGdh H litNat ts1 (.cons (RShp.join _ sl sm) ε) p with
                        | none => rfl
                        | some pp2 =>
                            rcases pp2 with ⟨sp2, wp2, ts4⟩
                            dsimp only [Option.bind]
                            rw [hM (RShp.join _ sl sm)]
  | _, _, ts, ε, .foldM _ l z f => by
      dsimp only [liftGdhComp, mapComp, evalCompR, evalCompRGdh, bind, Option.bind]
      cases popTag ts with
      | none => rfl
      | some pt =>
          rcases pt with ⟨tg, ts0⟩
          dsimp only [Option.bind]
          rw [evalExprR_mapExpr litNat ts0 ε l]
          cases evalExprRPq litNat ts0 ε l with
          | none => rfl
          | some pl =>
              rcases pl with ⟨⟨ll, sl⟩, wl, ts1⟩
              dsimp only [Option.bind]
              rw [evalExprR_mapExpr litNat ts1 ε z]
              cases evalExprRPq litNat ts1 ε z with
              | none => rfl
              | some pz =>
                  rcases pz with ⟨sz, wz, ts2⟩
                  dsimp only [Option.bind]
                  have hF : ∀ x, evalCompR SdI H litNat ts2 (.cons sl (.cons x ε.toREnv))
                      (mapComp tlAuthSigDdh (liftGdhComp f)) =
                      evalCompRGdh H litNat ts2 (.cons sl (.cons x ε)) f := fun x =>
                    evalCompR_mapGdh H litNat ts2 (.cons sl (.cons x ε)) f
                  rw [hF sz]
                  cases evalCompRGdh H litNat ts2 (.cons sl (.cons sz ε)) f with
                  | none => rfl
                  | some pf1 =>
                      rcases pf1 with ⟨sf1, wf1, ts3⟩
                      dsimp only [Option.bind]
                      by_cases h1 : RShp.le _ sf1 sz = true
                      · simp only [h1, ↓reduceIte]
                      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
                        rw [hF (RShp.join _ sz sf1)]
                        cases evalCompRGdh H litNat ts2 (.cons sl (.cons (RShp.join _ sz sf1) ε)) f with
                        | none => rfl
                        | some pf2 =>
                            rcases pf2 with ⟨sf2, wf2, ts4⟩
                            dsimp only [Option.bind]
                            by_cases h2 : RShp.le _ sf2 (RShp.join _ sz sf1) = true
                            · simp only [h2, ↓reduceIte]
                            · simp only [h2, Bool.false_eq_true, ↓reduceIte]
                              rw [show (REnv.cons sl ε.toREnv).noI = (REnvP.cons sl ε).noI from
                                REnvP.noI_toREnv (.cons sl ε)]
                              cases (REnvP.cons sl ε).noI with
                              | false => rfl
                              | true =>
                                  simp only [↓reduceIte]
                                  rw [hF (RShp.bumpI 2 _ (RShp.join _ sz sf1))]
end PqEvalDirect

section FastGdhEval
open _root_.SignalPqxdh.LegacyCosted (PSamp PTag pqGapDhIface pqSig pqxdhOps)
open Computational.Proofs.WordRAM.Compile.Auto.AbsDomain (BoolAbs OptTag SumTag)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeDomain (FuelTag WorkP pqOpEval)

private abbrev PT := Ty pqSig

@[reducible] private noncomputable def LShp (t : PT) : Type :=
  @Ty.rec pqSig (fun _ => Type)
    (fun s => match s with | .bytes _ => LinB | .u32 => Unit)
    Unit BoolAbs NatB (fun _ r => OptTag × r) (fun _ _ r1 r2 => r1 × r2)
    (fun _ _ r1 r2 => SumTag × r1 × r2) (fun _ r => NatB × r) (fun _ r => r) t

private noncomputable def lToR (t : PT) : LShp t → RShp (embedTy t) :=
  @Ty.rec pqSig (fun t => LShp t → RShp (embedTy t))
    (fun s => match s with | .bytes _ => id | .u32 => id) id id id
    (fun _ r a => (a.1, r a.2)) (fun _ _ r1 r2 a => (r1 a.1, r2 a.2))
    (fun _ _ r1 r2 a => (a.1, r1 a.2.1, r2 a.2.2)) (fun _ r a => (a.1, r a.2)) (fun _ r => r) t

private noncomputable def lOfR (t : PT) : RShp (embedTy t) → LShp t :=
  @Ty.rec pqSig (fun t => RShp (embedTy t) → LShp t)
    (fun s => match s with | .bytes _ => id | .u32 => id) id id id
    (fun _ r a => (a.1, r a.2)) (fun _ _ r1 r2 a => (r1 a.1, r2 a.2))
    (fun _ _ r1 r2 a => (a.1, r1 a.2.1, r2 a.2.2)) (fun _ r a => (a.1, r a.2)) (fun _ r => r) t

private theorem lToR_ofR (t : PT) (s : RShp (embedTy t)) : lToR t (lOfR t s) = s := by
  induction t with
  | base s0 => cases s0 <;> rfl
  | unit | bool | nat => rfl
  | opt _ ih => exact Prod.ext rfl (ih s.2)
  | prod _ _ ih1 ih2 => exact Prod.ext (ih1 s.1) (ih2 s.2)
  | sum _ _ ih1 ih2 => exact Prod.ext rfl (Prod.ext (ih1 s.2.1) (ih2 s.2.2))
  | list _ ih => exact Prod.ext rfl (ih s.2)
  | tbl _ ih => exact ih s

private theorem lOfR_toR (t : PT) (a : LShp t) : lOfR t (lToR t a) = a := by
  induction t with
  | base s0 => cases s0 <;> rfl
  | unit | bool | nat => rfl
  | opt _ ih => exact Prod.ext rfl (ih a.2)
  | prod _ _ ih1 ih2 => exact Prod.ext (ih1 a.1) (ih2 a.2)
  | sum _ _ ih1 ih2 => exact Prod.ext rfl (Prod.ext (ih1 a.2.1) (ih2 a.2.2))
  | list _ ih => exact Prod.ext rfl (ih a.2)
  | tbl _ ih => exact ih a

private noncomputable def lBot (t : PT) : LShp t :=
  @Ty.rec pqSig LShp
    (fun s => match s with | .bytes _ => LinB.const 0 | .u32 => ()) () BoolAbs.bot (NatB.const 0)
    (fun _ r => (OptTag.bot, r)) (fun _ _ r1 r2 => (r1, r2))
    (fun _ _ r1 r2 => (SumTag.bot, r1, r2)) (fun _ r => (NatB.const 0, r)) (fun _ r => r) t

private theorem lBot_toR (t : PT) : lToR t (lBot t) = RShp.bot (embedTy t) := by
  induction t with
  | base s => cases s <;> rfl
  | unit | bool | nat => rfl
  | opt _ ih => exact Prod.ext rfl ih
  | prod _ _ ih1 ih2 => exact Prod.ext ih1 ih2
  | sum _ _ ih1 ih2 => exact Prod.ext rfl (Prod.ext ih1 ih2)
  | list _ ih => exact Prod.ext rfl ih
  | tbl _ ih => exact ih

private noncomputable def lBumpI (k : ℕ) (t : PT) : LShp t → LShp t :=
  @Ty.rec pqSig (fun t => LShp t → LShp t)
    (fun s => match s with | .bytes _ => id | .u32 => id) id id (NatB.bumpI k)
    (fun _ r a => (a.1, r a.2)) (fun _ _ r1 r2 a => (r1 a.1, r2 a.2))
    (fun _ _ r1 r2 a => (a.1, r1 a.2.1, r2 a.2.2)) (fun _ r a => (NatB.bumpI k a.1, r a.2)) (fun _ r => r) t

private theorem lBumpI_toR (k : ℕ) (t : PT) (a : LShp t) :
    lToR t (lBumpI k t a) = RShp.bumpI k (embedTy t) (lToR t a) := by
  induction t with
  | base s => cases s <;> rfl
  | unit | bool | nat => rfl
  | opt _ ih => exact Prod.ext rfl (ih a.2)
  | prod _ _ ih1 ih2 => exact Prod.ext (ih1 a.1) (ih2 a.2)
  | sum _ _ ih1 ih2 => exact Prod.ext rfl (Prod.ext (ih1 a.2.1) (ih2 a.2.2))
  | list _ ih => exact Prod.ext rfl (ih a.2)
  | tbl _ ih => exact ih a

private noncomputable def lCollapseI (tg : FuelTag) (t : PT) : LShp t → LShp t :=
  @Ty.rec pqSig (fun t => LShp t → LShp t)
    (fun s => match s with | .bytes _ => id | .u32 => id) id id (FuelTag.collapseI tg)
    (fun _ r a => (a.1, r a.2)) (fun _ _ r1 r2 a => (r1 a.1, r2 a.2))
    (fun _ _ r1 r2 a => (a.1, r1 a.2.1, r2 a.2.2)) (fun _ r a => (FuelTag.collapseI tg a.1, r a.2)) (fun _ r => r) t

private theorem lCollapseI_toR (tg : FuelTag) (t : PT) (a : LShp t) :
    lToR t (lCollapseI tg t a) = RShp.collapseI tg (embedTy t) (lToR t a) := by
  induction t with
  | base s => cases s <;> rfl
  | unit | bool | nat => rfl
  | opt _ ih => exact Prod.ext rfl (ih a.2)
  | prod _ _ ih1 ih2 => exact Prod.ext (ih1 a.1) (ih2 a.2)
  | sum _ _ ih1 ih2 => exact Prod.ext rfl (Prod.ext (ih1 a.2.1) (ih2 a.2.2))
  | list _ ih => exact Prod.ext rfl (ih a.2)
  | tbl _ ih => exact ih a

private def fMax (a b : ℕ) : ℕ := match Nat.ble a b with | true => b | false => a
private def fMin (a b : ℕ) : ℕ := match Nat.ble a b with | true => a | false => b

private theorem fMax_eq (a b : ℕ) : fMax a b = max a b := by
  unfold fMax; by_cases h : a ≤ b
  · rw [Nat.ble_eq.mpr h]; exact (Nat.max_eq_right h).symm
  · have hf : Nat.ble a b = false := by cases hb : Nat.ble a b; rfl; exact absurd (Nat.ble_eq.mp hb) h
    rw [hf]; exact (Nat.max_eq_left (Nat.le_of_not_ge h)).symm

private theorem fMin_eq (a b : ℕ) : fMin a b = min a b := by
  unfold fMin; by_cases h : a ≤ b
  · rw [Nat.ble_eq.mpr h]; exact (Nat.min_eq_left h).symm
  · have hf : Nat.ble a b = false := by cases hb : Nat.ble a b; rfl; exact absurd (Nat.ble_eq.mp hb) h
    rw [hf]; exact (Nat.min_eq_right (Nat.le_of_not_ge h)).symm

private def fLinAdd (a b : LinB) : LinB := ⟨Nat.add a.c b.c, Nat.add a.aM b.aM⟩
private def fNatAdd (a b : NatB) : NatB := ⟨Nat.add a.c b.c, Nat.add a.aI b.aI, Nat.add a.aN b.aN⟩
private def fNatSmul (k : ℕ) (a : NatB) : NatB := ⟨Nat.mul k a.c, Nat.mul k a.aI, Nat.mul k a.aN⟩
private def fWorkAdd (a b : WorkP) : WorkP :=
  ⟨Nat.add a.c0 b.c0, Nat.add a.cM b.cM, Nat.add a.cOn b.cOn, Nat.add a.cOnM b.cOnM,
   Nat.add a.cOn2 b.cOn2, Nat.add a.cRo b.cRo, Nat.add a.cRoM b.cRoM, Nat.add a.cCap b.cCap,
   Nat.add a.cCapM b.cCapM⟩
private def fWorkSmul (k : ℕ) (a : WorkP) : WorkP :=
  ⟨Nat.mul k a.c0, Nat.mul k a.cM, Nat.mul k a.cOn, Nat.mul k a.cOnM,
   Nat.mul k a.cOn2, Nat.mul k a.cRo, Nat.mul k a.cRoM, Nat.mul k a.cCap, Nat.mul k a.cCapM⟩
private theorem fWorkAdd_eq (a b : WorkP) : fWorkAdd a b = a.add b := rfl
private theorem fWorkSmul_eq (k : ℕ) (a : WorkP) : fWorkSmul k a = a.smul k := rfl

private theorem beq0_iff (a : ℕ) : (Nat.beq a 0 = true) ↔ a = 0 := Nat.beq_eq.to_iff
private theorem fLe_raw (a b : ℕ) : (Nat.ble a b = true) ↔ a ≤ b := Nat.ble_eq.to_iff
private theorem nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
private theorem nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
private theorem nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl
private theorem matchBool_eq_if {α : Type} (c : Bool) (t e : α) :
    (match c with | true => t | false => e) = (if c = true then t else e) := by cases c <;> rfl
private theorem matchBool_none {α : Type} (c : Bool) (t : Option α) :
    (match c with | false => none | true => t) = (if c = true then t else none) := by cases c <;> rfl
private theorem matchBool_and (a b : Bool) : (match a with | true => b | false => false) = (a && b) := by
  cases a <;> rfl
private theorem matchBool_and' (a b : Bool) : (match a with | false => false | true => b) = (a && b) := by
  cases a <;> rfl
private theorem matchBool_and_true (a b : Bool) :
    ((match a with | true => b | false => false) = true) ↔ (a = true ∧ b = true) := by cases a <;> simp
private theorem matchBool_and_true' (a b : Bool) :
    ((match a with | false => false | true => b) = true) ↔ (a = true ∧ b = true) := by cases a <;> simp
private theorem matchBool_or_true (a b : Bool) :
    ((match a with | true => true | false => b) = true) ↔ (a = true ∨ b = true) := by cases a <;> simp
private theorem optGuard2 {α : Type} (b1 b2 : Bool) (v : α) :
    (match b1 with | false => none | true => match b2 with | false => none | true => some v) =
    (if b1 = true then if b2 = true then some v else none else none) := by cases b1 <;> cases b2 <;> rfl
private theorem optGuard3 {α : Type} (b1 b2 b3 : Bool) (v : α) :
    (match b1 with | false => none | true => match b2 with | false => none | true => match b3 with | false => none | true => some v) =
    (if b1 = true then if (b2 && b3) = true then some v else none else none) := by
  cases b1 <;> cases b2 <;> cases b3 <;> rfl

private def fLinJoinCond (a b : LinB) : Bool :=
  match Nat.beq a.aM 0 with
  | true => Nat.ble (Nat.add b.c (Nat.mul 1048576 b.aM)) a.c
  | false => false

private def fLinJoin (a b : LinB) : LinB :=
  match fLinJoinCond a b with
  | true => a
  | false => match fLinJoinCond b a with | true => b | false => ⟨fMax a.c b.c, fMax a.aM b.aM⟩

private theorem fLinJoinCond_eq (a b : LinB) :
    fLinJoinCond a b = decide (a.aM = 0 ∧ b.c + b.aM * 2 ^ 20 ≤ a.c) := by
  apply Bool.eq_iff_iff.mpr
  simp only [fLinJoinCond, matchBool_and_true, beq0_iff, fLe_raw, nat_add_eq, nat_mul_eq,
    Nat.mul_comm 1048576 b.aM, decide_eq_true_eq, show (2 : ℕ) ^ 20 = 1048576 from rfl]

private theorem fLinJoin_eq (a b : LinB) : fLinJoin a b = a.join b := by
  unfold fLinJoin LinB.join
  rw [fLinJoinCond_eq, fLinJoinCond_eq, fMax_eq, fMax_eq]
  by_cases h1 : a.aM = 0 ∧ b.c + b.aM * 2 ^ 20 ≤ a.c
  · rw [decide_eq_true h1]; exact (ite_eq_left_iff.mpr fun hc => absurd h1 hc).symm
  · rw [decide_eq_false h1]
    refine Eq.trans ?_ (ite_eq_right_iff.mpr fun hc => absurd hc h1).symm
    by_cases h2 : b.aM = 0 ∧ a.c + a.aM * 2 ^ 20 ≤ b.c
    · rw [decide_eq_true h2]; exact (ite_eq_left_iff.mpr fun hc => absurd h2 hc).symm
    · rw [decide_eq_false h2]; exact (ite_eq_right_iff.mpr fun hc => absurd hc h2).symm

private def fLinLe (a b : LinB) : Bool :=
  match Nat.ble a.c b.c with | true => Nat.ble a.aM b.aM | false => false

private theorem fLinLe_eq (a b : LinB) : fLinLe a b = a.le b := by
  apply Bool.eq_iff_iff.mpr
  simp only [fLinLe, LinB.le, matchBool_and_true, Bool.and_eq_true, fLe_raw, decide_eq_true_eq]

private def fLinPick (a b : LinB) : LinB :=
  match Nat.ble (Nat.add a.aM 1) b.aM with
  | true => a
  | false => match Nat.ble (Nat.add b.aM 1) a.aM with
      | true => b
      | false => match Nat.ble a.c b.c with | true => a | false => b

private theorem fLinPick_eq (a b : LinB) : fLinPick a b = a.pick b := by
  unfold fLinPick LinB.pick; simp only [matchBool_eq_if, fLe_raw, nat_add_eq]
  split_ifs <;> first | rfl | omega

private def fLinFitsOk (b : LinB) : Bool :=
  match Nat.ble b.c 16777216 with | true => Nat.ble b.aM 16 | false => false

private theorem fLinFitsOk_eq (b : LinB) : fLinFitsOk b = b.fitsOk := by
  apply Bool.eq_iff_iff.mpr
  simp only [fLinFitsOk, LinB.fitsOk, matchBool_and_true, Bool.and_eq_true, fLe_raw, decide_eq_true_eq,
    show (2 : ℕ) ^ 24 = 16777216 from rfl]

private def fNatJoin (a b : NatB) : NatB := ⟨fMax a.c b.c, fMax a.aI b.aI, fMax a.aN b.aN⟩
private theorem fNatJoin_eq (a b : NatB) : fNatJoin a b = a.join b := by
  unfold fNatJoin NatB.join; simp only [fMax_eq]

private def fNatLe (a b : NatB) : Bool :=
  match Nat.ble a.c b.c with
  | true => match Nat.ble a.aI b.aI with | true => Nat.ble a.aN b.aN | false => false
  | false => false

private theorem fNatLe_eq (a b : NatB) : fNatLe a b = a.le b := by
  apply Bool.eq_iff_iff.mpr
  simp only [fNatLe, NatB.le, matchBool_and_true, Bool.and_eq_true, fLe_raw, decide_eq_true_eq, and_assoc]

private def fNatLeStep (a b : NatB) : Bool :=
  match Nat.ble a.c (Nat.add b.c b.aI) with
  | true => match Nat.ble a.aI b.aI with | true => Nat.ble a.aN b.aN | false => false
  | false => false

private theorem fNatLeStep_eq (a b : NatB) : fNatLeStep a b = a.leStep b := by
  apply Bool.eq_iff_iff.mpr
  simp only [fNatLeStep, NatB.leStep, matchBool_and_true, Bool.and_eq_true, fLe_raw, nat_add_eq,
    decide_eq_true_eq, and_assoc]

private def fNatBumpDiff (s a : NatB) : NatB :=
  match fNatLe s a with
  | true => a
  | false => ⟨a.c, Nat.add a.aI (fMin 2 (fMax 1 (Nat.sub s.c a.c))), a.aN⟩

private theorem fNatBumpDiff_eq (s a : NatB) : fNatBumpDiff s a = NatB.bumpDiff s a := by
  unfold fNatBumpDiff NatB.bumpDiff NatB.bumpI; rw [fNatLe_eq, fMin_eq, fMax_eq]; cases s.le a <;> rfl

private def fNatFitsOk (b : NatB) : Bool :=
  match (match Nat.beq b.aI 0 with
    | true => match Nat.beq b.aN 0 with
      | true => Nat.ble (Nat.add b.c 1) 18446744073709551616
      | false => false
    | false => false) with
  | true => true
  | false =>
      match Nat.ble b.c 8589934592 with
      | true => match Nat.ble b.aI 5000 with | true => Nat.ble b.aN 10000 | false => false
      | false => false

private theorem fNatFitsOk_eq (b : NatB) : fNatFitsOk b = b.fitsOk := by
  apply Bool.eq_iff_iff.mpr
  simp only [fNatFitsOk, NatB.fitsOk, matchBool_or_true, matchBool_and_true, Bool.or_eq_true,
    Bool.and_eq_true, beq0_iff, fLe_raw, nat_add_eq, decide_eq_true_eq,
    show (2 : ℕ) ^ 64 = 18446744073709551616 from rfl,
    show (2 : ℕ) ^ 33 = 8589934592 from rfl]
  omega

private def fWorkJoin (a b : WorkP) : WorkP :=
  ⟨fMax a.c0 b.c0, fMax a.cM b.cM, fMax a.cOn b.cOn, fMax a.cOnM b.cOnM, fMax a.cOn2 b.cOn2,
   fMax a.cRo b.cRo, fMax a.cRoM b.cRoM, fMax a.cCap b.cCap, fMax a.cCapM b.cCapM⟩

private theorem fWorkJoin_eq (a b : WorkP) : fWorkJoin a b = a.join b := by
  unfold fWorkJoin WorkP.join; simp only [fMax_eq]

private def fWorkMulTag : FuelTag → WorkP → Option WorkP
  | .const k, p => some (fWorkSmul k p)
  | .kOn m c, p =>
      match Nat.beq p.cOnM 0 with
      | false => none
      | true =>
        match Nat.beq p.cOn2 0 with
        | false => none
        | true =>
          match Nat.beq p.cRo 0 with
          | false => none
          | true =>
            match Nat.beq p.cRoM 0 with
            | false => none
            | true =>
              match Nat.beq p.cCap 0 with
              | false => none
              | true =>
                match Nat.beq p.cCapM 0 with
                | false => none
                | true =>
                  some (fWorkAdd (fWorkSmul c p) ⟨0, 0, Nat.mul m p.c0, Nat.mul m p.cM, Nat.mul m p.cOn, 0, 0, 0, 0⟩)
  | .kRo m c, p =>
      match Nat.beq p.cOn 0 with
      | false => none
      | true =>
        match Nat.beq p.cOnM 0 with
        | false => none
        | true =>
          match Nat.beq p.cOn2 0 with
          | false => none
          | true =>
            match Nat.beq p.cRo 0 with
            | false => none
            | true =>
              match Nat.beq p.cRoM 0 with
              | false => none
              | true =>
                match Nat.beq p.cCap 0 with
                | false => none
                | true =>
                  match Nat.beq p.cCapM 0 with
                  | false => none
                  | true =>
                    some (fWorkAdd (fWorkSmul c p) ⟨0, 0, 0, 0, 0, Nat.mul m p.c0, Nat.mul m p.cM, 0, 0⟩)
  | .kCap, p =>
      match Nat.beq p.cOn 0 with
      | false => none
      | true =>
        match Nat.beq p.cOnM 0 with
        | false => none
        | true =>
          match Nat.beq p.cOn2 0 with
          | false => none
          | true =>
            match Nat.beq p.cRo 0 with
            | false => none
            | true =>
              match Nat.beq p.cRoM 0 with
              | false => none
              | true =>
                match Nat.beq p.cCap 0 with
                | false => none
                | true =>
                  match Nat.beq p.cCapM 0 with
                  | false => none
                  | true =>
                    some ⟨0, 0, 0, 0, 0, 0, 0, p.c0, p.cM⟩

private theorem fWorkMulTag_eq (tg : FuelTag) (p : WorkP) : fWorkMulTag tg p = WorkP.mulTag tg p := by
  cases tg with
  | const k => rfl
  | kOn m c | kRo m c =>
      unfold fWorkMulTag WorkP.mulTag
      simp only [matchBool_none, beq0_iff, fWorkAdd_eq, fWorkSmul_eq]
      split_ifs <;> first | rfl | (exfalso; simp_all)
  | kCap =>
      unfold fWorkMulTag WorkP.mulTag
      simp only [matchBool_none, beq0_iff]
      split_ifs <;> first | rfl | (exfalso; simp_all)

private def fPbIo (s : LinB) : LinB :=
  ⟨Nat.add (Nat.div (Nat.add s.c 62) 32) 1, Nat.div (Nat.add s.aM 31) 32⟩

private noncomputable def fLegOpEval :
    (o : pqxdhOps.Op) → LShp (pqxdhOps.dom o) → Option (LShp (pqxdhOps.cod o) × WorkP)
  | .inl (.lit w v), _ =>
      let n := v.length
      match Nat.ble n 36 with
      | false => none
      | true =>
        match Nat.ble n 16777216 with
        | false => none
        | true =>
          let ib := fPbIo ⟨n, 0⟩
          match fLinFitsOk ib with
          | false => none
          | true =>
            some (⟨n, 0⟩, ⟨Nat.add (Nat.mul 1377 (Nat.add w.val n)) (Nat.mul 1377 (Nat.add 1 ib.c)),
              Nat.mul 1377 ib.aM, 0, 0, 0, 0, 0, 0, 0⟩)
  | .inl (.cat _ _), (a, b) =>
      let s' := fLinAdd a b
      match fLinFitsOk s' with
      | false => none
      | true =>
        let ia1 := fPbIo a; let ia2 := fPbIo b; let ib := fPbIo s'
        match fLinFitsOk ⟨Nat.add (Nat.add 1 ia1.c) ia2.c, Nat.add ia1.aM ia2.aM⟩ with
        | false => none
        | true =>
          match fLinFitsOk ib with
          | false => none
          | true =>
            some (s', ⟨Nat.add (Nat.mul 38 s'.c) 66, Nat.mul 38 s'.aM, 0, 0, 0, 0, 0, 0, 0⟩)
  | .inl (.cons _ _), a =>
      let s' : LinB := ⟨Nat.add a.c 1, a.aM⟩
      match fLinFitsOk s' with
      | false => none
      | true =>
        match fLinFitsOk (fPbIo a) with
        | false => none
        | true =>
          match fLinFitsOk (fPbIo s') with
          | false => none
          | true =>
            some (s', ⟨Nat.add (Nat.mul 38 a.c) 66, Nat.mul 38 a.aM, 0, 0, 0, 0, 0, 0, 0⟩)
  | .inl (.widen _ _), a =>
      match fLinFitsOk a with
      | false => none
      | true =>
        match fLinFitsOk (fPbIo a) with | false => none | true => some (a, ⟨6, 0, 0, 0, 0, 0, 0, 0, 0⟩)
  | .inl (.takeK _ k), a =>
      let s' : LinB := ⟨k.val, 0⟩
      match fLinFitsOk s' with
      | false => none
      | true =>
        match fLinFitsOk (fPbIo a) with
        | false => none
        | true =>
          match fLinFitsOk (fPbIo s') with
          | false => none
          | true =>
            some (s', ⟨Nat.add (Nat.mul 38 a.c) 66, Nat.mul 38 a.aM, 0, 0, 0, 0, 0, 0, 0⟩)
  | .inl (.take w), (_, a) =>
      match fLinFitsOk a with
      | false => none
      | true =>
        let ia0 := fPbIo a; let ia : LinB := ⟨Nat.add 2 ia0.c, ia0.aM⟩
        match fLinFitsOk ia with
        | false => none
        | true =>
          match fLinFitsOk ia0 with
          | false => none
          | true =>
            some (a, ⟨Nat.add (Nat.mul 1377 (Nat.add w.val 1)) (Nat.mul 1377 (Nat.add ia.c ia0.c)),
              Nat.mul 1377 (Nat.add ia.aM ia0.aM), 0, 0, 0, 0, 0, 0, 0⟩)
  | .inl (.drop _), (_, a) =>
      match fLinFitsOk a with
      | false => none
      | true =>
        let ia0 := fPbIo a
        match fLinFitsOk ⟨Nat.add 2 ia0.c, ia0.aM⟩ with
        | false => none
        | true =>
          match fLinFitsOk ia0 with
          | false => none
          | true =>
            some (a, ⟨Nat.add (Nat.mul 38 a.c) 66, Nat.mul 38 a.aM, 0, 0, 0, 0, 0, 0, 0⟩)
  | .inl (.len _), a =>
      let s' : NatB := ⟨Nat.add a.c (Nat.mul 1048576 a.aM), 0, 0⟩
      match fNatFitsOk s' with
      | false => none
      | true =>
        match fLinFitsOk (fPbIo a) with | false => none | true => some (s', ⟨13, 0, 0, 0, 0, 0, 0, 0, 0⟩)
  | .inl (.eq _ _), (a, b) =>
      let ia1 := fPbIo a; let ia2 := fPbIo b
      match fLinFitsOk ⟨Nat.add (Nat.add 1 ia1.c) ia2.c, Nat.add ia1.aM ia2.aM⟩ with
      | false => none
      | true =>
        let p := fLinPick a b
        some (BoolAbs.top, ⟨Nat.mul 139 (Nat.add (Nat.div p.c 64) 2), Nat.mul 3 p.aM, 0, 0, 0, 0, 0, 0, 0⟩)
  | .inl .varint, _ => some (⟨193, 0⟩, ⟨26163, 0, 0, 0, 0, 0, 0, 0, 0⟩)
  | .inr (.lit _), _ => some ((), ⟨4131, 0, 0, 0, 0, 0, 0, 0, 0⟩)
  | .inr .ofNat, _ => some ((), ⟨16, 0, 0, 0, 0, 0, 0, 0, 0⟩)
  | .inr .toNat, _ => some (⟨4294967295, 0, 0⟩, ⟨46818, 0, 0, 0, 0, 0, 0, 0, 0⟩)
  | .inr .eq, _ => some (BoolAbs.top, ⟨6885, 0, 0, 0, 0, 0, 0, 0, 0⟩)

private theorem optMap_id_of {α : Type} {x y : Option α} (h : x = y) : x.map id = y := by
  cases x <;> exact h

private theorem optMap_id_apply {α β : Type} {f : α → Option β} {x : Option β} {a : α}
    (h : x = f a) : x.map id = f a := by
  cases x <;> exact h

private theorem some_eq_ite_true {α : Type} {c : Bool} (hc : c = true) (v : α) :
    some v = (if c = true then some v else none) := by
  rw [hc]; rfl

private theorem match1_eq_ite {α : Type} {b c : Bool} (h : b = c) {v w : α} (hv : v = w) :
    (match (generalizing := false) b with | false => none | true => some v) = (if c = true then some w else none) := by
  subst h; subst hv; cases b <;> rfl

private theorem match1t_eq_ite {α : Type} {b c : Bool} (h : b = c) {v w : α} (hv : v = w) :
    (match (generalizing := false) b with | true => some v | false => none) = (if c = true then some w else none) := by
  subst h; subst hv; cases b <;> rfl

private theorem match2_eq_ite {α : Type} {b1 b2 c1 c2 : Bool} (h1 : b1 = c1) (h2 : b2 = c2) {v w : α} (hv : v = w) :
    (match (generalizing := false) b1 with | false => none | true => match (generalizing := false) b2 with | false => none | true => some v) =
    (if (c1 && c2) = true then some w else none) := by
  subst h1; subst h2; subst hv; cases b1 <;> cases b2 <;> rfl

private theorem match2_ite2 {α : Type} {b1 b2 c1 c2 : Bool} (h1 : b1 = c1) (h2 : b2 = c2) (v : α) :
    (match (generalizing := false) b1 with | false => none | true => match (generalizing := false) b2 with | false => none | true => some v) =
    (if c1 = true then if c2 = true then some v else none else none) := by
  subst h1; subst h2; cases b1 <;> cases b2 <;> rfl

private theorem match3_eq_ite {α : Type} {b1 b2 b3 c1 c2 c3 : Bool}
    (h1 : b1 = c1) (h2 : b2 = c2) (h3 : b3 = c3) (v : α) :
    (match (generalizing := false) b1 with | false => none | true => match (generalizing := false) b2 with | false => none | true => match (generalizing := false) b3 with | false => none | true => some v) =
    (if c1 = true then if (c2 && c3) = true then some v else none else none) := by
  subst h1; subst h2; subst h3; cases b1 <;> cases b2 <;> cases b3 <;> rfl

private theorem fLegOpEval_eq (o : pqxdhOps.Op) (a : LShp (pqxdhOps.dom o)) :
    (fLegOpEval o a).map (fun r => (lToR _ r.1, r.2)) = evalPqOp o (lToR _ a) := by
  have hFit1 : LinB.fitsOk ⟨1, 0⟩ = true := by rw [← fLinFitsOk_eq]; rfl
  rcases o with o | o
  · cases o with
    | lit w v =>
        dsimp only [fLegOpEval, evalPqOp, lToR, id, pqOpEval, PqAuthRegimeDomain.pqOpOut,
          PqAuthRegimeDomain.pqOpWork, PqAuthRegimeDomain.ioCapR, PqAuthRegimeDomain.baseIoCap,
          RShp.capsOk, PqAuthRegimeDomain.BaseShp.capsOk,
          Computational.Proofs.WordRAM.Compile.PqAuthMFTable.pqAuthMFOpB,
          Computational.Proofs.WordRAM.Compile.PqMFTable.pqMFOpB,
          Computational.Proofs.WordRAM.Compile.PqAuthMFTable.pqAuthExtraOpB,
          Computational.Proofs.WordRAM.Compile.PqMFTable.pqLitK, LinB.const, WorkP.lin,
          pqAtomicOps, _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.cost,
          bind, Option.bind, Bool.or_false]
        have h0 : fPbIo ⟨v.length, 0⟩ = ⟨(v.length + 62) / 32 + 1, 0⟩ := by unfold fPbIo; simp [nat_div_eq]
        have h1 : Nat.ble v.length 36 = decide (v.length ≤ 36) := by
          apply Bool.eq_iff_iff.mpr; simp only [Nat.ble_eq, decide_eq_true_eq]
        have h2 : Nat.ble v.length 16777216 = LinB.fitsOk ⟨v.length, 0⟩ := by
          rw [← fLinFitsOk_eq]; unfold fLinFitsOk; cases Nat.ble v.length 16777216 <;> rfl
        have h4 : (0 + 31) / 32 = 0 := rfl
        simp only [fLinFitsOk_eq, h0, h1, h2, hFit1, h4, nat_add_eq, nat_mul_eq, Bool.or_false, Bool.true_and]
        cases decide (v.length ≤ 36) <;> cases LinB.fitsOk ⟨v.length, 0⟩ <;>
          cases LinB.fitsOk ⟨(v.length + 62) / 32 + 1, 0⟩ <;> rfl
    | cat m n =>
        refine optMap_id_apply (f := evalPqOp (.inl (.cat m n))) (a := a) ?_
        rcases a with ⟨⟨ac, am⟩, ⟨bc, bm⟩⟩
        dsimp only [fLegOpEval, evalPqOp, pqOpEval, PqAuthRegimeDomain.pqOpOut,
          PqAuthRegimeDomain.pqOpWork, PqAuthRegimeDomain.ioCapR, PqAuthRegimeDomain.baseIoCap,
          RShp.capsOk, PqAuthRegimeDomain.BaseShp.capsOk,
          Computational.Proofs.WordRAM.Compile.PqAuthMFTable.pqAuthMFOpB,
          Computational.Proofs.WordRAM.Compile.PqMFTable.pqMFOpB, WorkP.lin, LinB.add, fLinAdd,
          bind, Option.bind]
        simp only [fLinFitsOk_eq, fPbIo, nat_add_eq, nat_mul_eq, nat_div_eq, Bool.true_or, ↓reduceIte]
        exact match3_eq_ite rfl rfl rfl _
    | cons b w =>
        refine optMap_id_apply (f := evalPqOp (.inl (.cons b w))) (a := a) ?_
        rcases a with ⟨ac, am⟩
        dsimp only [fLegOpEval, evalPqOp, pqOpEval, PqAuthRegimeDomain.pqOpOut,
          PqAuthRegimeDomain.pqOpWork, PqAuthRegimeDomain.ioCapR, PqAuthRegimeDomain.baseIoCap,
          RShp.capsOk, PqAuthRegimeDomain.BaseShp.capsOk,
          Computational.Proofs.WordRAM.Compile.PqAuthMFTable.pqAuthMFOpB,
          Computational.Proofs.WordRAM.Compile.PqMFTable.pqMFOpB, WorkP.lin, bind, Option.bind]
        simp only [fLinFitsOk_eq, fPbIo, nat_add_eq, nat_mul_eq, nat_div_eq, Bool.true_or, ↓reduceIte]
        exact match3_eq_ite rfl rfl rfl _
    | widen w d =>
        refine optMap_id_apply (f := evalPqOp (.inl (.widen w d))) (a := a) ?_
        rcases a with ⟨ac, am⟩
        dsimp only [fLegOpEval, evalPqOp, pqOpEval, PqAuthRegimeDomain.pqOpOut,
          PqAuthRegimeDomain.pqOpWork, PqAuthRegimeDomain.ioCapR, PqAuthRegimeDomain.baseIoCap,
          RShp.capsOk, PqAuthRegimeDomain.BaseShp.capsOk,
          Computational.Proofs.WordRAM.Compile.PqAuthMFTable.pqAuthMFOpB,
          Computational.Proofs.WordRAM.Compile.PqMFTable.pqMFOpB, WorkP.const, bind, Option.bind]
        simp only [fLinFitsOk_eq, fPbIo, nat_add_eq, nat_div_eq, Bool.true_or, ↓reduceIte, Bool.and_self]
        exact match2_ite2 rfl rfl _
    | takeK w k =>
        refine optMap_id_apply (f := evalPqOp (.inl (.takeK w k))) (a := a) ?_
        rcases a with ⟨ac, am⟩
        dsimp only [fLegOpEval, evalPqOp, pqOpEval, PqAuthRegimeDomain.pqOpOut,
          PqAuthRegimeDomain.pqOpWork, PqAuthRegimeDomain.ioCapR, PqAuthRegimeDomain.baseIoCap,
          RShp.capsOk, PqAuthRegimeDomain.BaseShp.capsOk,
          Computational.Proofs.WordRAM.Compile.PqAuthMFTable.pqAuthMFOpB,
          Computational.Proofs.WordRAM.Compile.PqMFTable.pqMFOpB, LinB.const, WorkP.lin, bind, Option.bind]
        simp only [fLinFitsOk_eq, fPbIo, nat_add_eq, nat_mul_eq, nat_div_eq, Bool.true_or, ↓reduceIte]
        exact match3_eq_ite rfl rfl rfl _
    | take w =>
        refine optMap_id_apply (f := evalPqOp (.inl (.take w))) (a := a) ?_
        rcases a with ⟨_, ⟨ac, am⟩⟩
        dsimp only [fLegOpEval, evalPqOp, pqOpEval, PqAuthRegimeDomain.pqOpOut,
          PqAuthRegimeDomain.pqOpWork, PqAuthRegimeDomain.ioCapR, PqAuthRegimeDomain.baseIoCap,
          RShp.capsOk, PqAuthRegimeDomain.BaseShp.capsOk,
          Computational.Proofs.WordRAM.Compile.PqAuthMFTable.pqAuthMFOpB,
          Computational.Proofs.WordRAM.Compile.PqMFTable.pqMFOpB, WorkP.lin,
          pqAtomicOps, _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.cost,
          bind, Option.bind]
        simp only [fLinFitsOk_eq, fPbIo, nat_add_eq, nat_mul_eq, nat_div_eq, Nat.zero_add, Bool.true_or, ↓reduceIte]
        exact match3_eq_ite rfl rfl rfl _
    | drop w =>
        refine optMap_id_apply (f := evalPqOp (.inl (.drop w))) (a := a) ?_
        rcases a with ⟨_, ⟨ac, am⟩⟩
        dsimp only [fLegOpEval, evalPqOp, pqOpEval, PqAuthRegimeDomain.pqOpOut,
          PqAuthRegimeDomain.pqOpWork, PqAuthRegimeDomain.ioCapR, PqAuthRegimeDomain.baseIoCap,
          RShp.capsOk, PqAuthRegimeDomain.BaseShp.capsOk,
          Computational.Proofs.WordRAM.Compile.PqAuthMFTable.pqAuthMFOpB,
          Computational.Proofs.WordRAM.Compile.PqMFTable.pqMFOpB, WorkP.lin, bind, Option.bind]
        simp only [fLinFitsOk_eq, fPbIo, nat_add_eq, nat_mul_eq, nat_div_eq, Nat.zero_add, Bool.true_or, ↓reduceIte]
        exact match3_eq_ite rfl rfl rfl _
    | len w =>
        refine optMap_id_apply (f := evalPqOp (.inl (.len w))) (a := a) ?_
        have hOp : Computational.Proofs.WordRAM.Compile.PqAuthMFTable.pqAuthMFOpB (.pbytesLen w) = true := by
          simp [Computational.Proofs.WordRAM.Compile.PqAuthMFTable.pqAuthMFOpB,
            Computational.Proofs.WordRAM.Compile.PqMFTable.pqMFOpB]
        have hOut : PqAuthRegimeDomain.pqOpOut (.pbytesLen w) a = some ⟨Nat.add a.c (Nat.mul 1048576 a.aM), 0, 0⟩ := by
          dsimp only [PqAuthRegimeDomain.pqOpOut, NatB.const]; congr 1; congr 1
          have hpow : (2 : ℕ) ^ 20 = 1048576 := by norm_num
          rw [Nat.mul_comm a.aM (2 ^ 20), hpow]; rfl
        dsimp only [fLegOpEval, evalPqOp]
        unfold pqOpEval
        rw [hOp, hOut]
        dsimp only [bind, Option.bind, ↓reduceIte, RShp.capsOk, PqAuthRegimeDomain.ioCapR,
          PqAuthRegimeDomain.baseIoCap, PqAuthRegimeDomain.pqOpWork, WorkP.const]
        have hIo : fLinFitsOk (fPbIo a) = (LinB.fitsOk (fPbIo a) && LinB.fitsOk ⟨1, 0⟩) := by
          rw [fLinFitsOk_eq, hFit1, Bool.and_true]
        exact match2_ite2 (fNatFitsOk_eq _) hIo _
    | eq m n =>
        refine optMap_id_apply (f := evalPqOp (.inl (.eq m n))) (a := a) ?_
        rcases a with ⟨⟨ac, am⟩, ⟨bc, bm⟩⟩
        dsimp only [fLegOpEval, evalPqOp, pqOpEval, PqAuthRegimeDomain.pqOpOut,
          PqAuthRegimeDomain.pqOpWork, PqAuthRegimeDomain.ioCapR, PqAuthRegimeDomain.baseIoCap,
          RShp.capsOk, Computational.Proofs.WordRAM.Compile.PqAuthMFTable.pqAuthMFOpB,
          Computational.Proofs.WordRAM.Compile.PqMFTable.pqMFOpB, WorkP.lin, bind, Option.bind]
        simp only [fLinFitsOk_eq, fLinPick_eq, fPbIo, hFit1, nat_add_eq, nat_mul_eq, nat_div_eq,
          Bool.true_or, ↓reduceIte, Bool.and_true]
        exact match1_eq_ite rfl rfl
    | varint =>
        dsimp only [fLegOpEval, evalPqOp, lToR, id, pqOpEval, PqAuthRegimeDomain.pqOpOut,
          PqAuthRegimeDomain.pqOpWork, PqAuthRegimeDomain.ioCapR, PqAuthRegimeDomain.baseIoCap,
          RShp.capsOk, PqAuthRegimeDomain.BaseShp.capsOk,
          Computational.Proofs.WordRAM.Compile.PqAuthMFTable.pqAuthMFOpB,
          Computational.Proofs.WordRAM.Compile.PqMFTable.pqMFOpB,
          Computational.Proofs.WordRAM.Compile.PqAuthMFTable.pqAuthExtraOpB,
          LinB.const, WorkP.const, bind, Option.bind]
        simp only [← fLinFitsOk_eq]; rfl
  · cases o with
    | lit _ | ofNat | eq =>
        dsimp only [fLegOpEval, evalPqOp, lToR, id, pqOpEval, PqAuthRegimeDomain.pqOpOut,
          PqAuthRegimeDomain.pqOpWork, PqAuthRegimeDomain.ioCapR, PqAuthRegimeDomain.baseIoCap,
          RShp.capsOk, PqAuthRegimeDomain.BaseShp.capsOk,
          Computational.Proofs.WordRAM.Compile.PqAuthMFTable.pqAuthMFOpB,
          Computational.Proofs.WordRAM.Compile.PqMFTable.pqMFOpB, WorkP.const, bind, Option.bind]
        simp only [← fLinFitsOk_eq]; rfl
    | toNat =>
        dsimp only [fLegOpEval, evalPqOp, lToR, id, pqOpEval, PqAuthRegimeDomain.pqOpOut,
          PqAuthRegimeDomain.pqOpWork, PqAuthRegimeDomain.ioCapR, PqAuthRegimeDomain.baseIoCap,
          RShp.capsOk, Computational.Proofs.WordRAM.Compile.PqAuthMFTable.pqAuthMFOpB,
          Computational.Proofs.WordRAM.Compile.PqMFTable.pqMFOpB, NatB.const, WorkP.const, bind, Option.bind]
        simp only [← fNatFitsOk_eq, ← fLinFitsOk_eq]; rfl

private noncomputable def FEnv : List PT → Type
  | [] => Unit
  | t :: Γ => LShp t × FEnv Γ

private noncomputable def fEnvGet {Γ : List PT} {t : PT} (v : Var Γ t) : FEnv Γ → LShp t :=
  @Var.rec pqSig (fun Γ t _ => FEnv Γ → LShp t) (fun ε => ε.1) (fun _ r ε => r ε.2) Γ t v

private theorem lToR_bool (x : BoolAbs) : lToR .bool x = x := rfl
private theorem lToR_opt (a : PT) (x : LShp (.opt a)) : lToR (.opt a) x = (x.1, lToR a x.2) := rfl
private theorem lToR_prod (a b : PT) (x : LShp (.prod a b)) : lToR (.prod a b) x = (lToR a x.1, lToR b x.2) := rfl
private theorem lToR_sum (a b : PT) (x : LShp (.sum a b)) : lToR (.sum a b) x = (x.1, lToR a x.2.1, lToR b x.2.2) := rfl
private theorem lToR_list (a : PT) (x : LShp (.list a)) : lToR (.list a) x = (x.1, lToR a x.2) := rfl
private theorem lToR_tbl (a : PT) (x : LShp (.tbl a)) : lToR (.tbl a) x = lToR a x := rfl

private noncomputable def fEnvOfREnvP : ∀ {Γ : List PT}, REnvP Γ → FEnv Γ
  | [], .nil => ()
  | t :: _, .cons a ε => (lOfR t a, fEnvOfREnvP ε)

private theorem fEnvOfREnvP_cons {Γ : List PT} {t : PT} (x : LShp t) (ε : REnvP Γ) :
    (x, fEnvOfREnvP ε) = fEnvOfREnvP (.cons (lToR t x) ε) :=
  Prod.ext (lOfR_toR t x).symm rfl

private theorem fEnvGet_ofREnvP : ∀ {Γ : List PT} {t : PT} (ε : REnvP Γ) (v : Var Γ t),
    lToR t (fEnvGet v (fEnvOfREnvP ε)) = ε.get v
  | _ :: _, _, .cons a _, .zero => lToR_ofR _ a
  | _ :: _, _, .cons _ ε, .succ v => by
      dsimp only [fEnvGet, fEnvOfREnvP, REnvP.get]; exact fEnvGet_ofREnvP ε v

private noncomputable def lJoinF (t : PT) : LShp t → LShp t → LShp t :=
  @Ty.rec pqSig (fun t => LShp t → LShp t → LShp t)
    (fun s => match s with | .bytes _ => fLinJoin | .u32 => fun _ _ => ())
    (fun _ _ => ()) BoolAbs.join fNatJoin
    (fun _ r a b => (OptTag.join a.1 b.1, r a.2 b.2))
    (fun _ _ r1 r2 a b => (r1 a.1 b.1, r2 a.2 b.2))
    (fun _ _ r1 r2 a b => (SumTag.join a.1 b.1, r1 a.2.1 b.2.1, r2 a.2.2 b.2.2))
    (fun _ r a b => (fNatJoin a.1 b.1, r a.2 b.2)) (fun _ r => r) t

private theorem lJoinF_toR (t : PT) (a b : LShp t) :
    lToR t (lJoinF t a b) = RShp.join (embedTy t) (lToR t a) (lToR t b) := by
  induction t with
  | base s => cases s with | bytes _ => exact fLinJoin_eq a b | u32 => rfl
  | unit | bool => rfl
  | nat => exact fNatJoin_eq a b
  | opt _ ih => exact Prod.ext rfl (ih a.2 b.2)
  | prod _ _ ih1 ih2 => exact Prod.ext (ih1 a.1 b.1) (ih2 a.2 b.2)
  | sum _ _ ih1 ih2 => exact Prod.ext rfl (Prod.ext (ih1 a.2.1 b.2.1) (ih2 a.2.2 b.2.2))
  | list _ ih => exact Prod.ext (fNatJoin_eq a.1 b.1) (ih a.2 b.2)
  | tbl _ ih => exact ih a b

private noncomputable def lLeF (t : PT) : LShp t → LShp t → Bool :=
  @Ty.rec pqSig (fun t => LShp t → LShp t → Bool)
    (fun s => match s with | .bytes _ => fLinLe | .u32 => fun _ _ => true)
    (fun _ _ => true) PqAuthRegimeDomain.boolLeB fNatLe
    (fun _ r a b => match PqAuthRegimeDomain.optLeB a.1 b.1 with | true => r a.2 b.2 | false => false)
    (fun _ _ r1 r2 a b => match r1 a.1 b.1 with | true => r2 a.2 b.2 | false => false)
    (fun _ _ r1 r2 a b => match PqAuthRegimeDomain.sumLeB a.1 b.1 with
      | true => match r1 a.2.1 b.2.1 with | true => r2 a.2.2 b.2.2 | false => false
      | false => false)
    (fun _ r a b => match fNatLe a.1 b.1 with | true => r a.2 b.2 | false => false) (fun _ r => r) t

private theorem lLeF_toR (t : PT) (a b : LShp t) :
    lLeF t a b = RShp.le (embedTy t) (lToR t a) (lToR t b) := by
  induction t with
  | base s => cases s with | bytes _ => exact fLinLe_eq a b | u32 => rfl
  | unit | bool => rfl
  | nat => exact fNatLe_eq a b
  | opt _ ih => exact (matchBool_and _ _).trans (congrArg _ (ih a.2 b.2))
  | prod _ _ ih1 ih2 => exact (matchBool_and _ _).trans (congrArg₂ (· && ·) (ih1 a.1 b.1) (ih2 a.2 b.2))
  | sum _ _ ih1 ih2 =>
      rw [show lLeF _ a b = (PqAuthRegimeDomain.sumLeB a.1 b.1 && (lLeF _ a.2.1 b.2.1 && lLeF _ a.2.2 b.2.2)) by
        dsimp only [lLeF]; rw [matchBool_and, matchBool_and]]
      rw [ih1, ih2]; simp only [RShp.le, lToR, embedTy, Bool.and_assoc]
  | list _ ih => exact (matchBool_and _ _).trans (congrArg₂ (· && ·) (fNatLe_eq a.1 b.1) (ih a.2 b.2))
  | tbl _ ih => exact ih a b

private noncomputable def lLeStepF (t : PT) : LShp t → LShp t → Bool :=
  @Ty.rec pqSig (fun t => LShp t → LShp t → Bool)
    (fun s => match s with | .bytes _ => fLinLe | .u32 => fun _ _ => true)
    (fun _ _ => true) PqAuthRegimeDomain.boolLeB fNatLeStep
    (fun _ r a b => match PqAuthRegimeDomain.optLeB a.1 b.1 with | true => r a.2 b.2 | false => false)
    (fun _ _ r1 r2 a b => match r1 a.1 b.1 with | true => r2 a.2 b.2 | false => false)
    (fun _ _ r1 r2 a b => match PqAuthRegimeDomain.sumLeB a.1 b.1 with
      | true => match r1 a.2.1 b.2.1 with | true => r2 a.2.2 b.2.2 | false => false
      | false => false)
    (fun _ r a b => match fNatLeStep a.1 b.1 with | true => r a.2 b.2 | false => false) (fun _ r => r) t

private theorem lLeStepF_toR (t : PT) (a b : LShp t) :
    lLeStepF t a b = RShp.leStep (embedTy t) (lToR t a) (lToR t b) := by
  induction t with
  | base s => cases s with | bytes _ => exact fLinLe_eq a b | u32 => rfl
  | unit | bool => rfl
  | nat => exact fNatLeStep_eq a b
  | opt _ ih => exact (matchBool_and _ _).trans (congrArg _ (ih a.2 b.2))
  | prod _ _ ih1 ih2 => exact (matchBool_and _ _).trans (congrArg₂ (· && ·) (ih1 a.1 b.1) (ih2 a.2 b.2))
  | sum _ _ ih1 ih2 =>
      rw [show lLeStepF _ a b = (PqAuthRegimeDomain.sumLeB a.1 b.1 && (lLeStepF _ a.2.1 b.2.1 && lLeStepF _ a.2.2 b.2.2)) by
        dsimp only [lLeStepF]; rw [matchBool_and, matchBool_and]]
      rw [ih1, ih2]; simp only [RShp.leStep, lToR, embedTy, Bool.and_assoc]
  | list _ ih => exact (matchBool_and _ _).trans (congrArg₂ (· && ·) (fNatLeStep_eq a.1 b.1) (ih a.2 b.2))
  | tbl _ ih => exact ih a b

private noncomputable def lBumpDiffF (t : PT) : LShp t → LShp t → LShp t :=
  @Ty.rec pqSig (fun t => LShp t → LShp t → LShp t)
    (fun s => match s with | .bytes _ => fun _ a => a | .u32 => fun _ a => a)
    (fun _ a => a) (fun _ a => a) fNatBumpDiff
    (fun _ r s a => (a.1, r s.2 a.2)) (fun _ _ r1 r2 s a => (r1 s.1 a.1, r2 s.2 a.2))
    (fun _ _ r1 r2 s a => (a.1, r1 s.2.1 a.2.1, r2 s.2.2 a.2.2))
    (fun _ r s a => (fNatBumpDiff s.1 a.1, r s.2 a.2)) (fun _ r => r) t

private theorem lBumpDiffF_toR (t : PT) (s a : LShp t) :
    lToR t (lBumpDiffF t s a) = RShp.bumpDiff (embedTy t) (lToR t s) (lToR t a) := by
  induction t with
  | base s0 => cases s0 <;> rfl
  | unit | bool => rfl
  | nat => exact fNatBumpDiff_eq s a
  | opt _ ih => exact Prod.ext rfl (ih s.2 a.2)
  | prod _ _ ih1 ih2 => exact Prod.ext (ih1 s.1 a.1) (ih2 s.2 a.2)
  | sum _ _ ih1 ih2 => exact Prod.ext rfl (Prod.ext (ih1 s.2.1 a.2.1) (ih2 s.2.2 a.2.2))
  | list _ ih => exact Prod.ext (fNatBumpDiff_eq s.1 a.1) (ih s.2 a.2)
  | tbl _ ih => exact ih s a

private noncomputable def lNoI (t : PT) : LShp t → Bool :=
  @Ty.rec pqSig (fun t => LShp t → Bool)
    (fun _ _ => true) (fun _ => true) (fun _ => true) (fun a => Nat.beq a.aI 0)
    (fun _ r a => r a.2)
    (fun _ _ r1 r2 a => match r1 a.1 with | true => r2 a.2 | false => false)
    (fun _ _ r1 r2 a => match r1 a.2.1 with | true => r2 a.2.2 | false => false)
    (fun _ r a => match Nat.beq a.1.aI 0 with | true => r a.2 | false => false) (fun _ r => r) t

private noncomputable def fEnvNoI : ∀ {Γ : List PT}, FEnv Γ → Bool
  | [], _ => true
  | t :: _, (a, ε) => match lNoI t a with | true => fEnvNoI ε | false => false

private theorem lNoI_toR (t : PT) (a : LShp t) :
    lNoI t a = RShp.le (embedTy t) (lToR t a) (RShp.collapseI (.const 0) (embedTy t) (lToR t a)) := by
  rw [← lCollapseI_toR, ← lLeF_toR]
  induction t with
  | base s =>
      cases s with
      | bytes _ =>
          dsimp only [lNoI, lLeF, lCollapseI, id]; symm; rw [fLinLe_eq]
          simp only [LinB.le, le_refl, decide_true, Bool.and_self]
      | u32 => rfl
  | unit => rfl
  | bool => cases a <;> rfl
  | nat =>
      dsimp only [lNoI, lLeF]; apply Bool.eq_iff_iff.mpr
      simp only [lCollapseI, FuelTag.collapseI, fNatLe, matchBool_and_true, beq0_iff, fLe_raw]; omega
  | opt _ ih =>
      have h : PqAuthRegimeDomain.optLeB a.1 a.1 = true := by cases a.1 <;> rfl
      dsimp only [lNoI, lLeF, lCollapseI]; rw [h]; exact ih a.2
  | prod _ _ ih1 ih2 =>
      exact (matchBool_and _ _).trans ((congrArg₂ (· && ·) (ih1 a.1) (ih2 a.2)).trans (matchBool_and _ _).symm)
  | sum _ _ ih1 ih2 =>
      have h : PqAuthRegimeDomain.sumLeB a.1 a.1 = true := by cases a.1 <;> rfl
      dsimp only [lNoI, lLeF, lCollapseI]; rw [h]
      exact (matchBool_and _ _).trans ((congrArg₂ (· && ·) (ih1 a.2.1) (ih2 a.2.2)).trans (matchBool_and _ _).symm)
  | list _ ih =>
      have h : Nat.beq a.1.aI 0 = fNatLe a.1 (FuelTag.collapseI (.const 0) a.1) := by
        apply Bool.eq_iff_iff.mpr
        simp only [FuelTag.collapseI, fNatLe, matchBool_and_true, beq0_iff, fLe_raw]; omega
      exact (matchBool_and _ _).trans ((congrArg₂ (· && ·) h (ih a.2)).trans (matchBool_and _ _).symm)
  | tbl _ ih => exact ih a

private theorem fEnvNoI_ofREnvP : ∀ {Γ : List PT} (ε : REnvP Γ), fEnvNoI (fEnvOfREnvP ε) = ε.noI
  | [], .nil => rfl
  | t :: _, .cons a ε => by
      change (match lNoI t (lOfR t a) with | true => fEnvNoI (fEnvOfREnvP ε) | false => false) = _
      rw [matchBool_and, lNoI_toR, lToR_ofR, fEnvNoI_ofREnvP ε]; rfl

private def optB {α β : Type} : Option α → (α → Option β) → Option β
  | none, _ => none
  | some a, f => f a

private def bIf {α : Type} : Bool → α → α → α
  | true, t, _ => t
  | false, _, e => e

private theorem optB_map_eq_bind {α β γ δ : Type} (fα : α → γ) (fβ : β → δ)
    (x : Option α) (y : Option γ) (h : x.map fα = y)
    (k₁ : α → Option β) (k₂ : γ → Option δ) (hk : ∀ a, (k₁ a).map fβ = k₂ (fα a)) :
    (optB x k₁).map fβ = (y >>= k₂) := by
  subst h; cases x with | none => rfl | some a => exact hk a

private theorem bIf_map_eq_ite {α β : Type} (f : α → β) {c1 c2 : Bool} (hc : c1 = c2)
    {t1 : Option α} {t2 : Option β} (ht : t1.map f = t2)
    {e1 : Option α} {e2 : Option β} (he : e1.map f = e2) :
    (bIf c1 t1 e1).map f = (if c2 = true then t2 else e2) := by
  subst hc; subst ht; subst he; cases c1 <;> rfl

private noncomputable def evalLegExprFast (litNat : Bool) {Γ : List PT} {t : PT}
    (e : Expr pqxdhOps Γ t) : List FuelTag → FEnv Γ → Option (LShp t × WorkP × List FuelTag) :=
  @Expr.rec pqSig pqxdhOps
    (fun Γ t _ => List FuelTag → FEnv Γ → Option (LShp t × WorkP × List FuelTag))
    (fun v ts ε => some (fEnvGet v ε, WorkP.zero, ts))
    (fun ts _ => some ((), WorkP.zero, ts))
    (fun b ts _ => some (BoolAbs.ofBool b, WorkP.zero, ts))
    (fun k ts _ =>
      some (bIf litNat (bIf (Nat.ble k 1024) ⟨k, 0, 0⟩ NatB.ofN) NatB.ofN, WorkP.zero, ts))
    (fun _ _ fa fb ts ε => optB (fa ts ε) fun ra => optB (fb ra.2.2 ε) fun rb =>
      let s := fNatAdd ra.1 rb.1
      bIf (fNatFitsOk s) (some (s, fWorkAdd ra.2.1 rb.2.1, rb.2.2)) none)
    (fun _ _ fa fb ts ε => optB (fa ts ε) fun ra => optB (fb ra.2.2 ε) fun rb =>
      some (ra.1, fWorkAdd ra.2.1 rb.2.1, rb.2.2))
    (fun _ _ fa ts ε => optB (fa ts ε) fun ra =>
      let s := fNatSmul 1024 ra.1
      bIf (fNatFitsOk s) (some (s, ra.2.1, ra.2.2)) none)
    (fun _ _ fa ts ε => fa ts ε)
    (fun _ _ fa ts ε => fa ts ε)
    (fun _ _ fa fb ts ε => optB (fa ts ε) fun ra => optB (fb ra.2.2 ε) fun rb =>
      some (BoolAbs.top, fWorkAdd ra.2.1 rb.2.1, rb.2.2))
    (fun _ _ fa fb ts ε => optB (fa ts ε) fun ra => optB (fb ra.2.2 ε) fun rb =>
      some (BoolAbs.top, fWorkAdd ra.2.1 rb.2.1, rb.2.2))
    (fun _ fa ts ε => optB (fa ts ε) fun ra => some (BoolAbs.not ra.1, ra.2.1, ra.2.2))
    (fun _ _ fa fb ts ε => optB (fa ts ε) fun ra => optB (fb ra.2.2 ε) fun rb =>
      some (BoolAbs.and ra.1 rb.1, fWorkAdd ra.2.1 rb.2.1, rb.2.2))
    (fun {_ t} _ _ _ fc fa fb ts ε => optB (fc ts ε) fun rc => optB (fa rc.2.2 ε) fun ra =>
      optB (fb ra.2.2 ε) fun rb => match rc.1 with
        | BoolAbs.bot => some (lBot t, rc.2.1, rb.2.2)
        | _ => some (lJoinF t ra.1 rb.1, fWorkAdd rc.2.1 (fWorkJoin ra.2.1 rb.2.1), rb.2.2))
    (fun _ _ fa fb ts ε => optB (fa ts ε) fun ra => optB (fb ra.2.2 ε) fun rb =>
      some ((ra.1, rb.1), fWorkAdd ra.2.1 rb.2.1, rb.2.2))
    (fun _ fa ts ε => optB (fa ts ε) fun ra => some (ra.1.1, ra.2.1, ra.2.2))
    (fun _ fa ts ε => optB (fa ts ε) fun ra => some (ra.1.2, ra.2.1, ra.2.2))
    (fun {_ _ u} _ fa ts ε => optB (fa ts ε) fun ra => some ((SumTag.inl, ra.1, lBot u), ra.2.1, ra.2.2))
    (fun {_ t _} _ fa ts ε => optB (fa ts ε) fun ra => some ((SumTag.inr, lBot t, ra.1), ra.2.1, ra.2.2))
    (fun {_ t} ts _ => some ((.none, lBot t), WorkP.zero, ts))
    (fun _ fa ts ε => optB (fa ts ε) fun ra => some ((OptTag.some, ra.1), ra.2.1, ra.2.2))
    (fun {_ _ u} _ _ _ fe fn fs ts ε => optB (fe ts ε) fun re => optB (fn re.2.2 ε) fun rn =>
      optB (fs rn.2.2 (re.1.2, ε)) fun rs => match re.1.1 with
        | .bot => some (lBot u, re.2.1, rs.2.2)
        | .none => some (rn.1, fWorkAdd re.2.1 rn.2.1, rs.2.2)
        | .some => some (rs.1, fWorkAdd re.2.1 rs.2.1, rs.2.2)
        | .any => some (lJoinF u rn.1 rs.1, fWorkAdd re.2.1 (fWorkJoin rn.2.1 rs.2.1), rs.2.2))
    (fun {_ _ _ v} _ _ _ fe fl fr ts ε => optB (fe ts ε) fun re => optB (fl re.2.2 (re.1.2.1, ε)) fun rl =>
      optB (fr rl.2.2 (re.1.2.2, ε)) fun rr => match re.1.1 with
        | .bot => some (lBot v, re.2.1, rr.2.2)
        | .inl => some (rl.1, fWorkAdd re.2.1 rl.2.1, rr.2.2)
        | .inr => some (rr.1, fWorkAdd re.2.1 rr.2.1, rr.2.2)
        | .any => some (lJoinF v rl.1 rr.1, fWorkAdd re.2.1 (fWorkJoin rl.2.1 rr.2.1), rr.2.2))
    (fun _ _ fa fb ts ε => optB (fa ts ε) fun ra => optB (fb ra.2.2 (ra.1, ε)) fun rb =>
      some (rb.1, fWorkAdd ra.2.1 rb.2.1, rb.2.2))
    (fun o _ fa ts ε => optB (fa ts ε) fun ra => optB (fLegOpEval o ra.1) fun ro =>
      some (ro.1, fWorkAdd ra.2.1 ro.2, ra.2.2))
    (fun {_ t} ts _ => some ((⟨0, 0, 0⟩, lBot t), WorkP.zero, ts))
    (fun {_ t} _ _ fx fl ts ε => optB (fx ts ε) fun rx => optB (fl rx.2.2 ε) fun rl =>
      let ll' : NatB := ⟨Nat.add rl.1.1.c 1, rl.1.1.aI, rl.1.1.aN⟩
      bIf (fNatFitsOk ll') (some ((ll', lJoinF t rx.1 rl.1.2), fWorkAdd rx.2.1 rl.2.1, rl.2.2)) none)
    (fun _ fl ts ε => optB (fl ts ε) fun rl => some (rl.1.1, rl.2.1, rl.2.2))
    (fun _ _ fn fl ts ε => optB (fn ts ε) fun rn => optB (fl rn.2.2 ε) fun rl =>
      some (rl.1, fWorkAdd rn.2.1 rl.2.1, rl.2.2))
    (fun {_ t} _ _ _ fa fb ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (fa ts0 ε) fun ra => optB (fb ra.2.2 ε) fun rb =>
          some ((tg.toNatB, lJoinF t ra.1.2 rb.1.2), fWorkAdd ra.2.1 rb.2.1, rb.2.2))
    (fun _ _ _ fl fp ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (fl ts0 ε) fun rl => optB (fp rl.2.2 (rl.1.2, ε)) fun rp =>
          optB (fWorkMulTag tg rp.2.1) fun wt => some ((OptTag.any, rl.1.2), fWorkAdd rl.2.1 wt, rp.2.2))
    (fun _ _ _ fl fp ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (fl ts0 ε) fun rl => optB (fp rl.2.2 (rl.1.2, ε)) fun rp =>
          optB (fWorkMulTag tg rp.2.1) fun wt => some (BoolAbs.top, fWorkAdd rl.2.1 wt, rp.2.2))
    (fun _ _ _ fl ff ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (fl ts0 ε) fun rl => optB (ff rl.2.2 (rl.1.2, ε)) fun rf =>
          optB (fWorkMulTag tg rf.2.1) fun wt => some ((rl.1.1, rf.1), fWorkAdd rl.2.1 wt, rf.2.2))
    (fun {_ _ u} _ _ _ _ fl fz ff ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (fl ts0 ε) fun rl => optB (fz rl.2.2 ε) fun rz =>
          optB (ff rz.2.2 (rl.1.2, rz.1, ε)) fun rf1 =>
            bIf (lLeF u rf1.1 rz.1)
              (optB (fWorkMulTag tg rf1.2.1) fun wt => some (rz.1, fWorkAdd (fWorkAdd rl.2.1 rz.2.1) wt, rf1.2.2))
              (let inv0 := lJoinF u rz.1 rf1.1
               optB (ff rz.2.2 (rl.1.2, inv0, ε)) fun rf2 =>
                 bIf (lLeF u rf2.1 inv0)
                   (optB (fWorkMulTag tg rf2.2.1) fun wt => some (inv0, fWorkAdd (fWorkAdd rl.2.1 rz.2.1) wt, rf1.2.2))
                   (bIf (fEnvNoI (Γ := _ :: _) (rl.1.2, ε))
                     (let invI := lBumpDiffF u rf2.1 inv0
                      optB (ff rz.2.2 (rl.1.2, invI, ε)) fun rf3 =>
                        bIf (lLeStepF u rf3.1 invI)
                          (optB (fWorkMulTag tg rf3.2.1) fun wt =>
                            some (lCollapseI tg u invI, fWorkAdd (fWorkAdd rl.2.1 rz.2.1) wt, rf1.2.2))
                          none)
                     none)))
    (fun _ fa ts ε => fa ts ε)
    (fun _ _ fm fi ts ε => optB (fm ts ε) fun rm => optB (fi rm.2.2 ε) fun ri =>
      some (rm.1, fWorkAdd rm.2.1 ri.2.1, ri.2.2))
    (fun {_ t} _ _ _ fm fi fv ts ε => optB (fm ts ε) fun rm => optB (fi rm.2.2 ε) fun ri =>
      optB (fv ri.2.2 ε) fun rv => some (lJoinF t rm.1 rv.1, fWorkAdd (fWorkAdd rm.2.1 ri.2.1) rv.2.1, rv.2.2))
    Γ t e

private theorem evalLegExprFast_eq_pq (litNat : Bool) {Γ : List PT} {t : PT}
    (e : Expr pqxdhOps Γ t) (ts : List FuelTag) (ε : REnvP Γ) :
    (evalLegExprFast litNat e ts (fEnvOfREnvP ε)).map (fun r => (lToR t r.1, r.2)) =
      evalExprRPq litNat ts ε e := by
  induction e generalizing ts with
  | var v => exact congrArg (fun x => some (x, WorkP.zero, ts)) (fEnvGet_ofREnvP ε v)
  | unit | bool _ => rfl
  | none => exact congrArg (fun x => some ((OptTag.none, x), WorkP.zero, ts)) (lBot_toR _)
  | nil => exact congrArg (fun x => some ((NatB.const 0, x), WorkP.zero, ts)) (lBot_toR _)
  | nat k =>
      dsimp only [evalLegExprFast, evalExprRPq, Option.map, lToR, id]
      cases litNat
      · rfl
      · by_cases h : k ≤ 1024
        · simp only [bIf, Nat.ble_eq.mpr h, h, ↓reduceIte, NatB.const]
        · have hf : k.ble 1024 = false := by cases hb : k.ble 1024; rfl; exact absurd (Nat.ble_eq.mp hb) h
          simp only [bIf, hf, h, ↓reduceIte]
  | divK _ _ ih | modK _ _ ih | tconst _ ih => exact ih ts ε
  | not _ ih | fst _ ih | snd _ ih | some _ ih | len _ ih =>
      exact optB_map_eq_bind _ _ _ _ (ih ts ε) _ _ fun _ => rfl
  | inl _ ih =>
      exact optB_map_eq_bind _ _ _ _ (ih ts ε) _ _ fun _ => by simp only [Option.map, lToR_sum, lBot_toR]
  | inr _ ih =>
      exact optB_map_eq_bind _ _ _ _ (ih ts ε) _ _ fun _ => by simp only [Option.map, lToR_sum, lBot_toR]
  | mulK _ _ ih =>
      exact optB_map_eq_bind _ _ _ _ (ih ts ε) _ _ fun ⟨sa, _, _⟩ =>
        bIf_map_eq_ite _ (fNatFitsOk_eq (sa.smul 1024)) rfl rfl
  | op o _ ih =>
      exact optB_map_eq_bind _ _ _ _ (ih ts ε) _ _ fun ⟨sa, _, _⟩ =>
        optB_map_eq_bind _ _ _ _ (fLegOpEval_eq o sa) _ _ fun _ => rfl
  | add _ _ iha ihb =>
      exact optB_map_eq_bind _ _ _ _ (iha ts ε) _ _ fun ⟨sa, _, _⟩ =>
        optB_map_eq_bind _ _ _ _ (ihb _ ε) _ _ fun ⟨sb, _, _⟩ =>
          bIf_map_eq_ite _ (fNatFitsOk_eq (sa.add sb)) rfl rfl
  | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb | pair _ _ iha ihb
  | take _ _ iha ihb | tget _ _ iha ihb =>
      exact optB_map_eq_bind _ _ _ _ (iha ts ε) _ _ fun _ =>
        optB_map_eq_bind _ _ _ _ (ihb _ ε) _ _ fun _ => rfl
  | letE _ _ iha ihb =>
      exact optB_map_eq_bind _ _ _ _ (iha ts ε) _ _ fun ⟨sa, _, _⟩ =>
        optB_map_eq_bind _ _ _ _ (by rw [show (sa, fEnvOfREnvP ε) = fEnvOfREnvP (.cons (lToR _ sa) ε) by exact fEnvOfREnvP_cons _ ε]; exact ihb _ (.cons (lToR _ sa) ε)) _ _ fun _ => rfl
  | cons _ _ ihx ihl =>
      exact optB_map_eq_bind _ _ _ _ (ihx ts ε) _ _ fun ⟨sx, _, _⟩ =>
        optB_map_eq_bind _ _ _ _ (ihl _ ε) _ _ fun ⟨⟨ll, sl⟩, _, _⟩ => by
          have hll : (⟨Nat.add ll.c 1, ll.aI, ll.aN⟩ : NatB) = ll.add (NatB.const 1) := by
            dsimp only [NatB.add, NatB.const]; simp only [nat_add_eq, Nat.add_zero]
          dsimp only [evalLegExprFast, evalExprRPq, lToR_list]
          rw [hll]
          exact bIf_map_eq_ite _ (fNatFitsOk_eq (ll.add (NatB.const 1)))
            (by simp only [Option.map, lJoinF_toR, fWorkAdd_eq]) rfl
  | ite _ _ _ ihc iha ihb =>
      exact optB_map_eq_bind _ _ _ _ (ihc ts ε) _ _ fun ⟨sc, _, _⟩ =>
        optB_map_eq_bind _ _ _ _ (iha _ ε) _ _ fun _ =>
          optB_map_eq_bind _ _ _ _ (ihb _ ε) _ _ fun _ => by
            cases sc <;> simp only [Option.map, lToR_bool, lBot_toR, lJoinF_toR, fWorkJoin_eq, fWorkAdd_eq]
  | caseOpt _ _ _ ihe ihn ihs =>
      exact optB_map_eq_bind _ _ _ _ (ihe ts ε) _ _ fun ⟨⟨tg, ae⟩, _, _⟩ =>
        optB_map_eq_bind _ _ _ _ (ihn _ ε) _ _ fun _ =>
          optB_map_eq_bind _ _ _ _ (by rw [show (ae, fEnvOfREnvP ε) = fEnvOfREnvP (.cons (lToR _ ae) ε) by exact fEnvOfREnvP_cons _ ε]; exact ihs _ (.cons (lToR _ ae) ε)) _ _ fun _ => by
            cases tg <;> simp only [Option.map, lBot_toR, lJoinF_toR, fWorkJoin_eq, fWorkAdd_eq]
  | caseSum _ _ _ ihe ihl ihr =>
      exact optB_map_eq_bind _ _ _ _ (ihe ts ε) _ _ fun ⟨⟨tg, al, ar⟩, _, _⟩ =>
        optB_map_eq_bind _ _ _ _ (by rw [show (al, fEnvOfREnvP ε) = fEnvOfREnvP (.cons (lToR _ al) ε) by exact fEnvOfREnvP_cons _ ε]; exact ihl _ (.cons (lToR _ al) ε)) _ _ fun _ =>
          optB_map_eq_bind _ _ _ _ (by rw [show (ar, fEnvOfREnvP ε) = fEnvOfREnvP (.cons (lToR _ ar) ε) by exact fEnvOfREnvP_cons _ ε]; exact ihr _ (.cons (lToR _ ar) ε)) _ _ fun _ => by
            cases tg <;> simp only [Option.map, lBot_toR, lJoinF_toR, fWorkJoin_eq, fWorkAdd_eq]
  | appendL _ _ _ iha ihb =>
      cases ts with
      | nil => rfl
      | cons _ ts0 =>
        exact optB_map_eq_bind _ _ _ _ (iha ts0 ε) _ _ fun _ =>
          optB_map_eq_bind _ _ _ _ (ihb _ ε) _ _ fun _ => by
            simp only [Option.map, lToR_list, lJoinF_toR, fWorkAdd_eq]; rfl
  | findB _ _ _ ihl ihp | anyB _ _ _ ihl ihp | mapB _ _ _ ihl ihp =>
      cases ts with
      | nil => rfl
      | cons tg ts0 =>
        exact optB_map_eq_bind _ _ _ _ (ihl ts0 ε) _ _ fun ⟨⟨_, sl⟩, _, _⟩ =>
          optB_map_eq_bind _ _ _ _ (by rw [show (sl, fEnvOfREnvP ε) = fEnvOfREnvP (.cons (lToR _ sl) ε) by exact fEnvOfREnvP_cons _ ε]; exact ihp _ (.cons (lToR _ sl) ε)) _ _ fun ⟨_, wp, _⟩ =>
            optB_map_eq_bind id _ _ _ (by simp only [Option.map_id_fun, id_eq]; exact fWorkMulTag_eq tg wp) _ _ fun _ => rfl
  | foldrB _ _ _ _ ihl ihz ihf =>
      cases ts with
      | nil => rfl
      | cons tg ts0 =>
        have hcons : ∀ {a b} (x : LShp a) (y : LShp b),
            (x, y, fEnvOfREnvP ε) = fEnvOfREnvP (.cons (lToR _ x) (.cons (lToR _ y) ε)) := by
          intro _ _ x y; exact Prod.ext (lOfR_toR _ x).symm (fEnvOfREnvP_cons y ε)
        exact optB_map_eq_bind _ _ _ _ (ihl ts0 ε) _ _ fun ⟨⟨_, sl⟩, _, _⟩ =>
          optB_map_eq_bind _ _ _ _ (ihz _ ε) _ _ fun ⟨sz, _, ts2⟩ => by
            have hih1 := ihf ts2 (.cons (lToR _ sl) (.cons (lToR _ sz) ε))
            rw [← hcons] at hih1
            refine optB_map_eq_bind _ _ _ _ hih1 _ _ fun ⟨sf1, wf1, _⟩ => by
              refine bIf_map_eq_ite _ (lLeF_toR _ sf1 sz) ?_ ?_
              · exact optB_map_eq_bind id _ _ _ (by simp only [Option.map_id_fun, id_eq]; exact fWorkMulTag_eq tg wf1) _ _ fun _ => rfl
              · have hih2 := ihf ts2 (.cons (lToR _ sl) (.cons (RShp.join _ (lToR _ sz) (lToR _ sf1)) ε))
                rw [show fEnvOfREnvP (.cons (lToR _ sl) (.cons (RShp.join _ (lToR _ sz) (lToR _ sf1)) ε)) =
                    (sl, lJoinF _ sz sf1, fEnvOfREnvP ε) by rw [← lJoinF_toR, ← hcons]] at hih2
                refine optB_map_eq_bind _ _ _ _ hih2 _ _ fun ⟨sf2, wf2, _⟩ => by
                  refine bIf_map_eq_ite _ ((lLeF_toR _ sf2 (lJoinF _ sz sf1)).trans (congrArg (RShp.le _ _) (lJoinF_toR _ sz sf1))) ?_ ?_
                  · exact optB_map_eq_bind id _ _ _ (by simp only [Option.map_id_fun, id_eq]; exact fWorkMulTag_eq tg wf2) _ _
                      fun _ => by simp only [Option.map, lJoinF_toR, fWorkAdd_eq]; rfl
                  · refine bIf_map_eq_ite _ (by rw [show (sl, fEnvOfREnvP ε) = fEnvOfREnvP (.cons (lToR _ sl) ε) by
                        exact fEnvOfREnvP_cons _ ε]; exact fEnvNoI_ofREnvP (.cons (lToR _ sl) ε)) ?_ rfl
                    have hih3 := ihf ts2 (.cons (lToR _ sl) (.cons (RShp.bumpDiff _ (lToR _ sf2) (RShp.join _ (lToR _ sz) (lToR _ sf1))) ε))
                    rw [show fEnvOfREnvP (.cons (lToR _ sl) (.cons (RShp.bumpDiff _ (lToR _ sf2) (RShp.join _ (lToR _ sz) (lToR _ sf1))) ε)) =
                        (sl, lBumpDiffF _ sf2 (lJoinF _ sz sf1), fEnvOfREnvP ε) by rw [← lJoinF_toR, ← lBumpDiffF_toR, ← hcons]] at hih3
                    refine optB_map_eq_bind _ _ _ _ hih3 _ _ fun ⟨sf3, wf3, _⟩ => by
                      refine bIf_map_eq_ite _ ((lLeStepF_toR _ sf3 (lBumpDiffF _ sf2 (lJoinF _ sz sf1))).trans
                        (congrArg (RShp.leStep _ _) ((lBumpDiffF_toR _ sf2 _).trans (congrArg (RShp.bumpDiff _ _) (lJoinF_toR _ sz sf1))))) ?_ rfl
                      exact optB_map_eq_bind id _ _ _ (by simp only [Option.map_id_fun, id_eq]; exact fWorkMulTag_eq tg wf3) _ _
                        fun _ => by simp only [Option.map, lCollapseI_toR, lBumpDiffF_toR, lJoinF_toR, fWorkAdd_eq]; rfl
  | tset _ _ _ ihm ihi ihv =>
      exact optB_map_eq_bind _ _ _ _ (ihm ts ε) _ _ fun _ =>
        optB_map_eq_bind _ _ _ _ (ihi _ ε) _ _ fun _ =>
          optB_map_eq_bind _ _ _ _ (ihv _ ε) _ _ fun _ => by
            simp only [Option.map, lToR_tbl, lJoinF_toR, fWorkAdd_eq]; rfl

private noncomputable def legSmpEval : (s : PSamp) → Option (LShp s.ty × WorkP)
  | .bool => some (BoolAbs.top, WorkP.const 6)
  | .index _ => some (NatB.ofN, WorkP.const 6)
  | .bytes32 => some (LinB.const 32, WorkP.const 1442)
  | .random64 => some (LinB.const 64, WorkP.const 5382)
  | .drKey96 => some ((LinB.const 32, (LinB.const 32, LinB.const 32)), WorkP.const 4326)
  | .msgKeys80 => some ((LinB.const 32, (LinB.const 32, LinB.const 16)), WorkP.const 60724)

private theorem legSmpEval_eq (H : PqAuthRegimeComp.RIfHooks SdI)
    (hSmp : H.smpEval = PqAuthRegimePrim.authAtomicSmpEval) (s : PSamp) :
    (legSmpEval s).map (fun r => (lToR s.ty r.1, r.2)) = evalSampGdh H s := by
  rcases H with ⟨smp, qry⟩; dsimp only at hSmp; subst hSmp; cases s <;> krfl

private noncomputable def evalGdhCompFast
    (qryEval : (g : pqGapDhIface.Tag) → LShp (pqGapDhIface.dom g) → Option (LShp (pqGapDhIface.cod g) × WorkP))
    (litNat : Bool) {Γ : List PT} {t : PT} (c : Comp pqxdhOps pqGapDhIface Γ t) :
    List FuelTag → FEnv Γ → Option (LShp t × WorkP × List FuelTag) :=
  @Comp.rec pqSig _ _ pqxdhOps pqGapDhIface
    (fun Γ t _ => List FuelTag → FEnv Γ → Option (LShp t × WorkP × List FuelTag))
    (fun e ts ε => evalLegExprFast litNat e ts ε)
    (fun _ _ fc fk ts ε => optB (fc ts ε) fun rc => optB (fk rc.2.2 (rc.1, ε)) fun rk =>
      some (rk.1, fWorkAdd rc.2.1 rk.2.1, rk.2.2))
    (fun {_ t} b _ _ fc fd ts ε => optB (evalLegExprFast litNat b ts ε) fun rb =>
      optB (fc rb.2.2 ε) fun rc => optB (fd rc.2.2 ε) fun rd => match rb.1 with
        | BoolAbs.bot => some (lBot t, rb.2.1, rd.2.2)
        | BoolAbs.tt => some (rc.1, fWorkAdd rb.2.1 rc.2.1, rd.2.2)
        | BoolAbs.ff => some (rd.1, fWorkAdd rb.2.1 rd.2.1, rd.2.2)
        | BoolAbs.top => some (lJoinF t rc.1 rd.1, fWorkAdd rb.2.1 (fWorkJoin rc.2.1 rd.2.1), rd.2.2))
    (fun {_ _ u} e _ _ fn fs ts ε => optB (evalLegExprFast litNat e ts ε) fun re =>
      optB (fn re.2.2 ε) fun rn => optB (fs rn.2.2 (re.1.2, ε)) fun rs => match re.1.1 with
        | .bot => some (lBot u, re.2.1, rs.2.2)
        | .none => some (rn.1, fWorkAdd re.2.1 rn.2.1, rs.2.2)
        | .some => some (rs.1, fWorkAdd re.2.1 rs.2.1, rs.2.2)
        | .any => some (lJoinF u rn.1 rs.1, fWorkAdd re.2.1 (fWorkJoin rn.2.1 rs.2.1), rs.2.2))
    (fun {_ _ _ v} e _ _ fl fr ts ε => optB (evalLegExprFast litNat e ts ε) fun re =>
      optB (fl re.2.2 (re.1.2.1, ε)) fun rl => optB (fr rl.2.2 (re.1.2.2, ε)) fun rr => match re.1.1 with
        | .bot => some (lBot v, re.2.1, rr.2.2)
        | .inl => some (rl.1, fWorkAdd re.2.1 rl.2.1, rr.2.2)
        | .inr => some (rr.1, fWorkAdd re.2.1 rr.2.1, rr.2.2)
        | .any => some (lJoinF v rl.1 rr.1, fWorkAdd re.2.1 (fWorkJoin rl.2.1 rr.2.1), rr.2.2))
    (fun s _ ts _ => optB (legSmpEval s) fun rs => some (rs.1, rs.2, ts))
    (fun g e ts ε => optB (evalLegExprFast litNat e ts ε) fun re => optB (qryEval g re.1) fun rq =>
      some (rq.1, fWorkAdd re.2.1 rq.2, re.2.2))
    (fun {_ t} _ e _ fbd ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (evalLegExprFast litNat e ts0 ε) fun re =>
          optB (fbd re.2.2 (re.1, ε)) fun rb1 =>
            bIf (lLeF t rb1.1 re.1)
              (optB (fWorkMulTag tg rb1.2.1) fun wt => some (re.1, fWorkAdd re.2.1 wt, rb1.2.2))
              (let inv0 := lJoinF t re.1 rb1.1
               optB (fbd re.2.2 (inv0, ε)) fun rb2 =>
                 bIf (lLeF t rb2.1 inv0)
                   (optB (fWorkMulTag tg rb2.2.1) fun wt => some (inv0, fWorkAdd re.2.1 wt, rb1.2.2))
                   (bIf (fEnvNoI ε)
                     (let invI := lBumpI 2 t inv0
                      optB (fbd re.2.2 (invI, ε)) fun rb3 =>
                        bIf (lLeStepF t rb3.1 invI)
                          (optB (fWorkMulTag tg rb3.2.1) fun wt =>
                            some (lCollapseI tg t invI, fWorkAdd re.2.1 wt, rb1.2.2))
                          none)
                     none)))
    (fun _ l _ fp ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (evalLegExprFast litNat l ts0 ε) fun rl =>
          optB (fp rl.2.2 (rl.1.2, ε)) fun rp => optB (fWorkMulTag tg rp.2.1) fun wt =>
            some ((OptTag.any, rl.1.2), fWorkAdd rl.2.1 wt, rp.2.2))
    (fun _ l _ fp ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (evalLegExprFast litNat l ts0 ε) fun rl =>
          optB (fp rl.2.2 (rl.1.2, ε)) fun rp => optB (fWorkMulTag tg rp.2.1) fun wt =>
            some (BoolAbs.top, fWorkAdd rl.2.1 wt, rp.2.2))
    (fun _ l _ ff ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (evalLegExprFast litNat l ts0 ε) fun rl =>
          optB (ff rl.2.2 (rl.1.2, ε)) fun rf => optB (fWorkMulTag tg rf.2.1) fun wt =>
            some ((rl.1.1, rf.1), fWorkAdd rl.2.1 wt, rf.2.2))
    (fun {_ t} _ l _ mk fp ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (evalLegExprFast litNat l ts0 ε) fun rl =>
          optB (fp rl.2.2 (rl.1.2, ε)) fun rp => optB (evalLegExprFast litNat mk rp.2.2 (rl.1.2, ε)) fun rm =>
            bIf (lLeF t rm.1 rl.1.2)
              (optB (fWorkMulTag tg (fWorkAdd rp.2.1 rm.2.1)) fun wt =>
                some ((BoolAbs.top, (rl.1.1, rl.1.2)), fWorkAdd rl.2.1 wt, rm.2.2))
              (let sj := lJoinF t rl.1.2 rm.1
               optB (fp rl.2.2 (sj, ε)) fun rp2 =>
                 optB (evalLegExprFast litNat mk rp.2.2 (sj, ε)) fun rm2 =>
                   bIf (lLeF t rm2.1 sj)
                     (optB (fWorkMulTag tg (fWorkAdd rp2.2.1 rm2.2.1)) fun wt =>
                       some ((BoolAbs.top, (rl.1.1, sj)), fWorkAdd rl.2.1 wt, rm.2.2))
                     none))
    (fun {_ _ u} _ l z _ ff ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (evalLegExprFast litNat l ts0 ε) fun rl =>
          optB (evalLegExprFast litNat z rl.2.2 ε) fun rz =>
            optB (ff rz.2.2 (rl.1.2, rz.1, ε)) fun rf1 =>
              bIf (lLeF u rf1.1 rz.1)
                (optB (fWorkMulTag tg rf1.2.1) fun wt =>
                  some (rz.1, fWorkAdd (fWorkAdd rl.2.1 rz.2.1) wt, rf1.2.2))
                (let inv0 := lJoinF u rz.1 rf1.1
                 optB (ff rz.2.2 (rl.1.2, inv0, ε)) fun rf2 =>
                   bIf (lLeF u rf2.1 inv0)
                     (optB (fWorkMulTag tg rf2.2.1) fun wt =>
                       some (inv0, fWorkAdd (fWorkAdd rl.2.1 rz.2.1) wt, rf1.2.2))
                     (bIf (fEnvNoI (Γ := _ :: _) (rl.1.2, ε))
                       (let invI := lBumpI 2 u inv0
                        optB (ff rz.2.2 (rl.1.2, invI, ε)) fun rf3 =>
                          bIf (lLeStepF u rf3.1 invI)
                            (optB (fWorkMulTag tg rf3.2.1) fun wt =>
                              some (lCollapseI tg u invI, fWorkAdd (fWorkAdd rl.2.1 rz.2.1) wt, rf1.2.2))
                            none)
                       none)))
    Γ t c

private theorem evalGdhCompFast_eq (H : PqAuthRegimeComp.RIfHooks SdI)
    (hSmp : H.smpEval = PqAuthRegimePrim.authAtomicSmpEval)
    (qryEval : (g : pqGapDhIface.Tag) → LShp (pqGapDhIface.dom g) → Option (LShp (pqGapDhIface.cod g) × WorkP))
    (hQry : ∀ g a, (qryEval g a).map (fun r => (lToR _ r.1, r.2)) = evalQryGdh H g (lToR _ a))
    (litNat : Bool) {Γ : List PT} {t : PT} (c : Comp pqxdhOps pqGapDhIface Γ t)
    (ts : List FuelTag) (ε : REnvP Γ) :
    (evalGdhCompFast qryEval litNat c ts (fEnvOfREnvP ε)).map (fun r => (lToR t r.1, r.2)) =
      evalCompRGdh H litNat ts ε c := by
  induction c generalizing ts with
  | ret e => exact evalLegExprFast_eq_pq litNat e ts ε
  | sample s _ =>
      exact optB_map_eq_bind _ _ _ _ (legSmpEval_eq H hSmp s) _ _ fun _ => rfl
  | query g e =>
      exact optB_map_eq_bind _ _ _ _ (evalLegExprFast_eq_pq litNat e ts ε) _ _ fun ⟨se, _, _⟩ =>
        optB_map_eq_bind _ _ _ _ (hQry g se) _ _ fun _ => rfl
  | bind _ _ ihc ihk =>
      exact optB_map_eq_bind _ _ _ _ (ihc ts ε) _ _ fun ⟨sc, _, _⟩ =>
        optB_map_eq_bind _ _ _ _ (by rw [show (sc, fEnvOfREnvP ε) = fEnvOfREnvP (.cons (lToR _ sc) ε) by exact fEnvOfREnvP_cons _ ε]; exact ihk _ (.cons (lToR _ sc) ε)) _ _ fun _ => rfl
  | ite b _ _ ihc ihd =>
      exact optB_map_eq_bind _ _ _ _ (evalLegExprFast_eq_pq litNat b ts ε) _ _ fun ⟨sb, _, _⟩ =>
        optB_map_eq_bind _ _ _ _ (ihc _ ε) _ _ fun _ =>
          optB_map_eq_bind _ _ _ _ (ihd _ ε) _ _ fun _ => by
            cases sb <;> simp only [Option.map, lToR_bool, lBot_toR, lJoinF_toR, fWorkJoin_eq, fWorkAdd_eq]
  | caseOpt e _ _ ihn ihs =>
      exact optB_map_eq_bind _ _ _ _ (evalLegExprFast_eq_pq litNat e ts ε) _ _ fun ⟨⟨tg, ae⟩, _, _⟩ =>
        optB_map_eq_bind _ _ _ _ (ihn _ ε) _ _ fun _ =>
          optB_map_eq_bind _ _ _ _ (by rw [show (ae, fEnvOfREnvP ε) = fEnvOfREnvP (.cons (lToR _ ae) ε) by exact fEnvOfREnvP_cons _ ε]; exact ihs _ (.cons (lToR _ ae) ε)) _ _ fun _ => by
            cases tg <;> simp only [Option.map, lBot_toR, lJoinF_toR, fWorkJoin_eq, fWorkAdd_eq]
  | caseSum e _ _ ihl ihr =>
      exact optB_map_eq_bind _ _ _ _ (evalLegExprFast_eq_pq litNat e ts ε) _ _ fun ⟨⟨tg, al, ar⟩, _, _⟩ =>
        optB_map_eq_bind _ _ _ _ (by rw [show (al, fEnvOfREnvP ε) = fEnvOfREnvP (.cons (lToR _ al) ε) by exact fEnvOfREnvP_cons _ ε]; exact ihl _ (.cons (lToR _ al) ε)) _ _ fun _ =>
          optB_map_eq_bind _ _ _ _ (by rw [show (ar, fEnvOfREnvP ε) = fEnvOfREnvP (.cons (lToR _ ar) ε) by exact fEnvOfREnvP_cons _ ε]; exact ihr _ (.cons (lToR _ ar) ε)) _ _ fun _ => by
            cases tg <;> simp only [Option.map, lBot_toR, lJoinF_toR, fWorkJoin_eq, fWorkAdd_eq]
  | iter _ e _ ihb =>
      cases ts with
      | nil => rfl
      | cons tg ts0 =>
        have h1 : ∀ {a} (x : LShp a), (x, fEnvOfREnvP ε) = fEnvOfREnvP (.cons (lToR _ x) ε) := by
          intro _ x; exact fEnvOfREnvP_cons x ε
        exact optB_map_eq_bind _ _ _ _ (evalLegExprFast_eq_pq litNat e ts0 ε) _ _ fun ⟨se, _, ts1⟩ =>
          optB_map_eq_bind _ _ _ _ (by rw [h1]; exact ihb ts1 (.cons (lToR _ se) ε)) _ _ fun ⟨sb1, wb1, _⟩ => by
            refine bIf_map_eq_ite _ (lLeF_toR _ sb1 se) ?_ ?_
            · exact optB_map_eq_bind id _ _ _ (by simp only [Option.map_id_fun, id_eq]; exact fWorkMulTag_eq tg wb1) _ _ fun _ => rfl
            · refine optB_map_eq_bind _ _ _ _ (by rw [h1, lJoinF_toR]; exact ihb ts1 (.cons (RShp.join _ (lToR _ se) (lToR _ sb1)) ε)) _ _
                fun ⟨sb2, wb2, _⟩ => by
                  refine bIf_map_eq_ite _ (by rw [← lJoinF_toR]; exact lLeF_toR _ sb2 (lJoinF _ se sb1)) ?_ ?_
                  · exact optB_map_eq_bind id _ _ _ (by simp only [Option.map_id_fun, id_eq]; exact fWorkMulTag_eq tg wb2) _ _
                      fun _ => by simp only [Option.map, lJoinF_toR, fWorkAdd_eq]; rfl
                  · refine bIf_map_eq_ite _ (fEnvNoI_ofREnvP ε) ?_ rfl
                    refine optB_map_eq_bind _ _ _ _
                      (by rw [h1, lBumpI_toR, lJoinF_toR]; exact ihb ts1 (.cons (RShp.bumpI 2 _ (RShp.join _ (lToR _ se) (lToR _ sb1))) ε)) _ _
                      fun ⟨sb3, wb3, _⟩ => by
                        refine bIf_map_eq_ite _ (by rw [← lJoinF_toR, ← lBumpI_toR]; exact lLeStepF_toR _ sb3 (lBumpI 2 _ (lJoinF _ se sb1))) ?_ rfl
                        exact optB_map_eq_bind id _ _ _ (by simp only [Option.map_id_fun, id_eq]; exact fWorkMulTag_eq tg wb3) _ _
                          fun _ => by simp only [Option.map, lCollapseI_toR, lBumpI_toR, lJoinF_toR, fWorkAdd_eq]; rfl
  | findM _ l _ ihp | anyM _ l _ ihp | mapM _ l _ ihp =>
      cases ts with
      | nil => rfl
      | cons tg ts0 =>
        exact optB_map_eq_bind _ _ _ _ (evalLegExprFast_eq_pq litNat l ts0 ε) _ _ fun ⟨⟨_, sl⟩, _, _⟩ =>
          optB_map_eq_bind _ _ _ _ (by rw [show (sl, fEnvOfREnvP ε) = fEnvOfREnvP (.cons (lToR _ sl) ε) by exact fEnvOfREnvP_cons _ ε]; exact ihp _ (.cons (lToR _ sl) ε)) _ _ fun ⟨_, wp, _⟩ =>
            optB_map_eq_bind id _ _ _ (by simp only [Option.map_id_fun, id_eq]; exact fWorkMulTag_eq tg wp) _ _ fun _ => rfl
  | consumeFirstM _ l _ mk ihp =>
      cases ts with
      | nil => rfl
      | cons tg ts0 =>
        have h1 : ∀ {a} (x : LShp a), (x, fEnvOfREnvP ε) = fEnvOfREnvP (.cons (lToR _ x) ε) := by
          intro _ x; exact fEnvOfREnvP_cons x ε
        exact optB_map_eq_bind _ _ _ _ (evalLegExprFast_eq_pq litNat l ts0 ε) _ _ fun ⟨⟨_, sl⟩, _, ts1⟩ =>
          optB_map_eq_bind _ _ _ _ (by rw [h1]; exact ihp ts1 (.cons (lToR _ sl) ε)) _ _ fun ⟨_, wp, ts2⟩ =>
            optB_map_eq_bind _ _ _ _ (by rw [h1]; exact evalLegExprFast_eq_pq litNat mk ts2 (.cons (lToR _ sl) ε)) _ _
              fun ⟨sm, wm, _⟩ => by
                refine bIf_map_eq_ite _ (lLeF_toR _ sm sl) ?_ ?_
                · exact optB_map_eq_bind id _ _ _ (by simp only [Option.map_id_fun, id_eq]; exact fWorkMulTag_eq tg (wp.add wm)) _ _ fun _ => rfl
                · refine optB_map_eq_bind _ _ _ _ (by rw [h1, lJoinF_toR]; exact ihp ts1 (.cons (RShp.join _ (lToR _ sl) (lToR _ sm)) ε)) _ _
                    fun ⟨_, wp2, _⟩ =>
                      optB_map_eq_bind _ _ _ _ (by rw [h1, lJoinF_toR]; exact evalLegExprFast_eq_pq litNat mk ts2 (.cons (RShp.join _ (lToR _ sl) (lToR _ sm)) ε)) _ _
                        fun ⟨sm2, wm2, _⟩ => by
                          refine bIf_map_eq_ite _ ((lLeF_toR _ sm2 (lJoinF _ sl sm)).trans (congrArg (RShp.le _ _) (lJoinF_toR _ sl sm))) ?_ rfl
                          exact optB_map_eq_bind id _ _ _ (by simp only [Option.map_id_fun, id_eq]; exact fWorkMulTag_eq tg (wp2.add wm2)) _ _
                            fun _ => by simp only [Option.map, lToR_prod, lToR_bool, lToR_list, lJoinF_toR, fWorkAdd_eq]; rfl
  | foldM _ l z _ ihf =>
      cases ts with
      | nil => rfl
      | cons tg ts0 =>
        have hcons : ∀ {a b} (x : LShp a) (y : LShp b),
            (x, y, fEnvOfREnvP ε) = fEnvOfREnvP (.cons (lToR _ x) (.cons (lToR _ y) ε)) := by
          intro _ _ x y; exact Prod.ext (lOfR_toR _ x).symm (fEnvOfREnvP_cons y ε)
        exact optB_map_eq_bind _ _ _ _ (evalLegExprFast_eq_pq litNat l ts0 ε) _ _ fun ⟨⟨_, sl⟩, _, _⟩ =>
          optB_map_eq_bind _ _ _ _ (evalLegExprFast_eq_pq litNat z _ ε) _ _ fun ⟨sz, _, ts2⟩ => by
            have hih1 := ihf ts2 (.cons (lToR _ sl) (.cons (lToR _ sz) ε))
            rw [← hcons] at hih1
            refine optB_map_eq_bind _ _ _ _ hih1 _ _ fun ⟨sf1, wf1, _⟩ => by
              refine bIf_map_eq_ite _ (lLeF_toR _ sf1 sz) ?_ ?_
              · exact optB_map_eq_bind id _ _ _ (by simp only [Option.map_id_fun, id_eq]; exact fWorkMulTag_eq tg wf1) _ _ fun _ => rfl
              · have hih2 := ihf ts2 (.cons (lToR _ sl) (.cons (RShp.join _ (lToR _ sz) (lToR _ sf1)) ε))
                rw [show fEnvOfREnvP (.cons (lToR _ sl) (.cons (RShp.join _ (lToR _ sz) (lToR _ sf1)) ε)) =
                    (sl, lJoinF _ sz sf1, fEnvOfREnvP ε) by rw [← lJoinF_toR, ← hcons]] at hih2
                refine optB_map_eq_bind _ _ _ _ hih2 _ _ fun ⟨sf2, wf2, _⟩ => by
                  refine bIf_map_eq_ite _ ((lLeF_toR _ sf2 (lJoinF _ sz sf1)).trans (congrArg (RShp.le _ _) (lJoinF_toR _ sz sf1))) ?_ ?_
                  · exact optB_map_eq_bind id _ _ _ (by simp only [Option.map_id_fun, id_eq]; exact fWorkMulTag_eq tg wf2) _ _
                      fun _ => by simp only [Option.map, lJoinF_toR, fWorkAdd_eq]; rfl
                  · refine bIf_map_eq_ite _ (by rw [show (sl, fEnvOfREnvP ε) = fEnvOfREnvP (.cons (lToR _ sl) ε) by
                        exact fEnvOfREnvP_cons _ ε]; exact fEnvNoI_ofREnvP (.cons (lToR _ sl) ε)) ?_ rfl
                    have hih3 := ihf ts2 (.cons (lToR _ sl) (.cons (RShp.bumpI 2 _ (RShp.join _ (lToR _ sz) (lToR _ sf1))) ε))
                    rw [show fEnvOfREnvP (.cons (lToR _ sl) (.cons (RShp.bumpI 2 _ (RShp.join _ (lToR _ sz) (lToR _ sf1))) ε)) =
                        (sl, lBumpI 2 _ (lJoinF _ sz sf1), fEnvOfREnvP ε) by rw [← lJoinF_toR, ← lBumpI_toR, ← hcons]] at hih3
                    refine optB_map_eq_bind _ _ _ _ hih3 _ _ fun ⟨sf3, wf3, _⟩ => by
                      refine bIf_map_eq_ite _ ((lLeStepF_toR _ sf3 (lBumpI 2 _ (lJoinF _ sz sf1))).trans
                        (congrArg (RShp.leStep _ _) ((lBumpI_toR 2 _ _).trans (congrArg (RShp.bumpI 2 _) (lJoinF_toR _ sz sf1))))) ?_ rfl
                      exact optB_map_eq_bind id _ _ _ (by simp only [Option.map_id_fun, id_eq]; exact fWorkMulTag_eq tg wf3) _ _
                        fun _ => by simp only [Option.map, lCollapseI_toR, lBumpI_toR, lJoinF_toR, fWorkAdd_eq]; rfl

private def fLinLeAtMaxM (B : ℕ) (b : LinB) : Bool := Nat.ble (Nat.add b.c (Nat.mul 116508 b.aM)) B

private theorem fLinLeAtMaxM_eq (B : ℕ) (b : LinB) :
    fLinLeAtMaxM B b = PqAuthRegimePrim.linLeAtMaxM B b := by
  apply Bool.eq_iff_iff.mpr
  simp only [fLinLeAtMaxM, PqAuthRegimePrim.linLeAtMaxM, fLe_raw, nat_add_eq, nat_mul_eq,
    Nat.mul_comm 116508 b.aM, decide_eq_true_eq]

private noncomputable def fGdhDomChk :
    (t : PTag) → LShp (pqGapDhIface.dom (.inl t)) → Bool
  | .x25519, (a, b) => match fLinFitsOk a with | true => fLinFitsOk b | false => false
  | .x25519Base, a | .pow8, a | .isCanonical, a | .sigPkGen, a | .kemKeyGen, a
  | .hkdfDerive96 _, a | .chainKdfSeed, a | .chainKdfNext, a => fLinFitsOk a
  | .sigSign _, (a, (b, c)) | .sigVerify _, (a, (b, c)) =>
      match fLinFitsOk a with | true => (match fLinFitsOk b with | true => fLinFitsOk c | false => false) | false => false
  | .kemEncaps, (a, b) | .kemDecaps, (a, b) | .rootCreateChain, (a, b) =>
      match fLinFitsOk a with | true => fLinFitsOk b | false => false
  | .deriveMsgKeys _, (a, (_, b)) => match fLinFitsOk a with | true => fLinFitsOk b | false => false
  | .spqrInitSend _ _, (bk, br) =>
      match fLinLeAtMaxM 32 bk with
      | false => false
      | true =>
        match fLinLeAtMaxM 32 br with
        | false => false
        | true =>
          match fLinFitsOk bk with | true => fLinFitsOk br | false => false
  | .spqrInitRecv _ _, (bk, bm) =>
      match fLinLeAtMaxM 32 bk with
      | false => false
      | true =>
        match fLinLeAtMaxM 131072 bm with
        | false => false
        | true =>
          match fLinFitsOk bk with | true => fLinFitsOk bm | false => false
  | .aeadEnc _ _ _, ((bk1, (bk2, bk3)), (bad, bpt))
  | .aeadDec _ _ _, ((bk1, (bk2, bk3)), (bad, bpt)) =>
      match fLinLeAtMaxM 131072 bpt with
      | false => false
      | true =>
        match fLinFitsOk bk1 with
        | false => false
        | true =>
          match fLinFitsOk bk2 with
          | false => false
          | true =>
            match fLinFitsOk bk3 with
            | false => false
            | true =>
              match fLinFitsOk bad with | true => fLinFitsOk bpt | false => false

private noncomputable def fGdhShortChk :
    (t : PTag) → LShp (pqGapDhIface.dom (.inl t)) → Bool
  | .spqrInitSend _ _, (bk, br) => match fLinLeAtMaxM 32 bk with | true => fLinLeAtMaxM 32 br | false => false
  | .spqrInitRecv _ _, (bk, bm) => match fLinLeAtMaxM 32 bk with | true => fLinLeAtMaxM 131072 bm | false => false
  | .aeadEnc _ _ _, ((bk1, (bk2, bk3)), (bad, bpt))
  | .aeadDec _ _ _, ((bk1, (bk2, bk3)), (bad, bpt)) =>
      match fLinLeAtMaxM 14563 bk1 with
      | false => false
      | true =>
        match fLinLeAtMaxM 14563 bk2 with
        | false => false
        | true =>
          match fLinLeAtMaxM 14563 bk3 with
          | false => false
          | true =>
            match fLinLeAtMaxM 260000 bad with | true => fLinLeAtMaxM 131072 bpt | false => false
  | _, _ => true

private noncomputable def fGdhQryDom :
    (g : pqGapDhIface.Tag) → LShp (pqGapDhIface.dom g) → Option (LShp (pqGapDhIface.cod g) × WorkP)
  | .inl .isCanonical, a =>
      match fLinFitsOk a with | false => none | true => some (BoolAbs.top, ⟨80000, 0, 0, 0, 0, 0, 0, 0, 0⟩)
  | .inl t, a =>
      match fGdhDomChk t a with
      | false => none
      | true => match t with
        | .x25519 => let b := PqAuthRegimePrim.authPTagBitCap (.inl .x25519) a
            some (AuthSigV2Reach.ptagDeclOut .x25519, WorkP.lin (49 * b.c + 83 * PqQuerySerG.auPTagCapG PqCanonSimHoles.authAnsCap (.inl .x25519) + 192 + 14755) (49 * b.aM))
        | .x25519Base => let b := PqAuthRegimePrim.authPTagBitCap (.inl .x25519Base) a
            some (AuthSigV2Reach.ptagDeclOut .x25519Base, WorkP.lin (49 * b.c + 83 * PqQuerySerG.auPTagCapG PqCanonSimHoles.authAnsCap (.inl .x25519Base) + 192 + 14755) (49 * b.aM))
        | .pow8 => let b := PqAuthRegimePrim.authPTagBitCap (.inl .pow8) a
            some (AuthSigV2Reach.ptagDeclOut .pow8, WorkP.lin (49 * b.c + 83 * PqQuerySerG.auPTagCapG PqCanonSimHoles.authAnsCap (.inl .pow8) + 192 + 14755) (49 * b.aM))
        | .isCanonical => some (BoolAbs.top, ⟨80000, 0, 0, 0, 0, 0, 0, 0, 0⟩)
        | .sigPkGen => let b := PqAuthRegimePrim.authPTagBitCap (.inl .sigPkGen) a
            some (AuthSigV2Reach.ptagDeclOut .sigPkGen, WorkP.lin (49 * b.c + 83 * PqQuerySerG.auPTagCapG PqCanonSimHoles.authAnsCap (.inl .sigPkGen) + 192 + 14755) (49 * b.aM))
        | .sigSign m => let b := PqAuthRegimePrim.authPTagBitCap (.inl (.sigSign m)) a
            some (AuthSigV2Reach.ptagDeclOut (.sigSign m), WorkP.lin (49 * b.c + 83 * PqQuerySerG.auPTagCapG PqCanonSimHoles.authAnsCap (.inl (.sigSign m)) + 192 + 14755) (49 * b.aM))
        | .sigVerify m => let b := PqAuthRegimePrim.authPTagBitCap (.inl (.sigVerify m)) a
            some (AuthSigV2Reach.ptagDeclOut (.sigVerify m), WorkP.lin (49 * b.c + 83 * PqQuerySerG.auPTagCapG PqCanonSimHoles.authAnsCap (.inl (.sigVerify m)) + 192 + 14755) (49 * b.aM))
        | .kemKeyGen => let b := PqAuthRegimePrim.authPTagBitCap (.inl .kemKeyGen) a
            some (AuthSigV2Reach.ptagDeclOut .kemKeyGen, WorkP.lin (49 * b.c + 83 * PqQuerySerG.auPTagCapG PqCanonSimHoles.authAnsCap (.inl .kemKeyGen) + 192 + 14755) (49 * b.aM))
        | .kemEncaps => let b := PqAuthRegimePrim.authPTagBitCap (.inl .kemEncaps) a
            some (AuthSigV2Reach.ptagDeclOut .kemEncaps, WorkP.lin (49 * b.c + 83 * PqQuerySerG.auPTagCapG PqCanonSimHoles.authAnsCap (.inl .kemEncaps) + 192 + 14755) (49 * b.aM))
        | .kemDecaps => let b := PqAuthRegimePrim.authPTagBitCap (.inl .kemDecaps) a
            some (AuthSigV2Reach.ptagDeclOut .kemDecaps, WorkP.lin (49 * b.c + 83 * PqQuerySerG.auPTagCapG PqCanonSimHoles.authAnsCap (.inl .kemDecaps) + 192 + 14755) (49 * b.aM))
        | .hkdfDerive96 w => let b := PqAuthRegimePrim.authPTagBitCap (.inl (.hkdfDerive96 w)) a
            some (AuthSigV2Reach.ptagDeclOut (.hkdfDerive96 w), WorkP.lin (49 * b.c + 83 * PqQuerySerG.auPTagCapG PqCanonSimHoles.authAnsCap (.inl (.hkdfDerive96 w)) + 192 + 14755) (49 * b.aM))
        | .rootCreateChain => let b := PqAuthRegimePrim.authPTagBitCap (.inr .rootCreateChain) a
            some (PqAuthRegimePrim.authPTagWorstOut (.inr .rootCreateChain), WorkP.lin (49 * b.c + 68 * PqQuerySerG.auPTagCapG PqCanonSimHoles.authAnsCap (.inr .rootCreateChain) + 192 + 14375) (49 * b.aM))
        | .chainKdfSeed => let b := PqAuthRegimePrim.authPTagBitCap (.inr .chainKdfSeed) a
            some (PqAuthRegimePrim.authPTagWorstOut (.inr .chainKdfSeed), WorkP.lin (49 * b.c + 68 * PqQuerySerG.auPTagCapG PqCanonSimHoles.authAnsCap (.inr .chainKdfSeed) + 192 + 14375) (49 * b.aM))
        | .chainKdfNext => let b := PqAuthRegimePrim.authPTagBitCap (.inr .chainKdfNext) a
            some (PqAuthRegimePrim.authPTagWorstOut (.inr .chainKdfNext), WorkP.lin (49 * b.c + 68 * PqQuerySerG.auPTagCapG PqCanonSimHoles.authAnsCap (.inr .chainKdfNext) + 192 + 14375) (49 * b.aM))
        | .spqrInitSend p c => let b := PqAuthRegimePrim.authPTagBitCap (.inr (.spqrInitSend p c)) a
            some (PqAuthRegimePrim.authPTagWorstOut (.inr (.spqrInitSend p c)), WorkP.lin (49 * b.c + 68 * PqQuerySerG.auPTagCapG PqCanonSimHoles.authAnsCap (.inr (.spqrInitSend p c)) + 192 + 14375) (49 * b.aM))
        | .spqrInitRecv p c => let b := PqAuthRegimePrim.authPTagBitCap (.inr (.spqrInitRecv p c)) a
            some (PqAuthRegimePrim.authPTagWorstOut (.inr (.spqrInitRecv p c)), WorkP.lin (49 * b.c + 68 * PqQuerySerG.auPTagCapG PqCanonSimHoles.authAnsCap (.inr (.spqrInitRecv p c)) + 192 + 14375) (49 * b.aM))
        | .deriveMsgKeys s => let b := PqAuthRegimePrim.authPTagBitCap (.inr (.deriveMsgKeys s)) a
            some (PqAuthRegimePrim.authPTagWorstOut (.inr (.deriveMsgKeys s)), WorkP.lin (49 * b.c + 68 * PqQuerySerG.auPTagCapG PqCanonSimHoles.authAnsCap (.inr (.deriveMsgKeys s)) + 192 + 14375) (49 * b.aM))
        | .aeadEnc a' m c => let b := PqAuthRegimePrim.authPTagBitCap (.inr (.aeadEnc a' m c)) a
            some (PqAuthRegimePrim.authPTagWorstOut (.inr (.aeadEnc a' m c)), WorkP.lin (49 * b.c + 68 * PqQuerySerG.auPTagCapG PqCanonSimHoles.authAnsCap (.inr (.aeadEnc a' m c)) + 192 + 14375) (49 * b.aM))
        | .aeadDec a' c m => let b := PqAuthRegimePrim.authPTagBitCap (.inr (.aeadDec a' c m)) a
            some (PqAuthRegimePrim.authPTagWorstOut (.inr (.aeadDec a' c m)), WorkP.lin (49 * b.c + 68 * PqQuerySerG.auPTagCapG PqCanonSimHoles.authAnsCap (.inr (.aeadDec a' c m)) + 192 + 14375) (49 * b.aM))
  | .inr (), (ax, (ay, bz)) =>
      match fLinFitsOk ax with
      | false => none
      | true =>
        match fLinFitsOk ay with
        | false => none
        | true =>
          some (BoolAbs.top, ⟨Nat.add (Nat.mul 441 bz.c) 150000, Nat.mul 441 bz.aM, 0, 0, 0, 0, 0, 0, 0⟩)

private noncomputable def fGdhQryShort :
    (g : pqGapDhIface.Tag) → LShp (pqGapDhIface.dom g) → Option (LShp (pqGapDhIface.cod g) × WorkP)
  | .inl t, a =>
      match fGdhShortChk t a with
      | false => none
      | true => match t with
        | .x25519 => some (AuthSigV2Reach.ptagDeclOut .x25519, WorkP.zero)
        | .x25519Base => some (AuthSigV2Reach.ptagDeclOut .x25519Base, WorkP.zero)
        | .pow8 => some (AuthSigV2Reach.ptagDeclOut .pow8, WorkP.zero)
        | .isCanonical => some (AuthSigV2Reach.ptagDeclOut .isCanonical, WorkP.zero)
        | .sigPkGen => some (AuthSigV2Reach.ptagDeclOut .sigPkGen, WorkP.zero)
        | .sigSign m => some (AuthSigV2Reach.ptagDeclOut (.sigSign m), WorkP.zero)
        | .sigVerify m => some (AuthSigV2Reach.ptagDeclOut (.sigVerify m), WorkP.zero)
        | .kemKeyGen => some (AuthSigV2Reach.ptagDeclOut .kemKeyGen, WorkP.zero)
        | .kemEncaps => some (AuthSigV2Reach.ptagDeclOut .kemEncaps, WorkP.zero)
        | .kemDecaps => some (AuthSigV2Reach.ptagDeclOut .kemDecaps, WorkP.zero)
        | .hkdfDerive96 w => some (AuthSigV2Reach.ptagDeclOut (.hkdfDerive96 w), WorkP.zero)
        | .rootCreateChain => some (PqAuthRegimePrim.authPTagShortOut (.inr .rootCreateChain), WorkP.zero)
        | .chainKdfSeed => some (PqAuthRegimePrim.authPTagShortOut (.inr .chainKdfSeed), WorkP.zero)
        | .chainKdfNext => some (PqAuthRegimePrim.authPTagShortOut (.inr .chainKdfNext), WorkP.zero)
        | .spqrInitSend p c => some (PqAuthRegimePrim.authPTagShortOut (.inr (.spqrInitSend p c)), WorkP.zero)
        | .spqrInitRecv p c => some (PqAuthRegimePrim.authPTagShortOut (.inr (.spqrInitRecv p c)), WorkP.zero)
        | .deriveMsgKeys s => some (PqAuthRegimePrim.authPTagShortOut (.inr (.deriveMsgKeys s)), WorkP.zero)
        | .aeadEnc a' m c => some (PqAuthRegimePrim.authPTagShortOut (.inr (.aeadEnc a' m c)), WorkP.zero)
        | .aeadDec a' c m => some (PqAuthRegimePrim.authPTagShortOut (.inr (.aeadDec a' c m)), WorkP.zero)
  | .inr (), _ => some (BoolAbs.top, WorkP.zero)

private noncomputable def fGdhQryHon :
    (g : pqGapDhIface.Tag) → LShp (pqGapDhIface.dom g) → Option (LShp (pqGapDhIface.cod g) × WorkP)
  | .inl .x25519, _ | .inl .x25519Base, _ | .inl .pow8, _ | .inl .sigPkGen, _
  | .inl .chainKdfSeed, _ | .inl .chainKdfNext, _ => some (LinB.const 32, WorkP.zero)
  | .inl .isCanonical, _ | .inl (.sigVerify _), _ | .inr (), _ => some (BoolAbs.top, WorkP.zero)
  | .inl (.sigSign _), _ => some (LinB.const 64, WorkP.zero)
  | .inl .kemKeyGen, _ => some ((LinB.const 1568, LinB.const 3168), WorkP.zero)
  | .inl .kemEncaps, _ => some ((.any, (LinB.const 32, LinB.const 1568)), WorkP.zero)
  | .inl .kemDecaps, (_, bct) =>
      let o := match (match Nat.beq bct.aM 0 with | true => Nat.ble (Nat.add bct.c 1) 1568 | false => false) with
        | true => (.none, LinB.const 0) | false => (.any, LinB.const 32)
      some (o, WorkP.zero)
  | .inl (.hkdfDerive96 _), _ => some ((LinB.const 32, (LinB.const 32, LinB.const 32)), WorkP.zero)
  | .inl .rootCreateChain, _ => some ((LinB.const 32, LinB.const 32), WorkP.zero)
  | .inl (.deriveMsgKeys _), _ => some ((LinB.const 32, (LinB.const 32, LinB.const 16)), WorkP.zero)
  | .inl (.spqrInitSend _ _), (bk, br) =>
      let cap := fLinAdd (LinB.const 8128) (fLinAdd bk br)
      match fLinFitsOk cap with | true => some ((.any, (cap, ((.any, LinB.const 32), cap))), WorkP.zero) | false => none
  | .inl (.spqrInitRecv _ _), (bk, bm) =>
      let cap := fLinAdd (LinB.const 8160) (fLinAdd bk bm)
      match fLinFitsOk cap with | true => some ((.any, (cap, (.any, LinB.const 32))), WorkP.zero) | false => none
  | .inl (.aeadEnc _ _ _), (_, (_, bpt)) =>
      let cap := fLinAdd bpt (LinB.const 24)
      match fLinFitsOk cap with | true => some (cap, WorkP.zero) | false => none
  | .inl (.aeadDec _ _ _), (_, (_, bct)) =>
      match fLinFitsOk bct with | true => some ((.any, bct), WorkP.zero) | false => none

private theorem linFitsOk_const_true {c : ℕ} (hc : c ≤ 16777216) : LinB.fitsOk (LinB.const c) = true := by
  rw [← fLinFitsOk_eq]; simp only [fLinFitsOk, LinB.const, matchBool_and_true, fLe_raw]; exact ⟨hc, by omega⟩

private theorem optMap_guard {α β : Type} (f : α → β) {c1 c2 : Bool} (hc : c1 = c2) {x : α} {y : β} (hxy : f x = y) :
    (match c1 with | false => none | true => some x).map f = (if c2 = true then some y else none) := by
  subst hc; subst hxy; cases c1 <;> rfl

private theorem fGdhQryDom_eq (g : pqGapDhIface.Tag) (a : LShp (pqGapDhIface.dom g)) :
    (fGdhQryDom g a).map (fun r => (lToR _ r.1, r.2)) = evalQryGdh pqSigDdhHooksDom g (lToR _ a) := by
  rcases g with t | ⟨⟩
  · cases t with
    | isCanonical => exact optMap_guard _ (fLinFitsOk_eq a) rfl
    | x25519Base | pow8 | sigPkGen | kemKeyGen | hkdfDerive96 _ =>
        exact optMap_guard _ (fLinFitsOk_eq a) rfl
    | chainKdfSeed | chainKdfNext =>
        exact optMap_guard _ ((fLinFitsOk_eq a).trans (Bool.true_and _).symm) rfl
    | x25519 | kemEncaps | kemDecaps =>
        rcases a with ⟨a1, a2⟩
        exact optMap_guard _ ((matchBool_and _ _).trans (congrArg₂ (· && ·) (fLinFitsOk_eq a1) (fLinFitsOk_eq a2))) rfl
    | rootCreateChain =>
        rcases a with ⟨a1, a2⟩
        exact optMap_guard _ (((matchBool_and _ _).trans (congrArg₂ (· && ·) (fLinFitsOk_eq a1) (fLinFitsOk_eq a2))).trans
          (Bool.true_and _).symm) rfl
    | sigSign _ | sigVerify _ =>
        rcases a with ⟨a1, a2, a3⟩
        exact optMap_guard _ ((matchBool_and _ _).trans (congrArg₂ (· && ·) (fLinFitsOk_eq a1)
          ((matchBool_and _ _).trans (congrArg₂ (· && ·) (fLinFitsOk_eq a2) (fLinFitsOk_eq a3))))) rfl
    | deriveMsgKeys _ =>
        rcases a with ⟨a1, _, a2⟩
        refine optMap_id_of (match1_eq_ite ?_ rfl)
        dsimp only [fGdhDomChk]; rw [matchBool_and, fLinFitsOk_eq, fLinFitsOk_eq]; rfl
    | spqrInitSend p c =>
        rcases a with ⟨bk, br⟩
        have hc : fGdhDomChk (.spqrInitSend p c) (bk, br) =
            ((PqAuthRegimePrim.linLeAtMaxM 32 bk && PqAuthRegimePrim.linLeAtMaxM 32 br) &&
              (LinB.fitsOk bk && LinB.fitsOk br)) := by
          dsimp only [fGdhDomChk]
          simp only [matchBool_and, matchBool_and', fLinLeAtMaxM_eq, fLinFitsOk_eq, Bool.and_assoc]
        exact optMap_id_of (match1_eq_ite hc rfl)
    | spqrInitRecv p c =>
        rcases a with ⟨bk, bm⟩
        have hc : fGdhDomChk (.spqrInitRecv p c) (bk, bm) =
            ((PqAuthRegimePrim.linLeAtMaxM 32 bk && PqAuthRegimePrim.linLeAtMaxM 131072 bm) &&
              (LinB.fitsOk bk && LinB.fitsOk bm)) := by
          dsimp only [fGdhDomChk]
          simp only [matchBool_and, matchBool_and', fLinLeAtMaxM_eq, fLinFitsOk_eq, Bool.and_assoc]
        exact optMap_id_of (match1_eq_ite hc rfl)
    | aeadEnc a' m' c' =>
        rcases a with ⟨⟨bk1, bk2, bk3⟩, bad, bpt⟩
        have hc : fGdhDomChk (.aeadEnc a' m' c') ((bk1, bk2, bk3), bad, bpt) =
            (PqAuthRegimePrim.linLeAtMaxM 131072 bpt &&
              (((LinB.fitsOk bk1 && (LinB.fitsOk bk2 && LinB.fitsOk bk3)) &&
                (LinB.fitsOk bad && LinB.fitsOk bpt)))) := by
          dsimp only [fGdhDomChk]
          simp only [matchBool_and, matchBool_and', fLinLeAtMaxM_eq, fLinFitsOk_eq, Bool.and_assoc]
        exact optMap_id_of (match1_eq_ite hc rfl)
    | aeadDec a' c' m' =>
        rcases a with ⟨⟨bk1, bk2, bk3⟩, bad, bpt⟩
        have hc : fGdhDomChk (.aeadDec a' c' m') ((bk1, bk2, bk3), bad, bpt) =
            (PqAuthRegimePrim.linLeAtMaxM 131072 bpt &&
              (((LinB.fitsOk bk1 && (LinB.fitsOk bk2 && LinB.fitsOk bk3)) &&
                (LinB.fitsOk bad && LinB.fitsOk bpt)))) := by
          dsimp only [fGdhDomChk]
          simp only [matchBool_and, matchBool_and', fLinLeAtMaxM_eq, fLinFitsOk_eq, Bool.and_assoc]
        exact optMap_id_of (match1_eq_ite hc rfl)
  · rcases a with ⟨ax, ay, bz⟩
    exact optMap_id_of (match2_eq_ite (fLinFitsOk_eq ax) (fLinFitsOk_eq ay) rfl)

private theorem fGdhQryShort_eq (g : pqGapDhIface.Tag) (a : LShp (pqGapDhIface.dom g)) :
    (fGdhQryShort g a).map (fun r => (lToR _ r.1, r.2)) = evalQryGdh pqSigDdhHooksShort g (lToR _ a) := by
  rcases g with t | ⟨⟩
  · cases t with
    | x25519 | x25519Base | pow8 | isCanonical | sigPkGen | sigSign _ | sigVerify _ | kemKeyGen
    | kemEncaps | kemDecaps | hkdfDerive96 _ | rootCreateChain | chainKdfSeed | chainKdfNext | deriveMsgKeys _ => rfl
    | spqrInitSend _ _ =>
        rcases a with ⟨bk, br⟩
        exact optMap_guard _ ((matchBool_and _ _).trans (congrArg₂ (· && ·) (fLinLeAtMaxM_eq 32 bk) (fLinLeAtMaxM_eq 32 br))) rfl
    | spqrInitRecv _ _ =>
        rcases a with ⟨bk, bm⟩
        exact optMap_guard _ ((matchBool_and _ _).trans (congrArg₂ (· && ·) (fLinLeAtMaxM_eq 32 bk) (fLinLeAtMaxM_eq 131072 bm))) rfl
    | aeadEnc a' m' c' =>
        rcases a with ⟨⟨bk1, bk2, bk3⟩, bad, bpt⟩
        have hc : fGdhShortChk (.aeadEnc a' m' c') ((bk1, bk2, bk3), bad, bpt) =
            (PqAuthRegimePrim.linLeAtMaxM 14563 bk1 &&
              PqAuthRegimePrim.linLeAtMaxM 14563 bk2 &&
              PqAuthRegimePrim.linLeAtMaxM 14563 bk3 &&
              PqAuthRegimePrim.linLeAtMaxM 260000 bad &&
              PqAuthRegimePrim.linLeAtMaxM 131072 bpt) := by
          dsimp only [fGdhShortChk]
          simp only [matchBool_and, matchBool_and', fLinLeAtMaxM_eq, Bool.and_assoc]
        exact optMap_id_of (match1_eq_ite hc rfl)
    | aeadDec a' c' m' =>
        rcases a with ⟨⟨bk1, bk2, bk3⟩, bad, bpt⟩
        have hc : fGdhShortChk (.aeadDec a' c' m') ((bk1, bk2, bk3), bad, bpt) =
            (PqAuthRegimePrim.linLeAtMaxM 14563 bk1 &&
              PqAuthRegimePrim.linLeAtMaxM 14563 bk2 &&
              PqAuthRegimePrim.linLeAtMaxM 14563 bk3 &&
              PqAuthRegimePrim.linLeAtMaxM 260000 bad &&
              PqAuthRegimePrim.linLeAtMaxM 131072 bpt) := by
          dsimp only [fGdhShortChk]
          simp only [matchBool_and, matchBool_and', fLinLeAtMaxM_eq, Bool.and_assoc]
        exact optMap_id_of (match1_eq_ite hc rfl)
  · rfl

private theorem kemDecaps_hon_eq {c1 c2 : Bool} (hc : c1 = c2)
    (h0 : LinB.fitsOk (LinB.const 0) = true) (h32 : LinB.fitsOk (LinB.const 32) = true) :
    some (match (generalizing := false) c1 with | true => (OptTag.none, LinB.const 0) | false => (OptTag.any, LinB.const 32), WorkP.zero) =
    (let o := if c2 = true then (OptTag.none, LinB.const 0) else (OptTag.any, LinB.const 32)
     if RShp.capsOk (.opt (.base (.pbytes 32))) o = true then some (o, WorkP.zero) else none) := by
  subst hc; cases c1
  · exact some_eq_ite_true h32 _
  · exact some_eq_ite_true h0 _

private theorem spqrInitSend_hon_eq {cap1 cap2 : LinB} (hcap : cap1 = cap2)
    (h32 : LinB.fitsOk (LinB.const 32) = true) :
    (match (generalizing := false) fLinFitsOk cap1 with
      | true => some ((OptTag.any, (cap1, ((OptTag.any, LinB.const 32), cap1))), WorkP.zero)
      | false => none) =
    (if (cap2.fitsOk && ((LinB.const 32).fitsOk && cap2.fitsOk)) = true then
      some ((OptTag.any, (cap2, ((OptTag.any, LinB.const 32), cap2))), WorkP.zero)
     else none) := by
  subst hcap; rw [fLinFitsOk_eq, h32, Bool.true_and, Bool.and_self]; cases cap1.fitsOk <;> rfl

private theorem spqrInitRecv_hon_eq {cap1 cap2 : LinB} (hcap : cap1 = cap2)
    (h32 : LinB.fitsOk (LinB.const 32) = true) :
    (match (generalizing := false) fLinFitsOk cap1 with
      | true => some ((OptTag.any, (cap1, (OptTag.any, LinB.const 32))), WorkP.zero)
      | false => none) =
    (if (cap2.fitsOk && (LinB.const 32).fitsOk) = true then
      some ((OptTag.any, (cap2, (OptTag.any, LinB.const 32))), WorkP.zero)
     else none) := by
  subst hcap; rw [fLinFitsOk_eq, h32, Bool.and_true]; cases cap1.fitsOk <;> rfl

private theorem aeadEnc_hon_eq {cap1 cap2 : LinB} (hcap : cap1 = cap2) :
    (match (generalizing := false) fLinFitsOk cap1 with
      | true => some (cap1, WorkP.zero)
      | false => none) =
    (if cap2.fitsOk = true then some (cap2, WorkP.zero) else none) := by
  subst hcap; rw [fLinFitsOk_eq]; cases cap1.fitsOk <;> rfl

private theorem fGdhQryHon_eq (g : pqGapDhIface.Tag) (a : LShp (pqGapDhIface.dom g)) :
    (fGdhQryHon g a).map (fun r => (lToR _ r.1, r.2)) = evalQryGdh pqSigDdhHooksHonest g (lToR _ a) := by
  have h0 := linFitsOk_const_true (c := 0) (by omega)
  have h16 := linFitsOk_const_true (c := 16) (by omega)
  have h32 := linFitsOk_const_true (c := 32) (by omega)
  have h64 := linFitsOk_const_true (c := 64) (by omega)
  have h1568 := linFitsOk_const_true (c := 1568) (by omega)
  have h3168 := linFitsOk_const_true (c := 3168) (by omega)
  have h1568_3168 : (LinB.const 1568).fitsOk && (LinB.const 3168).fitsOk = true := by rw [h1568, h3168]; rfl
  have h32_1568 : (LinB.const 32).fitsOk && (LinB.const 1568).fitsOk = true := by rw [h32, h1568]; rfl
  have h32_32 : (LinB.const 32).fitsOk && (LinB.const 32).fitsOk = true := by rw [h32]; rfl
  have h32_32_32 : (LinB.const 32).fitsOk && ((LinB.const 32).fitsOk && (LinB.const 32).fitsOk) = true := by rw [h32]; rfl
  have h32_32_16 : (LinB.const 32).fitsOk && ((LinB.const 32).fitsOk && (LinB.const 16).fitsOk) = true := by rw [h32, h16]; rfl
  rcases g with t | ⟨⟩
  · cases t with
    | x25519 | x25519Base | pow8 | sigPkGen | chainKdfSeed | chainKdfNext =>
        exact optMap_id_of (some_eq_ite_true h32 _)
    | isCanonical | sigVerify _ => rfl
    | sigSign _ => exact optMap_id_of (some_eq_ite_true h64 _)
    | kemKeyGen => exact optMap_id_of (some_eq_ite_true h1568_3168 _)
    | kemEncaps => exact optMap_id_of (some_eq_ite_true h32_1568 _)
    | kemDecaps =>
        rcases a with ⟨_, bct⟩
        have hc : (match Nat.beq bct.aM 0 with | true => Nat.ble (Nat.add bct.c 1) 1568 | false => false) =
            (decide (bct.aM = 0) && decide (bct.c < 1568)) := by
          apply Bool.eq_iff_iff.mpr
          simp only [matchBool_and_true, Bool.and_eq_true, beq0_iff, fLe_raw, nat_add_eq, decide_eq_true_eq]; omega
        exact optMap_id_of (kemDecaps_hon_eq hc h0 h32)
    | hkdfDerive96 _ => exact optMap_id_of (some_eq_ite_true h32_32_32 _)
    | rootCreateChain => exact optMap_id_of (some_eq_ite_true h32_32 _)
    | deriveMsgKeys _ => exact optMap_id_of (some_eq_ite_true h32_32_16 _)
    | spqrInitSend p c =>
        rcases a with ⟨bk, br⟩
        refine optMap_id_apply (f := evalQryGdh pqSigDdhHooksHonest (.inl (.spqrInitSend p c))) (a := (bk, br)) ?_
        dsimp only [fGdhQryHon, evalQryGdh, pqSigDdhHooksHonest, AuthSigV2Reach.sigDdhHonestEval,
          PqAuthRegimePrim.authPTagHonestOut, RShp.capsOk, PqAuthRegimeDomain.BaseShp.capsOk]
        have hcap : fLinAdd (LinB.const 8128) (fLinAdd bk br) = LinB.add bk (LinB.add br (LinB.const 8128)) := by
          dsimp only [fLinAdd, LinB.add, LinB.const]; simp only [nat_add_eq]; congr 1 <;> omega
        exact spqrInitSend_hon_eq hcap h32
    | spqrInitRecv p c =>
        rcases a with ⟨bk, bm⟩
        refine optMap_id_apply (f := evalQryGdh pqSigDdhHooksHonest (.inl (.spqrInitRecv p c))) (a := (bk, bm)) ?_
        dsimp only [fGdhQryHon, evalQryGdh, pqSigDdhHooksHonest, AuthSigV2Reach.sigDdhHonestEval,
          PqAuthRegimePrim.authPTagHonestOut, RShp.capsOk, PqAuthRegimeDomain.BaseShp.capsOk]
        have hcap : fLinAdd (LinB.const 8160) (fLinAdd bk bm) = LinB.add bk (LinB.add bm (LinB.const 8160)) := by
          dsimp only [fLinAdd, LinB.add, LinB.const]; simp only [nat_add_eq]; congr 1 <;> omega
        exact spqrInitRecv_hon_eq hcap h32
    | aeadEnc _ _ _ =>
        rcases a with ⟨_, _, bpt⟩
        have hcap : fLinAdd bpt (LinB.const 24) = LinB.add bpt (LinB.const 24) := by
          simp only [fLinAdd, LinB.add, nat_add_eq]
        exact optMap_id_of (aeadEnc_hon_eq hcap)
    | aeadDec _ _ _ =>
        rcases a with ⟨_, _, bct⟩
        exact optMap_id_of (match1t_eq_ite (fLinFitsOk_eq _) rfl)
  · rfl

private def fWpOkG (c0 cM cOn cOn2 cRo cCap : ℕ) (w : WorkP) : Bool :=
  match Nat.ble w.c0 c0 with
  | false => false
  | true =>
    match Nat.ble w.cM cM with
    | false => false
    | true =>
      match Nat.ble w.cOn cOn with
      | false => false
      | true =>
        match Nat.beq w.cOnM 0 with
        | false => false
        | true =>
          match Nat.ble w.cRo cRo with
          | false => false
          | true =>
            match Nat.ble w.cCap cCap with
            | false => false
            | true =>
              match Nat.ble w.cOn2 cOn2 with
              | false => false
              | true =>
                match Nat.beq w.cRoM 0 with | false => false | true => Nat.beq w.cCapM 0

private theorem fWpOkG_eq (c0 cM cOn cOn2 cRo cCap : ℕ) (w : WorkP) :
    fWpOkG c0 cM cOn cOn2 cRo cCap w = PqAuthRegimeArms.wpOkG c0 cM cOn cOn2 cRo cCap w := by
  apply Bool.eq_iff_iff.mpr
  simp only [fWpOkG, PqAuthRegimeArms.wpOkG, matchBool_and_true', Bool.and_eq_true,
    fLe_raw, beq0_iff, decide_eq_true_eq, beq_iff_eq, and_assoc]

private noncomputable def checkWp2L {t1 t2 : PT} (out1 : LShp t1) (out2 : LShp t2)
    (c0 c1 c2 c3 : ℕ) : Option (LShp (.prod t1 t2) × WorkP × List FuelTag) → Bool
  | some ((s1, s2), wp, []) =>
      match lLeF t1 s1 out1 with
      | false => false
      | true =>
        match lLeF t2 s2 out2 with | false => false | true => fWpOkG c0 0 c1 0 c2 c3 wp
  | _ => false

private noncomputable def checkWp1QL {t : PT} (outS : LShp t) (c0 cOn cOn2 cRo cCap : ℕ) :
    Option (LShp t × WorkP × List FuelTag) → Bool
  | some (s, wp, []) => match lLeF t s outS with | true => fWpOkG c0 0 cOn cOn2 cRo cCap wp | false => false
  | _ => false

private noncomputable def checkShortL {t : PT} : Option (LShp t × WorkP × List FuelTag) → Bool
  | some (_, _, []) => true | _ => false

private noncomputable def checkHon2L {t1 t2 : PT} (out1 : LShp t1) (out2 : LShp t2) :
    Option (LShp (.prod t1 t2) × WorkP × List FuelTag) → Bool
  | some ((s1, s2), _, []) => match lLeF t1 s1 out1 with | true => lLeF t2 s2 out2 | false => false
  | _ => false

private theorem checkWp2_gdhDom {a b1 b2 : PT} (c : Comp pqxdhOps pqGapDhIface [a] (.prod b1 b2))
    (ts : List FuelTag) (s : RShp (embedTy a)) (out1 : RShp (embedTy b1)) (out2 : RShp (embedTy b2))
    (c0 c1 c2 c3 : ℕ)
    (h : checkWp2L (lOfR b1 out1) (lOfR b2 out2) c0 c1 c2 c3
      (evalGdhCompFast fGdhQryDom true c ts (lOfR a s, ())) = true) :
    checkWp2 out1 out2 c0 c1 c2 c3
      (evalCompR SdI pqSigDdhHooksDom true ts (.cons s .nil) (mapComp tlAuthSigDdh (liftGdhComp c))) = true := by
  have heq : evalCompR SdI pqSigDdhHooksDom true ts (.cons s .nil) (mapComp tlAuthSigDdh (liftGdhComp c)) =
      (evalGdhCompFast fGdhQryDom true c ts (lOfR a s, ())).map (fun r => (lToR (.prod b1 b2) r.1, r.2)) := by
    exact (evalCompR_mapGdh pqSigDdhHooksDom true ts (.cons s .nil) c).trans
      (evalGdhCompFast_eq pqSigDdhHooksDom rfl fGdhQryDom fGdhQryDom_eq true c ts (.cons s .nil)).symm
  rw [heq]
  cases hr : evalGdhCompFast fGdhQryDom true c ts (lOfR a s, ()) with
  | none => simp [checkWp2L, hr] at h
  | some r =>
      rcases r with ⟨⟨s1, s2⟩, wp, rem⟩; cases rem with
      | cons _ _ => simp [checkWp2L, hr] at h
      | nil =>
          simp only [Option.map, checkWp2, PqAuthRegimeArms.wpOk, lToR_prod, ← fWpOkG_eq]
          rw [← lToR_ofR b1 out1, ← lToR_ofR b2 out2, ← lLeF_toR, ← lLeF_toR]
          simpa only [checkWp2L, hr, matchBool_and', Bool.and_assoc] using h

private theorem checkWp1Q_gdhDom {a b : PT} (c : Comp pqxdhOps pqGapDhIface [a] b)
    (ts : List FuelTag) (s : RShp (embedTy a)) (outS : RShp (embedTy b)) (c0 cOn cOn2 cRo cCap : ℕ)
    (h : checkWp1QL (lOfR b outS) c0 cOn cOn2 cRo cCap
      (evalGdhCompFast fGdhQryDom true c ts (lOfR a s, ())) = true) :
    checkWp1Q outS c0 cOn cOn2 cRo cCap
      (evalCompR SdI pqSigDdhHooksDom true ts (.cons s .nil) (mapComp tlAuthSigDdh (liftGdhComp c))) = true := by
  have heq : evalCompR SdI pqSigDdhHooksDom true ts (.cons s .nil) (mapComp tlAuthSigDdh (liftGdhComp c)) =
      (evalGdhCompFast fGdhQryDom true c ts (lOfR a s, ())).map (fun r => (lToR b r.1, r.2)) := by
    exact (evalCompR_mapGdh pqSigDdhHooksDom true ts (.cons s .nil) c).trans
      (evalGdhCompFast_eq pqSigDdhHooksDom rfl fGdhQryDom fGdhQryDom_eq true c ts (.cons s .nil)).symm
  rw [heq]
  cases hr : evalGdhCompFast fGdhQryDom true c ts (lOfR a s, ()) with
  | none => simp [checkWp1QL, hr] at h
  | some r =>
      rcases r with ⟨sr, wp, rem⟩; cases rem with
      | cons _ _ => simp [checkWp1QL, hr] at h
      | nil =>
          simp only [Option.map, checkWp1Q, PqAuthRegimeArms.wpOkQ, ← fWpOkG_eq]
          rw [← lToR_ofR b outS, ← lLeF_toR]
          simpa only [checkWp1QL, hr, matchBool_and] using h

private theorem checkShort_gdhShort {a b : PT} (c : Comp pqxdhOps pqGapDhIface [a] b)
    (ts : List FuelTag) (s : RShp (embedTy a))
    (h : checkShortL (evalGdhCompFast fGdhQryShort true c ts (lOfR a s, ())) = true) :
    checkShort (evalCompR SdI pqSigDdhHooksShort true ts (.cons s .nil) (mapComp tlAuthSigDdh (liftGdhComp c))) = true := by
  have heq : evalCompR SdI pqSigDdhHooksShort true ts (.cons s .nil) (mapComp tlAuthSigDdh (liftGdhComp c)) =
      (evalGdhCompFast fGdhQryShort true c ts (lOfR a s, ())).map (fun r => (lToR b r.1, r.2)) := by
    exact (evalCompR_mapGdh pqSigDdhHooksShort true ts (.cons s .nil) c).trans
      (evalGdhCompFast_eq pqSigDdhHooksShort rfl fGdhQryShort fGdhQryShort_eq true c ts (.cons s .nil)).symm
  rw [heq]
  cases hr : evalGdhCompFast fGdhQryShort true c ts (lOfR a s, ()) with
  | none => simp [checkShortL, hr] at h
  | some r => rcases r with ⟨_, _, rem⟩; cases rem with
      | nil => rfl
      | cons _ _ => simp [checkShortL, hr] at h

private theorem checkHon2_gdhHon {a b1 b2 : PT} (c : Comp pqxdhOps pqGapDhIface [a] (.prod b1 b2))
    (ts : List FuelTag) (s : RShp (embedTy a)) (out1 : RShp (embedTy b1)) (out2 : RShp (embedTy b2))
    (h : checkHon2L (lOfR b1 out1) (lOfR b2 out2)
      (evalGdhCompFast fGdhQryHon true c ts (lOfR a s, ())) = true) :
    checkHon2 out1 out2
      (evalCompR SdI pqSigDdhHooksHonest true ts (.cons s .nil) (mapComp tlAuthSigDdh (liftGdhComp c))) = true := by
  have heq : evalCompR SdI pqSigDdhHooksHonest true ts (.cons s .nil) (mapComp tlAuthSigDdh (liftGdhComp c)) =
      (evalGdhCompFast fGdhQryHon true c ts (lOfR a s, ())).map (fun r => (lToR (.prod b1 b2) r.1, r.2)) := by
    exact (evalCompR_mapGdh pqSigDdhHooksHonest true ts (.cons s .nil) c).trans
      (evalGdhCompFast_eq pqSigDdhHooksHonest rfl fGdhQryHon fGdhQryHon_eq true c ts (.cons s .nil)).symm
  rw [heq]
  cases hr : evalGdhCompFast fGdhQryHon true c ts (lOfR a s, ()) with
  | none => simp [checkHon2L, hr] at h
  | some r =>
      rcases r with ⟨⟨s1, s2⟩, _, rem⟩; cases rem with
      | cons _ _ => simp [checkHon2L, hr] at h
      | nil =>
          simp only [Option.map, checkHon2, lToR_prod]
          rw [← lToR_ofR b1 out1, ← lToR_ofR b2 out2, ← lLeF_toR, ← lLeF_toR]
          simpa only [checkHon2L, hr, matchBool_and] using h

end FastGdhEval

private def m5SendCore (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    SdComp [m5ArgTy authSendQAtomicTy]
      (.prod ArTy
        (.prod (embedTy fgSimTy)
          (.prod (embedTy sessAuxLegTy)
            (embedTy m5RecvExtraTy)))) :=
  mapComp tlAuthSigDdh (liftGdhComp (fgM5RecvSendShadowLegCH S F opk))

private def m5RecvCore (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    SdComp [m5ArgTy authRecvQAtomicTy]
      (.prod ArTy
        (.prod (embedTy fgSimTy)
          (embedTy sessAuxLegTy))) :=
  mapComp tlAuthSigDdh (liftGdhComp (fgM5RecvShadowBH S F opk))

private def m5FinCore (S : Setup) (F : AuthKindFuels) :
    SdComp
      [.prod (embedTy gs2Ty)
        (.list (.prod .nat (PB 32)))] (PB 32) :=
  mapComp tlAuthSigDdh (liftGdhComp (fgExtractM5RecvK S F))

section DirectCerts
attribute [local irreducible] checkWp1 checkWp1Q checkWp2 checkShort checkHon2
  evalCompR evalCompRGdh compLoopCaps compLitsLeBI compQPoly

private theorem m5SendCore_caps (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    compLoopCaps SdI (m5SendCore S F opk) = patM5RecvSend.map (fgCapPatVal S F) := by
  refine (compLoopCaps_mapGdh (fgM5RecvSendShadowLegCH S F opk)).trans ?_
  cases opk <;> as_aux_lemma => krfl
private theorem m5SendCore_lits (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    compLitsLeBI SdI rfl (2 ^ 32) (m5SendCore S F opk) = true := by
  refine (compLitsLeBI_mapGdh (2 ^ 32) (fgM5RecvSendShadowLegCH S F opk)).trans ?_
  cases opk <;> as_aux_lemma => krfl
private theorem m5SendCore_qPoly (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    checkQPoly 200 10 5 100 100 (compQPoly patM5RecvSend (m5SendCore S F opk)) = true := by
  refine (congrArg (checkQPoly 200 10 5 100 100)
    (compQPoly_mapGdh patM5RecvSend (fgM5RecvSendShadowLegCH S F opk))).trans ?_
  cases opk <;> as_aux_lemma => krfl
private theorem m5SendCore_dom_cert (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    checkWp2 respOnOutW (fgSimShpW nNext, (fgSessAuxShp nNext, m5ExtraShpW nNext))
      3699000000 299000000 2000000 0
      (evalCompR SdI pqSigDdhHooksDom true (patM5RecvSend.map fgCapPatTag)
        (.cons (fgSimShpW n0N, (fgSessAuxShp n0N, (m5ExtraShpW n0N, sendShW))) .nil)
        (m5SendCore S F opk)) = true := by
  unfold m5SendCore
  refine checkWp2_gdhDom (fgM5RecvSendShadowLegCH S F opk) _ _ _ _ _ _ _ _ ?_
  cases opk <;> krfl
private theorem m5SendCore_short_cert (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    checkShort (evalCompR SdI pqSigDdhHooksShort true (patM5RecvSend.map fgCapPatTag)
        (.cons (fgSimShpW n0N, (fgSessAuxShp n0N, (m5ExtraShpW n0N, sendShW))) .nil)
        (m5SendCore S F opk)) = true := by
  unfold m5SendCore
  refine checkShort_gdhShort (fgM5RecvSendShadowLegCH S F opk) _ _ ?_
  cases opk <;> krfl
private theorem m5SendCore_hon_cert (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    checkHon2 (respSendOutH S) (fgSimShpH nNext, (fgSessAuxShp nNext, m5ExtraShpH nNext))
      (evalCompR SdI pqSigDdhHooksHonest true (patM5RecvSend.map fgCapPatTag)
        (.cons (fgSimShpH n0N, (fgSessAuxShp n0N, (m5ExtraShpH n0N, sendShH))) .nil)
        (m5SendCore S F opk)) = true := by
  unfold m5SendCore
  refine checkHon2_gdhHon (fgM5RecvSendShadowLegCH S F opk) _ _ _ _ ?_
  cases opk <;> krfl

private theorem m5RecvCore_caps (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    compLoopCaps SdI (m5RecvCore S F opk) = (patM5Recv opk).map (fgCapPatVal S F) := by
  unfold m5RecvCore
  refine (compLoopCaps_mapGdh (fgM5RecvShadowBH S F opk)).trans ?_
  cases opk <;> as_aux_lemma => krfl
private theorem m5RecvCore_lits (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    compLitsLeBI SdI rfl (2 ^ 32) (m5RecvCore S F opk) = true := by
  unfold m5RecvCore
  refine (compLitsLeBI_mapGdh (2 ^ 32) (fgM5RecvShadowBH S F opk)).trans ?_
  cases opk <;> as_aux_lemma => krfl
private theorem m5RecvCore_qPoly (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    checkQPoly 200 10 5 100 100 (compQPoly (patM5Recv opk) (m5RecvCore S F opk)) = true := by
  unfold m5RecvCore
  refine (congrArg (checkQPoly 200 10 5 100 100)
    (compQPoly_mapGdh (patM5Recv opk) (fgM5RecvShadowBH S F opk))).trans ?_
  cases opk <;> as_aux_lemma => krfl
private theorem m5RecvCore_dom_cert (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    checkWp2 respOnOutW (fgSimShpW nNext, fgSessAuxShp nNext) 3699000000 299000000 2000000 0
      (evalCompR SdI pqSigDdhHooksDom true ((patM5Recv opk).map fgCapPatTag)
        (.cons (fgSimShpW n0N, (fgSessAuxShp n0N, (m5ExtraShpW n0N, recvShW))) .nil)
        (m5RecvCore S F opk)) = true := by
  unfold m5RecvCore
  refine checkWp2_gdhDom (fgM5RecvShadowBH S F opk) _ _ _ _ _ _ _ _ ?_
  cases opk <;> krfl
private theorem m5RecvCore_short_cert (S : Setup) (F : AuthKindFuels) (opk : Bool) (i : Fin 3) :
    checkShort (evalCompR SdI pqSigDdhHooksShort true ((patM5Recv opk).map fgCapPatTag)
        (.cons (fgSimShpW n0N, (fgSessAuxShp n0N, (m5ExtraShpW n0N, recvSh3 i))) .nil)
        (m5RecvCore S F opk)) = true := by
  unfold m5RecvCore
  refine checkShort_gdhShort (fgM5RecvShadowBH S F opk) _ _ ?_
  cases opk <;> fin_cases i <;> krfl
private theorem m5RecvCore_hon_cert (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    checkHon2 (respRecvOutH S) (fgSimShpH nNext, fgSessAuxShp nNext)
      (evalCompR SdI pqSigDdhHooksHonest true ((patM5Recv opk).map fgCapPatTag)
        (.cons (fgSimShpH n0N, (fgSessAuxShp n0N, (m5ExtraShpH n0N, recvShH))) .nil)
        (m5RecvCore S F opk)) = true := by
  unfold m5RecvCore
  refine checkHon2_gdhHon (fgM5RecvShadowBH S F opk) _ _ _ _ ?_
  cases opk <;> krfl
private theorem m5RecvCore_shortKem_hon_cert (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    checkHon2 (respRecvShortKemOutH S) (fgSimShpH nNext, fgSessAuxShp nNext)
      (evalCompR SdI pqSigDdhHooksHonest true ((patM5Recv opk).map fgCapPatTag)
        (.cons (fgSimShpH n0N, (fgSessAuxShp n0N, (m5ExtraShpH n0N, recvShShortH))) .nil)
        (m5RecvCore S F opk)) = true := by
  unfold m5RecvCore
  refine checkHon2_gdhHon (fgM5RecvShadowBH S F opk) _ _ _ _ ?_
  cases opk <;> krfl

private theorem m5FinCore_caps (S : Setup) (F : AuthKindFuels) :
    compLoopCaps SdI (m5FinCore S F) = patExtractM5RecvK.map (fgCapPatVal S F) := by
  refine (compLoopCaps_mapGdh (fgExtractM5RecvK S F)).trans ?_; as_aux_lemma => krfl
private theorem m5FinCore_lits (S : Setup) (F : AuthKindFuels) :
    compLitsLeBI SdI rfl (2 ^ 32) (m5FinCore S F) = true := by
  refine (compLitsLeBI_mapGdh (2 ^ 32) (fgExtractM5RecvK S F)).trans ?_; as_aux_lemma => krfl
private theorem m5FinCore_dom_cert (S : Setup) (F : AuthKindFuels) :
    checkWp1Q b32 100000000 300000000 100000 10000000 0
      (evalCompR SdI pqSigDdhHooksDom true (patExtractM5RecvK.map fgCapPatTag)
        (.cons ((fgParams2Shp, fgSimShpW n0N), (n0N, (n0N, b32))) .nil) (m5FinCore S F)) = true := by
  unfold m5FinCore
  refine checkWp1Q_gdhDom (fgExtractM5RecvK S F) _ _ _ _ _ _ _ _ ?_
  krfl
private theorem m5FinCore_noVar (S : Setup) (F : AuthKindFuels) :
    compTagsAllB (fun g => !isVarSigDdhTagB g) (m5FinCore S F) = true := by krfl

end DirectCerts

private theorem a1g2RecvKindFinish_eq (S : Setup) (b : QueryBudget) :
    a1g2RecvKindFinish S b =
      .bind (.ret (.pair (.fst (.fst (.fst .v0))) (.snd (.snd .v0))))
        (compRename (fun {_} => wk1) (m5FinCore S (SdF S b))) := rfl

private theorem m5Fin_noVar (S : Setup) (b : QueryBudget) :
    compTagsAllB (fun g => !isVarSigDdhTagB g) (a1g2RecvKindFinish S b) = true := by
  rw [a1g2RecvKindFinish_eq]; dsimp only [compTagsAllB]; rw [compTagsAllB_compRename]
  exact m5FinCore_noVar S (SdF S b)

private abbrev m5ArgExpr (qTy : Ty pqAtomicSig) :
    AtExpr [qTy, a1g2RecvShadowStTy, AqTy] (m5ArgTy qTy) :=
  .pair (.snd (.fst (.fst (.fst .v1)))) (.pair (auxSessSliceE (.snd (.fst .v1))) (.pair (.snd .v1) .v0))

private theorem a1gRecvArm_sendH_eq (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    a1gRecvArm_sendH S F opk =
      .ite (a1gHaltGuard2E F.K_on (.fst (.fst (.fst (.fst .v1)))) (.snd (.fst (.fst (.fst .v1)))))
        (.ret (.pair aNoneAtomicE .v1))
        (.bind (.bind (.ret (m5ArgExpr authSendQAtomicTy))
            (compRename (fun {_} => wk1) (m5SendCore S F opk)))
          (.ret (.pair (.fst .v0) (.pair (.pair
              (.pair (.pair (.fst (.fst (.fst (.fst .v2)))) (.fst (.snd .v0))) (.snd (.fst (.fst .v2))))
              (auxPutSessSliceE (.snd (.fst .v2)) (.fst (.snd (.snd .v0)))))
            (.snd (.snd (.snd .v0))))))) := rfl

private theorem a1gRecvArm_recvH_eq (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    a1gRecvArm_recvH S F opk =
      .ite (a1gHaltGuard2E F.K_on (.fst (.fst (.fst (.fst .v1)))) (.snd (.fst (.fst (.fst .v1)))))
        (.ret (.pair aNoneAtomicE .v1))
        (.bind (.bind (.ret (m5ArgExpr authRecvQAtomicTy))
            (compRename (fun {_} => wk1) (m5RecvCore S F opk)))
          (.ret (.pair (.fst .v0) (.pair (.pair
              (.pair (.pair (.fst (.fst (.fst (.fst .v2)))) (.fst (.snd .v0))) (.snd (.fst (.fst .v2))))
              (auxPutSessSliceE (.snd (.fst .v2)) (.snd (.snd .v0))))
            (.snd .v2))))) := rfl

private theorem fg_mem_gsupp_m5Send_neLen {S : Setup} {F : AuthKindFuels} {opk : Bool}
    {A : AnsPred SdI} {sim saux extra u i bu m0 m1}
    (hne : m0.length ≠ m1.length) {v}
    (hv : v ∈ gsupp SdI A
      (wireEval (m5SendCore S F opk) (.cons (sim, (saux, (extra, (u, (i, (bu, (m0, m1))))))) .nil))) :
    v = (.inl (), (sim, (saux, extra))) := by
  let a : (embedTy (.prod fgSimTy
      (.prod sessAuxLegTy
        (.prod m5RecvExtraTy sendQTy)))).denote :=
    (sim, (saux, (extra, (u, (i, (bu, (m0, m1)))))))
  have hDet : wireEval (mapComp tlAuthSigDdh (liftGdhComp (fgM5RecvSendShadowLegCH S F opk)))
        (embedEnv (.cons (projVal _ a) .nil)) =
      pure (.inl (), (embedVal fgSimTy (projVal _ sim),
        (embedVal sessAuxLegTy
          (projVal _ saux), embedVal m5RecvExtraTy (projVal _ extra)))) := by
    simp only [fgM5RecvSendShadowLegCH, fgM5RecvSendShadowCH,
      letV, Comp.iteC]
    rw [wl_letC, wl_letC, wl_letC, wl_letC, wl_ite]; split
    · exact wl_ret _ _
    · rw [wl_ite]; split
      · exact wl_ret _ _
      · rw [wl_letC, wl_letC, wl_letC, wl_letC, wl_letC, wl_letC, wl_letC, wl_letC, wl_ite]
        have hite : ∀ {α : Type} {c : Prop} [Decidable c] {x y : α}, c → (if c then x else y) = x :=
          fun h => by simp [h]
        rw [hite (by cases opk <;> (change (!decide (m0.length = m1.length)) = true; rw [decide_eq_false hne]; rfl))]
        exact wl_ret _ _
  simp only [embedEnv, embedVal_projVal] at hDet
  exact mem_gsupp_pure (Eq.mp (congrArg (fun w => v ∈ gsupp SdI A w) hDet) hv)

section M5CoresWrap
attribute [local irreducible] m5SendCore m5RecvCore m5FinCore

private theorem a1gRecvArm_sendH_unitQ_le (S : Setup) (b : QueryBudget) (opk : Bool) :
    let F := SdF S b
    (a1gRecvArm_sendH S F opk).queries (fun _ => 1) (fun _ => 0) ≤
      200 + 10 * F.K_on + 5 * F.K_ro + 100 * min F.K_on S.N_dh + 100 * F.M_sess := by
  dsimp only; rw [a1gRecvArm_sendH_eq]
  simp only [Comp.queries, compRename_queries, Nat.zero_add, Nat.add_zero, Nat.max_eq_right (Nat.zero_le _)]
  exact queries_unit_of_checkQPoly (m5SendCore_caps S _ opk) (m5SendCore_qPoly S _ opk)

private theorem a1gRecvArm_recvH_unitQ_le (S : Setup) (b : QueryBudget) (opk : Bool) :
    let F := SdF S b
    (a1gRecvArm_recvH S F opk).queries (fun _ => 1) (fun _ => 0) ≤
      200 + 10 * F.K_on + 5 * F.K_ro + 100 * min F.K_on S.N_dh + 100 * F.M_sess := by
  dsimp only; rw [a1gRecvArm_recvH_eq]
  simp only [Comp.queries, compRename_queries, Nat.zero_add, Nat.add_zero, Nat.max_eq_right (Nat.zero_le _)]
  exact queries_unit_of_checkQPoly (m5RecvCore_caps S _ opk) (m5RecvCore_qPoly S _ opk)

private theorem a1gRecvArm_sendH_neLen_gsupp {S : Setup} {F : AuthKindFuels} {opk : Bool}
    {A : AnsPred SdI} {u i bu m0 m1} {s : a1g2RecvShadowStTy.denote}
    {q : AqTy.denote} (hne : m0.length ≠ m1.length) {v}
    (hv : v ∈ gsupp SdI A
      (wireEval (a1gRecvArm_sendH S F opk) (.cons (u, (i, (bu, (m0, m1)))) (.cons s (.cons q .nil))))) :
    v = (.inl (), s) := by
  rw [a1gRecvArm_sendH_eq] at hv; dsimp only [wireEval] at hv; split at hv
  · exact mem_gsupp_pure hv
  · obtain ⟨y, hy, hv⟩ := mem_gsupp_bind hv
    obtain ⟨arg, harg, hy⟩ := mem_gsupp_bind hy
    rw [PqAuthRegimeArms.compRename_eq_renameM,
      wireEval_renameM
        (m5SendCore S F opk) (fun ⦃_⦄ => wk1) (.cons (t := m5ArgTy authSendQAtomicTy) arg .nil) _
        (fun _ v => by cases v with | zero => rfl | succ v => nomatch v)] at hy
    rw [mem_gsupp_pure harg] at hy
    rw [fg_mem_gsupp_m5Send_neLen hne hy] at hv; rw [mem_gsupp_pure hv]
    simp only [Expr.eval, Expr.v0, Expr.v2, Env.get]
    exact congrArg (fun a => (Sum.inl (), ((s.1.1, a), s.2))) (auxPutSessSliceE_cancel _ _ _ rfl rfl)

private theorem compOkAt_m5Wrap {S : Setup} {b : QueryBudget} {w M N0 : ℕ}
    (hc : RegimeCtx w M N0 (SdF S b)) (hN : 2 ^ 32 ≤ N0)
    {A : AnsPred SdI}
    {Q : ∀ g : SdI.Tag, (SdI.dom g).denote → Prop}
    {W : SiteD pqAtomicOps SdI}
    (hWf : W.f = SdOpX w) {qTy outTy : SdT}
    (core : SdComp [m5ArgTy qTy] outTy)
    (retE : AtExpr (outTy :: [qTy, a1g2RecvShadowStTy, AqTy])
      (.prod ArTy a1g2RecvShadowStTy))
    {xv : qTy.denote} {s : a1g2RecvShadowStTy.denote} {q : AqTy.denote}
    (hEnv : EfW w (.cons xv (.cons s (.cons q .nil))))
    (hStW1 : SatR w M N0 (fgA1gStShpW n0N) s.1)
    {Pcore : outTy.denote → Prop} {P : (ArTy.denote × a1g2RecvShadowStTy.denote) → Prop}
    {cap : ℕ} (hStay : P (.inl (), s))
    (hCore : CompOkAt SdI w A Q W core
      (.cons (s.1.1.1.2, ((auxSessSliceE (.snd (.fst .v1))).eval (.cons xv (.cons s (.cons q .nil))), (s.2, xv))) .nil)
      Pcore cap)
    (hRet : ∀ o, Pcore o →
      EwF w retE (.cons o (.cons xv (.cons s (.cons q .nil)))) ∧
      P (retE.eval (.cons o (.cons xv (.cons s (.cons q .nil))))) ∧
      exprWork (SdOpX w) retE (.cons o (.cons xv (.cons s (.cons q .nil)))) = 0) :
    let F := SdF S b
    CompOkAt SdI w A Q W
      (.ite (a1gHaltGuard2E F.K_on (.fst (.fst (.fst (.fst .v1)))) (.snd (.fst (.fst (.fst .v1)))))
        (.ret (.pair aNoneAtomicE .v1))
        (.bind (.bind (.ret (m5ArgExpr qTy)) (compRename (fun {_} => wk1) core)) (.ret retE)))
      (.cons xv (.cons s (.cons q .nil))) P ((100000 + 100000 * F.K_on) + cap) := by
  let ρ : Env [qTy, a1g2RecvShadowStTy, AqTy] := .cons xv (.cons s (.cons q .nil))
  have hG := a1gHaltGuard2E_ok hc hN (.fst (.fst (.fst (.fst .v1)))) (.snd (.fst (.fst (.fst .v1)))) ρ hEnv
    (wPa := 0) (wSim := 0) trivial le_rfl hStW1.1.1.1 trivial le_rfl hStW1.1.1.2
  have hSl := auxSessSlice_ok (.snd (.fst .v1)) ρ trivial rfl hStW1.2
  refine compOkAt_ite (we := 100000 + 100000 * (SdF S b).K_on) (wb := cap)
    hG.1 (by rw [hWf]; exact hG.2.trans (by omega))
    (fun _ => compOkAt_ret ⟨trivial, trivial⟩ hStay
      (by rw [hWf]; simp [exprWork, Expr.v1,
        aNoneAtomicE]))
    (fun _ => compOkAt_mono (compOkAt_bind hEnv
      (compOkAt_bind hEnv (compOkAt_ret (cap := 0) (P := fun arg => arg = (m5ArgExpr qTy).eval ρ)
        ⟨trivial, hSl.1, trivial, trivial⟩ rfl
        (by rw [hWf]; dsimp only [m5ArgExpr, exprWork]; rw [hSl.2.2]; rfl))
        fun arg _ hEq => by
          subst hEq
          exact compOkAt_compRename_eq wk1
            (pullEnv_of_get _ _ _ fun _ v => by cases v with | zero => rfl | succ v => nomatch v) hCore)
      fun o _ ho => by
        obtain ⟨h1, h2, h3⟩ := hRet o ho
        exact compOkAt_ret (cap := 0) h1 h2 (by rw [hWf, h3])) (fun _ h => h) (by omega))

private theorem m5ArgF {w : ℕ} {qTy : SdT} {xv : qTy.denote}
    {s : a1g2RecvShadowStTy.denote} {q : AqTy.denote}
    (hEnv : EfW w (.cons xv (.cons s (.cons q .nil)))) :
    VfW w (m5ArgTy qTy)
      (s.1.1.1.2, ((auxSessSliceE (.snd (.fst .v1))).eval (.cons xv (.cons s (.cons q .nil))), (s.2, xv))) :=
  ⟨hEnv.2.1.1.1.1.2, ⟨hEnv.2.1.1.2.1, hEnv.2.1.1.2.2.1, hEnv.2.1.1.2.2.2.2.1, hEnv.2.1.1.2.2.2.2.2.1⟩,
    hEnv.2.1.2, hEnv.1⟩

private theorem auxPut_fits_work {w : ℕ} {Γ} (eAux : AtExpr Γ _) (eSl : AtExpr Γ _)
    (ρ : Env Γ) (h1 : EwF w eAux ρ) (h2 : EwF w eSl ρ)
    (hw1 : exprWork (SdOpX w) eAux ρ = 0) (hw2 : exprWork (SdOpX w) eSl ρ = 0) :
    EwF w (auxPutSessSliceE eAux eSl) ρ ∧
      exprWork (SdOpX w) (auxPutSessSliceE eAux eSl) ρ = 0 :=
  ⟨⟨⟨h1, h2⟩, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩, by
    simp [auxPutSessSliceE,
      fgAuxMkE,
      auxFgRoAvlE,
      auxFgRootRoAvlE,
      auxRawAvlE,
      exprWork, Expr.v0, hw1, hw2]⟩

private theorem m5SendRet_ok {w M N0 : ℕ} {xv : authSendQAtomicTy.denote}
    {s : a1g2RecvShadowStTy.denote} {q : AqTy.denote}
    {rS : RShp ArTy} {simS : RShp (embedTy fgSimTy)} {exS : RShp (embedTy m5RecvExtraTy)}
    (hSt1 : SatR w M N0 (fgA1gStShpW n0N) s.1)
    {o : (Ty.prod ArTy (.prod (embedTy fgSimTy) (.prod (embedTy sessAuxLegTy) (embedTy m5RecvExtraTy)))).denote}
    (h1 : SatR w M N0 rS o.1) (h2 : SatR w M N0 simS o.2.1)
    (h3 : SatR w M N0 (fgSessAuxShp nNext) o.2.2.1) (h4 : SatR w M N0 exS o.2.2.2) :
    let ρ2 : Env _ := .cons o (.cons xv (.cons s (.cons q .nil)))
    let retE : AtExpr _ (.prod ArTy a1g2RecvShadowStTy) :=
      .pair (.fst .v0) (.pair (.pair (.pair (.pair (.fst (.fst (.fst (.fst .v2)))) (.fst (.snd .v0)))
        (.snd (.fst (.fst .v2)))) (auxPutSessSliceE (.snd (.fst .v2)) (.fst (.snd (.snd .v0))))) (.snd (.snd (.snd .v0))))
    EwF w retE ρ2 ∧
      (SatR w M N0 rS (retE.eval ρ2).1 ∧
        SatR w M N0 ((((fgParams2Shp, simS), n0N), fgAuxShpW nNext), exS) (retE.eval ρ2).2) ∧
      exprWork (SdOpX w) retE ρ2 = 0 := by
  have hPut := auxPutSessSlice_ok (.snd (.fst .v2)) (.fst (.snd (.snd .v0)))
    (.cons o (.cons xv (.cons s (.cons q .nil)))) trivial rfl hSt1.2 trivial rfl h3
  exact ⟨⟨trivial, ⟨⟨⟨⟨trivial, trivial⟩, trivial⟩, hPut.1⟩, trivial⟩⟩,
    ⟨h1, ⟨⟨⟨hSt1.1.1.1, h2⟩, hSt1.1.2⟩, hPut.2.1⟩, h4⟩,
    by simp only [exprWork, hPut.2.2]; simp [exprWork, Expr.v0, Expr.v2]⟩

private theorem m5RecvRet_ok {w M N0 : ℕ} {xv : authRecvQAtomicTy.denote}
    {s : a1g2RecvShadowStTy.denote} {q : AqTy.denote}
    {rS : RShp ArTy} {simS : RShp (embedTy fgSimTy)}
    (hSt1 : SatR w M N0 (fgA1gStShpW n0N) s.1)
    {o : (Ty.prod ArTy (.prod (embedTy fgSimTy) (embedTy sessAuxLegTy))).denote}
    (h1 : SatR w M N0 rS o.1) (h2 : SatR w M N0 simS o.2.1)
    (h3 : SatR w M N0 (fgSessAuxShp nNext) o.2.2) :
    let ρ2 : Env _ := .cons o (.cons xv (.cons s (.cons q .nil)))
    let retE : AtExpr _ (.prod ArTy a1g2RecvShadowStTy) :=
      .pair (.fst .v0) (.pair (.pair (.pair (.pair (.fst (.fst (.fst (.fst .v2)))) (.fst (.snd .v0)))
        (.snd (.fst (.fst .v2)))) (auxPutSessSliceE (.snd (.fst .v2)) (.snd (.snd .v0)))) (.snd .v2))
    EwF w retE ρ2 ∧
      (SatR w M N0 rS (retE.eval ρ2).1 ∧
        SatR w M N0 (((fgParams2Shp, simS), n0N), fgAuxShpW nNext) (retE.eval ρ2).2.1 ∧
        (retE.eval ρ2).2.2 = s.2) ∧
      exprWork (SdOpX w) retE ρ2 = 0 := by
  have hPut := auxPutSessSlice_ok (.snd (.fst .v2)) (.snd (.snd .v0))
    (.cons o (.cons xv (.cons s (.cons q .nil)))) trivial rfl hSt1.2 trivial rfl h3
  exact ⟨⟨trivial, ⟨⟨⟨⟨trivial, trivial⟩, trivial⟩, hPut.1⟩, trivial⟩⟩,
    ⟨h1, ⟨⟨⟨hSt1.1.1.1, h2⟩, hSt1.1.2⟩, hPut.2.1⟩, rfl⟩,
    by simp only [exprWork, hPut.2.2]; simp [exprWork, Expr.v0, Expr.v2]⟩

private theorem a1gRecvArm_sendH_dom {S : Setup} {b : QueryBudget} {w N0 : ℕ}
    (hc : RegimeCtx w 0 N0 (SdF S b)) (hN : 2 ^ 32 ≤ N0) (opk : Bool)
    {xv : authSendQAtomicTy.denote} {s : a1g2RecvShadowStTy.denote} {q : AqTy.denote}
    (hEnv : EfW w (.cons xv (.cons s (.cons q .nil))))
    (hX : SatR w 0 N0 sendShW xv) (hSt : SatR w 0 N0 (fgA1gRecvStShpW n0N) s) :
    let F := SdF S b
    SdDomOk w (a1gRecvArm_sendH S F opk) (.cons xv (.cons s (.cons q .nil)))
      (fun o => SatR w 0 N0 respOnOutW o.1 ∧ SatR w 0 N0 (fgA1gRecvStShpW nNext) o.2) (fgOnCap F) := by
  let F := SdF S b
  have hSl := auxSessSlice_ok (.snd (.fst .v1)) (.cons xv (.cons s (.cons q .nil))) trivial rfl hSt.1.2
  dsimp only; rw [a1gRecvArm_sendH_eq]
  refine compOkAt_mono (compOkAt_m5Wrap hc hN rfl (m5SendCore S F opk) _ hEnv hSt.1
    ⟨trivial, ⟨⟨⟨hSt.1.1.1.1, sat_of_le (a := fgSimShpW n0N) (b := fgSimShpW nNext) (by kernel_rfl) hSt.1.1.1.2⟩,
      hSt.1.1.2⟩, fgAux_to_nNext hSt.1.2⟩, m5Extra_to_nNext_W hSt.2⟩
    (certSD_dom2 (cap := 3699000000 + 299000000 * F.K_on + 2000000 * F.K_ro) hc
      (m5SendCore_dom_cert S F opk) (fgCapsOk_of_patEq S b (m5SendCore_caps S F opk))
      (fgTagsSmall_of_pat patM5RecvSend) (m5SendCore_lits S F opk) hN _ (envFitsW_singleton (m5ArgF hEnv))
      (absEnvSat_singleton (a := m5ArgTy authSendQAtomicTy) ⟨hSt.1.1.1.2, hSl.2.1, hSt.2, hX⟩)
      (OutP := fun o => SatR w 0 N0 respOnOutW o.1 ∧ SatR w 0 N0 (fgSimShpW nNext, (fgSessAuxShp nNext, m5ExtraShpW nNext)) o.2)
      (fun _ h1 h2 => ⟨h1, h2⟩) (by dsimp only [F]; clear * -; omega))
    fun _ ho => m5SendRet_ok hSt.1 ho.1 ho.2.1 ho.2.2.1 ho.2.2.2)
    (fun _ h => h) (by dsimp only [fgOnCap, F]; clear * -; omega)

private theorem a1gRecvArm_sendH_short {S : Setup} {b : QueryBudget} {w N0 : ℕ}
    (hc : RegimeCtx w 0 N0 (SdF S b)) (hN : 2 ^ 32 ≤ N0) (opk : Bool)
    {xv : authSendQAtomicTy.denote} {s : a1g2RecvShadowStTy.denote} {q : AqTy.denote}
    (hEnv : EfW w (.cons xv (.cons s (.cons q .nil))))
    (hX : SatR w 0 N0 sendShW xv) (hSt : SatR w 0 N0 (fgA1gRecvStShpW n0N) s) :
    compQFit SdShTr SigDdhDomQ (a1gRecvArm_sendH S (SdF S b) opk)
      (.cons xv (.cons s (.cons q .nil))) := by
  let F := SdF S b
  have hSl := auxSessSlice_ok (.snd (.fst .v1)) (.cons xv (.cons s (.cons q .nil))) trivial rfl hSt.1.2
  obtain ⟨_, hCore⟩ := certSD_short (c := m5SendCore S F opk) hc (m5SendCore_short_cert S F opk)
    (fgCapsOk_of_patEq S b (m5SendCore_caps S F opk)) (fgTagsSmall_of_pat patM5RecvSend)
    (m5SendCore_lits S F opk) hN _ (envFitsW_singleton (m5ArgF hEnv))
    (absEnvSat_singleton ⟨hSt.1.1.1.2, hSl.2.1, hSt.2, hX⟩)
  rw [a1gRecvArm_sendH_eq]
  exact (compOkAt_m5Wrap (P := fun _ => True) hc hN rfl (m5SendCore S F opk) _ hEnv hSt.1 trivial hCore fun o _ => by
    have hP := auxPut_fits_work (w := w) (.snd (.fst .v2)) (.fst (.snd (.snd .v0)))
      (.cons o (.cons xv (.cons s (.cons q .nil)))) trivial trivial rfl rfl
    exact ⟨⟨trivial, ⟨⟨⟨⟨trivial, trivial⟩, trivial⟩, hP.1⟩, trivial⟩⟩, trivial,
      by simp only [exprWork, hP.2]; simp [exprWork, Expr.v0, Expr.v2]⟩).2.2.1

private theorem a1gRecvArm_sendH_hon {S : Setup} {b : QueryBudget} {w M N0 : ℕ}
    (hc : RegimeCtx w M N0 (SdF S b)) (hN : 2 ^ 32 ≤ N0) (opk : Bool)
    {xv : authSendQAtomicTy.denote} {s : a1g2RecvShadowStTy.denote} {q : AqTy.denote}
    (hEnv : EfW w (.cons xv (.cons s (.cons q .nil))))
    (hX : SatR w M N0 sendShH xv) (hSt : SatR w M N0 (fgA1gRecvStShpH n0N) s) :
    ∃ cap, SdHonOk w (a1gRecvArm_sendH S (SdF S b) opk) (.cons xv (.cons s (.cons q .nil)))
      (fun o => SatR w M N0 (respSendOutH S) o.1 ∧ SatR w M N0 (fgA1gRecvStShpH nNext) o.2) cap := by
  let F := SdF S b
  have hSl := auxSessSlice_ok (.snd (.fst .v1)) (.cons xv (.cons s (.cons q .nil))) trivial rfl hSt.1.2
  obtain ⟨_, hCore⟩ := certSD_hon2 (c := m5SendCore S F opk) hc (m5SendCore_hon_cert S F opk)
    (fgCapsOk_of_patEq S b (m5SendCore_caps S F opk)) (fgTagsSmall_of_pat patM5RecvSend)
    (m5SendCore_lits S F opk) hN _ (envFitsW_singleton (m5ArgF hEnv))
    (absEnvSat_singleton (a := m5ArgTy authSendQAtomicTy) ⟨hSt.1.1.1.2, hSl.2.1, hSt.2, hX⟩)
    (OutP := fun o => SatR w M N0 (respSendOutH S) o.1 ∧ SatR w M N0 (fgSimShpH nNext, (fgSessAuxShp nNext, m5ExtraShpH nNext)) o.2)
    (fun _ h1 h2 => ⟨h1, h2⟩)
  rw [a1gRecvArm_sendH_eq]
  exact ⟨_, compOkAt_m5Wrap hc hN rfl (m5SendCore S F opk) _ hEnv (sat_of_le fgA1gStH_le_W hSt.1)
    ⟨trivial, ⟨⟨⟨hSt.1.1.1.1, sat_of_le (a := fgSimShpH n0N) (b := fgSimShpH nNext) (by kernel_rfl) hSt.1.1.1.2⟩,
      hSt.1.1.2⟩, fgAux_to_nNext hSt.1.2⟩, m5Extra_to_nNext_H hSt.2⟩ hCore
    fun _ ho => m5SendRet_ok (sat_of_le fgA1gStH_le_W hSt.1) ho.1 ho.2.1 ho.2.2.1 ho.2.2.2⟩

private theorem a1gRecvArm_recvH_dom {S : Setup} {b : QueryBudget} {w N0 : ℕ}
    (hc : RegimeCtx w 0 N0 (SdF S b)) (hN : 2 ^ 32 ≤ N0) (opk : Bool)
    {xv : authRecvQAtomicTy.denote} {s : a1g2RecvShadowStTy.denote} {q : AqTy.denote}
    (hEnv : EfW w (.cons xv (.cons s (.cons q .nil))))
    (hX : SatR w 0 N0 recvShW xv) (hSt : SatR w 0 N0 (fgA1gRecvStShpW n0N) s) :
    let F := SdF S b
    SdDomOk w (a1gRecvArm_recvH S F opk) (.cons xv (.cons s (.cons q .nil)))
      (fun o => SatR w 0 N0 respOnOutW o.1 ∧ SatR w 0 N0 (fgA1gRecvStShpW nNext) o.2) (fgOnCap F) := by
  let F := SdF S b
  have hSl := auxSessSlice_ok (.snd (.fst .v1)) (.cons xv (.cons s (.cons q .nil))) trivial rfl hSt.1.2
  have hExNext := m5Extra_to_nNext_W hSt.2
  dsimp only; rw [a1gRecvArm_recvH_eq]
  refine compOkAt_mono (compOkAt_m5Wrap hc hN rfl (m5RecvCore S F opk) _ hEnv hSt.1
    ⟨trivial, ⟨⟨⟨hSt.1.1.1.1, sat_of_le (a := fgSimShpW n0N) (b := fgSimShpW nNext) (by kernel_rfl) hSt.1.1.1.2⟩,
      hSt.1.1.2⟩, fgAux_to_nNext hSt.1.2⟩, hExNext⟩
    (certSD_dom2 (cap := 3699000000 + 299000000 * F.K_on + 2000000 * F.K_ro) hc
      (m5RecvCore_dom_cert S F opk) (fgCapsOk_of_patEq S b (m5RecvCore_caps S F opk))
      (fgTagsSmall_of_pat (patM5Recv opk)) (m5RecvCore_lits S F opk) hN _ (envFitsW_singleton (m5ArgF hEnv))
      (absEnvSat_singleton (a := m5ArgTy authRecvQAtomicTy) ⟨hSt.1.1.1.2, hSl.2.1, hSt.2, hX⟩)
      (OutP := fun o => SatR w 0 N0 respOnOutW o.1 ∧ SatR w 0 N0 (fgSimShpW nNext, fgSessAuxShp nNext) o.2)
      (fun _ h1 h2 => ⟨h1, h2⟩) (by dsimp only [F]; clear * -; omega))
    fun _ ho => let ⟨hf, ⟨h1, h2, hEq⟩, hw⟩ := m5RecvRet_ok hSt.1 ho.1 ho.2.1 ho.2.2
      ⟨hf, ⟨h1, h2, hEq ▸ hExNext⟩, hw⟩)
    (fun _ h => h) (by dsimp only [fgOnCap, F]; clear * -; omega)

private theorem a1gRecvArm_recvH_short {S : Setup} {b : QueryBudget} {w N0 : ℕ}
    (hc : RegimeCtx w 0 N0 (SdF S b)) (hN : 2 ^ 32 ≤ N0) (opk : Bool) (i : Fin 3)
    {xv : authRecvQAtomicTy.denote} {s : a1g2RecvShadowStTy.denote} {q : AqTy.denote}
    (hEnv : EfW w (.cons xv (.cons s (.cons q .nil))))
    (hX : SatR w 0 N0 (recvSh3 i) xv) (hSt : SatR w 0 N0 (fgA1gRecvStShpW n0N) s) :
    compQFit SdShTr SigDdhDomQ (a1gRecvArm_recvH S (SdF S b) opk)
      (.cons xv (.cons s (.cons q .nil))) := by
  let F := SdF S b
  have hSl := auxSessSlice_ok (.snd (.fst .v1)) (.cons xv (.cons s (.cons q .nil))) trivial rfl hSt.1.2
  obtain ⟨_, hCore⟩ := certSD_short (c := m5RecvCore S F opk) hc (m5RecvCore_short_cert S F opk i)
    (fgCapsOk_of_patEq S b (m5RecvCore_caps S F opk)) (fgTagsSmall_of_pat (patM5Recv opk))
    (m5RecvCore_lits S F opk) hN _ (envFitsW_singleton (m5ArgF hEnv))
    (absEnvSat_singleton ⟨hSt.1.1.1.2, hSl.2.1, hSt.2, hX⟩)
  rw [a1gRecvArm_recvH_eq]
  exact (compOkAt_m5Wrap (P := fun _ => True) hc hN rfl (m5RecvCore S F opk) _ hEnv hSt.1 trivial hCore fun o _ => by
    have hP := auxPut_fits_work (w := w) (.snd (.fst .v2)) (.snd (.snd .v0))
      (.cons o (.cons xv (.cons s (.cons q .nil)))) trivial trivial rfl rfl
    exact ⟨⟨trivial, ⟨⟨⟨⟨trivial, trivial⟩, trivial⟩, hP.1⟩, trivial⟩⟩, trivial,
      by simp only [exprWork, hP.2]; simp [exprWork, Expr.v0, Expr.v2]⟩).2.2.1

private theorem a1gRecvArm_recvH_hon_gen {S : Setup} {b : QueryBudget} {w M N0 : ℕ}
    (hc : RegimeCtx w M N0 (SdF S b)) (hN : 2 ^ 32 ≤ N0) (opk : Bool)
    {xShp : RShp authRecvQAtomicTy} {rShp : RShp ArTy}
    (hCert : checkHon2 rShp (fgSimShpH nNext, fgSessAuxShp nNext)
      (evalCompR SdI pqSigDdhHooksHonest true ((patM5Recv opk).map fgCapPatTag)
        (.cons (fgSimShpH n0N, (fgSessAuxShp n0N, (m5ExtraShpH n0N, xShp))) .nil)
        (m5RecvCore S (SdF S b) opk)) = true)
    (hNone : SatR w M N0 rShp (.inl ()))
    {xv : authRecvQAtomicTy.denote} {s : a1g2RecvShadowStTy.denote} {q : AqTy.denote}
    (hEnv : EfW w (.cons xv (.cons s (.cons q .nil))))
    (hX : SatR w M N0 xShp xv) (hSt : SatR w M N0 (fgA1gRecvStShpH n0N) s) :
    ∃ cap, SdHonOk w (a1gRecvArm_recvH S (SdF S b) opk) (.cons xv (.cons s (.cons q .nil)))
      (fun o => SatR w M N0 rShp o.1 ∧ SatR w M N0 (fgA1gStShpH nNext) o.2.1 ∧ o.2.2 = s.2) cap := by
  let F := SdF S b
  have hSl := auxSessSlice_ok (.snd (.fst .v1)) (.cons xv (.cons s (.cons q .nil))) trivial rfl hSt.1.2
  obtain ⟨_, hCore⟩ := certSD_hon2 (c := m5RecvCore S F opk) hc hCert
    (fgCapsOk_of_patEq S b (m5RecvCore_caps S F opk)) (fgTagsSmall_of_pat (patM5Recv opk))
    (m5RecvCore_lits S F opk) hN _ (envFitsW_singleton (m5ArgF hEnv))
    (absEnvSat_singleton (a := m5ArgTy authRecvQAtomicTy) ⟨hSt.1.1.1.2, hSl.2.1, hSt.2, hX⟩)
    (OutP := fun o => SatR w M N0 rShp o.1 ∧ SatR w M N0 (fgSimShpH nNext, fgSessAuxShp nNext) o.2)
    (fun _ h1 h2 => ⟨h1, h2⟩)
  rw [a1gRecvArm_recvH_eq]
  exact ⟨_, compOkAt_m5Wrap hc hN rfl (m5RecvCore S F opk) _ hEnv (sat_of_le fgA1gStH_le_W hSt.1)
    ⟨hNone, ⟨⟨⟨hSt.1.1.1.1, sat_of_le (a := fgSimShpH n0N) (b := fgSimShpH nNext) (by kernel_rfl) hSt.1.1.1.2⟩,
      hSt.1.1.2⟩, fgAux_to_nNext hSt.1.2⟩, rfl⟩ hCore
    fun _ ho => m5RecvRet_ok (sat_of_le fgA1gStH_le_W hSt.1) ho.1 ho.2.1 ho.2.2⟩

private theorem a1g2RecvKindFinish_dom {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k ≤ 2 * b.q_total + 1)
    {s : a1g2RecvShadowStTy.denote} (bv : Bool)
    (hSt : SatR w 0 (fgN0 b k) (fgA1gRecvStShpW n0N) s) :
    SdDomOk w
      (a1g2RecvKindFinish S b) (.cons s (.cons bv .nil)) (fun o => o.length ≤ 32)
      (1000000000 + 500000000 * (authKindCounts b 0 * (authKindCounts b 0 + 1)) +
        50000000 * authKindCounts b 1) := by
  let F := SdF S b
  have hc := fgCtx hs (M := 0) (Nat.zero_le _) (by omega : k ≤ 2 * b.q_total + 2)
  have hN := fgN0_ge_2p32 b k
  have hStF := sat_a1gRecvStW_to_fits hc hSt
  have hEnv : EfW w (.cons s (.cons (t := .bool) bv .nil)) :=
    envFitsW_cons hStF (envFitsW_cons (a := .bool) (x := bv) trivial trivial)
  have hCore := certSD_dom1Q (c := m5FinCore S F) hc (m5FinCore_dom_cert S F)
    (fgCapsOk_of_patEq S b (m5FinCore_caps S F)) (fgTagsSmall_of_pat patExtractM5RecvK)
    (m5FinCore_lits S F) hN (.cons (t := .prod (embedTy gs2Ty)
      (.list (.prod .nat (PB 32)))) (s.1.1.1, s.2.2) .nil)
    (envFitsW_singleton (a := .prod (embedTy gs2Ty)
      (.list (.prod .nat (PB 32)))) ⟨hStF.1.1.1, hStF.2.2⟩)
    (absEnvSat_singleton (a := .prod (embedTy gs2Ty)
      (.list (.prod .nat (PB 32)))) (s := ((fgParams2Shp, fgSimShpW n0N), (n0N, (n0N, b32))))
      ⟨hSt.1.1.1, hSt.2.2⟩) (fun _ ho => ho.1)
    (cap := 100000000 + 300000000 * F.K_on + 100000 * (F.K_on * F.K_on) + 10000000 * F.K_ro)
    (by dsimp only [F]; clear * -; omega)
  have hKon : F.K_on = authKindCounts b 0 := AuthKindFuels.K_on_eq_M_on S b
  have hKro : F.K_ro ≤ authKindCounts b 1 + authKindCounts b 0 := AuthKindFuels.K_ro_le_sum S b
  have hm : authKindCounts b 0 * (authKindCounts b 0 + 1) =
      authKindCounts b 0 * authKindCounts b 0 + authKindCounts b 0 := by rw [Nat.mul_add, Nat.mul_one]
  rw [a1g2RecvKindFinish_eq]
  refine compOkAt_mono (compOkAt_bind hEnv
    (compOkAt_ret (cap := 0) (P := fun v => v = (s.1.1.1, s.2.2)) ⟨trivial, trivial⟩ rfl (by rfl))
    fun v _ hv => by
      subst hv
      exact compOkAt_compRename_eq wk1
        (pullEnv_of_get _ _ _ fun _ x => by cases x with | zero => rfl | succ x => nomatch x) hCore)
    (fun _ h => h) (by rw [hKon] at *; omega)

end M5CoresWrap

/-! ## §4. Full 12-Arm `a1g2RecvKindHandleH` Certs & Guarded Queries -/

private theorem encode_nat_le12 {k : ℕ} (hk : k < 31) : (BitCodec.encode k).length ≤ 12 := by
  have := encode_nat_len_le k
  have := Nat.log_lt_of_lt_pow (by positivity) (by omega : k + 1 < 2 ^ 5); omega

private theorem encode_rdec_le_of_respSendOutH_div18 {S : Setup} {w idx N0 n : ℕ}
    (hn : authWireMin ≤ n) (t : AuthQuery S) {rv : (authCodec S).R.denote}
    (hr : AbsVal.Sat pqBaseAbs w (authCodec S).R
      (RShp.toAbsVal (n / 18) idx N0 (authCodec S).R (respSendOutH S)) rv) :
    (BitCodec.encode ((authCodec S).rdec t rv)).length ≤ n := by
  have hMin : 400000 ≤ n := le_trans (by decide : 400000 ≤ authWireMin) hn
  have hBE : ∀ {k : ℕ} {bs : Bytes}, bs.length ≤ k → (BitCodec.encode bs).length ≤ 9 * k + 2 :=
    fun h => by rw [encode_bytes_len]; omega
  have hU32 : ∀ u : UInt32, (BitCodec.encode u).length = 32 := fun _ => by simp [BitCodec.encode]
  have hOptU32 : ∀ o : Option UInt32, (BitCodec.encode o).length ≤ 33 := fun o => by
    cases o <;> simp [BitCodec.encode]
  have hPkm : ∀ (ik ek : Bytes) (sId : UInt32) (oId? : Option UInt32) (pqId : UInt32)
      (kct eph pqm act : Bytes),
      ik.length ≤ 32 → ek.length ≤ 32 → kct.length ≤ 1568 → eph.length ≤ 32 →
      pqm.length ≤ 8192 → act.length ≤ 24 + 1 * (n / 18) →
      (BitCodec.encode (⟨⟨ik, ek, sId, oId?, pqId, kct⟩, eph, pqm, act⟩ :
        PreKeyMsg)).length ≤ 95000 + 9 * (n / 18) := by
    intro ik ek sId oId? pqId kct eph pqm act h1 h2 h3 h4 h5 h6
    have e1 := hBE h1; have e2 := hBE h2; have e3 := hBE h3
    have e4 := hBE h4; have e5 := hBE h5; have e6 := hBE h6; have u2 := hOptU32 oId?
    change (((BitCodec.encode ik ++ BitCodec.encode ek ++ BitCodec.encode sId ++
      BitCodec.encode oId? ++ BitCodec.encode pqId ++ BitCodec.encode kct) ++
      BitCodec.encode eph ++ BitCodec.encode pqm ++ BitCodec.encode act)).length ≤ _
    simp only [List.length_append, hU32]; omega
  have hC : ∀ {c : ℕ} {m : ℕ+} {bs : Bytes},
      AbsVal.Sat pqBaseAbs w (PB m) (RShp.toAbsVal (n / 18) idx N0 (PB m) (bC c)) bs → bs.length ≤ c :=
    fun h => by simpa [bC, LinB.const, LinB.eval, RShp.toAbsVal, PqAuthRegimeDomain.BaseShp.toAbsVal,
      PqAuthRegimeDomain.pbDom, PqAuthRegimeDomain.pqLevPred] using h.1
  rcases rv with ⟨⟩ | _ | _ | _ | _ | msg | ⟨⟨d1, d2, d3⟩, rk, ck, msg⟩ | _ | _ | _ | _ | _
  · have := encode_nat_le12 (k := 0) (by decide); change (BitCodec.encode (0 : ℕ)).length ≤ n; omega
  · cases hr
  · cases hr
  · cases hr
  · cases hr
  · rcases msg with ⟨⟨ik, ek, spkId, opk?, pqId, kct⟩, eph, pqm, act⟩
    obtain ⟨⟨s1, s2, -, -, -, s3⟩, s4, s5, s6⟩ := hr
    have hm := hPkm ik ek spkId opk? pqId kct eph pqm act (hC s1) (hC s2) (hC s3) (hC s4) (hC s5) s6.1
    have := encode_nat_le12 (k := 5) (by decide)
    change (BitCodec.encode (5 : ℕ) ++ BitCodec.encode (⟨⟨ik, ek, spkId, opk?, pqId, kct⟩, eph, pqm, act⟩ :
      PreKeyMsg)).length ≤ n
    simp only [List.length_append]; omega
  · rcases msg with ⟨⟨ik, ek, spkId, opk?, pqId, kct⟩, eph, pqm, act⟩
    obtain ⟨⟨hd1, hd2, hd3⟩, hrk, hck, ⟨⟨s1, s2, -, -, -, s3⟩, s4, s5, s6⟩⟩ := hr
    have hm := hPkm ik ek spkId opk? pqId kct eph pqm act (hC s1) (hC s2) (hC s3) (hC s4) (hC s5) s6.1
    have e1 := hBE (hC hd1); have e2 := hBE (hC hd2); have e3 := hBE (hC hd3)
    have e4 := hBE (hC hrk); have e5 := hBE (hC hck); dsimp only at e1 e2 e3 e4 e5
    have := encode_nat_le12 (k := 6) (by decide)
    change (BitCodec.encode (6 : ℕ) ++ (BitCodec.encode d1 ++ BitCodec.encode d2 ++ BitCodec.encode d3) ++
      BitCodec.encode rk ++ BitCodec.encode ck ++ BitCodec.encode (⟨⟨ik, ek, spkId, opk?, pqId, kct⟩, eph, pqm, act⟩ :
        PreKeyMsg)).length ≤ n
    simp only [List.length_append]; omega
  all_goals cases hr

private abbrev recvLiftArms (S : Setup) (F : AuthKindFuels) : A1gLiftArms a1g2RecvShadowStTy :=
  ⟨fun arm => a1gRecvLiftA1gArm arm, a1gRecvArm_sendH S F true, a1gRecvArm_sendH S F false,
    a1gRecvArm_recvH S F true, a1gRecvArm_recvH S F false⟩

private theorem a1g2RecvKindHandleH_gdh58 (S : Setup) (b : QueryBudget) :
    QueriesIn (fun g => gdh58InRangeB g = true) (a1g2RecvKindHandleH S b) :=
  a1g2Dispatch_gdh58 (SdF S b) (recvLiftArms S (SdF S b))
    (fun c => compTagsAllB_a1gRecvLiftA1gArm gdh58InRangeB c)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

section A1gRecvHandleCerts
attribute [local irreducible] a1gArm_initPrin a1gArm_corrupt a1gArm_genSPKH a1gArm_genOPK
  a1gArm_roQuery a1gArm_roRootQueryH a1gArm_revealDh a1gArm_registerKey
  a1gRecvArm_sendH a1gRecvArm_recvH a1gRecvLiftA1gArm

private theorem recvArmEnvF {w : ℕ} {pTy : SdT} {p : pTy.denote}
    {st : a1g2RecvShadowStTy.denote} {q : AqTy.denote}
    (hst : VfW w a1g2RecvShadowStTy st) (hq : VfW w AqTy q)
    (hp : VfW w pTy p) :
    EfW w (.cons (t := pTy) p (.cons st (.cons q .nil))) :=
  ⟨hp, hst, hq, trivial⟩

private theorem a1g2RecvKindHandleH_dom {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k ≤ 2 * b.q_total + 1)
    {s : a1g2RecvShadowStTy.denote} (t : AuthQuery S) (hlen : ((authGame S).encQ t).length ≤ n)
    (hSt : SatR w 0 (fgN0 b k) (fgA1gRecvStShpW n0N) s) :
    let F := SdF S b
    SdDomOk w
      (a1g2RecvKindHandleH S b) (SdQEnv s t)
      (fun v => NoDhSecretsAuth v.1 ∧
        AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal 0 0 (fgN0 b (k + 1)) _ (fgA1gRecvStShpW n0N)) v.2 ∧
        (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤
          if (authGame S).kind t = 0 then fgRespOnMax else 3000)
      (if (authGame S).kind t = 0 then fgOnCap F else fgOffCap F) := by
  let F := SdF S b
  have hc := fgCtx hs (M := 0) (Nat.zero_le _) (by omega : k ≤ 2 * b.q_total + 2)
  have hN := fgN0_ge_2p32 b k; have hStF := sat_a1gRecvStW_to_fits hc hSt
  have hQF := fg_q_fits hs t hlen; have hExNext := m5Extra_to_nNext_W hSt.2
  have hStepW : ∀ st' : a1g2RecvShadowStTy.denote,
      SatR w 0 (fgN0 b k) (fgA1gRecvStShpW nNext) st' →
      AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal 0 0 (fgN0 b (k + 1)) _ (fgA1gRecvStShpW n0N)) st' :=
    fun _ h => ⟨sat_noM_step fgA1gStW_nNext_noM fgA1gStW_leShift (fgN0_step b k) h.1,
      sat_noM_step m5ExtraW_nNext_noM m5ExtraW_leShift (fgN0_step b k) h.2⟩
  have hOnP : ∀ o : ArTy.denote × a1g2RecvShadowStTy.denote, (authGame S).kind t = 0 →
      SatR w 0 (fgN0 b k) respOnOutW o.1 ∧
      SatR w 0 (fgN0 b k) (fgA1gRecvStShpW nNext) o.2 →
      NoDhSecretsAuth o.1 ∧
        AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal 0 0 (fgN0 b (k + 1)) _ (fgA1gRecvStShpW n0N)) o.2 ∧
        (BitCodec.encode ((authCodec S).rdec t o.1)).length ≤
          if (authGame S).kind t = 0 then fgRespOnMax else 3000 := fun o hk0 ⟨h1, h2⟩ => by
    obtain ⟨hno, hl⟩ := respOnOutW_noDh_and_len t h1
    exact ⟨hno, hStepW _ h2, by simp [hk0, fgRespOnMax, hl]⟩
  unfold a1g2RecvKindHandleH
  refine a1g2Dispatch_dom hs hk t hlen (recvLiftArms S F) _ s.1 hStF.1 hSt.1 ?_ ?_ ?_
  · rintro _ _ _ _ arm (⟨rfl, hk0, rfl⟩ | ⟨rfl, hk1, rfl⟩) hpF hArm
    · exact compOkAt_mono (compOkAt_a1gRecvLiftA1gArm arm (recvArmEnvF hStF hQF hpF) hArm)
        (fun o ho => hOnP o hk0 ⟨ho.1.1, ho.1.2, ho.2 ▸ hExNext⟩) (by simp [hk0])
    · refine compOkAt_mono (compOkAt_a1gRecvLiftA1gArm arm (recvArmEnvF hStF hQF hpF) hArm)
        (fun o ho => ?_) (by simp [hk1])
      obtain ⟨hno, hl⟩ := respOffOutW_noDh_and_len t ho.1.1
      exact ⟨hno, hStepW _ ⟨ho.1.2, ho.2 ▸ hExNext⟩,
        by rw [hk1]; simp only [Nat.one_ne_zero, ↓reduceIte]; exact hl.trans (by decide)⟩
  · intro opk x hk0 hxF hx
    cases opk <;> exact compOkAt_mono
      (a1gRecvArm_sendH_dom hc hN _ (recvArmEnvF hStF hQF hxF) hx hSt)
      (fun _ h => hOnP _ hk0 h) le_rfl
  · intro opk x hk0 hxF hx
    cases opk <;> exact compOkAt_mono
      (a1gRecvArm_recvH_dom hc hN _ (recvArmEnvF hStF hQF hxF) hx hSt)
      (fun _ h => hOnP _ hk0 h) le_rfl

private theorem a1g2RecvKindHandleH_short {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k ≤ 2 * b.q_total + 1)
    {s : a1g2RecvShadowStTy.denote} (t : AuthQuery S) (hlen : ((authGame S).encQ t).length ≤ n)
    (hSt : SatR w 0 (fgN0 b k) (fgA1gRecvStShpW n0N) s) :
    compQFit SdShTr SigDdhDomQ
      (a1g2RecvKindHandleH S b) (SdQEnv s t) := by
  let F := SdF S b
  have hc := fgCtx hs (M := 0) (Nat.zero_le _) (by omega : k ≤ 2 * b.q_total + 2)
  have hN := fgN0_ge_2p32 b k; have hStF := sat_a1gRecvStW_to_fits hc hSt; have hQF := fg_q_fits hs t hlen
  unfold a1g2RecvKindHandleH
  refine a1g2Dispatch_short hs hk t hlen (recvLiftArms S F) s.1 hStF.1 hSt.1
    (fun arm hpF ⟨_, hArm⟩ => (compOkAt_a1gRecvLiftA1gArm arm (recvArmEnvF hStF hQF hpF) hArm).2.2.1)
    (fun opk _ hxF hx => by cases opk <;> exact a1gRecvArm_sendH_short hc hN _ (recvArmEnvF hStF hQF hxF) hx hSt)
    (fun opk i _ hxF hx => by cases opk <;> exact a1gRecvArm_recvH_short hc hN _ i (recvArmEnvF hStF hQF hxF) hx hSt)

private theorem a1g2RecvKindHandleH_hon {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k ≤ 2 * b.q_total + 1)
    {s : a1g2RecvShadowStTy.denote} (t : AuthQuery S) (hlen : ((authGame S).encQ t).length ≤ n)
    (hSt : SatR w (n / 18) (fgN0 b k) (fgA1gRecvStShpH n0N) s) :
    ∀ v ∈ gsupp SdI SdHonA
      (wireEval (a1g2RecvKindHandleH S b) (SdQEnv s t)),
      (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ n ∧
        AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal (n / 18) 0 (fgN0 b (k + 1)) _ (fgA1gRecvStShpH n0N)) v.2 := by
  let F := SdF S b
  have hn18 : n / 18 ≤ 2 ^ 20 := by have := hs.2.2.1; change n ≤ 2 ^ 20 at this; omega
  have hc18 := fgCtx hs (M := n / 18) hn18 (by omega : k ≤ 2 * b.q_total + 2)
  have hN := fgN0_ge_2p32 b k
  have hSt10 : SatR w 0 (fgN0 b k) (fgA1gStShpH n0N) s.1 :=
    sat_noM_mono fgA1gStH_noM le_rfl hSt.1
  have hStF : VfW w a1g2RecvShadowStTy s :=
    ⟨sat_a1gStW_to_fits hc18 (sat_of_le fgA1gStH_le_W hSt.1),
      valFitsW_of_sat_rshp hc18 m5ExtraH_capsOk hSt.2⟩
  have hQF := fg_q_fits hs t hlen; have hS := hs.2.2.2.1
  have hExStay : AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal (n / 18) 0 (fgN0 b (k + 1)) _ (m5ExtraShpH n0N)) s.2 :=
    m5ExtraH_step (m5Extra_to_nNext_H hSt.2)
  have hStStay : AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal (n / 18) 0 (fgN0 b (k + 1)) _ (fgA1gRecvStShpH n0N)) s :=
    ⟨sat_noM_step fgA1gStH_nNext_noM fgA1gStH_leShift (fgN0_step b k) (sat_of_le (by kernel_rfl) hSt.1), hExStay⟩
  have hSend : ∀ (opk : Bool) (u i bu m0 m1),
      (m0.length = m1.length → SatR w (n / 18) (fgN0 b k) sendShH (u, (i, (bu, (m0, m1))))) →
      VfW w authSendQAtomicTy (u, (i, (bu, (m0, m1)))) →
      ∀ v ∈ gsupp SdI SdHonA
        (wireEval (a1gRecvArm_sendH S F opk) (.cons (u, (i, (bu, (m0, m1)))) (SdQEnv s t))),
        (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ n ∧
          AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal (n / 18) 0 (fgN0 b (k + 1)) _ (fgA1gRecvStShpH n0N)) v.2 := by
    intro opk u i bu m0 m1 hqFn hxF v hv
    by_cases hEq : m0.length = m1.length
    · obtain ⟨_, hC⟩ := a1gRecvArm_sendH_hon hc18 hN opk (recvArmEnvF hStF hQF hxF) (hqFn hEq) hSt
      obtain ⟨h1, h2⟩ := hC.2.1 v hv
      exact ⟨encode_rdec_le_of_respSendOutH_div18 hs.2.1 _ h1,
        ⟨sat_noM_step fgA1gStH_nNext_noM fgA1gStH_leShift (fgN0_step b k) h2.1, m5ExtraH_step h2.2⟩⟩
    · rw [a1gRecvArm_sendH_neLen_gsupp hEq hv]
      exact ⟨encode_rdec_le_of_respFitR hs.2.1 _ hlen (.inl ()) trivial, hStStay⟩
  have hRecv : ∀ (opk : Bool) (x : authRecvQAtomicTy.denote) (msg : PreKeyMsg),
      VfW w authRecvQAtomicTy x →
      (165 ≤ msg.hdr.kemCt.length → msg.aeadCt.length ≤ n ∧
        AbsVal.Sat pqBaseAbs w authRecvQAtomicTy
          (RShp.toAbsVal (max (n / 18) msg.aeadCt.length) 0 (fgN0 b k) _ recvShH) x ∧
        ∀ r, AbsVal.Sat pqBaseAbs w _
            (RShp.toAbsVal (max (n / 18) msg.aeadCt.length) 0 (fgN0 b k) _ (respRecvOutH S)) r →
          (BitCodec.encode ((authCodec S).rdec t r)).length ≤ n) →
      (¬ 165 ≤ msg.hdr.kemCt.length →
        SatR w (n / 18) (fgN0 b k) recvShShortH x) →
      ∀ v ∈ gsupp SdI SdHonA
        (wireEval (a1gRecvArm_recvH S F opk) (SdPQE x s t)),
        (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ n ∧
          AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal (n / 18) 0 (fgN0 b (k + 1)) _ (fgA1gRecvStShpH n0N)) v.2 := by
    intro opk x msg hxF hLong hShort v hv
    by_cases hKem : 165 ≤ msg.hdr.kemCt.length
    · obtain ⟨hCt, hq, hRLen⟩ := hLong hKem
      let M' := max (n / 18) msg.aeadCt.length
      have hM' : M' ≤ 2 ^ 20 := by have := hs.2.2.1; change n ≤ 2 ^ 20 at this; omega
      have hcM' := fgCtx hs (M := M') hM' (by omega : k ≤ 2 * b.q_total + 2)
      have hStM' := AbsVal.sat_mono pqBaseAbs w _ _ _ s
        (toAbsVal_mono_M (M1 := n / 18) (M2 := M') (I := 0) (N0 := fgN0 b k)
          (Nat.le_max_left _ _) a1g2RecvShadowStTy (fgA1gRecvStShpH n0N)) hSt
      obtain ⟨_, hC⟩ := a1gRecvArm_recvH_hon_gen hcM' hN opk (m5RecvCore_hon_cert S _ opk)
        trivial (recvArmEnvF hStF hQF hxF) hq hStM'
      obtain ⟨h1, h2, hEq⟩ := hC.2.1 v hv
      exact ⟨hRLen v.1 h1, ⟨sat_noM_step fgA1gStH_nNext_noM fgA1gStH_leShift (fgN0_step b k) h2, hEq ▸ hExStay⟩⟩
    · obtain ⟨_, hC⟩ := a1gRecvArm_recvH_hon_gen hc18 hN opk (m5RecvCore_shortKem_hon_cert S _ opk)
        trivial (recvArmEnvF hStF hQF hxF) (hShort hKem) hSt
      obtain ⟨h1, h2, hEq⟩ := hC.2.1 v hv
      exact ⟨encode_rdec_le_of_respFitR hs.2.1 _ hlen v.1 (respRecvShortKemOutH_to_respFitR h1),
        ⟨sat_noM_step fgA1gStH_nNext_noM fgA1gStH_leShift (fgN0_step b k) h2, hEq ▸ hExStay⟩⟩
  unfold a1g2RecvKindHandleH
  refine a1g2Dispatch_hon hs hk t hlen (recvLiftArms S F) _ s.1 hStF.1 hSt10
    (fun hpF ⟨_, hArm⟩ v hv => by
      obtain ⟨⟨h1, h2⟩, hEq⟩ := (compOkAt_a1gRecvLiftA1gArm _ (recvArmEnvF hStF hQF hpF) hArm).2.1 v hv
      exact ⟨encode_rdec_le_of_respFitR hs.2.1 t hlen v.1 (respBaseOutH_to_respFitR h1),
        ⟨sat_noM_step fgA1gStH_nNext_noM fgA1gStH_leShift (fgN0_step b k) h2, hEq ▸ hExStay⟩⟩)
    (fun u i bu m0 m1 ht => by
      subst ht; exact hSend true _ _ _ _ _ (fun hEq => by
        have hM := (auth_sendQ_len_le hlen).1 u i bu m0 m1 rfl hEq
        exact authQuerySendShpH_sat (w := w) (N0 := fgN0 b k) (idx := 0) (M := n / 18)
          hS hN hs.2.2.1 _ (Or.inl ⟨u, i, bu, m0, m1, rfl, hM, hEq ▸ hM⟩) hlen) hQF)
    (fun u i bu m0 m1 ht => by
      subst ht; exact hSend false _ _ _ _ _ (fun hEq => by
        have hM := (auth_sendQ_len_le hlen).2 u i bu m0 m1 rfl hEq
        exact authQuerySendShpH_sat (w := w) (N0 := fgN0 b k) (idx := 0) (M := n / 18)
          hS hN hs.2.2.1 _ (Or.inr ⟨u, i, bu, m0, m1, rfl, hM, hEq ▸ hM⟩) hlen) hQF)
    (fun k0 j o msg ht => by
      subst ht; exact hRecv true _ msg hQF
        (fun hKem => ⟨((auth_recvQ_ct_le hlen).1 k0 j o msg rfl).trans (Nat.div_le_self _ _),
          authQueryRecvShpH_sat (w := w) (N0 := fgN0 b k) (idx := 0) (M := max (n / 18) msg.aeadCt.length)
            hS hN hs.2.2.1 _ (Or.inl ⟨k0, j, o, msg, rfl, Nat.le_max_right _ _⟩) hlen,
          fun _ h1 => encode_rdec_le_of_respRecvOutH hs.2.1 hlen hKem (Or.inl ⟨o, rfl⟩) h1⟩)
        (fun hKem => authQueryRecvShortKemShpH_sat (w := w) (N0 := fgN0 b k) (idx := 0) (M := n / 18)
          hS hN hs.2.2.1 _ (Or.inl ⟨k0, j, o, msg, rfl, by omega⟩) hlen))
    (fun k0 j l msg ht => by
      subst ht; exact hRecv false _ msg hQF
        (fun hKem => ⟨((auth_recvQ_ct_le hlen).2 k0 j l msg rfl).trans (Nat.div_le_self _ _),
          authQueryRecvShpH_sat (w := w) (N0 := fgN0 b k) (idx := 0) (M := max (n / 18) msg.aeadCt.length)
            hS hN hs.2.2.1 _ (Or.inr ⟨k0, j, l, msg, rfl, Nat.le_max_right _ _⟩) hlen,
          fun _ h1 => encode_rdec_le_of_respRecvOutH hs.2.1 hlen hKem (Or.inr ⟨l, rfl⟩) h1⟩)
        (fun hKem => authQueryRecvShortKemShpH_sat (w := w) (N0 := fgN0 b k) (idx := 0) (M := n / 18)
          hS hN hs.2.2.1 _ (Or.inr ⟨k0, j, l, msg, rfl, by omega⟩) hlen))

private theorem a1gRecv_handle_guardedQ {S : Setup} {b : QueryBudget} {w : ℕ} (hw0 : 0 < w)
    (s : a1g2RecvShadowStTy.denote) (t : AuthQuery S)
    (hQ : compQFit (I := PqCanonKeyIndArmLeaves.kiSdJ w hw0)
      (SdShReS w hw0) SigDdhDomQ
      (reSampC (pqBaseSampFn w hw0) (canonAuTruncC tightWidths (a1g2RecvKindHandleH S b)))
      (SdQEnv s t)) :
    GuardedQueriesWithin (PqCanonKeyIndArmLeaves.kiSdJ w hw0)
      (SdShReS w hw0) SigDdhDomQ (fun _ => 1)
      (pqCanonQKind S b (b.q_ro + b.q_roRoot) (authQueryKind t))
      (wireEval (reSampC (pqBaseSampFn w hw0) (canonAuTruncC tightWidths (a1g2RecvKindHandleH S b)))
        (SdQEnv s t)) := by
  let F := SdF S b
  have hF0 : F.K_on = min b.q_on b.q_total := AuthKindFuels.K_on_eq_M_on S b
  have hF1 : F.K_ro ≤ min (b.q_ro + b.q_roRoot) b.q_total + min b.q_on b.q_total :=
    AuthKindFuels.K_ro_le_sum S b
  have hMs : F.M_sess = min (min b.q_on b.q_total) S.N_sess_tot := rfl
  have hQ0V : pqCanonQKind S b (b.q_ro + b.q_roRoot) 0 =
      8 * min (b.q_ro + b.q_roRoot) b.q_total + 16 * min b.q_on b.q_total +
      128 * (min (min b.q_on b.q_total) S.N_dh + min (min b.q_on b.q_total) S.N_sess_tot) + 2500 := rfl
  exact a1g_handle_guardedQ_of_lift hw0 (recvLiftArms S F)
    (fun c => by dsimp only [recvLiftArms]; unfold a1gRecvLiftA1gArm; simp [Comp.queries, compRename_queries]) s t hQ
    ((a1gRecvArm_sendH_unitQ_le S b true).trans (by dsimp only [F] at hF0 hF1 hMs; rw [hQ0V, hF0, hMs]; omega))
    ((a1gRecvArm_sendH_unitQ_le S b false).trans (by dsimp only [F] at hF0 hF1 hMs; rw [hQ0V, hF0, hMs]; omega))
    ((a1gRecvArm_recvH_unitQ_le S b true).trans (by dsimp only [F] at hF0 hF1 hMs; rw [hQ0V, hF0, hMs]; omega))
    ((a1gRecvArm_recvH_unitQ_le S b false).trans (by dsimp only [F] at hF0 hF1 hMs; rw [hQ0V, hF0, hMs]; omega))

private theorem a1g2RecvKindHandleH_kind1_short {S : Setup} {b : QueryBudget}
    (s : a1g2RecvShadowStTy.denote) (t : AuthQuery S) (hk1 : (authGame S).kind t = 1) :
    compQFit SdShTr SigDdhDomQ (a1g2RecvKindHandleH S b)
      (SdQEnv s t) :=
  dispatchAuthQ_kind1_short s t hk1
    (by rw [compTagsAllB_a1gRecvLiftA1gArm]; kernel_rfl)
    (by rw [compTagsAllB_a1gRecvLiftA1gArm]; kernel_rfl)

end A1gRecvHandleCerts

/-! ## §5. `SigGdhCoreInst` Assembly & Closed `authM5GdhRecvCert_closed` -/

section GdhRecvCoreIrred
attribute [local irreducible] a1g2RecvKindInit a1g2RecvKindHandleH a1g2RecvKindFinish
  CanonComp.mapQueryComp reSampC clampPhase1

private theorem gdhRecvClosedPkg (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    AuthGdhReach2.SigGdhClosedPkg S b w n hs (a1g2RecvKindProgH S b)
      (gdhWire (authGame S)).cIn (gdhWire (authGame S)).cOut GdhInHonest
      (canonAuTGdhRecvNatRCG S b hs.1.1 n (gdhRecvFuels S b n))
      (gdhRecvSplitNums S b).gdh gdhChalPreds
      ![authGdhQueryBudget S b, 2 * min S.N_spk_tot S.N_recv, gdhPrimQueryBudget S b] :=
  mkGdhClosed hs (a1g2RecvKindProgH S b)
    (canonAuTGdhRecvNatRCG S b hs.1.1 n (gdhRecvFuels S b n))
    (gdhRecvSplitNums S b).gdh (n / 18) (fgA1gRecvStShpW n0N) (fgA1gRecvStShpH n0N)
    ⟨a1gRecvSt_sameNats, a1g2RecvH_pqAuthMFOpB S b, a1g2RecvH_inRange S b,
      ⟨compReq_reSamp_canonAuTrunc_le hs.1.1 _ (authPhaseB_clampPhase1 (a1g2RecvH_init_pb S b)) (compNB_clampPhase1 (a1g2RecvH_init_nb S b)) (by decide),
       compReq_reSamp_canonAuTrunc_le hs.1.1 _ (a1g2RecvH_handle_pb S b) (a1g2RecvH_handle_nb S b) (by decide),
       compReq_reSamp_canonAuTrunc_le hs.1.1 _ (a1g2RecvH_finish_pb S b) (a1g2RecvH_finish_nb S b) (by decide)⟩,
      (a1g2RecvKindProgH_splitCert S b).fix_le, (a1g2RecvKindProgH_splitCert S b).split_le,
      fun k _ hk hR => sat_a1gRecvStW_to_fits (fgCtx hs (M := 0) (Nat.zero_le _) (by omega)) hR,
      fun _ _ t hk hlen hR => a1g2RecvKindHandleH_dom hs hk t hlen hR,
      a1g2RecvKindHandleH_gdh58 S b, (a1g2RecvKindProgH_splitCert S b).on_le, (a1g2RecvKindProgH_splitCert S b).off_le,
      queries_zero_of_noQ _ (a1g2RecvKindInit_noQ S b), a1g2RecvInit_noVar S b, m5Fin_noVar S b,
      fun _ _ t hk hlen hR => a1g2RecvKindHandleH_short hs hk t hlen hR,
      fun s t hk1 => a1g2RecvKindHandleH_kind1_short s t hk1,
      fun s t hQ => a1gRecv_handle_guardedQ (pos64 hs.1.1) s t hQ,
      fun _ huv v hv => AbsVal.sat_mono pqBaseAbs w a1g2RecvShadowStTy _ _ _
        (toAbsVal_mono_M (Nat.zero_le (n / 18)) _ _)
        ((a1g2RecvKindInit_gen hs rfl pqSigDdhHooksHonest_sound (fgA1gRecvStShpH n0N)
          (a1g2RecvKindInit_hon_cert S b) (huv.1.trans (by decide)) (huv.2.trans (by decide))).2.1 v hv),
      fun _ _ t hk hlen hSt => a1g2RecvKindHandleH_hon hs hk t hlen hSt⟩
    rfl
    (fun _ h1 h2 => a1g2RecvKindInit_gen hs rfl (pqSigDdhHooksDom_sound_plus hs.1.2 (Nat.zero_le _))
      (fgA1gRecvStShpW n0N) (a1g2RecvKindInit_dom_cert S b) h1 h2)
    (fun _ _ bv hk hR => a1g2RecvKindFinish_dom hs (by omega) bv hR)
    (gdhRecvSplitNums_cOn S b) (gdhRecvSplitNums_cOff S b)
    (by have hG := a1g2RecvH_totalCost_le_RAM S b
        unfold CostedReduction.totalCost at hG; dsimp only [a1g2RecvKindProgH] at hG ⊢; omega)
    (by have h1 := (a1g2RecvKindProgH_splitCert S b).fix_le; have h2 := (a1g2RecvKindProgH_splitCert S b).split_le
        dsimp only [a1g2RecvKindProgH] at h1 ⊢; omega)
    (a1g2RecvKindProgH_ddhBounded S b) (a1g2RecvKindProgH_sigBounded S b)
    (a1g2RecvKindProgH_primBounded S b)

/-- **Closed Audit-M5 Arm 4 (`gdhRecv`)**: `a1g2RecvKindProg` Word-RAM certificate
(`0` open hypotheses). -/
def authM5GdhRecvCert_closed (S : Setup) : AuthM5GdhRecvCert S where
  red := authM5GdhRecvRed S
  tight b w n hs := by
    rw [authM5GdhRecvRed_of_ge64 S b hs.1.1 n]
    exact TightCert1.of_raw (D_tight := 2 ^ 30) (nfbN₀ := 48) (K_pc := 23)
      (auth_gdhRecv_rawStats hs (gdhRecvFuels S b n)) natFieldBits_two_pow_22_le
  res b w n hs := by
    obtain ⟨h1, h2, h3⟩ := au_gdhRecv_fuels_okT S b hs
    have pkg := gdhRecvClosedPkg S b hs
    rw [authM5GdhRecvRed_of_ge64 S b hs.1.1 n]
    exact authM5_res1_of_raw (auth_gdhRecv_rawStats hs (gdhRecvFuels S b n))
      ⟨h1, h2, h3, pkg.hHalts, pkg.hHon, pkg.hQC⟩
  adv_eq b w n hs A hFit P hP hSpqr := by
    have pkg := gdhRecvClosedPkg S b hs
    have hBnd := pqxdhAuth1KeyKind_gdhRecv_bounded S b A
    rw [authM5GdhRecvRed_of_ge64 S b hs.1.1 n]
    exact authM5_gdh_adv_eq hs.1 (a1g2RecvKindProg S b) (a1g2RecvKindProgH S b)
      (a1g2RecvH_inRange S b) hP hSpqr (fun U V hUV => (pkg.hKD A hFit (U, V) hUV).1)
      (fun U V hUV => (pkg.hKD A hFit (U, V) hUV).2)
      (fun U V hUV => a1g2RecvKindProgH_elim S b P hP (fun _ => A.1.run) (U, V) hUV)
      (fun U V => a1g2RecvKindProgH_primBounded S b A (U, V)) hBnd.1 hBnd.2.1

end GdhRecvCoreIrred

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5GdhRecvCert

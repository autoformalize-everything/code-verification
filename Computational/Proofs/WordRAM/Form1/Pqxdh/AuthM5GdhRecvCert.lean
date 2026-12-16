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
  all_goals as_aux_lemma => kernel_rfl

private theorem a1g2RecvKindInit_caps (S : Setup) (b : QueryBudget) :
    compLoopCaps SdI (a1g2RecvKindInit S b) = [] := by
  unfold a1g2RecvKindInit a1g2RecvInitDsl fgInitRecv2Dsl sampleRoleRecv2C
    sampleSpkPair2C
  simp only [bindV]
  repeat' split
  all_goals as_aux_lemma => kernel_rfl

private theorem a1g2RecvKindInit_dom_cert (S : Setup) (b : QueryBudget) :
    checkWp1 ((), fgA1gRecvStShpW n0N) 15000000 0 0 0
      (evalCompR SdI pqSigDdhHooksDom false []
        (.cons (b32, b32) .nil) (a1g2RecvKindInit S b)) = true := by
  unfold a1g2RecvKindInit a1g2RecvInitDsl fgInitRecv2Dsl sampleRoleRecv2C
    sampleSpkPair2C
  simp only [bindV]
  repeat' split
  all_goals as_aux_lemma => kernel_rfl

private theorem a1g2RecvKindInit_hon_cert (S : Setup) (b : QueryBudget) :
    checkWp1 ((), fgA1gRecvStShpH n0N) 15000000 0 0 0
      (evalCompR SdI pqSigDdhHooksHonest false []
        (.cons (b32, b32) .nil) (a1g2RecvKindInit S b)) = true := by
  unfold a1g2RecvKindInit a1g2RecvInitDsl fgInitRecv2Dsl sampleRoleRecv2C
    sampleSpkPair2C
  simp only [bindV]
  repeat' split
  all_goals as_aux_lemma => kernel_rfl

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
    repeat' first | exact True.intro | constructor | exact hAux | exact h0 | exact h1 | exact h2 | exact h3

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

private theorem m5SendCore_caps (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    compLoopCaps SdI (m5SendCore S F opk) = patM5RecvSend.map (fgCapPatVal S F) := by
  cases opk <;> kernel_rfl
private theorem m5SendCore_lits (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    compLitsLeBI SdI rfl (2 ^ 32) (m5SendCore S F opk) = true := by
  cases opk <;> kernel_rfl
private theorem m5SendCore_qPoly (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    checkQPoly 200 10 5 100 100 (compQPoly patM5RecvSend (m5SendCore S F opk)) = true := by
  cases opk <;> kernel_rfl
private theorem m5SendCore_dom_cert (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    checkWp2 respOnOutW (fgSimShpW nNext, (fgSessAuxShp nNext, m5ExtraShpW nNext))
      3699000000 299000000 2000000 0
      (evalCompR SdI pqSigDdhHooksDom true (patM5RecvSend.map fgCapPatTag)
        (.cons (fgSimShpW n0N, (fgSessAuxShp n0N, (m5ExtraShpW n0N, sendShW))) .nil)
        (m5SendCore S F opk)) = true := by cases opk <;> kernel_rfl
private theorem m5SendCore_short_cert (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    checkShort (evalCompR SdI pqSigDdhHooksShort true (patM5RecvSend.map fgCapPatTag)
        (.cons (fgSimShpW n0N, (fgSessAuxShp n0N, (m5ExtraShpW n0N, sendShW))) .nil)
        (m5SendCore S F opk)) = true := by cases opk <;> kernel_rfl
private theorem m5SendCore_hon_cert (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    checkHon2 (respSendOutH S) (fgSimShpH nNext, (fgSessAuxShp nNext, m5ExtraShpH nNext))
      (evalCompR SdI pqSigDdhHooksHonest true (patM5RecvSend.map fgCapPatTag)
        (.cons (fgSimShpH n0N, (fgSessAuxShp n0N, (m5ExtraShpH n0N, sendShH))) .nil)
        (m5SendCore S F opk)) = true := by cases opk <;> kernel_rfl

private theorem m5RecvCore_caps (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    compLoopCaps SdI (m5RecvCore S F opk) = (patM5Recv opk).map (fgCapPatVal S F) := by
  cases opk <;> kernel_rfl
private theorem m5RecvCore_lits (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    compLitsLeBI SdI rfl (2 ^ 32) (m5RecvCore S F opk) = true := by
  cases opk <;> kernel_rfl
private theorem m5RecvCore_qPoly (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    checkQPoly 200 10 5 100 100 (compQPoly (patM5Recv opk) (m5RecvCore S F opk)) = true := by
  cases opk <;> kernel_rfl
private theorem m5RecvCore_dom_cert (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    checkWp2 respOnOutW (fgSimShpW nNext, fgSessAuxShp nNext) 3699000000 299000000 2000000 0
      (evalCompR SdI pqSigDdhHooksDom true ((patM5Recv opk).map fgCapPatTag)
        (.cons (fgSimShpW n0N, (fgSessAuxShp n0N, (m5ExtraShpW n0N, recvShW))) .nil)
        (m5RecvCore S F opk)) = true := by cases opk <;> kernel_rfl
private theorem m5RecvCore_short_cert (S : Setup) (F : AuthKindFuels) (opk : Bool) (i : Fin 3) :
    checkShort (evalCompR SdI pqSigDdhHooksShort true ((patM5Recv opk).map fgCapPatTag)
        (.cons (fgSimShpW n0N, (fgSessAuxShp n0N, (m5ExtraShpW n0N, recvSh3 i))) .nil)
        (m5RecvCore S F opk)) = true := by cases opk <;> fin_cases i <;> kernel_rfl
private theorem m5RecvCore_hon_cert (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    checkHon2 (respRecvOutH S) (fgSimShpH nNext, fgSessAuxShp nNext)
      (evalCompR SdI pqSigDdhHooksHonest true ((patM5Recv opk).map fgCapPatTag)
        (.cons (fgSimShpH n0N, (fgSessAuxShp n0N, (m5ExtraShpH n0N, recvShH))) .nil)
        (m5RecvCore S F opk)) = true := by cases opk <;> kernel_rfl
private theorem m5RecvCore_shortKem_hon_cert (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    checkHon2 (respRecvShortKemOutH S) (fgSimShpH nNext, fgSessAuxShp nNext)
      (evalCompR SdI pqSigDdhHooksHonest true ((patM5Recv opk).map fgCapPatTag)
        (.cons (fgSimShpH n0N, (fgSessAuxShp n0N, (m5ExtraShpH n0N, recvShShortH))) .nil)
        (m5RecvCore S F opk)) = true := by cases opk <;> kernel_rfl

private theorem m5FinCore_caps (S : Setup) (F : AuthKindFuels) :
    compLoopCaps SdI (m5FinCore S F) = patExtractM5RecvK.map (fgCapPatVal S F) := by
  kernel_rfl
private theorem m5FinCore_lits (S : Setup) (F : AuthKindFuels) :
    compLitsLeBI SdI rfl (2 ^ 32) (m5FinCore S F) = true := by kernel_rfl
private theorem m5FinCore_dom_cert (S : Setup) (F : AuthKindFuels) :
    checkWp1Q b32 100000000 300000000 100000 10000000 0
      (evalCompR SdI pqSigDdhHooksDom true (patExtractM5RecvK.map fgCapPatTag)
        (.cons ((fgParams2Shp, fgSimShpW n0N), (n0N, (n0N, b32))) .nil) (m5FinCore S F)) = true := by
  kernel_rfl
private theorem m5FinCore_noVar (S : Setup) (F : AuthKindFuels) :
    compTagsAllB (fun g => !isVarSigDdhTagB g) (m5FinCore S F) = true := by kernel_rfl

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

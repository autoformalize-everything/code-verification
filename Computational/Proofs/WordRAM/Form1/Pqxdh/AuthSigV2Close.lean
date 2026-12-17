/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WInterface  -- proof-setup: allow-public-import
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.SignalPqxdh.AtomicLift
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhBoundsH
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhChalBoundsH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeySig
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostRo
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.Auto.AbsDomain
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.PqMFNodesAuth1
import Computational.Proofs.WordRAM.Compile.PqMFTightAuth
import Computational.Proofs.WordRAM.Compile.PqMFTightLink
import Computational.Proofs.WordRAM.Compile.PqMFTightRawAuth
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhReach2
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfCore
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigV2Reach
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst
import Computational.Proofs.WordRAM.Form1.Pqxdh.Desc
import Computational.Proofs.WordRAM.Form1.Pqxdh.Link
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeArms
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeComp
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeDomain
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeExpr
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimePrim
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts
import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly
import Computational.Proofs.WordRAM.Native.PqPhaseCodec
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer

/-!
# Closed Audit-M5 Word-RAM Certificate for `Auth.sig` (`AuthSigV2Close`)

Untrusted, proofs only (`Computational/Proofs/WordRAM/Form1/Pqxdh/`, `std3` axioms only).
Instantiates the shared `SigGdhCoreInst` engine (`AuthSigV2Reach`) using the shared relational
`fgCoreArm_*` certificates (`AuthGdhReach2`) plus `a1sSendCheckLegCH` and `a1s2Kind{Init,Finish}`,
closing **Audit-M5 Arm 1 / 10 (`sig`)**: `authM5SigCert_closed (S : Setup) : AuthM5SigCert S`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigV2Close

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec WireCodec)
open _root_.ReductionDsl (Comp Env Expr PB Ty Var bits bundleV pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery Bytes QueryBudget Setup SetupFits32 isDdhChalQuery isPrimQuery
  isSigChalQuery)
open _root_.SignalPqxdh.Costed (authCodec pqAuthSigAndDdhIface preKeyMsgV)
open _root_.SignalPqxdh.Security (authChalIfaceDdhQueryWeight authChalIfacePrimQueryWeight
  authChalIfaceSigQueryWeight authGdhQueryBudget authKindCounts authQueryKind gdhPrimQueryBudget
  samplerZeroQueryWeight)
open _root_.SignalPqxdh.Security.RAM (authGame sigWire)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (a1sDummyPa a1sInit2Dsl a1sMk a1sStTy bindV
  emptyAuthStE emptySimE fgSimTy letV)
open Computational.Proofs.MainSecurity.BitCodecProofs (lawfulBitCodec_prod)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiAuthSigDdh embedTy mapComp mapExpr mapSamp
  tlAuthSigDdh)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhBoundsH
  (a1s2KindProgH_primBounded_gdhPrimQueryBudget a1sArm_roRootQueryH_prim_le a1sArm_sendH_prim_le)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhChalBoundsH
  (a1s2KindProgH_ddhBounded a1s2KindProgH_sigBounded a1sArm_roRootQueryH_ddh_le
   a1sArm_roRootQueryH_sig_eq a1sArm_sendH_ddh_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  aNoneAtomicE authQueryAtomicTy authRecvQAtomicTy authRespAtomicTy authSendQAtomicTy emptyRoAvlE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1s2KindFinish
  a1s2KindInit a1s2ShadowStTy a1sArm_corrupt a1sArm_genOPK a1sArm_initPrin a1sArm_recv
  a1sArm_registerKey a1sArm_revealDh a1sArm_roQuery a1sCaseAPa2AtomicE a1sDelegateCoreArm
  a1sIsFrozenE a1sPutSimSigBE a1sSigBAtomicE a1sSimAtomicE a1sWrapNonSendArm emptyFgAuthShadowAuxE
  emptyFgRoAvlE emptyFgRootRoAvlE fgAuxMkE fgCoreArm_corrupt fgCoreArm_genOPK fgCoreArm_initPrin
  fgCoreArm_recv fgCoreArm_registerKey fgCoreArm_roQuery fgCoreOutTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlEmptyE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn
  (a1sArm_corrupt_ddh_le a1sArm_corrupt_prim_le a1sArm_corrupt_sig_le a1sArm_genOPK_ddh_le
   a1sArm_genOPK_prim_le a1sArm_genOPK_sig_le a1sArm_initPrin_ddh_le a1sArm_initPrin_prim_le
   a1sArm_initPrin_sig_le a1sArm_recv_ddh_le a1sArm_recv_prim_le a1sArm_recv_sig_le
   a1sArm_registerKey_ddh_le a1sArm_registerKey_prim_le a1sArm_registerKey_sig_le
   a1sArm_revealDh_ddh_le a1sArm_revealDh_prim_le a1sArm_revealDh_sig_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostRo
  (a1sArm_roQuery_ddh_le a1sArm_roQuery_prim_le a1sArm_roQuery_sig_eq)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (a1s2KindHandleH
  a1s2KindProgH a1sArm_genSPKH a1sArm_roRootQueryH a1sArm_sendH a1sSendCheckLegCH
  fgCoreArm_genSPKH fgCoreArm_roRootQueryH fgCoreArm_sendH)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bytes_len)
open Computational.Proofs.WordRAM.Compile.Auto.AbsDomain (AbsVal BoolAbs)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (compFitsW_val)
open Computational.Proofs.WordRAM.Compile.CompileSim (GuardedQueriesWithin compQFit)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqMFNodesAuth1 (a1s2H_finish_nb a1s2H_handle_nb
  a1s2H_init_nb)
open Computational.Proofs.WordRAM.Compile.PqMFTightAuth (a1s2H_finish_pb a1s2H_handle_pb
  a1s2H_init_pb authPhaseB_clampPhase1 compNB_clampPhase1)
open Computational.Proofs.WordRAM.Compile.PqMFTightLink (TightCert1)
open Computational.Proofs.WordRAM.Compile.PqMFTightRawAuth (auth_sig_rawStats)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (pbPairSer_t)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (dec_enc lawful_bytes)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhReach2
  (FgCapPat FgCoreView FgSpecArms FgViewOk SigDdhDomPlus SigGdhCloseCore a1sCaseAPa2AtomicE_ok
   a1sIsFrozenE_ok absEnvSat_singleton certSD_dom1 certSD_dom2 certSD_hon1 certSD_hon2 certSD_short
   compOkAt_a1sDelegateCoreArm compOkAt_a1sWrapNonSendArm compOkAt_ite compOkAt_liftCs1
   dispatchAuthQ_kind1_short envFitsW_cons envFitsW_singleton fgA1sShadowH_leShift
   fgA1sShadowH_le_W fgA1sShadowH_nNext_noM fgA1sShadowH_noM fgA1sShadowShpH fgA1sShadowShpW
   fgA1sShadowW_leShift fgA1sShadowW_nNext_noM fgA1sStShpH fgA1sStShpW fgAuxShpW fgCapPatTag
   fgCapPatVal fgCapsOk_of_patEq fgCoreArm_recv_dom fgCoreArm_recv_hon fgCoreArm_recv_short
   fgCoreArm_sendH_dom fgCoreArm_sendH_hon fgCoreArm_sendH_neLen_gsupp fgCoreArm_sendH_short
   fgCoreDispatch_dom fgCoreDispatch_hon fgCoreDispatch_short fgCtx fgHonRecv_unpack
   fgHonSend_unpack fgN0 fgN0_ge_2p32 fgN0_step fgOffCap fgRespOnMax fgSimH_leNext fgSimShpH
   fgSimShpW fgTBOn fgTagsSmall_of_pat fg_handle_guardedQ fg_q_fits fg_q_sendNoOpkW_sat
   fg_q_sendOpkW_sat fg_tB_off_of_wp gsupp_a1sDelegateCoreArm mkSigGdhClosed sat_a1sShadowW_to_fits
   sat_noM_mono sat_noM_step sat_of_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WInterface (AuthM5SigCert authM5_res1_of_raw)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfCore (pos64)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigV2Reach
  (AqTy ArTy AtExpr EfW EwF HonestSigDdhAnsR SatR SdComp SdDomOk SdF SdHonA SdHonOk SdI SdOpX
   SdPQE SdQEnv SdReS SdShOk SdShReS SdShTr SdT SdTrA SigDdhDomQ VfW canonAuTruncC_queries_unit
   compFlatUnitQ
   compOkAt_clampPhase1_pb32 compOkAt_of_checkHon1F compOkAt_of_checkWp1F
   compQFit_canonAuTruncC_reSamp_short compQFit_of_compTagsAllB compReq_reSamp_canonAuTrunc_le
   compTagsAllB gdh58InRangeB guardedQueriesWithin_of_compQFit_le isVarSigDdhTagB pb32_valFitsW
   pbPqLay_ndesSlopeTD_le pqSigDdhHooksDom pqSigDdhHooksDom_sound_plus pqSigDdhHooksHonest
   pqSigDdhHooksHonest_sound pqSigDdhHooksShort pqSigDdhRawSiteDPlus pqSigDdhShortReSampAns
   pqSigDdhShortTruncAns pqSigDdhTruncAns pqSigDdhZeroSiteD queriesIn_of_compTagsAllB queries_unit_le_of_flat
   queries_unit_le_sum queries_zero_of_tagB reSampC_queries_unit sameNats sigDdhDomQ_of_not_var
   sigInHonest_cIn_len_le sigIn_len_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT (au_sig_fuels_okT authPqMFRedsT
  authPqMFRedsT_of_ge64 authSigAdv_eq_of_canonKernelSimT canonAuTSigNatRCG canonAuTruncC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (a1s2H_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Desc (natFieldBits_two_pow_22_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeArms
  (CompOkAt b32 b64 bC checkHon1 checkHon2 checkWp1 checkWp2 compLitsLeBI compOkAt_bind
   compOkAt_caseSum compOkAt_mono compOkAt_ret n0N nNext o1 recvShH recvShShortH recvShW
   respOffOutW respOffOutW_noDh_and_len respOnOutW respOnOutW_noDh_and_len sendShH sendShW)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeComp (CompNatLitsOk compLoopCaps
  evalCompR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeDomain (RShp pqBaseAbs sat_pbDom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeExpr (RegimeCtx)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimePrim
  (authQueryOffShpC bMaxM encode_rdec_le_of_respFitR respBaseOutH respBaseOutH_to_respFitR
   respRecvOutH respRecvShortKemOutH respRecvShortKemOutH_to_respFitR respSendOutH)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampPhase1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (ArmSplitNums)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (canonAuthHeadlineFuels
  canonAuthSplitNums canonAuthSplitOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (a1s2H_pqAuthMFOpB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (pqCanonQKind)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts (a1s2KindProgH_splitCert
  a1s2KindProgH_splitCert_cOff a1s2KindProgH_splitCert_cOn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (SigInHonest UnboundedAuthSide
  sigChalPreds)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (layW_pb)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth pbPairSer pbPairSer_bits
  pbPairSer_time_le pbPqLay pbPq_layEnc pbPq_layOK)

/-! ## §1. Syntactic Query & Guarded-Query Bounds -/

private theorem a1s2KindHandleH_gdh58 (S : Setup) (b : QueryBudget) :
    QueriesIn (fun g => gdh58InRangeB g = true) (a1s2KindHandleH S b) :=
  queriesIn_of_compTagsAllB gdh58InRangeB _ (by kernel_rfl)

private theorem a1sArm_roQuery_noVar (F : AuthKindFuels) :
    compTagsAllB (fun g => !isVarSigDdhTagB g) (a1sArm_roQuery F) = true := by kernel_rfl

private theorem a1sArm_roRootQueryH_noVar (F : AuthKindFuels) :
    compTagsAllB (fun g => !isVarSigDdhTagB g) (a1sArm_roRootQueryH F) = true := by kernel_rfl

private theorem a1sArm_sendH_sigZero (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (a1sArm_sendH S F opk).queries authChalIfaceSigQueryWeight samplerZeroQueryWeight = 0 :=
  queries_zero_of_tagB (fun g => match g with | .inr (.inl _) => false | _ => true) _
    (fun g hg => by rcases g with _ | (_ | _) <;> [rfl; cases hg; rfl]) _
    (by cases opk <;> kernel_rfl)

private theorem a1sArm_genSPKH_unit_le (F : AuthKindFuels) :
    (a1sArm_genSPKH F).queries (fun _ => 1) (fun _ => 0) ≤ 6 := by
  have h : (match compFlatUnitQ (a1sArm_genSPKH F) with
      | some n => decide (n ≤ 6) | none => false) = true := by kernel_rfl
  cases hc : compFlatUnitQ (a1sArm_genSPKH F) with
  | none => simp [hc] at h
  | some n => simp [hc] at h; exact (queries_unit_le_of_flat _ hc).trans h

section A1sGuardedQ
attribute [local irreducible] a1sArm_initPrin a1sArm_corrupt a1sArm_genSPKH a1sArm_genOPK
  a1sArm_roQuery a1sArm_roRootQueryH a1sArm_revealDh a1sArm_registerKey a1sArm_sendH a1sArm_recv

private theorem a1s_handle_guardedQ {S : Setup} {b : QueryBudget} {w : ℕ} (hw : 0 < w)
    (s : a1s2ShadowStTy.denote) (t : AuthQuery S)
    (hQ : compQFit (I := PqCanonKeyIndArmLeaves.kiSdJ w hw)
      (SdShReS w hw) SigDdhDomQ
      (reSampC (pqBaseSampFn w hw) (canonAuTruncC tightWidths (a1s2KindHandleH S b)))
      (SdQEnv s t)) :
    GuardedQueriesWithin (PqCanonKeyIndArmLeaves.kiSdJ w hw)
      (SdShReS w hw) SigDdhDomQ (fun _ => 1)
      (pqCanonQKind S b (b.q_ro + b.q_roRoot) (authQueryKind t))
      (wireEval (reSampC (pqBaseSampFn w hw) (canonAuTruncC tightWidths (a1s2KindHandleH S b)))
        (SdQEnv s t)) := by
  let F := SdF S b
  have hKOn : F.K_on = min b.q_on b.q_total := AuthKindFuels.K_on_eq_M_on S b
  have hKRo : F.K_ro ≤ min (b.q_ro + b.q_roRoot) b.q_total + min b.q_on b.q_total :=
    AuthKindFuels.K_ro_le_sum S b
  have h0 : ∀ {Γ} (a : SdComp Γ (.prod ArTy a1s2ShadowStTy))
      {P D}, a.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ P →
      a.queries authChalIfaceSigQueryWeight samplerZeroQueryWeight ≤ 2 →
      a.queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ D →
      P + D ≤ 196 + 32 * min F.K_on S.N_dh + 5 * F.K_ro →
      a.queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQKind S b (b.q_ro + b.q_roRoot) 0 :=
    fun a _ _ hp hs hd hPD => (queries_unit_le_sum a).trans
      (by dsimp only [pqCanonQKind, Matrix.cons_val_zero]; omega)
  have h1 : ∀ {Γ} (a : SdComp Γ (.prod ArTy a1s2ShadowStTy))
      {P D}, a.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ P →
      a.queries authChalIfaceSigQueryWeight samplerZeroQueryWeight = 0 →
      a.queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ D →
      P + D ≤ 4 + 4 * F.K_on →
      a.queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQKind S b (b.q_ro + b.q_roRoot) 1 :=
    fun a _ _ hp hs hd hPD => (queries_unit_le_sum a).trans
      (by dsimp only [pqCanonQKind, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons]; omega)
  have hSnd (opk : Bool) := h0 (a1sArm_sendH S F opk) (a1sArm_sendH_prim_le S F opk)
    ((a1sArm_sendH_sigZero S F opk).le.trans (Nat.zero_le 2)) (a1sArm_sendH_ddh_le S F opk) (by omega)
  have hRcv (opk : Bool) := h0 (a1sArm_recv S F opk) (a1sArm_recv_prim_le S F opk)
    (a1sArm_recv_sig_le S F opk) (a1sArm_recv_ddh_le S F opk) (by omega)
  exact fg_handle_guardedQ hw (a1sArm_initPrin F) (a1sArm_corrupt F) (a1sArm_genSPKH F)
    (a1sArm_genOPK F) (a1sArm_sendH S F true) (a1sArm_sendH S F false) (a1sArm_recv S F true)
    (a1sArm_recv S F false) (a1sArm_roQuery F) (a1sArm_roRootQueryH F) (a1sArm_revealDh F)
    (a1sArm_registerKey F) s t hQ
    (h0 _ (a1sArm_initPrin_prim_le S F) (a1sArm_initPrin_sig_le F) (a1sArm_initPrin_ddh_le F) (by omega))
    (h0 _ (a1sArm_corrupt_prim_le S F) (a1sArm_corrupt_sig_le F) (a1sArm_corrupt_ddh_le F) (by omega))
    ((a1sArm_genSPKH_unit_le F).trans (by dsimp only [pqCanonQKind, Matrix.cons_val_zero]; omega))
    (h0 _ (a1sArm_genOPK_prim_le S F) (a1sArm_genOPK_sig_le F) (a1sArm_genOPK_ddh_le F) (by omega))
    (hSnd true) (hSnd false) (hRcv true) (hRcv false)
    (h1 _ (a1sArm_roQuery_prim_le F) (a1sArm_roQuery_sig_eq F) (a1sArm_roQuery_ddh_le F) (by omega))
    (h1 _ (a1sArm_roRootQueryH_prim_le F) (a1sArm_roRootQueryH_sig_eq F) (a1sArm_roRootQueryH_ddh_le F) (by omega))
    (h0 _ (a1sArm_revealDh_prim_le S F) (a1sArm_revealDh_sig_le F) (a1sArm_revealDh_ddh_le F) (by omega))
    (h0 _ (a1sArm_registerKey_prim_le S F) (a1sArm_registerKey_sig_le F) (a1sArm_registerKey_ddh_le F) (by omega))

end A1sGuardedQ

/-! ## §2. `a1sSendCheckLegCH`, `a1s2KindInit`, & `a1s2KindFinish` Relational Certs -/

private def patA1sSendCheck : List FgCapPat := [.minOnNdh, .o1, .o1]
private abbrev patRoQ : List FgCapPat := [.cK, .cK, .cK, .o1, .cK]
private abbrev patRoRoot : List FgCapPat := [.cK, .o1, .cK]

private theorem legA1sSendCheck_caps (S : Setup) (F : AuthKindFuels) :
    compLoopCaps SdI (mapComp tlAuthSigDdh (a1sSendCheckLegCH S F)) =
      patA1sSendCheck.map (fgCapPatVal S F) := by kernel_rfl

private theorem legA1sSendCheck_lits (S : Setup) (F : AuthKindFuels) :
    compLitsLeBI SdI rfl (2 ^ 32)
      (mapComp tlAuthSigDdh (a1sSendCheckLegCH S F)) = true := by kernel_rfl

private theorem legA1sSendCheck_dom (S : Setup) (F : AuthKindFuels) :
    checkWp1 (.any, (respOnOutW, fgA1sStShpW nNext), ()) 90000000 20000000 0 0
      (evalCompR SdI pqSigDdhHooksDom true [o1, o1, o1]
        (.cons (fgA1sStShpW n0N, sendShW) .nil)
        (mapComp tlAuthSigDdh (a1sSendCheckLegCH S F))) = true := by kernel_rfl

private theorem legA1sSendCheck_short (S : Setup) (F : AuthKindFuels) :
    PqAuthRegimeArms.checkShort
      (evalCompR SdI pqSigDdhHooksShort true [o1, o1, o1]
        (.cons (fgA1sStShpW n0N, sendShW) .nil)
        (mapComp tlAuthSigDdh (a1sSendCheckLegCH S F))) = true := by kernel_rfl

private theorem legA1sSendCheck_hon (S : Setup) (F : AuthKindFuels) :
    checkHon1 (.any, (respBaseOutH S, fgA1sStShpH nNext), ())
      (evalCompR SdI pqSigDdhHooksHonest true [o1, o1, o1]
        (.cons (fgA1sStShpH n0N, sendShW) .nil)
        (mapComp tlAuthSigDdh (a1sSendCheckLegCH S F))) = true := by kernel_rfl

private theorem a1sInit_dom_cert (S : Setup) (b : QueryBudget) :
    checkWp1 ((), fgA1sShadowShpW n0N) 10000000 0 0 0
      (evalCompR SdI pqSigDdhHooksDom false []
        (.cons b32 .nil) (a1s2KindInit S b)) = true := by kernel_rfl

private theorem a1sInit_hon_cert (S : Setup) (b : QueryBudget) :
    checkHon1 ((), fgA1sShadowShpH n0N)
      (evalCompR SdI pqSigDdhHooksHonest false []
        (.cons b32 .nil) (a1s2KindInit S b)) = true := by kernel_rfl

private theorem a1sPut_certW :
    AuthGdhReach2.checkExprWp (fgA1sStShpW nNext) 100000 0 0 0
      (PqAuthRegimeExpr.evalExprR true []
        (.cons (fgA1sStShpW n0N) (.cons (fgSimShpW nNext, n0N) .nil))
        (a1sPutSimSigBE (Γ := [embedTy a1sStTy,
          .prod (embedTy fgSimTy) .nat])
          .v0 .v1)) = true := by kernel_rfl

private theorem a1sPut_certH :
    AuthGdhReach2.checkExprWp (fgA1sStShpH nNext) 100000 0 0 0
      (PqAuthRegimeExpr.evalExprR true []
        (.cons (fgA1sStShpH n0N) (.cons (fgSimShpH nNext, n0N) .nil))
        (a1sPutSimSigBE (Γ := [embedTy a1sStTy,
          .prod (embedTy fgSimTy) .nat])
          .v0 .v1)) = true := by kernel_rfl

private theorem a1sInit_noVar (S : Setup) (b : QueryBudget) :
    compTagsAllB (fun g => !isVarSigDdhTagB g) (clampPhase1 (a1s2KindInit S b)) = true := by
  kernel_rfl

private theorem a1sFin_noVar :
    compTagsAllB (fun g => !isVarSigDdhTagB g) a1s2KindFinish = true := by kernel_rfl

private theorem a1sInit_caps (S : Setup) (b : QueryBudget) :
    compLoopCaps SdI (a1s2KindInit S b) = [] := by kernel_rfl

private def a1sRoQCore (F : AuthKindFuels) :
    SdComp [PB 192, a1s2ShadowStTy, AqTy]
      fgCoreOutTy :=
  fgCoreArm_roQuery (Γ := [PB 192, a1s2ShadowStTy, AqTy]) F
    (a1sSimAtomicE (.fst .v1)) (a1sSigBAtomicE (.fst .v1)) (.snd .v1) .v0

private theorem a1sArm_roQuery_eq (F : AuthKindFuels) :
    a1sArm_roQuery F = a1sWrapNonSendArm F .v1 (a1sRoQCore F) := rfl

private abbrev a1sRoRootCore (F : AuthKindFuels) :=
  fgCoreArm_roRootQueryH (Γ := [.prod (PB 32) (PB 32), a1s2ShadowStTy, AqTy]) F
    (a1sSimAtomicE (.fst .v1)) (a1sSigBAtomicE (.fst .v1)) (.snd .v1) .v0

private theorem a1sRoQ_caps (S : Setup) (F : AuthKindFuels) :
    compLoopCaps SdI (a1sRoQCore F) = patRoQ.map (fgCapPatVal S F) := by kernel_rfl
private theorem a1sRoQ_lits (F : AuthKindFuels) :
    compLitsLeBI SdI rfl (2 ^ 32) (a1sRoQCore F) = true := by kernel_rfl
private theorem a1sRoQ_dom (S : Setup) (F : AuthKindFuels) :
    checkWp2 respOffOutW ((fgSimShpW nNext, n0N), fgAuxShpW nNext) 55000000 800000 0 15000000
      (evalCompR SdI pqSigDdhHooksDom true (patRoQ.map fgCapPatTag)
        (.cons bMaxM (.cons (fgA1sShadowShpW n0N) (.cons (authQueryOffShpC S) .nil)))
        (a1sRoQCore F)) = true := by kernel_rfl
private theorem a1sRoQ_hon (S : Setup) (F : AuthKindFuels) :
    checkHon2 (respBaseOutH S) ((fgSimShpH nNext, n0N), fgAuxShpW nNext)
      (evalCompR SdI pqSigDdhHooksHonest true (patRoQ.map fgCapPatTag)
        (.cons bMaxM (.cons (fgA1sShadowShpH n0N) (.cons (authQueryOffShpC S) .nil)))
        (a1sRoQCore F)) = true := by kernel_rfl

private theorem a1sRoRoot_caps (S : Setup) (F : AuthKindFuels) :
    compLoopCaps SdI (a1sRoRootCore F) = patRoRoot.map (fgCapPatVal S F) := by
  kernel_rfl
private theorem a1sRoRoot_lits (F : AuthKindFuels) :
    compLitsLeBI SdI rfl (2 ^ 32) (a1sRoRootCore F) = true := by kernel_rfl
private theorem a1sRoRoot_dom (S : Setup) (F : AuthKindFuels) :
    checkWp2 respOffOutW ((fgSimShpW nNext, n0N), fgAuxShpW nNext) 55000000 800000 0 15000000
      (evalCompR SdI pqSigDdhHooksDom true (patRoRoot.map fgCapPatTag)
        (.cons (bMaxM, bMaxM) (.cons (fgA1sShadowShpW n0N) (.cons (authQueryOffShpC S) .nil)))
        (a1sRoRootCore F)) = true := by kernel_rfl
private theorem a1sRoRoot_hon (S : Setup) (F : AuthKindFuels) :
    checkHon2 (respBaseOutH S) ((fgSimShpH nNext, n0N), fgAuxShpW nNext)
      (evalCompR SdI pqSigDdhHooksHonest true (patRoRoot.map fgCapPatTag)
        (.cons (bMaxM, bMaxM) (.cons (fgA1sShadowShpH n0N) (.cons (authQueryOffShpC S) .nil)))
        (a1sRoRootCore F)) = true := by kernel_rfl

private theorem a1sInit_lits {S : Setup} {b : QueryBudget} {N0 : ℕ}
    (hS : SetupFits32 S) (hb : b.q_total ≤ N0) (hN : 2 ^ 32 ≤ N0) :
    CompNatLitsOk SdI N0 (PqAuthRegimePrim.AuthAtomicSmpOk N0) (a1s2KindInit S b) := by
  have hNid : S.N_id ≤ N0 := hS.1.trans hN
  have hMin : min b.q_total (min S.N_spk_tot S.N_recv) ≤ N0 := (Nat.min_le_left _ _).trans hb
  dsimp only [a1s2KindInit, a1sInit2Dsl, CompNatLitsOk, PqAuthRegimeExpr.ExprNatLitsOk,
    PqAuthRegimePrim.AuthAtomicSmpOk, bindV,
    letV,
    a1sMk,
    a1sDummyPa,
    emptySimE,
    emptyAuthStE,
    emptyFgAuthShadowAuxE,
    emptyFgRoAvlE,
    emptyFgRootRoAvlE,
    fgAuxMkE,
    emptyRoAvlE,
    avlEmptyE,
    mapComp, mapExpr,
    mapSamp,
    tlAuthSigDdh,
    aiAuthSigDdh]
  repeat (first | exact trivial | exact Nat.zero_le _ | exact hNid | exact hMin | constructor)

private theorem a1sFin_dom_cert :
    checkWp1 (bC 1569, b64) 10000000 0 0 0
      (evalCompR SdI pqSigDdhHooksDom true []
        (.cons (fgA1sShadowShpW n0N) (.cons BoolAbs.top .nil))
        a1s2KindFinish) = true := by kernel_rfl

private theorem a1sFin_caps : compLoopCaps SdI a1s2KindFinish = [] := by kernel_rfl
private theorem a1sFin_lits :
    compLitsLeBI SdI rfl (2 ^ 32) a1s2KindFinish = true := by kernel_rfl

private theorem a1s2KindInit_dom {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) {x : Bytes} (hx : x.length ≤ 2 ^ 20) :
    SdDomOk w
      (clampPhase1 (a1s2KindInit S b)) (.cons x .nil)
      (fun v => SatR w 0 (fgN0 b 0) (fgA1sShadowShpW n0N) v.2)
      50000000 := by
  have hc := fgCtx hs (M := 0) (Nat.zero_le _) (Nat.zero_le _)
  have hN := fgN0_ge_2p32 b 0
  have hqN : b.q_total ≤ fgN0 b 0 := by dsimp only [fgN0]; omega
  have hTk : AbsVal.Sat pqBaseAbs w (PB 32) (RShp.toAbsVal 0 0 (fgN0 b 0) (PB 32) b32) (x.take 32) :=
    sat_pbDom (by rw [List.length_take]; exact Nat.min_le_left _ _)
  have hTkF : VfW w (PB 32) (x.take 32) :=
    pb32_valFitsW hs.1.1 (by rw [List.length_take]; omega)
  refine compOkAt_mono (compOkAt_clampPhase1_pb32 hs.1.1 hs.1.2 rfl (a1s2KindInit S b) x hx
    (compOkAt_of_checkWp1F rfl hc
      (pqSigDdhHooksDom_sound_plus hs.1.2 (Nat.zero_le _)) (a1sInit_dom_cert S b)
      (by rw [a1sInit_caps]; trivial) (fgTagsSmall_of_pat []) (a1sInit_lits hs.2.2.2.1 hqN hN)
      (.cons (x.take 32) .nil) (envFitsW_singleton hTkF) (absEnvSat_singleton hTk)
      (fun _ h => h.2) (by omega : 10000000 + 0 * _ + 0 * _ + 0 * _ ≤ 10000000)))
    (fun _ h => h) (by omega)

private theorem a1s2KindInit_hon {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) {x : Bytes} (hx : x.length ≤ 32) :
    ∀ v ∈ gsupp SdI SdHonA
      (wireEval (clampPhase1 (a1s2KindInit S b)) (.cons x .nil)),
      SatR w 0 (fgN0 b 0) (fgA1sShadowShpH n0N) v.2 := by
  have hc := fgCtx hs (M := 0) (Nat.zero_le _) (Nat.zero_le _)
  have hN := fgN0_ge_2p32 b 0
  have hqN : b.q_total ≤ fgN0 b 0 := by dsimp only [fgN0]; omega
  have hTk : AbsVal.Sat pqBaseAbs w (PB 32) (RShp.toAbsVal 0 0 (fgN0 b 0) (PB 32) b32) (x.take 32) :=
    sat_pbDom (by rw [List.length_take]; exact Nat.min_le_left _ _)
  have hTkF : VfW w (PB 32) (x.take 32) :=
    pb32_valFitsW hs.1.1 (by rw [List.length_take]; omega)
  obtain ⟨_, hOk⟩ := compOkAt_of_checkHon1F rfl hc pqSigDdhHooksHonest_sound
    (a1sInit_hon_cert S b) (by rw [a1sInit_caps]; trivial) (fgTagsSmall_of_pat [])
    (a1sInit_lits hs.2.2.2.1 hqN hN)
    (.cons (x.take 32) .nil) (envFitsW_singleton hTkF) (absEnvSat_singleton hTk) (fun _ h => h.2)
  exact (compOkAt_clampPhase1_pb32 hs.1.1 hs.1.2 rfl (a1s2KindInit S b) x
    (hx.trans (by decide)) hOk).2.1

private theorem a1s2KindFinish_dom {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k ≤ 2 * b.q_total + 2)
    {s : a1s2ShadowStTy.denote} (bv : Bool)
    (hR : SatR w 0 (fgN0 b k) (fgA1sShadowShpW n0N) s) :
    SdDomOk w
      a1s2KindFinish (.cons s (.cons bv .nil))
      (fun o => o.1.length ≤ 1569 ∧ o.2.length ≤ 64) 10000000 := by
  have hc := fgCtx hs (M := 0) (Nat.zero_le _) hk
  exact certSD_dom1 hc a1sFin_dom_cert (by rw [a1sFin_caps]; trivial) (fgTagsSmall_of_pat [])
    a1sFin_lits (fgN0_ge_2p32 b k) (.cons s (.cons bv .nil))
    ⟨sat_a1sShadowW_to_fits hc hR, trivial, trivial⟩ ⟨hR, trivial, trivial⟩
    (fun o ho => ⟨ho.1.1, ho.2.1⟩) (by omega)

/-! ## §3. Full 12-Arm `a1s2KindHandleH` Certificates -/

private abbrev sigOnCap (F : AuthKindFuels) : ℕ :=
  3800000000 + 320000000 * F.K_on + 2000000 * F.K_ro

private theorem sig_tB_on_of_wp {S : Setup} {b : QueryBudget} {n hCost cAt ex : ℕ}
    {sp : ArmSplitNums} (hcH : cAt ≤ hCost) (hcSp : cAt ≤ 58 * sp.cOn)
    (hEx : ex ≤ sigOnCap (SdF S b))
    (hSpOn : sp.cOn = 1800 * (SdF S b).K_ro +
      40000 * (SdF S b).K_on +
      30000 * min (SdF S b).K_on S.N_dh + 200026) :
    35 * cAt + ex ≤ fgTBOn b n hCost sp := by
  have hKon := AuthKindFuels.K_on_le_q_total S b
  have hKro := AuthKindFuels.K_ro_le_q_total S b
  have hKon0 : (SdF S b).K_on ≤ authKindCounts b 0 := by
    have := AuthKindFuels.K_on_eq_M_on S b
    dsimp only [SdF, AuthKindFuels.ofBudget, authKindCounts] at *; omega
  dsimp only [SdF, fgTBOn, sigOnCap] at *
  exact le_min (by omega) (by rw [hSpOn] at hcSp ⊢; omega)

private theorem compQFit_a1sDelegate {A : AnsPred SdI}
    {Q : ∀ g : SdI.Tag, (SdI.dom g).denote → Prop}
    {F : AuthKindFuels} {Γ} (stE : AtExpr Γ a1s2ShadowStTy)
    (core : SdComp Γ
      fgCoreOutTy)
    (ρ : Env Γ) (hCore : compQFit A Q core ρ) :
    compQFit A Q (a1sDelegateCoreArm F stE core) ρ := by
  dsimp only [a1sDelegateCoreArm, compQFit]; split_ifs
  refine ⟨trivial, fun x hx => ?_⟩
  cases mem_gsupp_pure hx
  exact ⟨PqAuthRegimeArms.compQFit_compRename_eq Var.succ
    (PqAuthRegimeArms.pullEnv_of_get _ _ _ (fun _ _ => rfl)) hCore, fun _ _ => trivial⟩

private theorem compQFit_a1sWrap {A : AnsPred SdI}
    {Q : ∀ g : SdI.Tag, (SdI.dom g).denote → Prop}
    {F : AuthKindFuels} {Γ} (stE : AtExpr Γ a1s2ShadowStTy)
    (core : SdComp Γ
      fgCoreOutTy)
    (ρ : Env Γ) (hCore : compQFit A Q core ρ) :
    compQFit A Q (a1sWrapNonSendArm F stE core) ρ := by
  dsimp only [a1sWrapNonSendArm, compQFit]; split_ifs
  exact compQFit_a1sDelegate stE core ρ hCore

section A1sHandleCerts
attribute [local irreducible] a1sArm_roQuery a1sArm_roRootQueryH a1sArm_sendH a1sArm_recv
  a1sWrapNonSendArm a1sDelegateCoreArm a1sSendCheckLegCH a1sRoQCore

private abbrev a1sView (F : AuthKindFuels) : FgCoreView a1s2ShadowStTy a1s2ShadowStTy where
  paE := a1sCaseAPa2AtomicE (.fst .v1)
  simE := a1sSimAtomicE (.fst .v1)
  sigBE := a1sSigBAtomicE (.fst .v1)
  auxE := .snd .v1
  wrap core := a1sWrapNonSendArm F .v1 core

private abbrev a1sSpecArms (S : Setup) (F : AuthKindFuels) : FgSpecArms a1s2ShadowStTy where
  sendT := a1sArm_sendH S F true
  sendF := a1sArm_sendH S F false
  recvT := a1sArm_recv S F true
  recvF := a1sArm_recv S F false
  roQ := a1sArm_roQuery F
  roRoot := a1sArm_roRootQueryH F

private abbrev a1sChkOutTy : Ty pqAtomicSig :=
  .sum (.prod ArTy (embedTy a1sStTy)) .unit

private theorem sEnvF {w : ℕ} {pTy : SdT} {p : pTy.denote}
    {st : a1s2ShadowStTy.denote} {q : AqTy.denote}
    (hst : VfW w a1s2ShadowStTy st) (hq : VfW w AqTy q)
    (hp : VfW w pTy p) :
    EfW w (.cons (t := pTy) p (.cons st (.cons q .nil))) :=
  ⟨hp, hst, hq, trivial⟩

private theorem fgA1sShadowW_leNext :
    RShp.le _ (fgA1sShadowShpW n0N) (fgA1sShadowShpW nNext) = true := by kernel_rfl
private theorem fgA1sShadowH_leNext :
    RShp.le _ (fgA1sShadowShpH n0N) (fgA1sShadowShpH nNext) = true := by kernel_rfl
private theorem fgAuxW_leNext :
    RShp.le _ (fgAuxShpW n0N) (fgAuxShpW nNext) = true := by kernel_rfl
private theorem sendShW_noM : RShp.noM _ sendShW = true := by kernel_rfl

private theorem sWrapW {S : Setup} {b : QueryBudget} {w N0 : ℕ}
    (rS : RShp ArTy)
    (hc : RegimeCtx w 0 N0 (SdF S b)) (hN : 2 ^ 32 ≤ N0)
    {pTy : SdT} {p : pTy.denote} {st : a1s2ShadowStTy.denote}
    {q : AqTy.denote}
    (hF : EfW w (.cons (t := pTy) p (.cons st (.cons q .nil))))
    (hSt : SatR w 0 N0 (fgA1sShadowShpW n0N) st)
    (hNone : SatR w 0 N0 rS (.inl ())) {wCore : ℕ}
    (core : SdComp [pTy, a1s2ShadowStTy, AqTy]
      fgCoreOutTy)
    (hCore : SdDomOk w
      core (.cons (t := pTy) p (.cons st (.cons q .nil)))
      (fun o => SatR w 0 N0 rS o.1 ∧
        SatR w 0 N0 (fgSimShpW nNext, n0N) o.2.1 ∧
        SatR w 0 N0 (fgAuxShpW nNext) o.2.2) wCore) :
    SdDomOk w
      (a1sWrapNonSendArm (SdF S b) .v1 core)
      (.cons (t := pTy) p (.cons st (.cons q .nil)))
      (fun o => SatR w 0 N0 rS o.1 ∧
        SatR w 0 N0 (fgA1sShadowShpW nNext) o.2)
      ((310000 + 100000 * (SdF S b).K_on) + wCore) :=
  compOkAt_a1sWrapNonSendArm hc hN rfl .v1 _ core hF trivial rfl hSt a1sPut_certW hSt.1
    hNone (sat_of_le fgA1sShadowW_leNext hSt) (fun _ _ h1 h2 => ⟨h1, h2⟩) hCore

private theorem sWrapH {S : Setup} {b : QueryBudget} {w M N0 : ℕ}
    (rS : RShp ArTy)
    (hc : RegimeCtx w M N0 (SdF S b)) (hN : 2 ^ 32 ≤ N0)
    {pTy : SdT} {p : pTy.denote} {st : a1s2ShadowStTy.denote}
    {q : AqTy.denote}
    (hF : EfW w (.cons (t := pTy) p (.cons st (.cons q .nil))))
    (hSt : SatR w M N0 (fgA1sShadowShpH n0N) st)
    (hNone : SatR w M N0 rS (.inl ()))
    (core : SdComp [pTy, a1s2ShadowStTy, AqTy]
      fgCoreOutTy)
    (hCore : ∃ cap, CompOkAt SdI w SdHonA (fun _ _ => True)
      (pqSigDdhZeroSiteD w) core (.cons (t := pTy) p (.cons st (.cons q .nil)))
      (fun o => SatR w M N0 rS o.1 ∧
        SatR w M N0 (fgSimShpH nNext, n0N) o.2.1 ∧
        SatR w M N0 (fgAuxShpW nNext) o.2.2) cap) :
    ∀ v ∈ gsupp SdI SdHonA
      (wireEval (a1sWrapNonSendArm (SdF S b) .v1 core)
        (.cons (t := pTy) p (.cons st (.cons q .nil)))),
      SatR w M N0 rS v.1 ∧
        SatR w M N0 (fgA1sShadowShpH nNext) v.2 := by
  obtain ⟨_, hC⟩ := hCore
  exact (compOkAt_a1sWrapNonSendArm hc hN rfl .v1 _ core hF trivial rfl
    (sat_of_le fgA1sShadowH_le_W hSt) a1sPut_certH hSt.1 hNone
    (sat_of_le fgA1sShadowH_leNext hSt) (fun _ _ h1 h2 => ⟨h1, h2⟩) hC).2.1

private theorem a1sArm_sendH_dom {S : Setup} {b : QueryBudget} {w N0 : ℕ}
    (hc : RegimeCtx w 0 N0 (SdF S b)) (hN : 2 ^ 32 ≤ N0) (opk : Bool)
    {x : authSendQAtomicTy.denote} {st : a1s2ShadowStTy.denote} {q : AqTy.denote}
    (hF : EfW w (.cons (t := authSendQAtomicTy) x (.cons st (.cons q .nil))))
    (hx : SatR w 0 N0 sendShW x)
    (hSt : SatR w 0 N0 (fgA1sShadowShpW n0N) st) :
    let F := SdF S b
    SdDomOk w
      (a1sArm_sendH S F opk) (.cons (t := authSendQAtomicTy) x (.cons st (.cons q .nil)))
      (fun o => SatR w 0 N0 respOnOutW o.1 ∧
        SatR w 0 N0 (fgA1sShadowShpW nNext) o.2)
      (sigOnCap F) := by
  let F := SdF S b
  let ρ : Env [authSendQAtomicTy, a1s2ShadowStTy, AqTy] :=
    .cons (t := authSendQAtomicTy) x (.cons st (.cons q .nil))
  have hFr := a1sIsFrozenE_ok hc hN (.fst .v1) ρ hF trivial rfl hSt.1
  have hNone : SatR w 0 N0 respOnOutW (.inl ()) := trivial
  have hKeep := sat_of_le fgA1sShadowW_leNext hSt
  have hChk := compOkAt_liftCs1 (wA := 0) (a1sSendCheckLegCH S F) (.pair (.fst .v1) .v0) ρ hF
    ⟨trivial, trivial⟩
    (by simp [Expr.v0, Expr.v1, exprWork])
    (certSD_dom1 hc (legA1sSendCheck_dom S F) (fgCapsOk_of_patEq S b (legA1sSendCheck_caps S F))
      (fgTagsSmall_of_pat patA1sSendCheck) (legA1sSendCheck_lits S F) hN (.cons (st.1, x) .nil)
      (envFitsW_singleton ⟨hF.2.1.1, hF.1⟩) (absEnvSat_singleton ⟨hSt.1, hx⟩) (fun _ h => h) le_rfl)
  let capCase : ℕ := 3700000000 + 299500000 * F.K_on + 2000000 * F.K_ro
  let capElse : ℕ := (90000000 + 20000000 * F.K_on) + capCase
  unfold a1sArm_sendH
  refine compOkAt_mono (compOkAt_ite (we := 10000) (wb := capElse) hFr.1 hFr.2
    (fun _ => compOkAt_ret (cap := capElse) ⟨trivial, trivial⟩ ⟨hNone, hKeep⟩
      (by dsimp only [aNoneAtomicE, Expr.v1, exprWork]
          exact Nat.zero_le _))
    (fun _ => compOkAt_mono (compOkAt_bind hF hChk fun sv hfv hsv =>
      compOkAt_caseSum (e := .v0) (we := 0) (wb := capCase) (envFitsW_cons hfv hF) trivial
        (by simp [Expr.v0, exprWork])
        (fun a ha _ => by
          rw [show sv = .inl a from ha] at hsv
          exact compOkAt_ret (cap := capCase) ⟨trivial, ⟨trivial, trivial⟩⟩
            ⟨hsv.1, hsv.2, sat_of_le fgAuxW_leNext hSt.2⟩
            (by dsimp only [Expr.v0, Expr.v3,
                  exprWork]
                exact Nat.zero_le _))
        (fun u hu _ => by
          let ρ2 := Env.cons (t := .unit) u (.cons (t := a1sChkOutTy) sv ρ)
          have hF2 : EfW w ρ2 := envFitsW_cons trivial (envFitsW_cons hfv hF)
          have hPa := a1sCaseAPa2AtomicE_ok hc hN (.fst .v3) ρ2 hF2 trivial rfl hSt.1
          exact compOkAt_mono (compOkAt_a1sDelegateCoreArm hc hN rfl .v3 ρ2 _ hF2 trivial rfl hSt
            a1sPut_certW hSt.1 hNone hKeep (fun _ _ h1 h2 => ⟨h1, h2⟩)
            (fgCoreArm_sendH_dom hc hN opk (a1sCaseAPa2AtomicE (.fst .v3))
              (a1sSimAtomicE (.fst .v3)) (a1sSigBAtomicE (.fst .v3)) (.snd .v3) .v2 ρ2 hF2 hPa.1
              hPa.2.2 hPa.2.1 trivial rfl hSt.1.1.1.2 trivial rfl hSt.1.1.2 trivial rfl hSt.2
              trivial rfl hx))
            (fun _ h => h) (by dsimp only [capCase, F]; clear * -; omega)))
      (fun _ h => h) (by dsimp only [capElse, capCase, F]; clear * -; omega)))
    (fun _ h => h) (by dsimp only [sigOnCap, capElse, capCase, F]; clear * -; omega)

private theorem a1sArm_sendH_short {S : Setup} {b : QueryBudget} {w N0 : ℕ}
    (hc : RegimeCtx w 0 N0 (SdF S b)) (hN : 2 ^ 32 ≤ N0) (opk : Bool)
    {x : authSendQAtomicTy.denote} {st : a1s2ShadowStTy.denote} {q : AqTy.denote}
    (hF : EfW w (.cons (t := authSendQAtomicTy) x (.cons st (.cons q .nil))))
    (hx : SatR w 0 N0 sendShW x)
    (hSt : SatR w 0 N0 (fgA1sShadowShpW n0N) st) :
    compQFit SdShTr SigDdhDomQ
      (a1sArm_sendH S (SdF S b) opk)
      (.cons (t := authSendQAtomicTy) x (.cons st (.cons q .nil))) := by
  let F := SdF S b
  let ρ : Env [authSendQAtomicTy, a1s2ShadowStTy, AqTy] :=
    .cons (t := authSendQAtomicTy) x (.cons st (.cons q .nil))
  obtain ⟨_, hChk⟩ := certSD_short hc (legA1sSendCheck_short S F)
    (fgCapsOk_of_patEq S b (legA1sSendCheck_caps S F)) (fgTagsSmall_of_pat patA1sSendCheck)
    (legA1sSendCheck_lits S F) hN (.cons (st.1, x) .nil) (envFitsW_singleton ⟨hF.2.1.1, hF.1⟩)
    (absEnvSat_singleton ⟨hSt.1, hx⟩)
  have hQ1 := (compOkAt_liftCs1 (a1sSendCheckLegCH S F) (.pair (.fst .v1) .v0) ρ hF
    ⟨trivial, trivial⟩ le_rfl hChk).2.2.1
  unfold a1sArm_sendH; dsimp only [compQFit]; split_ifs
  refine ⟨hQ1, fun sv _ => ?_⟩
  cases sv with
  | inl _ => trivial
  | inr u =>
      let ρ2 := Env.cons (t := .unit) u (.cons (t := a1sChkOutTy) (.inr u) ρ)
      have hF2 : EfW w ρ2 := ⟨trivial, trivial, hF⟩
      have hPa := a1sCaseAPa2AtomicE_ok hc hN (.fst .v3) ρ2 hF2 trivial rfl hSt.1
      obtain ⟨_, hCore⟩ := fgCoreArm_sendH_short hc hN opk (a1sCaseAPa2AtomicE (.fst .v3))
        (a1sSimAtomicE (.fst .v3)) (a1sSigBAtomicE (.fst .v3)) (.snd .v3) .v2 ρ2 hF2 hPa.1 hPa.2.1
        trivial hSt.1.1.1.2 trivial trivial hSt.2 trivial hx
      exact compQFit_a1sDelegate .v3 _ ρ2 hCore.2.2.1

private theorem a1sArm_sendH_hon {S : Setup} {b : QueryBudget} {w M N0 : ℕ}
    (hc : RegimeCtx w M N0 (SdF S b)) (hN : 2 ^ 32 ≤ N0) (opk : Bool)
    {x : authSendQAtomicTy.denote} {st : a1s2ShadowStTy.denote} {q : AqTy.denote}
    (hF : EfW w (.cons (t := authSendQAtomicTy) x (.cons st (.cons q .nil))))
    (hx : SatR w M N0 sendShH x)
    (hxW : SatR w M N0 sendShW x)
    (hSt : SatR w M N0 (fgA1sShadowShpH n0N) st) :
    ∀ o ∈ gsupp SdI SdHonA
      (wireEval (a1sArm_sendH S (SdF S b) opk)
        (.cons (t := authSendQAtomicTy) x (.cons st (.cons q .nil)))),
      (SatR w M N0 (respBaseOutH S) o.1 ∨
       SatR w M N0 (respSendOutH S) o.1) ∧
        SatR w M N0 (fgA1sShadowShpH nNext) o.2 := by
  let F := SdF S b
  let ρ : Env [authSendQAtomicTy, a1s2ShadowStTy, AqTy] :=
    .cons (t := authSendQAtomicTy) x (.cons st (.cons q .nil))
  have hNone : SatR w M N0 (respBaseOutH S) (.inl ()) ∨
      SatR w M N0 (respSendOutH S) (.inl ()) := Or.inl trivial
  have hKeep := sat_of_le fgA1sShadowH_leNext hSt
  obtain ⟨_, hChk0⟩ := certSD_hon1 hc (legA1sSendCheck_hon S F)
    (fgCapsOk_of_patEq S b (legA1sSendCheck_caps S F)) (fgTagsSmall_of_pat patA1sSendCheck)
    (legA1sSendCheck_lits S F) hN (.cons (st.1, x) .nil) (envFitsW_singleton ⟨hF.2.1.1, hF.1⟩)
    (absEnvSat_singleton ⟨hSt.1, hxW⟩) (fun _ h => h)
  have hChk := compOkAt_liftCs1 (a1sSendCheckLegCH S F) (.pair (.fst .v1) .v0) ρ hF
    ⟨trivial, trivial⟩ le_rfl hChk0
  unfold a1sArm_sendH; intro o ho; dsimp only [wireEval] at ho; split_ifs at ho
  · rw [mem_gsupp_pure ho]; exact ⟨hNone, hKeep⟩
  · obtain ⟨sv, hsv, ho⟩ := mem_gsupp_bind ho
    have hsvS := hChk.2.1 sv hsv
    cases sv with
    | inl a =>
        rw [mem_gsupp_pure ho]
        exact ⟨Or.inl hsvS.1, hsvS.2, sat_of_le fgAuxW_leNext hSt.2⟩
    | inr u =>
        let ρ2 := Env.cons (t := .unit) u (.cons (t := a1sChkOutTy) (.inr u) ρ)
        have hF2 : EfW w ρ2 := ⟨trivial, trivial, hF⟩
        have hPa := a1sCaseAPa2AtomicE_ok hc hN (.fst .v3) ρ2 hF2 trivial rfl
          (sat_of_le fgA1sShadowH_le_W hSt).1
        obtain ⟨_, hCore⟩ := fgCoreArm_sendH_hon hc hN opk (a1sCaseAPa2AtomicE (.fst .v3))
          (a1sSimAtomicE (.fst .v3)) (a1sSigBAtomicE (.fst .v3)) (.snd .v3) .v2 ρ2 hF2 hPa.1 hPa.2.1
          trivial hSt.1.1.1.2 trivial hSt.1.1.2 trivial hSt.2 trivial hx
        exact gsupp_a1sDelegateCoreArm (Pr := fun r =>
            SatR w M N0 (respBaseOutH S) r ∨
            SatR w M N0 (respSendOutH S) r)
          hc hN .v3 ρ2 _ hF2 trivial a1sPut_certH hSt.1 hNone hKeep (fun _ _ h1 h2 => ⟨h1, h2⟩)
          (fun y hy =>
            let hcy := hCore.2.1 y hy
            ⟨Or.inr hcy.1,
              compFitsW_val w sEnc SdHonA
                _ ρ2 hF2 hCore.1 y hy, hcy.2.1, hcy.2.2⟩) o ho

private theorem a1sArm_sendH_neLen {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k ≤ 2 * b.q_total + 1) (opk : Bool)
    {x : authSendQAtomicTy.denote} {s : a1s2ShadowStTy.denote}
    (t : AuthQuery S) (hlen : ((authGame S).encQ t).length ≤ n)
    (hxF : VfW w authSendQAtomicTy x)
    (hne : x.2.2.2.1.length ≠ x.2.2.2.2.length)
    (hxw : SatR w 0 (fgN0 b k) sendShW x)
    (hSt : SatR w 0 (fgN0 b k) (fgA1sShadowShpH n0N) s) :
    ∀ v ∈ gsupp SdI SdHonA
      (wireEval (a1sArm_sendH S (SdF S b) opk)
        (SdPQE x s t)),
      (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ n ∧
        AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal 0 0 (fgN0 b (k + 1)) _ (fgA1sShadowShpH n0N)) v.2 := by
  let F := SdF S b
  have hc0 := fgCtx hs (M := 0) (Nat.zero_le _) (by omega : k ≤ 2 * b.q_total + 2)
  have hN := fgN0_ge_2p32 b k
  have hStF := sat_a1sShadowW_to_fits hc0 (sat_of_le fgA1sShadowH_le_W hSt)
  have hQF := fg_q_fits hs t hlen
  let ρ : Env [authSendQAtomicTy, a1s2ShadowStTy, AqTy] :=
    .cons x (SdQEnv s t)
  have hF : EfW w ρ := ⟨hxF, hStF, hQF, trivial⟩
  have hNoneLen := encode_rdec_le_of_respFitR hs.2.1 t hlen (.inl ()) trivial
  have hStNext : AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal 0 0 (fgN0 b (k + 1)) _ (fgA1sShadowShpH n0N)) s :=
    sat_noM_step fgA1sShadowH_nNext_noM fgA1sShadowH_leShift (fgN0_step b k)
      (sat_of_le fgA1sShadowH_leNext hSt)
  obtain ⟨_, hChk0⟩ := certSD_hon1 hc0 (legA1sSendCheck_hon S F)
    (fgCapsOk_of_patEq S b (legA1sSendCheck_caps S F)) (fgTagsSmall_of_pat patA1sSendCheck)
    (legA1sSendCheck_lits S F) hN (.cons (s.1, x) .nil) (envFitsW_singleton ⟨hStF.1, hxF⟩)
    (absEnvSat_singleton ⟨hSt.1, hxw⟩) (fun _ h => h)
  have hChk := compOkAt_liftCs1 (a1sSendCheckLegCH S F) (.pair (.fst .v1) .v0) ρ hF
    ⟨trivial, trivial⟩ le_rfl hChk0
  unfold a1sArm_sendH; intro v hv; dsimp only [wireEval] at hv; split_ifs at hv
  · rw [mem_gsupp_pure hv]; exact ⟨hNoneLen, hStNext⟩
  · obtain ⟨sv, hsv, hv⟩ := mem_gsupp_bind hv
    have hsvS := hChk.2.1 sv hsv
    cases sv with
    | inl a =>
        rw [mem_gsupp_pure hv]
        exact ⟨encode_rdec_le_of_respFitR hs.2.1 t hlen a.1 (respBaseOutH_to_respFitR hsvS.1),
          sat_noM_step fgA1sShadowH_nNext_noM fgA1sShadowH_leShift (fgN0_step b k)
            ⟨hsvS.2, sat_of_le fgAuxW_leNext hSt.2⟩⟩
    | inr u =>
        let ρ2 := Env.cons (t := .unit) u (.cons (t := a1sChkOutTy) (.inr u) ρ)
        have hF2 : EfW w ρ2 := ⟨trivial, trivial, hF⟩
        exact gsupp_a1sDelegateCoreArm
          (Pr := fun r => (BitCodec.encode ((authCodec S).rdec t r)).length ≤ n)
          hc0 hN .v3 ρ2 _ hF2 trivial a1sPut_certH hSt.1 hNoneLen hStNext
          (fun _ _ h1 h2 =>
            sat_noM_step fgA1sShadowH_nNext_noM fgA1sShadowH_leShift (fgN0_step b k) ⟨h1, h2⟩)
          (fun y hy => by
            rw [fgCoreArm_sendH_neLen_gsupp (a1sCaseAPa2AtomicE (.fst .v3))
              (a1sSimAtomicE (.fst .v3)) (a1sSigBAtomicE (.fst .v3)) (.snd .v3) .v2 ρ2 hy hne]
            exact ⟨hNoneLen, ⟨trivial, ⟨hStF.1.1.1.2, hStF.1.1.2⟩, hStF.2⟩,
              ⟨sat_of_le fgSimH_leNext hSt.1.1.1.2, hSt.1.1.2⟩, sat_of_le fgAuxW_leNext hSt.2⟩)
          v hv

private theorem a1sViewOkW {S : Setup} {b : QueryBudget} {w k : ℕ}
    (hc : RegimeCtx w 0 (fgN0 b k) (SdF S b)) (hN : 2 ^ 32 ≤ fgN0 b k)
    {s : a1s2ShadowStTy.denote} {t : AuthQuery S}
    (hStF : VfW w a1s2ShadowStTy s) (hQF : VfW w AqTy ((authCodec S).qenc t))
    (hSt : SatR w 0 (fgN0 b k) (fgA1sShadowShpW n0N) s) :
    FgViewOk (b := b) (w := w) (k := k) (a1sView (SdF S b)) s t (fgSimShpW n0N) 100000 :=
  ⟨fun _ hpF => let h := a1sCaseAPa2AtomicE_ok hc hN (.fst .v1) _ (sEnvF hStF hQF hpF) trivial rfl hSt.1
    ⟨h.1, h.2.2, h.2.1⟩,
   fun _ _ => ⟨trivial, rfl, hSt.1.1.1.2⟩, fun _ _ => ⟨trivial, rfl, hSt.1.1.2⟩, fun _ _ => ⟨trivial, rfl, hSt.2⟩⟩

private theorem a1s2KindHandleH_dom {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k ≤ 2 * b.q_total + 1)
    {s : a1s2ShadowStTy.denote} (t : AuthQuery S) (hlen : ((authGame S).encQ t).length ≤ n)
    (hSt : SatR w 0 (fgN0 b k) (fgA1sShadowShpW n0N) s) :
    let F := SdF S b
    SdDomOk w (a1s2KindHandleH S b) (SdQEnv s t)
      (fun v => NoDhSecretsAuth v.1 ∧ SatR w 0 (fgN0 b (k + 1)) (fgA1sShadowShpW n0N) v.2 ∧
        (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤
          if (authGame S).kind t = 0 then fgRespOnMax else 3000)
      (if (authGame S).kind t = 0 then sigOnCap F else fgOffCap F) := by
  let F := SdF S b
  have hc := fgCtx hs (M := 0) (Nat.zero_le _) (by omega : k ≤ 2 * b.q_total + 2)
  have hN := fgN0_ge_2p32 b k; have hStF := sat_a1sShadowW_to_fits hc hSt; have hQF := fg_q_fits hs t hlen
  have hOnP : ∀ (o : ArTy.denote × a1s2ShadowStTy.denote), (authGame S).kind t = 0 →
      SatR w 0 (fgN0 b k) respOnOutW o.1 ∧ SatR w 0 (fgN0 b k) (fgA1sShadowShpW nNext) o.2 →
      NoDhSecretsAuth o.1 ∧ SatR w 0 (fgN0 b (k + 1)) (fgA1sShadowShpW n0N) o.2 ∧
        (BitCodec.encode ((authCodec S).rdec t o.1)).length ≤
          if (authGame S).kind t = 0 then fgRespOnMax else 3000 := fun o hk0 ⟨h1, h2⟩ => by
    obtain ⟨hno, hl⟩ := respOnOutW_noDh_and_len t h1
    exact ⟨hno, sat_noM_step fgA1sShadowW_nNext_noM fgA1sShadowW_leShift (fgN0_step b k) h2, by simp [hk0, fgRespOnMax, hl]⟩
  have hOffP : ∀ (o : ArTy.denote × a1s2ShadowStTy.denote), (authGame S).kind t = 1 →
      SatR w 0 (fgN0 b k) respOffOutW o.1 ∧ SatR w 0 (fgN0 b k) (fgA1sShadowShpW nNext) o.2 →
      NoDhSecretsAuth o.1 ∧ SatR w 0 (fgN0 b (k + 1)) (fgA1sShadowShpW n0N) o.2 ∧
        (BitCodec.encode ((authCodec S).rdec t o.1)).length ≤
          if (authGame S).kind t = 0 then fgRespOnMax else 3000 := fun o hk1 ⟨h1, h2⟩ => by
    obtain ⟨hno, hl⟩ := respOffOutW_noDh_and_len t h1
    exact ⟨hno, sat_noM_step fgA1sShadowW_nNext_noM fgA1sShadowW_leShift (fgN0_step b k) h2,
      by rw [hk1]; simp only [Nat.one_ne_zero, ↓reduceIte]; exact hl.trans (by decide)⟩
  unfold a1s2KindHandleH
  exact fgCoreDispatch_dom hs hk (a1sView F) (a1sSpecArms S F) t hlen _ 100000 (sigOnCap F) (fgOffCap F) hStF
    (a1sViewOkW hc hN hStF hQF hSt)
    (fun core hk0 hpF hwC hCore => compOkAt_mono
      (sWrapW respOnOutW hc hN (sEnvF hStF hQF hpF) hSt trivial core hCore)
      (fun _ h => hOnP _ hk0 h) (by dsimp only [sigOnCap, F] at hwC ⊢; clear * - hwC; omega))
    (fun opk x hk0 hxF hx => by
      cases opk <;> exact compOkAt_mono (a1sArm_sendH_dom hc hN _ (sEnvF hStF hQF hxF) hx hSt)
        (fun _ h => hOnP _ hk0 h) le_rfl)
    (fun opk x hk0 hxF hx => by
      cases opk <;>
        (dsimp only [a1sSpecArms]; unfold a1sArm_recv
         exact compOkAt_mono (sWrapW respOnOutW hc hN (sEnvF hStF hQF hxF) hSt trivial _
           (fgCoreArm_recv_dom hc hN _ (a1sSimAtomicE (.fst .v1)) (a1sSigBAtomicE (.fst .v1))
             (.snd .v1) .v0 _ (sEnvF hStF hQF hxF) trivial rfl hSt.1.1.1.2 trivial rfl hSt.1.1.2
             trivial rfl hSt.2 trivial rfl hx))
           (fun _ h => hOnP _ hk0 h) (by dsimp only [sigOnCap, F]; clear * -; omega)))
    (fun sec ht hsecF hsecS hqS => by
      subst ht; dsimp only [a1sSpecArms]; rw [a1sArm_roQuery_eq]
      exact compOkAt_mono (sWrapW respOffOutW hc hN (sEnvF hStF hQF hsecF) hSt trivial (a1sRoQCore F)
        (certSD_dom2 (cap := 55000000 + 800000 * F.K_on + 15000000 * (2 * bits F.K_cap + 2))
          hc (a1sRoQ_dom S F) (fgCapsOk_of_patEq S b (a1sRoQ_caps S F)) (fgTagsSmall_of_pat patRoQ)
          (a1sRoQ_lits F) hN _ (sEnvF hStF hQF hsecF) ⟨hsecS, hSt, hqS, trivial⟩
          (fun _ h1 h2 => ⟨h1, h2.1, h2.2⟩) (by dsimp only [F]; clear * -; omega)))
        (fun _ h => hOffP _ rfl h) (by dsimp only [fgOffCap, F]; clear * -; omega))
    (fun rk dh ht hpF hpS hqS => by
      subst ht; dsimp only [a1sSpecArms]; unfold a1sArm_roRootQueryH
      exact compOkAt_mono (sWrapW respOffOutW hc hN (sEnvF hStF hQF hpF) hSt trivial (a1sRoRootCore F)
        (certSD_dom2 (cap := 55000000 + 800000 * F.K_on + 15000000 * (2 * bits F.K_cap + 2))
          hc (a1sRoRoot_dom S F) (fgCapsOk_of_patEq S b (a1sRoRoot_caps S F)) (fgTagsSmall_of_pat patRoRoot)
          (a1sRoRoot_lits F) hN _ (sEnvF hStF hQF hpF) ⟨hpS, hSt, hqS, trivial⟩
          (fun _ h1 h2 => ⟨h1, h2.1, h2.2⟩) (by dsimp only [F]; clear * -; omega)))
        (fun _ h => hOffP _ rfl h) (by dsimp only [fgOffCap, F]; clear * -; omega))

private theorem a1s2KindHandleH_short {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k ≤ 2 * b.q_total + 1)
    {s : a1s2ShadowStTy.denote} (t : AuthQuery S) (hlen : ((authGame S).encQ t).length ≤ n)
    (hSt : SatR w 0 (fgN0 b k) (fgA1sShadowShpW n0N) s) :
    compQFit SdShTr SigDdhDomQ
      (a1s2KindHandleH S b) (SdQEnv s t) := by
  let F := SdF S b
  have hc := fgCtx hs (M := 0) (Nat.zero_le _) (by omega : k ≤ 2 * b.q_total + 2)
  have hN := fgN0_ge_2p32 b k; have hStF := sat_a1sShadowW_to_fits hc hSt; have hQF := fg_q_fits hs t hlen
  unfold a1s2KindHandleH
  exact fgCoreDispatch_short hs hk (a1sView F) (a1sSpecArms S F) t hlen hStF (a1sViewOkW hc hN hStF hQF hSt)
    (fun _ _ ⟨_, hCore⟩ => compQFit_a1sWrap .v1 _ _ hCore.2.2.1)
    (fun opk x hxF hx => by cases opk <;> exact a1sArm_sendH_short hc hN _ (sEnvF hStF hQF hxF) hx hSt)
    (fun opk i x hxF hx => by
      cases opk <;>
        (dsimp only [a1sSpecArms]; unfold a1sArm_recv
         exact compQFit_a1sWrap .v1 _ _ (fgCoreArm_recv_short hc hN _ i (a1sSimAtomicE (.fst .v1))
           (a1sSigBAtomicE (.fst .v1)) (.snd .v1) .v0 _ (sEnvF hStF hQF hxF) trivial hSt.1.1.1.2
           trivial trivial hSt.2 trivial hx).choose_spec.2.2.1))
    (fun _ ht _ _ _ => by subst ht; exact compQFit_of_compTagsAllB _ sigDdhDomQ_of_not_var _ _ (a1sArm_roQuery_noVar _))
    (fun _ _ ht _ _ _ => by subst ht; exact compQFit_of_compTagsAllB _ sigDdhDomQ_of_not_var _ _ (a1sArm_roRootQueryH_noVar _))

private theorem a1s2KindHandleH_kind1_short {S : Setup} {b : QueryBudget}
    (s : a1s2ShadowStTy.denote) (t : AuthQuery S) (hk1 : (authGame S).kind t = 1) :
    compQFit SdShTr SigDdhDomQ
      (a1s2KindHandleH S b) (SdQEnv s t) :=
  dispatchAuthQ_kind1_short s t hk1 (a1sArm_roQuery_noVar _) (a1sArm_roRootQueryH_noVar _)

private theorem a1s2KindHandleH_hon {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k ≤ 2 * b.q_total + 1)
    {s : a1s2ShadowStTy.denote} (t : AuthQuery S) (hlen : ((authGame S).encQ t).length ≤ n)
    (hSt : SatR w 0 (fgN0 b k) (fgA1sShadowShpH n0N) s) :
    ∀ v ∈ gsupp SdI SdHonA
      (wireEval (a1s2KindHandleH S b) (SdQEnv s t)),
      (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ n ∧
        AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal 0 0 (fgN0 b (k + 1)) _ (fgA1sShadowShpH n0N)) v.2 := by
  let F := SdF S b
  have hc0 := fgCtx hs (M := 0) (Nat.zero_le _) (by omega : k ≤ 2 * b.q_total + 2)
  have hN := fgN0_ge_2p32 b k; have hStF := sat_a1sShadowW_to_fits hc0 (sat_of_le fgA1sShadowH_le_W hSt)
  have hQF := fg_q_fits hs t hlen; have hS := hs.2.2.2.1
  have hBaseLen : ∀ r, SatR w 0 (fgN0 b k) (respBaseOutH S) r →
      (BitCodec.encode ((authCodec S).rdec t r)).length ≤ n := fun r hr =>
    encode_rdec_le_of_respFitR hs.2.1 t hlen r (respBaseOutH_to_respFitR hr)
  have hStep {M : ℕ} {Pr : ArTy.denote → Prop} {pTy : SdT}
      {arm : SdComp [pTy, a1s2ShadowStTy, AqTy]
        (.prod ArTy a1s2ShadowStTy)} {p : pTy.denote}
      (hLen : ∀ r, Pr r → (BitCodec.encode ((authCodec S).rdec t r)).length ≤ n)
      (hG : ∀ v ∈ gsupp SdI SdHonA
        (wireEval arm (SdPQE p s t)),
        Pr v.1 ∧ SatR w M (fgN0 b k) (fgA1sShadowShpH nNext) v.2) :
      ∀ v ∈ gsupp SdI SdHonA
        (wireEval arm (SdPQE p s t)),
        (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ n ∧
          AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal 0 0 (fgN0 b (k + 1)) _ (fgA1sShadowShpH n0N)) v.2 :=
    fun v hv => let ⟨h1, h2⟩ := hG v hv
      ⟨hLen v.1 h1, sat_noM_step fgA1sShadowH_nNext_noM fgA1sShadowH_leShift (fgN0_step b k) h2⟩
  have hSendArm : ∀ (opk : Bool) {u bu m0 m1} {iv : ℕ},
      ((∃ i : Fin S.N_send_opk, t = .sendOPK u i bu m0 m1 ∧ iv = i.val) ∨
       (∃ i : Fin S.N_send_no_opk, t = .sendNoOPK u i bu m0 m1 ∧ iv = i.val)) →
      ∀ v ∈ gsupp SdI SdHonA
        (wireEval (a1sArm_sendH S F opk)
          (.cons (u.val, (iv, (bundleV bu, (m0, m1))))
            (SdQEnv s t))),
        (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ n ∧
          AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal 0 0 (fgN0 b (k + 1)) _ (fgA1sShadowShpH n0N)) v.2 := by
    intro opk u bu m0 m1 iv ht
    have hxF : VfW w authSendQAtomicTy (u.val, (iv, (bundleV bu, (m0, m1)))) := by
      rcases ht with ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ <;> exact hQF
    have hxW0 : SatR w 0 (fgN0 b k) sendShW
        (u.val, (iv, (bundleV bu, (m0, m1)))) := by
      rcases ht with ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩
      · exact fg_q_sendOpkW_sat (w := w) hS hN hs.2.2.1 hlen
      · exact fg_q_sendNoOpkW_sat (w := w) hS hN hs.2.2.1 hlen
    by_cases hEq : m0.length = m1.length
    · obtain ⟨hM, hq, hRLen⟩ := fgHonSend_unpack (k := k)
        (x := (u.val, (iv, (bundleV bu, (m0, m1))))) hs hlen
        (ht.elim (fun ⟨i, h, hi⟩ => Or.inl ⟨i, h, by subst hi; rfl⟩)
          (fun ⟨i, h, hi⟩ => Or.inr ⟨i, h, by subst hi; rfl⟩)) hEq
      have hcM := fgCtx hs hM (by omega : k ≤ 2 * b.q_total + 2)
      have hStM := sat_noM_mono (M2 := m0.length) fgA1sShadowH_noM le_rfl hSt
      have hqW := sat_noM_mono (M2 := m0.length) sendShW_noM le_rfl hxW0
      exact hStep (M := m0.length)
        (fun r (hr : SatR w m0.length (fgN0 b k) (respBaseOutH S) r ∨
            SatR w m0.length (fgN0 b k) (respSendOutH S) r) =>
          hr.elim (fun hb => encode_rdec_le_of_respFitR hs.2.1 t hlen r (respBaseOutH_to_respFitR hb)) (hRLen r))
        (a1sArm_sendH_hon hcM hN opk (sEnvF hStF hQF hxF) hq hqW hStM)
    · exact a1sArm_sendH_neLen hs hk opk t hlen hxF hEq hxW0 hSt
  have hRecvArm : ∀ (opk : Bool) {k0 j msg} {x : authRecvQAtomicTy.denote},
      ((∃ o, t = .recvOPK k0 j o msg ∧ x = (k0.val, (j.val, (o.val, preKeyMsgV msg)))) ∨
       (∃ l, t = .recvNoOPK k0 j l msg ∧ x = (k0.val, (j.val, (l.val, preKeyMsgV msg))))) →
      ∀ v ∈ gsupp SdI SdHonA
        (wireEval (a1sArm_recv S F opk) (SdPQE x s t)),
        (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ n ∧
          AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal 0 0 (fgN0 b (k + 1)) _ (fgA1sShadowShpH n0N)) v.2 := by
    intro opk k0 j msg x ht
    have hxF : VfW w authRecvQAtomicTy x := by rcases ht with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> exact hQF
    obtain ⟨hLong, hShort⟩ := fgHonRecv_unpack (k := k) hs hlen ht
    unfold a1sArm_recv
    by_cases hKem : 165 ≤ msg.hdr.kemCt.length
    · obtain ⟨hM, hq, hRLen⟩ := hLong hKem
      have hcM := fgCtx hs hM (by omega : k ≤ 2 * b.q_total + 2)
      have hStM := sat_noM_mono (M2 := msg.aeadCt.length) fgA1sShadowH_noM le_rfl hSt
      exact hStep (M := msg.aeadCt.length) hRLen (sWrapH (respRecvOutH S) hcM hN (sEnvF hStF hQF hxF) hStM trivial _
        (fgCoreArm_recv_hon hcM hN opk false (a1sSimAtomicE (.fst .v1)) (a1sSigBAtomicE (.fst .v1))
          (.snd .v1) .v0 _ (sEnvF hStF hQF hxF) trivial hStM.1.1.1.2 trivial hStM.1.1.2 trivial hStM.2 trivial hq))
    · exact hStep (M := 0) (fun r hr => encode_rdec_le_of_respFitR hs.2.1 t hlen r (respRecvShortKemOutH_to_respFitR hr))
        (sWrapH (respRecvShortKemOutH S) hc0 hN (sEnvF hStF hQF hxF) hSt trivial _
          (fgCoreArm_recv_hon hc0 hN opk true (a1sSimAtomicE (.fst .v1)) (a1sSigBAtomicE (.fst .v1))
            (.snd .v1) .v0 _ (sEnvF hStF hQF hxF) trivial hSt.1.1.1.2 trivial hSt.1.1.2 trivial hSt.2 trivial (hShort hKem)))
  unfold a1s2KindHandleH
  exact fgCoreDispatch_hon hs hk (a1sView F) (a1sSpecArms S F) t hlen _ (wPa := 100000) hStF
    ⟨fun _ hpF => by
        have h := a1sCaseAPa2AtomicE_ok hc0 hN (.fst .v1) _ (sEnvF hStF hQF hpF) trivial rfl
          (sat_of_le fgA1sShadowH_le_W hSt).1
        exact ⟨h.1, h.2.2, h.2.1⟩,
     fun _ _ => ⟨trivial, rfl, hSt.1.1.1.2⟩, fun _ _ => ⟨trivial, rfl, hSt.1.1.2⟩, fun _ _ => ⟨trivial, rfl, hSt.2⟩⟩
    (fun core hpF hCore => hStep hBaseLen (sWrapH (respBaseOutH S) hc0 hN (sEnvF hStF hQF hpF) hSt trivial core hCore))
    (fun _ i _ _ _ ht => hSendArm true (Or.inl ⟨i, ht, rfl⟩))
    (fun _ i _ _ _ ht => hSendArm false (Or.inr ⟨i, ht, rfl⟩))
    (fun _ _ o _ ht => hRecvArm true (Or.inl ⟨o, ht, rfl⟩))
    (fun _ _ l _ ht => hRecvArm false (Or.inr ⟨l, ht, rfl⟩))
    (fun sec ht hsecF hsecS hqS => by
      subst ht; dsimp only [a1sSpecArms]; rw [a1sArm_roQuery_eq]
      exact hStep hBaseLen (sWrapH (respBaseOutH S) hc0 hN (sEnvF hStF hQF hsecF) hSt trivial (a1sRoQCore F)
        (certSD_hon2 hc0 (a1sRoQ_hon S F) (fgCapsOk_of_patEq S b (a1sRoQ_caps S F)) (fgTagsSmall_of_pat patRoQ)
          (a1sRoQ_lits F) hN _ (sEnvF hStF hQF hsecF) ⟨hsecS, hSt, hqS, trivial⟩ (fun _ h1 h2 => ⟨h1, h2.1, h2.2⟩))))
    (fun rk dh ht hpF hpS hqS => by
      subst ht; dsimp only [a1sSpecArms]; unfold a1sArm_roRootQueryH
      exact hStep hBaseLen (sWrapH (respBaseOutH S) hc0 hN (sEnvF hStF hQF hpF) hSt trivial (a1sRoRootCore F)
        (certSD_hon2 hc0 (a1sRoRoot_hon S F) (fgCapsOk_of_patEq S b (a1sRoRoot_caps S F)) (fgTagsSmall_of_pat patRoRoot)
          (a1sRoRoot_lits F) hN _ (sEnvF hStF hQF hpF) ⟨hpS, hSt, hqS, trivial⟩ (fun _ h1 h2 => ⟨h1, h2.1, h2.2⟩))))

end A1sHandleCerts

/-! ## §4. `SigGdhCoreInst` Assembly & Closed `authM5SigCert_closed` -/

private theorem a1sInit_unitQ0 (S : Setup) (b : QueryBudget) :
    (a1s2KindInit S b).queries (fun _ => 1) (fun _ => 0) = 0 :=
  Nat.eq_zero_of_le_zero (queries_unit_le_of_flat _ (by kernel_rfl))

private theorem a1sFin_unitQ0 :
    a1s2KindFinish.queries (fun _ => 1) (fun _ => 0) = 0 :=
  Nat.eq_zero_of_le_zero (queries_unit_le_of_flat _ (by kernel_rfl))

private theorem a1sShadow_sameNats :
    sameNats a1s2ShadowStTy (fgA1sShadowShpH n0N) (fgA1sShadowShpW n0N) = true := by kernel_rfl

section SigCoreIrred
attribute [local irreducible] a1s2KindInit a1s2KindHandleH a1s2KindFinish
  CanonComp.mapQueryComp reSampC clampPhase1

private theorem sigClosedPkg (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    AuthGdhReach2.SigGdhClosedPkg S b w n hs (a1s2KindProgH S b)
      (sigWire (authGame S)).cIn (sigWire (authGame S)).cOut SigInHonest
      (canonAuTSigNatRCG S b hs.1.1 n (canonAuthHeadlineFuels S b n)) (canonAuthSplitNums S b).sig
      sigChalPreds ![2 * min S.N_spk_tot S.N_recv, authGdhQueryBudget S b, gdhPrimQueryBudget S b] :=
  mkSigGdhClosed hs (a1s2KindProgH S b) (sigWire (authGame S)).cIn (sigWire (authGame S)).cOut
    SigInHonest (canonAuTSigNatRCG S b hs.1.1 n (canonAuthHeadlineFuels S b n))
    (canonAuthSplitNums S b).sig 50000000
    (1000000000 + 500000000 * (authKindCounts b 0 * (authKindCounts b 0 + 1))) 10000000
    (sigOnCap (SdF S b)) 0
    (pbPqLay 32) (layW_pb (by have := hs.1.1; omega) 32) rfl
    (pbPairSer w 1569 64 []) (pbPairSer_t w 1569 64 [])
    (fun o => o.1.length ≤ 1569 ∧ o.2.length ≤ 64) (fgA1sShadowShpW n0N) (fgA1sShadowShpH n0N)
    ⟨a1sShadow_sameNats, a1s2H_pqAuthMFOpB S b, a1s2H_inRange S b,
      ⟨compReq_reSamp_canonAuTrunc_le hs.1.1 _ (authPhaseB_clampPhase1 (a1s2H_init_pb S b)) (compNB_clampPhase1 (a1s2H_init_nb S b)) (by decide),
       compReq_reSamp_canonAuTrunc_le hs.1.1 _ (a1s2H_handle_pb S b) (a1s2H_handle_nb S b) (by decide),
       compReq_reSamp_canonAuTrunc_le hs.1.1 _ (a1s2H_finish_pb S b) (a1s2H_finish_nb S b) (by decide)⟩,
      (canonAuthSplitOK S b).sig.fix_le, (canonAuthSplitOK S b).sig.split_le,
      fun k _ hk hR => sat_a1sShadowW_to_fits (fgCtx hs (M := 0) (Nat.zero_le _) (by omega)) hR,
      fun _ _ t hk hlen hR => a1s2KindHandleH_dom hs hk t hlen hR,
      a1s2KindHandleH_gdh58 S b, (a1s2KindProgH_splitCert S b).on_le, (a1s2KindProgH_splitCert S b).off_le,
      a1sInit_unitQ0 S b, a1sInit_noVar S b, a1sFin_noVar,
      fun _ _ t hk hlen hR => a1s2KindHandleH_short hs hk t hlen hR,
      fun s t hk1 => a1s2KindHandleH_kind1_short s t hk1,
      fun s t hQ => a1s_handle_guardedQ (pos64 hs.1.1) s t hQ,
      fun _ hx => a1s2KindInit_hon hs hx,
      fun _ _ t hk hlen hSt => a1s2KindHandleH_hon hs hk t hlen hSt⟩
    rfl (by decide) (by decide) (by omega) (Nat.le_add_right _ _)
    (fun o ⟨h1, h2⟩ => by
      have h0 := pbPairSer_time_le w 1569 64 o
      have he1 := encode_bytes_len o.1; have he2 := encode_bytes_len o.2
      have hlen : (BitCodec.encode o).length = (BitCodec.encode o.1).length + (BitCodec.encode o.2).length := List.length_append
      change 5 + (pbPairSer w 1569 64 []).time o + 5 ≤ _; omega)
    (fun o _ => by
      have hd : (sigWire (authGame S)).cOut.decode ((pbPairSer w 1569 64 []).bits o) = some (o, []) := by
        rw [pbPairSer_bits]; change BitCodec.decode _ = _
        simpa using dec_enc (lawfulBitCodec_prod lawful_bytes lawful_bytes) o []
      exact ⟨hd, by unfold WireCodec.decodeOut; rw [hd]⟩)
    (fun _ hx => sigInHonest_cIn_len_le hx)
    (fun x hx => let hxLen := sigIn_len_le hs hx
      ⟨(pbPq_layEnc 32 x).symm, pbPq_layOK 32 x, pb32_valFitsW hs.1.1 hxLen, pbPqLay_ndesSlopeTD_le hs.1.2 hx⟩)
    (fun _ hx => a1s2KindInit_dom hs (sigIn_len_le hs hx))
    (fun _ _ bv hk hR => a1s2KindFinish_dom hs (by omega) bv hR)
    (fun {_ _ _} h1 h2 h3 => sig_tB_on_of_wp h1 h2 h3 (a1s2KindProgH_splitCert_cOn S b))
    (fun hq1 {_ _ _} h1 h2 h3 => fg_tB_off_of_wp hq1 h1 h2 h3 (a1s2KindProgH_splitCert_cOff S b))
    (fun s bv => guardedQueriesWithin_of_compQFit_le _ _ _ _
      (by dsimp only [a1s2KindProgH]; rw [reSampC_queries_unit, canonAuTruncC_queries_unit tightWidths, a1sFin_unitQ0]; exact Nat.zero_le _)
      (compQFit_canonAuTruncC_reSamp_short (pos64 hs.1.1) a1s2KindFinish (a1s2H_inRange S b).finish
        (compQFit_of_compTagsAllB _ sigDdhDomQ_of_not_var _ _ a1sFin_noVar)))
    sigChalPreds isSigChalQuery isDdhChalQuery isPrimQuery
    ![2 * min S.N_spk_tot S.N_recv, authGdhQueryBudget S b, gdhPrimQueryBudget S b]
    (fun j _ => by fin_cases j <;> rfl) (fun j _ _ _ => by fin_cases j <;> rfl)
    (fun q hq => by rcases q with (_ | _) | (_ | _) <;> exact hq)
    (fun q hq => by rcases q with (_ | _) | (_ | _) <;> exact hq)
    (fun q hq => by rcases q with (_ | _) | (_ | _) <;> exact hq)
    (a1s2KindProgH_sigBounded S b) (a1s2KindProgH_ddhBounded S b)
    (a1s2KindProgH_primBounded_gdhPrimQueryBudget S b)

/-- **Closed Audit-M5 Arm 1 (`sig`)**: `a1s2KindProg` Word-RAM certificate (`0` open hypotheses). -/
def authM5SigCert_closed (S : Setup) : AuthM5SigCert S where
  red b w n := (authPqMFRedsT S (fun b' _ n' => canonAuthHeadlineFuels S b' n') b w n).sig
  tight b w n hs := by
    rw [authPqMFRedsT_of_ge64 S _ b hs.1.1 n]
    exact TightCert1.of_raw (D_tight := 2 ^ 30) (nfbN₀ := 48) (K_pc := 23)
      (auth_sig_rawStats hs (canonAuthHeadlineFuels S b n)) natFieldBits_two_pow_22_le
  res b w n hs := by
    obtain ⟨h1, h2, h3⟩ := au_sig_fuels_okT S b hs (canonAuthSplitNums S b) (canonAuthSplitOK S b).sig
    have pkg := sigClosedPkg S b hs
    rw [authPqMFRedsT_of_ge64 S _ b hs.1.1 n]
    exact authM5_res1_of_raw (auth_sig_rawStats hs (canonAuthHeadlineFuels S b n))
      ⟨h1, h2, h3, pkg.hHalts, pkg.hHon, pkg.hQC⟩
  adv_eq b w n hs A hFit P hP hSpqr := by
    have pkg := sigClosedPkg S b hs
    rw [authPqMFRedsT_of_ge64 S _ b hs.1.1 n]
    exact authSigAdv_eq_of_canonKernelSimT hs.1 (fun pk hpk => (pkg.hKD A hFit pk hpk).1)
      (fun pk hpk => (pkg.hKD A hFit pk hpk).2) hP hSpqr

end SigCoreIrred

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigV2Close

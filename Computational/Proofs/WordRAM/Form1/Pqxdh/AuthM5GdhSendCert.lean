/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WInterface  -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.AtomicLift
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhBoundsH
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhChalBoundsH
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSiggdhEq
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeyGapDhSessionSplit
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSend
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSendH
import Computational.Proofs.WordRAM.Compile.Auto.AbsDomain
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.PqAuthMFTable
import Computational.Proofs.WordRAM.Compile.PqMFAuthM5GdhSend
import Computational.Proofs.WordRAM.Compile.PqMFNodesAuth1
import Computational.Proofs.WordRAM.Compile.PqMFTightAuth
import Computational.Proofs.WordRAM.Compile.PqMFTightLink
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Form1.PqTagCapAuth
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
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts
import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly

/-!
# Closed Audit-M5 Word-RAM Certificate for `Auth.gdhSend` (`AuthM5GdhSendCert`)

Untrusted, proofs only (`Computational/Proofs/WordRAM/Form1/Pqxdh/`, `std3` axioms only).
Closes **Audit-M5 Arm 3 / 10 (`gdhSend`)**: `authM5GdhSendCert_closed (S : Setup) : AuthM5GdhSendCert S`.

Instantiates `SigGdhCoreInst` (`AuthSigV2Reach`) by reusing `a1g2KindHandleH_{dom,short,hon}`
verbatim from `AuthGdhReach2`, proving `a1g2SendKindInit` (`bernoulliRatioC`/`sampleRoleSend2C`
+ reflective tail) and `a1g2KindFinish` (`fgExtract2K` via `certSD_dom1Q`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5GdhSendCert

open OracleComp OracleSpec
open _root_.MainSecurity (Fits OracleRAMTransducer RAMKindBudget)
open _root_.ReductionDsl (Comp CostedReduction Env Expr PB Ty Var pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthAdversary AuthQuery BoundedAdv Bytes QueryBudget Setup SetupFits32
  gdhPrimQueryBudget isPrimQuery)
open _root_.SignalPqxdh.Costed (authCodec pqAuthSigAndDdhIface)
open _root_.SignalPqxdh.LegacyCosted (B pqSig pqxdhOps)
open _root_.SignalPqxdh.Security (authChalIfaceDdhQueryWeight authChalIfacePrimQueryWeight
  authChalIfaceSigQueryWeight authGdhQueryBudget authKindCounts authQueryKind
  samplerZeroQueryWeight stepCostBudgetRAM)
open _root_.SignalPqxdh.Security.RAM (authGame authWireMin gdhWire)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (a1g2SendInitDsl a1gRole2Ty
  a1g_split_prim_eq_gdhPrimQueryBudget authAdv_gameBound authAdv_sessionBound_on bernoulliRatioC
  bindV emptyAuthStE emptySimE fgInitSend2Dsl fgSimTy gs2Ty isAuthSessionQ sampleRoleSend2C
  sampleSpkPair2C)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename embedTy mapComp mapExpr tlAuthSigDdh)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhBoundsH
  (a1g2KindHandleH_eval_NS a1g2KindHandleH_primQueries_le a1g2KindHandleNS_primQueries_le
   a1gArm_sendH_prim_le pqAuthSigAndDdhIface_fwdU_primBound pqAuthSigAndDdhIface_primW_hw
   split_arith_kind)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhChalBoundsH
  (a1g2KindHandleH_of_init_ddhBounded a1g2KindHandleH_of_init_sigBounded a1gArm_sendH_ddh_le)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSiggdhEq
  (pqxdhAuth1KeyKind_gdhSend_bounded)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels wk1)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1g2KindFinish
  a1g2ShadowStTy a1gArm_corrupt a1gArm_genOPK a1gArm_initPrin a1gArm_recv a1gArm_registerKey
  a1gArm_revealDh a1gArm_roQuery emptyFgAuthShadowAuxE fgExtract2K)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCost
  (a1g2KindFinish_prim_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn
  (a1gArm_recv_ddh_le a1gArm_recv_prim_le a1gArm_recv_sig_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (a1g2KindHandleH
  a1g2KindProgH a1gArm_genSPKH a1gArm_roRootQueryH a1gArm_sendH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSend
  (a1g2SendKindInit a1g2SendKindInit_cost_le_kindInit a1g2SendKindInit_ddh_eq
   a1g2SendKindInit_prim_eq a1g2SendKindInit_sig_eq a1g2SendKindProg)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSendH
  (a1g2SendKindProgH a1g2SendKindProgH_elim)
open Computational.Proofs.WordRAM.Compile.Auto.AbsDomain (AbsVal)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (compOpsB redOpsB)
open Computational.Proofs.WordRAM.Compile.CompileSim (GuardedQueriesWithin compQFit)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF pqAuthMFOpB)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5GdhSend (a1g2SendH_inRange a1g2SendH_init_nb
  a1g2SendH_init_pb authM5GdhSendRedOf auth_gdhSend_rawStats canonAuTGdhSendNatRCG canonAuTGdhSendR)
open Computational.Proofs.WordRAM.Compile.PqMFNodesAuth1 (a1g2H_finish_nb a1g2H_handle_nb)
open Computational.Proofs.WordRAM.Compile.PqMFTightAuth (a1g2H_finish_pb a1g2H_handle_pb
  authPhaseB_clampPhase1 compNB_clampPhase1)
open Computational.Proofs.WordRAM.Compile.PqMFTightLink (TightCert1)
open Computational.Proofs.WordRAM.Compile.ReSamp (cost_reSampC reSampC reSampR)
open Computational.Proofs.WordRAM.Form1.PqTagCapAuth (a1g2H_totalCost_le_RAM)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhReach2
  (FgCapPat SigDdhDomPlus a1g2Dispatch_gdh58 a1g2KindHandleH_dom a1g2KindHandleH_hon
   a1g2KindHandleH_short a1g_handle_guardedQ_of_lift absEnvSat_singleton certSD_dom1Q checkWp1Q
   compOkAt_ite dispatchAuthQ_kind1_short envFitsW_cons envFitsW_singleton fgA1gStShpH fgA1gStShpW
   fgCapPatTag fgCapPatVal fgCapsOk_of_patEq fgCtx fgN0 fgN0_ge_2p32 fgSimShpH fgSimShpW
   fgTagsSmall_of_pat mkGdhClosed sat_a1gStW_to_fits)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WBase (authM5_gdh_adv_eq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WInterface (AuthM5GdhSendCert authM5_res1_of_raw)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfCore (pos64)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigV2Reach
  (AqTy ArTy AtExpr EfW EwF SatR SdComp SdDomOk SdF SdHonA SdI SdOpX SdQEnv SdReS SdShReS
   SdShTr SdT SdTrA SigDdhDomQ VfW compOkAt_of_checkWp1F compReq_reSamp_canonAuTrunc_le compTagsAllB
   compTagsAllB_compRename compTagsAllB_mono gdh58InRangeB isVarSigDdhTagB pb32_valFitsW
   pqSigDdhHooksDom pqSigDdhHooksDom_sound_plus pqSigDdhHooksHonest pqSigDdhHooksHonest_sound
   pqSigDdhRawSiteDPlus pqSigDdhShortReSampAns pqSigDdhShortTruncAns pqSigDdhTruncAns
   queries_unit_le_sum queries_zero_of_noQ queries_zero_of_tagB sameNats)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT (authPqMFRedsT canonAuKiTruncC_cost_le
  canonAuTruncC canonAuTruncR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Desc (natFieldBits_two_pow_22_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeArms
  (CompOkAt b32 checkWp1 compLitsLeBI compOkAt_bind compOkAt_clampPhase1_pbPair32
   compOkAt_compRename_eq compOkAt_mono compOkAt_ret n0N)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeComp (CompNatLitsOk compLoopCaps
  evalCompR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeDomain (RShp pqBaseAbs sat_pbDom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn1 clampPhase1
  cost_clampPhase1_le redQueriesIn_clampIn1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (a1g2H_handleCost_le_RAM authNIO_ge_n
  canonAuthNatFuels natRC_all_fuels_ok_offOn stepCostBudgetRAM_floor)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (canonAuthHeadlineFuels
  canonAuthSplitNums canonAuthSplitOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (a1g2H_pqAuthMFOpB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (authKindCounts_le_q_total pqCanonQKind
  pqCanonTSplit pqCanonTUnif)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts (a1g2KindProgH_splitCert
  a1g2KindProgH_splitCert_cOff a1g2KindProgH_splitCert_cOn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (GdhInHonest UnboundedAuthSide
  authNIO gdhChalPreds)

/-! ## §1. Transducer, Syntactic Query Bounds, & Guarded Queries -/

private def authM5GdhSendRed (S : Setup) (b : QueryBudget) (w n : ℕ) : OracleRAMTransducer :=
  if hw : 64 ≤ w then
    authM5GdhSendRedOf S b hw n (canonAuthHeadlineFuels S b n)
  else
    (authPqMFRedsT S (fun b' _ n' => canonAuthHeadlineFuels S b' n') b w n).gdh

private theorem authM5GdhSendRed_of_ge64 (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (n : ℕ) :
    authM5GdhSendRed S b w n = authM5GdhSendRedOf S b hw n (canonAuthHeadlineFuels S b n) := by
  simp only [authM5GdhSendRed, hw, ↓reduceDIte]

private theorem a1g2KindHandleH_gdh58 (S : Setup) (b : QueryBudget) :
    QueriesIn (fun g => gdh58InRangeB g = true) (a1g2KindHandleH S b) :=
  let F := SdF S b
  a1g2Dispatch_gdh58 F ⟨fun c => c, a1gArm_sendH S F true, a1gArm_sendH S F false, a1gArm_recv S F true, a1gArm_recv S F false⟩
    (fun _ => rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

private theorem a1gArm_sendH_sig_zero (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (a1gArm_sendH S F opk).queries authChalIfaceSigQueryWeight samplerZeroQueryWeight = 0 :=
  queries_zero_of_tagB (fun g => match g with | .inr (.inl _) => false | _ => true) _
    (fun g hg => by rcases g with _ | (_ | _) <;> [rfl; cases hg; rfl]) _
    (by cases opk <;> kernel_rfl)

section A1gGuardedQ
attribute [local irreducible] a1gArm_initPrin a1gArm_corrupt a1gArm_genSPKH a1gArm_genOPK
  a1gArm_sendH a1gArm_recv a1gArm_roQuery a1gArm_roRootQueryH a1gArm_revealDh a1gArm_registerKey

private theorem a1g_handle_guardedQ {S : Setup} {b : QueryBudget} {w : ℕ} (hw0 : 0 < w)
    (s : a1g2ShadowStTy.denote) (t : AuthQuery S)
    (hQ : compQFit (I := PqCanonKeyIndArmLeaves.kiSdJ w hw0)
      (SdShReS w hw0) SigDdhDomQ
      (reSampC (pqBaseSampFn w hw0) (canonAuTruncC tightWidths (a1g2KindHandleH S b)))
      (SdQEnv s t)) :
    GuardedQueriesWithin (PqCanonKeyIndArmLeaves.kiSdJ w hw0)
      (SdShReS w hw0) SigDdhDomQ (fun _ => 1)
      (pqCanonQKind S b (b.q_ro + b.q_roRoot) (authQueryKind t))
      (wireEval (reSampC (pqBaseSampFn w hw0) (canonAuTruncC tightWidths (a1g2KindHandleH S b)))
        (SdQEnv s t)) := by
  let F := SdF S b
  have hF0 : F.K_on = min b.q_on b.q_total := AuthKindFuels.K_on_eq_M_on S b
  have hF1 : F.K_ro ≤ min (b.q_ro + b.q_roRoot) b.q_total + min b.q_on b.q_total :=
    AuthKindFuels.K_ro_le_sum S b
  have hQ0V : pqCanonQKind S b (b.q_ro + b.q_roRoot) 0 =
      8 * min (b.q_ro + b.q_roRoot) b.q_total + 16 * min b.q_on b.q_total +
      128 * (min (min b.q_on b.q_total) S.N_dh + min (min b.q_on b.q_total) S.N_sess_tot) + 2500 := rfl
  have hSnd : ∀ opk, (a1gArm_sendH S F opk).queries (fun _ => 1) (fun _ => 0) ≤
      pqCanonQKind S b (b.q_ro + b.q_roRoot) 0 := fun opk =>
    (queries_unit_le_sum _).trans (by
      have := a1gArm_sendH_prim_le S F opk; have := a1gArm_sendH_sig_zero S F opk
      have := a1gArm_sendH_ddh_le S F opk; rw [hQ0V]; omega)
  have hRcv : ∀ opk, (a1gArm_recv S F opk).queries (fun _ => 1) (fun _ => 0) ≤
      pqCanonQKind S b (b.q_ro + b.q_roRoot) 0 := fun opk =>
    (queries_unit_le_sum _).trans (by
      have := a1gArm_recv_prim_le S F opk; have := a1gArm_recv_sig_le S F opk
      have := a1gArm_recv_ddh_le S F opk; rw [hQ0V]; omega)
  exact a1g_handle_guardedQ_of_lift hw0
    ⟨fun c => c, a1gArm_sendH S F true, a1gArm_sendH S F false, a1gArm_recv S F true, a1gArm_recv S F false⟩
    (fun _ => le_rfl) s t hQ (hSnd true) (hSnd false) (hRcv true) (hRcv false)

private theorem a1g2KindHandleH_kind1_short {S : Setup} {b : QueryBudget}
    (s : a1g2ShadowStTy.denote) (t : AuthQuery S) (hk1 : (authGame S).kind t = 1) :
    compQFit SdShTr SigDdhDomQ (a1g2KindHandleH S b)
      (SdQEnv s t) :=
  dispatchAuthQ_kind1_short s t hk1 (by kernel_rfl) (by kernel_rfl)

end A1gGuardedQ

private theorem a1gSt_sameNats :
    sameNats a1g2ShadowStTy (fgA1gStShpH n0N) (fgA1gStShpW n0N) = true := by kernel_rfl

/-! ## §2. `a1g2SendKindInit` Static Certs & `CompOkAt` (`bernoulliRatioC` + Reflective Tail) -/

private abbrev sendInTy : Ty pqSig :=
  .prod (B 32) (B 32)

private abbrev sendRoleShp : RShp (embedTy a1gRole2Ty) :=
  (.any, n0N, (.any, (n0N, n0N), (n0N, n0N)))

private def sendRoleC (S : Setup) :
    SdComp [.prod (PB 32) (PB 32)]
      (embedTy a1gRole2Ty) :=
  mapComp tlAuthSigDdh (liftGdhComp (sampleRoleSend2C S (Δ := [sendInTy])))

private def sendTailC (S : Setup) :
    SdComp
      [embedTy a1gRole2Ty, .prod (PB 32) (PB 32)]
      (.prod .unit (embedTy gs2Ty)) :=
  mapComp tlAuthSigDdh (liftGdhComp
    (bindV
      (sampleSpkPair2C S (Δ := [a1gRole2Ty, sendInTy]))
      fun spk? =>
      bindV .sampleBoolC fun secb =>
        let uv : Expr pqxdhOps
            [.bool, .opt (.prod .nat .nat),
              a1gRole2Ty, sendInTy]
            sendInTy := .var (.vs (.vs (.vs .vz)))
        .ret (.pair .litUnit (.pair
          (.pair (.fst uv) (.pair (.snd uv)
            (.pair (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.v
                (.vz : Var [a1gRole2Ty, sendInTy] _))
              (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.v spk?))))
          (emptySimE
            (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.v secb))))))

private def sendMidRetC (S : Setup) (b : QueryBudget) :
    SdComp
      [.prod .unit (embedTy gs2Ty),
       .prod (PB 32) (PB 32)]
      (.prod .unit (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.a1g2StTy)) :=
  .ret (.pair .unit (.pair (.snd .v0) (.nat (min b.q_total (min S.N_spk_tot S.N_recv)))))

private def sendAuxRetC :
    SdComp
      [.prod .unit (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.a1g2StTy),
       .prod (PB 32) (PB 32)]
      (.prod .unit a1g2ShadowStTy) :=
  .ret (.pair (.fst .v0) (.pair (.snd .v0) emptyFgAuthShadowAuxE))

private theorem a1g2SendKindInit_eq (S : Setup) (b : QueryBudget) :
    a1g2SendKindInit S b =
      .bind (.bind (.bind (sendRoleC S) (sendTailC S)) (sendMidRetC S b)) sendAuxRetC := rfl

private theorem sendRoleC_noQ_ops (S : Setup) :
    compTagsAllB (fun _ => false) (sendRoleC S) = true ∧
    compOpsB pqAuthMFOpB (sendRoleC S) = true := by
  unfold sendRoleC sampleRoleSend2C bernoulliRatioC
  simp only [bindV]
  repeat' split
  all_goals exact ⟨by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl⟩

private theorem sendTailC_noQ_ops (S : Setup) :
    compTagsAllB (fun _ => false) (sendTailC S) = true ∧
    compOpsB pqAuthMFOpB (sendTailC S) = true := by
  unfold sendTailC sampleSpkPair2C
  simp only [bindV]
  split <;> exact ⟨by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl⟩

private theorem a1g2SendKindInit_noQ_ops (S : Setup) (b : QueryBudget) :
    compTagsAllB (fun _ => false) (a1g2SendKindInit S b) = true ∧
    compOpsB pqAuthMFOpB (a1g2SendKindInit S b) = true := by
  rw [a1g2SendKindInit_eq]
  obtain ⟨r1, r2⟩ := sendRoleC_noQ_ops S
  obtain ⟨t1, t2⟩ := sendTailC_noQ_ops S
  have ha : compOpsB pqAuthMFOpB sendAuxRetC = true := by kernel_rfl
  dsimp only [compTagsAllB, compOpsB]
  rw [r1, r2, t1, t2, ha]; exact ⟨rfl, rfl⟩

private theorem a1g2SendH_pqAuthMFOpB (S : Setup) (b : QueryBudget) :
    redOpsB pqAuthMFOpB (a1g2SendKindProgH S b) = true := by
  have hG := a1g2H_pqAuthMFOpB S b
  simp only [redOpsB, a1g2KindProgH, a1g2SendKindProgH, Bool.and_eq_true] at hG ⊢
  exact ⟨(a1g2SendKindInit_noQ_ops S b).2, hG.2.1, hG.2.2⟩

private theorem a1g2SendInit_noVar (S : Setup) (b : QueryBudget) :
    compTagsAllB (fun g => !isVarSigDdhTagB g) (clampPhase1 (a1g2SendKindInit S b)) = true := by
  change compTagsAllB (fun g => !isVarSigDdhTagB g)
    (.bind (.ret (PqCanonClampIn.clampFixedE (.prod (PB 32) (PB 32)) (.var .zero)))
      (compRename PqCanonClampIn.renClamp1 (a1g2SendKindInit S b))) = true
  dsimp only [compTagsAllB]; rw [compTagsAllB_compRename]
  exact compTagsAllB_mono (fun _ h => by cases h) _ (a1g2SendKindInit_noQ_ops S b).1

private theorem compOkAt_sampleIndexC {w : ℕ} (hw64 : 64 ≤ w)
    {A : AnsPred SdI}
    {Q : ∀ g : SdI.Tag, (SdI.dom g).denote → Prop}
    {W : SiteD pqAtomicOps SdI}
    {sCap : ℕ} (hS : ∀ s x, W.s s x ≤ sCap) {Γ : List SdT} (ρ : Env Γ)
    {N : ℕ} (hN : N ≤ 2 ^ 33) :
    CompOkAt SdI w A Q W
      (.sample (I := SdI) (.index N) .unit) ρ (fun v => v ≤ N) sCap := by
  have h64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hSup : ∀ v ∈ support (SdI.smp.samp (.index N) ()), v ≤ N := fun v hv => by
    have h := (PqAuthRegimePrim.authAtomicSmpEval_ok (w := w) (M := 0) (N0 := N)
      (F := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩) (.index N) () n0N (PqAuthRegimeDomain.WorkP.const 6) 0
      le_rfl rfl ()).2.1 v hv
    change (v : ℕ) ≤ 0 + 0 * 0 + 1 * N at h
    simpa only [Nat.zero_add, Nat.mul_zero, Nat.one_mul] using h
  refine ⟨⟨trivial, fun v hv => lt_of_le_of_lt ((hSup v hv).trans hN)
      (lt_of_lt_of_le (by decide : 2 ^ 33 < 2 ^ 64) h64)⟩,
    fun v hv => hSup v (Computational.Proofs.WordRAM.Compile.GsuppFits.gsupp_coins_subset A _ hv),
    trivial, ?_⟩
  dsimp only [Computational.Proofs.WordRAM.Compile.DynSites.dynX,
    exprWork, Expr.eval]
  have := hS (.index N) (); omega

private theorem compOkAt_bernoulliRatioC {w : ℕ} (hw64 : 64 ≤ w)
    {A : AnsPred SdI}
    {Q : ∀ g : SdI.Tag, (SdI.dom g).denote → Prop}
    {W : SiteD pqAtomicOps SdI}
    {sCap : ℕ} (hS : ∀ s x, W.s s x ≤ sCap) {Δ : List (Ty pqSig)}
    (ρ : Env (Computational.Proofs.SignalPqxdh.AtomicLift.embedCtx Δ))
    (hEnv : EfW w ρ) {a bN : ℕ} (ha : a ≤ 2 ^ 32) (hb : bN ≤ 2 ^ 32) :
    CompOkAt SdI w A Q W
      (mapComp tlAuthSigDdh (liftGdhComp (bernoulliRatioC (Δ := Δ) a bN))) ρ
      (fun _ => True) (3 * sCap) := by
  have h64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  let cmp : AtExpr (.nat :: .nat :: .nat :: Computational.Proofs.SignalPqxdh.AtomicLift.embedCtx Δ) .bool :=
    Expr.lt (.var (.succ (.succ .zero))) (.add (.add (.var (.succ .zero)) (.var .zero)) (.nat 1))
  have hBranch : ∀ (M : ℕ), M ≤ 2 ^ 32 → ∀ (neg : Bool),
      CompOkAt SdI w A Q W
        (Comp.bind (Comp.sample (I := SdI) (.index (a + bN)) .unit)
          (Comp.bind (Comp.sample (I := SdI) (.index M) .unit)
            (Comp.bind (Comp.sample (I := SdI) (.index M) .unit)
              (Comp.ret (if neg then .not cmp else cmp))))) ρ (fun _ => True) (3 * sCap) := fun M hM neg =>
    compOkAt_mono (compOkAt_bind hEnv (compOkAt_sampleIndexC hw64 hS ρ (by omega : a + bN ≤ 2 ^ 33))
      fun x hxF hx => compOkAt_bind (envFitsW_cons hxF hEnv)
        (compOkAt_sampleIndexC hw64 hS _ (by omega : M ≤ 2 ^ 33)) fun y1 hy1F hy1 =>
        compOkAt_bind (envFitsW_cons hy1F (envFitsW_cons hxF hEnv))
          (compOkAt_sampleIndexC hw64 hS _ (by omega : M ≤ 2 ^ 33)) fun y2 _ hy2 => by
          have hy12 : y1 + y2 ≤ M + M := Nat.add_le_add hy1 hy2
          have hf : ∀ k, k ≤ 2 ^ 34 → Fits w k := fun k hk => by unfold Fits; omega
          have hCmp : EwF w
              (Expr.lt (O := pqAtomicOps) (.var (.succ (.succ .zero)))
                (.add (.add (.var (.succ .zero)) (.var .zero)) (.nat 1)))
              (.cons y2 (.cons y1 (.cons x ρ))) :=
            ⟨trivial, ⟨⟨trivial, trivial, hf (y1 + y2) (Nat.le_trans hy12 (by omega : M + M ≤ 2 ^ 34))⟩,
              hf 1 (by omega),
              hf (y1 + y2 + 1) (Nat.le_trans (Nat.add_le_add_right hy12 1) (by omega : M + M + 1 ≤ 2 ^ 34))⟩⟩
          cases neg <;> exact compOkAt_ret (P := fun _ => True) (cap := 0) hCmp trivial (by rfl))
      (fun _ _ => trivial) (by omega)
  unfold bernoulliRatioC
  split_ifs with h1 h2 h3
  · exact compOkAt_ret (cap := 3 * sCap) trivial trivial (Nat.zero_le _)
  · exact compOkAt_ret (cap := 3 * sCap) trivial trivial (Nat.zero_le _)
  · exact hBranch a ha false
  · exact hBranch bN hb true

private theorem compOkAt_sendRoleC {S : Setup} {w N0 : ℕ} (hw64 : 64 ≤ w)
    (hS : SetupFits32 S) (hN : 2 ^ 32 ≤ N0)
    {A : AnsPred SdI}
    {Q : ∀ g : SdI.Tag, (SdI.dom g).denote → Prop}
    {W : SiteD pqAtomicOps SdI}
    {sCap : ℕ} (hSC : ∀ s x, W.s s x ≤ sCap) (uv : Bytes × Bytes)
    (hEnv : EnvFitsW w (@sEnc pqAtomicSig _) (.cons (t := .prod (PB 32) (PB 32)) uv .nil)) :
    CompOkAt SdI w A Q W (sendRoleC S) (.cons uv .nil)
      (fun r => SatR w 0 N0 sendRoleShp r) (5 * sCap) := by
  have h64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hF0 : Fits w 0 := by unfold Fits; omega
  have hSat0 : AbsVal.Sat pqBaseAbs w (embedTy a1gRole2Ty)
      (RShp.toAbsVal 0 0 N0 _ sendRoleShp) (Sum.inr (Sum.inl (0, 0))) := ⟨Nat.zero_le _, Nat.zero_le _⟩
  have hSatP : ∀ (u i : ℕ), u ≤ N0 → i ≤ N0 →
      AbsVal.Sat pqBaseAbs w (embedTy a1gRole2Ty)
        (RShp.toAbsVal 0 0 N0 _ sendRoleShp) (Sum.inr (Sum.inl (u, i))) ∧
      AbsVal.Sat pqBaseAbs w (embedTy a1gRole2Ty)
        (RShp.toAbsVal 0 0 N0 _ sendRoleShp) (Sum.inr (Sum.inr (u, i))) := fun u i hu hi => by
    dsimp only [sendRoleShp, RShp.toAbsVal, AbsVal.Sat, n0N, PqAuthRegimeDomain.NatB.eval]
    simp only [Nat.zero_add, Nat.mul_zero, Nat.one_mul]; exact ⟨⟨hu, hi⟩, ⟨hu, hi⟩⟩
  have hNid : S.N_id ≤ 2 ^ 32 := hS.1
  have hOpk : S.N_send_opk ≤ 2 ^ 32 := hS.2.2.2.2.1
  have hNoOpk : S.N_send_no_opk ≤ 2 ^ 32 := hS.2.2.2.2.2
  unfold sendRoleC sampleRoleSend2C
  split_ifs
  · exact compOkAt_ret (cap := 5 * sCap) ⟨hF0, hF0⟩ hSat0 (Nat.zero_le _)
  · exact compOkAt_ret (cap := 5 * sCap) ⟨hF0, hF0⟩ hSat0 (Nat.zero_le _)
  · exact compOkAt_mono (compOkAt_bind hEnv (compOkAt_sampleIndexC hw64 hSC _ (by omega : S.N_id ≤ 2 ^ 33))
      fun u huF hu => compOkAt_bind (envFitsW_cons huF hEnv)
        (compOkAt_sampleIndexC hw64 hSC _ (by omega : S.N_send_no_opk ≤ 2 ^ 33)) fun i _ hi =>
        compOkAt_ret (cap := 0) ⟨trivial, trivial⟩
          (hSatP u i (hu.trans (hNid.trans hN)) (hi.trans (hNoOpk.trans hN))).2 (by rfl))
      (fun _ h => h) (by omega)
  · exact compOkAt_mono (compOkAt_bind hEnv (compOkAt_sampleIndexC hw64 hSC _ (by omega : S.N_id ≤ 2 ^ 33))
      fun u huF hu => compOkAt_bind (envFitsW_cons huF hEnv)
        (compOkAt_sampleIndexC hw64 hSC _ (by omega : S.N_send_opk ≤ 2 ^ 33)) fun i _ hi =>
        compOkAt_ret (cap := 0) ⟨trivial, trivial⟩
          (hSatP u i (hu.trans (hNid.trans hN)) (hi.trans (hOpk.trans hN))).1 (by rfl))
      (fun _ h => h) (by omega)
  · refine compOkAt_mono (compOkAt_bind hEnv (compOkAt_sampleIndexC hw64 hSC _ (by omega : S.N_id ≤ 2 ^ 33))
      fun u huF hu => compOkAt_bind (envFitsW_cons huF hEnv)
        (compOkAt_bernoulliRatioC hw64 hSC _ (envFitsW_cons huF hEnv) hOpk hNoOpk)
        fun bv hbF _ => compOkAt_ite (we := 0) (wb := sCap + 0) trivial le_rfl
          (fun _ => compOkAt_bind (envFitsW_cons hbF (envFitsW_cons huF hEnv))
            (compOkAt_sampleIndexC hw64 hSC _ (by omega : S.N_send_opk ≤ 2 ^ 33)) fun i _ hi =>
            compOkAt_ret (cap := 0) ⟨trivial, trivial⟩
              (hSatP u i (hu.trans (hNid.trans hN)) (hi.trans (hOpk.trans hN))).1 (by rfl))
          (fun _ => compOkAt_bind (envFitsW_cons hbF (envFitsW_cons huF hEnv))
            (compOkAt_sampleIndexC hw64 hSC _ (by omega : S.N_send_no_opk ≤ 2 ^ 33)) fun i _ hi =>
            compOkAt_ret (cap := 0) ⟨trivial, trivial⟩
              (hSatP u i (hu.trans (hNid.trans hN)) (hi.trans (hNoOpk.trans hN))).2 (by rfl)))
      (fun _ h => h) (by omega)

private abbrev sendTailOut (simS : RShp (embedTy fgSimTy)) :
    RShp (.prod .unit (embedTy gs2Ty)) :=
  ((), ((b32, (b32, (sendRoleShp, (.any, (n0N, n0N))))), simS))

private theorem sendTailC_caps (S : Setup) : compLoopCaps SdI (sendTailC S) = [] := by
  unfold sendTailC sampleSpkPair2C; simp only [bindV]
  split <;> (as_aux_lemma => kernel_rfl)

private theorem sendTailC_dom_cert (S : Setup) :
    checkWp1 (sendTailOut (fgSimShpW n0N)) 5000000 0 0 0
      (evalCompR SdI pqSigDdhHooksDom false []
        (.cons sendRoleShp (.cons (b32, b32) .nil)) (sendTailC S)) = true := by
  unfold sendTailC sampleSpkPair2C; simp only [bindV]
  split <;> (as_aux_lemma => kernel_rfl)

private theorem sendTailC_hon_cert (S : Setup) :
    checkWp1 (sendTailOut (fgSimShpH n0N)) 5000000 0 0 0
      (evalCompR SdI pqSigDdhHooksHonest false []
        (.cons sendRoleShp (.cons (b32, b32) .nil)) (sendTailC S)) = true := by
  unfold sendTailC sampleSpkPair2C; simp only [bindV]
  split <;> (as_aux_lemma => kernel_rfl)

private theorem sendTailC_lits {S : Setup} {N0 : ℕ} (hS : SetupFits32 S)
    (hN : 2 ^ 32 ≤ N0) :
    CompNatLitsOk SdI N0 (PqAuthRegimePrim.AuthAtomicSmpOk N0) (sendTailC S) := by
  have h1 : S.N_id ≤ N0 := hS.1.trans hN
  have h2 : S.N_recv ≤ N0 := hS.2.1.trans hN
  unfold sendTailC sampleSpkPair2C
  split_ifs <;>
    simp only [CompNatLitsOk, PqAuthRegimeExpr.ExprNatLitsOk,
      bindV,
      emptySimE,
      emptyAuthStE,
      liftGdhComp, mapComp, mapExpr,
      Comp.sampleIndexC, Comp.sampleBoolC] <;>
    repeat' first | exact True.intro | constructor | exact h1 | exact h2

private theorem sendAuxRetC_dom_cert :
    checkWp1 ((), fgA1gStShpW n0N) 10000000 0 0 0
      (evalCompR SdI pqSigDdhHooksDom true []
        (.cons ((), (((b32, (b32, (sendRoleShp, (.any, (n0N, n0N))))), fgSimShpW n0N), n0N))
          (.cons (b32, b32) .nil)) sendAuxRetC) = true := by kernel_rfl

private theorem sendAuxRetC_hon_cert :
    checkWp1 ((), fgA1gStShpH n0N) 10000000 0 0 0
      (evalCompR SdI pqSigDdhHooksHonest true []
        (.cons ((), (((b32, (b32, (sendRoleShp, (.any, (n0N, n0N))))), fgSimShpH n0N), n0N))
          (.cons (b32, b32) .nil)) sendAuxRetC) = true := by kernel_rfl

private theorem sendAuxRetC_lits :
    compLitsLeBI SdI rfl (2 ^ 32) sendAuxRetC = true := by kernel_rfl

section SendInitWrap
attribute [local irreducible] sendRoleC sendTailC sendMidRetC sendAuxRetC

private theorem a1g2SendKindInit_gen {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n)
    {H : PqAuthRegimeComp.RIfHooks SdI} {A : AnsPred SdI}
    {Q : ∀ g : SdI.Tag, (SdI.dom g).denote → Prop}
    {W : SiteD pqAtomicOps SdI}
    (hWf : W.f = SdOpX w) (hSC : ∀ s x, W.s s x ≤ 6)
    (hH : PqAuthRegimeComp.RIfHooksSound SdI H w 0 (fgN0 b 0)
      (SdF S b) A Q W (PqAuthRegimePrim.AuthAtomicSmpOk (fgN0 b 0)))
    (simS : RShp (embedTy fgSimTy))
    (stS : RShp a1g2ShadowStTy)
    (hTail : checkWp1 (sendTailOut simS) 5000000 0 0 0
      (evalCompR SdI H false [] (.cons sendRoleShp (.cons (b32, b32) .nil))
        (sendTailC S)) = true)
    (hAux : checkWp1 ((), stS) 10000000 0 0 0
      (evalCompR SdI H true []
        (.cons ((), (((b32, (b32, (sendRoleShp, (.any, (n0N, n0N))))), simS), n0N))
          (.cons (b32, b32) .nil)) sendAuxRetC) = true)
    {uv : Bytes × Bytes} (h1 : uv.1.length ≤ 2 ^ 20) (h2 : uv.2.length ≤ 2 ^ 20) :
    CompOkAt SdI w A Q W (clampPhase1 (a1g2SendKindInit S b)) (.cons uv .nil)
      (fun v => SatR w 0 (fgN0 b 0) stS v.2)
      100000000 := by
  have hc := fgCtx hs (M := 0) (Nat.zero_le _) (Nat.zero_le _)
  have hN := fgN0_ge_2p32 b 0
  have h64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hs.1.1
  refine compOkAt_mono (compOkAt_clampPhase1_pbPair32 (cap := 20000000) hs.1.1 hs.1.2 hWf
    (a1g2SendKindInit S b) uv h1 h2 ?_) (fun _ h => h) (by omega)
  let uv' : Bytes × Bytes := (uv.1.take 32, uv.2.take 32)
  have hU : uv'.1.length ≤ 32 := by rw [List.length_take]; exact Nat.min_le_left _ _
  have hV : uv'.2.length ≤ 32 := by rw [List.length_take]; exact Nat.min_le_left _ _
  have hEnv : EnvFitsW w (@sEnc pqAtomicSig _) (.cons (t := .prod (PB 32) (PB 32)) uv' .nil) :=
    envFitsW_singleton ⟨pb32_valFitsW hs.1.1 (by omega), pb32_valFitsW hs.1.1 (by omega)⟩
  have hUvSat : AbsVal.Sat pqBaseAbs w (.prod (PB 32) (PB 32))
      (RShp.toAbsVal 0 0 (fgN0 b 0) _ (b32, b32)) uv' := ⟨sat_pbDom hU, sat_pbDom hV⟩
  have hMinN : min b.q_total (min S.N_spk_tot S.N_recv) ≤ fgN0 b 0 :=
    (Nat.min_le_right _ _).trans ((Nat.min_le_right _ _).trans (hs.2.2.2.1.2.1.trans hN))
  have hMinF : Fits w (min b.q_total (min S.N_spk_tot S.N_recv)) := by
    unfold Fits; have := hs.2.2.2.1.2.1; omega
  rw [a1g2SendKindInit_eq]
  refine compOkAt_mono (compOkAt_bind hEnv (compOkAt_bind hEnv
    (compOkAt_bind hEnv (compOkAt_sendRoleC hs.1.1 hs.2.2.2.1 hN hSC uv' hEnv)
      fun r hrF hr => compOkAt_of_checkWp1F hWf hc hH hTail (by rw [sendTailC_caps]; trivial)
        trivial (sendTailC_lits hs.2.2.2.1 hN) _ (envFitsW_cons hrF hEnv) ⟨hr, hUvSat, trivial⟩
        (fun _ hy => hy) (by omega : 5000000 + 0 * _ + 0 * _ + 0 * _ ≤ 5000000))
    fun y _ hy => by
      unfold sendMidRetC
      exact compOkAt_ret (cap := 0) ⟨trivial, trivial, hMinF⟩
        ⟨trivial, hy.2, by simp only [Expr.eval]; change _ ≤ 0 + 0 * 0 + 1 * fgN0 b 0; omega⟩
        (by rw [hWf]; rfl))
    fun z hzF hz => PqAuthRegimeArms.compOkAt_of_checkWp1 SdI (cap := 10000000)
      hWf hc hH hAux (by rw [show compLoopCaps SdI sendAuxRetC = [] by kernel_rfl]; trivial) trivial
      (PqAuthRegimeArms.compNatLitsOk_of_leBI SdI rfl hN _ sendAuxRetC_lits) _
      (envFitsW_cons hzF hEnv) ⟨hz, hUvSat, trivial⟩ (fun _ hy => hy.2) (by omega))
    (fun _ h => h) (by omega)

end SendInitWrap

/-! ## §3. `a1g2KindFinish` (`fgExtract2K`) Cert -/

private abbrev patExtract2K : List FgCapPat :=
  [.mOff, .mOff, .mDh, .mDh, .minOnNdh, .o1, .o1, .mSess, .minOnNdh,
   .mOff, .mOff, .mDh, .mSess, .minOnNdh]

private def a1gFinCore (S : Setup) (F : AuthKindFuels) :
    SdComp
      [embedTy gs2Ty] (PB 32) :=
  mapComp tlAuthSigDdh (liftGdhComp (fgExtract2K S F))

private theorem a1gFin_caps (S : Setup) (F : AuthKindFuels) :
    compLoopCaps SdI (a1gFinCore S F) = patExtract2K.map (fgCapPatVal S F) := by
  kernel_rfl

private theorem a1gFin_lits (S : Setup) (F : AuthKindFuels) :
    compLitsLeBI SdI rfl (2 ^ 32) (a1gFinCore S F) = true := by kernel_rfl

private theorem a1gFin_dom (S : Setup) (F : AuthKindFuels) :
    checkWp1Q b32 100000000 300000000 100000 10000000 0
      (evalCompR SdI pqSigDdhHooksDom true (patExtract2K.map fgCapPatTag)
        (.cons ((b32, (b32, (sendRoleShp, (.any, (n0N, n0N))))), fgSimShpW n0N) .nil)
        (a1gFinCore S F)) = true := by kernel_rfl

private theorem a1gFin_noVar_core (S : Setup) (F : AuthKindFuels) :
    compTagsAllB (fun g => !isVarSigDdhTagB g) (a1gFinCore S F) = true := by kernel_rfl

private theorem a1g2KindFinish_eq (S : Setup) (b : QueryBudget) :
    a1g2KindFinish S b =
      .bind (.ret (.fst (.fst .v0)))
        (compRename (fun {_} => wk1)
          (a1gFinCore S (SdF S b))) := rfl

private theorem a1gFin_noVar (S : Setup) (b : QueryBudget) :
    compTagsAllB (fun g => !isVarSigDdhTagB g) (a1g2KindFinish S b) = true := by
  rw [a1g2KindFinish_eq]; dsimp only [compTagsAllB]; rw [compTagsAllB_compRename]
  exact a1gFin_noVar_core S (SdF S b)

section A1gFinWrap
attribute [local irreducible] a1gFinCore

private theorem a1g2KindFinish_dom {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k ≤ 2 * b.q_total + 1)
    {s : a1g2ShadowStTy.denote} (bv : Bool)
    (hSt : SatR w 0 (fgN0 b k) (fgA1gStShpW n0N) s) :
    SdDomOk w
      (a1g2KindFinish S b) (.cons s (.cons bv .nil)) (fun o => o.length ≤ 32)
      (1000000000 + 500000000 * (authKindCounts b 0 * (authKindCounts b 0 + 1)) +
        50000000 * authKindCounts b 1) := by
  let F := SdF S b
  have hc := fgCtx hs (M := 0) (Nat.zero_le _) (by omega : k ≤ 2 * b.q_total + 2)
  have hN := fgN0_ge_2p32 b k
  have hStF := sat_a1gStW_to_fits hc hSt
  have hEnv : EfW w (.cons s (.cons (t := .bool) bv .nil)) :=
    envFitsW_cons hStF (envFitsW_cons (a := .bool) (x := bv) trivial trivial)
  have hCore := certSD_dom1Q (c := a1gFinCore S F) hc (a1gFin_dom S F)
    (fgCapsOk_of_patEq S b (a1gFin_caps S F)) (fgTagsSmall_of_pat patExtract2K) (a1gFin_lits S F)
    hN _ (envFitsW_singleton hStF.1.1) (absEnvSat_singleton hSt.1.1) (fun _ ho => ho.1)
    (cap := 100000000 + 300000000 * F.K_on + 100000 * (F.K_on * F.K_on) + 10000000 * F.K_ro)
    (by dsimp only [F]; clear * -; omega)
  have hKon : F.K_on = authKindCounts b 0 := AuthKindFuels.K_on_eq_M_on S b
  have hKro : F.K_ro ≤ authKindCounts b 1 + authKindCounts b 0 := AuthKindFuels.K_ro_le_sum S b
  have hm : authKindCounts b 0 * (authKindCounts b 0 + 1) =
      authKindCounts b 0 * authKindCounts b 0 + authKindCounts b 0 := by rw [Nat.mul_add, Nat.mul_one]
  rw [a1g2KindFinish_eq]
  refine compOkAt_mono (compOkAt_bind hEnv
    (compOkAt_ret (cap := 0) (P := fun v => v = s.1.1) trivial rfl (by rfl))
    fun v _ hv => by
      subst hv
      exact compOkAt_compRename_eq
        wk1 rfl hCore)
    (fun _ h => h) (by rw [hKon] at *; omega)

end A1gFinWrap

/-! ## §4. Fuels & Challenge-Oracle Query Caps (`a1g2SendKindProgH`) -/

private theorem au_gdhSend_fuels_okT (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    let R := authM5GdhSendRedOf S b hs.1.1 n (canonAuthHeadlineFuels S b n)
    R.tStep ≤ pqCanonTUnif S b (authNIO n) ∧
    R.tInit + b.q_total * R.tStep + R.tFin ≤ pqCanonTUnif S b (authNIO n) ∧
    RAMKindBudget R w n 2 (authKindCounts b)
      (pqCanonTSplit S b (b.q_ro + b.q_roRoot) (authNIO n)) := by
  have hw0 : 0 < w := pos64 hs.1.1
  have hI := a1g2SendKindInit_cost_le_kindInit S b
  have hSp := (canonAuthSplitOK S b).gdh
  have hFl := stepCostBudgetRAM_floor S b
  have hHdl0 := a1g2H_handleCost_le_RAM S b
  have hTot0 : (a1g2SendKindProgH S b).totalCost b.q_total ≤
      stepCostBudgetRAM S b := by
    have hG := a1g2H_totalCost_le_RAM S b
    dsimp only [CostedReduction.totalCost, a1g2SendKindProgH, a1g2KindProgH] at hG ⊢; omega
  have hFix0 : (a1g2SendKindProgH S b).init.cost + (a1g2SendKindProgH S b).finish.cost ≤
      (canonAuthSplitNums S b).gdh.cFix := by
    have hF := hSp.fix_le
    dsimp only [a1g2SendKindProgH, a1g2KindProgH] at hF ⊢; omega
  have hT := a1g2SendH_inRange S b
  have hTc := redQueriesIn_clampIn1 _ _ hT
  have hi0 := cost_clampPhase1_le (a1g2SendKindProgH S b).init
  have hct : PqCanonClampIn.clampTypeCost (.prod (PB 32) (PB 32)) ≤ 10000 := by decide
  have hi := canonAuKiTruncC_cost_le _ hTc.init
  have hh := canonAuKiTruncC_cost_le _ hT.handle
  have hf := canonAuKiTruncC_cost_le _ hT.finish
  have hm := Nat.mul_le_mul_left b.q_total hh
  rw [Nat.mul_left_comm] at hm
  have hs0 : (a1g2SendKindProgH S b).init.cost + b.q_total * (a1g2SendKindProgH S b).handle.cost +
      (a1g2SendKindProgH S b).finish.cost ≤ (a1g2SendKindProgH S b).totalCost b.q_total := by
    have hle_m : b.q_total * (a1g2SendKindProgH S b).handle.cost ≤
        b.q_total * max pqAuthSigAndDdhIface.uCost
          ((a1g2SendKindProgH S b).handle.cost + (authCodec S).codecCost) :=
      Nat.mul_le_mul_left _ (le_trans (Nat.le_add_right _ _) (le_max_right _ _))
    unfold CostedReduction.totalCost; omega
  have hHdl : 35 * (canonAuTGdhSendR S b w hw0).handle.cost ≤
      12000 * stepCostBudgetRAM S b := by
    dsimp only [canonAuTGdhSendR, reSampR, canonAuTruncR, CanonComp.mapQueryRed, clampIn1]
    rw [cost_reSampC]
    exact le_trans (Nat.mul_le_mul_left 35 (le_trans hh (Nat.mul_le_mul_left 310 hHdl0))) (by omega)
  have hTot : 35 * ((canonAuTGdhSendR S b w hw0).init.cost +
      b.q_total * (canonAuTGdhSendR S b w hw0).handle.cost +
      (canonAuTGdhSendR S b w hw0).finish.cost) ≤
      12000 * stepCostBudgetRAM S b := by
    dsimp only [canonAuTGdhSendR, reSampR, canonAuTruncR, CanonComp.mapQueryRed, clampIn1]
    rw [cost_reSampC, cost_reSampC, cost_reSampC]
    dsimp only [canonAuTruncC] at hi hh hf hm; omega
  have hFix : 35 * ((canonAuTGdhSendR S b w hw0).init.cost +
      (canonAuTGdhSendR S b w hw0).finish.cost) ≤
      10850 * (canonAuthSplitNums S b).gdh.cFix + 200000000 := by
    dsimp only [canonAuTGdhSendR, reSampR, canonAuTruncR, CanonComp.mapQueryRed, clampIn1]
    rw [cost_reSampC, cost_reSampC]
    dsimp only [canonAuTruncC] at hi hf; omega
  obtain ⟨hc0, hc1⟩ := authKindCounts_le_q_total b
  dsimp only [authM5GdhSendRedOf, canonAuTGdhSendNatRCG, canonAuthHeadlineFuels, canonAuthNatFuels]
  exact natRC_all_fuels_ok_offOn S b hs.1.1 (le_trans (by unfold authWireMin; decide) hs.2.1)
    (authNIO_ge_n n) (authKindCounts b) rfl rfl hc0 hc1
    (by decide) (by decide) (by decide) (by decide)
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide)) _)
    (canonAuthSplitNums S b).gdh hHdl hTot hFix hSp.split_le

private theorem a1g2SendKindInit_support_shape (S : Setup) (b : QueryBudget) (uv : Bytes × Bytes)
    {p : Unit × a1g2ShadowStTy.denote}
    (hp : p ∈ support ((a1g2SendKindInit S b).eval (.cons uv .nil))) :
    2 * p.2.1.2 ≤ 2 * min S.N_spk_tot S.N_recv ∧
    p.2.1.1.2.2.1.length = 0 ∧ p.2.2.1.length = 0 ∧
    p.2.1.1.2.2.2.1.length = 0 ∧ p.2.2.2.2.2.1.length = 0 := by
  unfold a1g2SendKindInit at hp
  simp only [Comp.eval, mem_support_bind_iff, mem_support_pure_iff] at hp
  rcases hp with ⟨r1, hr1, rfl⟩
  unfold a1g2SendInitDsl bindV at hr1
  dsimp only [mapComp] at hr1
  simp only [Comp.eval, mem_support_bind_iff, mem_support_pure_iff] at hr1
  rcases hr1 with ⟨g0, hg0, rfl⟩
  unfold fgInitSend2Dsl bindV at hg0
  dsimp only [liftGdhComp, mapComp] at hg0
  simp only [Comp.eval, mem_support_bind_iff, mem_support_pure_iff] at hg0
  rcases hg0 with ⟨role, _, spk, _, secb, _, rfl⟩
  exact ⟨Nat.mul_le_mul_left 2 (Nat.min_le_right _ _), rfl, rfl, rfl, rfl⟩

private theorem a1g2SendKindProgH_primBounded (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (U V : Bytes) :
    ((a1g2SendKindProgH S b).eval (fun _ => A.1.run) (U, V)).IsQueryBoundP
      (fun q => isPrimQuery q = true) (gdhPrimQueryBudget S b) := by
  refine ((CostedReduction.queryBound_eval₂ (a1g2SendKindProgH S b)
    (fun q => isPrimQuery q = true) authChalIfacePrimQueryWeight samplerZeroQueryWeight
    pqAuthSigAndDdhIface_primW_hw pqAuthSigAndDdhIface_fwdU_primBound
    (fun t => isAuthSessionQ t = true) (kL := 32)
    (kH := 16 * (5 * S.N_dh + S.N_sess_tot + 12)) (by omega)
    (fun t s _ => (Comp.queryBound_eval _ _ _ pqAuthSigAndDdhIface_primW_hw
      pqAuthSigAndDdhIface_fwdU_primBound _ _).mono
        ((a1g2KindHandleH_primQueries_le S b).trans (by omega)))
    (fun t s ht => by
      change ((a1g2KindHandleH S b).eval (SdQEnv s t)).IsQueryBoundP
        (fun q => isPrimQuery q = true) 32
      rw [a1g2KindHandleH_eval_NS S b s t (by simpa using ht)]
      exact (Comp.queryBound_eval _ _ _ pqAuthSigAndDdhIface_primW_hw
        pqAuthSigAndDdhIface_fwdU_primBound _ _).mono (a1g2KindHandleNS_primQueries_le S b))
    (fun _ => A.1.run) b.q_total (min b.q_on S.N_sess_tot)
    (authAdv_gameBound S b A) (fun _ => authAdv_sessionBound_on S b A) (U, V)).mono ?_).mono
      (le_of_eq (a1g_split_prim_eq_gdhPrimQueryBudget S b))
  dsimp only [a1g2SendKindProgH]; rw [a1g2SendKindInit_prim_eq]
  have hFin := a1g2KindFinish_prim_le S b
  exact split_arith_kind b.q_total (min b.q_total (min b.q_on S.N_sess_tot)) _ _
    (min_le_left _ _) (by omega) (by omega)

/-! ## §5. `SigGdhCoreInst` Assembly & Closed `authM5GdhSendCert_closed` -/

section GdhSendCoreIrred
attribute [local irreducible] a1g2SendKindInit a1g2KindHandleH a1g2KindFinish
  CanonComp.mapQueryComp reSampC clampPhase1

private theorem gdhSendClosedPkg (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    AuthGdhReach2.SigGdhClosedPkg S b w n hs (a1g2SendKindProgH S b)
      (gdhWire (authGame S)).cIn (gdhWire (authGame S)).cOut GdhInHonest
      (canonAuTGdhSendNatRCG S b hs.1.1 n (canonAuthHeadlineFuels S b n))
      (canonAuthSplitNums S b).gdh gdhChalPreds
      ![authGdhQueryBudget S b, 2 * min S.N_spk_tot S.N_recv, gdhPrimQueryBudget S b] :=
  mkGdhClosed hs (a1g2SendKindProgH S b)
    (canonAuTGdhSendNatRCG S b hs.1.1 n (canonAuthHeadlineFuels S b n))
    (canonAuthSplitNums S b).gdh 0 (fgA1gStShpW n0N) (fgA1gStShpH n0N)
    ⟨a1gSt_sameNats, a1g2SendH_pqAuthMFOpB S b, a1g2SendH_inRange S b,
      ⟨compReq_reSamp_canonAuTrunc_le hs.1.1 _ (authPhaseB_clampPhase1 (a1g2SendH_init_pb S b)) (compNB_clampPhase1 (a1g2SendH_init_nb S b)) (by decide),
       compReq_reSamp_canonAuTrunc_le hs.1.1 _ (a1g2H_handle_pb S b) (a1g2H_handle_nb S b) (by decide),
       compReq_reSamp_canonAuTrunc_le hs.1.1 _ (a1g2H_finish_pb S b) (a1g2H_finish_nb S b) (by decide)⟩,
      by have hI := a1g2SendKindInit_cost_le_kindInit S b; have hF := (canonAuthSplitOK S b).gdh.fix_le
         dsimp only [a1g2SendKindProgH, a1g2KindProgH] at hF ⊢; omega,
      (canonAuthSplitOK S b).gdh.split_le,
      fun k _ hk hR => sat_a1gStW_to_fits (fgCtx hs (M := 0) (Nat.zero_le _) (by omega)) hR,
      fun _ _ t hk hlen hR => a1g2KindHandleH_dom hs hk t hlen hR,
      a1g2KindHandleH_gdh58 S b, (a1g2KindProgH_splitCert S b).on_le, (a1g2KindProgH_splitCert S b).off_le,
      queries_zero_of_noQ _ (a1g2SendKindInit_noQ_ops S b).1, a1g2SendInit_noVar S b, a1gFin_noVar S b,
      fun _ _ t hk hlen hR => a1g2KindHandleH_short hs hk t hlen hR,
      fun s t hk1 => a1g2KindHandleH_kind1_short s t hk1,
      fun s t hQ => a1g_handle_guardedQ (pos64 hs.1.1) s t hQ,
      fun _ huv => (a1g2SendKindInit_gen hs rfl (fun _ _ => le_rfl) pqSigDdhHooksHonest_sound
        (fgSimShpH n0N) (fgA1gStShpH n0N) (sendTailC_hon_cert S) sendAuxRetC_hon_cert
        (huv.1.trans (by decide)) (huv.2.trans (by decide))).2.1,
      fun _ _ t hk hlen hSt => a1g2KindHandleH_hon hs hk t hlen hSt⟩
    rfl
    (fun _ h1 h2 => a1g2SendKindInit_gen hs rfl (fun _ _ => le_rfl)
      (pqSigDdhHooksDom_sound_plus hs.1.2 (Nat.zero_le _)) (fgSimShpW n0N) (fgA1gStShpW n0N)
      (sendTailC_dom_cert S) sendAuxRetC_dom_cert h1 h2)
    (fun _ _ bv hk hR => a1g2KindFinish_dom hs hk bv hR)
    (a1g2KindProgH_splitCert_cOn S b) (a1g2KindProgH_splitCert_cOff S b)
    (by have hG := a1g2H_totalCost_le_RAM S b
        unfold CostedReduction.totalCost at hG; dsimp only [a1g2KindProgH, a1g2SendKindProgH] at hG ⊢; omega)
    (by have h1 := (canonAuthSplitOK S b).gdh.fix_le; have h2 := (canonAuthSplitOK S b).gdh.split_le
        dsimp only [a1g2KindProgH, a1g2SendKindProgH] at h1 ⊢; omega)
    (fun A uv' => a1g2KindHandleH_of_init_ddhBounded S b (a1g2SendKindInit S b) (a1g2SendKindInit_ddh_eq S b)
      (fun uv _ hp => (a1g2SendKindInit_support_shape S b uv hp).2) A uv'.1 uv'.2)
    (fun A uv' => a1g2KindHandleH_of_init_sigBounded S b (a1g2SendKindInit S b) (a1g2SendKindInit_sig_eq S b)
      (fun uv _ hp => (a1g2SendKindInit_support_shape S b uv hp).1) A uv'.1 uv'.2)
    (fun A uv' => a1g2SendKindProgH_primBounded S b A uv'.1 uv'.2)

/-- **Closed Audit-M5 Arm 3 (`gdhSend`)**: `a1g2SendKindProg` Word-RAM certificate
(`0` open hypotheses). -/
def authM5GdhSendCert_closed (S : Setup) : AuthM5GdhSendCert S where
  red := authM5GdhSendRed S
  tight b w n hs := by
    rw [authM5GdhSendRed_of_ge64 S b hs.1.1 n]
    exact TightCert1.of_raw (D_tight := 2 ^ 30) (nfbN₀ := 48) (K_pc := 23)
      (auth_gdhSend_rawStats hs (canonAuthHeadlineFuels S b n)) natFieldBits_two_pow_22_le
  res b w n hs := by
    obtain ⟨h1, h2, h3⟩ := au_gdhSend_fuels_okT S b hs
    have pkg := gdhSendClosedPkg S b hs
    rw [authM5GdhSendRed_of_ge64 S b hs.1.1 n]
    exact authM5_res1_of_raw (auth_gdhSend_rawStats hs (canonAuthHeadlineFuels S b n))
      ⟨h1, h2, h3, pkg.hHalts, pkg.hHon, pkg.hQC⟩
  adv_eq b w n hs A hFit P hP hSpqr := by
    have pkg := gdhSendClosedPkg S b hs
    have hBnd := pqxdhAuth1KeyKind_gdhSend_bounded S b A
    rw [authM5GdhSendRed_of_ge64 S b hs.1.1 n]
    exact authM5_gdh_adv_eq hs.1 (a1g2SendKindProg S b) (a1g2SendKindProgH S b)
      (a1g2SendH_inRange S b) hP hSpqr (fun U V hUV => (pkg.hKD A hFit (U, V) hUV).1)
      (fun U V hUV => (pkg.hKD A hFit (U, V) hUV).2)
      (fun U V hUV => a1g2SendKindProgH_elim S b P hP (fun _ => A.1.run) (U, V) hUV)
      (a1g2SendKindProgH_primBounded S b A) hBnd.1 hBnd.2.1

end GdhSendCoreIrred

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5GdhSendCert

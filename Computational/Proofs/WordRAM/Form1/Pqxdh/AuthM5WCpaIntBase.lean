/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaH -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntH -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFTightLink -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFTightReloc -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt -- proof-setup: allow-public-import
import ProofLib.Solvers
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaHCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntHCost
import Computational.Proofs.WordRAM.Compile.PqMFAuthM5CpaStats
import Computational.Proofs.WordRAM.Compile.PqMFAuthM5IntStats
import Computational.Proofs.WordRAM.Compile.PqMFTightAuth
import Computational.Proofs.WordRAM.Compile.PqMFTightAuthCodec
import Computational.Proofs.WordRAM.Compile.PqMFTightNoQHM
import Computational.Proofs.WordRAM.Compile.PqMFTightRawAuth
import Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscRen
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc
import Computational.Proofs.WordRAM.Form1.Pqxdh.Desc
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline

/-!
# Canonical Audit-M5 Word-RAM Transducers, Split Costs, RawStats, `TightCert`, `RedGenOKHT`, & Fuels for `Auth.cpa` & `Auth.int` (`AuthM5WCpaIntBase`)

Untrusted proof module (`Computational/Proofs/WordRAM/Form1/Pqxdh/`):
1. Canonicalized resampled reductions `canonAuIntM5R` and `canonAuCpaM5R2`;
2. `SplitCost{1,2}Cert` and `ArmSplitNums` (`authM5IntSplitNums`, `authM5CpaSplitNums`);
3. Concrete `natRC` / `natRC2` codecs and transducers `authM5IntTrans` / `authM5CpaTrans`;
4. Exact `RawStats{1,2}` (`N₀ = 2 ^ 22`) and `TightCert{1,2} (2 ^ 30)`;
5. Per-phase `(compLen, compReq)`, `RedGenOK{1,2}HT`, `hp ≤ pqCanonHm`, static fuels, & `costAtS`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaIntBase

open OracleSpec
open _root_.MainSecurity (BitCodec Fits OracleRAMTransducer RAMKindBudget RAMKindBudget2
  RAMMacros RAMTwoStageTotalTime TwoStageRAMTransducer wordsFor)
open _root_.ReductionDsl (Comp CostedReduction Expr Iface PB TwoStageCostedReduction Ty bits
  pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery QueryBudget Setup authMaxAdLen authMaxMsgLen authMaxWireLen)
open _root_.SignalPqxdh.Costed (AuthPTag FirstMsgPTag PTag authCodec pqAuthPrimIface pqPrfHmacIface)
open _root_.SignalPqxdh.Security (authKindCounts authQueryKind stepCostBudgetRAM
  stepCostBudgetSplitRAM)
open _root_.SignalPqxdh.Security.RAM (authWireMin)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  authRespAtomicTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCost
  (ofBudget_M_dh_le_M_on ofBudget_bits_K_cap_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaH
  (aeadCpaM5_1KeyKindProgH cpaM5KindHandlePostHC cpaM5KindHandlePreHC cpaM5WrapInlH
   m5CpaShadowStHTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaHCost
  (aeadCpaM5_1KeyKindProgH_size_le aeadCpaM5_1KeyKindProgH_totalCost_le_stepCostBudget
   cpaM5KindChDoneHC_cost_le cpaM5KindFinishHC_cost_le cpaM5KindHandlePostHC_cost_le
   cpaM5KindHandlePreHC_cost_le cpaM5KindInitHC_cost_le cpaM5KindResumeHC_cost_le
   cpaM5RoArmHC_cost_le cpaM5RoRootArmHC_cost_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntH
  (prfHmacM5HandleHC prfHmacM5_1KeyKindProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntHCost
  (m5IntRoArmHC_cost_le m5IntRoRootArmHC_cost_le prfHmacM5FinishHC_cost_le
   prfHmacM5HandleHC_cost_le prfHmacM5InitHC_cost_le prfHmacM5_1KeyKindProgH_size_le
   prfHmacM5_1KeyKindProgH_totalCost_le_stepCostBudget)
open Computational.Proofs.WordRAM.Compile.CompCompile (compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompileRed (RedCode)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5CpaStats (auPTagCpa45B cpaM5H_chDone_nb
  cpaM5H_chDone_pb cpaM5H_cpa45 cpaM5H_finish_nb cpaM5H_finish_pb cpaM5H_handlePost_nb
  cpaM5H_handlePost_pb cpaM5H_handlePre_nb cpaM5H_handlePre_pb cpaM5H_inRange cpaM5H_init_nb
  cpaM5H_init_pb cpaM5H_pqAuthMFOpB cpaM5H_resume_nb cpaM5H_resume_pb)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5IntStats (intM5H_exact intM5H_finish_nb
  intM5H_finish_pb intM5H_handle_nb intM5H_handle_pb intM5H_init_nb intM5H_init_pb
  intM5H_pqAuthMFOpB)
open Computational.Proofs.WordRAM.Compile.PqMFTightAuth (authPhaseB canonAuthPrimC_stats
  canonPrfHmacC_stats compNodes_reSampC of_authPhaseB pqAuthTightCompLen pqAuthTightCompLen_reSampC)
open Computational.Proofs.WordRAM.Compile.PqMFTightAuthCodec (auth_cpa_prePC_small22
  auth_handlePC_small22 compLen_asmExtCodeC_le compReq_asmExtCodeC_le_7_nodes natCdPC_small22
  natFin2PC_small22 natFinishPC_small22 natInitPC_small22 natResPC_small22
  wordsFor_fb_hb2M_le_two_pow_192)
open Computational.Proofs.WordRAM.Compile.PqMFTightLink (TightCert1 TightCert2)
open Computational.Proofs.WordRAM.Compile.PqMFTightNoQHM (noQHM_authRSer noQHM_boolSer
  noQHM_natCdPC noQHM_natFin2PC noQHM_natFinishPC noQHM_natHandlePC noQHM_natInitPC
  noQHM_natPrePC noQHM_natResPC noQHM_pbTripleSer noQHM_pqAuthPrimQuerySer
  noQHM_pqPrfHmacQuerySer noQHM_unitSer)
open Computational.Proofs.WordRAM.Compile.PqMFTightRawAuth (generic_auth_raw1 generic_auth_raw2)
open Computational.Proofs.WordRAM.Compile.PqMFTightReloc (RawStats1 RawStats2)
open Computational.Proofs.WordRAM.Compile.PqMFNodesKeyInd (compNB compNodes_le_of_nb)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn cost_reSampC reSampC reSampI reSampR
  reSampR2)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS costAtS_le_cost)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels withKindFuels2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (ansBridgeReSamp canonAuthPTag
  canonAuthPTagQuery canonAuthPrimC canonAuthPrimR2 canonPrfHmacC canonPrfHmacR pqAuthPrimWireSecW
  pqPrfHmacWireSecW querySerReSamp tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc (pureEval?_canonAuthPTagQuery)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Desc (compQueries natFieldBits_two_pow_22_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (ArmSplitNums arm1_cost_triples
  arm2_cost_triples auPTagHmExactB authNIO_ge_n canonAuHmC_costAtS_le canonAuHmC_cost_le
  canonAuPrimC_cost_le costAtS_reSampC cost_canonAuthPTagQuery_au handle1_cost_le_of_totalCost
  handle2_cost_le_of_totalCost mapQueryComp_costAtS_le_mul natRC2_all_fuels_ok natRC_all_fuels_ok
  pqCanonKindList stepCostBudgetRAM_floor totalCost1_sum_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (armSplitNumsOf1 armSplitNumsOf2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (pqCanonTSplit pqCanonTUnif)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap fits_of_le_two_pow_24)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts (SplitCost1Cert SplitCost2Cert
  authCore_splitBudget_poly_le dispatchAuthQ_v1_costAtS_kind1_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (RedGenOK1HT RedGenOK2HT
  canon1_hp_le_hm canon2_hp_le_hm canonAuthPrim_pqAuthEMFG_redGenOK2HT
  canonPrfHmac_pqAuthEMFG_redGenOK1HT pqCanon1Hp pqCanon2Hp pqCanonHm)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthPrimCapG auPTagCapG_le
  auPrfHmacCapG auPrfHmacCapG_le nativeAnsAG pqECNatAuthPrimG pqECNatPrfHmacG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (UnboundedAuthSide authNIO)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge pqPrfHmacAnsBridge)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (boolLay_phaseDesLen boolSer_len
  fin2Pair_optPb_phaseDesLen layW_authQ layW_bool layW_fin2Pair layW_optPb layW_unit natRC natRC2
  optPbLay_phaseDesLen pbTripleSer_root_len sp_boolSer sp_pbTripleSer sp_unitSer
  unitLay_phaseDesLen unitSer_len)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (authQLay authRSer boolLay boolSer
  fin2PairLay optPbLay pbTripleSer unitLay unitSer)
open Computational.Proofs.WordRAM.Native.PqQuerySer (pqAuthPrimQuerySer pqPrfHmacQuerySer)

/-! ## §1. Canonical Resampled Reductions `canonAuIntM5R` & `canonAuCpaM5R2` -/

/-- Canonicalized resampled Audit-M5 `Auth.int` reduction (`prfHmacM5_1KeyKindProgH`). -/
@[expose] def canonAuIntM5R (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) :
    CostedReduction pqAtomicOps (reSampI pqPrfHmacIface (pqBaseSampFn w hw0))
      (_root_.SignalPqxdh.authSpec S) (authCodec S) .unit .unit .bool .bool :=
  reSampR (pqBaseSampFn w hw0) (canonPrfHmacR tightWidths (prfHmacM5_1KeyKindProgH S b))

/-- Canonicalized resampled Audit-M5 `Auth.cpa` 2-stage reduction (`aeadCpaM5_1KeyKindProgH`). -/
@[expose] def canonAuCpaM5R2 (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) :
    TwoStageCostedReduction pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w hw0))
      (_root_.SignalPqxdh.authSpec S) (authCodec S) .unit .unit .bool
      (.prod (PB authMaxAdLen) (.prod (PB authMaxMsgLen) (PB authMaxMsgLen)))
      (.opt (PB authMaxWireLen)) .bool :=
  reSampR2 (pqBaseSampFn w hw0) (canonAuthPrimR2 tightWidths (aeadCpaM5_1KeyKindProgH S b))

/-! ## §2. Split-Cost Certificates (`SplitCost{1,2}Cert`) -/

private theorem cpaM5WrapInlH_cost_le {arg : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {c : Comp pqAtomicOps pqAuthPrimIface (arg :: m5CpaShadowStHTy :: Γ)
      (.prod authRespAtomicTy m5CpaShadowStHTy)} {M : ℕ} (h : c.cost ≤ M) :
    (cpaM5WrapInlH c).cost ≤ M + 4 := by
  simp only [cpaM5WrapInlH, Comp.cost, Expr.cost, Expr.v0]; bound_solve

/-- Nominal `(cFix, cOn, cOff)` triple for Audit-M5 `Auth.int`. -/
@[expose] def authM5IntSplitNums (S : Setup) (b : QueryBudget) : ArmSplitNums :=
  let F := AuthKindFuels.ofBudget S b
  { cFix := (815 + 9 * Nat.log 2 S.N_sess_tot) +
      (210 + 37500 * F.M_on + 149243 * F.M_on ^ 2)
    cOn := 625500 + 155100 * F.K_on + 42450 * min F.K_on S.N_dh + 945 * F.K_ro +
      (8500 * bits F.K_cap + 2100)
    cOff := 4420 * bits F.K_cap + 1750 }

/-- Nominal `(cFix, cOn, cOff)` triple for Audit-M5 `Auth.cpa`. -/
@[expose] def authM5CpaSplitNums (S : Setup) (b : QueryBudget) : ArmSplitNums :=
  let F := AuthKindFuels.ofBudget S b
  { cFix := (820 + 2 * Nat.log 2 S.N_sess_tot) + 25010 + 43000 +
      (310 + 630 * F.M_dh + 1632 * F.M_dh ^ 2 + 150 * F.M_on + 14267 * F.M_on ^ 2)
    cOn := 178050 + 5400 * F.K_on + 42500 * min F.K_on S.N_dh + 825 * F.K_ro +
      (8500 * bits F.K_cap + 2100)
    cOff := 4420 * bits F.K_cap + 1750 }

/-- Concrete `SplitCost1Cert` for `prfHmacM5_1KeyKindProgH` (`Auth.int`, Audit M5). -/
def prfHmacM5_1KeyKindProgH_splitCert (S : Setup) (b : QueryBudget) :
    SplitCost1Cert (prfHmacM5_1KeyKindProgH S b) authQueryKind (authKindCounts b)
      (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) :=
  let F := AuthKindFuels.ofBudget S b
  { cFix := (authM5IntSplitNums S b).cFix
    cOn := (authM5IntSplitNums S b).cOn
    cOff := (authM5IntSplitNums S b).cOff
    fix_le := by
      have hI := prfHmacM5InitHC_cost_le S b
      have hF := prfHmacM5FinishHC_cost_le F
      rw [AuthKindFuels.K_on_eq_M_on S b] at hF
      dsimp only [prfHmacM5_1KeyKindProgH, authM5IntSplitNums, F] at hI hF ⊢; bound_solve
    on_le := fun _ _ _ => (costAtS_le_cost _ _).trans (prfHmacM5HandleHC_cost_le S F)
    off_le := fun st t ht => by
      dsimp only [prfHmacM5_1KeyKindProgH, prfHmacM5HandleHC, authM5IntSplitNums, F]
      refine (dispatchAuthQ_v1_costAtS_kind1_le _ _ _ _ _ _ _ _ _ _ _ _ st t
        (B₁ := 4420 * bits (AuthKindFuels.ofBudget S b).K_cap + 1590) ht
        (m5IntRoArmHC_cost_le S (AuthKindFuels.ofBudget S b))
        (m5IntRoRootArmHC_cost_le S (AuthKindFuels.ofBudget S b))).trans (by bound_solve)
    split_le := by
      dsimp only [authM5IntSplitNums]
      refine authCore_splitBudget_poly_le S b
        (cOnRest := 625500 + 165727 * F.M_on + 32768 * F.M_dh + 945 * F.M_off) ?_ ?_
      · have hKon := AuthKindFuels.K_on_eq_M_on S b
        have hKdh := AuthKindFuels.min_K_on_N_dh S b
        have hMdhOn := ofBudget_M_dh_le_M_on S b
        have hKro := AuthKindFuels.K_ro_le_sum S b
        dsimp only [F] at hKon hKdh hMdhOn hKro ⊢; rw [hKdh, hKon]; bound_solve
      · have hLog : 9 * Nat.log 2 S.N_sess_tot ≤
            2 ^ 10 * (F.M_on + F.M_off + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) := by
          nlinarith
        nlinarith }

/-- Concrete `SplitCost2Cert` for `aeadCpaM5_1KeyKindProgH` (`Auth.cpa`, Audit M5). -/
def aeadCpaM5_1KeyKindProgH_splitCert (S : Setup) (b : QueryBudget) :
    SplitCost2Cert (aeadCpaM5_1KeyKindProgH S b) authQueryKind (authKindCounts b)
      (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) :=
  let F := AuthKindFuels.ofBudget S b
  { cFix := (authM5CpaSplitNums S b).cFix
    cOn := (authM5CpaSplitNums S b).cOn
    cOff := (authM5CpaSplitNums S b).cOff
    fix_le := by
      have hI := cpaM5KindInitHC_cost_le S b; have hD := cpaM5KindChDoneHC_cost_le
      have hR := cpaM5KindResumeHC_cost_le S; have hF := cpaM5KindFinishHC_cost_le S F
      rw [AuthKindFuels.min_K_on_N_dh S b, AuthKindFuels.K_on_eq_M_on S b] at hF
      dsimp only [aeadCpaM5_1KeyKindProgH, authM5CpaSplitNums, F] at hI hD hR hF ⊢; bound_solve
    pre_on_le := fun _ _ _ => (costAtS_le_cost _ _).trans (cpaM5KindHandlePreHC_cost_le S F)
    post_on_le := fun _ _ _ => (costAtS_le_cost _ _).trans (cpaM5KindHandlePostHC_cost_le S F)
    pre_off_le := fun st t ht => by
      dsimp only [aeadCpaM5_1KeyKindProgH, cpaM5KindHandlePreHC, authM5CpaSplitNums, F]
      refine (dispatchAuthQ_v1_costAtS_kind1_le _ _ _ _ _ _ _ _ _ _ _ _ st t
        (B₁ := 4420 * bits (AuthKindFuels.ofBudget S b).K_cap + 1620) ht
        ((cpaM5WrapInlH_cost_le (cpaM5RoArmHC_cost_le _)).trans (by bound_solve))
        ((cpaM5WrapInlH_cost_le (cpaM5RoRootArmHC_cost_le _)).trans (by bound_solve))).trans
        (by bound_solve)
    post_off_le := fun st t ht => by
      dsimp only [aeadCpaM5_1KeyKindProgH, cpaM5KindHandlePostHC, authM5CpaSplitNums, F]
      refine (dispatchAuthQ_v1_costAtS_kind1_le _ _ _ _ _ _ _ _ _ _ _ _ st t
        (B₁ := 4420 * bits (AuthKindFuels.ofBudget S b).K_cap + 1620) ht
        ((cpaM5RoArmHC_cost_le _).trans (by bound_solve))
        ((cpaM5RoRootArmHC_cost_le _).trans (by bound_solve))).trans (by bound_solve)
    split_le := by
      dsimp only [authM5CpaSplitNums]
      refine authCore_splitBudget_poly_le S b
        (cOnRest := 178050 + 15957 * F.M_on + 32768 * F.M_dh + 825 * F.M_off) ?_ ?_
      · have hKon := AuthKindFuels.K_on_eq_M_on S b
        have hKdh := AuthKindFuels.min_K_on_N_dh S b
        have hMdhOn := ofBudget_M_dh_le_M_on S b
        have hKro := AuthKindFuels.K_ro_le_sum S b
        dsimp only [F] at hKon hKdh hMdhOn hKro ⊢; rw [hKdh, hKon]; bound_solve
      · have hLog : 2 * Nat.log 2 S.N_sess_tot ≤
            2 ^ 10 * (F.M_on + F.M_off + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) := by
          nlinarith
        nlinarith }

theorem authM5IntSplitNums_eq (S : Setup) (b : QueryBudget) :
    armSplitNumsOf1 (prfHmacM5_1KeyKindProgH_splitCert S b) = authM5IntSplitNums S b := by rfl

theorem authM5CpaSplitNums_eq (S : Setup) (b : QueryBudget) :
    armSplitNumsOf2 (aeadCpaM5_1KeyKindProgH_splitCert S b) = authM5CpaSplitNums S b := by rfl

/-! ## §3. Canonical Native Codecs & Word-RAM Transducers (`authM5IntTrans` & `authM5CpaTrans`) -/

@[expose] def authM5IntXF (b : QueryBudget) : ℕ :=
  1000000000 + 500000000 * (authKindCounts b 0 * (authKindCounts b 0 + 1))

@[expose] def authM5IntKs (S : Setup) (b : QueryBudget) (n : ℕ) : List ℕ :=
  pqCanonKindList 10850 (authKindCounts b 0) n 280 100 6800050000 (authM5IntSplitNums S b)

/-- Native `RedCode` for `canonAuIntM5R` over `(pqAuthEMF w, pqECNatPrfHmacG w hw authAnsCap)`. -/
@[expose] def canonAuIntM5NatRC (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (n : ℕ) : RedCode :=
  let nIO := authNIO n
  let FB := wordsFor w nIO + 2
  natRC (by omega) (pqAuthEMF w) (pqECNatPrfHmacG w (by omega) authAnsCap)
    (canonAuIntM5R S b w (by omega)) FB (FB + 3 + 2000000)
    1000000000 (4000000000 * (b.q_total + 1) + 150 * (n + 1)) (authM5IntXF b)
    (70 * (nIO + 1) + 30000) 10000 (70 * (n + 1) + 30000) (26 * (n + 1) + 3400000000)
    (70 * (nIO + 1) + 30000) (100 * (nIO + 1) + 40000000)
    unitLay (layW_unit w) (unitSer w []) authQLay (layW_authQ hw) (authRSer w [])
    boolLay (layW_bool w) (boolSer w []) 3

/-- Canonical Audit-M5 `Auth.int` Word-RAM transducer at `64 ≤ w`. -/
@[expose] def authM5IntTrans (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (n : ℕ) : OracleRAMTransducer :=
  withKindFuels
    (compileRedB 35 w (pqAuthEMF w) (pqECNatPrfHmacG w (by omega) authAnsCap)
      (canonAuIntM5R S b w (by omega)) (canonAuIntM5NatRC S b hw n))
    (authM5IntKs S b n)

/-- Totalized Audit-M5 `Auth.int` transducer function for `AuthM5IntCert.red`. -/
@[expose] def authM5IntRed (S : Setup) (b : QueryBudget) (w n : ℕ) : OracleRAMTransducer :=
  if h : 64 ≤ w then authM5IntTrans S b h n else authM5IntTrans S b (by decide : 64 ≤ 64) n

theorem authM5IntRed_of_ge64 (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ) :
    authM5IntRed S b w n = authM5IntTrans S b hw n := by simp [authM5IntRed, hw]

@[expose] def authM5CpaXR (n : ℕ) : ℕ := 55 * (authNIO n + 1) + 1700000000

@[expose] def authM5CpaXF (b : QueryBudget) (n : ℕ) : ℕ :=
  1000000000 + 500000000 * (authKindCounts b 0 * (authKindCounts b 0 + 1)) +
    60 * ((authKindCounts b 0 + 1) * (n + 1))

@[expose] def authM5CpaKs (S : Setup) (b : QueryBudget) (n : ℕ) : List ℕ :=
  pqCanonKindList 10850 (authKindCounts b 0) n 280 100 6800050000 (authM5CpaSplitNums S b)

/-- Native `RedCode2` for `canonAuCpaM5R2` over `(pqAuthEMF w, pqECNatAuthPrimG w hw authAnsCap)`. -/
@[expose] def canonAuCpaM5NatRC2 (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (n : ℕ) : RedCode2 :=
  let nIO := authNIO n
  let FB := wordsFor w nIO + 2
  natRC2 (by omega) (pqAuthEMF w) (pqECNatAuthPrimG w (by omega) authAnsCap)
    (canonAuCpaM5R2 S b w (by omega)) FB (FB + 3 + 2000000)
    1000000000 (4000000000 * (b.q_total + 1) + 150 * (n + 1)) 1000000000
    (authM5CpaXR n) (4000000000 * (b.q_total + 1) + 150 * (n + 1)) (authM5CpaXF b n)
    (70 * (nIO + 1) + 30000) 10000 (70 * (n + 1) + 30000) (26 * (n + 1) + 3400000000)
    30000 (30 * (nIO + 1) + 40000000) (70 * (nIO + 1) + 30000) (26 * (nIO + 1) + 3400000000)
    (70 * (n + 1) + 30000) (26 * (n + 1) + 3400000000)
    (70 * (nIO + 1) + 30000) (30 * (nIO + 1) + 40000000)
    unitLay (layW_unit w) (unitSer w [])
    authQLay (layW_authQ hw) (authRSer w [true])
    (pbTripleSer w authMaxAdLen authMaxMsgLen authMaxMsgLen [true])
    boolLay (layW_bool w) (pbTripleSer w authMaxAdLen authMaxMsgLen authMaxMsgLen [])
    (optPbLay authMaxWireLen) (layW_optPb (by omega) authMaxWireLen) (authRSer w [])
    (fin2PairLay (optPbLay authMaxWireLen))
    (layW_fin2Pair (layW_optPb (by omega) authMaxWireLen)) (boolSer w []) 3

/-- Canonical Audit-M5 `Auth.cpa` 2-stage Word-RAM transducer at `64 ≤ w`. -/
@[expose] def authM5CpaTrans (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (n : ℕ) : TwoStageRAMTransducer :=
  withKindFuels2
    (compileRed2B 35 w (pqAuthEMF w) (pqECNatAuthPrimG w (by omega) authAnsCap)
      (canonAuCpaM5R2 S b w (by omega)) (canonAuCpaM5NatRC2 S b hw n))
    (authM5CpaKs S b n) (authM5CpaKs S b n)

/-- Totalized Audit-M5 `Auth.cpa` transducer function for `AuthM5CpaCert.red`. -/
@[expose] def authM5CpaRed (S : Setup) (b : QueryBudget) (w n : ℕ) : TwoStageRAMTransducer :=
  if h : 64 ≤ w then authM5CpaTrans S b h n else authM5CpaTrans S b (by decide : 64 ≤ 64) n

theorem authM5CpaRed_of_ge64 (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ) :
    authM5CpaRed S b w n = authM5CpaTrans S b hw n := by simp [authM5CpaRed, hw]

/-! ## §4. Exact `RawStats` (`N₀ = 2 ^ 22`) & `TightCert (2 ^ 30)` for Both Arms -/

/-- Exact `RawStats1` for Audit-M5 `Auth.int` (`authM5IntTrans`) at `N₀ = 2 ^ 22`. -/
theorem authM5Int_rawStats {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    RawStats1 (2 ^ 22) 42281 2642551 37026 191900000 570 573 0
      (authM5IntTrans S b hs.1.1 n) := by
  obtain ⟨hFB, hHB⟩ := wordsFor_fb_hb2M_le_two_pow_192 hs.1 hs.2.2.2.2
  have hw0 : 0 < w := by have := hs.1.1; omega
  let P0 := prfHmacM5_1KeyKindProgH S b
  exact generic_auth_raw1 (I := pqPrfHmacIface) hs (pqBaseSampFn w hw0) rfl
    (auPrfHmacCapG authAnsCap) (auPrfHmacCapG_le (by decide))
    (pqPrfHmacQuerySer hw0) (noQHM_pqPrfHmacQuerySer hw0) P0 (canonPrfHmacR tightWidths P0)
    (canonPrfHmacC_stats tightWidths P0.init) (canonPrfHmacC_stats tightWidths P0.handle)
    (canonPrfHmacC_stats tightWidths P0.finish) (canonAuIntM5NatRC S b hs.1.1 n) (authM5IntKs S b n)
    (intM5H_init_pb S b) (intM5H_handle_pb S b) (intM5H_finish_pb S b)
    (intM5H_init_nb S b) (intM5H_handle_nb S b) (intM5H_finish_nb S b)
    ((prfHmacM5_1KeyKindProgH_size_le S b).trans (Nat.le_add_right _ _))
    (fun l1 l2 l3 => ⟨
      natInitPC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ _ 3 hFB hHB l1 (by decide) unitLay
        (layW_unit w) rfl (by decide) (by rw [unitLay_phaseDesLen]; decide)
        (unitSer w []) (by rw [unitSer_len]; decide) (sp_unitSer []),
      auth_handlePC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB l2 (by decide) (layW_authQ hs.1.1),
      natFinishPC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB l3 (by decide) boolLay
        (layW_bool w) rfl (by decide) (by rw [boolLay_phaseDesLen]; decide)
        (boolSer w []) (by rw [boolSer_len]; decide) (sp_boolSer [])⟩)
    (noQHM_natInitPC hw0 _ _ _ _ _ _ _ _ _ (noQHM_unitSer w []) 3)
    (noQHM_natHandlePC hw0 _ _ _ _ _ _ _ _ (noQHM_authRSer w []) 3)
    (noQHM_natFinishPC hw0 _ _ _ _ _ _ _ _ (noQHM_boolSer w []) 3)

/-- Closed `TightCert1 (2 ^ 30)` for Audit-M5 `Auth.int` (`authM5IntRed`). -/
theorem authM5Int_tight {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) : TightCert1 (2 ^ 30) (authM5IntRed S b w n) := by
  rw [authM5IntRed_of_ge64 S b hs.1.1 n]
  exact TightCert1.of_raw (D_tight := 2 ^ 30) (nfbN₀ := 48) (K_pc := 23)
    (authM5Int_rawStats hs) natFieldBits_two_pow_22_le

/-- Exact `RawStats2` for Audit-M5 `Auth.cpa` (`authM5CpaTrans`) at `N₀ = 2 ^ 22`. -/
theorem authM5Cpa_rawStats {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    RawStats2 (2 ^ 22) 42281 2612551 24526 87001 2612551 34526 309500000 585 595 588 598 0
      (authM5CpaTrans S b hs.1.1 n) := by
  obtain ⟨hFB, hHB⟩ := wordsFor_fb_hb2M_le_two_pow_192 hs.1 hs.2.2.2.2
  have hw0 : 0 < w := by have := hs.1.1; omega
  let P0 := aeadCpaM5_1KeyKindProgH S b
  exact generic_auth_raw2 (I := pqAuthPrimIface) hs (pqBaseSampFn w hw0) rfl
    (auAuthPrimCapG authAnsCap) (auPTagCapG_le (by decide))
    (pqAuthPrimQuerySer hw0) (noQHM_pqAuthPrimQuerySer hw0) P0 (canonAuthPrimR2 tightWidths P0)
    (canonAuthPrimC_stats tightWidths P0.init) (canonAuthPrimC_stats tightWidths P0.handlePre)
    (canonAuthPrimC_stats tightWidths P0.chDone) (canonAuthPrimC_stats tightWidths P0.resume)
    (canonAuthPrimC_stats tightWidths P0.handlePost) (canonAuthPrimC_stats tightWidths P0.finish)
    (canonAuCpaM5NatRC2 S b hs.1.1 n) (authM5CpaKs S b n) (authM5CpaKs S b n)
    (cpaM5H_init_pb S b) (cpaM5H_handlePre_pb S b) (cpaM5H_chDone_pb S b)
    (cpaM5H_resume_pb S b) (cpaM5H_handlePost_pb S b) (cpaM5H_finish_pb S b)
    (cpaM5H_init_nb S b) (cpaM5H_handlePre_nb S b) (cpaM5H_chDone_nb S b)
    (cpaM5H_resume_nb S b) (cpaM5H_handlePost_nb S b) (cpaM5H_finish_nb S b)
    ((aeadCpaM5_1KeyKindProgH_size_le S b).trans (Nat.le_add_right _ _))
    (fun l1 l2 l3 l4 l5 l6 => ⟨
      natInitPC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ _ 3 hFB hHB l1 (by decide) unitLay
        (layW_unit w) rfl (by decide) (by rw [unitLay_phaseDesLen]; decide)
        (unitSer w []) (by rw [unitSer_len]; decide) (sp_unitSer []),
      auth_cpa_prePC_small22 hs.1.1 hs.1.2 hw0 authMaxAdLen authMaxMsgLen authMaxMsgLen
        _ _ _ _ _ _ 3 hFB l2 (by decide) (layW_authQ hs.1.1),
      natCdPC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB l3 (by decide) boolLay
        (layW_bool w) rfl (by decide) (by rw [boolLay_phaseDesLen]; decide)
        (pbTripleSer w authMaxAdLen authMaxMsgLen authMaxMsgLen [])
        (by rw [pbTripleSer_root_len]; decide)
        (sp_pbTripleSer authMaxAdLen authMaxMsgLen authMaxMsgLen []),
      natResPC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB l4 (by decide) (optPbLay authMaxWireLen)
        (layW_optPb (by have := hs.1.1; omega) authMaxWireLen) rfl (by decide)
        (by rw [optPbLay_phaseDesLen]; decide),
      auth_handlePC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB l5 (by decide) (layW_authQ hs.1.1),
      natFin2PC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB l6 (by decide)
        (fin2PairLay (optPbLay authMaxWireLen))
        (layW_fin2Pair (layW_optPb (by have := hs.1.1; omega) authMaxWireLen)) rfl (by decide)
        (by rw [fin2Pair_optPb_phaseDesLen]; decide) (boolSer w []) (by rw [boolSer_len]; decide)
        (sp_boolSer [])⟩)
    (noQHM_natInitPC hw0 _ _ _ _ _ _ _ _ _ (noQHM_unitSer w []) 3)
    (noQHM_natPrePC hw0 _ _ _ _ _ _ _ _ (noQHM_authRSer w [true])
      (noQHM_pbTripleSer w authMaxAdLen authMaxMsgLen authMaxMsgLen [true]) 3)
    (noQHM_natCdPC hw0 _ _ _ _ _ _ _ _
      (noQHM_pbTripleSer w authMaxAdLen authMaxMsgLen authMaxMsgLen []) 3)
    (noQHM_natResPC hw0 _ _ _ _ _ _ _ _ (noQHM_authRSer w []) 3)
    (noQHM_natHandlePC hw0 _ _ _ _ _ _ _ _ (noQHM_authRSer w []) 3)
    (noQHM_natFin2PC hw0 _ _ _ _ _ _ _ _ (noQHM_boolSer w []) 3)

/-- Closed `TightCert2 (2 ^ 30)` for Audit-M5 `Auth.cpa` (`authM5CpaRed`). -/
theorem authM5Cpa_tight {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) : TightCert2 (2 ^ 30) (authM5CpaRed S b w n) := by
  rw [authM5CpaRed_of_ge64 S b hs.1.1 n]
  exact TightCert2.of_raw (D_tight := 2 ^ 30) (nfbN₀ := 48) (K_pc1 := 23) (K_pc2 := 23)
    (authM5Cpa_rawStats hs) natFieldBits_two_pow_22_le

/-! ## §5. Per-Phase `(compLen, compReq)`, `RedGenOK{1,2}HT`, & `hp ≤ pqCanonHm` -/

private theorem generic_phase_le_G {ιT ιW : Type} {T : OracleSpec ιT}
    {I : Iface pqAtomicSig T} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {B : Computational.Proofs.WordRAM.Native.PqAnsBridge.PqIfaceAnsBridge I W}
    {w L0 S0 Q0 N0 Kn Klen Lmax : ℕ} (hw : 64 ≤ w) (hw0 : 0 < w)
    (f : SampFn I) (hI : (reSampI I f).smp = Computational.Proofs.WordRAM.Compile.PqSampR.pqSampR w hw0)
    (Sr : Computational.Proofs.WordRAM.Native.PqQuerySer.PqIfaceQuerySer B w) (capG : I.Tag → ℕ)
    {Γ0 Γ1 : List (Ty pqAtomicSig)} {t0 t1 : Ty pqAtomicSig}
    (c0 : Comp pqAtomicOps I Γ0 t0) (c1 : Comp pqAtomicOps I Γ1 t1)
    (_hQ : compQueries c1 = compQueries c0)
    (hN : Computational.Proofs.WordRAM.Compile.CodeSize.compNodes c1 ≤
      Computational.Proofs.WordRAM.Compile.CodeSize.compNodes c0 + Kn * compQueries c0)
    (hT : pqAuthTightCompLen c1 ≤ pqAuthTightCompLen c0 + Klen * compQueries c0)
    (hPB : authPhaseB L0 S0 Q0 c0 = true) (hNB : compNB N0 c0 = true)
    (hL : L0 + Klen * Q0 ≤ Lmax) (hR : 7 * (N0 + Kn * Q0) ≤ 2000000) :
    let EC := Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG.pqECNatReSampG w hw0 f hI Sr capG
    compLen (pqAuthEMF w) EC (reSampC f c1) ≤ Lmax ∧
      compReq (pqAuthEMF w) EC (reSampC f c1) ≤ 2000000 := by
  intro EC
  obtain ⟨pL, _, pQ⟩ := of_authPhaseB hPB
  have mN := compNodes_le_of_nb hNB
  have cL := compLen_asmExtCodeC_le hw hw0 f hI _
    (Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG.queryLG (querySerReSamp Sr f) hw0 capG)
    (reSampC f c1)
  have cR := compReq_asmExtCodeC_le_7_nodes hw hw0 f hI _
    (Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG.queryRG (querySerReSamp Sr f) hw0 capG)
    (reSampC f c1)
  simp only [pqAuthTightCompLen_reSampC] at cL
  simp only [compNodes_reSampC] at cR
  have := Nat.mul_le_mul_left Klen pQ; have := Nat.mul_le_mul_left Kn pQ
  dsimp only [EC, Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG.pqECNatReSampG]
  exact ⟨by bound_solve, by bound_solve⟩

/-- Per-phase `(compLen, compReq ≤ 2,000,000)` bounds for `canonAuIntM5R`. -/
theorem intM5H_phases_le (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (hw0 : 0 < w) :
    let R := canonAuIntM5R S b w hw0
    let EC := pqECNatPrfHmacG w hw0 authAnsCap
    (compLen (pqAuthEMF w) EC R.init ≤ 50000 ∧ compReq (pqAuthEMF w) EC R.init ≤ 2000000) ∧
    (compLen (pqAuthEMF w) EC R.handle ≤ 2700000 ∧ compReq (pqAuthEMF w) EC R.handle ≤ 2000000) ∧
    (compLen (pqAuthEMF w) EC R.finish ≤ 50000 ∧ compReq (pqAuthEMF w) EC R.finish ≤ 2000000) := by
  let P0 := prfHmacM5_1KeyKindProgH S b
  have go := fun {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (c : Comp pqAtomicOps pqPrfHmacIface Γ t) {L0 S0 Q0 N0 Lmax : ℕ}
      (hPB : authPhaseB L0 S0 Q0 c = true) (hNB : compNB N0 c = true)
      (hL : L0 + 500 * Q0 ≤ Lmax) (hR : 7 * (N0 + 25 * Q0) ≤ 2000000) =>
    let st := canonPrfHmacC_stats tightWidths c
    generic_phase_le_G (Lmax := Lmax) hw hw0 (pqBaseSampFn w hw0) rfl (pqPrfHmacQuerySer hw0)
      (auPrfHmacCapG authAnsCap) c (canonPrfHmacC tightWidths c) st.2.1 st.2.2.2.1 st.2.2.2.2
      hPB hNB hL hR
  exact ⟨go P0.init (intM5H_init_pb S b) (intM5H_init_nb S b) (by decide) (by decide),
    go P0.handle (intM5H_handle_pb S b) (intM5H_handle_nb S b) (by decide) (by decide),
    go P0.finish (intM5H_finish_pb S b) (intM5H_finish_nb S b) (by decide) (by decide)⟩

section CpaPhasesLe
attribute [local irreducible] aeadCpaM5_1KeyKindProgH

/-- Per-phase `(compLen, compReq ≤ 2,000,000)` bounds for `canonAuCpaM5R2`. -/
theorem cpaM5H_phases_le (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (hw0 : 0 < w) :
    let R := canonAuCpaM5R2 S b w hw0
    let EC := pqECNatAuthPrimG w hw0 authAnsCap
    (compLen (pqAuthEMF w) EC R.init ≤ 50000 ∧ compReq (pqAuthEMF w) EC R.init ≤ 2000000) ∧
    (compLen (pqAuthEMF w) EC R.handlePre ≤ 2650000 ∧ compReq (pqAuthEMF w) EC R.handlePre ≤ 2000000) ∧
    (compLen (pqAuthEMF w) EC R.chDone ≤ 20000 ∧ compReq (pqAuthEMF w) EC R.chDone ≤ 2000000) ∧
    (compLen (pqAuthEMF w) EC R.resume ≤ 80000 ∧ compReq (pqAuthEMF w) EC R.resume ≤ 2000000) ∧
    (compLen (pqAuthEMF w) EC R.handlePost ≤ 2650000 ∧ compReq (pqAuthEMF w) EC R.handlePost ≤ 2000000) ∧
    (compLen (pqAuthEMF w) EC R.finish ≤ 30000 ∧ compReq (pqAuthEMF w) EC R.finish ≤ 2000000) := by
  let P0 := aeadCpaM5_1KeyKindProgH S b
  have go := fun {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (c : Comp pqAtomicOps pqAuthPrimIface Γ t) {L0 S0 Q0 N0 Lmax : ℕ}
      (hPB : authPhaseB L0 S0 Q0 c = true) (hNB : compNB N0 c = true)
      (hL : L0 + 500 * Q0 ≤ Lmax) (hR : 7 * (N0 + 25 * Q0) ≤ 2000000) =>
    let st := canonAuthPrimC_stats tightWidths c
    generic_phase_le_G (Lmax := Lmax) hw hw0 (pqBaseSampFn w hw0) rfl (pqAuthPrimQuerySer hw0)
      (auAuthPrimCapG authAnsCap) c (canonAuthPrimC tightWidths c) st.2.1 st.2.2.2.1 st.2.2.2.2
      hPB hNB hL hR
  exact ⟨go P0.init (cpaM5H_init_pb S b) (cpaM5H_init_nb S b) (by decide) (by decide),
    go P0.handlePre (cpaM5H_handlePre_pb S b) (cpaM5H_handlePre_nb S b) (by decide) (by decide),
    go P0.chDone (cpaM5H_chDone_pb S b) (cpaM5H_chDone_nb S b) (by decide) (by decide),
    go P0.resume (cpaM5H_resume_pb S b) (cpaM5H_resume_nb S b) (by decide) (by decide),
    go P0.handlePost (cpaM5H_handlePost_pb S b) (cpaM5H_handlePost_nb S b) (by decide) (by decide),
    go P0.finish (cpaM5H_finish_pb S b) (cpaM5H_finish_nb S b) (by decide) (by decide)⟩

end CpaPhasesLe

private theorem fits_authAnsCap_64 {w : ℕ} (hw64 : 64 ≤ w) : Fits w authAnsCap :=
  (fits_of_le_two_pow_24 hw64 (by unfold authAnsCap; decide)).1

/-- Closed `RedGenOK1HT` for `canonAuIntM5R` (`pqECNatPrfHmacG w hw authAnsCap`). -/
theorem canonAuIntM5G_redGenOK1HT (S : Setup) (b : QueryBudget) {w : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) :
    letI := ((pqPrfHmacWireSecW tightWidths).reSamp (pqBaseSampFn w (by omega))).domCodec
    letI := ((pqPrfHmacWireSecW tightWidths).reSamp (pqBaseSampFn w (by omega))).pairCodec
    RedGenOK1HT (I := reSampI pqPrfHmacIface (pqBaseSampFn w (by omega))) 35 w RAMMacros.none sEnc
      (nativeAnsAG (ansBridgeReSamp pqPrfHmacAnsBridge (pqBaseSampFn w (by omega)))
        (auPrfHmacCapG authAnsCap)) (pqAuthEMF w)
      (pqECNatPrfHmacG w (by omega) authAnsCap) (canonAuIntM5R S b w (by omega)) :=
  canonPrfHmac_pqAuthEMFG_redGenOK1HT tightWidths w authAnsCap hw64 hw192
    (by unfold authAnsCap; decide) (fits_authAnsCap_64 hw64)
    (prfHmacM5_1KeyKindProgH S b) (intM5H_pqAuthMFOpB S b)

/-- Closed `RedGenOK2HT` for `canonAuCpaM5R2` (`pqECNatAuthPrimG w hw authAnsCap`). -/
theorem canonAuCpaM5G_redGenOK2HT (S : Setup) (b : QueryBudget) {w : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) :
    letI := ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w (by omega))).domCodec
    letI := ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w (by omega))).pairCodec
    RedGenOK2HT (I := reSampI pqAuthPrimIface (pqBaseSampFn w (by omega))) 35 w RAMMacros.none sEnc
      (nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w (by omega)))
        (auAuthPrimCapG authAnsCap)) (pqAuthEMF w)
      (pqECNatAuthPrimG w (by omega) authAnsCap) (canonAuCpaM5R2 S b w (by omega)) :=
  canonAuthPrim_pqAuthEMFG_redGenOK2HT tightWidths w authAnsCap hw64 hw192
    (by unfold authAnsCap; decide) (fits_authAnsCap_64 hw64)
    (aeadCpaM5_1KeyKindProgH S b) (cpaM5H_pqAuthMFOpB S b)

/-- Closed `pqCanon1Hp ≤ pqCanonHm` for `canonAuIntM5R` at `authM5IntXF`. -/
theorem canonAuIntM5_hp_le_hm (S : Setup) (b : QueryBudget) {w n c0 c1 : ℕ}
    (hw0 : 0 < w) (hq192 : b.q_total ≤ 2 ^ 192)
    (hc0 : c0 ≤ authKindCounts b 0) (hc1 : c1 ≤ authKindCounts b 1) :
    pqCanon1Hp w (authNIO n) (canonAuIntM5R S b w hw0).init.cost
      (canonAuIntM5R S b w hw0).finish.cost (authM5IntXF b)
      10850 (authKindCounts b 0) n 280 100 6800050000 (authM5IntSplitNums S b) c0 c1 ≤
      pqCanonHm S b (b.q_ro + b.q_roRoot) (authNIO n) n := by
  have hT := intM5H_exact S b
  refine canon1_hp_le_hm S b hw0 (authNIO_ge_n n) hq192 (authKindCounts b) rfl rfl hc0 hc1
    (by decide) (by decide) (by decide) (by dsimp only [authM5IntXF]; bound_solve)
    (authM5IntSplitNums S b) ?_ (prfHmacM5_1KeyKindProgH_splitCert S b).split_le
  have hi : (canonAuIntM5R S b w hw0).init.cost ≤ 55 * (prfHmacM5_1KeyKindProgH S b).init.cost := by
    dsimp only [canonAuIntM5R, reSampR]; rw [cost_reSampC]; exact canonAuHmC_cost_le _ hT.init
  have hf : (canonAuIntM5R S b w hw0).finish.cost ≤ 55 * (prfHmacM5_1KeyKindProgH S b).finish.cost := by
    dsimp only [canonAuIntM5R, reSampR]; rw [cost_reSampC]; exact canonAuHmC_cost_le _ hT.finish
  have hf0 := (prfHmacM5_1KeyKindProgH_splitCert S b).fix_le
  change (prfHmacM5_1KeyKindProgH S b).init.cost + (prfHmacM5_1KeyKindProgH S b).finish.cost ≤
    (authM5IntSplitNums S b).cFix at hf0
  bound_solve

/-- Closed `pqCanon2Hp ≤ pqCanonHm` for `canonAuCpaM5R2` at `authM5CpaXF`. -/
theorem canonAuCpaM5_hp_le_hm (S : Setup) (b : QueryBudget) {w n c0 c1 : ℕ}
    (hw0 : 0 < w) (hq192 : b.q_total ≤ 2 ^ 192)
    (hc0 : c0 ≤ authKindCounts b 0) (hc1 : c1 ≤ authKindCounts b 1) :
    pqCanon2Hp w (authNIO n) (canonAuCpaM5R2 S b w hw0).init.cost
      (canonAuCpaM5R2 S b w hw0).chDone.cost (canonAuCpaM5R2 S b w hw0).resume.cost
      (canonAuCpaM5R2 S b w hw0).finish.cost (authM5CpaXF b n)
      10850 (authKindCounts b 0) n 280 100 6800050000 (authM5CpaSplitNums S b) c0 c1 ≤
      pqCanonHm S b (b.q_ro + b.q_roRoot) (authNIO n) n := by
  have hT := cpaM5H_inRange S b
  refine canon2_hp_le_hm S b hw0 (authNIO_ge_n n) hq192 (authKindCounts b) rfl rfl hc0 hc1
    (by decide) (by decide) (by decide) (by dsimp only [authM5CpaXF]; bound_solve)
    (authM5CpaSplitNums S b) ?_ (aeadCpaM5_1KeyKindProgH_splitCert S b).split_le
  have h1 : (canonAuCpaM5R2 S b w hw0).init.cost ≤ 310 * (aeadCpaM5_1KeyKindProgH S b).init.cost := by
    dsimp only [canonAuCpaM5R2, reSampR2]; rw [cost_reSampC]; exact canonAuPrimC_cost_le _ hT.init
  have h2 : (canonAuCpaM5R2 S b w hw0).chDone.cost ≤ 310 * (aeadCpaM5_1KeyKindProgH S b).chDone.cost := by
    dsimp only [canonAuCpaM5R2, reSampR2]; rw [cost_reSampC]; exact canonAuPrimC_cost_le _ hT.chDone
  have h3 : (canonAuCpaM5R2 S b w hw0).resume.cost ≤ 310 * (aeadCpaM5_1KeyKindProgH S b).resume.cost := by
    dsimp only [canonAuCpaM5R2, reSampR2]; rw [cost_reSampC]; exact canonAuPrimC_cost_le _ hT.resume
  have h4 : (canonAuCpaM5R2 S b w hw0).finish.cost ≤ 310 * (aeadCpaM5_1KeyKindProgH S b).finish.cost := by
    dsimp only [canonAuCpaM5R2, reSampR2]; rw [cost_reSampC]; exact canonAuPrimC_cost_le _ hT.finish
  have hf0 := (aeadCpaM5_1KeyKindProgH_splitCert S b).fix_le
  change (aeadCpaM5_1KeyKindProgH S b).init.cost + (aeadCpaM5_1KeyKindProgH S b).chDone.cost +
    (aeadCpaM5_1KeyKindProgH S b).resume.cost + (aeadCpaM5_1KeyKindProgH S b).finish.cost ≤
    (authM5CpaSplitNums S b).cFix at hf0
  bound_solve

/-! ## §6. Static Fuel Bounds (`au_intM5_fuels_ok` & `au_cpaM5_fuels_ok`) -/

private theorem intM5H_handleCost_le_two_RAM (S : Setup) (b : QueryBudget) :
    (prfHmacM5_1KeyKindProgH S b).handle.cost ≤ 2 * stepCostBudgetRAM S b := by
  rcases Nat.eq_zero_or_pos b.q_total with h0 | hpos
  · have hH := prfHmacM5HandleHC_cost_le S (AuthKindFuels.ofBudget S b)
    have hKon : (AuthKindFuels.ofBudget S b).K_on = 0 := by
      have := AuthKindFuels.K_on_le_q_total S b; omega
    have hKro : (AuthKindFuels.ofBudget S b).K_ro = 0 := by
      have := AuthKindFuels.K_ro_le_q_total S b; omega
    have hBits := ofBudget_bits_K_cap_le S b; have hFl := stepCostBudgetRAM_floor S b
    rw [hKon, hKro, Nat.zero_min] at hH; rw [h0] at hBits
    dsimp only [prfHmacM5_1KeyKindProgH]; bound_solve
  · have hTot : (prfHmacM5_1KeyKindProgH S b).totalCost b.q_total ≤ stepCostBudgetRAM S b :=
      prfHmacM5_1KeyKindProgH_totalCost_le_stepCostBudget S b
    exact (handle1_cost_le_of_totalCost _ hpos hTot).trans (by bound_solve)

/-- All 3 static fuel obligations for Audit-M5 `Auth.int` (`authM5IntTrans`). -/
theorem au_intM5_fuels_ok (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    let R := authM5IntTrans S b hs.1.1 n
    R.tStep ≤ pqCanonTUnif S b (authNIO n) ∧
    R.tInit + b.q_total * R.tStep + R.tFin ≤ pqCanonTUnif S b (authNIO n) ∧
    RAMKindBudget R w n 2 (authKindCounts b)
      (pqCanonTSplit S b (b.q_ro + b.q_roRoot) (authNIO n)) := by
  have hn512 : 512 ≤ n := (by unfold authWireMin; decide : 512 ≤ authWireMin).trans hs.2.1
  have hT := intM5H_exact S b
  have ⟨hHdl, hTot, hFix⟩ := arm1_cost_triples (S := S) (b := b)
    (canonAuIntM5R S b w (by have := hs.1.1; omega)) (K := 55) (mult := 10850)
    (cClamp := 0) (cHdlMult := 2) (by decide) (by decide) (by decide) (by decide)
    (by dsimp only [canonAuIntM5R, reSampR]; rw [cost_reSampC, Nat.add_zero]; exact canonAuHmC_cost_le _ hT.init)
    (by dsimp only [canonAuIntM5R, reSampR]; rw [cost_reSampC]; exact canonAuHmC_cost_le _ hT.handle)
    (by dsimp only [canonAuIntM5R, reSampR]; rw [cost_reSampC]; exact canonAuHmC_cost_le _ hT.finish)
    (totalCost1_sum_le _ b.q_total) (intM5H_handleCost_le_two_RAM S b)
    (prfHmacM5_1KeyKindProgH_totalCost_le_stepCostBudget S b)
    (prfHmacM5_1KeyKindProgH_splitCert S b).fix_le
  dsimp only [authM5IntTrans, canonAuIntM5NatRC, authM5IntKs]
  exact natRC_all_fuels_ok S b hs.1.1 hn512 (authNIO_ge_n n) (authKindCounts b) rfl rfl
    (Nat.min_le_right _ _) (Nat.min_le_right _ _) (by decide) (by decide) (by decide) (by decide)
    (by dsimp only [authM5IntXF]; bound_solve) (authM5IntSplitNums S b) hHdl hTot hFix
    (prfHmacM5_1KeyKindProgH_splitCert S b).split_le

private theorem cpaM5H_handleCost_le_RAM (S : Setup) (b : QueryBudget) :
    max (aeadCpaM5_1KeyKindProgH S b).handlePre.cost (aeadCpaM5_1KeyKindProgH S b).handlePost.cost ≤
      stepCostBudgetRAM S b := by
  rcases Nat.eq_zero_or_pos b.q_total with h0 | hpos
  · have hPre := cpaM5KindHandlePreHC_cost_le S (AuthKindFuels.ofBudget S b)
    have hPost := cpaM5KindHandlePostHC_cost_le S (AuthKindFuels.ofBudget S b)
    have hKon : (AuthKindFuels.ofBudget S b).K_on = 0 := by
      have := AuthKindFuels.K_on_le_q_total S b; omega
    have hKro : (AuthKindFuels.ofBudget S b).K_ro = 0 := by
      have := AuthKindFuels.K_ro_le_q_total S b; omega
    have hBits := ofBudget_bits_K_cap_le S b; have hFl := stepCostBudgetRAM_floor S b
    rw [hKon, hKro, Nat.zero_min] at hPre hPost; rw [h0] at hBits
    exact Nat.max_le.mpr
      ⟨(by change (cpaM5KindHandlePreHC S (AuthKindFuels.ofBudget S b)).cost ≤ _; bound_solve),
       (by change (cpaM5KindHandlePostHC S (AuthKindFuels.ofBudget S b)).cost ≤ _; bound_solve)⟩
  · exact handle2_cost_le_of_totalCost _ hpos
      (aeadCpaM5_1KeyKindProgH_totalCost_le_stepCostBudget S b)

/-- All 4 static fuel obligations for Audit-M5 `Auth.cpa` (`authM5CpaTrans`). -/
theorem au_cpaM5_fuels_ok (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    let R := authM5CpaTrans S b hs.1.1 n
    R.tPre ≤ pqCanonTUnif S b (authNIO n) ∧
    R.tPost ≤ pqCanonTUnif S b (authNIO n) ∧
    RAMTwoStageTotalTime R b.q_total (pqCanonTUnif S b (authNIO n)) ∧
    RAMKindBudget2 R w n 2 (authKindCounts b)
      (pqCanonTSplit S b (b.q_ro + b.q_roRoot) (authNIO n)) := by
  have hn512 : 512 ≤ n := (by unfold authWireMin; decide : 512 ≤ authWireMin).trans hs.2.1
  have hT := cpaM5H_inRange S b
  have hcd : (canonAuCpaM5R2 S b w (by have := hs.1.1; omega)).chDone.cost ≤ 7800000 := by
    dsimp only [canonAuCpaM5R2, reSampR2]; rw [cost_reSampC]
    exact (canonAuPrimC_cost_le _ hT.chDone).trans
      ((Nat.mul_le_mul_left 310 cpaM5KindChDoneHC_cost_le).trans (by decide))
  have ⟨hHdl, hTot, hFix⟩ := arm2_cost_triples (S := S) (b := b)
    (pqBaseSampFn w (by have := hs.1.1; omega)) (aeadCpaM5_1KeyKindProgH S b)
    (K := 310) (mult := 10850) (cM := 1) (cFix := (authM5CpaSplitNums S b).cFix)
    (cCdMult := 0) (cCdMax := 7800000) (cTotAdd := 0) (cFixAdd := 0)
    (by decide) (by decide) le_rfl (by decide) (by decide) (by decide)
    (fun g hg e => cost_canonAuthPTagQuery_au _ (fun _ _ => rfl) g hg e) hT
    (by rw [Nat.one_mul]; exact cpaM5H_handleCost_le_RAM S b)
    (by rw [Nat.add_zero]; exact aeadCpaM5_1KeyKindProgH_totalCost_le_stepCostBudget S b)
    (by rw [Nat.zero_mul, Nat.zero_add]; exact hcd)
    (by rw [Nat.add_zero]; exact (aeadCpaM5_1KeyKindProgH_splitCert S b).fix_le)
  dsimp only [authM5CpaTrans, canonAuCpaM5NatRC2, authM5CpaKs]
  exact natRC2_all_fuels_ok S b hs.1.1 hn512 (authNIO_ge_n n) (authKindCounts b) rfl rfl
    (Nat.min_le_right _ _) (Nat.min_le_right _ _) (by decide) (by decide) (by decide) (by decide)
    (by dsimp only [authM5CpaXR]; bound_solve) (by dsimp only [authM5CpaXF]; bound_solve)
    (authM5CpaSplitNums S b) hHdl hTot hFix (aeadCpaM5_1KeyKindProgH_splitCert S b).split_le

/-! ## §7. Tight `55×` (`int`) & `45×` (`cpa`) Online `costAtS` Bounds -/

private theorem cost_canonAuthPTagQuery_cpa45 {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {Γ : List (Ty pqAtomicSig)}
    (inj : ∀ (t : AuthPTag), Expr pqAtomicOps Γ t.dom → Comp pqAtomicOps I Γ t.cod)
    (hinj : ∀ t e, (inj t e).cost = e.cost + t.qCost)
    (t : AuthPTag) (ht0 : auPTagCpa45B t = true) (e : Expr pqAtomicOps Γ t.dom) :
    (canonAuthPTagQuery tightWidths inj t e).cost ≤ 45 * (e.cost + t.qCost) := by
  refine (AutoPqCanonMiscRen.cost_canonAuthPTagQuery_overhead tightWidths inj hinj t e).trans ?_
  have hTW :
      tightWidths.sig.val = 1569 ∧ tightWidths.hkdf.val = 192 ∧
      tightWidths.spqrP.val = 32 ∧ tightWidths.spqrC.val = 8192 ∧
      tightWidths.spqrRecvC.val = 8192 ∧ tightWidths.dmk.val = 32 ∧
      tightWidths.encA.val = 8318 ∧ tightWidths.encM.val = 4096 ∧
      tightWidths.encC.val = 8184 ∧ tightWidths.decA.val = 8318 ∧
      tightWidths.decC.val = 8192 ∧ tightWidths.decM.val = 32 := by decide
  rcases t with t0 | t0 <;> cases t0 <;>
    simp only [auPTagCpa45B, auPTagHmExactB, decide_eq_true_eq, canonAuthPTag,
      AutoPqCanonMiscRen.canonAuthPTagOverhead, AutoPqCanonMiscRen.widenPBEOverhead,
      AuthPTag.qCost, PTag.qCost, FirstMsgPTag.qCost] at ht0 ⊢ <;>
    (try split_ifs) <;> omega

/-- Tight `55×` online `costAtS` bound on `canonAuIntM5R.handle` (`35 * costAtS ≤ 1925 * cOn`). -/
theorem canonAuIntM5_costAtS_on_le (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w)
    (st : (canonAuIntM5R S b w hw0).σ.denote) (t : AuthQuery S) (h0 : authQueryKind t = 0) :
    35 * costAtS (canonAuIntM5R S b w hw0).handle (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤
      1925 * (authM5IntSplitNums S b).cOn := by
  let ρ : _root_.ReductionDsl.Env [(prfHmacM5_1KeyKindProgH S b).σ, (authCodec S).Q] :=
    .cons st (.cons ((authCodec S).qenc t) .nil)
  have hc : costAtS (prfHmacM5_1KeyKindProgH S b).handle ρ ≤ (authM5IntSplitNums S b).cOn :=
    (prfHmacM5_1KeyKindProgH_splitCert S b).on_le st t h0
  have h1 : costAtS (canonAuIntM5R S b w hw0).handle ρ ≤ 55 * (authM5IntSplitNums S b).cOn := by
    dsimp only [canonAuIntM5R, reSampR, canonPrfHmacR, CanonComp.mapQueryRed]; rw [costAtS_reSampC]
    exact (canonAuHmC_costAtS_le _ (intM5H_exact S b).handle ρ).trans (Nat.mul_le_mul_left 55 hc)
  have h2 := Nat.mul_le_mul_left 35 h1
  rwa [show 35 * (55 * (authM5IntSplitNums S b).cOn) = 1925 * (authM5IntSplitNums S b).cOn by
    nat_ring] at h2

/-- Tight `45×` online `costAtS` bounds on `canonAuCpaM5R2.{handlePre, handlePost}`. -/
theorem canonAuCpaM5_costAtS_on_le (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w)
    (st : (canonAuCpaM5R2 S b w hw0).σ.denote) (t : AuthQuery S) (h0 : authQueryKind t = 0) :
    35 * costAtS (canonAuCpaM5R2 S b w hw0).handlePre (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤
      1575 * (authM5CpaSplitNums S b).cOn ∧
    35 * costAtS (canonAuCpaM5R2 S b w hw0).handlePost (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤
      1575 * (authM5CpaSplitNums S b).cOn := by
  let ρ : _root_.ReductionDsl.Env [(aeadCpaM5_1KeyKindProgH S b).σ, (authCodec S).Q] :=
    .cons st (.cons ((authCodec S).qenc t) .nil)
  have step := fun {u : Ty pqAtomicSig}
      (c : Comp pqAtomicOps pqAuthPrimIface [(aeadCpaM5_1KeyKindProgH S b).σ, (authCodec S).Q] u)
      (h45 : Computational.Proofs.WordRAM.Compile.CompCompileOn.QueriesIn
        (fun g => auPTagCpa45B g = true) c)
      (hc : costAtS c ρ ≤ (authM5CpaSplitNums S b).cOn) => by
    have h1 : costAtS (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths c)) ρ ≤
        45 * (authM5CpaSplitNums S b).cOn := by
      rw [costAtS_reSampC]
      refine (mapQueryComp_costAtS_le_mul (K := 45) (by decide)
        (fun g e => canonAuthPTagQuery tightWidths (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') g e)
        (fun g e ρ' => pureEval?_canonAuthPTagQuery tightWidths _ (fun _ _ _ => rfl) g e ρ')
        (fun g hg e => cost_canonAuthPTagQuery_cpa45 _ (fun _ _ => rfl) g hg e) c h45 ρ).trans
        (Nat.mul_le_mul_left 45 hc)
    have h2 := Nat.mul_le_mul_left 35 h1
    rwa [show 35 * (45 * (authM5CpaSplitNums S b).cOn) = 1575 * (authM5CpaSplitNums S b).cOn by
      nat_ring] at h2
  exact ⟨step _ (cpaM5H_cpa45 S b).handlePre ((aeadCpaM5_1KeyKindProgH_splitCert S b).pre_on_le st t h0),
    step _ (cpaM5H_cpa45 S b).handlePost ((aeadCpaM5_1KeyKindProgH_splitCert S b).post_on_le st t h0)⟩

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaIntBase

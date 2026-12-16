/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SessionCostedFig8.DFProgBucketBounds -- proof-setup: allow-public-import
public import Computational.Proofs.SessionCostedFig8.BundlesMultiFs -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperBucketFS -- proof-setup: allow-public-import
public import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2 -- proof-setup: allow-public-import
public import Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs
import Computational.Proofs.SessionCostedFig8.BundlesAuxSize
import Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase
import Computational.Proofs.SessionCostedFig8.DFProgBoundsBase
import Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper
import Computational.Proofs.SessionCostedFig8.DFProgSizeBounds
import Computational.Proofs.SessionCostedFig8.ProgSizeBounds
import Computational.Proofs.SessionCostedFig8.SizeWSimp
import Computational.Proofs.SessionCostedFig8.CostWEngine
import Computational.Proofs.ReductionDsl.SM.DeliverForge
import Computational.Proofs.ReductionDsl.Fig8SourceCosts
import Computational.Proofs.ReductionDsl.Fig8ExcessCosts
import Computational.Proofs.ReductionDsl.Fig8WeightedParts
import Computational.Proofs.ReductionDsl.SizeBudgetBridge
import Computational.Proofs.ReductionDsl.GRedBoundedOfBounds
import Computational.Proofs.ReductionDsl.CostWBounds
import Computational.Proofs.ReductionDsl.SessionIoFacts
import Computational.Proofs.ReductionDsl.Notation
import Mathlib.Data.Nat.Log
import Computational.Proofs.Tactics.RdslBoundTactic

/-!
# Stage-2 Multi-Session FS-AEAD Atomic Program Bounds (`[B7]` & `[B7] × [B8]`)

Compiles the multi-session `SM.specDF` FS-AEAD reductions (`redFSAuthDFMultiProg`,
`redFSAuthDFMultiBucketProg`, `redFSAuthDFPaperMultiProg`, `redFSAuthDFShiftedPaperMultiProg`,
`redFSAuthDFShiftedDir2PaperMultiProg`, and `redFSAuthDFPaperMultiBucketProg`) via
`BundlesMultiFs.compileFsMultiDFAtomic` and proves `GRedBounded` within `ratchetCostBudget q qep`.
-/

namespace Computational.Proofs.SessionCostedFig8.DFProgFsStage2Bounds

open Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs (
  coinBranchRed coinBranchRed_compCostW coinBranchRed_totalQueries_le
  coinBranchRed_compSizeW coinBranchRed_compListMNodes coinBranchRed_compQueryCount
  ckaCoinBranchDFRed redFSAuthDFMultiAtomicProg redFSAuthDFMultiBucketAtomicProg
  redFSAuthDFPaperMultiAtomicProg redFSAuthDFShiftedPaperMultiAtomicProg
  redFSAuthDFShiftedDir2PaperMultiAtomicProg redFSAuthDFCasePaperMultiAtomicProg
  redFSAuthDFPaperMultiBucketAtomicProg)

public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open OracleSpec OracleComp
open _root_.CryptoGames (Party)
open _root_.CryptoGames.SM.Construction (Header Mode healEpoch redFSAuthDFMultiProg
  redFSAuthDFMultiBucketProg redFSAuthDFPaperMultiProg
  redFSAuthDFPaperMultiBucketModeProg redFSAuthDFPaperMultiBucketProgGen
  redFSAuthDFPaperMultiBucketModeProgGen fsaeadMultiHeaderAdIface
  bucketParAuthCfgEC bucketParPaperAuthCfgEC
  fsMultiHsTy fsMultiVpTy fsMultiEsTy fsMultiDFBucketHsTy fsMultiDFBucketEsTy
  fsTableEntryTy fsTransEntryTy tableLookupE lookupMultiFC regSessMultiE regSessOptMultiE
  rootFSMultiC fsTransFindE fsTransFilterE unliftMultiVRE anyExtMultiDFVRE
  hooksFSMultiC hooksFSMultiDFC initFSMultiEStateC finishFSMultiE fsMultiHsLfWin
  validGuessBucketParPaperE lookupMultiDFBucketFC regSessMultiDFBucketE regSessOptMultiDFBucketE
  rootFSMultiDFBucketC postLeakDFBucketE rootFSMultiDFBucketPaperC
  fsMultiDFBucketRevealC fsMultiDFBucketPaperStartRecvC
  hooksFSMultiDFBucketC hooksFSMultiDFBucketPaperC
  initFSMultiDFBucketEStateC initFSMultiDFBucketPaperEStateC
  fsMultiDFBucketModeRevealC fsMultiDFBucketPaperModeStartRecvC
  hooksFSMultiDFBucketPaperModeC fsMultiDFBucketCommitC bucketModeHandleDFPaperC
  initFSMultiDFBucketPaperEStateC_queries redFSAuthDFMultiProg_totalQueries
  redFSAuthDFPaperMultiProg_totalQueries redFSAuthDFMultiBucketProg_totalQueries
  redFSAuthDFPaperMultiBucketModeProg_totalQueries
  fsMultiStartSendC fsMultiStartRecvC fsMultiFsSendC fsMultiFsRecvC fsMultiCommitC fsMultiRevealC
  initFSMultiDFEStateC rootFSMultiDFC lookupMultiDFFC finishFSMultiDFE
  fsMultiDFStartSendC fsMultiDFStartRecvC fsMultiDFFsSendC fsMultiDFFsRecvC
  fsMultiDFCommitC fsMultiDFRevealC
  fsMultiDFBucketStartSendC fsMultiDFBucketStartRecvC fsMultiDFBucketFsSendC fsMultiDFBucketFsRecvC
  fsMultiDFBucketPaperStartSendC fsMultiDFBucketPaperMainStartRecvC fsMultiDFBucketPaperFsRecvC
  fsMultiDFBucketForgedHdrRevealC rangeListC)
open _root_.CryptoGames.SM.Engine (HooksC ConfigEC Policy cGsTy esTy cRecTy optNatLit
  modeCfgEC transmitEC challEC corrEC deliverEC injectEC deliverForgeEC
  implEC implECDF implECDFPaper implECShiftedPaperGen implECDFShiftedPaperGen
  deliverForgeECGen injectECGen corrECShiftedPaper vSendC authOutE
  leakDoomE corrDoomE cGsLeaks cGsEpoch esH implECPaper corrECPaper injectECB1 deliverForgeECB1
  vSendStep1C vRecvC vRecvStep1C commitEC corrECShiftedPaper_cost_le injectECB1_cost_le_injectEC)
open _root_.ReductionDsl (Sig Ops Ty Expr Comp Iface GameCodec CostedReduction bits bits_le_succ)
open scoped Computational.Proofs.ReductionDsl.Notation
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
local notation "Bytes" => List (BitVec 8)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun CKASamp)
open _root_.CryptoGames.PRFPRNG (FSHdrTag prngSMCodecDF)
open _root_.CryptoGames.FSAEAD (RatchetSenderState RatchetReceiverState)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart LibsignalCiphertextWithSalt32)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C)
open _root_.CryptoVerification.LibsignalSession (GRedBounded ratchetCostBudget)
open Computational.Proofs.SessionCostedFig8.Bundles (ckaOpS ckaSampS exprSizeW compSizeW)
open Computational.Proofs.SessionCostedFig8.BundlesCompilers (fig8CkaOpsShallow)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFs (compileFsMultiDFAtomic
  compileFsMultiDFAtomic_gRedBounded)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (fsMultiQueryC fsMultiQueryS
  fsMultiQueryC_cs fsMultiQueryC_tr fsMultiQueryC_ch fsMultiQueryC_dl fsMultiQueryC_ij
  fsMultiQueryS_apply compListMNodes compQueryCount)
open Computational.Proofs.SessionCostedFig8.DFProgBucketBounds (dummyFsStage2AtomicProg
  dummyFsStage2AtomicProg_gRedBounded cEpMgmtE_any_cost_le vSendC_any_cost_le cRecordE_any_cost_le
  deliverEC_any_cost_le deliverEC_any_excessUB_le injectEC_anyCfg_cost_le
  injectEC_anyCfg_excessUB_le deliverForgeEC_anyCfg_cost_le deliverForgeEC_anyCfg_excessUB_le
  deliverEC_any_sizeW_le injectEC_anyCfg_sizeW_le deliverForgeEC_anyCfg_sizeW_le
  cCorrAllowedE_cost_le cCorrAllowedPaperE_cost_le cAfterCorrE_cost_le corrAllowedChoiceE
  bucketHandleC)
open Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2 (
  redFSAuthDFShiftedPaperMultiGenProg redFSAuthDFShiftedPaperMultiProg
  redFSAuthDFShiftedDir2PaperMultiProg)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (exprCostW compCostW)
open Computational.Proofs.ReductionDsl.Fig8SourceCosts (HooksCostBounded authOutE_cost_le
  bits_le_bits_qep_add bits_succ_le cGsEpoch_cost modeCfgEC_injectFullE_cost_le pGet_cost
  v0_cost v1_cost v2_cost v3_cost)
open Computational.Proofs.ReductionDsl.Fig8ExcessCosts (HooksExcessBounded ckaOpC ckaSampC
  compCostW_le_cost_add_excessUB compExcessUB corrDoomE_excessUB exprExcessUB
  modeCfgEC_challMsgE_excessUB modeCfgEC_challOKE_excessUB modeCfgEC_injectFullE_excessUB
  optNatLit_excessUB pureEngineExprs_excessUB vSendC_excessUB_le)
open Computational.Proofs.ReductionDsl.Fig8WeightedParts (fig8AtomicStepBound compCostW_le_of_parts
  bits_le_add_one)
open Computational.Proofs.SessionCostedFig8.ProgSizeBounds (HooksSizeBounded
  bits_zero implEC_sizeW_le pureEngineExprs_sizeW_le)
open Computational.Proofs.ReductionDsl.SizeBudgetBridge (bits_mono)
open Computational.Proofs.SessionCostedFig8.CostWEngine (compCostW_bind_le compCostW_caseSum_le)
open Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper (corrECShifted_cost_le_corrEC
  transmitEC_cost_2_eq_3 challEC_cost_2_eq_3 deliverForgeECGen_cost_le deliverForgeECGen_excessUB_le
  corrECShiftedPaper_excessUB_eq injectECGen_excessUB_eq)

/-! ### 0. Generic Cost/Arithmetic Helpers -/

private theorem bind_ret_bucketInit_compCostW_le {S' : Sig} {O' : Ops S'} {ι : Type}
    {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S' TSpec} {opC : O'.Op → ℕ} {sC : I'.smp.Samp → ℕ}
    {qC : I'.Tag → ℕ} {σ : Ty S'} (c : Comp O' I' [.unit] σ) {A B : ℕ}
    (hC : c.cost ≤ A) (hE : compExcessUB opC sC qC c ≤ B) :
    compCostW opC sC qC (Comp.bind c (Comp.ret (.pair .unit (.pair .v0 (.none (t := .nat)))))) ≤
      A + 8 + B :=
  (compCostW_le_cost_add_excessUB opC sC qC _).trans
    (Nat.add_le_add (by simp only [Comp.cost, Expr.cost, v0_cost]; omega) (by rdsl_excess_le))

private theorem bind_ret_bucketInit_compSizeW_le {S' : Sig} {O' : Ops S'} {ι : Type}
    {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S' TSpec} {opS : O'.Op → ℕ} {sS : I'.smp.Samp → ℕ}
    {qS : I'.Tag → ℕ} {σ : Ty S'} (c : Comp O' I' [.unit] σ) {A : ℕ}
    (hS : compSizeW opS sS qS c ≤ A) :
    compSizeW opS sS qS (Comp.bind c (Comp.ret (.pair .unit (.pair .v0 (.none (t := .nat)))))) ≤
      A + 10 := by
  rdsl_sizeW_le

private theorem outer_df_compCostW_le {S' : Sig} {O' : Ops S'} {ι : Type}
    {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S' TSpec}
    (opC : O'.Op → ℕ) (sC : I'.smp.Samp → ℕ) (qC : I'.Tag → ℕ)
    {esT smqT dfqT rT1 rT2 outT : Ty S'}
    (c1 : Comp O' I' [smqT, .prod esT (.sum smqT dfqT), esT, .sum smqT dfqT] rT1)
    (k1 : Comp O' I' [rT1, smqT, .prod esT (.sum smqT dfqT), esT, .sum smqT dfqT] outT)
    (c2 : Comp O' I' [dfqT, .prod esT (.sum smqT dfqT), esT, .sum smqT dfqT] rT2)
    (k2 : Comp O' I' [rT2, dfqT, .prod esT (.sum smqT dfqT), esT, .sum smqT dfqT] outT)
    {w1 w2 : ℕ} (hw1 : compCostW opC sC qC c1 ≤ w1) (hk1 : compCostW opC sC qC k1 ≤ 15)
    (hw2 : compCostW opC sC qC c2 ≤ w2) (hk2 : compCostW opC sC qC k2 ≤ 15) :
    compCostW opC sC qC
      (.bind (.ret (.pair .v0 .v1)) (.caseSum (.snd .v0) (.bind c1 k1) (.bind c2 k2))) ≤
      max w1 w2 + 30 := by
  let M := max w1 w2
  refine (compCostW_bind_le _ _ 6 (M + 22) (by rdsl_costW_le)
    (le_trans (compCostW_caseSum_le _ _ _ 5 (M + 16) (by rdsl_costW_le)
      ((compCostW_bind_le _ _ M 15 (hw1.trans (Nat.le_max_left _ _)) hk1).trans (by omega))
      ((compCostW_bind_le _ _ M 15 (hw2.trans (Nat.le_max_right _ _)) hk2).trans (by omega)))
      (by omega))).trans (by dsimp only [M]; omega)

private theorem implEC_skeleton_compCostW_le {S' : Sig} {O' : Ops S'} {ι : Type}
    {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S' TSpec}
    {opC : O'.Op → ℕ} {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ}
    {Γ' : List (Ty S')} {esT trQ chQ dlQ ijQ crQ r1 r2 r3 r4 r5 outT : Ty S'}
    {es : Expr O' Γ' esT} {q : Expr O' Γ' (.sum (.sum (.sum (.sum trQ chQ) dlQ) ijQ) crQ)}
    {c1 : Comp O' I' _ r1} {k1 : Comp O' I' _ outT} {c2 : Comp O' I' _ r2} {k2 : Comp O' I' _ outT}
    {c3 : Comp O' I' _ r3} {k3 : Comp O' I' _ outT} {c4 : Comp O' I' _ r4} {k4 : Comp O' I' _ outT}
    {c5 : Comp O' I' _ r5} {k5 : Comp O' I' _ outT} {M : ℕ}
    (hes : exprCostW opC es ≤ 10) (hq : exprCostW opC q ≤ 10)
    (h1 : compCostW opC sC qC c1 ≤ M) (hk1 : compCostW opC sC qC k1 ≤ 15)
    (h2 : compCostW opC sC qC c2 ≤ M) (hk2 : compCostW opC sC qC k2 ≤ 15)
    (h3 : compCostW opC sC qC c3 ≤ M) (hk3 : compCostW opC sC qC k3 ≤ 15)
    (h4 : compCostW opC sC qC c4 ≤ M) (hk4 : compCostW opC sC qC k4 ≤ 15)
    (h5 : compCostW opC sC qC c5 ≤ M) (hk5 : compCostW opC sC qC k5 ≤ 15) :
    compCostW opC sC qC
      (.bind (.ret (.pair es q))
        (.caseSum (.snd .v0)
          (.caseSum .v0 (.caseSum .v0 (.caseSum .v0 (.bind c1 k1) (.bind c2 k2)) (.bind c3 k3))
            (.bind c4 k4)) (.bind c5 k5))) ≤ M + 130 :=
  (compCostW_bind_le _ _ 26 (M + 100) (by rdsl_costW_le)
    (le_trans (compCostW_caseSum_le _ _ _ 5 (M + 80) (by rdsl_costW_le)
      (le_trans (compCostW_caseSum_le _ _ _ 5 (M + 60) (by rdsl_costW_le)
        (le_trans (compCostW_caseSum_le _ _ _ 5 (M + 40) (by rdsl_costW_le)
          (le_trans (compCostW_caseSum_le _ _ _ 5 (M + 20) (by rdsl_costW_le)
            ((compCostW_bind_le _ _ M 15 h1 hk1).trans (by omega))
            ((compCostW_bind_le _ _ M 15 h2 hk2).trans (by omega))) (by omega))
          ((compCostW_bind_le _ _ M 15 h3 hk3).trans (by omega))) (by omega))
        ((compCostW_bind_le _ _ M 15 h4 hk4).trans (by omega))) (by omega))
      ((compCostW_bind_le _ _ M 15 h5 hk5).trans (by omega))) (by omega))).trans (by omega)

private theorem caseSum6_bind_ret_compCostW_le {S' : Sig} {O' : Ops S'} {ι : Type}
    {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S' TSpec}
    {opC : O'.Op → ℕ} {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ}
    {Γ' : List (Ty S')} {a b1 b2 b3 b4 b5 b6 r : Ty S'} {e0 : Expr O' Γ' a}
    {s0 : Expr O' (a :: Γ') (.sum (.sum (.sum (.sum (.sum b1 b2) b3) b4) b5) b6)}
    {c1 c2 c3 c4 c5 c6 : Comp O' I' _ r} {M : ℕ}
    (he0 : exprCostW opC e0 ≤ 10) (hs0 : exprCostW opC s0 ≤ 5)
    (h1 : compCostW opC sC qC c1 ≤ M) (h2 : compCostW opC sC qC c2 ≤ M)
    (h3 : compCostW opC sC qC c3 ≤ M) (h4 : compCostW opC sC qC c4 ≤ M)
    (h5 : compCostW opC sC qC c5 ≤ M) (h6 : compCostW opC sC qC c6 ≤ M) :
    compCostW opC sC qC
      (.bind (.ret e0)
        (.caseSum s0 (.caseSum .v0 (.caseSum .v0 (.caseSum .v0 (.caseSum .v0 c1 c2) c3) c4) c5) c6)) ≤
      M + 62 :=
  (compCostW_bind_le _ _ 11 (M + 50) (by simp only [compCostW]; omega)
    ((compCostW_caseSum_le _ _ _ 5 (M + 40) hs0
      ((compCostW_caseSum_le _ _ _ 2 (M + 35) (by rdsl_ub!)
        ((compCostW_caseSum_le _ _ _ 2 (M + 30) (by rdsl_ub!)
          ((compCostW_caseSum_le _ _ _ 2 (M + 25) (by rdsl_ub!)
            ((compCostW_caseSum_le _ _ _ 2 (M + 20) (by rdsl_ub!)
              (h1.trans (by omega)) (h2.trans (by omega))).trans (by omega))
            (h3.trans (by omega))).trans (by omega))
          (h4.trans (by omega))).trans (by omega))
        (h5.trans (by omega))).trans (by omega))
      (h6.trans (by omega))).trans (by omega))).trans (by omega)

private theorem fsMultiQueryC_bounds_all (qep qR B0 : ℕ) :
    fsMultiQueryC qep qR B0 .cs ≤ 50000 + 6 * bits (qep + 1) + 1500 * qR + 10 * B0 ∧
    fsMultiQueryC qep qR B0 .tr ≤ 2000000 + 6 * bits (qep + 1) + 1500 * qR + 10 * B0 ∧
    fsMultiQueryC qep qR B0 .ch ≤ 2000000 + 6 * bits (qep + 1) + 1500 * qR + 10 * B0 ∧
    fsMultiQueryC qep qR B0 .dl ≤ 3500000 + 6 * bits (qep + 1) + 2500 * qR + 10 * B0 ∧
    fsMultiQueryC qep qR B0 .ij ≤ 3500000 + 6 * bits (qep + 1) + 2500 * qR + 10 * B0 := by
  rw [fsMultiQueryC_cs, fsMultiQueryC_tr, fsMultiQueryC_ch, fsMultiQueryC_dl, fsMultiQueryC_ij]
  exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩

private theorem bits_le_bits_succ_add15 {x q : ℕ} (hx : x ≤ 32768 * (q + 1)) :
    bits x ≤ bits (q + 1) + 15 := by
  by_cases hx0 : x = 0
  · subst hx0; rw [bits_zero]; omega
  · unfold _root_.ReductionDsl.bits
    by_contra hlt
    have hp1 := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show Nat.log 2 (q + 1) + 16 ≤ Nat.log 2 x by omega)
    have hp2 := Nat.pow_log_le_self 2 hx0
    have hp3 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (q + 1)
    have hp4 : 2 ^ (Nat.log 2 (q + 1) + 16) = 2 ^ (Nat.log 2 (q + 1) + 1) * 32768 := by
      rw [show Nat.log 2 (q + 1) + 16 = (Nat.log 2 (q + 1) + 1) + 15 by omega, Nat.pow_add]
    omega

private theorem bits_add_le_add (n : ℕ) : ∀ k, bits (n + k) ≤ bits n + k
  | 0 => le_rfl
  | k + 1 => (bits_succ_le (n + k)).trans (by have := bits_add_le_add n k; omega)

private theorem healEpoch_le_add2 {tL : Option ℕ} {m : ℕ} (h : tL.getD 0 ≤ m) :
    healEpoch tL ≤ m + 2 := by
  cases tL <;> simp [healEpoch] at h ⊢
  omega

private theorem le_fig8AtomicStepBound_linear (q qepC B0 X : ℕ)
    (hB0 : B0 = (q + 1) * (maxForwardJumps + 1))
    (h : X ≤ 100000 * (q + 1) + 120 * B0 + 200 * bits qepC + 25000000) :
    X ≤ fig8AtomicStepBound q qepC := by
  unfold fig8AtomicStepBound
  dsimp only
  subst hB0
  omega

private theorem two_mul_bits_succ_add25_le_ratchet (q qep : ℕ) :
    2 * bits (q + 1) + 25 ≤ bits (ratchetCostBudget q qep) := by
  have hpow : 2 ^ Nat.log 2 (q + 1) ≤ q + 1 := Nat.pow_log_le_self 2 (by omega)
  have hsq : 2 ^ (2 * Nat.log 2 (q + 1) + 26) ≤ ratchetCostBudget q qep := by
    unfold ratchetCostBudget maxForwardJumps
    have hexp : 2 ^ (2 * Nat.log 2 (q + 1) + 26) =
        2 ^ 12 * ((2 ^ Nat.log 2 (q + 1)) ^ 2) * 16384 := by
      rw [show 2 * Nat.log 2 (q + 1) + 26 = 2 * Nat.log 2 (q + 1) + 12 + 14 by omega,
        Nat.pow_add, Nat.pow_add, Nat.mul_comm 2 (Nat.log 2 (q + 1)), Nat.pow_mul]
      ring
    rw [hexp]
    have hpow2 : (2 ^ Nat.log 2 (q + 1)) ^ 2 ≤ (q + 1) ^ 2 := by
      rw [Nat.pow_two, Nat.pow_two]
      exact Nat.mul_le_mul hpow hpow
    exact Nat.mul_le_mul (Nat.mul_le_mul_left (2 ^ 12) hpow2) (by omega)
  have hlog := Nat.le_log_of_pow_le (by omega) hsq
  unfold _root_.ReductionDsl.bits
  omega

private theorem le_size_bound_of_bR {X q qepC : ℕ}
    (h : ∀ bR, 2 * bits (q + 1) + 25 ≤ bR → X ≤ 1400000 + 810 * bR) :
    X ≤ 1400000 + 810 * bits (ratchetCostBudget q qepC) :=
  h (bits (ratchetCostBudget q qepC)) (two_mul_bits_succ_add25_le_ratchet q qepC)

private theorem bucket_bit_facts {q qepC qR : ℕ} {tL : Option ℕ}
    (hqepC : qepC ≤ q + 11) (htL : ∀ x, tL = some x → x ≤ qepC + 3) (hqR : qR ≤ 2 * q + 2) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    bits (tL.getD 0) ≤ bits qepC + 3 ∧ bits (healEpoch tL) ≤ bits qepC + 5 ∧
    bits B0 ≤ bits (q + 1) + 15 ∧ bits (qepC + qR + B0 + 1) ≤ bits (q + 1) + 15 ∧
    bits (qepC + 1) ≤ bits (q + 1) + 11 ∧ bits (tL.getD 0) ≤ bits (q + 1) + 13 ∧
    bits (healEpoch tL) ≤ bits (q + 1) + 16 ∧ bits qepC ≤ bits (q + 1) + 11 := by
  intro B0
  have hmfj : maxForwardJumps = 25000 := rfl
  have htL0 : tL.getD 0 ≤ qepC + 3 := by cases tL with | none => simp | some x => exact htL x rfl
  have hhe0 : healEpoch tL ≤ qepC + 5 := (healEpoch_le_add2 htL0).trans (by omega)
  refine ⟨(bits_mono htL0).trans (bits_add_le_add qepC 3),
    (bits_mono hhe0).trans (bits_add_le_add qepC 5),
    bits_le_bits_succ_add15 (by dsimp only [B0]; rw [hmfj]; omega),
    bits_le_bits_succ_add15 (by dsimp only [B0]; rw [hmfj]; omega),
    (bits_mono (by omega : qepC + 1 ≤ (q + 1) + 11)).trans (bits_add_le_add (q + 1) 11),
    (bits_mono (by omega : tL.getD 0 ≤ (q + 1) + 13)).trans (bits_add_le_add (q + 1) 13),
    (bits_mono (by omega : healEpoch tL ≤ (q + 1) + 16)).trans (bits_add_le_add (q + 1) 16),
    (bits_mono (by omega : qepC ≤ (q + 1) + 11)).trans (bits_add_le_add (q + 1) 11)⟩

private theorem df_multi_step_arith
    (q qepC l : ℕ) (moHk mo : Mode)
    (htStarHk : moHk.tStar ≤ qepC + 3) (htLHk : moHk.tL.getD 0 ≤ qepC + 3)
    (htStar : mo.tStar ≤ qepC + 3) (htL : mo.tL.getD 0 ≤ qepC + 3) (hl : l ≤ qepC + 3) :
    let L := q + 1
    let B0 := (q + 1) * (maxForwardJumps + 1)
    let H := 1400 * L + 2 * bits moHk.tStar + 2 * bits moHk.tH + (B0 + 1) + 3000
    let Ho := 3350 * L + 6 * bits (qepC + 1) + 10 * B0 + 53000
    let Hs := 9000 * L + 18 * bits (qepC + 1) + 30 * B0 + 4820000
    let Hr := 14000 * L + 18 * bits (qepC + 1) + 50 * B0 + 3 * bits B0 + 9800000
    let w1 := 3 * H + 2 * Ho + Hs + Hr + 18500 * L +
      L * (bits (mo.tL.getD 0) + 2 * bits mo.tStar + 40) +
      2 * (maxForwardJumps + 1) + 5 * bits qepC + bits (mo.tL.getD 0) +
      9 * bits mo.tStar + 72 * bits l + bits mo.tStar + 41000
    let w2 := 3 * H + 2 * Ho + Hr + 1150 * L + bits qepC + 2 * bits mo.tStar + 7200
    max w1 w2 + 30 + 200000 ≤ fig8AtomicStepBound q qepC := by
  intro L B0 H Ho Hs Hr w1 w2
  have hL : L = q + 1 := rfl
  have hB0 : B0 = (q + 1) * (maxForwardJumps + 1) := rfl
  have hH_def : H = 1400 * L + 2 * bits moHk.tStar + 2 * bits moHk.tH + (B0 + 1) + 3000 := rfl
  have hHo_def : Ho = 3350 * L + 6 * bits (qepC + 1) + 10 * B0 + 53000 := rfl
  have hHs_def : Hs = 9000 * L + 18 * bits (qepC + 1) + 30 * B0 + 4820000 := rfl
  have hHr_def : Hr = 14000 * L + 18 * bits (qepC + 1) + 50 * B0 + 3 * bits B0 + 9800000 := rfl
  have hw1_def : w1 = 3 * H + 2 * Ho + Hs + Hr + 18500 * L +
      L * (bits (mo.tL.getD 0) + 2 * bits mo.tStar + 40) +
      2 * (maxForwardJumps + 1) + 5 * bits qepC + bits (mo.tL.getD 0) +
      9 * bits mo.tStar + 72 * bits l + bits mo.tStar + 41000 := rfl
  have hw2_def : w2 = 3 * H + 2 * Ho + Hr + 1150 * L + bits qepC + 2 * bits mo.tStar + 7200 := rfl
  clear_value L B0 H Ho Hs Hr w1 w2
  have hw2 : w2 ≤ w1 := by rw [hw1_def, hw2_def]; omega
  rw [Nat.max_eq_left hw2]
  have hfig : fig8AtomicStepBound q qepC =
      100000 * L + L * (3 * bits qepC + 60) + 120 * B0 + 200 * bits qepC + 25000000 := by
    unfold fig8AtomicStepBound
    dsimp only
    rw [← hB0, ← hL]
  rw [hfig]
  have htHHk7 : moHk.tH ≤ qepC + 7 := (healEpoch_le_add2 htLHk).trans (by omega)
  have hbtStarHk := bits_le_bits_qep_add (show moHk.tStar ≤ qepC + 7 by omega)
  have hbtHHk := bits_le_bits_qep_add htHHk7
  have hbtStar := bits_le_bits_qep_add (show mo.tStar ≤ qepC + 7 by omega)
  have hbtL := bits_le_bits_qep_add (show mo.tL.getD 0 ≤ qepC + 7 by omega)
  have hbl := bits_le_bits_qep_add (show l ≤ qepC + 7 by omega)
  have hbq1 := bits_succ_le qepC
  have hbB0 := bits_le_add_one B0
  have hmfj_le : maxForwardJumps + 1 ≤ B0 := by
    rw [hB0]
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos q)
  have hmul : L * (bits (mo.tL.getD 0) + 2 * bits mo.tStar + 40) ≤ L * (3 * bits qepC + 60) :=
    Nat.mul_le_mul_left L (by omega)
  rw [hw1_def, hH_def, hHo_def, hHs_def, hHr_def]
  clear hL hB0 hH_def hHo_def hHs_def hHr_def hw1_def hw2_def hw2 hfig
  generalize L * (bits (mo.tL.getD 0) + 2 * bits mo.tStar + 40) = Llhs at hmul ⊢
  generalize L * (3 * bits qepC + 60) = Lbq at hmul ⊢
  generalize bits B0 = bB0 at hbB0 ⊢
  generalize maxForwardJumps + 1 = mfj1 at hmfj_le ⊢
  generalize bits (qepC + 1) = bq1 at hbq1 ⊢
  generalize bits moHk.tStar = bsHk at hbtStarHk ⊢
  generalize bits moHk.tH = bhHk at hbtHHk ⊢
  generalize bits mo.tStar = bs at hbtStar ⊢
  generalize bits (mo.tL.getD 0) = btL at hbtL ⊢
  generalize bits l = blv at hbl ⊢
  generalize bits qepC = bq at hbq1 hbtStarHk hbtHHk hbtStar hbtL hbl ⊢
  omega

section MultiFsAllBounds

set_option linter.unusedSimpArgs false
set_option maxRecDepth 200000

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}
  {ckaInitA ckaInitB : KC → Γ} {ckaSend : Γ → CCoins → Γ × T × I} {ckaReceive : Γ → T → Γ × I}
  {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → SS} {fsInitReceiver : K → RS}
  {fsSend : SS → Header T → M → SS × E} {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
  {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
  {lam : I} {defaultE : E}
  {sampKR : ProbComp KR} {sampKC : ProbComp KC} {sampCCoins : ProbComp CCoins}
  {sampI : ProbComp I} {sampK : ProbComp K}

local notation "S_cka" => _root_.CryptoGames.CKA.ckaSig KC Γ CCoins T I KR RSt K SS RS M E
local notation "OO_cka" =>
  _root_.CryptoGames.CKA.ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE
local notation "mHsTy" => fsMultiHsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "mVpTy" => fsMultiVpTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "mEsTy" => fsMultiEsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "mbHsTy" => fsMultiDFBucketHsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "mbEsTy" => fsMultiDFBucketEsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "hdrT" => _root_.CryptoGames.CKA.ckaHdrTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "hdrCtT" => _root_.CryptoGames.CKA.ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "smqT" => _root_.CryptoGames.CKA.ckaSMQ KC Γ CCoins T I KR RSt K SS RS M E
local notation "smqdfT" => _root_.CryptoGames.CKA.ckaSMQDF KC Γ CCoins T I KR RSt K SS RS M E
local notation "mAdIf" =>
  fsaeadMultiHeaderAdIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI sampK
local notation:max "vpT'" a:arg b:arg c:arg d:arg =>
  @_root_.CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E a b c d

local notation:max "exE" B0:arg e:arg => exprExcessUB (ckaOpC B0) e
local notation:max "szE" B0:arg e:arg => exprSizeW (ckaOpS B0) e
local notation:max "exC" B0:arg qC:arg c:arg => compExcessUB (ckaOpC B0) ckaSampC qC c
local notation:max "szC" B0:arg qS:arg c:arg => compSizeW (ckaOpS B0) ckaSampS qS c

local syntax:max "cka!" ident : term
local syntax:max "ckas!" ident : term
local macro_rules
  | `(cka! $f) =>
    `($f (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend) (ckaReceive := ckaReceive)
      (prngInit := prngInit) (prngUp := prngUp) (fsInitSender := fsInitSender)
      (fsInitReceiver := fsInitReceiver) (fsSend := fsSend) (fsReceive := fsReceive)
      (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE))
  | `(ckas! $f) =>
    `($f (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend) (ckaReceive := ckaReceive)
      (prngInit := prngInit) (prngUp := prngUp) (fsInitSender := fsInitSender)
      (fsInitReceiver := fsInitReceiver) (fsSend := fsSend) (fsReceive := fsReceive)
      (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
      (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK))

/-! ### 1. Tight `compCostW` Bounds on `implECDF` & `implECDFShiftedPaperGen` -/

private theorem optNatLit_bounds (B0 : ℕ) {Γ' : List (Ty S_cka)} (o : Option ℕ) :
    (optNatLit (O' := OO_cka) (Γ' := Γ') o).cost ≤ bits (o.getD 0) + 3 ∧
    exE B0 (optNatLit (O' := OO_cka) (Γ' := Γ') o) ≤ 0 ∧
    szE B0 (optNatLit (O' := OO_cka) (Γ' := Γ') o) ≤ bits (o.getD 0) + 3 := by
  cases o <;>
    simp only [optNatLit, Option.getD, Expr.cost, exprExcessUB, exprSizeW, bits_zero] <;> omega

private theorem leakDoomE_cost_le_priv {O' : Ops S_cka} {vpT : Ty S_cka}
    (L : ℕ) (π : Policy) {Γ'} (g g' : Expr O' Γ' (cGsTy vpT)) :
    (leakDoomE L π g g').cost ≤
      g.cost + g'.cost + L * (bits (π.tL.getD 0) + 2 * bits π.tStar + 40) + 2 * bits π.tStar + 105 := by
  let Γ0 : List (Ty S_cka) := .prod (cGsTy vpT) (cGsTy vpT) :: Γ'
  have hopt : (optNatLit (O' := O') (Γ' := .nat :: Γ0) π.tL).cost ≤ bits (π.tL.getD 0) + 3 := by
    cases π.tL <;> simp only [optNatLit, Option.getD, Expr.cost] <;> omega
  have hmax14 : max 1 4 = 4 := rfl
  have hmax33 : max 3 3 = 3 := rfl
  simp only [leakDoomE, _root_.CryptoGames.SM.orE, _root_.CryptoGames.SM.ltOptE,
    _root_.CryptoGames.SM.leN, _root_.CryptoGames.SM.pGet, cGsLeaks, cGsEpoch,
    Expr.cost, v0_cost, v1_cost, hmax14, hmax33, Nat.reduceAdd]
  have hmul1 := Nat.mul_le_mul_left L
    (show (optNatLit (O' := O') (Γ' := .nat :: Γ0) π.tL).cost +
      1 + 1 + 7 + 1 + (1 + bits π.tStar + 1) + 1 + 1 ≤
      bits (π.tL.getD 0) + bits π.tStar + 20 by omega)
  have hmul2 := Nat.mul_le_mul_left L (show 1 + bits π.tStar + 1 + 1 + 1 ≤ bits π.tStar + 10 by omega)
  have hmul3 : L * (bits (π.tL.getD 0) + bits π.tStar + 20) + L * (bits π.tStar + 10) ≤
      L * (bits (π.tL.getD 0) + 2 * bits π.tStar + 40) := by
    rw [← Nat.left_distrib]
    exact Nat.mul_le_mul_left L (by omega)
  omega

private theorem corrDoomE_cost_le_priv {O' : Ops S_cka} {vpT : Ty S_cka}
    (π : Policy) {Γ'} (g : Expr O' Γ' (cGsTy vpT)) (p : Expr O' Γ' .bool) :
    (corrDoomE π g p).cost ≤
      g.cost + p.cost + (bits (π.tL.getD 0) + 3) + 2 * bits π.tStar + 105 := by
  have hopt : (optNatLit (O' := O') (Γ' := .prod (cGsTy vpT) .bool :: Γ') π.tL).cost ≤
      bits (π.tL.getD 0) + 3 := by
    cases π.tL <;> simp only [optNatLit, Option.getD, Expr.cost] <;> omega
  cases hAuth : π.auth <;>
  · simp only [corrDoomE, hAuth, ↓reduceIte, Bool.false_eq_true, _root_.CryptoGames.SM.boolEq,
      _root_.CryptoGames.SM.ltOptE, _root_.CryptoGames.SM.leN, _root_.CryptoGames.SM.maxN,
      pGet_cost, cGsEpoch_cost, Expr.cost, v0_cost, v1_cost, Nat.reduceAdd]
    omega

private theorem transmitEC_tight_bounds {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT) (H Ho Hs Hr L qep : ℕ) (π : Policy)
    (hhkC : HooksCostBounded hk H) (hhkE : HooksExcessBounded B0 sC qC hk Ho Hs Hr) {Γ'}
    (es : Expr OO_cka Γ' (esTy (vpT' γvT svT ssvT rsvT) hsT))
    (arg : Expr OO_cka Γ' (.prod .bool (.prod (.base .msg) (.opt (.base .ccoins))))) :
    (transmitEC hk L 3 qep π es arg).cost ≤
      es.cost + arg.cost + 2 * H + 70 * L + L * (bits (π.tL.getD 0) + 2 * bits π.tStar + 40) +
        2 * bits π.tStar + 5 * bits qep + 3500 ∧
    compExcessUB (ckaOpC B0) sC qC (transmitEC hk L 3 qep π es arg) ≤
      30 * (exE B0 es + exE B0 arg) + Ho + Hs + 1000 := by
  let vpT := vpT' γvT svT ssvT rsvT
  refine ⟨?_, ?_⟩
  · rdsl_ub! keeping [leakDoomE]
      using [cEpMgmtE_any_cost_le (O' := OO_cka) (vpT := vpT) 3 qep (by omega),
        vSendC_any_cost_le hk H hhkC,
        cRecordE_any_cost_le (O' := OO_cka) (vpT := vpT) L 3 (by omega),
        leakDoomE_cost_le_priv (O' := OO_cka) (vpT := vpT) L π]
  · rdsl_ub! using [vSendC_excessUB_le hk Ho Hs Hr hhkE, optNatLit_excessUB]

private theorem challEC_tight_bounds {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT) (H Ho Hs Hr L qep : ℕ) (mo : Mode)
    (hhkC : HooksCostBounded hk H) (hhkE : HooksExcessBounded B0 sC qC hk Ho Hs Hr) {Γ'}
    (es : Expr OO_cka Γ' (esTy (vpT' γvT svT ssvT rsvT) hsT))
    (arg : Expr OO_cka Γ' (.prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .ccoins)))))) :
    (challEC hk L 3 qep (modeCfgEC OO_cka mo) mo.policy es arg).cost ≤
      es.cost + arg.cost + 2 * H + 70 * L +
        L * (bits (mo.policy.tL.getD 0) + 2 * bits mo.policy.tStar + 40) +
        2 * bits mo.policy.tStar + 7 * bits mo.tStar + 5 * bits qep + 4200 ∧
    compExcessUB (ckaOpC B0) sC qC (challEC hk L 3 qep (modeCfgEC OO_cka mo) mo.policy es arg) ≤
      30 * (exE B0 es + exE B0 arg) + Ho + Hs + 2000 := by
  let vpT := vpT' γvT svT ssvT rsvT
  have hokC : ∀ {Γ0} (e : Expr OO_cka Γ0 .nat), ((modeCfgEC OO_cka mo).challOKE e).cost ≤ e.cost + bits mo.tStar + 6 :=
    fun _ => by cases h : mo.auth <;> simp only [modeCfgEC, h, ↓reduceIte, Bool.false_eq_true, Expr.cost] <;> omega
  have hcmC : ∀ {Γ0} (ep : Expr OO_cka Γ0 .nat) (b : Expr OO_cka Γ0 .bool)
      (m0 m1 : Expr OO_cka Γ0 (.base .msg)),
      ((modeCfgEC OO_cka mo).challMsgE ep b m0 m1).cost ≤ ep.cost + b.cost + m0.cost + m1.cost + 2 * bits mo.tStar + 20 :=
    fun _ _ _ _ => by cases h : mo.auth <;> simp only [modeCfgEC, h, ↓reduceIte, Bool.false_eq_true, Expr.cost] <;> omega
  refine ⟨?_, ?_⟩
  · rdsl_ub! keeping [leakDoomE]
      using [cEpMgmtE_any_cost_le (O' := OO_cka) (vpT := vpT) 3 qep (by omega),
        vSendC_any_cost_le hk H hhkC, cRecordE_any_cost_le (O' := OO_cka) (vpT := vpT) L 3 (by omega),
        leakDoomE_cost_le_priv (O' := OO_cka) (vpT := vpT) L mo.policy, hokC, hcmC]
  · rdsl_ub! using [vSendC_excessUB_le hk Ho Hs Hr hhkE,
      modeCfgEC_challOKE_excessUB (O' := OO_cka) (ckaOpC B0) mo,
      modeCfgEC_challMsgE_excessUB (O' := OO_cka) (ckaOpC B0) mo, optNatLit_excessUB]

private theorem corrEC_tight_bounds {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT) (H Ho Hs Hr L : ℕ) (π : Policy)
    (hhkC : HooksCostBounded hk H) (hhkE : HooksExcessBounded B0 sC qC hk Ho Hs Hr) {Γ'}
    (es : Expr OO_cka Γ' (esTy (vpT' γvT svT ssvT rsvT) hsT)) (p : Expr OO_cka Γ' .bool) :
    (corrEC hk L π es p).cost ≤
      es.cost + p.cost + H + 18500 * L + L * (bits (π.tL.getD 0) + 2 * bits π.tStar + 40) +
        bits (π.tL.getD 0) + 4 * bits π.tStar + 16000 ∧
    compExcessUB (ckaOpC B0) sC qC (corrEC hk L π es p) ≤
      30 * (exE B0 es + exE B0 p) + Ho + 1000 := by
  let vpT := vpT' γvT svT ssvT rsvT
  have hrvC := @hhkC.reveal_le
  have hrvE := @hhkE.reveal_le
  refine ⟨?_, ?_⟩
  · rdsl_ub! keeping [leakDoomE, corrDoomE]
      using [cCorrAllowedE_cost_le (O' := OO_cka) (vpT := vpT) L,
        cAfterCorrE_cost_le (O' := OO_cka) (vpT := vpT) L,
        leakDoomE_cost_le_priv (O' := OO_cka) (vpT := vpT) L π,
        corrDoomE_cost_le_priv (O' := OO_cka) (vpT := vpT) π, hrvC]
  · rdsl_ub! using [corrDoomE_excessUB (O' := OO_cka) (ckaOpC B0) π, hrvE, optNatLit_excessUB]

private theorem implEC_or_shifted_tight_compCostW_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (shifted b1 : Bool) (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT)
    (H Ho Hs Hr L l Δ qep maxSkip tStar : ℕ) (mo : Mode)
    (hbΔ : (b1 = false ∧ Δ = 3) ∨ (b1 = true ∧ Δ = 2))
    (hhkC : HooksCostBounded hk H) (hhkE : HooksExcessBounded B0 sC qC hk Ho Hs Hr) {Γ'}
    (es : Expr OO_cka Γ' (esTy (vpT' γvT svT ssvT rsvT) hsT)) (q : Expr OO_cka Γ' smqT)
    (hes : exprCostW (ckaOpC B0) es ≤ 10) (hq : exprCostW (ckaOpC B0) q ≤ 10) :
    compCostW (ckaOpC B0) sC qC
      (cond shifted
        (implECShiftedPaperGen b1 hk L l Δ qep maxSkip tStar (modeCfgEC OO_cka mo) mo.policy es q)
        (implEC hk L 3 qep maxSkip (modeCfgEC OO_cka mo) mo.policy es q)) ≤
      3 * H + 2 * Ho + Hs + Hr + 18500 * L + L * (bits (mo.tL.getD 0) + 2 * bits mo.tStar + 40) +
        2 * (maxSkip + 1) + 5 * bits qep + bits (mo.tL.getD 0) + 9 * bits mo.tStar +
        72 * bits l + bits tStar + 41000 := by
  let vpT := vpT' γvT svT ssvT rsvT
  let esT := esTy vpT hsT
  let trQ : Ty S_cka := .prod .bool (.prod (.base .msg) (.opt (.base .ccoins)))
  let chQ : Ty S_cka := .prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .ccoins))))
  let dlQ : Ty S_cka := .prod .bool hdrCtT
  let Γ_base : List (Ty S_cka) := .prod esT smqT :: Γ'
  let Γ_cr : List (Ty S_cka) := .bool :: Γ_base
  let Γ_s1 : List (Ty S_cka) := .sum (.sum (.sum trQ chQ) dlQ) dlQ :: Γ_base
  let Γ_ij : List (Ty S_cka) := dlQ :: Γ_s1
  let Γ_s2 : List (Ty S_cka) := .sum (.sum trQ chQ) dlQ :: Γ_s1
  let Γ_dl : List (Ty S_cka) := dlQ :: Γ_s2
  let Γ_s3 : List (Ty S_cka) := .sum trQ chQ :: Γ_s2
  let Γ_tr : List (Ty S_cka) := trQ :: Γ_s3
  let Γ_ch : List (Ty S_cka) := chQ :: Γ_s3
  let cfg := modeCfgEC OO_cka mo
  let M := 3 * H + 2 * Ho + Hs + Hr + 18500 * L +
    L * (bits (mo.tL.getD 0) + 2 * bits mo.tStar + 40) +
    2 * (maxSkip + 1) + 5 * bits qep + bits (mo.tL.getD 0) + 9 * bits mo.tStar +
    72 * bits l + bits tStar + 40000
  have hpolL : mo.policy.tL = mo.tL := rfl
  have hpolS : mo.policy.tStar = mo.tStar := rfl
  obtain ⟨htrC3, htrE3⟩ := transmitEC_tight_bounds hk H Ho Hs Hr L qep mo.policy hhkC hhkE (Γ' := Γ_tr) (.fst .v4) .v0
  obtain ⟨hchC3, hchE3⟩ := challEC_tight_bounds hk H Ho Hs Hr L qep mo hhkC hhkE (Γ' := Γ_ch) (.fst .v4) .v0
  have hdlC := deliverEC_any_cost_le hk H L maxSkip cfg hhkC (Γ' := Γ_dl) (.fst .v3) .v0
  have hdlE := deliverEC_any_excessUB_le hk Ho Hs Hr L maxSkip cfg hhkE (Γ' := Γ_dl) (.fst .v3) .v0
  have hijC3 := injectEC_anyCfg_cost_le hk H L 3 qep (bits mo.tStar + 6) (by omega) cfg
    (fun e => (modeCfgEC_injectFullE_cost_le (O' := OO_cka) mo e).trans (by omega)) hhkC (Γ' := Γ_ij) (.fst .v2) .v0
  have hijE3 := injectEC_anyCfg_excessUB_le hk Ho Hs Hr L 3 qep cfg
    (fun e => by have := modeCfgEC_injectFullE_excessUB (O' := OO_cka) (ckaOpC B0) mo e; dsimp only [cfg]; omega)
    hhkE (Γ' := Γ_ij) (.fst .v2) .v0
  obtain ⟨hcrC3, hcrE3⟩ := corrEC_tight_bounds hk H Ho Hs Hr L mo.policy hhkC hhkE (Γ' := Γ_cr) (.fst .v1) .v0
  simp only [hpolL, hpolS, v0_cost, v1_cost, v2_cost, v3_cost, Expr.v4, Expr.cost,
    Nat.reduceAdd] at htrC3 hchC3 hdlC hijC3 hcrC3
  simp only [rdsl_excess, Nat.add_zero, Nat.mul_zero, Nat.zero_add] at htrE3 hchE3 hdlE hijE3 hcrE3
  cases shifted <;> dsimp only [cond]
  · dsimp only [implEC]
    refine (implEC_skeleton_compCostW_le (M := M) hes hq
      (compCostW_le_of_parts htrC3 htrE3 (by dsimp only [M]; omega)) (by rdsl_costW_le)
      (compCostW_le_of_parts hchC3 hchE3 (by dsimp only [M]; omega)) (by rdsl_costW_le)
      (compCostW_le_of_parts hdlC hdlE (by dsimp only [M]; omega)) (by rdsl_costW_le)
      (compCostW_le_of_parts hijC3 hijE3 (by dsimp only [M]; omega)) (by rdsl_costW_le)
      (compCostW_le_of_parts hcrC3 hcrE3 (by dsimp only [M]; omega)) (by rdsl_costW_le)).trans
      (by dsimp only [M]; omega)
  · have hcrC0 := corrECShiftedPaper_cost_le hk L l mo.policy (Γ' := Γ_cr) (.fst .v1) .v0
    have hcrC1 := corrECShifted_cost_le_corrEC hk L l mo.policy (Γ' := Γ_cr) (.fst .v1) .v0
    have hcrE := corrECShiftedPaper_excessUB_eq (B0 := B0) (sC := sC) (qC := qC) hk L l mo.policy (Γ' := Γ_cr) (.fst .v1) .v0
    have hijE := injectECGen_excessUB_eq (B0 := B0) (sC := sC) (qC := qC) b1 hk L Δ qep tStar cfg (Γ' := Γ_ij) (.fst .v2) .v0
    have ⟨htrC, hchC, hijC⟩ :
        (transmitEC hk L Δ qep mo.policy (Γ' := Γ_tr) (.fst .v4) .v0).cost ≤
          (transmitEC hk L 3 qep mo.policy (Γ' := Γ_tr) (.fst .v4) .v0).cost ∧
        (challEC hk L Δ qep cfg mo.policy (Γ' := Γ_ch) (.fst .v4) .v0).cost ≤
          (challEC hk L 3 qep cfg mo.policy (Γ' := Γ_ch) (.fst .v4) .v0).cost ∧
        (injectECGen b1 hk L Δ qep tStar cfg (Γ' := Γ_ij) (.fst .v2) .v0).cost ≤
          (injectEC hk L 3 qep cfg (Γ' := Γ_ij) (.fst .v2) .v0).cost + (bits tStar + 81) := by
      rcases hbΔ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨le_rfl, le_rfl, Nat.le_add_right _ _⟩
      · exact ⟨le_of_eq (transmitEC_cost_2_eq_3 hk L qep mo.policy (.fst .v4) .v0),
          le_of_eq (challEC_cost_2_eq_3 hk L qep cfg mo.policy (.fst .v4) .v0),
          injectECB1_cost_le_injectEC hk L qep tStar cfg (.fst .v2) .v0⟩
    dsimp only [implECShiftedPaperGen]
    refine (implEC_skeleton_compCostW_le (M := M) hes hq
      (compCostW_le_of_parts (htrC.trans htrC3) htrE3 (by dsimp only [M]; omega)) (by rdsl_costW_le)
      (compCostW_le_of_parts (hchC.trans hchC3) hchE3 (by dsimp only [M]; omega)) (by rdsl_costW_le)
      (compCostW_le_of_parts hdlC hdlE (by dsimp only [M]; omega)) (by rdsl_costW_le)
      (compCostW_le_of_parts (hijC.trans (Nat.add_le_add_right hijC3 (bits tStar + 81)))
        ((le_of_eq hijE).trans hijE3) (by dsimp only [M]; omega)) (by rdsl_costW_le)
      (compCostW_le_of_parts ((hcrC0.trans hcrC1).trans
        (Nat.add_le_add_right (Nat.add_le_add_right hcrC3 (72 * bits l)) 1300))
        ((le_of_eq hcrE).trans hcrE3) (by dsimp only [M]; omega)) (by rdsl_costW_le)).trans
      (by dsimp only [M]; omega)

private theorem implECDF_or_shifted_multi_compCostW_le
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S_cka (unifSpec + TSpec)}
    (shifted b1 : Bool)
    (hk : HooksC OO_cka I' (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) mHsTy)
    (q qepC l Δ : ℕ) (moHk mo : Mode)
    (hbΔ : (b1 = false ∧ Δ = 3) ∨ (b1 = true ∧ Δ = 2))
    (htStarHk : moHk.tStar ≤ qepC + 3) (htLHk : moHk.tL.getD 0 ≤ qepC + 3)
    (htStar : mo.tStar ≤ qepC + 3) (htL : mo.tL.getD 0 ≤ qepC + 3) (hl : l ≤ qepC + 3)
    {qC : I'.Tag → ℕ}
    (hhkC : HooksCostBounded hk
      (1400 * (q + 1) + 2 * bits moHk.tStar + 2 * bits moHk.tH + ((q + 1) * (maxForwardJumps + 1) + 1) + 3000))
    (hhkE : HooksExcessBounded ((q + 1) * (maxForwardJumps + 1)) ckaSampC qC hk
      (3350 * (q + 1) + 6 * bits (qepC + 1) + 10 * ((q + 1) * (maxForwardJumps + 1)) + 53000)
      (9000 * (q + 1) + 18 * bits (qepC + 1) + 30 * ((q + 1) * (maxForwardJumps + 1)) + 4820000)
      (14000 * (q + 1) + 18 * bits (qepC + 1) + 50 * ((q + 1) * (maxForwardJumps + 1)) +
        3 * bits ((q + 1) * (maxForwardJumps + 1)) + 9800000)) :
    compCostW (ckaOpC ((q + 1) * (maxForwardJumps + 1))) ckaSampC qC
      (cond shifted
        (implECDFShiftedPaperGen b1 hk (q + 1) l Δ qepC maxForwardJumps mo.tStar
          (modeCfgEC OO_cka mo) mo.policy (Γ' := [mEsTy, smqdfT]) .v0 .v1)
        (implECDF hk (q + 1) 3 qepC maxForwardJumps
          (modeCfgEC OO_cka mo) mo.policy (Γ' := [mEsTy, smqdfT]) .v0 .v1)) + 200000 ≤
      fig8AtomicStepBound q qepC := by
  let L := q + 1
  let B0 := (q + 1) * (maxForwardJumps + 1)
  let H := 1400 * L + 2 * bits moHk.tStar + 2 * bits moHk.tH + (B0 + 1) + 3000
  let Ho := 3350 * L + 6 * bits (qepC + 1) + 10 * B0 + 53000
  let Hs := 9000 * L + 18 * bits (qepC + 1) + 30 * B0 + 4820000
  let Hr := 14000 * L + 18 * bits (qepC + 1) + 50 * B0 + 3 * bits B0 + 9800000
  let w1 := 3 * H + 2 * Ho + Hs + Hr + 18500 * L +
    L * (bits (mo.tL.getD 0) + 2 * bits mo.tStar + 40) +
    2 * (maxForwardJumps + 1) + 5 * bits qepC + bits (mo.tL.getD 0) +
    9 * bits mo.tStar + 72 * bits l + bits mo.tStar + 41000
  let w2 := 3 * H + 2 * Ho + Hr + 1150 * L + bits qepC + 2 * bits mo.tStar + 7200
  have hDF (b' : Bool) (Δ' : ℕ) (hb' : (b' = false ∧ Δ' = 3) ∨ (b' = true ∧ Δ' = 2)) :
      compCostW (ckaOpC B0) ckaSampC qC
        (deliverForgeECGen b' hk L Δ' qepC mo.tStar (modeCfgEC OO_cka mo)
          (Γ' := [.prod .bool (.prod hdrCtT hdrCtT), .prod mEsTy smqdfT, mEsTy, smqdfT])
          (.fst .v1) .v0) ≤ w2 :=
    compCostW_le_of_parts
      (deliverForgeECGen_cost_le b' hk H L Δ' qepC mo.tStar mo hhkC hb' (.fst .v1) .v0)
      (deliverForgeECGen_excessUB_le (B0 := B0) b' hk Ho Hs Hr L Δ' qepC mo.tStar mo hhkE (.fst .v1) .v0)
      (by simp only [v0_cost, v1_cost, Expr.cost, rdsl_excess, Nat.reduceAdd, Nat.add_zero, w2]; omega)
  have hOut : compCostW (ckaOpC B0) ckaSampC qC
      (cond shifted
        (implECDFShiftedPaperGen b1 hk L l Δ qepC maxForwardJumps mo.tStar
          (modeCfgEC OO_cka mo) mo.policy (Γ' := [mEsTy, smqdfT]) .v0 .v1)
        (implECDF hk L 3 qepC maxForwardJumps
          (modeCfgEC OO_cka mo) mo.policy (Γ' := [mEsTy, smqdfT]) .v0 .v1)) ≤ max w1 w2 + 30 := by
    cases shifted <;> dsimp only [cond, implECDF, implECDFShiftedPaperGen]
    · exact outer_df_compCostW_le (O' := OO_cka) (ckaOpC B0) ckaSampC qC _ _ _ _
        (implEC_or_shifted_tight_compCostW_le false b1 hk H Ho Hs Hr L l Δ qepC maxForwardJumps
          mo.tStar mo hbΔ hhkC hhkE (.fst .v1) .v0 (by rdsl_costW_le) (by rdsl_costW_le))
        (by rdsl_costW_le) (hDF false 3 (Or.inl ⟨rfl, rfl⟩)) (by rdsl_costW_le)
    · exact outer_df_compCostW_le (O' := OO_cka) (ckaOpC B0) ckaSampC qC _ _ _ _
        (implEC_or_shifted_tight_compCostW_le true b1 hk H Ho Hs Hr L l Δ qepC maxForwardJumps
          mo.tStar mo hbΔ hhkC hhkE (.fst .v1) .v0 (by rdsl_costW_le) (by rdsl_costW_le))
        (by rdsl_costW_le) (hDF b1 Δ hbΔ) (by rdsl_costW_le)
  exact (Nat.add_le_add_right hOut 200000).trans
    (df_multi_step_arith q qepC l moHk mo htStarHk htLHk htStar htL hl)

/-! ### 2. Shared Multi-Session Helper Bounds -/

private theorem tableLookupE_bounds (B0 L : ℕ) {Γ'}
    (tblE : Expr OO_cka Γ' (.list (fsTableEntryTy KC Γ CCoins T I KR RSt K SS RS M E)))
    (ikE : Expr OO_cka Γ' (.base .i)) :
    (cka! tableLookupE L tblE ikE).cost ≤ tblE.cost + ikE.cost + 30 * L + 20 ∧
    exE B0 (cka! tableLookupE L tblE ikE) ≤ exE B0 tblE + exE B0 ikE + 10 * L ∧
    szE B0 (cka! tableLookupE L tblE ikE) ≤ szE B0 tblE + szE B0 ikE + bits L + 400 := by
  rdsl_ub!

private theorem lookupMultiFC_bounds (B0 L : ℕ) {qC qS : FSHdrTag → ℕ} {Γ'}
    (hE : Expr OO_cka Γ' mHsTy) (ikE : Expr OO_cka Γ' (.base .i)) :
    (ckas! lookupMultiFC L hE ikE).cost ≤ hE.cost + ikE.cost + 30 * L + 80 ∧
    exC B0 qC (ckas! lookupMultiFC L hE ikE) ≤ exE B0 hE + exE B0 ikE + 10 * L + 210 ∧
    szC B0 qS (ckas! lookupMultiFC L hE ikE) ≤ szE B0 hE + szE B0 ikE + bits L + 800 := by
  rdsl_ub! using [cka! tableLookupE_bounds B0]

private theorem regSessMultiE_bounds (B0 L : ℕ) {Γ'}
    (hE : Expr OO_cka Γ' mHsTy) (ikE : Expr OO_cka Γ' (.base .i)) :
    (cka! regSessMultiE L hE ikE).cost ≤ hE.cost + ikE.cost + 90 * L + 120 ∧
    exE B0 (cka! regSessMultiE L hE ikE) ≤ exE B0 hE + exE B0 ikE + 20 * L ∧
    szE B0 (cka! regSessMultiE L hE ikE) ≤ szE B0 hE + szE B0 ikE + 4 * bits L + 900 := by
  rdsl_ub!

private theorem regSessOptMultiE_bounds (B0 L : ℕ) {Γ'}
    (hE : Expr OO_cka Γ' mHsTy) (sidE : Expr OO_cka Γ' (.opt (.base .i))) :
    (cka! regSessOptMultiE L hE sidE).cost ≤ hE.cost + sidE.cost + 180 * L + 280 ∧
    exE B0 (cka! regSessOptMultiE L hE sidE) ≤ exE B0 hE + exE B0 sidE + 40 * L ∧
    szE B0 (cka! regSessOptMultiE L hE sidE) ≤ szE B0 hE + szE B0 sidE + 8 * bits L + 1900 := by
  rdsl_ub! using [cka! regSessMultiE_bounds B0]

private theorem rootFSMultiC_bounds (B0 L : ℕ) (mo : Mode) {qC qS : FSHdrTag → ℕ} {Γ'}
    (hE : Expr OO_cka Γ' mHsTy) (tE : Expr OO_cka Γ' .nat)
    (ikE : Expr OO_cka Γ' (.base .i)) (σE : Expr OO_cka Γ' (.base .sig)) :
    (ckas! rootFSMultiC L mo hE tE ikE σE).cost ≤
      hE.cost + tE.cost + ikE.cost + σE.cost + 30 * L + 2 * bits mo.tStar + 2 * bits mo.tH + 260 ∧
    exC B0 qC (ckas! rootFSMultiC L mo hE tE ikE σE) ≤
      exE B0 hE + exE B0 tE + exE B0 ikE + exE B0 σE + 10 * L + 1200 ∧
    szC B0 qS (ckas! rootFSMultiC L mo hE tE ikE σE) ≤
      szE B0 hE + szE B0 tE + szE B0 ikE + szE B0 σE + bits L + 4 * bits mo.tStar + 4 * bits mo.tH + 3800 := by
  rdsl_ub! using [ckas! lookupMultiFC_bounds B0 (qC := qC) (qS := qS)]

private theorem fsTransFindE_bounds (B0 L : ℕ) {Γ'}
    (trE : Expr OO_cka Γ' (.list (fsTransEntryTy KC Γ CCoins T I KR RSt K SS RS M E)))
    (hcE : Expr OO_cka Γ' hdrCtT) :
    (cka! fsTransFindE L trE hcE).cost ≤ trE.cost + hcE.cost + 55 * L + 20 ∧
    exE B0 (cka! fsTransFindE L trE hcE) ≤ exE B0 trE + exE B0 hcE + 150 * L ∧
    szE B0 (cka! fsTransFindE L trE hcE) ≤ szE B0 trE + szE B0 hcE + bits L + 700 := by
  rdsl_ub!

private theorem fsTransFilterE_bounds (B0 L : ℕ) {Γ'}
    (trE : Expr OO_cka Γ' (.list (fsTransEntryTy KC Γ CCoins T I KR RSt K SS RS M E)))
    (dropE : Expr OO_cka Γ' .nat) :
    (cka! fsTransFilterE L trE dropE).cost ≤ trE.cost + dropE.cost + 15 * L + 15 ∧
    exE B0 (cka! fsTransFilterE L trE dropE) ≤ exE B0 trE + exE B0 dropE ∧
    szE B0 (cka! fsTransFilterE L trE dropE) ≤ szE B0 trE + szE B0 dropE + bits L + 100 := by
  rdsl_ub!

private theorem unliftMultiVRE_bounds (B0 L : ℕ) {Γ'}
    (vRE : Expr OO_cka Γ' (.tbl (.opt (.sum (.base .rs) .nat)))) (rngE : Expr OO_cka Γ' (.list .nat)) :
    (cka! unliftMultiVRE L vRE rngE).cost ≤ vRE.cost + rngE.cost + 220 * L + 30 ∧
    exE B0 (cka! unliftMultiVRE L vRE rngE) ≤ exE B0 vRE + exE B0 rngE ∧
    szE B0 (cka! unliftMultiVRE L vRE rngE) ≤ szE B0 vRE + szE B0 rngE + bits L + 100 := by
  rdsl_ub!

private theorem anyExtMultiDFVRE_bounds (B0 L : ℕ) {Γ'}
    (vRE : Expr OO_cka Γ' (.tbl (.opt (.sum (.base .rs) .nat)))) (rngE : Expr OO_cka Γ' (.list .nat)) :
    (cka! anyExtMultiDFVRE L vRE rngE).cost ≤ vRE.cost + rngE.cost + 100 * L + 50 ∧
    exE B0 (cka! anyExtMultiDFVRE L vRE rngE) ≤ exE B0 vRE + exE B0 rngE ∧
    szE B0 (cka! anyExtMultiDFVRE L vRE rngE) ≤ szE B0 vRE + szE B0 rngE + bits L + 100 := by
  rdsl_ub!

/-! ### 3. Multi-Session Hook, Init, and Finish Bounds (`hooksFSMultiC`, `hooksFSMultiDFC`) -/

private theorem mkHooksBounds {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ}
    {sC sS : I'.smp.Samp → ℕ} {qC qS : I'.Tag → ℕ} {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT) {H HoE HsE HrE HoS HsS HrS : ℕ}
    (hSS : ∀ {Γ'} h c p t γ σ r,
      (hk.startSend (Γ' := Γ') h c p t γ σ r).cost ≤ 2 * (h.cost + c.cost + p.cost + t.cost + γ.cost + σ.cost + r.cost) + H ∧
      compExcessUB (ckaOpC B0) sC qC (hk.startSend h c p t γ σ r) ≤ 4 * (exE B0 h + exE B0 c + exE B0 p + exE B0 t + exE B0 γ + exE B0 σ + exE B0 r) + HoE ∧
      compSizeW (ckaOpS B0) sS qS (hk.startSend h c p t γ σ r) ≤ 4 * (szE B0 h + szE B0 c + szE B0 p + szE B0 t + szE B0 γ + szE B0 σ + szE B0 r) + HoS)
    (hSR : ∀ {Γ'} h c p t γ σ tn,
      (hk.startRecv (Γ' := Γ') h c p t γ σ tn).cost ≤ 2 * (h.cost + c.cost + p.cost + t.cost + γ.cost + σ.cost + tn.cost) + H ∧
      compExcessUB (ckaOpC B0) sC qC (hk.startRecv h c p t γ σ tn) ≤ 4 * (exE B0 h + exE B0 c + exE B0 p + exE B0 t + exE B0 γ + exE B0 σ + exE B0 tn) + HoE ∧
      compSizeW (ckaOpS B0) sS qS (hk.startRecv h c p t γ σ tn) ≤ 4 * (szE B0 h + szE B0 c + szE B0 p + szE B0 t + szE B0 γ + szE B0 σ + szE B0 tn) + HoS)
    (hFS : ∀ {Γ'} h c p t ss hd m pr,
      (hk.fsSend (Γ' := Γ') h c p t ss hd m pr).cost ≤ 2 * (h.cost + c.cost + p.cost + t.cost + ss.cost + hd.cost + m.cost + pr.cost) + H ∧
      compExcessUB (ckaOpC B0) sC qC (hk.fsSend h c p t ss hd m pr) ≤ 4 * (exE B0 h + exE B0 c + exE B0 p + exE B0 t + exE B0 ss + exE B0 hd + exE B0 m + exE B0 pr) + HsE ∧
      compSizeW (ckaOpS B0) sS qS (hk.fsSend h c p t ss hd m pr) ≤ 4 * (szE B0 h + szE B0 c + szE B0 p + szE B0 t + szE B0 ss + szE B0 hd + szE B0 m + szE B0 pr) + HsS)
    (hFR : ∀ {Γ'} h c p t rs hd e rc,
      (hk.fsRecv (Γ' := Γ') h c p t rs hd e rc).cost ≤ 2 * (h.cost + c.cost + p.cost + t.cost + rs.cost + hd.cost + e.cost + rc.cost) + H ∧
      compExcessUB (ckaOpC B0) sC qC (hk.fsRecv h c p t rs hd e rc) ≤ 4 * (exE B0 h + exE B0 c + exE B0 p + exE B0 t + exE B0 rs + exE B0 hd + exE B0 e + exE B0 rc) + HrE ∧
      compSizeW (ckaOpS B0) sS qS (hk.fsRecv h c p t rs hd e rc) ≤ 4 * (szE B0 h + szE B0 c + szE B0 p + szE B0 t + szE B0 rs + szE B0 hd + szE B0 e + szE B0 rc) + HrS)
    (hCm : ∀ {Γ'} h c p o n,
      (hk.commit (Γ' := Γ') h c p o n).cost ≤ 2 * (h.cost + c.cost + p.cost + o.cost + n.cost) + H ∧
      compExcessUB (ckaOpC B0) sC qC (hk.commit h c p o n) ≤ 4 * (exE B0 h + exE B0 c + exE B0 p + exE B0 o + exE B0 n) + HoE ∧
      compSizeW (ckaOpS B0) sS qS (hk.commit h c p o n) ≤ 4 * (szE B0 h + szE B0 c + szE B0 p + szE B0 o + szE B0 n) + HoS)
    (hRv : ∀ {Γ'} h c p vp,
      (hk.reveal (Γ' := Γ') h c p vp).cost ≤ 2 * (h.cost + c.cost + p.cost + vp.cost) + H ∧
      compExcessUB (ckaOpC B0) sC qC (hk.reveal h c p vp) ≤ 4 * (exE B0 h + exE B0 c + exE B0 p + exE B0 vp) + HoE ∧
      compSizeW (ckaOpS B0) sS qS (hk.reveal h c p vp) ≤ 4 * (szE B0 h + szE B0 c + szE B0 p + szE B0 vp) + HoS) :
    HooksCostBounded hk H ∧ HooksExcessBounded B0 sC qC hk HoE HsE HrE ∧
      HooksSizeBounded B0 sS qS hk HoS HsS HrS :=
  ⟨⟨fun a b c d e f g => (hSS a b c d e f g).1, fun a b c d e f g => (hSR a b c d e f g).1,
    fun a b c d e f g h => (hFS a b c d e f g h).1, fun a b c d e f g h => (hFR a b c d e f g h).1,
    fun a b c d e => (hCm a b c d e).1, fun a b c d => (hRv a b c d).1⟩,
   ⟨fun a b c d e f g => (hSS a b c d e f g).2.1, fun a b c d e f g => (hSR a b c d e f g).2.1,
    fun a b c d e f g h => (hFS a b c d e f g h).2.1, fun a b c d e f g h => (hFR a b c d e f g h).2.1,
    fun a b c d e => (hCm a b c d e).2.1, fun a b c d => (hRv a b c d).2.1⟩,
   ⟨fun a b c d e f g => (hSS a b c d e f g).2.2, fun a b c d e f g => (hSR a b c d e f g).2.2,
    fun a b c d e f g h => (hFS a b c d e f g h).2.2, fun a b c d e f g h => (hFR a b c d e f g h).2.2,
    fun a b c d e => (hCm a b c d e).2.2, fun a b c d => (hRv a b c d).2.2⟩⟩

private theorem fsMultiStartSendC_bounds (B0 L : ℕ) (mo : Mode) {qC qS : FSHdrTag → ℕ} {Γ'}
    (hE : Expr OO_cka Γ' mHsTy) (cE : Expr OO_cka Γ' (cGsTy mVpTy)) (pE : Expr OO_cka Γ' .bool)
    (tE : Expr OO_cka Γ' .nat) (γE : Expr OO_cka Γ' (.base .γ)) (σE : Expr OO_cka Γ' (.base .sig))
    (rE : Expr OO_cka Γ' (.opt (.base .ccoins))) :
    (ckas! fsMultiStartSendC L mo hE cE pE tE γE σE rE).cost ≤
      2 * (hE.cost + cE.cost + pE.cost + tE.cost + γE.cost + σE.cost + rE.cost) +
        1400 * L + 2 * bits mo.tStar + 2 * bits mo.tH + 3000 ∧
    exC B0 qC (ckas! fsMultiStartSendC L mo hE cE pE tE γE σE rE) ≤
      4 * (exE B0 hE + exE B0 cE + exE B0 pE + exE B0 tE + exE B0 γE + exE B0 σE + exE B0 rE) + 350 * L + 3000 ∧
    szC B0 qS (ckas! fsMultiStartSendC L mo hE cE pE tE γE σE rE) ≤
      4 * (szE B0 hE + szE B0 cE + szE B0 pE + szE B0 tE + szE B0 γE + szE B0 σE + szE B0 rE) +
        65 * bits L + 6 * bits mo.tStar + 6 * bits mo.tH + 24000 := by
  rdsl_ub! using [ckas! rootFSMultiC_bounds B0 (qC := qC) (qS := qS), cka! regSessOptMultiE_bounds B0]

private theorem fsMultiFsRecvC_cost_le (L B Δcka : ℕ) (la : Bool) (hΔ : Δcka ≤ 1)
    {Γ'} (hE : Expr OO_cka Γ' mHsTy) (cE : Expr OO_cka Γ' (cGsTy mVpTy))
    (pE : Expr OO_cka Γ' .bool) (tE : Expr OO_cka Γ' .nat)
    (rsE : Expr OO_cka Γ' (.sum (.base .rs) .nat)) (hdE : Expr OO_cka Γ' hdrT)
    (eE : Expr OO_cka Γ' (.base .ct)) (rcE : Expr OO_cka Γ' (.opt cRecTy)) :
    ((ckas! hooksFSMultiC L B Δcka ⟨false, none, 0⟩ false la).fsRecv hE cE pE tE rsE hdE eE rcE).cost ≤
      2 * (hE.cost + cE.cost + pE.cost + tE.cost + rsE.cost + hdE.cost + eE.cost + rcE.cost) +
        300 * L + (B + 1) + 2900 := by
  have hΔb : bits (2 + Δcka) ≤ 3 := by rcases (by omega : Δcka = 0 ∨ Δcka = 1) with rfl | rfl <;> decide
  have hB := bits_le_add_one B
  dsimp only [hooksFSMultiC]
  cases la <;> rdsl_ub! using [hΔb, cka! fsTransFindE_bounds 0, cka! fsTransFilterE_bounds 0]

private theorem fsMultiFsRecvC_excess_le (B0 L B Δcka : ℕ) (la : Bool) (hΔ : Δcka ≤ 1)
    {qC : FSHdrTag → ℕ} {Γ'} (hE : Expr OO_cka Γ' mHsTy) (cE : Expr OO_cka Γ' (cGsTy mVpTy))
    (pE : Expr OO_cka Γ' .bool) (tE : Expr OO_cka Γ' .nat)
    (rsE : Expr OO_cka Γ' (.sum (.base .rs) .nat)) (hdE : Expr OO_cka Γ' hdrT)
    (eE : Expr OO_cka Γ' (.base .ct)) (rcE : Expr OO_cka Γ' (.opt cRecTy)) :
    exC B0 qC ((ckas! hooksFSMultiC L B Δcka ⟨false, none, 0⟩ false la).fsRecv hE cE pE tE rsE hdE eE rcE) ≤
      4 * (exE B0 hE + exE B0 cE + exE B0 pE + exE B0 tE + exE B0 rsE + exE B0 hdE + exE B0 eE + exE B0 rcE) +
        750 * L + 20 * B0 + 3 * bits B + qC .cs + qC .dl + qC .ij + 2725000 := by
  have hΔb : bits (2 + Δcka) ≤ 3 := by rcases (by omega : Δcka = 0 ∨ Δcka = 1) with rfl | rfl <;> decide
  dsimp only [hooksFSMultiC]
  cases la <;> rdsl_ub! using [hΔb, cka! fsTransFindE_bounds B0, cka! fsTransFilterE_bounds B0]

private theorem fsMultiFsRecvC_size_le (B0 L B Δcka : ℕ) (la : Bool) (hΔ : Δcka ≤ 1)
    {qS : FSHdrTag → ℕ} {Γ'} (hE : Expr OO_cka Γ' mHsTy) (cE : Expr OO_cka Γ' (cGsTy mVpTy))
    (pE : Expr OO_cka Γ' .bool) (tE : Expr OO_cka Γ' .nat)
    (rsE : Expr OO_cka Γ' (.sum (.base .rs) .nat)) (hdE : Expr OO_cka Γ' hdrT)
    (eE : Expr OO_cka Γ' (.base .ct)) (rcE : Expr OO_cka Γ' (.opt cRecTy)) :
    szC B0 qS ((ckas! hooksFSMultiC L B Δcka ⟨false, none, 0⟩ false la).fsRecv hE cE pE tE rsE hdE eE rcE) ≤
      4 * (szE B0 hE + szE B0 cE + szE B0 pE + szE B0 tE + szE B0 rsE + szE B0 hdE + szE B0 eE + szE B0 rcE) +
        6 * bits B0 + 4 * bits B + 7 * bits L + qS .cs + qS .dl + qS .ij + 10500 := by
  have hΔb : bits (2 + Δcka) ≤ 3 := by rcases (by omega : Δcka = 0 ∨ Δcka = 1) with rfl | rfl <;> decide
  dsimp only [hooksFSMultiC]
  cases la <;> rdsl_ub! using [hΔb, cka! fsTransFindE_bounds B0, cka! fsTransFilterE_bounds B0]

private theorem fsMultiFsSendC_bounds (B0 Δcka : ℕ) (la : Bool) (hΔ : Δcka ≤ 1)
    {qC qS : FSHdrTag → ℕ} {Γ'} (hE : Expr OO_cka Γ' mHsTy) (cE : Expr OO_cka Γ' (cGsTy mVpTy))
    (pE : Expr OO_cka Γ' .bool) (tE : Expr OO_cka Γ' .nat)
    (ssE : Expr OO_cka Γ' (.sum (.base .ss) .nat)) (hdE : Expr OO_cka Γ' hdrT)
    (mE : Expr OO_cka Γ' (.base .msg)) (prE : Expr OO_cka Γ' (.opt (.prod (.base .msg) (.base .msg)))) :
    (ckas! fsMultiFsSendC Δcka la hE cE pE tE ssE hdE mE prE).cost ≤
      2 * (hE.cost + cE.cost + pE.cost + tE.cost + ssE.cost + hdE.cost + mE.cost + prE.cost) + 1400 ∧
    exC B0 qC (ckas! fsMultiFsSendC Δcka la hE cE pE tE ssE hdE mE prE) ≤
      4 * (exE B0 hE + exE B0 cE + exE B0 pE + exE B0 tE + exE B0 ssE + exE B0 hdE + exE B0 mE + exE B0 prE) +
        qC .cs + qC .tr + qC .ch + 762000 ∧
    szC B0 qS (ckas! fsMultiFsSendC Δcka la hE cE pE tE ssE hdE mE prE) ≤
      4 * (szE B0 hE + szE B0 cE + szE B0 pE + szE B0 tE + szE B0 ssE + szE B0 hdE + szE B0 mE + szE B0 prE) +
        qS .cs + qS .tr + qS .ch + 6000 := by
  have hΔb : bits (2 + Δcka) ≤ 3 := by rcases (by omega : Δcka = 0 ∨ Δcka = 1) with rfl | rfl <;> decide
  cases la <;> rdsl_ub! using [hΔb]

private theorem fsMultiRevealC_bounds (B0 L : ℕ) (mo : Mode) (la : Bool)
    {qC qS : FSHdrTag → ℕ} {Γ'} (hE : Expr OO_cka Γ' mHsTy) (cE : Expr OO_cka Γ' (cGsTy mVpTy))
    (pE : Expr OO_cka Γ' .bool) (vpE : Expr OO_cka Γ' mVpTy) :
    (ckas! fsMultiRevealC L mo la hE cE pE vpE).cost ≤
      2 * (hE.cost + cE.cost + pE.cost + vpE.cost) + 360 * L + bits mo.tStar + 1000 ∧
    exC B0 qC (ckas! fsMultiRevealC L mo la hE cE pE vpE) ≤
      4 * (exE B0 hE + exE B0 cE + exE B0 pE + exE B0 vpE) + qC .cs + 2000 ∧
    szC B0 qS (ckas! fsMultiRevealC L mo la hE cE pE vpE) ≤
      4 * (szE B0 hE + szE B0 cE + szE B0 pE + szE B0 vpE) + 4 * bits L + bits mo.tStar + qS .cs + 4000 := by
  cases la <;> rdsl_ub! using [cka! unliftMultiVRE_bounds B0]

private theorem hooksFSMultiC_bounds (B0 L B Δcka : ℕ) (mo : Mode)
    (gMain la : Bool) (hΔ : Δcka ≤ 1) (qC qS : FSHdrTag → ℕ) :
    HooksCostBounded (ckas! hooksFSMultiC L B Δcka mo gMain la)
      (1400 * L + 2 * bits mo.tStar + 2 * bits mo.tH + (B + 1) + 3000) ∧
    HooksExcessBounded B0 ckaSampC qC (ckas! hooksFSMultiC L B Δcka mo gMain la)
      (350 * L + qC .cs + 3000) (qC .cs + qC .tr + qC .ch + 762000)
      (750 * L + 20 * B0 + 3 * bits B + qC .cs + qC .dl + qC .ij + 2725000) ∧
    HooksSizeBounded B0 ckaSampS qS (ckas! hooksFSMultiC L B Δcka mo gMain la)
      (65 * bits L + 6 * bits mo.tStar + 6 * bits mo.tH + qS .cs + 24000)
      (qS .cs + qS .tr + qS .ch + 6000)
      (6 * bits B0 + 4 * bits B + 7 * bits L + qS .cs + qS .dl + qS .ij + 10500) := by
  refine mkHooksBounds (ckas! hooksFSMultiC L B Δcka mo gMain la)
    (fun h c p t γ σ r => by
      have hs := ckas! fsMultiStartSendC_bounds (qC := qC) (qS := qS) B0 L mo h c p t γ σ r
      dsimp only [hooksFSMultiC]
      exact ⟨hs.1.trans (by omega), hs.2.1.trans (by omega), hs.2.2.trans (by omega)⟩)
    (fun _ _ _ _ _ _ _ => by
      dsimp only [hooksFSMultiC]
      rdsl_ub! using [ckas! lookupMultiFC_bounds B0 (qC := qC) (qS := qS), cka! regSessMultiE_bounds B0])
    (fun h c p t ss hd m pr => by
      have hs := ckas! fsMultiFsSendC_bounds (qC := qC) (qS := qS) B0 Δcka la hΔ h c p t ss hd m pr
      dsimp only [hooksFSMultiC]
      exact ⟨hs.1.trans (by omega), hs.2.1.trans (by omega), hs.2.2.trans (by omega)⟩)
    (fun h c p t rs hd e rc => by
      have hrC := ckas! fsMultiFsRecvC_cost_le L B Δcka la hΔ h c p t rs hd e rc
      have hrE := ckas! fsMultiFsRecvC_excess_le (qC := qC) B0 L B Δcka la hΔ h c p t rs hd e rc
      have hrS := ckas! fsMultiFsRecvC_size_le (qS := qS) B0 L B Δcka la hΔ h c p t rs hd e rc
      dsimp only [hooksFSMultiC] at hrC hrE hrS ⊢
      exact ⟨hrC.trans (by omega), hrE.trans (by omega), hrS.trans (by omega)⟩)
    (fun _ _ _ _ _ => by dsimp only [hooksFSMultiC]; rdsl_ub!)
    (fun h c p vp => by
      have hr := ckas! fsMultiRevealC_bounds (qC := qC) (qS := qS) B0 L mo la h c p vp
      dsimp only [hooksFSMultiC]
      exact ⟨hr.1.trans (by omega), hr.2.1.trans (by omega), hr.2.2.trans (by omega)⟩)

private theorem hooksFSMultiDFC_bounds (B0 L B Δcka : ℕ) (mo : Mode)
    (la : Bool) (hΔ : Δcka ≤ 1) (qC qS : FSHdrTag → ℕ) :
    HooksCostBounded (ckas! hooksFSMultiDFC L B Δcka mo la)
      (1400 * L + 2 * bits mo.tStar + 2 * bits mo.tH + (B + 1) + 3000) ∧
    HooksExcessBounded B0 ckaSampC qC (ckas! hooksFSMultiDFC L B Δcka mo la)
      (350 * L + qC .cs + 3000) (qC .cs + qC .tr + qC .ch + 762000)
      (500 * L + 20 * B0 + 3 * bits B + qC .dl + qC .ij + 2720000) ∧
    HooksSizeBounded B0 ckaSampS qS (ckas! hooksFSMultiDFC L B Δcka mo la)
      (65 * bits L + 6 * bits mo.tStar + 6 * bits mo.tH + qS .cs + 24000)
      (qS .cs + qS .tr + qS .ch + 6000)
      (6 * bits B0 + 4 * bits B + 6 * bits L + qS .dl + qS .ij + 10000) := by
  have hΔb : bits (2 + Δcka) ≤ 3 := by rcases (by omega : Δcka = 0 ∨ Δcka = 1) with rfl | rfl <;> decide
  have hB := bits_le_add_one B
  refine mkHooksBounds (ckas! hooksFSMultiDFC L B Δcka mo la)
    (fun h c p t γ σ r => by
      have hs := ckas! fsMultiStartSendC_bounds (qC := qC) (qS := qS) B0 L mo h c p t γ σ r
      dsimp only [hooksFSMultiDFC]
      exact ⟨hs.1.trans (by omega), hs.2.1.trans (by omega), hs.2.2.trans (by omega)⟩)
    (fun _ _ _ _ _ _ _ => by
      dsimp only [hooksFSMultiDFC]
      rdsl_ub! using [ckas! lookupMultiFC_bounds B0 (qC := qC) (qS := qS), cka! regSessMultiE_bounds B0])
    (fun _ _ _ _ _ _ _ _ => by dsimp only [hooksFSMultiDFC]; rdsl_ub! using [hΔb])
    (fun _ _ _ _ _ _ _ _ => by
      dsimp only [hooksFSMultiDFC]
      rdsl_ub! using [cka! fsTransFindE_bounds B0, cka! fsTransFilterE_bounds B0])
    (fun _ _ _ _ _ => by dsimp only [hooksFSMultiDFC]; rdsl_ub!)
    (fun _ _ _ _ => by dsimp only [hooksFSMultiDFC]; rdsl_ub! using [cka! unliftMultiVRE_bounds B0])

private theorem initFSMultiEStateC_bounds (B0 L : ℕ) (mo : Mode)
    {qC qS : FSHdrTag → ℕ} {Γ'} (bE : Expr OO_cka Γ' .bool) :
    (ckas! initFSMultiEStateC L mo bE).cost ≤
      bE.cost + 1500 * L + 2 * bits mo.tStar + 2 * bits mo.tH + 4000 ∧
    exC B0 qC (ckas! initFSMultiEStateC L mo bE) ≤ exE B0 bE + 350 * L + 4000 ∧
    szC B0 qS (ckas! initFSMultiEStateC L mo bE) ≤
      szE B0 bE + 65 * bits L + 6 * bits mo.tStar + 6 * bits mo.tH + 25000 := by
  rdsl_ub! using [ckas! rootFSMultiC_bounds B0 (qC := qC) (qS := qS), cka! regSessOptMultiE_bounds B0]

private theorem finishFSMultiE_bounds (B0 L Δ : ℕ) (pol : Policy) (la : Bool)
    (hΔ : Δ = 2 ∨ Δ = 3) {Γ'} (es : Expr OO_cka Γ' mEsTy) :
    (cka! finishFSMultiE L Δ pol la es).cost ≤
      es.cost + 100 * L + 2 * bits (pol.tL.getD 0) + 2 * bits pol.tStar + 500 ∧
    exE B0 (cka! finishFSMultiE L Δ pol la es) ≤ exE B0 es ∧
    szE B0 (cka! finishFSMultiE L Δ pol la es) ≤
      6 * szE B0 es + 12 * bits L + 6 * bits (pol.tL.getD 0) + 6 * bits pol.tStar + 500 := by
  cases la
  · have hc0 := authOutE_cost_le (O' := OO_cka) (vpT := mVpTy) (hsT := mHsTy) L pol es
    have he0 := (pureEngineExprs_excessUB (ckaOpC B0) L 3 0 pol es).1
    have hs0 := (pureEngineExprs_sizeW_le (ckaOpS B0) L pol es).1
    rcases hΔ with rfl | rfl
    · have hEqC : (authOutE L 2 pol es).cost = (authOutE L 3 pol es).cost := rfl
      have hEqE : exE B0 (authOutE L 2 pol es) = exE B0 (authOutE L 3 pol es) := rfl
      have hEqS : szE B0 (authOutE L 2 pol es) = szE B0 (authOutE L 3 pol es) := rfl
      simp only [finishFSMultiE, Bool.false_eq_true, ↓reduceIte, hEqC, hEqE, hEqS]
      exact ⟨by omega, by omega, by omega⟩
    · simp only [finishFSMultiE, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by omega, by omega, by omega⟩
  · simp only [finishFSMultiE, ↓reduceIte, fsMultiHsLfWin, esH, Expr.cost, rdsl_excess, rdsl_sizeW]
    exact ⟨by omega, by omega, by omega⟩

/-! ### 4. Single-Epoch Multi-Session Program Bounds -/

private abbrev Stage2MultiBounds (q qepC qR : ℕ)
    (R : CostedReduction OO_cka mAdIf (_root_.CryptoGames.SM.specDF _ _ _ _)
      (prngSMCodecDF KC Γ CCoins T I KR RSt K SS RS M E) .unit .unit .bool .bool) : Prop :=
  let B0 := (q + 1) * (maxForwardJumps + 1)
  (compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qepC qR B0) R.init +
    compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qepC qR B0) R.finish + 100000 ≤
      fig8AtomicStepBound q qepC ∧
    compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qepC qR B0) R.handle + 200000 ≤
      fig8AtomicStepBound q qepC) ∧
  (szC B0 (fsMultiQueryS qepC qR B0) R.init + szC B0 (fsMultiQueryS qepC qR B0) R.handle +
    szC B0 (fsMultiQueryS qepC qR B0) R.finish + 400 ≤
      1400000 + 810 * bits (ratchetCostBudget q qepC)) ∧
  R.totalQueries (fun _ => 1) (fun _ => 0) q ≤ 2 * q

private theorem implECDF_sizeW_le_local {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sS : I'.smp.Samp → ℕ} {qS : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT) (Ho Hs Hr L qep maxSkip : ℕ) (mo : Mode)
    (hhk : HooksSizeBounded B0 sS qS hk Ho Hs Hr) {Γ'}
    (es : Expr OO_cka Γ' (esTy (vpT' γvT svT ssvT rsvT) hsT)) (q : Expr OO_cka Γ' smqdfT) :
    compSizeW (ckaOpS B0) sS qS (implECDF hk L 3 qep maxSkip (modeCfgEC OO_cka mo) mo.policy es q) ≤
      60 * (szE B0 es + szE B0 q) + 9 * Ho + 2 * Hs + 3 * Hr + 100 * bits L + 25 * bits qep +
        10 * bits maxSkip + 20 * bits (mo.tL.getD 0) + 30 * bits mo.tStar + 42000 := by
  let vpT := vpT' γvT svT ssvT rsvT
  let esT := esTy vpT hsT
  have him := implEC_sizeW_le hk Ho Hs Hr L qep maxSkip mo hhk
    (Γ' := smqT :: .prod esT smqdfT :: Γ') (.fst .v1) .v0
  have hdf := DFProgSizeBounds.deliverForgeEC_sizeW_le hk Ho Hs Hr L qep mo hhk
    (Γ' := .prod .bool (.prod hdrCtT hdrCtT) :: .prod esT smqdfT :: Γ') (.fst .v1) .v0
  simp only [rdsl_sizeW, Nat.reduceAdd] at him hdf
  rdsl_sizeW_le [implECDF]

private theorem multiInitFinish_bounds (q qepC qR Δ : ℕ) (moInit moFin : Mode) (la : Bool)
    (hΔ : Δ = 2 ∨ Δ = 3) (htI : moInit.tStar ≤ qepC + 3) (htLI : moInit.tL.getD 0 ≤ qepC + 3)
    (htF : moFin.tStar ≤ qepC + 3) (htLF : moFin.tL.getD 0 ≤ qepC + 3) :
    let L := q + 1
    let B0 := (q + 1) * (maxForwardJumps + 1)
    let qC := fsMultiQueryC qepC qR B0
    let qS := fsMultiQueryS qepC qR B0
    let cInit := Comp.bind (ckas! initFSMultiEStateC L moInit (Γ' := [.unit]) (.bool false))
      (Comp.ret (.pair .unit .v0))
    let cFin := Comp.ret (I := mAdIf) (Γ := [mEsTy, .bool]) (cka! finishFSMultiE L Δ moFin.policy la .v0)
    (compCostW (ckaOpC B0) ckaSampC qC cInit + compCostW (ckaOpC B0) ckaSampC qC cFin + 100000 ≤
      fig8AtomicStepBound q qepC) ∧
    szC B0 qS cInit ≤ 65 * bits L + 6 * bits moInit.tStar + 6 * bits moInit.tH + 25020 ∧
    szC B0 qS cFin ≤ 12 * bits L + 6 * bits (moFin.tL.getD 0) + 6 * bits moFin.tStar + 520 := by
  intro L B0 qC qS cInit cFin
  have htHI : moInit.tH ≤ qepC + 6 := (healEpoch_le_add2 htLI).trans (by omega)
  have htI_b := (bits_mono htI).trans (bits_add_le_add qepC 3)
  have htHI_b := (bits_mono htHI).trans (bits_add_le_add qepC 6)
  have htF_b := (bits_mono htF).trans (bits_add_le_add qepC 3)
  have htLF_b := (bits_mono htLF).trans (bits_add_le_add qepC 3)
  rcases ckas! initFSMultiEStateC_bounds (qC := qC) (qS := qS) B0 L moInit
    (Γ' := [.unit]) (.bool false) with ⟨hiC, hiE, hiS⟩
  rcases cka! finishFSMultiE_bounds B0 L Δ moFin.policy la hΔ (Γ' := [mEsTy, .bool]) .v0 with
    ⟨hfC, hfE, hfS⟩
  have hpolL : moFin.policy.tL = moFin.tL := rfl
  have hpolS : moFin.policy.tStar = moFin.tStar := rfl
  rw [hpolL, hpolS] at hfC hfS
  simp only [Expr.cost, v0_cost, rdsl_excess, rdsl_sizeW] at hiC hiE hiS hfC hfE hfS
  have hiW : compCostW (ckaOpC B0) ckaSampC qC cInit ≤
      1850 * L + 2 * bits moInit.tStar + 2 * bits moInit.tH + 8020 :=
    compCostW_le_of_parts (a := 1500 * L + 2 * bits moInit.tStar + 2 * bits moInit.tH + 4010)
      (b := 350 * L + 4010)
      (by dsimp only [cInit]; simp only [Comp.cost, Expr.cost, v0_cost]; omega)
      (by dsimp only [cInit]; rdsl_excess_le) (by omega)
  have hfW : compCostW (ckaOpC B0) ckaSampC qC cFin ≤
      100 * L + 2 * bits (moFin.tL.getD 0) + 2 * bits moFin.tStar + 520 :=
    compCostW_le_of_parts (a := 100 * L + 2 * bits (moFin.tL.getD 0) + 2 * bits moFin.tStar + 510)
      (b := 10) (by dsimp only [cFin]; simp only [Comp.cost]; omega)
      (by dsimp only [cFin]; rdsl_excess_le) (by omega)
  refine ⟨(Nat.add_le_add (Nat.add_le_add hiW hfW) le_rfl).trans
    (le_fig8AtomicStepBound_linear q qepC B0 _ rfl (by dsimp only [L] at *; omega)),
    by dsimp only [cInit]; rdsl_sizeW_le, by dsimp only [cFin]; rdsl_sizeW_le⟩

private theorem hooksE_mono_multi {γvT svT ssvT rsvT hsT : Ty S_cka}
    {q qepC qR Hr : ℕ} (hqR : qR ≤ 2 * q + 2)
    {hk : HooksC OO_cka mAdIf γvT svT ssvT rsvT hsT}
    (hhkE : let B0 := (q + 1) * (maxForwardJumps + 1)
      HooksExcessBounded B0 ckaSampC (fsMultiQueryC qepC qR B0) hk
        (350 * (q + 1) + fsMultiQueryC qepC qR B0 .cs + 3000)
        (fsMultiQueryC qepC qR B0 .cs + fsMultiQueryC qepC qR B0 .tr +
          fsMultiQueryC qepC qR B0 .ch + 762000) Hr)
    (hHr : let B0 := (q + 1) * (maxForwardJumps + 1)
      Hr ≤ 14000 * (q + 1) + 18 * bits (qepC + 1) + 50 * B0 + 3 * bits B0 + 9800000) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    HooksExcessBounded B0 ckaSampC (fsMultiQueryC qepC qR B0) hk
      (3350 * (q + 1) + 6 * bits (qepC + 1) + 10 * B0 + 53000)
      (9000 * (q + 1) + 18 * bits (qepC + 1) + 30 * B0 + 4820000)
      (14000 * (q + 1) + 18 * bits (qepC + 1) + 50 * B0 + 3 * bits B0 + 9800000) := by
  obtain ⟨hqCs, hqTr, hqCh, -, -⟩ := fsMultiQueryC_bounds_all qepC qR ((q + 1) * (maxForwardJumps + 1))
  exact hhkE.mono (by omega) (by omega) hHr

private theorem multi_size_common_bits {q qepC qR : ℕ}
    (hqepC : qepC ≤ q + 11) (hqR : qR ≤ 2 * q + 2) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    bits B0 ≤ bits (q + 1) + 15 ∧ bits qepC ≤ bits (q + 1) + 15 ∧
    bits maxForwardJumps ≤ bits (q + 1) + 15 ∧ bits (qepC + qR + B0 + 1) ≤ bits (q + 1) + 15 := by
  intro B0
  have hmfj : maxForwardJumps = 25000 := rfl
  exact ⟨bits_le_bits_succ_add15 (by dsimp only [B0]; rw [hmfj]; omega),
    bits_le_bits_succ_add15 (by omega), bits_le_bits_succ_add15 (by rw [hmfj]; omega),
    bits_le_bits_succ_add15 (by dsimp only [B0]; rw [hmfj]; omega)⟩

private theorem redFSAuthDFMulti_mode_bits {q qepC : ℕ} {tL : Option ℕ} {t : ℕ}
    (hqepC : qepC ≤ q + 11) (ht : t ≤ qepC + 3) (htL : ∀ x, tL = some x → x ≤ qepC + 3) :
    let mo : Mode := ⟨true, tL, t⟩
    mo.tL.getD 0 ≤ qepC + 3 ∧ mo.tH ≤ qepC + 6 ∧
    bits mo.tStar ≤ bits (q + 1) + 15 ∧ bits (mo.tL.getD 0) ≤ bits (q + 1) + 15 ∧
    bits mo.tH ≤ bits (q + 1) + 15 := by
  intro mo
  have htL0 : mo.tL.getD 0 ≤ qepC + 3 := by cases tL with | none => simp [mo] | some x => exact htL x rfl
  have htH0 : mo.tH ≤ qepC + 6 := (healEpoch_le_add2 htL0).trans (by omega)
  exact ⟨htL0, htH0, bits_le_bits_succ_add15 (by dsimp only [mo]; omega),
    bits_le_bits_succ_add15 (by omega), bits_le_bits_succ_add15 (by omega)⟩

private theorem redFSAuthDFMultiProg_bounds (q qepC qR : ℕ) (la : Bool) (tL : Option ℕ) (t : ℕ)
    (hqepC : qepC ≤ q + 11) (ht : t ≤ qepC + 3)
    (htL : ∀ x, tL = some x → x ≤ qepC + 3) (hqR : qR ≤ 2 * q + 2) :
    Stage2MultiBounds q qepC qR
      (ckas! redFSAuthDFMultiProg (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 qepC maxForwardJumps la tL t) := by
  let L := q + 1
  let B0 := (q + 1) * (maxForwardJumps + 1)
  let mo : Mode := ⟨true, tL, t⟩
  let qC := fsMultiQueryC qepC qR B0
  let qS := fsMultiQueryS qepC qR B0
  obtain ⟨htL0, htH0, hbtS, hbtL, hbtH⟩ := redFSAuthDFMulti_mode_bits hqepC ht htL
  obtain ⟨-, -, -, hqDl, hqIj⟩ := fsMultiQueryC_bounds_all qepC qR B0
  obtain ⟨hifW, hiS, hfS⟩ := ckas! multiInitFinish_bounds q qepC qR 3 mo mo la (Or.inr rfl) ht htL0 ht htL0
  rcases ckas! hooksFSMultiDFC_bounds B0 L B0 1 mo la le_rfl qC qS with ⟨hhkC, hhkE, hhkS⟩
  have hhkE' := hooksE_mono_multi hqR hhkE (by dsimp only [B0, L, qC] at hqDl hqIj ⊢; omega)
  have hhdS := implECDF_sizeW_le_local (ckas! hooksFSMultiDFC L B0 1 mo la)
    _ _ _ L qepC maxForwardJumps mo hhkS (Γ' := [mEsTy, smqdfT]) .v0 .v1
  simp only [rdsl_sizeW, fsMultiQueryS_apply, qS] at hhdS
  obtain ⟨hbB0, hbqep, hbmfj, hbqSum⟩ := multi_size_common_bits hqepC hqR
  exact ⟨⟨hifW,
      implECDF_or_shifted_multi_compCostW_le false false _ q qepC 0 3 mo mo
        (Or.inl ⟨rfl, rfl⟩) ht htL0 ht htL0 (Nat.zero_le _) hhkC hhkE'⟩,
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hiS hhdS) hfS) le_rfl).trans
      (le_size_bound_of_bR fun bR h2bL => by
        clear hhkC hhkE hhkE' hhkS hifW hiS hhdS hfS
        dsimp only [B0, L, mo] at *
        omega),
    (ckas! redFSAuthDFMultiProg_totalQueries L B0 1 qepC maxForwardJumps la tL t q).trans (by omega)⟩

private theorem redFSAuthDFPaperMultiProg_bounds (q qepC qR : ℕ) (la : Bool) (tL : Option ℕ) (t : ℕ)
    (hqepC : qepC ≤ q + 11) (ht : t ≤ qepC + 3)
    (htL : ∀ x, tL = some x → x ≤ qepC + 3) (hqR : qR ≤ 2 * q + 2) :
    Stage2MultiBounds q qepC qR
      (ckas! redFSAuthDFPaperMultiProg (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 qepC maxForwardJumps la tL t) := by
  let L := q + 1
  let B0 := (q + 1) * (maxForwardJumps + 1)
  let mo : Mode := ⟨true, tL, t⟩
  let qC := fsMultiQueryC qepC qR B0
  let qS := fsMultiQueryS qepC qR B0
  obtain ⟨htL0, htH0, hbtS, hbtL, hbtH⟩ := redFSAuthDFMulti_mode_bits hqepC ht htL
  obtain ⟨hqCs, -, -, hqDl, hqIj⟩ := fsMultiQueryC_bounds_all qepC qR B0
  obtain ⟨hifW, hiS, hfS⟩ := ckas! multiInitFinish_bounds q qepC qR 3 mo mo la (Or.inr rfl) ht htL0 ht htL0
  rcases ckas! hooksFSMultiC_bounds B0 L B0 1 mo false la le_rfl qC qS with ⟨hhkC, hhkE, hhkS⟩
  have hhkE' := hooksE_mono_multi hqR hhkE (by dsimp only [B0, L, qC] at hqCs hqDl hqIj ⊢; omega)
  have hhdS := DFProgSizeBounds.implECDFPaper_sizeW_le (ckas! hooksFSMultiC L B0 1 mo false la)
    _ _ _ L qepC maxForwardJumps mo hhkS (Γ' := [mEsTy, smqdfT]) .v0 .v1
  simp only [rdsl_sizeW, fsMultiQueryS_apply, qS] at hhdS
  obtain ⟨hbB0, hbqep, hbmfj, hbqSum⟩ := multi_size_common_bits hqepC hqR
  have hPap := DFProgBoundsPaper.implECDFPaper_costW_le (ckaOpC B0) ckaSampC qC
    (ckas! hooksFSMultiC L B0 1 mo false la) L 3 qepC maxForwardJumps
    (modeCfgEC OO_cka mo) mo.policy (Γ' := [mEsTy, smqdfT]) .v0 .v1
  have hDf := implECDF_or_shifted_multi_compCostW_le false false (ckas! hooksFSMultiC L B0 1 mo false la)
    q qepC 0 3 mo mo (Or.inl ⟨rfl, rfl⟩) ht htL0 ht htL0 (Nat.zero_le _) hhkC hhkE'
  exact ⟨⟨hifW, (Nat.add_le_add_right hPap 200000).trans hDf⟩,
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hiS hhdS) hfS) le_rfl).trans
      (le_size_bound_of_bR fun bR h2bL => by
        clear hhkC hhkE hhkE' hhkS hifW hiS hhdS hfS hPap hDf
        dsimp only [B0, L, mo] at *
        omega),
    (ckas! redFSAuthDFPaperMultiProg_totalQueries L B0 1 qepC maxForwardJumps la tL t q).trans (by omega)⟩

private theorem redFSAuthDFShiftedPaperMultiGenProg_bounds
    (q qepC qR Δcka l tStar : ℕ) (authH la : Bool)
    (haΔ : (authH = true ∧ Δcka = 1) ∨ (authH = false ∧ Δcka = 0))
    (hqepC : qepC ≤ q + 11) (hl : l ≤ qepC + 3) (htStar : tStar ≤ qepC + 3) (hqR : qR ≤ 2 * q + 2) :
    Stage2MultiBounds q qepC qR
      (ckas! redFSAuthDFShiftedPaperMultiGenProg (q + 1) ((q + 1) * (maxForwardJumps + 1)) Δcka
        qepC maxForwardJumps l tStar authH la) := by
  let L := q + 1
  let B0 := (q + 1) * (maxForwardJumps + 1)
  let moHk : Mode := ⟨authH, some (l - 1), tStar⟩
  let mo : Mode := ⟨true, some (l - 1), tStar⟩
  let qC := fsMultiQueryC qepC qR B0
  let qS := fsMultiQueryS qepC qR B0
  have hΔle : Δcka ≤ 1 := by rcases haΔ with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  have hbΔ : ((!authH) = false ∧ 2 + Δcka = 3) ∨ ((!authH) = true ∧ 2 + Δcka = 2) := by
    rcases haΔ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact Or.inl ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩]
  have hΔ23 : 2 + Δcka = 2 ∨ 2 + Δcka = 3 := by
    rcases haΔ with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [exact Or.inr rfl; exact Or.inl rfl]
  have htLHk0 : moHk.tL.getD 0 ≤ qepC + 3 := by simp [moHk]; omega
  have htL0 : mo.tL.getD 0 ≤ qepC + 3 := by simp [mo]; omega
  have htHHk0 : moHk.tH ≤ qepC + 6 := (healEpoch_le_add2 htLHk0).trans (by omega)
  obtain ⟨hqCs, -, -, hqDl, hqIj⟩ := fsMultiQueryC_bounds_all qepC qR B0
  obtain ⟨hifW, hiS, hfS⟩ := ckas! multiInitFinish_bounds q qepC qR (2 + Δcka) moHk mo la hΔ23
    htStar htLHk0 htStar htL0
  rcases ckas! hooksFSMultiC_bounds B0 L B0 Δcka moHk false la hΔle qC qS with ⟨hhkC, hhkE, hhkS⟩
  have hhkE' := hooksE_mono_multi hqR hhkE (by dsimp only [B0, L, qC] at hqCs hqDl hqIj ⊢; omega)
  have hhdS := DFProgSizeBounds.implECDFShiftedPaperGen_sizeW_le (!authH)
    (ckas! hooksFSMultiC L B0 Δcka moHk false la)
    _ _ _ L l (2 + Δcka) qepC maxForwardJumps tStar mo hΔ23.symm hhkS (Γ' := [mEsTy, smqdfT]) .v0 .v1
  simp only [rdsl_sizeW, fsMultiQueryS_apply, qS] at hhdS
  obtain ⟨hbB0, hbqep, hbmfj, hbqSum⟩ := multi_size_common_bits hqepC hqR
  have hbl := bits_le_bits_succ_add15 (by omega : l ≤ 32768 * (q + 1))
  have hbt := bits_le_bits_succ_add15 (by omega : tStar ≤ 32768 * (q + 1))
  have hbtSHk := bits_le_bits_succ_add15 (by dsimp only [moHk]; omega : moHk.tStar ≤ 32768 * (q + 1))
  have hbtHHk := bits_le_bits_succ_add15 (by omega : moHk.tH ≤ 32768 * (q + 1))
  have hbtS := bits_le_bits_succ_add15 (by dsimp only [mo]; omega : mo.tStar ≤ 32768 * (q + 1))
  have hbtL := bits_le_bits_succ_add15 (by omega : mo.tL.getD 0 ≤ 32768 * (q + 1))
  exact ⟨⟨hifW,
      implECDF_or_shifted_multi_compCostW_le true (!authH) _ q qepC l (2 + Δcka) moHk mo
        hbΔ htStar htLHk0 htStar htL0 hl hhkC hhkE'⟩,
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hiS hhdS) hfS) le_rfl).trans
      (le_size_bound_of_bR fun bR h2bL => by
        clear hhkC hhkE hhkE' hhkS hifW hiS hhdS hfS
        dsimp only [B0, L, mo, moHk] at *
        omega),
    (ckas! Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2.redFSAuthDFShiftedPaperMultiGenProg_totalQueries
      L B0 Δcka qepC maxForwardJumps l tStar authH la q).trans (by omega)⟩

/-! ### 5. Bucket Multi-Session Helper & Hook Bounds -/

private theorem validGuessBucketParPaperE_bounds (B0 : ℕ) (tL : Option ℕ) (par : Bool)
    {Γ'} (e : Expr OO_cka Γ' .nat) :
    (validGuessBucketParPaperE 4 tL par e).cost ≤ 3 * e.cost + (2 * bits (tL.getD 0) + 80) ∧
    exE B0 (validGuessBucketParPaperE 4 tL par e) ≤ 4 * exE B0 e ∧
    szE B0 (validGuessBucketParPaperE 4 tL par e) ≤ 4 * szE B0 e + (4 * bits (tL.getD 0) + 150) := by
  cases par <;> rdsl_ub! using [cka! optNatLit_bounds B0]

private theorem lookupMultiDFBucketFC_bounds (B0 L : ℕ) {qC qS : FSHdrTag → ℕ} {Γ'}
    (hE : Expr OO_cka Γ' mbHsTy) (tE : Expr OO_cka Γ' .nat) (ikE : Expr OO_cka Γ' (.base .i)) :
    (ckas! lookupMultiDFBucketFC L hE tE ikE).cost ≤ hE.cost + tE.cost + ikE.cost + 30 * L + 400 ∧
    exC B0 qC (ckas! lookupMultiDFBucketFC L hE tE ikE) ≤ exE B0 hE + exE B0 tE + exE B0 ikE + 10 * L + 210 ∧
    szC B0 qS (ckas! lookupMultiDFBucketFC L hE tE ikE) ≤ szE B0 hE + szE B0 tE + szE B0 ikE + bits L + 800 := by
  rdsl_ub! using [cka! tableLookupE_bounds B0]

private theorem regSessMultiDFBucketE_bounds (B0 L : ℕ) (tL : Option ℕ) {Γ'}
    (hE : Expr OO_cka Γ' mbHsTy) (tE : Expr OO_cka Γ' .nat) (ikE : Expr OO_cka Γ' (.base .i)) :
    (cka! regSessMultiDFBucketE L tL hE tE ikE).cost ≤
      hE.cost + tE.cost + ikE.cost + 120 * L + 2 * bits (healEpoch tL) + 600 ∧
    exE B0 (cka! regSessMultiDFBucketE L tL hE tE ikE) ≤ exE B0 hE + exE B0 tE + exE B0 ikE + 20 * L ∧
    szE B0 (cka! regSessMultiDFBucketE L tL hE tE ikE) ≤
      szE B0 hE + szE B0 tE + szE B0 ikE + 6 * bits L + 2 * bits (healEpoch tL) + 800 := by
  have hbLm1 : bits (L - 1) ≤ bits L := _root_.ReductionDsl.bits_mono (Nat.sub_le L 1)
  have hbLs : bits L ≤ L + 1 := bits_le_succ L
  rdsl_ub!

private theorem regSessOptMultiDFBucketE_bounds (B0 L : ℕ) (tL : Option ℕ) {Γ'}
    (hE : Expr OO_cka Γ' mbHsTy) (tE : Expr OO_cka Γ' .nat) (sidE : Expr OO_cka Γ' (.opt (.base .i))) :
    (cka! regSessOptMultiDFBucketE L tL hE tE sidE).cost ≤
      hE.cost + tE.cost + sidE.cost + 240 * L + 4 * bits (healEpoch tL) + 1300 ∧
    exE B0 (cka! regSessOptMultiDFBucketE L tL hE tE sidE) ≤ exE B0 hE + exE B0 tE + exE B0 sidE + 40 * L ∧
    szE B0 (cka! regSessOptMultiDFBucketE L tL hE tE sidE) ≤
      szE B0 hE + szE B0 tE + szE B0 sidE + 12 * bits L + 4 * bits (healEpoch tL) + 1700 := by
  rdsl_ub! using [cka! regSessMultiDFBucketE_bounds B0 L tL]

private theorem rootFSMultiDFBucketC_bounds (B0 L qep : ℕ) (tL : Option ℕ) (par : Bool)
    {qC qS : FSHdrTag → ℕ} {Γ'} (hE : Expr OO_cka Γ' mbHsTy) (tE : Expr OO_cka Γ' .nat)
    (ikE : Expr OO_cka Γ' (.base .i)) (σE : Expr OO_cka Γ' (.base .sig)) :
    (ckas! rootFSMultiDFBucketC L 4 qep tL par hE tE ikE σE).cost ≤
      hE.cost + tE.cost + ikE.cost + σE.cost + 30 * L + bits (qep + 1) +
        3 * bits (healEpoch tL) + 2 * bits (tL.getD 0) + 650 ∧
    exC B0 qC (ckas! rootFSMultiDFBucketC L 4 qep tL par hE tE ikE σE) ≤
      exE B0 hE + exE B0 tE + exE B0 ikE + exE B0 σE + 20 * L + 2500 ∧
    szC B0 qS (ckas! rootFSMultiDFBucketC L 4 qep tL par hE tE ikE σE) ≤
      szE B0 hE + szE B0 tE + szE B0 ikE + szE B0 σE + 2 * bits L + bits (qep + 1) +
        3 * bits (healEpoch tL) + 4 * bits (tL.getD 0) + 4500 := by
  rdsl_ub! using [cka! optNatLit_bounds B0, cka! validGuessBucketParPaperE_bounds B0 tL par,
    ckas! lookupMultiDFBucketFC_bounds B0 (qC := qC) (qS := qS)]

private theorem postLeakDFBucketE_bounds (B0 : ℕ) (tL : Option ℕ)
    {vpT : Ty S_cka} {Γ'} (ctxE : Expr OO_cka Γ' (cGsTy vpT)) :
    (postLeakDFBucketE (O' := OO_cka) tL ctxE).cost ≤ ctxE.cost + 2 * bits (tL.getD 0) + 50 ∧
    exE B0 (postLeakDFBucketE (O' := OO_cka) tL ctxE) ≤ exE B0 ctxE ∧
    szE B0 (postLeakDFBucketE (O' := OO_cka) tL ctxE) ≤ szE B0 ctxE + 2 * bits (tL.getD 0) + 50 := by
  rdsl_ub! using [cka! optNatLit_bounds B0]

private theorem rootFSMultiDFBucketPaperC_bounds (B0 L qep : ℕ) (tL : Option ℕ) (par : Bool)
    {qC qS : FSHdrTag → ℕ} {Γ'} (hE : Expr OO_cka Γ' mbHsTy) (tE : Expr OO_cka Γ' .nat)
    (plE : Expr OO_cka Γ' .bool) (ikE : Expr OO_cka Γ' (.base .i)) (σE : Expr OO_cka Γ' (.base .sig)) :
    (ckas! rootFSMultiDFBucketPaperC L 4 qep tL par hE tE plE ikE σE).cost ≤
      hE.cost + tE.cost + plE.cost + ikE.cost + σE.cost + 30 * L + bits (qep + 1) +
        3 * bits (healEpoch tL) + 2 * bits (tL.getD 0) + 700 ∧
    exC B0 qC (ckas! rootFSMultiDFBucketPaperC L 4 qep tL par hE tE plE ikE σE) ≤
      exE B0 hE + exE B0 tE + exE B0 plE + exE B0 ikE + exE B0 σE + 20 * L + 2500 ∧
    szC B0 qS (ckas! rootFSMultiDFBucketPaperC L 4 qep tL par hE tE plE ikE σE) ≤
      szE B0 hE + szE B0 tE + szE B0 plE + szE B0 ikE + szE B0 σE + 2 * bits L + bits (qep + 1) +
        3 * bits (healEpoch tL) + 4 * bits (tL.getD 0) + 4600 := by
  rdsl_ub! using [cka! optNatLit_bounds B0, cka! validGuessBucketParPaperE_bounds B0 tL par,
    ckas! lookupMultiDFBucketFC_bounds B0 (qC := qC) (qS := qS)]

private theorem corrAllowedChoiceE_bounds (vpT : Ty S_cka) (B0 : ℕ) (paper : Bool) (L : ℕ) {Γ'}
    (s0 : Expr OO_cka Γ' (cGsTy vpT)) (p0 : Expr OO_cka Γ' .bool) :
    (cka! corrAllowedChoiceE paper L s0 p0).cost ≤ s0.cost + p0.cost + 300 * L + 150 ∧
    exE B0 (cka! corrAllowedChoiceE paper L s0 p0) ≤ 2 * (exE B0 s0 + exE B0 p0) ∧
    szE B0 (cka! corrAllowedChoiceE paper L s0 p0) ≤ 2 * (szE B0 s0 + szE B0 p0) + 4 * bits L + 200 := by
  cases paper <;>
    refine ⟨by first | exact cCorrAllowedE_cost_le L s0 p0 | exact cCorrAllowedPaperE_cost_le L s0 p0,
      by dsimp only [corrAllowedChoiceE]; rdsl_ub!, by dsimp only [corrAllowedChoiceE]; rdsl_ub!⟩

private theorem fsMultiDFBucketRevealC_bounds (L B0 qep qR : ℕ) (la : Bool) {Γ'}
    (hE : Expr OO_cka Γ' mbHsTy) (cE : Expr OO_cka Γ' (cGsTy mVpTy))
    (pE : Expr OO_cka Γ' .bool) (vpE : Expr OO_cka Γ' mVpTy) :
    (ckas! fsMultiDFBucketRevealC L la hE cE pE vpE).cost ≤
      2 * (hE.cost + cE.cost + pE.cost + vpE.cost) + (2500 * L + 15000) ∧
    exC B0 (fsMultiQueryC qep qR B0) (ckas! fsMultiDFBucketRevealC L la hE cE pE vpE) ≤
      4 * (exE B0 hE + exE B0 cE + exE B0 pE + exE B0 vpE) +
        (350 * L + 6 * bits (qep + 1) + 1500 * qR + 10 * B0 + 55000) ∧
    szC B0 (fsMultiQueryS qep qR B0) (ckas! fsMultiDFBucketRevealC L la hE cE pE vpE) ≤
      4 * (szE B0 hE + szE B0 cE + szE B0 pE + szE B0 vpE) +
        (10 * bits L + 16 * bits (qep + qR + B0 + 1) + 13000) := by
  rdsl_ub! using [cka! anyExtMultiDFVRE_bounds B0, cka! unliftMultiVRE_bounds B0,
    fsMultiQueryC_cs, fsMultiQueryS_apply]

private theorem fsMultiDFBucketPaperStartRecvC_bounds (L B0 qep qR : ℕ) (tL : Option ℕ) (par : Bool)
    {Γ'} (hE : Expr OO_cka Γ' mbHsTy) (cE : Expr OO_cka Γ' (cGsTy mVpTy))
    (pE : Expr OO_cka Γ' .bool) (tE : Expr OO_cka Γ' .nat)
    (γE : Expr OO_cka Γ' (.base .γ)) (σE : Expr OO_cka Γ' (.base .sig)) (tnE : Expr OO_cka Γ' (.base .t)) :
    (ckas! fsMultiDFBucketPaperStartRecvC L 4 qep tL par hE cE pE tE γE σE tnE).cost ≤
      2 * (hE.cost + cE.cost + pE.cost + tE.cost + γE.cost + σE.cost + tnE.cost) +
        (2500 * L + 4 * bits (qep + 1) + 35 * bits (healEpoch tL) + 10 * bits (tL.getD 0) + (B0 + 1) + 15000) ∧
    exC B0 (fsMultiQueryC qep qR B0) (ckas! fsMultiDFBucketPaperStartRecvC L 4 qep tL par hE cE pE tE γE σE tnE) ≤
      4 * (exE B0 hE + exE B0 cE + exE B0 pE + exE B0 tE + exE B0 γE + exE B0 σE + exE B0 tnE) +
        (350 * L + 6 * bits (qep + 1) + 1500 * qR + 10 * B0 + 55000) ∧
    szC B0 (fsMultiQueryS qep qR B0) (ckas! fsMultiDFBucketPaperStartRecvC L 4 qep tL par hE cE pE tE γE σE tnE) ≤
      4 * (szE B0 hE + szE B0 cE + szE B0 pE + szE B0 tE + szE B0 γE + szE B0 σE + szE B0 tnE) +
        (13 * bits L + 5 * bits (healEpoch tL) + 6 * bits (tL.getD 0) + bits (qep + 1) + 12000) := by
  rdsl_ub! using [cka! postLeakDFBucketE_bounds B0 tL, cka! validGuessBucketParPaperE_bounds B0 tL par,
    ckas! lookupMultiDFBucketFC_bounds B0 (qC := fsMultiQueryC qep qR B0) (qS := fsMultiQueryS qep qR B0),
    cka! regSessMultiDFBucketE_bounds B0 L tL]

private theorem hooksFSMultiDFBucketC_bounds (L B0 qep qR : ℕ) (tL : Option ℕ) (par la : Bool) :
    HooksCostBounded (ckas! hooksFSMultiDFBucketC L B0 1 4 qep tL par la)
      (2500 * L + 4 * bits (qep + 1) + 35 * bits (healEpoch tL) + 10 * bits (tL.getD 0) + (B0 + 1) + 15000) ∧
    HooksExcessBounded B0 ckaSampC (fsMultiQueryC qep qR B0)
      (ckas! hooksFSMultiDFBucketC L B0 1 4 qep tL par la)
      (350 * L + 6 * bits (qep + 1) + 1500 * qR + 10 * B0 + 55000)
      (4900000 + 18 * bits (qep + 1) + 4500 * qR + 30 * B0)
      (9800000 + 12 * bits (qep + 1) + 5000 * qR + 40 * B0 + 3 * bits B0 + 500 * L) ∧
    HooksSizeBounded B0 ckaSampS (fsMultiQueryS qep qR B0)
      (ckas! hooksFSMultiDFBucketC L B0 1 4 qep tL par la)
      (86 * bits L + 31 * bits (healEpoch tL) + 8 * bits (tL.getD 0) + bits (qep + 1) +
        16 * bits (qep + qR + B0 + 1) + 30000)
      (48 * bits (qep + qR + B0 + 1) + 40000)
      (4 * bits L + 5 * bits B0 + 32 * bits (qep + qR + B0 + 1) + 30000) := by
  have hbB := bits_le_succ B0
  refine mkHooksBounds (ckas! hooksFSMultiDFBucketC L B0 1 4 qep tL par la)
    (fun _ _ _ _ _ _ _ => by
      dsimp only [hooksFSMultiDFBucketC]
      rdsl_ub! using [ckas! rootFSMultiDFBucketC_bounds B0 L qep tL par
          (qC := fsMultiQueryC qep qR B0) (qS := fsMultiQueryS qep qR B0),
        cka! regSessOptMultiDFBucketE_bounds B0 L tL])
    (fun _ _ _ _ _ _ _ => by
      dsimp only [hooksFSMultiDFBucketC]
      rdsl_ub! using [cka! optNatLit_bounds B0, cka! validGuessBucketParPaperE_bounds B0 tL par,
        ckas! lookupMultiDFBucketFC_bounds B0 (qC := fsMultiQueryC qep qR B0) (qS := fsMultiQueryS qep qR B0),
        cka! regSessMultiDFBucketE_bounds B0 L tL])
    (fun _ _ _ _ _ _ _ _ => by
      dsimp only [hooksFSMultiDFBucketC]
      rdsl_ub! using [fsMultiQueryC_cs, fsMultiQueryC_tr, fsMultiQueryC_ch, fsMultiQueryS_apply])
    (fun _ _ _ _ _ _ _ _ => by
      dsimp only [hooksFSMultiDFBucketC]
      rdsl_ub! using [cka! fsTransFindE_bounds B0, cka! fsTransFilterE_bounds B0,
        fsMultiQueryC_dl, fsMultiQueryC_ij, fsMultiQueryS_apply])
    (fun _ _ _ _ _ => by dsimp only [hooksFSMultiDFBucketC]; rdsl_ub!)
    (fun h c p vp => by
      have hr := ckas! fsMultiDFBucketRevealC_bounds L B0 qep qR la h c p vp
      dsimp only [hooksFSMultiDFBucketC]
      exact ⟨hr.1.trans (by omega), hr.2.1, hr.2.2.trans (by omega)⟩)

private theorem hooksFSMultiDFBucketPaperC_bounds (L B0 qep qR : ℕ) (tL : Option ℕ) (par la : Bool) :
    HooksCostBounded (ckas! hooksFSMultiDFBucketPaperC L B0 1 4 qep tL par la)
      (2500 * L + 4 * bits (qep + 1) + 35 * bits (healEpoch tL) + 10 * bits (tL.getD 0) + (B0 + 1) + 15000) ∧
    HooksExcessBounded B0 ckaSampC (fsMultiQueryC qep qR B0)
      (ckas! hooksFSMultiDFBucketPaperC L B0 1 4 qep tL par la)
      (350 * L + 6 * bits (qep + 1) + 1500 * qR + 10 * B0 + 55000)
      (4900000 + 18 * bits (qep + 1) + 4500 * qR + 30 * B0)
      (9880000 + 18 * bits (qep + 1) + 6500 * qR + 50 * B0 + 3 * bits B0 + 700 * L) ∧
    HooksSizeBounded B0 ckaSampS (fsMultiQueryS qep qR B0)
      (ckas! hooksFSMultiDFBucketPaperC L B0 1 4 qep tL par la)
      (86 * bits L + 31 * bits (healEpoch tL) + 8 * bits (tL.getD 0) + bits (qep + 1) +
        16 * bits (qep + qR + B0 + 1) + 30000)
      (48 * bits (qep + qR + B0 + 1) + 40000)
      (8 * bits L + 5 * bits B0 + 48 * bits (qep + qR + B0 + 1) + 45000) := by
  have hbB := bits_le_succ B0
  refine mkHooksBounds (ckas! hooksFSMultiDFBucketPaperC L B0 1 4 qep tL par la)
    (fun _ _ _ _ _ _ _ => by
      dsimp only [hooksFSMultiDFBucketPaperC]
      rdsl_ub! using [cka! postLeakDFBucketE_bounds B0 tL,
        ckas! rootFSMultiDFBucketPaperC_bounds B0 L qep tL par
          (qC := fsMultiQueryC qep qR B0) (qS := fsMultiQueryS qep qR B0),
        cka! regSessOptMultiDFBucketE_bounds B0 L tL])
    (fun h c p t γ σ tn => by
      have hr := ckas! fsMultiDFBucketPaperStartRecvC_bounds L B0 qep qR tL par h c p t γ σ tn
      dsimp only [hooksFSMultiDFBucketPaperC]
      exact ⟨hr.1, hr.2.1, hr.2.2.trans (by omega)⟩)
    (fun _ _ _ _ _ _ _ _ => by
      dsimp only [hooksFSMultiDFBucketPaperC]
      rdsl_ub! using [fsMultiQueryC_cs, fsMultiQueryC_tr, fsMultiQueryC_ch, fsMultiQueryS_apply])
    (fun _ _ _ _ _ _ _ _ => by
      dsimp only [hooksFSMultiDFBucketPaperC]
      rdsl_ub! using [cka! fsTransFindE_bounds B0, cka! fsTransFilterE_bounds B0,
        fsMultiQueryC_cs, fsMultiQueryC_dl, fsMultiQueryC_ij, fsMultiQueryS_apply])
    (fun _ _ _ _ _ => by dsimp only [hooksFSMultiDFBucketPaperC]; rdsl_ub!)
    (fun h c p vp => by
      have hr := ckas! fsMultiDFBucketRevealC_bounds L B0 qep qR la h c p vp
      dsimp only [hooksFSMultiDFBucketPaperC]
      exact ⟨hr.1.trans (by omega), hr.2.1, hr.2.2.trans (by omega)⟩)

private theorem initFSMultiDFBucketEStateC_bounds (paper : Bool) (B0 L qep : ℕ) (tL : Option ℕ)
    (par : Bool) {qC qS : FSHdrTag → ℕ} :
    let c := cond paper
      (ckas! initFSMultiDFBucketPaperEStateC L 4 qep tL par (Γ' := [.unit]) (.bool false))
      (ckas! initFSMultiDFBucketEStateC L 4 qep tL par (Γ' := [.unit]) (.bool false))
    c.cost ≤ 2000 * L + bits (qep + 1) + 25 * bits (healEpoch tL) + 2 * bits (tL.getD 0) + 12000 ∧
    exC B0 qC c ≤ 300 * L + 6000 ∧
    szC B0 qS c ≤ 70 * bits L + bits (qep + 1) + 25 * bits (healEpoch tL) + 4 * bits (tL.getD 0) + 20000 := by
  cases paper <;> dsimp only [cond]
  · rdsl_ub! using [ckas! rootFSMultiDFBucketC_bounds B0 L qep tL par (qC := qC) (qS := qS),
      cka! regSessOptMultiDFBucketE_bounds B0 L tL]
  · rdsl_ub! using [ckas! rootFSMultiDFBucketPaperC_bounds B0 L qep tL par (qC := qC) (qS := qS),
      cka! regSessOptMultiDFBucketE_bounds B0 L tL]

private theorem bucketMultiFinish_bounds (paper : Bool) (L B0 qep maxSkip : ℕ) (la : Bool)
    (tL : Option ℕ) (par : Bool) {qC qS : FSHdrTag → ℕ} :
    let cFin := cond paper
      (ckas! redFSAuthDFPaperMultiBucketProgGen L B0 1 4 qep maxSkip la tL par).finish
      (ckas! redFSAuthDFMultiBucketProg L B0 1 4 qep maxSkip la tL par).finish
    cFin.cost ≤ 240 * L + 2 * bits (tL.getD 0) + 400 ∧
    exC B0 qC cFin ≤ 30 ∧
    szC B0 qS cFin ≤ 10 * bits L + 4 * bits (tL.getD 0) + 700 := by
  cases paper <;> dsimp only [cond, redFSAuthDFPaperMultiBucketProgGen, redFSAuthDFMultiBucketProg] <;>
    rdsl_ub! using [cka! optNatLit_bounds B0]

/-! ### 6. Bucket Handle Cost/Size & Mode Bounds -/

local macro "bucket_6branch_costW!" hk:term "," H:term "," Ho:term "," Hs:term "," Hr:term ","
    L:term "," Δ:term "," hΔ:term "," qep:term "," maxSkip:term "," C_inj:term "," cfg:term ","
    hcfgC:term "," hcfgE:term "," hhkC:term "," hhkE:term "," vpT:term "," br5C:term "," br5E:term : tactic =>
  `(tactic| (
    let M := 3 * $H + 2 * $Ho + $Hs + $Hr + 6000 * $L + 5 * bits $qep + 2 * ($maxSkip + 1) + $C_inj + 44000
    refine (caseSum6_bind_ret_compCostW_le (M := M) (by rdsl_ub!) (by rdsl_ub!)
      (compCostW_le_of_parts (a := 2 * $H + 800 * $L + 5 * bits $qep + 3000) (b := $Ho + $Hs + 100)
        (by rdsl_ub! using [cEpMgmtE_any_cost_le (O' := OO_cka) (vpT := $vpT) $Δ $qep $hΔ,
              vSendC_any_cost_le $hk $H $hhkC, cRecordE_any_cost_le (O' := OO_cka) (vpT := $vpT) $L $Δ $hΔ])
        (by rdsl_ub! using [vSendC_excessUB_le $hk $Ho $Hs $Hr $hhkE]) (by dsimp only [M]; omega))
      (compCostW_le_of_parts (a := 50) (b := 0) (by rdsl_ub!) (by rdsl_ub!) (by dsimp only [M]; omega))
      (compCostW_le_of_parts (a := 3 * $H + 800 * $L + 2 * $maxSkip + 5600) (b := 2 * $Ho + $Hr + 150 * $L + 32100)
        (by rdsl_ub! using [deliverEC_any_cost_le $hk $H $L $maxSkip $cfg $hhkC])
        (by rdsl_ub! using [deliverEC_any_excessUB_le $hk $Ho $Hs $Hr $L $maxSkip $cfg $hhkE])
        (by dsimp only [M]; omega))
      (compCostW_le_of_parts (a := 3 * $H + 800 * $L + bits $qep + $C_inj + 5200) (b := 2 * $Ho + $Hr + 150 * $L + 700)
        (by rdsl_ub! using [injectEC_anyCfg_cost_le $hk $H $L $Δ $qep $C_inj $hΔ $cfg $hcfgC $hhkC])
        (by rdsl_ub! using [injectEC_anyCfg_excessUB_le $hk $Ho $Hs $Hr $L $Δ $qep $cfg $hcfgE $hhkE])
        (by dsimp only [M]; omega))
      (compCostW_le_of_parts (a := $H + 5900 * $L + 5000) (b := $Ho + $Hr + 1000)
        $br5C $br5E (by dsimp only [M]; omega))
      (compCostW_le_of_parts (a := 3 * $H + 800 * $L + bits $qep + $C_inj + 5400) (b := 2 * $Ho + $Hr + 300 * $L + 1200)
        (by rdsl_ub! using [deliverForgeEC_anyCfg_cost_le $hk $H $L $Δ $qep $C_inj $hΔ $cfg $hcfgC $hhkC])
        (by rdsl_ub! using [deliverForgeEC_anyCfg_excessUB_le $hk $Ho $Hs $Hr $L $Δ $qep $cfg $hcfgE $hhkE])
        (by dsimp only [M]; omega))).trans (by dsimp only [M]; omega)))

private theorem bucketHandleC_fsMulti_compCostW_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (paper : Bool) (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT)
    (H Ho Hs Hr L Δ qep maxSkip C_inj : ℕ) (hΔ : Δ ≤ 4) (cfg : ConfigEC OO_cka)
    (hcfgC : ∀ {Γ'} (e : Expr OO_cka Γ' .nat), (cfg.injectFullE e).cost ≤ 3 * e.cost + C_inj)
    (hcfgE : ∀ {Γ'} (e : Expr OO_cka Γ' .nat), exE B0 (cfg.injectFullE e) ≤ 4 * exE B0 e)
    (hhkC : HooksCostBounded hk H) (hhkE : HooksExcessBounded B0 sC qC hk Ho Hs Hr) :
    compCostW (ckaOpC B0) sC qC (cka! bucketHandleC paper hk L Δ qep maxSkip cfg) ≤
      3 * H + 2 * Ho + Hs + Hr + 6000 * L + 5 * bits qep + 2 * (maxSkip + 1) + C_inj + 45000 := by
  let vpT := vpT' γvT svT ssvT rsvT
  have hrevC := @hhkC.reveal_le
  have hrevE := @hhkE.reveal_le
  dsimp only [bucketHandleC]
  bucket_6branch_costW! hk, H, Ho, Hs, Hr, L, Δ, hΔ, qep, maxSkip, C_inj, cfg, hcfgC, hcfgE, hhkC, hhkE, vpT,
    (by rdsl_ub! using [cka! corrAllowedChoiceE_bounds vpT B0 paper L,
          cAfterCorrE_cost_le (O' := OO_cka) (vpT := vpT) L, hrevC]),
    (by rdsl_ub! using [cka! corrAllowedChoiceE_bounds vpT B0 paper L, hrevE])

private theorem bucketHandleC_sizeW_le_tight {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sS : I'.smp.Samp → ℕ} {qS : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (paper : Bool) (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT)
    (Ho Hs Hr L Δ qep maxSkip S_inj : ℕ) (hΔ : Δ ≤ 4) (cfg : ConfigEC OO_cka)
    (hcfg : ∀ {Γ'} (e : Expr OO_cka Γ' .nat), szE B0 (cfg.injectFullE e) ≤ 4 * szE B0 e + S_inj)
    (hhk : HooksSizeBounded B0 sS qS hk Ho Hs Hr) :
    compSizeW (ckaOpS B0) sS qS (cka! bucketHandleC paper hk L Δ qep maxSkip cfg) ≤
      8 * Ho + Hs + 3 * Hr + 60 * bits L + 20 * bits qep + 10 * bits maxSkip + 8 * S_inj + 40000 := by
  have hc : Δ = 0 ∨ Δ = 1 ∨ Δ = 2 ∨ Δ = 3 ∨ Δ = 4 := by omega
  have hbΔ : bits Δ ≤ 4 := by rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide
  have hb1Δ : bits (Δ + 1) ≤ 4 := by rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide
  have hb2Δ : bits (2 + Δ) ≤ 4 := by rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide
  have hqep1 := bits_succ_le qep
  let vpT := vpT' γvT svT ssvT rsvT
  have hrevS := @hhk.reveal_le
  rdsl_ub! using [ProgSizeBounds.vSendC_sizeW_le hk Ho Hs Hr hhk,
    cka! deliverEC_any_sizeW_le hk Ho Hs Hr L maxSkip cfg hhk,
    cka! injectEC_anyCfg_sizeW_le hk Ho Hs Hr L Δ qep S_inj hΔ cfg hcfg hhk,
    cka! corrAllowedChoiceE_bounds vpT B0 paper L, hrevS,
    cka! deliverForgeEC_anyCfg_sizeW_le hk Ho Hs Hr L Δ qep S_inj hΔ cfg hcfg hhk]

private theorem fsMultiDFBucketModeRevealC_bounds (L B0 qep qR : ℕ) (gMain la : Bool) (tL : Option ℕ)
    {Γ'} (hE : Expr OO_cka Γ' mbHsTy) (cE : Expr OO_cka Γ' (cGsTy mVpTy))
    (pE : Expr OO_cka Γ' .bool) (vpE : Expr OO_cka Γ' mVpTy) :
    (ckas! fsMultiDFBucketModeRevealC L gMain la tL hE cE pE vpE).cost ≤
      2 * (hE.cost + cE.cost + pE.cost + vpE.cost) +
        (2500 * L + 4 * bits (qep + 1) + 37 * bits (healEpoch tL) + 10 * bits (tL.getD 0) + (B0 + 1) + 15200) ∧
    exC B0 (fsMultiQueryC qep qR B0) (ckas! fsMultiDFBucketModeRevealC L gMain la tL hE cE pE vpE) ≤
      4 * (exE B0 hE + exE B0 cE + exE B0 pE + exE B0 vpE) +
        (350 * L + 6 * bits (qep + 1) + 1500 * qR + 10 * B0 + 55200) ∧
    szC B0 (fsMultiQueryS qep qR B0) (ckas! fsMultiDFBucketModeRevealC L gMain la tL hE cE pE vpE) ≤
      4 * (szE B0 hE + szE B0 cE + szE B0 pE + szE B0 vpE) +
        (10 * bits L + 2 * bits (healEpoch tL) + 16 * bits (qep + qR + B0 + 1) + 13200) := by
  cases gMain <;> rdsl_ub! using [ckas! fsMultiDFBucketRevealC_bounds L B0 qep qR la]

private theorem fsMultiDFBucketPaperModeStartRecvC_bounds (L B0 qep qR : ℕ) (gMain : Bool)
    (tL : Option ℕ) (par : Bool) {Γ'} (hE : Expr OO_cka Γ' mbHsTy)
    (cE : Expr OO_cka Γ' (cGsTy mVpTy)) (pE : Expr OO_cka Γ' .bool) (tE : Expr OO_cka Γ' .nat)
    (γE : Expr OO_cka Γ' (.base .γ)) (σE : Expr OO_cka Γ' (.base .sig)) (tnE : Expr OO_cka Γ' (.base .t)) :
    (ckas! fsMultiDFBucketPaperModeStartRecvC L 4 qep gMain tL par hE cE pE tE γE σE tnE).cost ≤
      2 * (hE.cost + cE.cost + pE.cost + tE.cost + γE.cost + σE.cost + tnE.cost) +
        (2500 * L + 4 * bits (qep + 1) + 37 * bits (healEpoch tL) + 10 * bits (tL.getD 0) + (B0 + 1) + 15200) ∧
    exC B0 (fsMultiQueryC qep qR B0)
      (ckas! fsMultiDFBucketPaperModeStartRecvC L 4 qep gMain tL par hE cE pE tE γE σE tnE) ≤
      4 * (exE B0 hE + exE B0 cE + exE B0 pE + exE B0 tE + exE B0 γE + exE B0 σE + exE B0 tnE) +
        (350 * L + 6 * bits (qep + 1) + 1500 * qR + 10 * B0 + 55200) ∧
    szC B0 (fsMultiQueryS qep qR B0)
      (ckas! fsMultiDFBucketPaperModeStartRecvC L 4 qep gMain tL par hE cE pE tE γE σE tnE) ≤
      4 * (szE B0 hE + szE B0 cE + szE B0 pE + szE B0 tE + szE B0 γE + szE B0 σE + szE B0 tnE) +
        (13 * bits L + 5 * bits (healEpoch tL) + 6 * bits (tL.getD 0) + bits (qep + 1) + 12000) := by
  cases gMain <;> rdsl_ub! using [cka! validGuessBucketParPaperE_bounds B0 tL par,
    ckas! fsMultiDFBucketPaperStartRecvC_bounds L B0 qep qR tL par]

private def hooksFSMultiDFBucketPaperModeRecvOnlyC (L B0 qep : ℕ) (gMain : Bool)
    (tL : Option ℕ) (par la : Bool) :=
  { ckas! hooksFSMultiDFBucketPaperModeC L B0 1 4 qep gMain tL par la with
    startSend := fun h _ _ _ _ _ _ => .ret (.pair .none h)
    reveal := fun h _ _ _ => .ret (.pair .none h) }

private theorem hooksFSMultiDFBucketPaperModeC_bounds (L B0 qep qR : ℕ) (gMain : Bool)
    (tL : Option ℕ) (par la : Bool) :
    HooksCostBounded (ckas! hooksFSMultiDFBucketPaperModeC L B0 1 4 qep gMain tL par la)
      (2500 * L + 4 * bits (qep + 1) + 37 * bits (healEpoch tL) + 10 * bits (tL.getD 0) + (B0 + 1) + 15200) ∧
    HooksExcessBounded B0 ckaSampC (fsMultiQueryC qep qR B0)
      (ckas! hooksFSMultiDFBucketPaperModeC L B0 1 4 qep gMain tL par la)
      (350 * L + 6 * bits (qep + 1) + 1500 * qR + 10 * B0 + 55200)
      (4900000 + 18 * bits (qep + 1) + 4500 * qR + 30 * B0)
      (9880000 + 18 * bits (qep + 1) + 6500 * qR + 50 * B0 + 3 * bits B0 + 700 * L) ∧
    HooksSizeBounded B0 ckaSampS (fsMultiQueryS qep qR B0)
      (ckas! hooksFSMultiDFBucketPaperModeRecvOnlyC L B0 qep gMain tL par la)
      (13 * bits L + 5 * bits (healEpoch tL) + 6 * bits (tL.getD 0) + bits (qep + 1) + 12000)
      (48 * bits (qep + qR + B0 + 1) + 40000)
      (8 * bits L + 5 * bits B0 + 48 * bits (qep + qR + B0 + 1) + 45000) := by
  rcases ckas! hooksFSMultiDFBucketPaperC_bounds L B0 qep qR tL par la with ⟨hpC, hpE, hpS⟩
  refine ⟨⟨fun h c p t γ σ r => (hpC.startSend_le h c p t γ σ r).trans (by omega),
    fun h c p t γ σ tn => (ckas! fsMultiDFBucketPaperModeStartRecvC_bounds L B0 qep qR gMain tL par h c p t γ σ tn).1,
    fun h c p t s hd m pr => (hpC.fsSend_le h c p t s hd m pr).trans (by omega),
    fun h c p t r hd e rc => (hpC.fsRecv_le h c p t r hd e rc).trans (by omega),
    fun h c p o n => (hpC.commit_le h c p o n).trans (by omega),
    fun h c p vp => (ckas! fsMultiDFBucketModeRevealC_bounds L B0 qep qR gMain la tL h c p vp).1⟩,
   ⟨fun h c p t γ σ r => (hpE.startSend_le h c p t γ σ r).trans (by omega),
    fun h c p t γ σ tn => (ckas! fsMultiDFBucketPaperModeStartRecvC_bounds L B0 qep qR gMain tL par h c p t γ σ tn).2.1,
    fun h c p t s hd m pr => hpE.fsSend_le h c p t s hd m pr,
    fun h c p t r hd e rc => hpE.fsRecv_le h c p t r hd e rc,
    fun h c p o n => (hpE.commit_le h c p o n).trans (by omega),
    fun h c p vp => (ckas! fsMultiDFBucketModeRevealC_bounds L B0 qep qR gMain la tL h c p vp).2.1⟩,
   ⟨fun _ _ _ _ _ _ _ => by rdsl_sizeW_le [hooksFSMultiDFBucketPaperModeRecvOnlyC],
    fun h c p t γ σ tn => (ckas! fsMultiDFBucketPaperModeStartRecvC_bounds L B0 qep qR gMain tL par h c p t γ σ tn).2.2,
    fun h c p t s hd m pr => hpS.fsSend_le h c p t s hd m pr,
    fun h c p t r hd e rc => hpS.fsRecv_le h c p t r hd e rc,
    fun _ _ _ _ _ => by
      rdsl_sizeW_le [hooksFSMultiDFBucketPaperModeRecvOnlyC, hooksFSMultiDFBucketPaperModeC, fsMultiDFBucketCommitC],
    fun _ _ _ _ => by rdsl_sizeW_le [hooksFSMultiDFBucketPaperModeRecvOnlyC]⟩⟩

private theorem bucketModeHandleDFPaperC_compCostW_le_gen (L B0 qep qR maxSkip : ℕ) (gMain la : Bool)
    (tL : Option ℕ) (par : Bool) (H Ho Hs Hr C_inj : ℕ) {hk : _}
    (hhk_eq : hk = ckas! hooksFSMultiDFBucketPaperModeC L B0 1 4 qep gMain tL par la)
    (cfg : ConfigEC OO_cka) (hcfg_eq : cfg = bucketParPaperAuthCfgEC 4 tL par)
    (hcfgC : ∀ {Γ'} (e : Expr OO_cka Γ' .nat), (cfg.injectFullE e).cost ≤ 3 * e.cost + C_inj)
    (hcfgE : ∀ {Γ'} (e : Expr OO_cka Γ' .nat), exE B0 (cfg.injectFullE e) ≤ 4 * exE B0 e)
    (hhkC : HooksCostBounded hk H) (hhkE : HooksExcessBounded B0 ckaSampC (fsMultiQueryC qep qR B0) hk Ho Hs Hr) :
    compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qep qR B0)
      (ckas! redFSAuthDFPaperMultiBucketModeProgGen L B0 1 4 qep maxSkip gMain la tL par).handle ≤
      3 * H + 2 * Ho + Hs + Hr + 6000 * L + 5 * bits qep + 2 * (maxSkip + 1) + C_inj + 45000 := by
  have hΔ : (3 : ℕ) ≤ 4 := by omega
  let vpT := mVpTy
  have hrvC : ∀ {Γ'} (hE : Expr OO_cka Γ' mbHsTy) (cE : Expr OO_cka Γ' (cGsTy mVpTy))
      (pE : Expr OO_cka Γ' .bool) (vpE : Expr OO_cka Γ' mVpTy),
      (ckas! fsMultiDFBucketModeRevealC L gMain la tL hE cE pE vpE).cost ≤
        2 * (hE.cost + cE.cost + pE.cost + vpE.cost) + H := fun hE cE pE vpE => by
    have h := hhkC.reveal_le hE cE pE vpE; rw [hhk_eq] at h; exact h
  have hrvE : ∀ {Γ'} (hE : Expr OO_cka Γ' mbHsTy) (cE : Expr OO_cka Γ' (cGsTy mVpTy))
      (pE : Expr OO_cka Γ' .bool) (vpE : Expr OO_cka Γ' mVpTy),
      exC B0 (fsMultiQueryC qep qR B0) (ckas! fsMultiDFBucketModeRevealC L gMain la tL hE cE pE vpE) ≤
        4 * (exE B0 hE + exE B0 cE + exE B0 pE + exE B0 vpE) + Ho := fun hE cE pE vpE => by
    have h := hhkE.reveal_le hE cE pE vpE; rw [hhk_eq] at h; exact h
  dsimp only [redFSAuthDFPaperMultiBucketModeProgGen, bucketModeHandleDFPaperC]
  rw [← hhk_eq, ← hcfg_eq]
  clear hhk_eq hcfg_eq
  change compCostW _ _ _ _ ≤ _
  bucket_6branch_costW! hk, H, Ho, Hs, Hr, L, 3, hΔ, qep, maxSkip, C_inj, cfg, hcfgC, hcfgE, hhkC, hhkE, vpT,
    (by rdsl_ub! using [cCorrAllowedPaperE_cost_le (O' := OO_cka) (vpT := vpT) L,
          cAfterCorrE_cost_le (O' := OO_cka) (vpT := vpT) L, hrvC]),
    (by rdsl_ub! using [hrvE])

private theorem bucketModeHandleDFPaperC_sizeW_le_tight (L B0 qep qR maxSkip : ℕ) (gMain la : Bool)
    (tL : Option ℕ) (par : Bool) (Ho_send Ho_recv Hs Hr Hrev S_inj : ℕ) {hkMode : _}
    (hhk_eq : hkMode = ckas! hooksFSMultiDFBucketPaperModeC L B0 1 4 qep gMain tL par la)
    (cfg : ConfigEC OO_cka) (hcfg_eq : cfg = bucketParPaperAuthCfgEC 4 tL par)
    (hcfg : ∀ {Γ'} (e : Expr OO_cka Γ' .nat), szE B0 (cfg.injectFullE e) ≤ 4 * szE B0 e + S_inj)
    (hhk_send : HooksSizeBounded B0 ckaSampS (fsMultiQueryS qep qR B0)
      (ckas! hooksFSMultiDFBucketPaperC L B0 1 4 qep tL par la) Ho_send Hs Hr)
    (hhk_recv : HooksSizeBounded B0 ckaSampS (fsMultiQueryS qep qR B0)
      (ckas! hooksFSMultiDFBucketPaperModeRecvOnlyC L B0 qep gMain tL par la) Ho_recv Hs Hr)
    (hrev_fn : ∀ {Γ'} (hE : Expr OO_cka Γ' mbHsTy) (cE : Expr OO_cka Γ' (cGsTy mVpTy))
        (pE : Expr OO_cka Γ' .bool) (vpE : Expr OO_cka Γ' mVpTy),
      szC B0 (fsMultiQueryS qep qR B0) (ckas! fsMultiDFBucketModeRevealC L gMain la tL hE cE pE vpE) ≤
        4 * (szE B0 hE + szE B0 cE + szE B0 pE + szE B0 vpE) + Hrev) :
    szC B0 (fsMultiQueryS qep qR B0)
      (ckas! redFSAuthDFPaperMultiBucketModeProgGen L B0 1 4 qep maxSkip gMain la tL par).handle ≤
      Ho_send + 6 * Ho_recv + Hrev + Hs + 3 * Hr + 60 * bits L + 20 * bits qep +
        10 * bits maxSkip + 8 * S_inj + 41000 := by
  let hkSend := ckas! hooksFSMultiDFBucketPaperC L B0 1 4 qep tL par la
  let hkRecv := ckas! hooksFSMultiDFBucketPaperModeRecvOnlyC L B0 qep gMain tL par la
  let hkMode0 := ckas! hooksFSMultiDFBucketPaperModeC L B0 1 4 qep gMain tL par la
  have hΔ : (3 : ℕ) ≤ 4 := by omega
  have hqep1 := bits_succ_le qep
  have hvs := fun {Γ'} hE cE pE vpE mE prE rE =>
    ProgSizeBounds.vSendC_sizeW_le hkSend Ho_send Hs Hr hhk_send (Γ' := Γ') hE cE pE vpE mE prE rE
  have hdl := fun {Γ'} es q =>
    cka! deliverEC_any_sizeW_le hkRecv Ho_recv Hs Hr L maxSkip cfg hhk_recv (Γ' := Γ') es q
  have hij := fun {Γ'} es q =>
    cka! injectEC_anyCfg_sizeW_le hkRecv Ho_recv Hs Hr L 3 qep S_inj hΔ cfg hcfg hhk_recv (Γ' := Γ') es q
  have hdf := fun {Γ'} es q =>
    cka! deliverForgeEC_anyCfg_sizeW_le hkRecv Ho_recv Hs Hr L 3 qep S_inj hΔ cfg hcfg hhk_recv (Γ' := Γ') es q
  change ∀ {Γ'} hE cE pE vpE mE prE rE, szC B0 (fsMultiQueryS qep qR B0) (vSendC hkMode0 hE cE pE vpE mE prE rE) ≤ _ at hvs
  change ∀ {Γ'} es q, szC B0 (fsMultiQueryS qep qR B0) (deliverEC hkMode0 L maxSkip cfg es q) ≤ _ at hdl
  change ∀ {Γ'} es q, szC B0 (fsMultiQueryS qep qR B0) (injectEC hkMode0 L 3 qep cfg es q) ≤ _ at hij
  change ∀ {Γ'} es q, szC B0 (fsMultiQueryS qep qR B0) (deliverForgeEC hkMode0 L 3 qep cfg es q) ≤ _ at hdf
  have hhk_eq0 : hkMode = hkMode0 := hhk_eq
  rw [← hhk_eq0] at hvs hdl hij hdf
  dsimp only [redFSAuthDFPaperMultiBucketModeProgGen, bucketModeHandleDFPaperC]
  rw [← hhk_eq, ← hcfg_eq]
  clear hhk_eq hhk_eq0 hcfg_eq hhk_send hhk_recv hkSend hkRecv hkMode0
  rdsl_ub! keeping [vSendC, deliverEC, injectEC, deliverForgeEC, fsMultiDFBucketModeRevealC]
    using [hvs, hdl, hij, hrev_fn, hdf]

private theorem bucketMultiCommon_initFin_bounds (q qepC qR : ℕ)
    (tL : Option ℕ) (hqepC : qepC ≤ q + 11)
    (htL : ∀ x, tL = some x → x ≤ qepC + 3) (hqR : qR ≤ 2 * q + 2)
    {σ : Ty S_cka} {Γf : List (Ty S_cka)} {τf : Ty S_cka}
    (c₀ : Comp OO_cka mAdIf [.unit] σ) (cFin : Comp OO_cka mAdIf Γf τf)
    (hi0 : c₀.cost ≤ 2000 * (q + 1) + bits (qepC + 1) + 25 * bits (healEpoch tL) + 2 * bits (tL.getD 0) + 12000 ∧
      exC ((q + 1) * (maxForwardJumps + 1)) (fsMultiQueryC qepC qR ((q + 1) * (maxForwardJumps + 1))) c₀ ≤
        300 * (q + 1) + 6000 ∧
      szC ((q + 1) * (maxForwardJumps + 1)) (fsMultiQueryS qepC qR ((q + 1) * (maxForwardJumps + 1))) c₀ ≤
        70 * bits (q + 1) + bits (qepC + 1) + 25 * bits (healEpoch tL) + 4 * bits (tL.getD 0) + 20000)
    (hf0 : cFin.cost ≤ 240 * (q + 1) + 2 * bits (tL.getD 0) + 400 ∧
      exC ((q + 1) * (maxForwardJumps + 1)) (fsMultiQueryC qepC qR ((q + 1) * (maxForwardJumps + 1))) cFin ≤ 30 ∧
      szC ((q + 1) * (maxForwardJumps + 1)) (fsMultiQueryS qepC qR ((q + 1) * (maxForwardJumps + 1))) cFin ≤
        10 * bits (q + 1) + 4 * bits (tL.getD 0) + 700) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    let cInit := Comp.bind c₀ (Comp.ret (.pair .unit (.pair .v0 (.none (t := .nat)))))
    compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qepC qR B0) cInit +
      compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qepC qR B0) cFin + 100500 ≤
        fig8AtomicStepBound q qepC ∧
    szC B0 (fsMultiQueryS qepC qR B0) cInit + szC B0 (fsMultiQueryS qepC qR B0) cFin ≤
      115 * bits (q + 1) + 21600 := by
  intro B0 cInit
  obtain ⟨hbtL_qep, hbhe_qep, -, -, hbqep1_bL, hbtL_bL, hbhe_bL, -⟩ := bucket_bit_facts hqepC htL hqR
  have hbq1 := bits_succ_le qepC
  rcases hi0 with ⟨hi0C, hi0E, hi0S⟩
  rcases hf0 with ⟨hfC, hfE, hfS⟩
  have hiW := bind_ret_bucketInit_compCostW_le c₀ hi0C hi0E
  have hiS := bind_ret_bucketInit_compSizeW_le c₀ hi0S
  have hfW := (compCostW_le_cost_add_excessUB (ckaOpC B0) ckaSampC (fsMultiQueryC qepC qR B0) cFin).trans
    (Nat.add_le_add hfC hfE)
  have hB0_eq : B0 = (q + 1) * (maxForwardJumps + 1) := rfl
  exact ⟨(Nat.add_le_add (Nat.add_le_add hiW hfW) le_rfl).trans
      (le_fig8AtomicStepBound_linear q qepC B0 _ hB0_eq (by
        clear hi0C hi0E hi0S hfC hfE hfS hiW hiS hfW cInit hB0_eq
        clear_value B0
        omega)),
    (Nat.add_le_add hiS hfS).trans (by
      clear hi0C hi0E hi0S hfC hfE hfS hiW hiS hfW cInit hB0_eq
      clear_value B0
      omega)⟩

private theorem redFSAuthDFMultiBucketProg_handle_costW_le (L B0 qepC qR maxSkip : ℕ) (la : Bool)
    (tL : Option ℕ) (par : Bool) :
    compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qepC qR B0)
      (ckas! redFSAuthDFMultiBucketProg L B0 1 4 qepC maxSkip la tL par).handle ≤
      3 * (2500 * L + 4 * bits (qepC + 1) + 35 * bits (healEpoch tL) + 10 * bits (tL.getD 0) + (B0 + 1) + 15000) +
      2 * (350 * L + 6 * bits (qepC + 1) + 1500 * qR + 10 * B0 + 55000) +
      (4900000 + 18 * bits (qepC + 1) + 4500 * qR + 30 * B0) +
      (9800000 + 12 * bits (qepC + 1) + 5000 * qR + 40 * B0 + 3 * bits B0 + 500 * L) +
      6000 * L + 5 * bits qepC + 2 * (maxSkip + 1) + (2 * bits (tL.getD 0) + 80) + 45000 := by
  rcases ckas! hooksFSMultiDFBucketC_bounds L B0 qepC qR tL par la with ⟨hhkC, hhkE, _⟩
  have hvg := fun {Γ'} (e : Expr OO_cka Γ' .nat) => cka! validGuessBucketParPaperE_bounds B0 tL par (Γ' := Γ') e
  exact bucketHandleC_fsMulti_compCostW_le (B0 := B0) (sC := ckaSampC) (qC := fsMultiQueryC qepC qR B0)
    false (ckas! hooksFSMultiDFBucketC L B0 1 4 qepC tL par la) _ _ _ _ L 3 qepC maxSkip
    (2 * bits (tL.getD 0) + 80) (by omega) (bucketParAuthCfgEC 4 tL par)
    (fun e => (hvg e).1) (fun e => (hvg e).2.1) hhkC hhkE

private theorem redFSAuthDFMultiBucketProg_handle_sizeW_le (L B0 qepC qR maxSkip : ℕ) (la : Bool)
    (tL : Option ℕ) (par : Bool) :
    szC B0 (fsMultiQueryS qepC qR B0)
      (ckas! redFSAuthDFMultiBucketProg L B0 1 4 qepC maxSkip la tL par).handle ≤
      8 * (86 * bits L + 31 * bits (healEpoch tL) + 8 * bits (tL.getD 0) + bits (qepC + 1) +
        16 * bits (qepC + qR + B0 + 1) + 30000) +
      (48 * bits (qepC + qR + B0 + 1) + 40000) +
      3 * (4 * bits L + 5 * bits B0 + 32 * bits (qepC + qR + B0 + 1) + 30000) +
      60 * bits L + 20 * bits qepC + 10 * bits maxSkip + 8 * (4 * bits (tL.getD 0) + 150) + 40000 := by
  rcases ckas! hooksFSMultiDFBucketC_bounds L B0 qepC qR tL par la with ⟨_, _, hhkS⟩
  have hvg := fun {Γ'} (e : Expr OO_cka Γ' .nat) => cka! validGuessBucketParPaperE_bounds B0 tL par (Γ' := Γ') e
  exact bucketHandleC_sizeW_le_tight (B0 := B0) (sS := ckaSampS) (qS := fsMultiQueryS qepC qR B0)
    false (ckas! hooksFSMultiDFBucketC L B0 1 4 qepC tL par la) _ _ _ L 3 qepC maxSkip
    (4 * bits (tL.getD 0) + 150) (by omega) (bucketParAuthCfgEC 4 tL par) (fun e => (hvg e).2.2) hhkS

private theorem redFSAuthDFMultiBucketProg_bounds (q qepC qR : ℕ) (la : Bool) (tL : Option ℕ) (par : Bool)
    (hqepC : qepC ≤ q + 11) (htL : ∀ x, tL = some x → x ≤ qepC + 3) (hqR : qR ≤ 2 * q + 2) :
    Stage2MultiBounds q qepC qR
      (ckas! redFSAuthDFMultiBucketProg (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 4 qepC maxForwardJumps la tL par) := by
  let L := q + 1
  let B0 := (q + 1) * (maxForwardJumps + 1)
  obtain ⟨hbtL_qep, hbhe_qep, hbB0_bL, hbcomb_bL, hbqep1_bL, hbtL_bL, hbhe_bL, hbqep_bL⟩ :=
    bucket_bit_facts hqepC htL hqR
  obtain ⟨hifW, hifS⟩ := ckas! bucketMultiCommon_initFin_bounds q qepC qR tL hqepC htL hqR _ _
    (ckas! initFSMultiDFBucketEStateC_bounds false B0 L qepC tL par)
    (ckas! bucketMultiFinish_bounds false L B0 qepC maxForwardJumps la tL par)
  dsimp only [cond] at hifW hifS
  have hbq1 := bits_succ_le qepC
  have hbB0_lin := bits_le_add_one B0
  have hbL_lin := bits_le_add_one (q + 1)
  have hbm_const : bits maxForwardJumps = 15 := rfl
  have hmfj : maxForwardJumps = 25000 := rfl
  have hB0_val : (q + 1) * (maxForwardJumps + 1) = 25001 * (q + 1) := by rw [hmfj]; omega
  have hhdW := ckas! redFSAuthDFMultiBucketProg_handle_costW_le L B0 qepC qR maxForwardJumps la tL par
  have hhdS := ckas! redFSAuthDFMultiBucketProg_handle_sizeW_le L B0 qepC qR maxForwardJumps la tL par
  refine ⟨⟨(Nat.add_le_add_left (by omega : 100000 ≤ 100500) _).trans hifW,
      (Nat.add_le_add hhdW le_rfl).trans
        (le_fig8AtomicStepBound_linear q qepC B0 _ rfl (by
          clear hhdW hhdS hifW hifS
          dsimp only [B0, L] at *
          omega))⟩,
    by
      dsimp only [Stage2MultiBounds]
      rw [show ∀ a b c d : ℕ, a + b + c + d = a + c + b + d from fun _ _ _ _ => by omega]
      exact (Nat.add_le_add_right (Nat.add_le_add hifS hhdS) 400).trans
        (le_size_bound_of_bR fun bR h2bL => by
          clear hhdW hhdS hifW hifS
          dsimp only [B0, L] at *
          omega),
    (ckas! redFSAuthDFMultiBucketProg_totalQueries L B0 1 4 qepC maxForwardJumps la tL par q).trans
      (Nat.mul_comm q 2).le⟩

private theorem redFSAuthDFPaperMultiBucketModeProg_bounds (q qepC qR : ℕ) (gMain la : Bool)
    (tL : Option ℕ) (par : Bool) (hqepC : qepC ≤ q + 11)
    (htL : ∀ x, tL = some x → x ≤ qepC + 3) (hqR : qR ≤ 2 * q + 2) :
    let L := q + 1
    let B0 := (q + 1) * (maxForwardJumps + 1)
    let R := ckas! redFSAuthDFPaperMultiBucketModeProg L B0 1 4 qepC maxForwardJumps gMain la tL par
    (compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qepC qR B0) R.init +
      compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qepC qR B0) R.finish + 100500 ≤
        fig8AtomicStepBound q qepC ∧
      compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qepC qR B0) R.handle + 200100 ≤
        fig8AtomicStepBound q qepC) ∧
    (szC B0 (fsMultiQueryS qepC qR B0) R.init + szC B0 (fsMultiQueryS qepC qR B0) R.handle +
      szC B0 (fsMultiQueryS qepC qR B0) R.finish ≤ 690000 + 400 * bits (ratchetCostBudget q qepC)) ∧
    R.init.queries (fun _ => 1) (fun _ => 0) = 0 ∧ R.finish.queries (fun _ => 1) (fun _ => 0) = 0 ∧
    R.totalQueries (fun _ => 1) (fun _ => 0) q ≤ 2 * q := by
  dsimp only
  let L := q + 1
  let B0 := (q + 1) * (maxForwardJumps + 1)
  obtain ⟨hbtL_qep, hbhe_qep, hbB0_bL, hbcomb_bL, hbqep1_bL, hbtL_bL, hbhe_bL, hbqep_bL⟩ :=
    bucket_bit_facts hqepC htL hqR
  obtain ⟨hifW, hifS⟩ := ckas! bucketMultiCommon_initFin_bounds q qepC qR tL hqepC htL hqR _ _
    (ckas! initFSMultiDFBucketEStateC_bounds true B0 L qepC tL par)
    (ckas! bucketMultiFinish_bounds true L B0 qepC maxForwardJumps la tL par)
  dsimp only [cond] at hifW hifS
  have hbq1 := bits_succ_le qepC
  have hbB0_lin := bits_le_add_one B0
  have hbL_lin := bits_le_add_one (q + 1)
  have h2bL := two_mul_bits_succ_add25_le_ratchet q qepC
  have hbm_const : bits maxForwardJumps = 15 := rfl
  have hmfj : maxForwardJumps = 25000 := rfl
  have hB0_val : (q + 1) * (maxForwardJumps + 1) = 25001 * (q + 1) := by rw [hmfj]; omega
  rcases ckas! hooksFSMultiDFBucketPaperC_bounds L B0 qepC qR tL par la with ⟨_, _, hhkSendS⟩
  rcases ckas! hooksFSMultiDFBucketPaperModeC_bounds L B0 qepC qR gMain tL par la with
    ⟨hhkMC, hhkME, hhkRecvS⟩
  have hvg := fun {Γ'} (e : Expr OO_cka Γ' .nat) => cka! validGuessBucketParPaperE_bounds B0 tL par (Γ' := Γ') e
  have hhdW := ckas! bucketModeHandleDFPaperC_compCostW_le_gen L B0 qepC qR maxForwardJumps
    gMain la tL par _ _ _ _ (2 * bits (tL.getD 0) + 80) rfl
    (bucketParPaperAuthCfgEC 4 tL par) rfl (fun e => (hvg e).1) (fun e => (hvg e).2.1) hhkMC hhkME
  have hhdS := ckas! bucketModeHandleDFPaperC_sizeW_le_tight L B0 qepC qR maxForwardJumps
    gMain la tL par _ _ _ _ _ (4 * bits (tL.getD 0) + 150) rfl
    (bucketParPaperAuthCfgEC 4 tL par) rfl (fun e => (hvg e).2.2) hhkSendS hhkRecvS
    (fun hE cE pE vpE =>
      (ckas! fsMultiDFBucketModeRevealC_bounds L B0 qepC qR gMain la tL hE cE pE vpE).2.2)
  refine ⟨⟨hifW, (Nat.add_le_add hhdW le_rfl).trans
      (le_fig8AtomicStepBound_linear q qepC B0 _ rfl (by
        clear hhdW hhdS hifW hifS hhkMC hhkME hhkSendS hhkRecvS hvg
        dsimp only [B0, L] at *
        omega))⟩,
    by
      rw [Nat.add_right_comm]
      exact (Nat.add_le_add hifS hhdS).trans (by
        clear hhdW hhdS hifW hifS hhkMC hhkME hhkSendS hhkRecvS hvg
        dsimp only [B0, L] at *
        omega),
    by simp only [redFSAuthDFPaperMultiBucketModeProg, redFSAuthDFPaperMultiBucketModeProgGen,
        initFSMultiDFBucketPaperEStateC_queries, Comp.queries, Nat.add_zero],
    by cases la <;> simp only [redFSAuthDFPaperMultiBucketModeProg, redFSAuthDFPaperMultiBucketModeProgGen,
        Comp.queries, Nat.add_zero, ↓reduceIte, Bool.false_eq_true, max_self],
    (ckas! redFSAuthDFPaperMultiBucketModeProg_totalQueries L B0 1 4 qepC maxForwardJumps gMain la tL par q).trans
      (Nat.mul_comm q 2).le⟩

local macro "solve_multi_mq" : tactic =>
  `(tactic| (simp only [initFSMultiEStateC, rootFSMultiC, finishFSMultiE, hooksFSMultiC,
    fsMultiStartSendC, fsMultiStartRecvC, lookupMultiFC, fsMultiFsSendC, fsMultiFsRecvC,
    fsMultiCommitC, fsMultiRevealC, initFSMultiDFEStateC, rootFSMultiDFC, lookupMultiDFFC,
    finishFSMultiDFE, hooksFSMultiDFC, fsMultiDFStartSendC, fsMultiDFStartRecvC, fsMultiDFFsSendC,
    fsMultiDFFsRecvC, fsMultiDFCommitC, fsMultiDFRevealC, initFSMultiDFBucketEStateC,
    rootFSMultiDFBucketC, hooksFSMultiDFBucketC, fsMultiDFBucketStartSendC, fsMultiDFBucketStartRecvC,
    lookupMultiDFBucketFC, fsMultiDFBucketFsSendC, fsMultiDFBucketFsRecvC, fsMultiDFBucketCommitC,
    fsMultiDFBucketRevealC, initFSMultiDFBucketPaperEStateC, rootFSMultiDFBucketPaperC,
    bucketModeHandleDFPaperC, hooksFSMultiDFBucketPaperModeC, fsMultiDFBucketPaperStartSendC,
    fsMultiDFBucketPaperModeStartRecvC, fsMultiDFBucketPaperMainStartRecvC,
    fsMultiDFBucketPaperStartRecvC, fsMultiDFBucketPaperFsRecvC, fsMultiDFBucketModeRevealC,
    fsMultiDFBucketForgedHdrRevealC, rangeListC, implECDF, implEC, implECDFPaper, implECPaper,
    implECDFShiftedPaperGen, implECShiftedPaperGen, transmitEC, challEC, corrEC, corrECPaper,
    corrECShiftedPaper, injectECGen, injectECB1, deliverForgeECGen, deliverForgeECB1, vSendC,
    vSendStep1C, vRecvC, vRecvStep1C, commitEC, deliverEC, injectEC, deliverForgeEC,
    redFSAuthDFMultiProg, redFSAuthDFMultiBucketProg, redFSAuthDFPaperMultiProg,
    redFSAuthDFShiftedPaperMultiProg, redFSAuthDFShiftedDir2PaperMultiProg,
    redFSAuthDFShiftedPaperMultiGenProg, redFSAuthDFPaperMultiBucketModeProg,
    redFSAuthDFPaperMultiBucketModeProgGen, compListMNodes, compQueryCount, Nat.add_zero,
    Nat.zero_add, Nat.reduceAdd, Nat.reduceLeDiff, ↓reduceIte, Bool.false_eq_true, Bool.not_true,
    Bool.not_false, Bool.cond_true, Bool.cond_false]; try omega))

private abbrev Stage2MQLe (lm qc : ℕ)
    (R : CostedReduction OO_cka mAdIf (_root_.CryptoGames.SM.specDF _ _ _ _)
      (prngSMCodecDF KC Γ CCoins T I KR RSt K SS RS M E) .unit .unit .bool .bool) : Prop :=
  compListMNodes R.init + compListMNodes R.handle + compListMNodes R.finish ≤ lm ∧
    compQueryCount R.init + compQueryCount R.handle + compQueryCount R.finish ≤ qc

private theorem redFSAuthDFMultiProg_listM_le (L B Δcka qep maxSkip : ℕ) (la : Bool) (tL : Option ℕ) (t : ℕ) :
    let R := ckas! redFSAuthDFMultiProg L B Δcka qep maxSkip la tL t
    compListMNodes R.init + compListMNodes R.handle + compListMNodes R.finish ≤ 50 := by
  intro R; dsimp only [R]; cases la <;> solve_multi_mq

private theorem redFSAuthDFMultiProg_qCount_le (L B Δcka qep maxSkip : ℕ) (la : Bool) (tL : Option ℕ) (t : ℕ) :
    let R := ckas! redFSAuthDFMultiProg L B Δcka qep maxSkip la tL t
    compQueryCount R.init + compQueryCount R.handle + compQueryCount R.finish ≤ 60 := by
  intro R; dsimp only [R]; cases la <;> solve_multi_mq

private theorem redFSAuthDFMultiBucketProg_listM_le (L B Δcka Δbucket qep maxSkip : ℕ)
    (la : Bool) (tL : Option ℕ) (par : Bool) :
    let R := ckas! redFSAuthDFMultiBucketProg L B Δcka Δbucket qep maxSkip la tL par
    compListMNodes R.init + compListMNodes R.handle + compListMNodes R.finish ≤ 50 := by
  intro R; dsimp only [R]; cases la <;> solve_multi_mq

private theorem redFSAuthDFMultiBucketProg_qCount_le (L B Δcka Δbucket qep maxSkip : ℕ)
    (la : Bool) (tL : Option ℕ) (par : Bool) :
    let R := ckas! redFSAuthDFMultiBucketProg L B Δcka Δbucket qep maxSkip la tL par
    compQueryCount R.init + compQueryCount R.handle + compQueryCount R.finish ≤ 60 := by
  intro R; dsimp only [R]; cases la <;> solve_multi_mq

private theorem redFSAuthDFPaperMultiProg_mq_le (L B Δcka qep maxSkip : ℕ) (la : Bool) (tL : Option ℕ) (t : ℕ) :
    Stage2MQLe 50 60 (ckas! redFSAuthDFPaperMultiProg L B Δcka qep maxSkip la tL t) := by
  dsimp only [Stage2MQLe]; constructor <;> (cases la <;> solve_multi_mq)

private theorem redFSAuthDFShiftedPaperMultiProg_mq_le (L B Δcka qep maxSkip tL t : ℕ) (la : Bool) :
    Stage2MQLe 50 60 (ckas! redFSAuthDFShiftedPaperMultiProg L B Δcka qep maxSkip tL t la) := by
  dsimp only [Stage2MQLe]; constructor <;> (cases la <;> solve_multi_mq)

private theorem redFSAuthDFShiftedDir2PaperMultiProg_mq_le (L B qep maxSkip tL t : ℕ) (la : Bool) :
    Stage2MQLe 50 60 (ckas! redFSAuthDFShiftedDir2PaperMultiProg L B qep maxSkip tL t la) := by
  dsimp only [Stage2MQLe]; constructor <;> (cases la <;> solve_multi_mq)

private theorem redFSAuthDFPaperMultiBucketModeProg_listM_le (L B Δcka Δbucket qep maxSkip : ℕ)
    (gMain la : Bool) (tL : Option ℕ) (par : Bool) :
    let R := ckas! redFSAuthDFPaperMultiBucketModeProg L B Δcka Δbucket qep maxSkip gMain la tL par
    compListMNodes R.init + compListMNodes R.handle + compListMNodes R.finish ≤ 20 := by
  intro R; dsimp only [R]; cases gMain <;> cases la <;> solve_multi_mq

private theorem redFSAuthDFPaperMultiBucketModeProg_qCount_le (L B Δcka Δbucket qep maxSkip : ℕ)
    (gMain la : Bool) (tL : Option ℕ) (par : Bool) :
    let R := ckas! redFSAuthDFPaperMultiBucketModeProg L B Δcka Δbucket qep maxSkip gMain la tL par
    compQueryCount R.init + compQueryCount R.handle + compQueryCount R.finish ≤ 25 := by
  intro R; dsimp only [R]; cases gMain <;> cases la <;> solve_multi_mq

end MultiFsAllBounds

/-! ### 7. Stage-2 Concrete `GRedBounded` Theorems -/

private theorem gRedBounded_mono_budget {S : Sig} {O : Ops S} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S T} {G : OracleSpec κ} {C : GameCodec S G}
    {rIn aIn aOut out : Ty S} {R : CostedReduction O I G C rIn aIn aOut out}
    {wTag : I.Tag → ℕ} {wSamp : I.smp.Samp → ℕ} {q qOut B₁ B₂ : ℕ}
    (hB : B₁ ≤ B₂) (hIo : ReductionDsl.IoHonest O I C) (h : GRedBounded R wTag wSamp q qOut B₁) :
    GRedBounded R wTag wSamp q qOut B₂ := by
  rcases h with ⟨hCost, hSize, hQ, hOps, hSmp, hSig, hNoTbl, -, hFits⟩
  refine ⟨hCost.trans hB, hSize.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (bits_mono hB)) _),
    hQ, hOps, hSmp, hSig, hNoTbl,
    fun W => R.time_le_timeBudget_of_ioHonest hIo (hCost.trans hB) _,
    fun B hv A hAq hAf x hx =>
      (hFits B hv A hAq hAf x hx).mono (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (by omega)))⟩

section Stage2FsMultiAtomicProgs

set_option maxRecDepth 200000
set_option linter.unusedSimpArgs false

variable (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)

local instance : Nonempty Pt := ⟨0⟩
local notation "Stage2MultiIface" =>
  fsaeadMultiHeaderAdIface (BitVec 256) (_root_.CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
    ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))
local notation "Stage2MultiCodec" =>
  prngSMCodecDF (BitVec 256) (_root_.CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
local notation:max "Stage2MultiRed" B0:arg =>
  CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Stage2MultiIface
    (_root_.CryptoGames.SM.specDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ)
      (BitVec 256) (Fig8C Pt))
    Stage2MultiCodec Ty.unit Ty.unit Ty.bool Ty.bool

private theorem aux_exprSizeW_eq {S' : Sig} {O' : Ops S'} (opS : O'.Op → ℕ)
    {Γ' : List (Ty S')} {t' : Ty S'} (e : Expr O' Γ' t') :
    Computational.Proofs.SessionCostedFig8.BundlesAuxSize.exprSizeW opS e = exprSizeW opS e := by
  induction e <;> simp [Computational.Proofs.SessionCostedFig8.BundlesAuxSize.exprSizeW, exprSizeW, *]

private theorem aux_compSizeW_eq {S' : Sig} {O' : Ops S'} {ι : Type} {TSp : OracleSpec ι}
    {I' : Iface S' TSp} (opS : O'.Op → ℕ) (sS : I'.smp.Samp → ℕ) (qS : I'.Tag → ℕ)
    {Γ' : List (Ty S')} {t' : Ty S'} (c : Comp O' I' Γ' t') :
    Computational.Proofs.SessionCostedFig8.BundlesAuxSize.compSizeW opS sS qS c = compSizeW opS sS qS c := by
  induction c <;>
    simp [Computational.Proofs.SessionCostedFig8.BundlesAuxSize.compSizeW, compSizeW, aux_exprSizeW_eq, *]

private theorem aux_size_of_bundles_size {B0 : ℕ} {qS : (Stage2MultiIface).Tag → ℕ}
    {Γ₁ Γ₂ Γ₃ t₁ t₂ t₃}
    {c₁ : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Stage2MultiIface Γ₁ t₁}
    {c₂ : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Stage2MultiIface Γ₂ t₂}
    {c₃ : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Stage2MultiIface Γ₃ t₃}
    {bound : ℕ}
    (hs : compSizeW (ckaOpS B0) ckaSampS qS c₁ + compSizeW (ckaOpS B0) ckaSampS qS c₂ +
      compSizeW (ckaOpS B0) ckaSampS qS c₃ + 400 ≤ bound) :
    Computational.Proofs.SessionCostedFig8.BundlesAuxSize.compSizeW
        (Computational.Proofs.SessionCostedFig8.BundlesAuxSize.ckaOpS B0) ckaSampS qS c₁ +
      Computational.Proofs.SessionCostedFig8.BundlesAuxSize.compSizeW
        (Computational.Proofs.SessionCostedFig8.BundlesAuxSize.ckaOpS B0) ckaSampS qS c₂ +
      Computational.Proofs.SessionCostedFig8.BundlesAuxSize.compSizeW
        (Computational.Proofs.SessionCostedFig8.BundlesAuxSize.ckaOpS B0) ckaSampS qS c₃ + 400 ≤ bound := by
  have hop : Computational.Proofs.SessionCostedFig8.BundlesAuxSize.ckaOpS B0 = ckaOpS B0 := by
    funext o; cases o <;> rfl
  rw [hop]
  simpa only [aux_compSizeW_eq] using hs

private theorem compileStage2_gRedBounded_of_ite (stage la : Bool) (j qR q qep : ℕ)
    {P : Prop} [Decidable P] {R : Stage2MultiRed ((q + 1) * (maxForwardJumps + 1))}
    (hqR : P → qR ≤ 2 * q + 2)
    (hBnd : P → Stage2MultiBounds q qep qR R)
    (hMQ : Stage2MQLe 50 60 R) :
    GRedBounded
      (if P then
        compileFsMultiDFAtomic ℓ Pt C Dh encPt encT idOf lam stage la j qep qR
          ((q + 1) * (maxForwardJumps + 1)) R
      else dummyFsStage2AtomicProg Dh encPt C ℓ encT idOf lam)
      (fun _ => 1) (fun _ => 0) q (2 * q) (ratchetCostBudget q qep) := by
  split_ifs with h
  · obtain ⟨hp, hs, hq⟩ := hBnd h
    exact compileFsMultiDFAtomic_gRedBounded ℓ Pt C Dh encPt encT idOf lam stage la j qep qR
      ((q + 1) * (maxForwardJumps + 1)) R q (2 * q)
      (hB0 := Nat.mul_le_mul_right _ (by omega)) (hparts := hp)
      (hSize := aux_size_of_bundles_size ℓ Pt C Dh encPt encT idOf lam hs) (hQ := hq)
      (hqOut := le_rfl) (hListM := hMQ.1) (hqCount := hMQ.2) (hqR := hqR h)
  · exact dummyFsStage2AtomicProg_gRedBounded Dh encPt C ℓ encT idOf lam qep q (2 * q)

theorem redFSAuthDFMultiAtomicProg_gRedBounded
    (stage la : Bool) (j qR q qep : ℕ) (tL : Option ℕ) (t : ℕ)
    (hqep : qep ≤ q + 11 := by omega) :
    GRedBounded
      (redFSAuthDFMultiAtomicProg ℓ Pt C Dh encPt encT idOf lam stage la j qR q qep tL t)
      (fun _ => 1) (fun _ => 0) q (2 * q) (ratchetCostBudget q qep) :=
  compileStage2_gRedBounded_of_ite ℓ Pt C Dh encPt encT idOf lam stage la j qR q qep
    (fun h => h.2.2)
    (fun h => redFSAuthDFMultiProg_bounds q qep qR la tL t hqep h.1 h.2.1 h.2.2)
    ⟨redFSAuthDFMultiProg_listM_le (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 qep maxForwardJumps la tL t,
     redFSAuthDFMultiProg_qCount_le (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 qep maxForwardJumps la tL t⟩

theorem redFSAuthDFMultiBucketAtomicProg_gRedBounded
    (stage la : Bool) (j qR q qep : ℕ) (tL : Option ℕ) (par : Bool)
    (hqep : qep ≤ q + 11 := by omega) :
    GRedBounded
      (redFSAuthDFMultiBucketAtomicProg ℓ Pt C Dh encPt encT idOf lam stage la j qR q qep tL par)
      (fun _ => 1) (fun _ => 0) q (2 * q) (ratchetCostBudget q qep) :=
  compileStage2_gRedBounded_of_ite ℓ Pt C Dh encPt encT idOf lam stage la j qR q qep
    (fun h => h.2)
    (fun h => redFSAuthDFMultiBucketProg_bounds q qep qR la tL par hqep h.1 h.2)
    ⟨redFSAuthDFMultiBucketProg_listM_le (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 4 qep maxForwardJumps la tL par,
     redFSAuthDFMultiBucketProg_qCount_le (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 4 qep maxForwardJumps la tL par⟩

theorem redFSAuthDFPaperMultiAtomicProg_gRedBounded
    (stage la : Bool) (j qR q qep : ℕ) (tL : Option ℕ) (t : ℕ)
    (hqep : qep ≤ q + 11 := by omega) :
    GRedBounded
      (redFSAuthDFPaperMultiAtomicProg ℓ Pt C Dh encPt encT idOf lam stage la j qR q qep tL t)
      (fun _ => 1) (fun _ => 0) q (2 * q) (ratchetCostBudget q qep) :=
  compileStage2_gRedBounded_of_ite ℓ Pt C Dh encPt encT idOf lam stage la j qR q qep
    (fun h => h.2.2)
    (fun h => redFSAuthDFPaperMultiProg_bounds q qep qR la tL t hqep h.1 h.2.1 h.2.2)
    (redFSAuthDFPaperMultiProg_mq_le (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 qep maxForwardJumps la tL t)

theorem redFSAuthDFShiftedPaperMultiAtomicProg_gRedBounded
    (stage la : Bool) (j qR q qep t : ℕ)
    (hqep : qep ≤ q + 11 := by omega) :
    GRedBounded
      (redFSAuthDFShiftedPaperMultiAtomicProg ℓ Pt C Dh encPt encT idOf lam stage la j qR q qep t)
      (fun _ => 1) (fun _ => 0) q (2 * q) (ratchetCostBudget q qep) :=
  compileStage2_gRedBounded_of_ite ℓ Pt C Dh encPt encT idOf lam stage la j qR q qep
    (fun h => h.2)
    (fun h => redFSAuthDFShiftedPaperMultiGenProg_bounds q qep qR 1 (t - 2) t true la
      (Or.inl ⟨rfl, rfl⟩) hqep (by omega) h.1 h.2)
    (redFSAuthDFShiftedPaperMultiProg_mq_le (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 qep maxForwardJumps (t - 2) t la)

theorem redFSAuthDFShiftedDir2PaperMultiAtomicProg_gRedBounded
    (stage la : Bool) (j qR q qep t : ℕ)
    (hqep : qep ≤ q + 11 := by omega) :
    GRedBounded
      (redFSAuthDFShiftedDir2PaperMultiAtomicProg ℓ Pt C Dh encPt encT idOf lam stage la j qR q qep t)
      (fun _ => 1) (fun _ => 0) q (2 * q) (ratchetCostBudget q qep) :=
  compileStage2_gRedBounded_of_ite ℓ Pt C Dh encPt encT idOf lam stage la j qR q qep
    (fun h => h.2)
    (fun h => redFSAuthDFShiftedPaperMultiGenProg_bounds q qep qR 0 (t - 1) t false la
      (Or.inr ⟨rfl, rfl⟩) hqep (by omega) h.1 h.2)
    (redFSAuthDFShiftedDir2PaperMultiProg_mq_le (q + 1) ((q + 1) * (maxForwardJumps + 1)) qep maxForwardJumps (t - 1) t la)

theorem redFSAuthDFCasePaperMultiAtomicProg_gRedBounded
    (stage la : Bool) (j qR q qep : ℕ) (tL : Option ℕ) (t : ℕ)
    (hqep : qep ≤ q + 11 := by omega) :
    GRedBounded
      (redFSAuthDFCasePaperMultiAtomicProg ℓ Pt C Dh encPt encT idOf lam stage la j qR q qep tL t)
      (fun _ => 1) (fun _ => 0) q (2 * q) (ratchetCostBudget q qep) := by
  unfold redFSAuthDFCasePaperMultiAtomicProg
  split_ifs
  · exact redFSAuthDFShiftedDir2PaperMultiAtomicProg_gRedBounded ℓ Pt C Dh encPt encT idOf lam stage la j qR q qep t hqep
  · exact redFSAuthDFShiftedPaperMultiAtomicProg_gRedBounded ℓ Pt C Dh encPt encT idOf lam stage la j qR q qep t hqep
  · exact redFSAuthDFPaperMultiAtomicProg_gRedBounded ℓ Pt C Dh encPt encT idOf lam stage la j qR q qep tL t hqep

theorem redFSAuthDFPaperMultiBucketAtomicProg_gRedBounded
    (stage la : Bool) (j qR q qep : ℕ) (tL : Option ℕ) (par : Bool) :
    GRedBounded
      (redFSAuthDFPaperMultiBucketAtomicProg ℓ Pt C Dh encPt encT idOf lam stage la j qR q qep tL par)
      (fun _ => 1) (fun _ => 0) q (2 * q) (ratchetCostBudget q qep) := by
  unfold redFSAuthDFPaperMultiBucketAtomicProg
  dsimp only
  split_ifs with h
  · refine gRedBounded_mono_budget
      (Nat.mul_le_mul_left _ (Nat.add_le_add_left (bits_mono (Nat.min_le_left qep (q + 11))) _))
      (ReductionDsl.fsaeadHeaderIface_ioHonest ℓ Pt C Dh encPt encT lam) ?_
    let qepC := min qep (q + 11)
    let L := q + 1
    let B0 := (q + 1) * (maxForwardJumps + 1)
    have hqepC : qepC ≤ q + 11 := Nat.min_le_right qep (q + 11)
    let R₁ : Stage2MultiRed B0 :=
      redFSAuthDFPaperMultiBucketModeProg L B0 1 4 qepC maxForwardJumps true la tL par
    let R₂ : Stage2MultiRed B0 :=
      redFSAuthDFPaperMultiBucketModeProg L B0 1 4 qepC maxForwardJumps false la tL par
    let Rb := ckaCoinBranchDFRed ℓ Pt C Dh encPt encT idOf lam B0 R₁ R₂
    let cCoin := Comp.sample (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (I := Stage2MultiIface) (Γ := [.unit]) CKASamp.bit .unit
    have hRb : Rb = coinBranchRed cCoin R₁ R₂ := rfl
    obtain ⟨⟨hif₁, hhd₁⟩, hs₁, hiQ₁, hfQ₁, htQ₁⟩ :=
      redFSAuthDFPaperMultiBucketModeProg_bounds q qepC qR true la tL par hqepC h.1 h.2
    obtain ⟨⟨hif₂, hhd₂⟩, hs₂, hiQ₂, hfQ₂, htQ₂⟩ :=
      redFSAuthDFPaperMultiBucketModeProg_bounds q qepC qR false la tL par hqepC h.1 h.2
    have hLM₁ : compListMNodes R₁.init + compListMNodes R₁.handle + compListMNodes R₁.finish ≤ 20 :=
      redFSAuthDFPaperMultiBucketModeProg_listM_le L B0 1 4 qepC maxForwardJumps true la tL par
    have hQC₁ : compQueryCount R₁.init + compQueryCount R₁.handle + compQueryCount R₁.finish ≤ 25 :=
      redFSAuthDFPaperMultiBucketModeProg_qCount_le L B0 1 4 qepC maxForwardJumps true la tL par
    have hLM₂ : compListMNodes R₂.init + compListMNodes R₂.handle + compListMNodes R₂.finish ≤ 20 :=
      redFSAuthDFPaperMultiBucketModeProg_listM_le L B0 1 4 qepC maxForwardJumps false la tL par
    have hQC₂ : compQueryCount R₂.init + compQueryCount R₂.handle + compQueryCount R₂.finish ≤ 25 :=
      redFSAuthDFPaperMultiBucketModeProg_qCount_le L B0 1 4 qepC maxForwardJumps false la tL par
    have hQ := coinBranchRed_totalQueries_le (fun _ => 1) (fun _ => 0) cCoin R₁ R₂ q (2 * q) rfl
      hiQ₁ hiQ₂ hfQ₁ hfQ₂ htQ₁ htQ₂
    have hparts : compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qepC qR B0) Rb.init +
        compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qepC qR B0) Rb.finish + 100000 ≤
          fig8AtomicStepBound q qepC ∧
        compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qepC qR B0) Rb.handle + 200000 ≤
          fig8AtomicStepBound q qepC := by
      rcases coinBranchRed_compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qepC qR B0) cCoin R₁ R₂ with
        ⟨hciW, hchW, hcfW⟩
      have hcCoinW : compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qepC qR B0) cCoin ≤ 210 := by
        simp [cCoin, compCostW, exprCostW, ckaSampC]
      have hinit_eq : compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qepC qR B0) R₂.init =
          compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qepC qR B0) R₁.init := rfl
      have hfin_eq : compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qepC qR B0) R₂.finish =
          compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qepC qR B0) R₁.finish := rfl
      rw [hinit_eq, max_self] at hciW
      rw [hfin_eq, max_self] at hcfW
      rw [hRb]
      simp only [Nat.max_def] at hchW
      dsimp only [R₁, R₂, L, B0] at hciW hchW hcfW hcCoinW hif₁ hhd₁ hif₂ hhd₂ ⊢
      split_ifs at hchW <;> omega
    have hSize : compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qepC qR B0) Rb.init +
        compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qepC qR B0) Rb.handle +
        compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qepC qR B0) Rb.finish + 400 ≤
          1400000 + 810 * bits (ratchetCostBudget q qepC) := by
      rcases coinBranchRed_compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qepC qR B0) cCoin R₁ R₂ with
        ⟨hciS, hchS, hcfS⟩
      have hcCoinS : compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qepC qR B0) cCoin ≤ 20 := by
        simp [cCoin, compSizeW, exprSizeW, ckaSampS]
      rw [hRb]
      simp only [aux_compSizeW_eq] at hciS hchS hcfS
      rw [hciS, hchS, hcfS]
      dsimp only [R₁, R₂, L, B0] at hs₁ hs₂ hcCoinS ⊢
      omega
    rcases coinBranchRed_compListMNodes cCoin R₁ R₂ with ⟨hl1, hl2, hl3⟩
    rcases coinBranchRed_compQueryCount cCoin R₁ R₂ with ⟨hq1, hq2, hq3⟩
    have hl0 : compListMNodes cCoin = 0 := rfl
    have hq0 : compQueryCount cCoin = 0 := rfl
    exact compileFsMultiDFAtomic_gRedBounded ℓ Pt C Dh encPt encT idOf lam stage la j qepC qR B0
      Rb q (2 * q) (hB0 := Nat.mul_le_mul_right _ (by omega)) (hparts := hparts)
      (hSize := aux_size_of_bundles_size ℓ Pt C Dh encPt encT idOf lam hSize) (hQ := hQ)
      (hqOut := le_rfl)
      (hListM := by rw [hRb, hl1, hl2, hl3, hl0]; omega)
      (hqCount := by rw [hRb, hq1, hq2, hq3, hq0]; omega)
      (hqR := h.2)
  · exact dummyFsStage2AtomicProg_gRedBounded Dh encPt C ℓ encT idOf lam qep q (2 * q)

end Stage2FsMultiAtomicProgs

end

end Computational.Proofs.SessionCostedFig8.DFProgFsStage2Bounds

-- AUTO-BRIDGE BEGIN
export Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs (
  coinBranchRed
  coinBranchRed_eval
  ckaCoinBranchDFRed
  ckaCoinBranchDFRed_eval
  ckaCoinBranchDFRed_eval_sampleT
  ckaCoinBranchDFRed_isQueryBoundP
  redFSAuthDFMultiAtomicProg
  redFSAuthDFMultiBucketAtomicProg
  redFSAuthDFPaperMultiAtomicProg
  redFSAuthDFShiftedPaperMultiAtomicProg
  redFSAuthDFShiftedDir2PaperMultiAtomicProg
  redFSAuthDFCasePaperMultiAtomicProg
  redFSAuthDFPaperMultiBucketAtomicProg
  redFSAuthDFPaperMultiBucketAtomicProg_eq_compile
)
-- AUTO-BRIDGE END

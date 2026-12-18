/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight  -- proof-setup: allow-public-import dynSessionRAMRedsTight / dynOuterDFCompiled appear in exported theorem signatures
public import Computational.Proofs.WordRAM.Session.TightAdviceBudget  -- proof-setup: allow-public-import Red1StaticCap / SessChainBudget appear in exported theorem signatures
import Computational.Proofs.WordRAM.Session.DynSessPhaseCodecCaps
import Computational.Proofs.WordRAM.Session.DynSimCaps
import Computational.Proofs.WordRAM.Session.DynSpkRegimeEngineDF
import Computational.Proofs.WordRAM.Session.DynSpkRegimeTightFig8Core
import Computational.Proofs.WordRAM.Session.OuterDFRedNodes
import Computational.Proofs.WordRAM.Session.SessPresNatFitProofs
import Computational.Proofs.WordRAM.Session.SessSpqrSplitExtCaps
import Computational.Proofs.WordRAM.Session.SimDynCodeSums
import Computational.Proofs.WordRAM.Session.SimQCCaps
import Computational.Proofs.WordRAM.Session.SimStaticCaps
meta import Lean
meta import Computational.Proofs.WordRAM.Compile.Auto.AstTactic

/-!
# Unified Tight Static-Cap Closers for `Fig8`, `OuterDF`, and Outer Simulators
  (`DynSpkRegimeTightClosers`)

**Not trusted** (`Computational/Proofs/` only, `std3` axioms only, `0` edits to `Specifications/`).

Consolidates `TightAdviceFig8` (`10/10` Fig8 caps), `TightAdviceOuterDF` (`7/7` OuterDF caps),
and `TightAdviceSim` (`simFig8` + `simDeliverForge` split-table simulator caps).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.SM (admissibleLastLeakGuesses)
open CryptoGames.SM.Construction (healEpoch)
open CryptoVerification.E2E (Bytes idsOf ratchetCostBudgetN v1SessionRedsHaltedClamped
  v1SessionRedsHaltedClamped_bounded v1SessionRedsHaltedClamped_eq v1SessionRedsHaltedRaw_eq
  v1SessionRedsHaltedRaw_fig8)
open CryptoVerification.E2E.RAM (CkaG Fig8DFG Fig8G Fig8RAMReds FsG PrngG PtPrfG SessG
  sessionRAMTimeMax)
open CryptoVerification.LibsignalSession (GRedBounded ratchetCostBudget)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec RAMWidthOK RAMWordWindow ramTime ramTimeK)
open ReductionDsl (Comp CostedReduction Expr Iface Ops SMTag SMTagDF Sig Ty Var atomicFig8Ops
  atomicPureOps atomicSessionOps atomicSig bits ckaTargetIface e2eSessionCodec
  extractPtPrfBaseIface fig8SmCodecDF fig8SmIface fig8SmIfaceDF fsaeadHeaderIface prngTargetIface)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.DynSpkRegimeTightClosers
open Game.PromotedCostedReds.KemFailRedInit (initKemTrackAtomicE)
open Game.PromotedCostedReds.SimDeliverForgeHaltedBase (dfHaltedT dfSendStepHaltedC dfStepHaltedC
  simDeliverForgeFinishHaltedC simDeliverForgeInitHaltedC)
open Game.PromotedCostedReds.SimDeliverForgeStepRecvFwd (dfRecvHookC)
open Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost (fwdRecvNewC fwdRecvSameC)
open Game.PromotedCostedReds.SimFig8Halted (simFig8HaltedFinishC simFig8HaltedInitC
  simFig8HaltedRawStepC simFig8HaltedStepSendC simFig8RedProgHalted simFig8RedProgHaltedReal)
open Game.PromotedCostedReds.SimFig8StepCorr (simFig8StepCorrC)
open Game.PromotedCostedReds.SimFig8StepRecvSameCost (recvSameBranchAtomicC semFwdHookAtomicC)
open ReductionDsl.OpQuery (TEmbed liftC)
open ReductionDsl.OpQuerySess (sessTblL)
open SessionCostedFig8.Bundles (compileSmAtomic
  fig8SmOpsShallow)
open SessionCostedFig8.DFProgBoundsPaper (challSimDF'PaperAtomicProg
  redCKAAuthDFCasePaperAtomicProg redPRNGAuthDFCasePaperAtomicProg)
open SessionCostedFig8.DFProgBucketBounds (dummyPrngStage2AtomicProg
  redCKAAuthDFPaperBucketAtomicProg redPRNGAuthDFPaperBucketHybridAtomicProg)
open SessionCostedHalt (clampDFRed clampFig8CostedReds clampSessionCostedReductionFamily
  clampSessionCostedReductionFamily_of_gt clampSessionCostedReductionFamily_of_le
  clampSessionCostedReductions dummyFig8CostedReds dummyFig8SmDFRed dummyFig8SmRed)
open Compile.Auto.AstMetric (AstCostSpec astCompM astCompM_renameM_le astExprM astExprM_renameM_le
  macroLenSpec metric_bool_casesOn_le metric_cond_le metric_dite_le metric_ite_le
  metric_option_casesOn_le metric_sum_casesOn_le nat_add1_le nat_add2_le nat_add3_le opWSpec)
open Compile.CodeSize (compLitW compNodes)
open Compile.CodeSizeDepth (RedOps compOpW)
open Compile.ExtAssembleC (QueryCode)
open Compile.InlineOps (InlineTbl)
open Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl)
open Native.SessLayPt (ptBitsOf)
open DynIdBase (defaultIdKey dynExtOps dynInTy elimDynRed instDynComp instDynRed pureOpLiftFig8
  pureOpLiftSession)
open DynIdsCompile (dynChallSimDF dynFig8ChallSim dynFig8PrivRedB dynFig8RedCKAAuth
  dynFig8RedCKAPriv dynFig8RedCKAPrivU dynFig8RedFSPriv dynFig8RedFSPrivCoin dynFig8RedPRNGAuth
  dynFig8RedPRNGPriv dynFig8SingleRed)
open DynIdsFsSim (bFsURawExt dummyFsStage2AtomicProgExt dynBFs dynBFsExt dynBFsExt_inst dynBFsU
  dynBFsUExt dynBFsUExt_inst dynFig8RedFSAuth dynFig8RedFSAuthExt dynFig8RedFSAuthExt_inst
  dynSimDeliverForgeExt dynSimDeliverForge_inst dynSimFig8Ext
  dynSimFig8_inst fig8RedFSAuthRawExt redFSAuthDFCasePaperMultiAtomicProgExt)
open DynIdsTransducers (compileDynFig8Red compileDynOuterDFRed compileDynOuterSessRed
  dynFig8CompiledReds dynFig8XS dynOuterDFCompiled dynSessPhaseCodecCode mkDynOuterSessRedParams)
open DynSessPhaseCodecCaps (dynSessPhaseCodecCode_desLen_le dynSessPhaseCodecCode_serLen_le
  dynSessPhaseCodecCode_small)
open DynSimCaps (dynSimDeliverForge_redOps_sessSmallHmac dynSimFig8_redOps_sessSmallHmac)
open DynSpkOuterCoinTight (dynSessionRAMRedsTight)
open DynSpkRegimeEngine (challSimDF'PaperProg_tight challSimProg_tight dummyPrngDFShallowProg_cw_le
  elimDynRed_compileFsMultiDFAtomicExt_sharp_le privRedBProg_tight redCKAAuthBucketProg_cw_le
  redCKAAuthDFPaperBucketProgGen_cw_le redCKAAuthDFPaperProg_cw_le
  redCKAAuthDFShiftedPaperGenProg_cw_le redCKAPrivProg_cw_le redCKAPrivUProg_cw_le
  redFSAuthMultiBucketProg_srcBounds redFSPrivUniCoinProg_cw_le redFSPrivUniProg_cw_le
  redPRNGAuthBucketHybridProg_cw_le redPRNGAuthDFPaperBucketSplitProgGen_cw_le
  redPRNGAuthDFPaperProg_cw_le redPRNGAuthDFShiftedPaperGenProg_cw_le redPRNGPrivProg_cw_le)
open DynSpkRegimeEngineDF (redFSAuthDFPaperMultiBucketCoin_multiFsSharp
  redFSAuthDFPaperMultiProg_multiFsSharp redFSAuthDFShiftedPaperMultiGenProg_multiFsSharp)
open TightAdviceCore (compLitCap compLitCap_le_six_size compLitCap_renameM compLitW_dropSamplePtC
  compLitW_liftC_le_cap exprLitCap liftCompLen sessOpLenTight sessOpWTight
  sessSpqrSplit_extOpLen sessSpqrSplit_extWOp_tight)
open TightAdviceWeight (cWeight)
open TightAdviceQC (dfChalTagLen f8ChalTagLen)
open TightAdviceSharp (ckaSessQueryCode_opCap_clamp_queryLBy_sharp
  dfSessQueryCodeAll_opCap_clamp_queryLBy_sharp dfSessQueryCode_opCap_clamp_queryLBy_sharp
  elimDynRed_sessBase_sharpWeight_le f8SessQueryCodeAll_opCap_clamp_queryLBy_sharp
  f8SessQueryCode_opCap_clamp_queryLBy_sharp fsSessQueryCode_opCap_clamp_queryLBy_sharp
  prngSessQueryCode_opCap_clamp_queryLBy_sharp sessBaseTagLenSharp sharpCW sharpOpMacroLDyn
  sharpOpWCap sharpSampM)
open DynSpkRegimeTightFig8Core (SessSharpQL addSpec astCompM_renComp astCompM_wk1Comp astExprM_liftExpr
  astExprM_renExpr astExprM_wk1Expr
  cWeightForm_eq_ast cWeightSpec compLitCap_elimDynComp_eq compileSessBaseRed_tight_core qfCompLen
  liftE2ESpec scaleSpec zipSpec
  ckaOpCapQC_caps_tight ckaQC_caps_tight ckaSampL
  compileDynFig8Red_cw_tight compileDynFig8Red_tight compileDynOuterDFRed_cw_tight
  compileDynOuterDFRed_tight dfQC_caps_tight dynFig8SingleRed_compileCkaAtomic_cw_le
  dynFig8SingleRed_compileCkaDFAtomic_cw_le dynFig8SingleRed_compileFsAtomic_cw_le
  dynFig8SingleRed_compilePrngAtomic_cw_le dynFig8SingleRed_compilePrngDFAtomic_cw_le
  dynFig8SingleRed_compileSmAtomic_tight dynFig8SingleRed_compileSmDFAtomic_tight
  dynFig8SingleRed_dummyFig8SmDFRed_cw_le dynFig8SingleRed_dummyFig8SmRed_cw_le
  dynFig8SingleRed_litW_le dynFig8SingleRed_litW_le_141M elimDynRed_fig8_litW_le_141M
  fig8QC_caps_tight fsQC_caps_tight gRedBounded_size_le_fig8SrcNodes prngQC_caps_tight
  redOps_compileCkaAtomic_smallHmac redOps_compileCkaDFAtomic_smallHmac
  redOps_compileFsAtomic_smallHmac redOps_compilePrngAtomic_smallHmac
  redOps_compilePrngDFAtomic_smallHmac redOps_compileSmAtomic_smallHmac
  redOps_compileSmDFAtomic_smallHmac redOps_dummyFig8SmDFRed_smallHmac
  redOps_dummyFig8SmRed_smallHmac redOps_dynFig8SingleRed_smallHmac sessBase_qc_wordBounds smMOpL
  smOpW smQOp smQueryL smSampL smTOpL)
open Fig8ChallCodecs (fig8CapNat fsCapNat)
open Fig8Compile (compileSessAdv dropSamplePtC fig8ToSessOps liftSessBaseRed
  noSamplePt_liftC ptStbl sessBaseIface sessPtIface withAtomicSmp)
open Fig8DynSessionBudgets (Fig8BaseQCCaps)
open Fig8PhaseCodecs (fig8SmallHmacOpB liftSessBaseRed_queriesIn_small sessSmallHmacOpB)
open Fig8RedNodes (bits_le_of_lt_two_pow fig8SrcNodes)
open Fig8RedParamsInst (ckaQC fig8QC fsQC prngQC)
open LinkInst (pos_of_ramWordWindow)
open LinkSlices (fig8AnsCap fig8DFAnsCap fsAnsCap)
open OuterDFReachWFOps (v1SessionRedsHaltedClamped_simDeliverForge_eq
  v1SessionRedsHaltedClamped_simFig8_eq)
open OuterDFRedNodes (sessSpqr_compReq_le_nodes_of_req)
open OuterDFSimRedOps (sessSpqrExtCode)
open OuterDFSliceInst (outerDst outerFB outerHB outerSessTD outerSessTS outerSessXF outerSessXI
  outerSessXS)
open SessCoinCapsLib (sessTbl_post_litW_zero)
open SessOpAnsCap (ckaPrngAnsCap dfSessQueryCode_opCap sessOpAnsCap)
open SessPresNatFitProofs (lt_two_pow_of_ramWidthOK)
open SessSpqrSplitExtCaps (atomicSpqrStateSplitTbl_bnd)
open SimDynCodeSums (dynSimDeliverForge_lifted_sums dynSimFig8_lifted_sums)
open SimQCCaps (qcSimDF_caps qcSimF8_caps)
open SimStaticCaps (outerSess_FB_HB_le)
open SpkCompile (SessBaseRedParams SessCoinBaseRedParams)
open TightAdviceBudget (Red1StaticCap SessChainBudget)
open TightAdviceRouterMacros (elimDynRed_compileFsMultiAtomicExt_tight_le
  elimDynRed_dummyFsStage2AtomicProgExt_tight_le elimDynRed_liftStaticRed_dummyFig8SmDFRed_tight_le
  elimDynRed_liftStaticRed_dummyFig8SmRed_tight_le)

/-! ## §1. Shared Records & Width / Branch Helpers -/

/-- Raw `(xsB, xsL, m1B, m1L)` static-cap record for all 10 `Fig8` reductions on `F`. -/
structure Fig8RedsRawCapsAt (xsB xsL m1B m1L qep q : ℕ) (F : Fig8RAMReds) : Prop where
  challSim : Red1StaticCap xsB xsL F.challSim
  privRedB : ∀ i < qep + 2, Red1StaticCap xsB xsL (F.privRedB i)
  redCKAAuth : ∀ tL ∈ admissibleLastLeakGuesses 3 (qep + 2),
    Red1StaticCap m1B m1L (F.redCKAAuth tL)
  redPRNGAuth : ∀ (tL : Option ℕ) (t : ℕ),
    tL ∈ admissibleLastLeakGuesses 3 (qep + 2) → t ∈ Finset.Ico (healEpoch tL) (qep + 3) →
    Red1StaticCap m1B m1L (F.redPRNGAuth tL t)
  redFSAuth : ∀ (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ),
    tL ∈ admissibleLastLeakGuesses 3 (qep + 2) → t ∈ Finset.Ico (healEpoch tL) (qep + 3) →
    j ≤ q → Red1StaticCap m1B m1L (F.redFSAuth stage la j tL t)
  redCKAPriv : ∀ (tL : Option ℕ) (i : ℕ), i < qep + 2 → tL ∈ admissibleLastLeakGuesses 3 i →
    Red1StaticCap m1B m1L (F.redCKAPriv tL i)
  redCKAPrivU : ∀ (tL : Option ℕ) (i : ℕ), i < qep + 2 → tL ∈ admissibleLastLeakGuesses 3 i →
    Red1StaticCap m1B m1L (F.redCKAPrivU tL i)
  redPRNGPriv : ∀ (tL : Option ℕ) (i : ℕ), i < qep + 2 → tL ∈ admissibleLastLeakGuesses 3 i →
    Red1StaticCap m1B m1L (F.redPRNGPriv tL i)
  redFSPriv : ∀ i < qep + 2, Red1StaticCap m1B m1L (F.redFSPriv i)
  redFSPrivCoin : ∀ i < qep + 2, Red1StaticCap m1B m1L (F.redFSPrivCoin i)

abbrev Fig8RedsStaticCapsAt (B : SessChainBudget) (qep q : ℕ) (F : Fig8RAMReds) : Prop :=
  Fig8RedsRawCapsAt B.tierXS_B B.tierXS_L B.tierM1_B B.tierM1_L qep q F

theorem Fig8RedsRawCapsAt.mono {xsB xsL m1B m1L xsB' xsL' m1B' m1L' qep q : ℕ} {F : Fig8RAMReds}
    (h : Fig8RedsRawCapsAt xsB xsL m1B m1L qep q F)
    (h1 : xsB ≤ xsB') (h2 : xsL ≤ xsL') (h3 : m1B ≤ m1B') (h4 : m1L ≤ m1L') :
    Fig8RedsRawCapsAt xsB' xsL' m1B' m1L' qep q F where
  challSim := h.challSim.mono h1 h2
  privRedB i hi := (h.privRedB i hi).mono h1 h2
  redCKAAuth tL htL := (h.redCKAAuth tL htL).mono h3 h4
  redPRNGAuth tL t htL ht := (h.redPRNGAuth tL t htL ht).mono h3 h4
  redFSAuth st la j tL t htL ht hj := (h.redFSAuth st la j tL t htL ht hj).mono h3 h4
  redCKAPriv tL i hi htL := (h.redCKAPriv tL i hi htL).mono h3 h4
  redCKAPrivU tL i hi htL := (h.redCKAPrivU tL i hi htL).mono h3 h4
  redPRNGPriv tL i hi htL := (h.redPRNGPriv tL i hi htL).mono h3 h4
  redFSPriv i hi := (h.redFSPriv i hi).mono h3 h4
  redFSPrivCoin i hi := (h.redFSPrivCoin i hi).mono h3 h4

private theorem ite_true_eq {α : Sort _} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a := ite_eq_left_of_eq_true a b (eq_true h)

private theorem ite_false_eq {α : Sort _} {P : Prop} [Decidable P] (h : ¬P) (a b : α) :
    (if P then a else b) = b := ite_eq_right_of_eq_false a b (eq_false h)

private theorem q_add_three_lt_pow75 {ℓ w n_red qep q : ℕ} (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red) : q + 3 < 2 ^ 75 := by
  have hT := lt_two_pow_of_ramWidthOK hW
  have hw2 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hWin.2
  have hTime : 65536 * ratchetCostBudgetN (q + 2) (qep + 1) ≤ sessionRAMTimeMax ℓ qep q n_red := by
    simp only [sessionRAMTimeMax, ramTime, show ramTimeK = 65536 from rfl]; omega
  have hRat : 2 ^ 26 * (q + 3) ^ 2 ≤ ratchetCostBudgetN (q + 2) (qep + 1) := by
    change 2 ^ 26 * (q + 3) ^ 2 ≤ 2 ^ 12 * (q + 3) ^ 2 * (maxForwardJumps + bits (qep + 1))
    have := Nat.mul_le_mul_left (2 ^ 12 * (q + 3) ^ 2)
      (by dsimp only [maxForwardJumps]; omega : 2 ^ 14 ≤ maxForwardJumps + bits (qep + 1))
    have : 2 ^ 26 * (q + 3) ^ 2 = 2 ^ 12 * (q + 3) ^ 2 * 2 ^ 14 := by ring
    omega
  have hSq : 2 ^ 43 * (q + 3) ^ 2 < 2 ^ 192 := by
    have : 2 * (65536 * (2 ^ 26 * (q + 3) ^ 2)) = 2 ^ 43 * (q + 3) ^ 2 := by ring
    have := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 65536 hRat); omega
  by_contra hge
  have := Nat.mul_le_mul_left (2 ^ 43) (Nat.pow_le_pow_left (Nat.le_of_not_lt hge) 2)
  have : 2 ^ 192 ≤ 2 ^ 43 * (2 ^ 75) ^ 2 := by norm_num
  omega

private theorem bits_le_200_of_lt_pow76 {x : ℕ} (hx : x < 2 ^ 76) : bits x ≤ 200 :=
  bits_le_of_lt_two_pow (by decide) (Nat.lt_of_lt_of_le hx (by norm_num))

private theorem b0_lt_pow95 {q : ℕ} (hq : q + 3 < 2 ^ 75) :
    (q + 1) * (maxForwardJumps + 1) < 2 ^ 95 := by
  have := Nat.mul_lt_mul_of_lt_of_lt (by omega : q + 1 < 2 ^ 75)
    (by dsimp only [maxForwardJumps]; norm_num : maxForwardJumps + 1 < 2 ^ 20)
  have : 2 ^ 75 * 2 ^ 20 = 2 ^ 95 := by norm_num
  omega

/-! ## §2. `10 / 10` Tight Static Caps for `dynFig8CompiledReds` -/

section TightFig8Proofs
variable {ℓ w n_red qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt]
  (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
  (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red) (hPt : ptBitsOf Pt ≤ 512)
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

local notation "S_HW0" => pos_of_ramWordWindow hWin
local notation "S_ID" => idsOf defaultIdKey defaultIdKey

private theorem f8ChalTagLen_pos (g : SMTag) : 1 ≤ f8ChalTagLen g := by cases g <;> decide

include hWin hℓ hW hPt in
private theorem close_fig8Sm_xs (P)
    (hP : qfCompLen smQOp smTOpL smMOpL smSampL smQueryL P.init +
        qfCompLen smQOp smTOpL smMOpL smSampL smQueryL P.handle +
        qfCompLen smQOp smTOpL smMOpL smSampL smQueryL P.finish ≤ 97000 ∧
      compOpW smOpW P.init + compOpW smOpW P.handle + compOpW smOpW P.finish ≤ 200000 ∧
      compLitW P.init + compLitW P.handle + compLitW P.finish ≤ 31000) (xS : ℕ) :
    Red1StaticCap 51000000 114000
      (compileDynFig8Red C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w S_HW0 n_red q
        (fig8QC C K Dh encPt encT decT lam w S_HW0 n_red q)
        (dynFig8SingleRed (compileSmAtomic ℓ Pt C Dh encPt encT S_ID lam P)) xS) := by
  have hTr := dynFig8SingleRed_compileSmAtomic_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) hℓ S_ID P
  exact compileDynFig8Red_tight (Lcap := 100600) (WopCap := 215000) (litCap := 93000)
    hWin hℓ hW hPt (fig8SmIface ℓ Pt) _ f8ChalTagLen f8ChalTagLen_pos _ xS
    (redOps_dynFig8SingleRed_smallHmac (redOps_compileSmAtomic_smallHmac _ _))
    (fig8QC_caps_tight hWin hℓ hW hPt)
    (f8SessQueryCode_opCap_clamp_queryLBy_sharp S_HW0 (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n_red))
    (hTr.1.trans (Nat.add_le_add_right hP.1 3600)) (hTr.2.1.trans
      (Nat.add_le_add_right hP.2.1 15000))
    (hTr.2.2.trans (Nat.mul_le_mul_left 3 hP.2.2)) (by decide) (by decide) (by decide)

include hWin hℓ hW hPt in
private theorem dynFig8ChallSim_raw (xS : ℕ) :
    Red1StaticCap 51000000 114000
      (compileDynFig8Red C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w S_HW0 n_red q
        (fig8QC C K Dh encPt encT decT lam w S_HW0 n_red q)
        (dynFig8ChallSim (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q) xS) := by
  have hq75 := q_add_three_lt_pow75 hWin hW
  have hbq : bits q ≤ 200 := bits_le_200_of_lt_pow76 (by omega)
  dsimp only [dynFig8ChallSim]; rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  by_cases hcl : qep ≤ q + 4 <;>
    (simp only [hcl, ↓reduceIte]; try dsimp only [clampSessionCostedReductions, clampFig8CostedReds]
     rw [v1SessionRedsHaltedRaw_fig8]
     exact close_fig8Sm_xs hWin hℓ hW hPt C K Dh encPt encT decT lam _
       (challSimProg_tight q _ hbq (bits_le_200_of_lt_pow76 (by omega))) xS)

include hWin hℓ hW hPt in
private theorem dynFig8PrivRedB_raw (i : ℕ) (hi : i < qep + 2) (xS : ℕ) :
    Red1StaticCap 51000000 114000
      (compileDynFig8Red C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w S_HW0 n_red q
        (fig8QC C K Dh encPt encT decT lam w S_HW0 n_red q)
        (dynFig8PrivRedB (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i) xS) := by
  have hq75 := q_add_three_lt_pow75 hWin hW
  have hbq : bits q ≤ 200 := bits_le_200_of_lt_pow76 (by omega)
  dsimp only [dynFig8PrivRedB]; rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  by_cases hcl : qep ≤ q + 4
  · simp only [hcl, ↓reduceIte]; rw [v1SessionRedsHaltedRaw_fig8]
    exact close_fig8Sm_xs hWin hℓ hW hPt C K Dh encPt encT decT lam _
      (privRedBProg_tight q (qep + 1) i hbq (bits_le_200_of_lt_pow76 (by omega))
        (bits_le_200_of_lt_pow76 (by omega))) xS
  · simp only [hcl, ↓reduceIte]; dsimp only [clampSessionCostedReductions, clampFig8CostedReds,
    dummyFig8CostedReds]
    rw [v1SessionRedsHaltedRaw_fig8]; split_ifs with hci
    · exact close_fig8Sm_xs hWin hℓ hW hPt C K Dh encPt encT decT lam _
        (privRedBProg_tight q (q + 4 + 1) i hbq (bits_le_200_of_lt_pow76 (by omega))
          (bits_le_200_of_lt_pow76 (by omega))) xS
    · have hLit0 := dynFig8SingleRed_litW_le (K := K) (decT := decT) (W := Fig8G Pt ℓ) (I :=
      fig8SmIface ℓ Pt)
        (dummyFig8SmRed ℓ C Dh encPt encT lam (fig8SmIface ℓ Pt))
      have hZ : compLitW (dummyFig8SmRed ℓ C Dh encPt encT lam (fig8SmIface ℓ Pt)).init +
          compLitW (dummyFig8SmRed ℓ C Dh encPt encT lam (fig8SmIface ℓ Pt)).handle +
          compLitW (dummyFig8SmRed ℓ C Dh encPt encT lam (fig8SmIface ℓ Pt)).finish = 0 := rfl
      exact compileDynFig8Red_cw_tight (M := 200000) (litCap := 0) hWin hℓ hW hPt (fig8SmIface ℓ Pt)
        _ f8ChalTagLen f8ChalTagLen_pos _ xS
        (redOps_dynFig8SingleRed_smallHmac (redOps_dummyFig8SmRed_smallHmac _))
        (fig8QC_caps_tight hWin hℓ hW hPt)
        (f8SessQueryCode_opCap_clamp_queryLBy_sharp S_HW0 (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n_red))
        (dynFig8SingleRed_dummyFig8SmRed_cw_le hℓ (fig8SmIface ℓ Pt) f8ChalTagLen)
        (hLit0.trans (by omega)) (by decide) (by decide) (by decide)

include hWin hℓ hW hPt in
private theorem dynFig8RedFSAuth_raw (stage la : Bool) (j : ℕ) (hj : j ≤ q)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 3 (qep + 2))
    (t : ℕ) (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 3)) (xS : ℕ) :
    Red1StaticCap 819100000 1557000
      (compileDynFig8Red C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w S_HW0 n_red q
        (fsQC C K Dh encPt encT decT lam w S_HW0 n_red q)
        (dynFig8RedFSAuth (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t) xS) := by
  have hq75 := q_add_three_lt_pow75 hWin hW
  have hB0 := b0_lt_pow95 hq75
  have hBnd := (v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q).2.1.2.2.2.2.1 tL htL t ht j (Nat.lt_succ_of_le hj) stage la
  rw [← dynFig8RedFSAuthExt_inst ℓ C Dh encPt encT lam K defaultIdKey defaultIdKey decT qep q
    stage la j tL t] at hBnd
  have hLit := elimDynRed_fig8_litW_le_141M (K := K) (decT := decT) (W := FsG Pt ℓ) (I :=
    fsaeadHeaderIface ℓ Pt)
    le_rfl hWin hW defaultIdKey defaultIdKey hBnd
  have hReal : ∀ qepR, qepR < 2 ^ 95 →
      let R := elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) (fig8RedFSAuthRawExt (Pt :=
        Pt) ℓ C Dh encPt encT lam qepR q stage la j tL t)
      let RL := (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt) (fig8ToSessOps K decT R))
      compLitW RL.init + compLitW RL.handle + compLitW RL.finish ≤ 140509184 →
      Red1StaticCap 819100000 1557000
        (compileDynFig8Red C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w S_HW0 n_red q
          (fsQC C K Dh encPt encT decT lam w S_HW0 n_red q) R xS) := by
    intro qepR hqR R RL hLitR
    dsimp only [R, RL, fig8RedFSAuthRawExt] at hLitR ⊢
    let _ : Inhabited Pt := ⟨0⟩
    have hT := elimDynRed_compileFsMultiAtomicExt_tight_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K)
      (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hℓ stage la
      ((q + 1) * (t - healEpoch tL) + j) qepR (min (2 * q) (q + 2)) ((q + 1) * (maxForwardJumps +
        1))
      450000 200000 927000 2820000 6050 460 1 hqR hB0 _
      (redFSAuthMultiBucketProg_srcBounds (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 qepR
        maxForwardJumps ((q + 1) * (maxForwardJumps + 1)) (decide (j = 0)) la tL
        (decide (CryptoGames.Party.senderOf t == .A)))
    exact compileDynFig8Red_tight (Lcap := 1543530) (WopCap := 3020000) (litCap := 140509184)
      (capB := 819100000) (capL := 1557000) hWin hℓ hW hPt (fsaeadHeaderIface ℓ Pt) _
      (fun _ => 1100) (fun _ => by decide) _ xS hT.2.2 (fsQC_caps_tight hWin hℓ hW hPt)
      (fsSessQueryCode_opCap_clamp_queryLBy_sharp S_HW0 (sessOpAnsCap ℓ) (fsAnsCap ℓ q n_red))
      (hT.1.trans (by decide)) (hT.2.1.trans (by decide)) hLitR (by decide) (by decide) (by decide)
  dsimp only [dynFig8RedFSAuth, dynFig8RedFSAuthExt] at hLit ⊢
  by_cases hqep : qep ≤ q + 4
  · rw [ite_true_eq hqep] at hLit ⊢; exact hReal (qep + 1) (by omega) hLit
  · rw [ite_false_eq hqep] at hLit ⊢
    by_cases hcl : tL ∈ admissibleLastLeakGuesses (2 + 1) ((q + 4 + 1) + 1) ∧ t ∈ Finset.Ico
      (healEpoch tL) ((q + 4 + 1) + 2)
    · rw [ite_true_eq hcl] at hLit ⊢; exact hReal (q + 4 + 1) (by omega) hLit
    · rw [ite_false_eq hcl] at hLit ⊢
      have hD := elimDynRed_liftStaticRed_dummyFig8SmRed_tight_le (ℓ := ℓ) (Pt := Pt) (C := C)
        (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      exact compileDynFig8Red_tight (Lcap := 1543530) (WopCap := 3020000) (litCap := 140509184)
        (capB := 819100000) (capL := 1557000) hWin hℓ hW hPt (fsaeadHeaderIface ℓ Pt) _
        (fun _ => 1100) (fun _ => by decide) _ xS hD.2.2 (fsQC_caps_tight hWin hℓ hW hPt)
        (fsSessQueryCode_opCap_clamp_queryLBy_sharp S_HW0 (sessOpAnsCap ℓ) (fsAnsCap ℓ q n_red))
        (hD.1.trans (by decide)) (by omega) hLit (by decide) (by decide) (by decide)

local macro "fig8_m1" xS:term "," W:term "," I:term "," hQC:ident "," hQL:ident "," hBnd:term ","
    fn:ident "," cond:term "," hOps:ident "," cwTr:ident "," hProg:term : tactic =>
  `(tactic| (
    have hLit := dynFig8SingleRed_litW_le_141M (K := K) (decT := decT) (W := $W) (I := $I)
      le_rfl hWin hW $hBnd
    refine compileDynFig8Red_cw_tight (M := 633100000) (litCap := 140509184)
      hWin hℓ hW hPt $I _ (fun _ => 1100) (fun _ => by decide) _ $xS ?_ $hQC $hQL ?_ hLit
        (by decide) (by decide) (by decide)
    · dsimp only [$fn:ident]; rw [v1SessionRedsHaltedClamped_eq]
      unfold clampSessionCostedReductionFamily
      by_cases hcl : qep ≤ q + 4
      · simp only [hcl, ↓reduceIte]; rw [v1SessionRedsHaltedRaw_fig8]
        exact redOps_dynFig8SingleRed_smallHmac ($hOps _ _ _)
      · simp only [hcl, ↓reduceIte]; dsimp only [clampSessionCostedReductions, clampFig8CostedReds,
          dummyFig8CostedReds]
        rw [v1SessionRedsHaltedRaw_fig8]; split_ifs
        · exact redOps_dynFig8SingleRed_smallHmac ($hOps _ _ _)
        · exact redOps_dynFig8SingleRed_smallHmac (redOps_dummyFig8SmRed_smallHmac _)
    · dsimp only [$fn:ident]; rw [v1SessionRedsHaltedClamped_eq]
      unfold clampSessionCostedReductionFamily
      by_cases hcl : qep ≤ q + 4
      · rw [ite_true_eq hcl, v1SessionRedsHaltedRaw_fig8]
        exact (($cwTr hℓ _ _ _).trans (Nat.add_le_add_right $hProg 3100000)).trans (by decide)
      · rw [ite_false_eq hcl]; dsimp only [clampSessionCostedReductions, clampFig8CostedReds,
          dummyFig8CostedReds]
        rw [v1SessionRedsHaltedRaw_fig8]; by_cases hm : $cond
        · rw [ite_true_eq hm]
          exact (($cwTr hℓ _ _ _).trans (Nat.add_le_add_right $hProg 3100000)).trans (by decide)
        · rw [ite_false_eq hm]
          exact (dynFig8SingleRed_dummyFig8SmRed_cw_le hℓ $I (fun _ => 1100)).trans (by decide)))

include hWin hℓ hW hPt in
/-- **Complete `10 / 10` raw static caps** (`XS: 51M / 114k`, `M1: 819.1M / 1,557k`) for `dynFig8CompiledReds`. -/
theorem dynFig8CompiledReds_raw (xS : ℕ := dynFig8XS ℓ n_red q) :
    Fig8RedsRawCapsAt 51000000 114000 819100000 1557000 qep q
      (dynFig8CompiledReds ℓ Pt C K Dh encPt encT decT lam w S_HW0 n_red qep q xS) := by
  have hF8 := (v1SessionRedsHaltedClamped_bounded (Pt :=
    Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q).2.1
  have hCkaQC : Fig8BaseQCCaps S_HW0 (ckaQC C K Dh encPt encT decT lam w S_HW0) :=
    ckaQC_caps_tight hWin hℓ hPt
  have hCkaQL := ckaSessQueryCode_opCap_clamp_queryLBy_sharp (ℓ := ℓ) (capChal :=
    ckaPrngAnsCap) S_HW0 (sessOpAnsCap ℓ)
    (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
  have hPrngQC : Fig8BaseQCCaps S_HW0 (prngQC C K Dh encPt encT decT lam w S_HW0) :=
    prngQC_caps_tight hWin hℓ hPt
  have hPrngQL := prngSessQueryCode_opCap_clamp_queryLBy_sharp (ℓ := ℓ) (capChal :=
    ckaPrngAnsCap) S_HW0 (sessOpAnsCap ℓ)
    (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
  have hFsQC : Fig8BaseQCCaps S_HW0 (fsQC C K Dh encPt encT decT lam w S_HW0 n_red q) :=
    fsQC_caps_tight hWin hℓ hW hPt
  have hFsQL := fsSessQueryCode_opCap_clamp_queryLBy_sharp (ℓ := ℓ) (capNat := fsCapNat) S_HW0
    (sessOpAnsCap ℓ) (fsAnsCap ℓ q n_red)
    (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
  refine ⟨dynFig8ChallSim_raw hWin hℓ hW hPt C K Dh encPt encT decT lam xS,
    fun i hi => dynFig8PrivRedB_raw hWin hℓ hW hPt C K Dh encPt encT decT lam i hi xS,
    fun tL htL => ?_, fun tL t htL ht => ?_,
    fun st la j tL t htL ht hj => dynFig8RedFSAuth_raw hWin hℓ hW hPt C K Dh encPt encT decT lam
      st la j hj tL htL t ht xS,
    fun tL i hi htL => ?_, fun tL i hi htL => ?_, fun tL i hi htL => ?_, fun i hi => ?_,
      fun i hi => ?_⟩
  · fig8_m1 xS, CkaG Pt, ckaTargetIface ℓ Pt, hCkaQC, hCkaQL, hF8.2.2.1 tL htL, dynFig8RedCKAAuth,
      tL ∈ admissibleLastLeakGuesses (2 + 1) (q + 4 + 1 + 1),
      redOps_compileCkaAtomic_smallHmac, dynFig8SingleRed_compileCkaAtomic_cw_le,
      redCKAAuthBucketProg_cw_le _ _ _ _ _ _
  · fig8_m1 xS, PrngG Pt, prngTargetIface ℓ Pt, hPrngQC, hPrngQL, hF8.2.2.2.1 tL htL t ht,
      dynFig8RedPRNGAuth,
      tL ∈ admissibleLastLeakGuesses (2 + 1) (q + 4 + 1 + 1) ∧ t ∈ Finset.Ico (healEpoch tL) (q + 4 + 1 + 2),
      redOps_compilePrngAtomic_smallHmac, dynFig8SingleRed_compilePrngAtomic_cw_le,
      redPRNGAuthBucketHybridProg_cw_le _ _ _ _ _ _ _
  · fig8_m1 xS, CkaG Pt, ckaTargetIface ℓ Pt, hCkaQC, hCkaQL, hF8.2.2.2.2.2.1 i hi tL htL,
      dynFig8RedCKAPriv, i < q + 4 + 1 + 1,
      redOps_compileCkaAtomic_smallHmac, dynFig8SingleRed_compileCkaAtomic_cw_le,
      redCKAPrivProg_cw_le _ _ _ _ _ _ _
  · fig8_m1 xS, CkaG Pt, ckaTargetIface ℓ Pt, hCkaQC, hCkaQL, hF8.2.2.2.2.2.2.1 i hi tL htL,
      dynFig8RedCKAPrivU, i < q + 4 + 1 + 1,
      redOps_compileCkaAtomic_smallHmac, dynFig8SingleRed_compileCkaAtomic_cw_le,
      redCKAPrivUProg_cw_le _ _ _ _ _ _ _
  · fig8_m1 xS, PrngG Pt, prngTargetIface ℓ Pt, hPrngQC, hPrngQL, hF8.2.2.2.2.2.2.2.1 i hi tL htL,
      dynFig8RedPRNGPriv, i < q + 4 + 1 + 1,
      redOps_compilePrngAtomic_smallHmac, dynFig8SingleRed_compilePrngAtomic_cw_le,
      redPRNGPrivProg_cw_le _ _ _ _ _ _ _
  · fig8_m1 xS, FsG Pt ℓ, fsaeadHeaderIface ℓ Pt, hFsQC, hFsQL, hF8.2.2.2.2.2.2.2.2.1 i hi,
      dynFig8RedFSPriv, i < q + 4 + 1 + 1,
      redOps_compileFsAtomic_smallHmac, dynFig8SingleRed_compileFsAtomic_cw_le,
      redFSPrivUniProg_cw_le _ _ _ _ _ _
  · fig8_m1 xS, FsG Pt ℓ, fsaeadHeaderIface ℓ Pt, hFsQC, hFsQL, hF8.2.2.2.2.2.2.2.2.2.1 i hi,
      dynFig8RedFSPrivCoin, i < q + 4 + 1 + 1,
      redOps_compileFsAtomic_smallHmac, dynFig8SingleRed_compileFsAtomic_cw_le,
      redFSPrivUniCoinProg_cw_le _ _ _ _ _ _

include hWin hℓ hW hPt in
/-- **Complete `10 / 10` `Fig8RedsStaticCapsAt SessChainBudget.tight36` for `dynFig8CompiledReds`**. -/
theorem dynFig8CompiledReds_tight36 (xS : ℕ := dynFig8XS ℓ n_red q) :
    Fig8RedsStaticCapsAt SessChainBudget.tight36 qep q
      (dynFig8CompiledReds ℓ Pt C K Dh encPt encT decT lam w S_HW0 n_red qep q xS) :=
  (dynFig8CompiledReds_raw hWin hℓ hW hPt C K Dh encPt encT decT lam xS).mono (by decide)
    (by decide) (by decide) (by decide)

end TightFig8Proofs

/-! ## §3. `7 / 7` Sharp & `tight36` Static Caps for `OuterDF` -/

section OuterDFClosers
variable {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt]
  (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
  (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512)
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

local notation "S_HW0" => pos_of_ramWordWindow hWin
local notation "S_ID" => idsOf defaultIdKey defaultIdKey
local notation "S_F8Ops" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "S_PLF" => pureOpLiftFig8 ℓ Pt C Dh encPt encT lam
local notation "S_CLAMP" => v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q
local notation "S_CLAMPB" => v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q
local notation "S_LIFT(" W ", " I ", " c ")" =>
  liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
    (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) sessOpLenTight 75
      (sessBaseTagLenSharp (fun _ => 1100)) c

private abbrev SingleCWSpec {ιW : Type} (W : OracleSpec ιW)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) {rIn : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction S_F8Ops (withAtomicSmp I) (Fig8DFG Pt ℓ)
      (fig8SmCodecDF ℓ Pt) rIn .unit .bool .bool)
    (M : ℕ) : Prop :=
  let RS := fig8ToSessOps K decT R₀
  RedOps (fun o => fig8SmallHmacOpB o = true) R₀ ∧
  434 * (S_LIFT(W, I, RS.init) + S_LIFT(W, I, RS.handle) + S_LIFT(W, I, RS.finish)) +
    (compOpW (sessOpWTight ℓ) RS.init + compOpW (sessOpWTight ℓ) RS.handle + compOpW
      (sessOpWTight ℓ) RS.finish) ≤ M

private abbrev FsMultiSpec {rIn : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction S_F8Ops (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (Fig8DFG Pt ℓ)
      (fig8SmCodecDF ℓ Pt)
      rIn .unit .bool .bool) (Lcap WopCap : ℕ) : Prop :=
  let RS := fig8ToSessOps K decT R₀
  S_LIFT(FsG Pt ℓ, fsaeadHeaderIface ℓ Pt, RS.init) + S_LIFT(FsG Pt ℓ, fsaeadHeaderIface ℓ Pt,
    RS.handle) +
    S_LIFT(FsG Pt ℓ, fsaeadHeaderIface ℓ Pt, RS.finish) ≤ Lcap ∧
  compOpW (sessOpWTight ℓ) RS.init + compOpW (sessOpWTight ℓ) RS.handle + compOpW
    (sessOpWTight ℓ) RS.finish ≤ WopCap ∧
  RedOps (fun o => fig8SmallHmacOpB o = true) R₀

omit [BitCodec Pt] [Inhabited Pt] in
include hℓ in
private theorem clampedSingleCW {M : ℕ} {ιW : Type} {W : OracleSpec ιW}
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    {R_clamped : CostedReduction S_F8Ops (withAtomicSmp I) (Fig8DFG Pt ℓ)
      (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool}
    {rawOf : ℕ → CostedReduction S_F8Ops (withAtomicSmp I) (Fig8DFG Pt ℓ)
      (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool}
    (Pcl : Prop) [Decidable Pcl]
    (hLe : qep ≤ q + 4 → R_clamped = rawOf (qep + 1))
    (hGtIn : ¬ qep ≤ q + 4 → Pcl → R_clamped = rawOf (q + 4 + 1))
    (hGtOut : ¬ qep ≤ q + 4 → ¬ Pcl → R_clamped = dummyFig8SmDFRed ℓ C Dh encPt encT lam
      (withAtomicSmp I))
    (hRaw : ∀ qep', SingleCWSpec C K Dh encPt encT decT lam W I (dynFig8SingleRed (rawOf qep')) M)
    (hM : 200000 ≤ M) :
    SingleCWSpec C K Dh encPt encT decT lam W I (dynFig8SingleRed R_clamped) M := by
  by_cases hqep : qep ≤ q + 4
  · rw [hLe hqep]; exact hRaw (qep + 1)
  · by_cases hcl : Pcl
    · rw [hGtIn hqep hcl]; exact hRaw (q + 4 + 1)
    · rw [hGtOut hqep hcl]
      exact ⟨redOps_dynFig8SingleRed_smallHmac (redOps_dummyFig8SmDFRed_smallHmac _),
        (dynFig8SingleRed_dummyFig8SmDFRed_cw_le (K := K) (decT := decT) (W := W) hℓ I
          (fun _ => 1100)).trans hM⟩

omit [BitCodec Pt] [Inhabited Pt] in
private theorem dummyStage2FsMultiSpec {Lcap WopCap : ℕ} (hL : 6000 ≤ Lcap) :
    FsMultiSpec C K Dh encPt encT decT lam (elimDynRed S_PLF
      (dummyFsStage2AtomicProgExt ℓ C Dh encPt encT lam)) Lcap WopCap := by
  have h := elimDynRed_dummyFsStage2AtomicProgExt_tight_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K)
    (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
  exact ⟨h.1.trans hL, h.2.1.le.trans (Nat.zero_le _), h.2.2⟩

include hWin hℓ hW hPt in
private theorem closeOuterDFSingle {M capB capL : ℕ} {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (hQC : Fig8BaseQCCaps S_HW0 qc)
    (hQL : SessSharpQL (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) W I S_HW0 (fun _ => 1100) qc)
    {R} (hB : GRedBounded R (fun _ => 1) (fun _ => 0) q (2 + 2 * q) (ratchetCostBudget q (qep + 1)))
    (hMain : SingleCWSpec C K Dh encPt encT decT lam W I (dynFig8SingleRed R) M)
    (hM : M ≤ 10 ^ 12) (hL : 3 * 5701 + M / 434 ≤ capL) (hB' : 1206 + 434 * (3 * 5701) + M +
      140509184 ≤ capB) :
    Red1StaticCap capB capL (compileDynOuterDFRed C K Dh encPt encT decT lam I w S_HW0 n q qc
      (dynFig8SingleRed R)) :=
  compileDynOuterDFRed_cw_tight (M := M) (litCap := 140509184) (capB := capB) (capL := capL)
    hWin hℓ hW hPt I qc (fun _ => 1100) (fun _ => by decide) _ hMain.1 hQC hQL hMain.2
    (dynFig8SingleRed_litW_le_141M (K := K) (decT := decT) (W := W) (I :=
      I) le_rfl hWin hW hB) hM hL hB'

include hWin hℓ hW hPt in
private theorem closeOuterDFFsMulti {Lcap WopCap capB capL : ℕ} {R}
    (hMain : FsMultiSpec C K Dh encPt encT decT lam R Lcap WopCap)
    (hLit : let RL := (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt) (fig8ToSessOps K decT R))
      compLitW RL.init + compLitW RL.handle + compLitW RL.finish ≤ 140509184)
    (hLN : Lcap ≤ 10 ^ 10) (hCapL : 3 * 5701 + Lcap ≤ capL) (hCapB : 1206 + 434 * (3 * 5701 +
      Lcap) + (140509184 + WopCap) ≤ capB) :
    Red1StaticCap capB capL
      (compileDynOuterDFRed C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w S_HW0 n q
        (fsQC C K Dh encPt encT decT lam w S_HW0 n q) R) :=
  compileDynOuterDFRed_tight (Lcap := Lcap) (WopCap := WopCap) (litCap := 140509184) (capB :=
    capB) (capL := capL)
    hWin hℓ hW hPt (fsaeadHeaderIface ℓ Pt) _ (fun _ => 1100) (fun _ => by decide) _ hMain.2.2
    (fsQC_caps_tight (qep := qep) hWin hℓ hW hPt)
    (fsSessQueryCode_opCap_clamp_queryLBy_sharp S_HW0 (sessOpAnsCap ℓ)
      (fsAnsCap ℓ q n)) hMain.1 hMain.2.1 hLit hLN hCapL hCapB

local macro "odf_single_close" M:num "," I:term "," qc:term "," hQC:term "," hQL:term "," hB:term ","
    rawOf:term "," Pcl:term : tactic =>
  `(tactic| (
    refine closeOuterDFSingle (M := $M) hWin hℓ hW hPt C K Dh encPt encT decT lam $I $qc $hQC $hQL
      $hB ?_
      (by norm_num) (by norm_num) (by norm_num)
    refine clampedSingleCW (qep := qep) (q := q) (M := $M) hℓ C K Dh encPt encT decT lam $I (rawOf :=
      $rawOf) $Pcl ?_ ?_ ?_ ?_ (by norm_num)
    · intro hqep; rw [v1SessionRedsHaltedClamped_eq,
      clampSessionCostedReductionFamily_of_le ℓ _ C K defaultIdKey defaultIdKey Dh encPt encT decT
      lam hqep, v1SessionRedsHaltedRaw_eq]; rfl
    · intro hqep hcl; rw [v1SessionRedsHaltedClamped_eq,
      clampSessionCostedReductionFamily_of_gt ℓ _ C K defaultIdKey defaultIdKey Dh encPt encT decT
      lam (Nat.lt_of_not_ge hqep), v1SessionRedsHaltedRaw_eq]
      dsimp only [clampSessionCostedReductions, clampDFRed]; rw [ite_true_eq hcl]; rfl
    · intro hqep hcl; rw [v1SessionRedsHaltedClamped_eq,
      clampSessionCostedReductionFamily_of_gt ℓ _ C K defaultIdKey defaultIdKey Dh encPt encT decT
      lam (Nat.lt_of_not_ge hqep), v1SessionRedsHaltedRaw_eq]
      dsimp only [clampSessionCostedReductions, clampDFRed]; rw [ite_false_eq hcl]))

local macro "odf_prog_cw" opsThm:ident "," cwThm:ident "," bnd:term : tactic =>
  `(tactic| (
    exact ⟨redOps_dynFig8SingleRed_smallHmac ($opsThm S_ID _ _),
      ($cwThm (K := K) (decT := decT) hℓ S_ID _ _).trans
        ((Nat.add_le_add_right $bnd 3100000).trans (by norm_num))⟩))

local macro "odf_fs_sharp" st:term "," la:term "," idx:term "," qR:term "," bnd:term : tactic =>
  `(tactic| (
    have hS := elimDynRed_compileFsMultiDFAtomicExt_sharp_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K)
      (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      hℓ $st $la $idx $qR (min (2 * q) (q + 2)) ((q + 1) * (maxForwardJumps + 1)) _ $bnd
    exact ⟨hS.1.trans (by norm_num), hS.2.1.trans (by norm_num), hS.2.2⟩))

local macro "odf_fs_branch" hRaw:ident "," cond:term : tactic =>
  `(tactic| (
    by_cases hqep : qep ≤ q + 4
    · rw [ite_true_eq hqep]; exact $hRaw (qep + 1)
    · rw [ite_false_eq hqep]; by_cases hcl : $cond
      · rw [ite_true_eq hcl]; exact $hRaw (q + 4 + 1)
      · rw [ite_false_eq hcl]
        have h := elimDynRed_liftStaticRed_dummyFig8SmDFRed_tight_le (ℓ := ℓ) (Pt := Pt) (C := C)
          (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        exact ⟨h.1.trans (by norm_num), h.2.1.le.trans (Nat.zero_le _), h.2.2⟩))

include hWin hℓ hW hPt in
/-- **1. `challSimDF` sharpest static cap** (`51,928,108` bits, `118,903` instrs ≪ `XS`). -/
theorem dynOuterDFCompiled_challSimDF_sharp (hw0 : 0 < w)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt) := atomicSpqrStateSplitTbl ℓ Pt w) :
    Red1StaticCap 51928108 118903
      (dynOuterDFCompiled ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q extraTbl).challSimDF := by
  have hq75 := q_add_three_lt_pow75 hWin hW
  have hbits : ∀ k ≤ q + 5, bits k ≤ 200 := fun k hk => bits_le_200_of_lt_pow76 (by omega)
  have hRaw : ∀ qep', qep' ≤ q + 5 →
      Red1StaticCap 51928108 118903
        (compileDynOuterDFRed C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w S_HW0 n q
          (dfSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam) w S_HW0 (sessOpAnsCap ℓ)
              (fig8DFAnsCap ℓ q n) fig8CapNat)
          (dynFig8SingleRed (challSimDF'PaperAtomicProg (Pt :=
            Pt) Dh encPt C ℓ encT S_ID lam qep' q))) := fun qep' hqep' => by
    dsimp only [challSimDF'PaperAtomicProg]
    have hM := dynFig8SingleRed_compileSmDFAtomic_tight (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hℓ S_ID
      (CryptoGames.SM.challSimDF'PaperProg q (2 + 1) qep')
    exact compileDynOuterDFRed_tight (Lcap := 101800) (WopCap := 215000) (litCap := 108000)
      (capB := 51928108) (capL := 118903)
      hWin hℓ hW hPt (fig8SmIfaceDF ℓ Pt) _ dfChalTagLen (fun g => by cases g <;> decide) _
      (redOps_dynFig8SingleRed_smallHmac (redOps_compileSmDFAtomic_smallHmac S_ID _))
      (dfQC_caps_tight (qep := qep) hWin hℓ hW hPt)
      (dfSessQueryCode_opCap_clamp_queryLBy_sharp S_HW0 (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n))
      ((hM.1.trans (Nat.add_le_add_right
        (challSimDF'PaperProg_tight q qep' (hbits q (by omega)) (hbits qep' hqep')).1
        4800)).trans (by norm_num))
      ((hM.2.1.trans (Nat.add_le_add_right
        (challSimDF'PaperProg_tight q qep' (hbits q (by omega)) (hbits qep' hqep')).2.1
        15000)).trans (by norm_num))
      ((hM.2.2.trans (Nat.mul_le_mul_left 3
        (challSimDF'PaperProg_tight q qep' (hbits q (by omega)) (hbits qep' hqep')).2.2)).trans
        (by norm_num))
      (by norm_num) (by norm_num) (by norm_num)
  dsimp only [dynOuterDFCompiled, dynChallSimDF]; rw [v1SessionRedsHaltedClamped_eq]
  by_cases hqep : qep ≤ q + 4
  · rw [clampSessionCostedReductionFamily_of_le ℓ _ C K defaultIdKey defaultIdKey Dh encPt encT
      decT lam hqep, v1SessionRedsHaltedRaw_eq]; exact hRaw (qep + 1) (by omega)
  · rw [clampSessionCostedReductionFamily_of_gt ℓ _ C K defaultIdKey defaultIdKey Dh encPt encT
      decT lam (Nat.lt_of_not_ge hqep), v1SessionRedsHaltedRaw_eq]
    exact hRaw ((q + 4) + 1) (by omega)

include hWin hℓ hW hPt in
/-- **2. `B_cka tL t` sharpest static cap** (`736,287,684` bits, `1,210,881` instrs ≪ `M1`). -/
theorem dynOuterDFCompiled_B_cka_sharp (hw0 : 0 < w) (tL : Option ℕ) (t : ℕ) (ht : t < qep + 3)
    (htL : (2 ≤ t ∧ tL = some (t - 2)) ∨ (3 ≤ t ∧ tL = some (t - 3)))
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt) := atomicSpqrStateSplitTbl ℓ Pt w) :
    Red1StaticCap 736287684 1210881
      ((dynOuterDFCompiled ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q extraTbl).B_cka tL t) := by
  have hB : GRedBounded ((S_CLAMP).B_cka tL t) (fun _ => 1) (fun _ => 0) q (2 + 2 * q)
    (ratchetCostBudget q (qep + 1)) := by
    rcases htL with ⟨h2, rfl⟩ | ⟨h3, rfl⟩
    · exact ((S_CLAMPB).2.2.2.2.2.2.2.2.1 t (Finset.mem_Ico.mpr ⟨h2, by omega⟩)).1
    · exact ((S_CLAMPB).2.2.2.2.2.2.2.2.2.1 t (Finset.mem_Ico.mpr ⟨h3, by omega⟩)).1
  odf_single_close 518100000, ckaTargetIface ℓ Pt, _, ckaOpCapQC_caps_tight hWin hℓ hPt,
    ckaSessQueryCode_opCap_clamp_queryLBy_sharp S_HW0 (sessOpAnsCap ℓ), hB,
    (fun qep' => redCKAAuthDFCasePaperAtomicProg (Pt := Pt) Dh encPt C ℓ encT S_ID lam qep' q tL t),
    (t < (q + 4 + 1) + 2)
  intro qep'; dsimp only [redCKAAuthDFCasePaperAtomicProg]
  by_cases h1 : 2 ≤ t ∧ tL = some (t - 2)
  · rw [ite_true_eq h1]; odf_prog_cw redOps_compileCkaDFAtomic_smallHmac,
    dynFig8SingleRed_compileCkaDFAtomic_cw_le,
      redCKAAuthDFShiftedPaperGenProg_cw_le (q + 1) ((q + 1) * (maxForwardJumps +
        1)) 0 qep' maxForwardJumps (t - 1) 0 t
  · rw [ite_false_eq h1]; by_cases h2 : 3 ≤ t ∧ tL = some (t - 3)
    · rw [ite_true_eq h2]; odf_prog_cw redOps_compileCkaDFAtomic_smallHmac,
      dynFig8SingleRed_compileCkaDFAtomic_cw_le,
        redCKAAuthDFShiftedPaperGenProg_cw_le (q + 1) ((q + 1) * (maxForwardJumps +
          1)) 1 qep' maxForwardJumps (t - 2) t t
    · rw [ite_false_eq h2]; odf_prog_cw redOps_compileCkaDFAtomic_smallHmac,
      dynFig8SingleRed_compileCkaDFAtomic_cw_le,
        redCKAAuthDFPaperProg_cw_le (q + 1) ((q + 1) * (maxForwardJumps +
          1)) 1 qep' maxForwardJumps tL t

include hWin hℓ hW hPt in
/-- **3. `B_prng tL t` sharpest static cap** (`676,287,684` bits, `1,072,632` instrs ≪ `M1`). -/
theorem dynOuterDFCompiled_B_prng_sharp (hw0 : 0 < w) (tL : Option ℕ) (t : ℕ) (ht : t < qep + 3)
    (htL : (2 ≤ t ∧ tL = some (t - 2)) ∨ (3 ≤ t ∧ tL = some (t - 3)))
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt) := atomicSpqrStateSplitTbl ℓ Pt w) :
    Red1StaticCap 676287684 1072632
      ((dynOuterDFCompiled ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q extraTbl).B_prng tL t) :=
        by
  have hB : GRedBounded ((S_CLAMP).B_prng tL t) (fun _ => 1) (fun _ => 0) q (2 + 2 * q)
    (ratchetCostBudget q (qep + 1)) := by
    rcases htL with ⟨h2, rfl⟩ | ⟨h3, rfl⟩
    · exact ((S_CLAMPB).2.2.2.2.2.2.2.2.1 t (Finset.mem_Ico.mpr ⟨h2, by omega⟩)).2.1
    · exact ((S_CLAMPB).2.2.2.2.2.2.2.2.2.1 t (Finset.mem_Ico.mpr ⟨h3, by omega⟩)).2.1
  odf_single_close 458100000, prngTargetIface ℓ Pt, prngQC C K Dh encPt encT decT lam w S_HW0,
    prngQC_caps_tight hWin hℓ hPt, prngSessQueryCode_opCap_clamp_queryLBy_sharp S_HW0
      (sessOpAnsCap ℓ), hB,
    (fun qep' => redPRNGAuthDFCasePaperAtomicProg (Pt :=
      Pt) Dh encPt C ℓ encT S_ID lam qep' q tL t),
    (t < (q + 4 + 1) + 2)
  intro qep'; dsimp only [redPRNGAuthDFCasePaperAtomicProg]
  by_cases h1 : 2 ≤ t ∧ tL = some (t - 2)
  · rw [ite_true_eq h1]; odf_prog_cw redOps_compilePrngDFAtomic_smallHmac,
    dynFig8SingleRed_compilePrngDFAtomic_cw_le,
      redPRNGAuthDFShiftedPaperGenProg_cw_le (q + 1) ((q + 1) * (maxForwardJumps +
        1)) 0 qep' maxForwardJumps (t - 1) t false
  · rw [ite_false_eq h1]; by_cases h2 : 3 ≤ t ∧ tL = some (t - 3)
    · rw [ite_true_eq h2]; odf_prog_cw redOps_compilePrngDFAtomic_smallHmac,
      dynFig8SingleRed_compilePrngDFAtomic_cw_le,
        redPRNGAuthDFShiftedPaperGenProg_cw_le (q + 1) ((q + 1) * (maxForwardJumps +
          1)) 1 qep' maxForwardJumps (t - 2) t true
    · rw [ite_false_eq h2]; odf_prog_cw redOps_compilePrngDFAtomic_smallHmac,
      dynFig8SingleRed_compilePrngDFAtomic_cw_le,
        redPRNGAuthDFPaperProg_cw_le (q + 1) ((q + 1) * (maxForwardJumps +
          1)) 1 qep' maxForwardJumps tL t

include hWin hℓ hW hPt in
/-- **4. `B_fs stage la j tL t` sharpest static cap** (`1,114,672,084` bits, `2,071,203` instrs ≪ `M2`). -/
theorem dynOuterDFCompiled_B_fs_sharp (hw0 : 0 < w) (stage la : Bool) (j : ℕ) (hj : j < q)
    (tL : Option ℕ) (t : ℕ) (ht : t < qep + 3)
    (htL : (2 ≤ t ∧ tL = some (t - 2)) ∨ (3 ≤ t ∧ tL = some (t - 3)))
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt) := atomicSpqrStateSplitTbl ℓ Pt w) :
    Red1StaticCap 1114672084 2071203
      ((dynOuterDFCompiled ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q extraTbl).B_fs stage la j
        tL t) := by
  have hB : GRedBounded ((S_CLAMP).B_fs stage la j tL t) (fun _ => 1) (fun _ => 0) q (2 * q)
    (ratchetCostBudget q (qep + 1)) := by
    rcases htL with ⟨h2, rfl⟩ | ⟨h3, rfl⟩
    · exact ((S_CLAMPB).2.2.2.2.2.2.2.2.1 t (Finset.mem_Ico.mpr ⟨h2, by omega⟩)).2.2 j hj stage la
    · exact ((S_CLAMPB).2.2.2.2.2.2.2.2.2.1 t (Finset.mem_Ico.mpr ⟨h3, by omega⟩)).2.2 j hj stage la
  rw [← dynBFsExt_inst ℓ C Dh encPt encT lam K defaultIdKey defaultIdKey decT qep q stage la j tL
    t] at hB
  have hLit := elimDynRed_fig8_litW_le_141M (K := K) (decT := decT) (W := FsG Pt ℓ) (I :=
    fsaeadHeaderIface ℓ Pt)
    le_rfl hWin hW defaultIdKey defaultIdKey hB
  have hRaw : ∀ qepR, FsMultiSpec C K Dh encPt encT decT lam
      (elimDynRed S_PLF (redFSAuthDFCasePaperMultiAtomicProgExt (Pt :=
        Pt) ℓ C Dh encPt encT lam stage la j
        (min (2 * q) (q + 2)) q qepR tL t)) 2054100 5005000 := fun qepR => by
    have hDum := dummyStage2FsMultiSpec (ℓ := ℓ) (Lcap := 2054100) (WopCap := 5005000)
      C K Dh encPt encT decT lam (by norm_num)
    dsimp only [redFSAuthDFCasePaperMultiAtomicProgExt]
    by_cases h1 : 2 ≤ t ∧ tL = some (t - 2)
    · rw [ite_true_eq h1]; by_cases hc1 : t ≤ qepR + 3 ∧ min (2 * q) (q + 2) ≤ 2 * q + 2
      · rw [ite_true_eq hc1]
        odf_fs_sharp stage, la, j, qepR,
          redFSAuthDFShiftedPaperMultiGenProg_multiFsSharp (q + 1) ((q + 1) * (maxForwardJumps + 1))
            0 qepR maxForwardJumps (t - 1) t false la
      · rw [ite_false_eq hc1]; exact hDum
    · rw [ite_false_eq h1]; by_cases h2 : 3 ≤ t ∧ tL = some (t - 3)
      · rw [ite_true_eq h2]; by_cases hc2 : t ≤ qepR + 3 ∧ min (2 * q) (q + 2) ≤ 2 * q + 2
        · rw [ite_true_eq hc2]
          odf_fs_sharp stage, la, j, qepR,
            redFSAuthDFShiftedPaperMultiGenProg_multiFsSharp (q + 1) ((q + 1) * (maxForwardJumps + 1))
              1 qepR maxForwardJumps (t - 2) t true la
        · rw [ite_false_eq hc2]; exact hDum
      · rw [ite_false_eq h2]
        by_cases hc3 : t ≤ qepR + 3 ∧ (∀ x, tL = some x → x ≤ qepR + 3) ∧ min (2 * q) (q + 2) ≤ 2 * q + 2
        · rw [ite_true_eq hc3]
          odf_fs_sharp stage, la, j, qepR,
            redFSAuthDFPaperMultiProg_multiFsSharp (q + 1) ((q + 1) * (maxForwardJumps + 1))
              1 qepR maxForwardJumps la tL t
        · rw [ite_false_eq hc3]; exact hDum
  refine closeOuterDFFsMulti (Lcap := 2054100) (WopCap :=
    5005000) hWin hℓ hW hPt C K Dh encPt encT decT lam ?_ hLit (by norm_num) (by norm_num)
    (by norm_num)
  dsimp only [dynBFs, dynBFsExt]; odf_fs_branch hRaw, (t < (q + 4 + 1) + 2)

include hWin hℓ hW hPt in
/-- **5. `B_cka_u tL par` sharpest static cap** (`581,287,684` bits, `853,738` instrs ≪ `M1`). -/
theorem dynOuterDFCompiled_B_cka_u_sharp (hw0 : 0 < w) (tL : Option ℕ) (par : Bool)
    (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 2))
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt) := atomicSpqrStateSplitTbl ℓ Pt w) :
    Red1StaticCap 581287684 853738
      ((dynOuterDFCompiled ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q extraTbl).B_cka_u tL par) :=
        by
  odf_single_close 363100000, ckaTargetIface ℓ Pt, _, ckaOpCapQC_caps_tight hWin hℓ hPt,
    ckaSessQueryCode_opCap_clamp_queryLBy_sharp S_HW0 (sessOpAnsCap ℓ),
    ((S_CLAMPB).2.2.2.2.2.2.2.2.2.2.1 tL htL par).1,
    (fun qep' => redCKAAuthDFPaperBucketAtomicProg (Pt :=
      Pt) Dh encPt C ℓ encT S_ID lam qep' q tL par),
    (tL ∈ admissibleLastLeakGuesses 4 ((q + 4 + 1) + 1))
  intro qep'; dsimp only [redCKAAuthDFPaperBucketAtomicProg]
  odf_prog_cw redOps_compileCkaDFAtomic_smallHmac, dynFig8SingleRed_compileCkaDFAtomic_cw_le,
    redCKAAuthDFPaperBucketProgGen_cw_le (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 (3 +
      1) qep' maxForwardJumps tL par

include hWin hℓ hW hPt in
/-- **6. `B_prng_u tL par t` sharpest static cap** (`691,287,684` bits, `1,107,195` instrs ≪ `M1`). -/
theorem dynOuterDFCompiled_B_prng_u_sharp (hw0 : 0 < w) (tL : Option ℕ) (par : Bool) (t : ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 2))
    (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 3))
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt) := atomicSpqrStateSplitTbl ℓ Pt w) :
    Red1StaticCap 691287684 1107195
      ((dynOuterDFCompiled ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q extraTbl).B_prng_u tL par
        t) := by
  odf_single_close 473100000, prngTargetIface ℓ Pt, prngQC C K Dh encPt encT decT lam w S_HW0,
    prngQC_caps_tight hWin hℓ hPt, prngSessQueryCode_opCap_clamp_queryLBy_sharp S_HW0
      (sessOpAnsCap ℓ),
    (((S_CLAMPB).2.2.2.2.2.2.2.2.2.2.1 tL htL par).2 t ht).1,
    (fun qep' => redPRNGAuthDFPaperBucketHybridAtomicProg (Pt :=
      Pt) Dh encPt C ℓ encT S_ID lam qep' q tL par t),
    (tL ∈ admissibleLastLeakGuesses 4 ((q + 4 + 1) + 1) ∧ t ∈ Finset.Ico (healEpoch tL) ((q + 4 +
      1) + 2))
  intro qep'; dsimp only [redPRNGAuthDFPaperBucketHybridAtomicProg, dummyPrngStage2AtomicProg]
  by_cases h1 : CryptoGames.SM.Construction.DeliverForge.isActiveBucketEpoch (3 + 1) tL par t = true
  · rw [ite_true_eq h1]; odf_prog_cw redOps_compilePrngDFAtomic_smallHmac,
    dynFig8SingleRed_compilePrngDFAtomic_cw_le,
      redPRNGAuthDFPaperBucketSplitProgGen_cw_le (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 (3 +
        1) qep' maxForwardJumps tL par false t
  · rw [ite_false_eq h1]
    by_cases h2 : (decide (healEpoch tL < t) && CryptoGames.SM.Construction.DeliverForge.isActiveBucketEpoch (3 + 1) tL par (t - 1)) = true
    · rw [ite_true_eq h2]; odf_prog_cw redOps_compilePrngDFAtomic_smallHmac,
      dynFig8SingleRed_compilePrngDFAtomic_cw_le,
        redPRNGAuthDFPaperBucketSplitProgGen_cw_le (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 (3 +
          1) qep' maxForwardJumps tL par true (t - 1)
    · rw [ite_false_eq h2]; odf_prog_cw redOps_compilePrngDFAtomic_smallHmac,
      dynFig8SingleRed_compilePrngDFAtomic_cw_le,
        dummyPrngDFShallowProg_cw_le (ℓ := ℓ) (Pt := Pt) Dh encPt C encT S_ID lam

include hWin hℓ hW hPt in
/-- **7. `B_fs_u stage la j tL par t` sharpest static cap** (`1,550,531,012` bits, `3,230,583` instrs ≪ `L`). -/
theorem dynOuterDFCompiled_B_fs_u_sharp (hw0 : 0 < w) (stage la : Bool) (j : ℕ)
    (tL : Option ℕ) (par : Bool) (t : ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 2))
    (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 3)) (hj : j < q)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt) := atomicSpqrStateSplitTbl ℓ Pt w) :
    Red1StaticCap 1550531012 3230583
      ((dynOuterDFCompiled ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q extraTbl).B_fs_u stage la
        j tL par t) := by
  have hB := (((S_CLAMPB).2.2.2.2.2.2.2.2.2.2.1 tL htL par).2 t ht).2 j hj stage la
  rw [← dynBFsUExt_inst ℓ C Dh encPt encT lam K defaultIdKey defaultIdKey decT qep q stage la j tL
    par t] at hB
  have hLit := elimDynRed_fig8_litW_le_141M (K := K) (decT := decT) (W := FsG Pt ℓ) (I :=
    fsaeadHeaderIface ℓ Pt)
    le_rfl hWin hW defaultIdKey defaultIdKey hB
  have hRaw : ∀ qepR, FsMultiSpec C K Dh encPt encT decT lam
      (elimDynRed S_PLF (bFsURawExt (Pt := Pt) ℓ C Dh encPt encT lam qepR q stage la j tL par t))
        3213480 7947600 := fun qepR => by
    have hDum := dummyStage2FsMultiSpec (ℓ := ℓ) (Lcap := 3213480) (WopCap := 7947600)
      C K Dh encPt encT decT lam (by norm_num)
    dsimp only [bFsURawExt]
    by_cases hc1 : healEpoch tL ≤ t ∧ t ≤ min qepR (q + 11) + 3 ∧ j < q
    · rw [ite_true_eq hc1]
      by_cases hc2 : (∀ x, tL = some x → x ≤ min qepR (q + 11) + 3) ∧ min (2 * q) (q + 2) ≤ 2 * q + 2
      · rw [ite_true_eq hc2]
        odf_fs_sharp stage, la, (q * (t - healEpoch tL) + j), (min qepR (q + 11)),
          redFSAuthDFPaperMultiBucketCoin_multiFsSharp (q + 1) ((q + 1) * (maxForwardJumps + 1))
            1 4 (min qepR (q + 11)) maxForwardJumps la tL par
      · rw [ite_false_eq hc2]; exact hDum
    · rw [ite_false_eq hc1]; exact hDum
  refine closeOuterDFFsMulti (Lcap := 3213480) (WopCap :=
    7947600) hWin hℓ hW hPt C K Dh encPt encT decT lam ?_ hLit (by norm_num) (by norm_num)
    (by norm_num)
  dsimp only [dynBFsU, dynBFsUExt]
  odf_fs_branch hRaw, (tL ∈ admissibleLastLeakGuesses 4 ((q + 4 + 1) + 1) ∧ t ∈ Finset.Ico
    (healEpoch tL) ((q + 4 + 1) + 2))

include hWin hℓ hW hPt in
/-- **Combined 7-field `OuterDF` static-cap bundle matching `SessRedsStaticCapsAt SessChainBudget.tight36` verbatim.** -/
theorem dynOuterDFReds_tight36 (hw0 : 0 < w)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt))
    (xSFig8 : ℕ) :
    let B := SessChainBudget.tight36
    let D := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q hop2PrgParams
      hop2PrfParams xSFig8
    Red1StaticCap B.tierXS_B B.tierXS_L D.challSimDF ∧
    (∀ (tL : Option ℕ) (t : ℕ), t < qep + 3 → ((2 ≤ t ∧ tL = some (t - 2)) ∨ (3 ≤ t ∧ tL = some
      (t - 3))) → Red1StaticCap B.tierM1_B B.tierM1_L (D.B_cka tL t)) ∧
    (∀ (tL : Option ℕ) (t : ℕ), t < qep + 3 → ((2 ≤ t ∧ tL = some (t - 2)) ∨ (3 ≤ t ∧ tL = some
      (t - 3))) → Red1StaticCap B.tierM1_B B.tierM1_L (D.B_prng tL t)) ∧
    (∀ (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ), j < q → t < qep + 3 → ((2 ≤ t ∧
      tL = some (t - 2)) ∨ (3 ≤ t ∧ tL = some (t - 3))) → Red1StaticCap B.tierM2_B B.tierM2_L
      (D.B_fs stage la j tL t)) ∧
    (∀ (tL : Option ℕ) (par : Bool), tL ∈ admissibleLastLeakGuesses 4 (qep + 2) →
      Red1StaticCap B.tierM1_B B.tierM1_L (D.B_cka_u tL par)) ∧
    (∀ (tL : Option ℕ) (par : Bool) (t : ℕ), tL ∈ admissibleLastLeakGuesses 4 (qep + 2) →
      t ∈ Finset.Ico (healEpoch tL) (qep + 3) → Red1StaticCap B.tierM1_B B.tierM1_L
      (D.B_prng_u tL par t)) ∧
    (∀ (stage la : Bool) (j : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ),
      tL ∈ admissibleLastLeakGuesses 4 (qep + 2) → t ∈ Finset.Ico (healEpoch tL) (qep + 3) → j < q →
      Red1StaticCap B.tierL_B B.tierL_L (D.B_fs_u stage la j tL par t)) :=
  ⟨(dynOuterDFCompiled_challSimDF_sharp hWin hℓ hW hPt C K Dh encPt encT decT lam hw0).mono
    (by decide) (by decide),
   fun tL t ht htL => (dynOuterDFCompiled_B_cka_sharp hWin hℓ hW hPt C K Dh encPt encT decT lam
     hw0 tL t ht htL).mono (by decide) (by decide),
   fun tL t ht htL => (dynOuterDFCompiled_B_prng_sharp hWin hℓ hW hPt C K Dh encPt encT decT lam
     hw0 tL t ht htL).mono (by decide) (by decide),
   fun stage la j tL t hj ht htL => (dynOuterDFCompiled_B_fs_sharp hWin hℓ hW hPt C K Dh encPt
     encT decT lam hw0 stage la j hj tL t ht htL).mono (by decide) (by decide),
   fun tL par htL => (dynOuterDFCompiled_B_cka_u_sharp hWin hℓ hW hPt C K Dh encPt encT decT lam
     hw0 tL par htL).mono (by decide) (by decide),
   fun tL par t htL ht => (dynOuterDFCompiled_B_prng_u_sharp hWin hℓ hW hPt C K Dh encPt encT decT
     lam hw0 tL par t htL ht).mono (by decide) (by decide),
   fun stage la j tL par t htL ht hj => (dynOuterDFCompiled_B_fs_u_sharp hWin hℓ hW hPt C K Dh
     encPt encT decT lam hw0 stage la j tL par t htL ht hj).mono (by decide) (by decide)⟩

end OuterDFClosers

/-! ## §4. Outer Simulator Tight Static Caps (`simFig8`, `simDeliverForge`) -/

section SimClosers

private def f8QW : SMTag → ℕ | .cr => 1724 | _ => 1124
private def dfQW : SMTagDF → ℕ | .cr => 1724 | .df => 1274 | _ => 1124

section SimGeneric
variable {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "S_AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "S_PLS" => pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam

omit [BitCodec Pt] [Inhabited Pt] in
private theorem elimDynRedSess_litW_le_141M {qep' : ℕ} (hle : qep' ≤ qep + 1)
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {κ : Type} {G : OracleSpec κ} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {Cd : ReductionDsl.GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (idA idB : IdentityKey) {R_ext : CostedReduction (dynExtOps S_AOps)
      (withAtomicSmp I) G Cd rIn aIn aOut out}
    {wT : (withAtomicSmp I).Tag → ℕ} {wS : (withAtomicSmp I).smp.Samp → ℕ} {qOut : ℕ}
    (hB : GRedBounded (instDynRed S_PLS idA idB R_ext) wT wS q qOut (ratchetCostBudget q qep')) :
    let RL := liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (elimDynRed S_PLS R_ext)
    compLitW RL.init + compLitW RL.handle + compLitW RL.finish ≤ 140509184 := by
  intro RL
  have hSz := gRedBounded_size_le_fig8SrcNodes (ℓ := ℓ) (n := n) hle hWin hW hB
  have hPost := sessTbl_post_litW_zero (TEmbed.primL
    (sessPrimSpec ℓ Pt) W) C K Dh encPt encT decT lam
  have hMk : ∀ {Γ} (p : ReductionDsl.AtomicPureOp) (e : Expr S_AOps Γ
    ((atomicPureOps ℓ Pt).dom p)), exprLitCap ((S_PLS).mkPure p e) = exprLitCap e := fun _ _ => rfl
  have hStep : ∀ {Γ t} (c : Comp S_AOps (withAtomicSmp I) Γ t) (hns : _),
      compLitW (dropSamplePtC (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
        (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) c) hns) ≤ compLitCap c :=
    fun c hns => le_of_eq_of_le (compLitW_dropSamplePtC _ hns)
      (compLitW_liftC_le_cap _ _ _ _ hPost c)
  have hI := hStep _ (noSamplePt_liftC W I _ (elimDynRed S_PLS R_ext).init)
  have hH := hStep _ (noSamplePt_liftC W I _ (elimDynRed S_PLS R_ext).handle)
  have hF := hStep _ (noSamplePt_liftC W I _ (elimDynRed S_PLS R_ext).finish)
  have := compLitCap_le_six_size (instDynComp S_PLS idA idB R_ext.init)
  have := compLitCap_le_six_size (instDynComp S_PLS idA idB R_ext.handle)
  have := compLitCap_le_six_size (instDynComp S_PLS idA idB R_ext.finish)
  have : 6 * fig8SrcNodes ≤ 140509184 := by decide
  dsimp only [RL, liftSessBaseRed, elimDynRed, instDynRed, CostedReduction.size,
    ReductionDsl.OpQuery.liftRed] at hI hH hF hSz ⊢
  simp only [compLitCap, exprLitCap, Expr.v0, Expr.v1, Expr.v2, Expr.v3, compLitCap_renameM,
    compLitCap_elimDynComp_eq _ hMk idA idB] at hI hH hF ⊢; omega

private theorem compileDynOuterSessRed_split_tight {capB capL M litCap : ℕ}
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)) (chalLen : I.Tag → ℕ)
    (R : CostedReduction S_AOps (withAtomicSmp I) (SessG ℓ) (e2eSessionCodec ℓ Pt)
      (dynInTy .unit) .unit .bool .bool)
    (hSmall : RedOps (fun o => sessSmallHmacOpB o = true) R)
    (hSums : let RL := liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R
      compNodes RL.init + compNodes RL.handle + compNodes RL.finish ≤ 562037024 ∧
        compLitW RL.init + compLitW RL.handle + compLitW RL.finish ≤ litCap)
    (hQC : Fig8BaseQCCaps (pos_of_ramWordWindow hWin) qc)
    (hQLBy : SessSharpQL (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT :=
      decT) (lam := lam) W I (pos_of_ramWordWindow hWin) chalLen qc)
    (hM : 434 * (liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) sessOpLenTight 75
      (sessBaseTagLenSharp chalLen) R.init +
        liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) sessOpLenTight 75
          (sessBaseTagLenSharp chalLen) R.handle +
        liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) sessOpLenTight 75
          (sessBaseTagLenSharp chalLen) R.finish) +
      (compOpW (sessOpWTight ℓ) R.init + compOpW (sessOpWTight ℓ) R.handle + compOpW
        (sessOpWTight ℓ) R.finish) ≤ M)
    (hCapL : 7248 + M / 434 ≤ capL) (hCapB : 3146838 + M + litCap ≤ capB) (hMN : M ≤ 10 ^ 12) :
    Red1StaticCap capB capL (compileDynOuterSessRed C K Dh encPt encT decT lam I w
      (pos_of_ramWordWindow hWin) n q (atomicSpqrStateSplitTbl ℓ Pt w) qc R) := by
  let hw0 := pos_of_ramWordWindow hWin
  obtain ⟨hwN, hN512, hPtN, hℓN⟩ := sessBase_qc_wordBounds hWin hℓ hPt
  obtain ⟨hFB1, hHB⟩ := outerSess_FB_HB_le (qep := qep) (q := q) hWin hℓ hW
  dsimp only [compileDynOuterSessRed, compileSessAdv, mkDynOuterSessRedParams]
  exact compileSessBaseRed_tight_core (cP := 2415) (desMax := 1200) (serMax := 1200)
    (Lcap := _) (WopCap := _) (litCap := litCap) hWin hℓ hPt I qc chalLen
    (sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w))
    (sessSpqrSplit_extOpLen C K Dh encPt encT decT lam hWin.1)
    (sessSpqrSplit_extWOp_tight (ℓ := ℓ) C K Dh encPt encT decT lam hWin.1 (by norm_num) hwN)
    R (dynSessPhaseCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerFB ℓ n) (outerSessTD n) (outerSessTS ℓ))
    (liftSessBaseRed_queriesIn_small hSmall) (hSums.1.trans (by norm_num))
    (fun cm => sessSpqr_compReq_le_nodes_of_req hWin.1 (by decide : 7 ≤ 32)
      (atomicSpqrStateSplitTbl ℓ Pt w)
      (fun o io ho ra => ((atomicSpqrStateSplitTbl_bnd (ℓ := ℓ) (Pt := Pt) hWin.1 hwN).req_le o io ho ra).trans (by omega))
      qc hQC.qR cm)
    hQC hQLBy (dynSessPhaseCodecCode_small hw0 hwN hN512 hPtN hℓN hFB1) (by omega) hHB
    (dynSessPhaseCodecCode_desLen_le (ℓ := ℓ) (Pt := Pt) hw0)
    (dynSessPhaseCodecCode_serLen_le (ℓ := ℓ) (Pt := Pt) hw0)
    (by decide) (by decide) (by dsimp only [outerDst]; omega)
    le_rfl le_rfl hSums.2 (by omega) (by omega) (by omega)

end SimGeneric

section FastAstSim

private theorem nat_nle_of_ble {a b : Nat} (h : Nat.ble a b = true) : Nat.le a b := Nat.le_of_ble_eq_true h
private theorem nat_nle_trans {a b c : Nat} (h1 : Nat.le a b) (h2 : Nat.le b c) : Nat.le a c := Nat.le_trans h1 h2
private theorem nat_nle_add {a b c d : Nat} (h1 : Nat.le a b) (h2 : Nat.le c d) : Nat.le (Nat.add a c) (Nat.add b d) := Nat.add_le_add h1 h2
private theorem nat_nle_add_right {a b : Nat} (h : Nat.le a b) (c : Nat) : Nat.le (Nat.add a c) (Nat.add b c) := Nat.add_le_add_right h c
private theorem nat_nle_zero_add (a : Nat) : Nat.le (Nat.add 0 a) a := Nat.le_of_eq (Nat.zero_add a)
private theorem nat_nle_add_zero (a : Nat) : Nat.le (Nat.add a 0) a := Nat.le_of_eq (Nat.add_zero a)

section FastAstLemmas
variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

private theorem astExprM_var_nle {sp : AstCostSpec S O I} {Γ t} (v : Var Γ t) {n} (h : Nat.le sp.cVar n) : Nat.le (astExprM sp (.var v)) n := h
private theorem astExprM_unit_nle {sp : AstCostSpec S O I} {Γ} {n} (h : Nat.le sp.cUnit n) : Nat.le (astExprM sp (.unit (O := O) (Γ := Γ))) n := h
private theorem astExprM_bool_nle {sp : AstCostSpec S O I} {Γ} (b : Bool) {n} (h : Nat.le sp.cBool n) : Nat.le (astExprM sp (.bool (O := O) (Γ := Γ) b)) n := h
private theorem astExprM_nat_nle {sp : AstCostSpec S O I} {Γ} (k : Nat) {n} (h : Nat.le (sp.cNat k) n) : Nat.le (astExprM sp (.nat (O := O) (Γ := Γ) k)) n := h
private theorem astExprM_none_nle {sp : AstCostSpec S O I} {Γ t} {n} (h : Nat.le sp.cNone n) : Nat.le (astExprM sp (.none (O := O) (Γ := Γ) (t := t))) n := h
private theorem astExprM_nil_nle {sp : AstCostSpec S O I} {Γ t} {n} (h : Nat.le sp.cNil n) : Nat.le (astExprM sp (.nil (O := O) (Γ := Γ) (t := t))) n := h
private theorem astExprM_op_nle {sp : AstCostSpec S O I} {Γ} (o : O.Op) (a : Expr O Γ (O.dom o)) {nc na n} (hc : Nat.le (sp.cOp o) nc) (ha : Nat.le (astExprM sp a) na) (hs : Nat.le (Nat.add nc na) n) : Nat.le (astExprM sp (.op o a)) n := nat_add1_le hc ha hs
private theorem astExprM_not_nle {sp : AstCostSpec S O I} {Γ} (a : Expr O Γ .bool) {nc na n} (hc : Nat.le sp.cNot nc) (ha : Nat.le (astExprM sp a) na) (hs : Nat.le (Nat.add nc na) n) : Nat.le (astExprM sp (.not a)) n := nat_add1_le hc ha hs
private theorem astExprM_fst_nle {sp : AstCostSpec S O I} {Γ t u} (a : Expr O Γ (.prod t u)) {nc na n} (hc : Nat.le sp.cFst nc) (ha : Nat.le (astExprM sp a) na) (hs : Nat.le (Nat.add nc na) n) : Nat.le (astExprM sp (.fst a)) n := nat_add1_le hc ha hs
private theorem astExprM_snd_nle {sp : AstCostSpec S O I} {Γ t u} (a : Expr O Γ (.prod t u)) {nc na n} (hc : Nat.le sp.cSnd nc) (ha : Nat.le (astExprM sp a) na) (hs : Nat.le (Nat.add nc na) n) : Nat.le (astExprM sp (.snd a)) n := nat_add1_le hc ha hs
private theorem astExprM_inl_nle {sp : AstCostSpec S O I} {Γ t u} (a : Expr O Γ t) {nc na n} (hc : Nat.le sp.cInl nc) (ha : Nat.le (astExprM sp a) na) (hs : Nat.le (Nat.add nc na) n) : Nat.le (astExprM sp (.inl (u := u) a)) n := nat_add1_le hc ha hs
private theorem astExprM_inr_nle {sp : AstCostSpec S O I} {Γ t u} (a : Expr O Γ u) {nc na n} (hc : Nat.le sp.cInr nc) (ha : Nat.le (astExprM sp a) na) (hs : Nat.le (Nat.add nc na) n) : Nat.le (astExprM sp (.inr (t := t) a)) n := nat_add1_le hc ha hs
private theorem astExprM_some_nle {sp : AstCostSpec S O I} {Γ t} (a : Expr O Γ t) {nc na n} (hc : Nat.le sp.cSome nc) (ha : Nat.le (astExprM sp a) na) (hs : Nat.le (Nat.add nc na) n) : Nat.le (astExprM sp (.some a)) n := nat_add1_le hc ha hs
private theorem astExprM_len_nle {sp : AstCostSpec S O I} {Γ t} (a : Expr O Γ (.list t)) {nc na n} (hc : Nat.le sp.cLen nc) (ha : Nat.le (astExprM sp a) na) (hs : Nat.le (Nat.add nc na) n) : Nat.le (astExprM sp (.len a)) n := nat_add1_le hc ha hs
private theorem astExprM_tconst_nle {sp : AstCostSpec S O I} {Γ t} (a : Expr O Γ t) {nc na n} (hc : Nat.le sp.cTconst nc) (ha : Nat.le (astExprM sp a) na) (hs : Nat.le (Nat.add nc na) n) : Nat.le (astExprM sp (.tconst a)) n := nat_add1_le hc ha hs
private theorem astExprM_mulK_nle {sp : AstCostSpec S O I} {Γ} (k : Nat) (a : Expr O Γ .nat) {nc na n} (hc : Nat.le (sp.cMulK k) nc) (ha : Nat.le (astExprM sp a) na) (hs : Nat.le (Nat.add nc na) n) : Nat.le (astExprM sp (.mulK k a)) n := nat_add1_le hc ha hs
private theorem astExprM_divK_nle {sp : AstCostSpec S O I} {Γ} (k : Nat) (a : Expr O Γ .nat) {nc na n} (hc : Nat.le (sp.cDivK k) nc) (ha : Nat.le (astExprM sp a) na) (hs : Nat.le (Nat.add nc na) n) : Nat.le (astExprM sp (.divK k a)) n := nat_add1_le hc ha hs
private theorem astExprM_modK_nle {sp : AstCostSpec S O I} {Γ} (k : Nat) (a : Expr O Γ .nat) {nc na n} (hc : Nat.le (sp.cModK k) nc) (ha : Nat.le (astExprM sp a) na) (hs : Nat.le (Nat.add nc na) n) : Nat.le (astExprM sp (.modK k a)) n := nat_add1_le hc ha hs
private theorem astExprM_add_nle {sp : AstCostSpec S O I} {Γ} (a b : Expr O Γ .nat) {nc na nb n} (hc : Nat.le sp.cAdd nc) (ha : Nat.le (astExprM sp a) na) (hb : Nat.le (astExprM sp b) nb) (hs : Nat.le (Nat.add (Nat.add nc na) nb) n) : Nat.le (astExprM sp (.add a b)) n := nat_add2_le hc ha hb hs
private theorem astExprM_sub_nle {sp : AstCostSpec S O I} {Γ} (a b : Expr O Γ .nat) {nc na nb n} (hc : Nat.le sp.cSub nc) (ha : Nat.le (astExprM sp a) na) (hb : Nat.le (astExprM sp b) nb) (hs : Nat.le (Nat.add (Nat.add nc na) nb) n) : Nat.le (astExprM sp (.sub a b)) n := nat_add2_le hc ha hb hs
private theorem astExprM_lt_nle {sp : AstCostSpec S O I} {Γ} (a b : Expr O Γ .nat) {nc na nb n} (hc : Nat.le sp.cLt nc) (ha : Nat.le (astExprM sp a) na) (hb : Nat.le (astExprM sp b) nb) (hs : Nat.le (Nat.add (Nat.add nc na) nb) n) : Nat.le (astExprM sp (.lt a b)) n := nat_add2_le hc ha hb hs
private theorem astExprM_eqN_nle {sp : AstCostSpec S O I} {Γ} (a b : Expr O Γ .nat) {nc na nb n} (hc : Nat.le sp.cEqN nc) (ha : Nat.le (astExprM sp a) na) (hb : Nat.le (astExprM sp b) nb) (hs : Nat.le (Nat.add (Nat.add nc na) nb) n) : Nat.le (astExprM sp (.eqN a b)) n := nat_add2_le hc ha hb hs
private theorem astExprM_and_nle {sp : AstCostSpec S O I} {Γ} (a b : Expr O Γ .bool) {nc na nb n} (hc : Nat.le sp.cAnd nc) (ha : Nat.le (astExprM sp a) na) (hb : Nat.le (astExprM sp b) nb) (hs : Nat.le (Nat.add (Nat.add nc na) nb) n) : Nat.le (astExprM sp (.and a b)) n := nat_add2_le hc ha hb hs
private theorem astExprM_pair_nle {sp : AstCostSpec S O I} {Γ t u} (a : Expr O Γ t) (b : Expr O Γ u) {nc na nb n} (hc : Nat.le sp.cPair nc) (ha : Nat.le (astExprM sp a) na) (hb : Nat.le (astExprM sp b) nb) (hs : Nat.le (Nat.add (Nat.add nc na) nb) n) : Nat.le (astExprM sp (.pair a b)) n := nat_add2_le hc ha hb hs
private theorem astExprM_cons_nle {sp : AstCostSpec S O I} {Γ t} (a : Expr O Γ t) (b : Expr O Γ (.list t)) {nc na nb n} (hc : Nat.le sp.cCons nc) (ha : Nat.le (astExprM sp a) na) (hb : Nat.le (astExprM sp b) nb) (hs : Nat.le (Nat.add (Nat.add nc na) nb) n) : Nat.le (astExprM sp (.cons a b)) n := nat_add2_le hc ha hb hs
private theorem astExprM_take_nle {sp : AstCostSpec S O I} {Γ t} (a : Expr O Γ .nat) (b : Expr O Γ (.list t)) {nc na nb n} (hc : Nat.le sp.cTake nc) (ha : Nat.le (astExprM sp a) na) (hb : Nat.le (astExprM sp b) nb) (hs : Nat.le (Nat.add (Nat.add nc na) nb) n) : Nat.le (astExprM sp (.take a b)) n := nat_add2_le hc ha hb hs
private theorem astExprM_tget_nle {sp : AstCostSpec S O I} {Γ t} (a : Expr O Γ (.tbl t)) (b : Expr O Γ .nat) {nc na nb n} (hc : Nat.le sp.cTget nc) (ha : Nat.le (astExprM sp a) na) (hb : Nat.le (astExprM sp b) nb) (hs : Nat.le (Nat.add (Nat.add nc na) nb) n) : Nat.le (astExprM sp (.tget a b)) n := nat_add2_le hc ha hb hs
private theorem astExprM_letE_nle {sp : AstCostSpec S O I} {Γ t u} (a : Expr O Γ t) (b : Expr O (t :: Γ) u) {nc na nb n} (hc : Nat.le sp.cLetE nc) (ha : Nat.le (astExprM sp a) na) (hb : Nat.le (astExprM sp b) nb) (hs : Nat.le (Nat.add (Nat.add nc na) nb) n) : Nat.le (astExprM sp (.letE a b)) n := nat_add2_le hc ha hb hs
private theorem astExprM_appendL_nle {sp : AstCostSpec S O I} {Γ t} (k : Nat) (a b : Expr O Γ (.list t)) {nc na nb n} (hc : Nat.le (sp.cAppendL k) nc) (ha : Nat.le (astExprM sp a) na) (hb : Nat.le (astExprM sp b) nb) (hs : Nat.le (Nat.add (Nat.add nc na) nb) n) : Nat.le (astExprM sp (.appendL k a b)) n := nat_add2_le hc ha hb hs
private theorem astExprM_findB_nle {sp : AstCostSpec S O I} {Γ t} (k : Nat) (a : Expr O Γ (.list t)) (b : Expr O (t :: Γ) .bool) {nc na nb n} (hc : Nat.le (sp.cFindB k) nc) (ha : Nat.le (astExprM sp a) na) (hb : Nat.le (astExprM sp b) nb) (hs : Nat.le (Nat.add (Nat.add nc na) nb) n) : Nat.le (astExprM sp (.findB k a b)) n := nat_add2_le hc ha hb hs
private theorem astExprM_anyB_nle {sp : AstCostSpec S O I} {Γ t} (k : Nat) (a : Expr O Γ (.list t)) (b : Expr O (t :: Γ) .bool) {nc na nb n} (hc : Nat.le (sp.cAnyB k) nc) (ha : Nat.le (astExprM sp a) na) (hb : Nat.le (astExprM sp b) nb) (hs : Nat.le (Nat.add (Nat.add nc na) nb) n) : Nat.le (astExprM sp (.anyB k a b)) n := nat_add2_le hc ha hb hs
private theorem astExprM_mapB_nle {sp : AstCostSpec S O I} {Γ t u} (k : Nat) (a : Expr O Γ (.list t)) (b : Expr O (t :: Γ) u) {nc na nb n} (hc : Nat.le (sp.cMapB k) nc) (ha : Nat.le (astExprM sp a) na) (hb : Nat.le (astExprM sp b) nb) (hs : Nat.le (Nat.add (Nat.add nc na) nb) n) : Nat.le (astExprM sp (.mapB k a b)) n := nat_add2_le hc ha hb hs
private theorem astExprM_ite_nle {sp : AstCostSpec S O I} {Γ t} (a : Expr O Γ .bool) (b c : Expr O Γ t) {nc na nb nd n} (hc : Nat.le sp.cIte nc) (ha : Nat.le (astExprM sp a) na) (hb : Nat.le (astExprM sp b) nb) (hd : Nat.le (astExprM sp c) nd) (hs : Nat.le (Nat.add (Nat.add (Nat.add nc na) nb) nd) n) : Nat.le (astExprM sp (.ite a b c)) n := nat_add3_le hc ha hb hd hs
private theorem astExprM_caseOpt_nle {sp : AstCostSpec S O I} {Γ t u} (a : Expr O Γ (.opt t)) (b : Expr O Γ u) (c : Expr O (t :: Γ) u) {nc na nb nd n} (hc : Nat.le sp.cCaseOpt nc) (ha : Nat.le (astExprM sp a) na) (hb : Nat.le (astExprM sp b) nb) (hd : Nat.le (astExprM sp c) nd) (hs : Nat.le (Nat.add (Nat.add (Nat.add nc na) nb) nd) n) : Nat.le (astExprM sp (.caseOpt a b c)) n := nat_add3_le hc ha hb hd hs
private theorem astExprM_caseSum_nle {sp : AstCostSpec S O I} {Γ t₁ t₂ u} (a : Expr O Γ (.sum t₁ t₂)) (b : Expr O (t₁ :: Γ) u) (c : Expr O (t₂ :: Γ) u) {nc na nb nd n} (hc : Nat.le sp.cCaseSum nc) (ha : Nat.le (astExprM sp a) na) (hb : Nat.le (astExprM sp b) nb) (hd : Nat.le (astExprM sp c) nd) (hs : Nat.le (Nat.add (Nat.add (Nat.add nc na) nb) nd) n) : Nat.le (astExprM sp (.caseSum a b c)) n := nat_add3_le hc ha hb hd hs
private theorem astExprM_tset_nle {sp : AstCostSpec S O I} {Γ t} (a : Expr O Γ (.tbl t)) (b : Expr O Γ .nat) (c : Expr O Γ t) {nc na nb nd n} (hc : Nat.le sp.cTset nc) (ha : Nat.le (astExprM sp a) na) (hb : Nat.le (astExprM sp b) nb) (hd : Nat.le (astExprM sp c) nd) (hs : Nat.le (Nat.add (Nat.add (Nat.add nc na) nb) nd) n) : Nat.le (astExprM sp (.tset a b c)) n := nat_add3_le hc ha hb hd hs
private theorem astExprM_foldrB_nle {sp : AstCostSpec S O I} {Γ t u} (k : Nat) (a : Expr O Γ (.list t)) (b : Expr O Γ u) (c : Expr O (t :: u :: Γ) u) {nc na nb nd n} (hc : Nat.le (sp.cFoldrB k) nc) (ha : Nat.le (astExprM sp a) na) (hb : Nat.le (astExprM sp b) nb) (hd : Nat.le (astExprM sp c) nd) (hs : Nat.le (Nat.add (Nat.add (Nat.add nc na) nb) nd) n) : Nat.le (astExprM sp (.foldrB k a b c)) n := nat_add3_le hc ha hb hd hs

private theorem astCompM_ret_nle {sp : AstCostSpec S O I} {Γ t} (e : Expr O Γ t) {nc ne n} (hc : Nat.le sp.cRet nc) (he : Nat.le (astExprM sp e) ne) (hs : Nat.le (Nat.add nc ne) n) : Nat.le (astCompM sp (.ret e)) n := nat_add1_le hc he hs
private theorem astCompM_sample_nle {sp : AstCostSpec S O I} {Γ} (s : I.smp.Samp) (e : Expr O Γ (I.smp.sDom s)) {nc ne n} (hc : Nat.le (sp.cSample s) nc) (he : Nat.le (astExprM sp e) ne) (hs : Nat.le (Nat.add nc ne) n) : Nat.le (astCompM sp (.sample s e)) n := nat_add1_le hc he hs
private theorem astCompM_query_nle {sp : AstCostSpec S O I} {Γ} (g : I.Tag) (e : Expr O Γ (I.dom g)) {nc ne n} (hc : Nat.le (sp.cQuery g) nc) (he : Nat.le (astExprM sp e) ne) (hs : Nat.le (Nat.add nc ne) n) : Nat.le (astCompM sp (.query g e)) n := nat_add1_le hc he hs
private theorem astCompM_bind_nle {sp : AstCostSpec S O I} {Γ t u} (c : Comp O I Γ t) (k : Comp O I (t :: Γ) u) {nc n1 n2 n} (hc : Nat.le sp.cBind nc) (h1 : Nat.le (astCompM sp c) n1) (h2 : Nat.le (astCompM sp k) n2) (hs : Nat.le (Nat.add (Nat.add nc n1) n2) n) : Nat.le (astCompM sp (.bind c k)) n := nat_add2_le hc h1 h2 hs
private theorem astCompM_ite_nle {sp : AstCostSpec S O I} {Γ t} (e : Expr O Γ .bool) (c1 c2 : Comp O I Γ t) {nc ne n1 n2 n} (hc : Nat.le sp.cCIte nc) (he : Nat.le (astExprM sp e) ne) (h1 : Nat.le (astCompM sp c1) n1) (h2 : Nat.le (astCompM sp c2) n2) (hs : Nat.le (Nat.add (Nat.add (Nat.add nc ne) n1) n2) n) : Nat.le (astCompM sp (.ite e c1 c2)) n := nat_add3_le hc he h1 h2 hs
private theorem astCompM_caseOpt_nle {sp : AstCostSpec S O I} {Γ t u} (e : Expr O Γ (.opt t)) (c1 : Comp O I Γ u) (c2 : Comp O I (t :: Γ) u) {nc ne n1 n2 n} (hc : Nat.le sp.cCCaseOpt nc) (he : Nat.le (astExprM sp e) ne) (h1 : Nat.le (astCompM sp c1) n1) (h2 : Nat.le (astCompM sp c2) n2) (hs : Nat.le (Nat.add (Nat.add (Nat.add nc ne) n1) n2) n) : Nat.le (astCompM sp (.caseOpt e c1 c2)) n := nat_add3_le hc he h1 h2 hs
private theorem astCompM_caseSum_nle {sp : AstCostSpec S O I} {Γ t₁ t₂ u} (e : Expr O Γ (.sum t₁ t₂)) (c1 : Comp O I (t₁ :: Γ) u) (c2 : Comp O I (t₂ :: Γ) u) {nc ne n1 n2 n} (hc : Nat.le sp.cCCaseSum nc) (he : Nat.le (astExprM sp e) ne) (h1 : Nat.le (astCompM sp c1) n1) (h2 : Nat.le (astCompM sp c2) n2) (hs : Nat.le (Nat.add (Nat.add (Nat.add nc ne) n1) n2) n) : Nat.le (astCompM sp (.caseSum e c1 c2)) n := nat_add3_le hc he h1 h2 hs
private theorem astCompM_iter_nle {sp : AstCostSpec S O I} {Γ t} (k : Nat) (e : Expr O Γ t) (b : Comp O I (t :: Γ) t) {nc ne nb n} (hc : Nat.le (sp.cIter k) nc) (he : Nat.le (astExprM sp e) ne) (hb : Nat.le (astCompM sp b) nb) (hs : Nat.le (Nat.add (Nat.add nc ne) nb) n) : Nat.le (astCompM sp (.iter k e b)) n := nat_add2_le hc he hb hs
private theorem astCompM_findM_nle {sp : AstCostSpec S O I} {Γ t} (k : Nat) (e : Expr O Γ (.list t)) (b : Comp O I (t :: Γ) .bool) {nc ne nb n} (hc : Nat.le (sp.cFindM k) nc) (he : Nat.le (astExprM sp e) ne) (hb : Nat.le (astCompM sp b) nb) (hs : Nat.le (Nat.add (Nat.add nc ne) nb) n) : Nat.le (astCompM sp (.findM k e b)) n := nat_add2_le hc he hb hs
private theorem astCompM_anyM_nle {sp : AstCostSpec S O I} {Γ t} (k : Nat) (e : Expr O Γ (.list t)) (b : Comp O I (t :: Γ) .bool) {nc ne nb n} (hc : Nat.le (sp.cAnyM k) nc) (he : Nat.le (astExprM sp e) ne) (hb : Nat.le (astCompM sp b) nb) (hs : Nat.le (Nat.add (Nat.add nc ne) nb) n) : Nat.le (astCompM sp (.anyM k e b)) n := nat_add2_le hc he hb hs
private theorem astCompM_mapM_nle {sp : AstCostSpec S O I} {Γ t u} (k : Nat) (e : Expr O Γ (.list t)) (b : Comp O I (t :: Γ) u) {nc ne nb n} (hc : Nat.le (sp.cMapM k) nc) (he : Nat.le (astExprM sp e) ne) (hb : Nat.le (astCompM sp b) nb) (hs : Nat.le (Nat.add (Nat.add nc ne) nb) n) : Nat.le (astCompM sp (.mapM k e b)) n := nat_add2_le hc he hb hs
private theorem astCompM_consumeFirstM_nle {sp : AstCostSpec S O I} {Γ t} (k : Nat) (l : Expr O Γ (.list t)) (p : Comp O I (t :: Γ) .bool) (mk : Expr O (t :: Γ) t) {nc nl np nm n} (hc : Nat.le (sp.cConsumeFirstM k) nc) (hl : Nat.le (astExprM sp l) nl) (hp : Nat.le (astCompM sp p) np) (hm : Nat.le (astExprM sp mk) nm) (hs : Nat.le (Nat.add (Nat.add (Nat.add nc nl) np) nm) n) : Nat.le (astCompM sp (.consumeFirstM k l p mk)) n := nat_add3_le hc hl hp hm hs
private theorem astCompM_foldM_nle {sp : AstCostSpec S O I} {Γ t u} (k : Nat) (l : Expr O Γ (.list t)) (z : Expr O Γ u) (f : Comp O I (t :: u :: Γ) u) {nc nl nz nf n} (hc : Nat.le (sp.cFoldM k) nc) (hl : Nat.le (astExprM sp l) nl) (hz : Nat.le (astExprM sp z) nz) (hf : Nat.le (astCompM sp f) nf) (hs : Nat.le (Nat.add (Nat.add (Nat.add nc nl) nz) nf) n) : Nat.le (astCompM sp (.foldM k l z f)) n := nat_add3_le hc hl hz hf hs

end FastAstLemmas

private def flatCWeightSpec {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    (cOpFlat : O.Op → Nat) (cSFlat : I.smp.Samp → Nat) (cQFlat : I.Tag → Nat) : AstCostSpec S O I where
  cVar := 2604; cUnit := 1736; cBool := 1736; cNat := fun _ => 1736; cNone := 1736; cNil := 4774
  cOp := cOpFlat
  cNot := 8680; cFst := 9114; cSnd := 9114; cInl := 12152; cInr := 12152; cSome := 12152
  cLen := 7378; cTconst := 10850; cMulK := fun _ => 8680; cDivK := fun _ => 8680; cModK := fun _ => 8680
  cAdd := 14756; cSub := 14756; cLt := 15190; cEqN := 16926; cAnd := 14756
  cPair := 18228; cCons := 22568; cTake := 18662; cTget := 21700; cLetE := 2604
  cAppendL := fun _ => 26474; cFindB := fun _ => 25606; cAnyB := fun _ => 25606; cMapB := fun _ => 27776
  cIte := 7812; cCaseOpt := 14322; cCaseSum := 22134; cTset := 38192; cFoldrB := fun _ => 78554
  cRet := 0; cBind := 2604; cCIte := 7812; cCCaseOpt := 14322; cCCaseSum := 22134
  cSample := cSFlat; cQuery := cQFlat
  cIter := fun _ => 17360; cFindM := fun _ => 25606; cAnyM := fun _ => 25606; cMapM := fun _ => 27776
  cConsumeFirstM := fun _ => 176204; cFoldM := fun _ => 30814

private theorem cWeightSpec_eq_flat {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    (opM opW : O.Op → Nat) (sW : I.smp.Samp → Nat) (qW : I.Tag → Nat)
    (cOpFlat : O.Op → Nat) (cSFlat : I.smp.Samp → Nat) (cQFlat : I.Tag → Nat)
    (hOp : ∀ o, 434 * opM o + opW o = cOpFlat o)
    (hS : ∀ s, 434 * sW s = cSFlat s) (hQ : ∀ g, 434 * qW g = cQFlat g) :
    cWeightSpec I opM opW sW qW = flatCWeightSpec I cOpFlat cSFlat cQFlat := by
  have h1 : (fun o => 434 * opM o + opW o) = cOpFlat := funext hOp
  have h2 : (fun s => 434 * sW s + 0) = cSFlat := funext fun s => by rw [Nat.add_zero, hS]
  have h3 : (fun g => 434 * qW g + 0) = cQFlat := funext fun g => by rw [Nat.add_zero, hQ]
  unfold cWeightSpec addSpec scaleSpec zipSpec macroLenSpec opWSpec flatCWeightSpec
  dsimp only []; rw [h1, h2, h3]

private def sharpPureOpCWBy (f : ReductionDsl.AtomicPureOp → Nat) : ReductionDsl.AtomicPureOp → Nat
  | .bytesLit w _ => if w.val == 66 then 172132 else 52926
  | .pbytesLit _ _ => 52926
  | .pu32Lit _ | .u8Lit _ | .u32Lit _ | .u64Lit _ | .bv128Lit _ | .bv256Lit _ | .bv512Lit _ => 47544
  | p => f p

private def sharpPureOpCW : ReductionDsl.AtomicPureOp → Nat :=
  sharpPureOpCWBy (fun p => 434 * TightAdviceSharp.sharpPureOpMacroLDyn p + TightAdviceSharp.sharpPureOpWCap p)

private def sharpSymOpCW : ReductionDsl.AtomicSymOp → Nat
  | .sessionKeyPairGen => 114576 | .aes256EncBlock | .aes256DecBlock => 140616
  | .aes256CbcDec => 157976 | .aes256CbcEnc | .sessionRootCreateChain => 166656
  | .chainStep => 170996 | .signalMsgVerifyMac => 197036 | .deriveMsgKeys => 214396
  | .signalMsgEncode => 296856 | .hmacSha256Op w => if w.val < 1024 then 227416 else 474796

private def sharpGrpOpCW : ReductionDsl.AtomicGroupOp → Nat
  | .ptBase => 84196 | .ptLam => 92876 | .ptIsZero => 110236
  | .ptDh => 131936 | .ptEq => 136276 | _ => 144956

private def sharpSpqrOpCW : ReductionDsl.AtomicSpqrKemOp → Nat
  | .spqrV1InitOp => 131936 | .kem768ValidPk => 153636
  | .kem768Decaps | .kem768Encaps2 | .spqrNegotiateInit => 197036
  | .spqrChainNextKey | .kem768FromSeed | .kem768Encaps1 | .spqrBraidRecv => 257796
  | .spqrBraidSend => 288176 | .spqrChainFromVn => 713496 | .spqrChainAddEpoch => 1247316

private theorem sharpPureOpCWBy_eq (f : ReductionDsl.AtomicPureOp → Nat)
    (h1 : ∀ bs, f (.bytesLit 66 bs) = 172132)
    (h2 : ∀ (w : ℕ+) bs, w.val ≠ 66 → f (.bytesLit w bs) = 52926)
    (h3 : ∀ w bs, f (.pbytesLit w bs) = 52926)
    (h4 : ∀ k, f (.pu32Lit k) = 47544) (h5 : ∀ v, f (.u8Lit v) = 47544)
    (h6 : ∀ v, f (.u32Lit v) = 47544) (h7 : ∀ v, f (.u64Lit v) = 47544)
    (h8 : ∀ v, f (.bv128Lit v) = 47544) (h9 : ∀ v, f (.bv256Lit v) = 47544)
    (h10 : ∀ v, f (.bv512Lit v) = 47544) (p : ReductionDsl.AtomicPureOp) :
    f p = sharpPureOpCWBy f p := by
  cases p with
  | bytesLit w bs =>
    by_cases h66 : w.val = 66
    · have hw : w = 66 := Subtype.ext h66
      subst hw; exact h1 bs
    · rw [h2 w bs h66]
      have hb : (w.val == 66) = false := beq_false_of_ne h66
      dsimp only [sharpPureOpCWBy]; rw [hb]; rfl
  | pbytesLit w bs => exact h3 w bs
  | pu32Lit k => exact h4 k
  | u8Lit v => exact h5 v
  | u32Lit v => exact h6 v
  | u64Lit v => exact h7 v
  | bv128Lit v => exact h8 v
  | bv256Lit v => exact h9 v
  | bv512Lit v => exact h10 v
  | _ => rfl

private theorem sharpPureOpCW_eq (p : ReductionDsl.AtomicPureOp) :
    434 * TightAdviceSharp.sharpPureOpMacroLDyn p + TightAdviceSharp.sharpPureOpWCap p =
      sharpPureOpCW p :=
  sharpPureOpCWBy_eq
    (fun p => 434 * TightAdviceSharp.sharpPureOpMacroLDyn p + TightAdviceSharp.sharpPureOpWCap p)
    (fun bs => by
      have h1 : TightAdviceSharp.sharpPureOpMacroLDyn (.bytesLit 66 bs) = 348 := rfl
      have h2 : TightAdviceSharp.sharpPureOpWCap (.bytesLit 66 bs) = 21100 := rfl
      rw [h1, h2])
    (fun w bs h66 => by
      have h1 : TightAdviceSharp.sharpPureOpMacroLDyn (.bytesLit w bs) = 106 := by
        unfold TightAdviceSharp.sharpPureOpMacroLDyn; split
        · rename_i heq; injection heq with hw; exact absurd (congrArg Subtype.val hw) h66
        · dsimp only [TightAdviceCore.pureOpLenTight, TightAdviceCore.isCompMFTbl0Op]; rfl
      have h2 : TightAdviceSharp.sharpPureOpWCap (.bytesLit w bs) = 6922 := by
        unfold TightAdviceSharp.sharpPureOpWCap; split
        · rename_i heq; injection heq with hw; exact absurd (congrArg Subtype.val hw) h66
        · dsimp only [TightAdviceCore.pureOpWTight]
      rw [h1, h2])
    (fun _ _ => by dsimp only [TightAdviceSharp.sharpPureOpMacroLDyn, TightAdviceSharp.sharpPureOpWCap,
      TightAdviceCore.pureOpLenTight, TightAdviceCore.pureOpWTight, TightAdviceCore.isCompMFTbl0Op]; rfl)
    (fun _ => by dsimp only [TightAdviceSharp.sharpPureOpMacroLDyn, TightAdviceSharp.sharpPureOpWCap,
      TightAdviceCore.pureOpLenTight, TightAdviceCore.pureOpWTight, TightAdviceCore.isCompMFTbl0Op]; rfl)
    (fun _ => by dsimp only [TightAdviceSharp.sharpPureOpMacroLDyn, TightAdviceSharp.sharpPureOpWCap,
      TightAdviceCore.pureOpLenTight, TightAdviceCore.pureOpWTight, TightAdviceCore.isCompMFTbl0Op]; rfl)
    (fun _ => by dsimp only [TightAdviceSharp.sharpPureOpMacroLDyn, TightAdviceSharp.sharpPureOpWCap,
      TightAdviceCore.pureOpLenTight, TightAdviceCore.pureOpWTight, TightAdviceCore.isCompMFTbl0Op]; rfl)
    (fun _ => by dsimp only [TightAdviceSharp.sharpPureOpMacroLDyn, TightAdviceSharp.sharpPureOpWCap,
      TightAdviceCore.pureOpLenTight, TightAdviceCore.pureOpWTight, TightAdviceCore.isCompMFTbl0Op]; rfl)
    (fun _ => by dsimp only [TightAdviceSharp.sharpPureOpMacroLDyn, TightAdviceSharp.sharpPureOpWCap,
      TightAdviceCore.pureOpLenTight, TightAdviceCore.pureOpWTight, TightAdviceCore.isCompMFTbl0Op]; rfl)
    (fun _ => by dsimp only [TightAdviceSharp.sharpPureOpMacroLDyn, TightAdviceSharp.sharpPureOpWCap,
      TightAdviceCore.pureOpLenTight, TightAdviceCore.pureOpWTight, TightAdviceCore.isCompMFTbl0Op]; rfl)
    (fun _ => by dsimp only [TightAdviceSharp.sharpPureOpMacroLDyn, TightAdviceSharp.sharpPureOpWCap,
      TightAdviceCore.pureOpLenTight, TightAdviceCore.pureOpWTight, TightAdviceCore.isCompMFTbl0Op]; rfl)
    p

private theorem sharpSymOpCW_eq (o : ReductionDsl.AtomicSymOp) :
    434 * (TightAdviceSharp.sessSymTagLenSharp o + 24) + 0 = sharpSymOpCW o := by
  cases o with
  | hmacSha256Op w =>
    dsimp only [sharpSymOpCW, TightAdviceSharp.sessSymTagLenSharp]; split <;> rfl
  | _ => dsimp only [sharpSymOpCW, TightAdviceSharp.sessSymTagLenSharp]

private theorem sharpGrpOpCW_eq (o : ReductionDsl.AtomicGroupOp) :
    434 * (TightAdviceSharp.sessGrpTagLenSharp o + 24) + 0 = sharpGrpOpCW o := by
  cases o <;> dsimp only [sharpGrpOpCW, TightAdviceSharp.sessGrpTagLenSharp]

private theorem sharpSpqrOpCW_eq (o : ReductionDsl.AtomicSpqrKemOp) :
    434 * (TightAdviceSharp.sessSpqrTagLenSharp o + 24) + 0 = sharpSpqrOpCW o := by
  cases o <;> dsimp only [sharpSpqrOpCW, TightAdviceSharp.sessSpqrTagLenSharp]

private def f8QWFlat : SMTag → Nat | .cr => 748216 | _ => 487816
private def dfQWFlat : SMTagDF → Nat | .cr => 748216 | .df => 552916 | _ => 487816
private theorem f8QWFlat_eq (g : SMTag) : 434 * f8QW g = f8QWFlat g := by cases g <;> dsimp only [f8QW, f8QWFlat]
private theorem dfQWFlat_eq (g : SMTagDF) : 434 * dfQW g = dfQWFlat g := by cases g <;> dsimp only [dfQW, dfQWFlat]
private theorem cw_c224 : 434 * 224 + 0 = 97216 := rfl
private theorem cw_c274 : 434 * 274 + 0 = 118916 := rfl
private theorem cw_c324 : 434 * 324 + 0 = 140616 := rfl
private theorem cw_s212 : 434 * 212 = 92008 := rfl
private theorem cw_s87 : 434 * 87 = 37758 := rfl

section FastAstMeta
open Lean Meta Elab Tactic
open Compile.Auto.AstTactic (AstM MetricKind canHoist combineMax2 decKnownBool? evalNat?
  exprCtorMeta? hoistProof initAstState mkLeRefl natLit? normForOmega parseMetricApp unfoldHeadOne?
  whnfNatLit? withBranchArity withLatestCtx)

private meta def wrapHoistedLet (hoisted : Array (FVarId × Name × Lean.Expr × Lean.Expr)) (body : Lean.Expr) : Lean.Expr :=
  if hoisted.isEmpty then body
  else Id.run do
    let allFVars := hoisted.map fun (fvId, _, _, _) => mkFVar fvId
    let mut acc := body.abstract allFVars
    let n := hoisted.size
    for idx in [:n] do
      let k := n - 1 - idx; let (_, nm, prop, prf) := hoisted[k]!
      acc := Lean.Expr.letE nm prop (prf.abstractRange k allFVars) acc true
    return acc

private meta def mkNleProp (a b : Lean.Expr) : Lean.Expr := mkApp2 (mkConst ``Nat.le) a b
private meta def mkNleBle (a b : Nat) : Lean.Expr :=
  mkApp3 (mkConst ``nat_nle_of_ble) (mkRawNatLit a) (mkRawNatLit b)
    (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
private meta def mkNAdd (a b : Lean.Expr) : Lean.Expr := mkApp2 (mkConst ``Nat.add) a b

private meta def combineNAdd2 (e1 e2 : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  match natLit? e1, natLit? e2 with
  | some n1, some n2 => let s := mkRawNatLit (n1 + n2); return (s, mkLeRefl s)
  | some 0, none => return (e2, mkApp (mkConst ``nat_nle_zero_add) e2)
  | none, some 0 => return (e1, mkApp (mkConst ``nat_nle_add_zero) e1)
  | _, _ => let s := mkNAdd e1 e2; return (s, mkLeRefl s)

private meta def combineNAdd3 (c a b : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  match natLit? c, natLit? a, natLit? b with
  | some nc, some na, some nb => let s := mkRawNatLit (nc + na + nb); return (s, mkLeRefl s)
  | _, _, _ =>
      let (ab, hab) ← combineNAdd2 c a; let (res, hres) ← combineNAdd2 ab b
      return (res, mkAppN (mkConst ``nat_nle_trans) #[mkNAdd (mkNAdd c a) b, mkNAdd ab b, res,
        mkAppN (mkConst ``nat_nle_add_right) #[mkNAdd c a, ab, hab, b], hres])

private meta def combineNAdd4 (c a b d : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  match natLit? c, natLit? a, natLit? b, natLit? d with
  | some nc, some na, some nb, some nd => let s := mkRawNatLit (nc + na + nb + nd); return (s, mkLeRefl s)
  | _, _, _, _ =>
      let (cab, hcab) ← combineNAdd3 c a b; let (res, hres) ← combineNAdd2 cab d
      return (res, mkAppN (mkConst ``nat_nle_trans) #[mkNAdd (mkNAdd (mkNAdd c a) b) d, mkNAdd cab d, res,
        mkAppN (mkConst ``nat_nle_add_right) #[mkNAdd (mkNAdd c a) b, cab, hcab, d], hres])

private meta def evalSpecFieldFast (sp : Lean.Expr) (projName : Name) (extraArg? : Option Lean.Expr := none) :
    AstM (Lean.Expr × Lean.Expr) := do
  let base ← mkAppM projName #[sp]
  let cExpr := match extraArg? with | some a => mkApp base a | none => base
  if let some hit := (← get).costMemo.get? cExpr then return hit
  if let some hit := (← get).localBounds.get? cExpr then
    modify fun s => { s with costMemo := s.costMemo.insert cExpr hit }; return hit
  let mkLit (n : Nat) : AstM (Lean.Expr × Lean.Expr) := do
    let l := mkRawNatLit n
    if (projName == ``AstCostSpec.cOp || projName == ``AstCostSpec.cNat ||
        projName == ``AstCostSpec.cSample || projName == ``AstCostSpec.cQuery) && (← canHoist cExpr) then
      let fv ← hoistProof (mkNleProp cExpr l) (mkLeRefl l)
      return (l, fv)
    return (l, mkLeRefl l)
  let res ← do
    if let some n ← evalNat? cExpr then mkLit n
    else
      let w ← withTransparency .default (whnf cExpr)
      if let some n := natLit? w then mkLit n
      else if let some hit := (← get).localBounds.get? w then pure hit
      else
        try
          let (r, _) ← dsimp w (← Simp.mkContext)
          if let some n := natLit? r then mkLit n
          else if let some hit := (← get).localBounds.get? r then pure hit
          else pure (r, mkLeRefl r)
        catch _ => pure (w, mkLeRefl w)
  modify fun s => { s with costMemo := s.costMemo.insert cExpr res }
  return res

private meta def exprMCtorLem? : Name → Option Name
  | ``ReductionDsl.Expr.op => some ``astExprM_op_nle | ``ReductionDsl.Expr.not => some ``astExprM_not_nle
  | ``ReductionDsl.Expr.fst => some ``astExprM_fst_nle | ``ReductionDsl.Expr.snd => some ``astExprM_snd_nle
  | ``ReductionDsl.Expr.inl => some ``astExprM_inl_nle | ``ReductionDsl.Expr.inr => some ``astExprM_inr_nle
  | ``ReductionDsl.Expr.some => some ``astExprM_some_nle | ``ReductionDsl.Expr.len => some ``astExprM_len_nle
  | ``ReductionDsl.Expr.tconst => some ``astExprM_tconst_nle | ``ReductionDsl.Expr.mulK => some ``astExprM_mulK_nle
  | ``ReductionDsl.Expr.divK => some ``astExprM_divK_nle | ``ReductionDsl.Expr.modK => some ``astExprM_modK_nle
  | ``ReductionDsl.Expr.add => some ``astExprM_add_nle | ``ReductionDsl.Expr.sub => some ``astExprM_sub_nle
  | ``ReductionDsl.Expr.lt => some ``astExprM_lt_nle | ``ReductionDsl.Expr.eqN => some ``astExprM_eqN_nle
  | ``ReductionDsl.Expr.and => some ``astExprM_and_nle | ``ReductionDsl.Expr.pair => some ``astExprM_pair_nle
  | ``ReductionDsl.Expr.cons => some ``astExprM_cons_nle | ``ReductionDsl.Expr.take => some ``astExprM_take_nle
  | ``ReductionDsl.Expr.tget => some ``astExprM_tget_nle | ``ReductionDsl.Expr.letE => some ``astExprM_letE_nle
  | ``ReductionDsl.Expr.appendL => some ``astExprM_appendL_nle | ``ReductionDsl.Expr.findB => some ``astExprM_findB_nle
  | ``ReductionDsl.Expr.anyB => some ``astExprM_anyB_nle | ``ReductionDsl.Expr.mapB => some ``astExprM_mapB_nle
  | ``ReductionDsl.Expr.ite => some ``astExprM_ite_nle | ``ReductionDsl.Expr.caseOpt => some ``astExprM_caseOpt_nle
  | ``ReductionDsl.Expr.caseSum => some ``astExprM_caseSum_nle | ``ReductionDsl.Expr.tset => some ``astExprM_tset_nle
  | ``ReductionDsl.Expr.foldrB => some ``astExprM_foldrB_nle | _ => none

private meta def getIndElimInfo?' (nm : Name) (args : Array Lean.Expr) :
    MetaM (Option (InductiveVal × Bool × Nat × Nat × Nat × Nat)) := do
  let sfx := nm.getString!
  if sfx != "casesOn" && sfx != "rec" then return none
  let isRec := sfx == "rec"
  let some (.inductInfo indInfo) := (← getEnv).find? nm.getPrefix | return none
  let numParams := indInfo.numParams; let numMinors := indInfo.ctors.length
  if (!isRec || !indInfo.isRec) && indInfo.numIndices == 0 && numMinors ≥ 1 &&
      args.size == numParams + 1 + numMinors + 1 then
    return some (indInfo, isRec, numParams, numMinors,
      if isRec then numParams + 1 + numMinors else numParams + 1,
      if isRec then numParams + 1 else numParams + 2)
  return none

private meta def mkIndElimProof' (fn : Lean.Expr) (nm : Name) (args : Array Lean.Expr)
    (isRec : Bool) (numParams majorIdx : Nat) (motive : Lean.Expr) (prfMinors : Array Lean.Expr) : Lean.Expr :=
  let lvls := fn.constLevels!
  let lvlsProp := if lvls.isEmpty then lvls else Level.zero :: lvls.tail!
  mkAppN (mkConst nm lvlsProp) ((args[:numParams].toArray).push motive ++
    if isRec then prfMinors.push args[majorIdx]! else #[args[majorIdx]!] ++ prfMinors)

private meta def abstractFVars' (fvs : Array (FVarId × Name × Lean.Expr)) (e : Lean.Expr) : Lean.Expr :=
  fvs.reverse.foldl (init := e) fun acc (fvId, bName, bTy) => Lean.Expr.lam bName bTy (acc.abstract #[mkFVar fvId]) .default

private meta def mkDirectExpr (lvls : List Level) (lem : Name) (hdr : Array Lean.Expr) (sp : Lean.Expr) (ctorArgs natArgs prfArgs : Array Lean.Expr) : Lean.Expr :=
  mkAppN (mkConst lem lvls) (hdr[:5].toArray ++ #[sp] ++ ctorArgs[2:].toArray ++ natArgs ++ prfArgs)
private meta def mkDirectComp (lvls : List Level) (lem : Name) (hdr : Array Lean.Expr) (sp : Lean.Expr) (ctorArgs natArgs prfArgs : Array Lean.Expr) : Lean.Expr :=
  mkAppN (mkConst lem lvls) (hdr[:5].toArray ++ #[sp] ++ ctorArgs[5:].toArray ++ natArgs ++ prfArgs)

private meta partial def fastSynthMetric (lvls : List Level) (k : MetricKind) (ast : Lean.Expr) :
    AstM (Lean.Expr × Lean.Expr) := withLatestCtx do
  modify fun s => { s with visitCount := s.visitCount + 1 }
  let ast := ast.consumeMData; let key := k.memoKey ast
  if let some hit := (← get).memo.get? key then return hit
  if !(← get).localBounds.isEmpty then
    if let some hit := (← get).localBounds.get? (← k.mkAppOn ast) then return hit
  if let some headNm := ast.getAppFn.constName? then
    if let some cands := (← get).localPolyBounds.get? headNm then
      let mApp ← k.mkAppOn ast
      for (hypExpr, isEq) in cands do
        let saved ← Meta.saveState
        let matched? ← do
          let (mvars, _, body) ← forallMetaTelescopeReducing (← inferType hypExpr)
          let (lhs, rhs) := if isEq then (body.getArg! 1, body.getArg! 2) else (body.getArg! 2, body.getArg! 3)
          if ← withTransparency .reducible (isDefEq lhs mApp) then
            if ← mvars.allM (·.mvarId!.isAssigned) then
              let prf0 ← instantiateMVars (mkAppN hypExpr mvars)
              let prf ← if isEq then mkAppM ``Nat.le_of_eq #[prf0] else pure prf0
              pure (some (← instantiateMVars rhs, prf))
            else pure none
          else pure none
        if let some (rhs', prf) := matched? then
          let rFn := rhs'.getAppFn; let rArgs := rhs'.getAppArgs
          let sub? : Option (MetricKind × Lean.Expr) :=
            if rArgs.size ≥ 9 then
              let h := rArgs[0:5].toArray; let sp := rArgs[5]!; let sub := rArgs.back!
              if rFn.isConstOf ``astExprM then some (.exprM h sp, sub)
              else if rFn.isConstOf ``astCompM then some (.compM h sp, sub) else none
            else none
          if let some (kSub, astSub) := sub? then
            let (bSub, prfSub) ← fastSynthMetric rFn.constLevels! kSub astSub
            return ← withLatestCtx do return (bSub, ← mkAppM ``Nat.le_trans #[prf, prfSub])
          return (rhs', prf)
        else saved.restore
  let letParts? : Option (Lean.Expr × Lean.Expr × Lean.Expr) :=
    if ast.isLet then some (ast.letValue!.consumeMData, ast.letType!.consumeMData, ast.letBody!.instantiate1 ast.letValue!)
    else if ast.isAppOfArity ``letFun 4 then
      let val := (ast.getArg! 2).consumeMData; some (val, (ast.getArg! 0).consumeMData, (mkApp (ast.getArg! 3) val).headBeta)
    else none
  if let some (val, valTy, body) := letParts? then
    let vArgs := valTy.getAppArgs
    let valKind? : Option MetricKind ←
      if valTy.isAppOfArity ``ReductionDsl.Expr 4 then pure (if ← withTransparency .reducible (isDefEq vArgs[1]! k.header[1]!) then some k.toExprKind else none)
      else if k.isComp && valTy.isAppOfArity ``ReductionDsl.Comp 7 then
        if (← withTransparency .reducible (isDefEq vArgs[1]! k.header[1]!)) && (← withTransparency .reducible (isDefEq vArgs[4]! k.header[4]!)) then pure (some k) else pure none
      else pure none
    if let some vk := valKind? then
      if ((← get).memo.get? (vk.memoKey val)).isNone && (← canHoist val) then
        let v0 := (← get).visitCount; let (vb, vPrf) ← fastSynthMetric lvls vk val
        if (← get).visitCount - v0 ≥ 16 then
          let fv ← withLatestCtx (do hoistProof (mkNleProp (← vk.mkAppOn val) vb) vPrf)
          modify fun s => { s with memo := s.memo.insert (vk.memoKey val) (vb, fv) }
    return ← fastSynthMetric lvls k body
  let fn := ast.getAppFn; let args := ast.getAppArgs
  if fn.isConstOf ``ReductionDsl.Expr.renameM || fn.isConstOf ``ReductionDsl.Comp.renameM then
    let (rDelta, rFn, inner) := (args[args.size - 4]!, args[args.size - 3]!, args[args.size - 1]!)
    let (b, h) ← fastSynthMetric lvls k inner
    return ← withLatestCtx do
      let pfx := k.header[:5].toArray.map some; let tail := #[none, some rDelta, some rFn, none, some inner, some b, some h]
      let prf ← match k with
        | .exprM _ sp => mkAppOptM ``astExprM_renameM_le (pfx ++ #[some sp] ++ tail)
        | .compM _ sp => mkAppOptM ``astCompM_renameM_le (pfx ++ #[some sp] ++ tail)
        | _ => unreachable!
      return (b, prf)
  if fn.isConstOf ``ite && args.size == 5 then
    match ← decKnownBool? args[2]! with
    | some true => return ← fastSynthMetric lvls k args[3]! | some false => return ← fastSynthMetric lvls k args[4]! | none => pure ()
  if fn.isConstOf ``dite && args.size == 5 then
    if (← decKnownBool? args[2]!).isSome then
      if let some ast' ← unfoldDefinition? ast then
        let ast'' ← withTransparency .default (whnfCore ast')
        if ast'' != ast then return ← fastSynthMetric lvls k ast''
  if fn.isConstOf ``cond && args.size == 4 then
    let cWhnf ← withTransparency .default (whnf args[1]!)
    if cWhnf.isConstOf ``Bool.true then return ← fastSynthMetric lvls k args[2]!
    if cWhnf.isConstOf ``Bool.false then return ← fastSynthMetric lvls k args[3]!
  if fn.isConstOf ``ite || fn.isConstOf ``dite || fn.isConstOf ``cond ||
      (fn.constName?.map (fun n => n.getString! == "casesOn" || n.getString! == "rec") |>.getD false) then
    let astReduced ← withTransparency .default (whnfCore ast)
    if astReduced != ast then return ← fastSynthMetric lvls k astReduced
  let synthBranch2 (lem : Name) (tyPfx midArgs : Array Lean.Expr) (a1 a2 : Lean.Expr) (ar1 ar2 : Nat) : AstM (Lean.Expr × Lean.Expr) := do
    let (b1, h1) ← if ar1 == 0 then fastSynthMetric lvls k a1 else withBranchArity ar1 a1 (fastSynthMetric lvls k)
    let (b2, h2) ← if ar2 == 0 then fastSynthMetric lvls k a2 else withBranchArity ar2 a2 (fastSynthMetric lvls k)
    withLatestCtx do
      let astTy ← inferType ast
      let fLam ← withLocalDeclD `_x astTy fun x => do mkLambdaFVars #[x] (← k.mkAppOn x)
      let (bm, hm1, hm2) ← combineMax2 b1 b2
      return (bm, ← mkAppOptM lem ((tyPfx ++ #[astTy, fLam] ++ midArgs ++ #[a1, a2, b1, b2, bm, h1, h2, hm1, hm2]).map some))
  if fn.isConstOf ``ite && args.size == 5 then return ← synthBranch2 ``metric_ite_le #[] #[args[1]!, args[2]!] args[3]! args[4]! 0 0
  if fn.isConstOf ``dite && args.size == 5 then return ← synthBranch2 ``metric_dite_le #[] #[args[1]!, args[2]!] args[3]! args[4]! 1 1
  if fn.isConstOf ``cond && args.size == 4 then return ← synthBranch2 ``metric_cond_le #[] #[args[1]!] args[2]! args[3]! 0 0
  if fn.isConstOf ``Bool.casesOn && args.size == 4 then
    let mWhnf ← withTransparency .reducible (whnf args[1]!)
    if mWhnf.isConstOf ``Bool.false then return ← fastSynthMetric lvls k args[2]!
    if mWhnf.isConstOf ``Bool.true then return ← fastSynthMetric lvls k args[3]!
    return ← synthBranch2 ``metric_bool_casesOn_le #[] #[args[1]!] args[2]! args[3]! 0 0
  if fn.isConstOf ``Option.casesOn && args.size == 5 then
    let mWhnf ← withTransparency .reducible (whnf args[2]!)
    if mWhnf.isAppOf ``Option.none then return ← fastSynthMetric lvls k args[3]!
    if mWhnf.isAppOfArity ``Option.some 2 then return ← fastSynthMetric lvls k (mkApp args[4]! (mWhnf.getArg! 1)).headBeta
    return ← synthBranch2 ``metric_option_casesOn_le #[args[0]!] #[args[2]!] args[3]! args[4]! 0 1
  if fn.isConstOf ``Sum.casesOn && args.size == 6 then
    return ← synthBranch2 ``metric_sum_casesOn_le #[args[0]!, args[1]!] #[args[3]!] args[4]! args[5]! 1 1
  if let some nm := fn.constName? then
    if let some (indInfo, isRec, numParams, numMinors, majorIdx, minorStart) ← getIndElimInfo?' nm args then
      let major := args[majorIdx]!
      let majorWhnf ← withTransparency .reducible (whnf major)
      if majorWhnf != major then
        let ast' ← withTransparency .default (whnfCore (mkAppN fn (args.set! majorIdx majorWhnf)))
        if ast' != ast then return ← fastSynthMetric lvls k ast'
      let majorTy ← inferType major; let env ← getEnv
      let mut branchRes : Array (Nat × Lean.Expr × Lean.Expr) := #[]
      for i in [:numMinors] do
        let numFields := match env.find? indInfo.ctors[i]! with | some (.ctorInfo ci) => ci.numFields | _ => 0
        let (b, hLam) ← withBranchArity numFields args[minorStart + i]! (fastSynthMetric lvls k)
        branchRes := branchRes.push (numFields, b, hLam)
      return ← withLatestCtx do
        let mut bm := branchRes[0]!.2.1; let mut branchHles : Array Lean.Expr := #[mkLeRefl bm]
        for i in [1:branchRes.size] do
          let (bm', hm1, hm2) ← combineMax2 bm branchRes[i]!.2.1
          if bm' == bm then branchHles := branchHles.push hm2
          else branchHles := (← branchHles.mapM fun hPrev => mkAppM ``Nat.le_trans #[hPrev, hm1]).push hm2
          bm := bm'
        let motive ← withLocalDeclD `_v majorTy fun v => do mkLambdaFVars #[v] (mkNleProp (← k.mkAppOn (mkAppN fn (args.set! majorIdx v))) bm)
        let mut prfMinors : Array Lean.Expr := #[]
        for i in [:branchRes.size] do
          let (numFields, b, hLam) := branchRes[i]!
          let hle := match natLit? b, natLit? bm with | some nb, some nmVal => mkNleBle nb nmVal | _, _ => if b == bm then mkLeRefl b else branchHles[i]!
          let mut cur := hLam; let mut fvs : Array (FVarId × Name × Lean.Expr) := #[]
          for _ in [:numFields] do
            let fvId ← mkFreshFVarId; fvs := fvs.push (fvId, cur.bindingName!, cur.bindingDomain!); cur := cur.bindingBody!.instantiate1 (mkFVar fvId)
          let h' ← withLCtx (fvs.foldl (init := ← getLCtx) fun lc (id, n, t) => lc.mkLocalDecl id n t) (← getLocalInstances) (mkAppM ``Nat.le_trans #[cur, hle])
          prfMinors := prfMinors.push (abstractFVars' fvs h')
        return (bm, mkIndElimProof' fn nm args isRec numParams majorIdx motive prfMinors)
  let sp := k.specForNode; let hdr := k.header
  let evalLeaf (lem projNm : Name) (extraArg? : Option Lean.Expr := none) : AstM (Lean.Expr × Lean.Expr) := do
    let (nc, hc) ← evalSpecFieldFast sp projNm extraArg?; return (nc, mkDirectExpr lvls lem hdr sp args #[nc] #[hc])
  match fn.constName? with
  | some ``ReductionDsl.Expr.var => return ← evalLeaf ``astExprM_var_nle ``AstCostSpec.cVar
  | some ``ReductionDsl.Expr.unit => return ← evalLeaf ``astExprM_unit_nle ``AstCostSpec.cUnit
  | some ``ReductionDsl.Expr.bool => return ← evalLeaf ``astExprM_bool_nle ``AstCostSpec.cBool
  | some ``ReductionDsl.Expr.nat => return ← evalLeaf ``astExprM_nat_nle ``AstCostSpec.cNat (some args.back!)
  | some ``ReductionDsl.Expr.none => return ← evalLeaf ``astExprM_none_nle ``AstCostSpec.cNone
  | some ``ReductionDsl.Expr.nil => return ← evalLeaf ``astExprM_nil_nle ``AstCostSpec.cNil
  | some nm =>
      if let some (projNm, _, extraArg?, children) := exprCtorMeta? nm args then
        let (nc, hc) ← evalSpecFieldFast sp projNm extraArg?; let ek := k.toExprKind
        let some lem := exprMCtorLem? nm | unreachable!
        match children.size with
        | 1 => let (n1, h1) ← fastSynthMetric lvls ek children[0]!; return ← withLatestCtx do
            let (ntot, hs) ← combineNAdd2 nc n1; return (ntot, mkDirectExpr lvls lem hdr sp args #[nc, n1, ntot] #[hc, h1, hs])
        | 2 => let (n1, h1) ← fastSynthMetric lvls ek children[0]!; let (n2, h2) ← fastSynthMetric lvls ek children[1]!; return ← withLatestCtx do
            let (ntot, hs) ← combineNAdd3 nc n1 n2; return (ntot, mkDirectExpr lvls lem hdr sp args #[nc, n1, n2, ntot] #[hc, h1, h2, hs])
        | 3 => let (n1, h1) ← fastSynthMetric lvls ek children[0]!; let (n2, h2) ← fastSynthMetric lvls ek children[1]!; let (n3, h3) ← fastSynthMetric lvls ek children[2]!; return ← withLatestCtx do
            let (ntot, hs) ← combineNAdd4 nc n1 n2 n3; return (ntot, mkDirectExpr lvls lem hdr sp args #[nc, n1, n2, n3, ntot] #[hc, h1, h2, h3, hs])
        | _ => unreachable!
      let a (i : Nat) := args[args.size - i]!
      match nm with
      | ``ReductionDsl.Comp.ret | ``ReductionDsl.Comp.sample | ``ReductionDsl.Comp.query =>
          let (projNm, lemM, extra?) := match nm with
            | ``ReductionDsl.Comp.ret => (``AstCostSpec.cRet, ``astCompM_ret_nle, none)
            | ``ReductionDsl.Comp.sample => (``AstCostSpec.cSample, ``astCompM_sample_nle, some (a 2))
            | _ => (``AstCostSpec.cQuery, ``astCompM_query_nle, some (a 2))
          let (nc, hc) ← evalSpecFieldFast sp projNm extra?; let (ne, he) ← fastSynthMetric lvls k.toExprKind (a 1)
          return ← withLatestCtx do let (ntot, hs) ← combineNAdd2 nc ne; return (ntot, mkDirectComp lvls lemM hdr sp args #[nc, ne, ntot] #[hc, he, hs])
      | ``ReductionDsl.Comp.bind =>
          let (nc, hc) ← evalSpecFieldFast sp ``AstCostSpec.cBind
          let (n1, h1) ← fastSynthMetric lvls k (a 2); let (n2, h2) ← fastSynthMetric lvls k (a 1)
          return ← withLatestCtx do let (ntot, hs) ← combineNAdd3 nc n1 n2; return (ntot, mkDirectComp lvls ``astCompM_bind_nle hdr sp args #[nc, n1, n2, ntot] #[hc, h1, h2, hs])
      | ``ReductionDsl.Comp.ite | ``ReductionDsl.Comp.caseOpt | ``ReductionDsl.Comp.caseSum =>
          let (e, c1, c2) := (a 3, a 2, a 1)
          let (projNm, lemM) := match nm with
            | ``ReductionDsl.Comp.ite => (``AstCostSpec.cCIte, ``astCompM_ite_nle)
            | ``ReductionDsl.Comp.caseOpt => (``AstCostSpec.cCCaseOpt, ``astCompM_caseOpt_nle)
            | _ => (``AstCostSpec.cCCaseSum, ``astCompM_caseSum_nle)
          let (nk, hk) ← evalSpecFieldFast sp projNm; let (ne, he) ← fastSynthMetric lvls k.toExprKind e
          let (n1, h1) ← fastSynthMetric lvls k c1; let (n2, h2) ← fastSynthMetric lvls k c2
          return ← withLatestCtx do let (ntot, hs) ← combineNAdd4 nk ne n1 n2; return (ntot, mkDirectComp lvls lemM hdr sp args #[nk, ne, n1, n2, ntot] #[hk, he, h1, h2, hs])
      | ``ReductionDsl.Comp.iter | ``ReductionDsl.Comp.findM | ``ReductionDsl.Comp.anyM | ``ReductionDsl.Comp.mapM =>
          let (kArg, e, b) := (a 3, a 2, a 1)
          let (projNm, lemM) := match nm with
            | ``ReductionDsl.Comp.iter => (``AstCostSpec.cIter, ``astCompM_iter_nle)
            | ``ReductionDsl.Comp.findM => (``AstCostSpec.cFindM, ``astCompM_findM_nle)
            | ``ReductionDsl.Comp.anyM => (``AstCostSpec.cAnyM, ``astCompM_anyM_nle)
            | _ => (``AstCostSpec.cMapM, ``astCompM_mapM_nle)
          let (nk, hk) ← evalSpecFieldFast sp projNm (some kArg); let (ne, he) ← fastSynthMetric lvls k.toExprKind e
          let (nb, hb) ← fastSynthMetric lvls k b
          return ← withLatestCtx do let (ntot, hs) ← combineNAdd3 nk ne nb; return (ntot, mkDirectComp lvls lemM hdr sp args #[nk, ne, nb, ntot] #[hk, he, hb, hs])
      | ``ReductionDsl.Comp.consumeFirstM | ``ReductionDsl.Comp.foldM =>
          let isCfm := nm == ``ReductionDsl.Comp.consumeFirstM
          let (kArg, l, x2, x3) := (a 4, a 3, a 2, a 1)
          let (projNm, lemM, e2, cArg) :=
            if isCfm then (``AstCostSpec.cConsumeFirstM, ``astCompM_consumeFirstM_nle, x3, x2)
            else (``AstCostSpec.cFoldM, ``astCompM_foldM_nle, x2, x3)
          let (nk, hk) ← evalSpecFieldFast sp projNm (some kArg); let (nl, hl) ← fastSynthMetric lvls k.toExprKind l
          let (ne2, he2) ← fastSynthMetric lvls k.toExprKind e2; let (nc, hc) ← fastSynthMetric lvls k cArg
          return ← withLatestCtx do
            let (ntot, hs) ← if isCfm then combineNAdd4 nk nl nc ne2 else combineNAdd4 nk nl ne2 nc
            let nats := if isCfm then #[nk, nl, nc, ne2, ntot] else #[nk, nl, ne2, nc, ntot]
            let mid := if isCfm then #[hk, hl, hc, he2, hs] else #[hk, hl, he2, hc, hs]
            return (ntot, mkDirectComp lvls lemM hdr sp args nats mid)
      | _ => pure ()
  | none => pure ()
  if let some ast' ← unfoldHeadOne? ast then
    let v0 := (← get).visitCount; let (b, prf) ← fastSynthMetric lvls k ast'
    if (← get).visitCount - v0 ≥ 32 && (← canHoist ast) then
      let fv ← withLatestCtx (do hoistProof (mkNleProp (← k.mkAppOn ast) b) prf)
      modify fun s => { s with memo := s.memo.insert key (b, fv) }; return (b, fv)
    return (b, prf)
  let mApp ← k.mkAppOn ast; return (mApp, mkLeRefl mApp)

private meta partial def fastSynthLhs (lhs : Lean.Expr) : AstM (Lean.Expr × Lean.Expr) := withLatestCtx do
  let lhs := lhs.consumeMData
  if lhs.isAppOfArity ``HAdd.hAdd 6 then
    let (na, ha) ← fastSynthLhs (lhs.getArg! 4); let (nb, hb) ← fastSynthLhs (lhs.getArg! 5)
    return ← withLatestCtx do
      let (ntot, hs) ← combineNAdd2 na nb
      return (ntot, mkAppN (mkConst ``nat_nle_trans) #[mkNAdd (lhs.getArg! 4) (lhs.getArg! 5), mkNAdd na nb, ntot,
        mkAppN (mkConst ``nat_nle_add) #[lhs.getArg! 4, na, lhs.getArg! 5, nb, ha, hb], hs])
  if let some (mk, ast) ← parseMetricApp lhs none then return ← fastSynthMetric lhs.getAppFn.constLevels! mk ast
  if let some n ← whnfNatLit? lhs then let lit := mkRawNatLit n; return (lit, mkLeRefl lit)
  return (lhs, mkLeRefl lhs)

private meta def runFastAst : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let ty0 := (← instantiateMVars (← g.getType)).consumeMData
    let ty ← if ty0.isAppOfArity ``LE.le 4 then pure ty0 else pure (← whnfR ty0).consumeMData
    let (lhs, rhs) := (ty.getArg! 2, ty.getArg! 3)
    let ((b, prf), st) ← (fastSynthLhs lhs).run (← initAstState g)
    let closed ← withLCtx st.hoistLCtx (← getLocalInstances) do
      match (← whnfNatLit? b), (← whnfNatLit? rhs) with
      | some nb, some nr =>
          if nb ≤ nr then
            g.assign (wrapHoistedLet st.hoisted (mkAppN (mkConst ``nat_nle_trans) #[lhs, b, rhs, prf, mkNleBle nb nr]))
            return true
          throwError "fast_ast: bound {nb} > {nr}"
      | _, _ => return false
    if closed then setGoals []; return
    let bNorm ← normForOmega b
    let m ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``LE.le #[bNorm, rhs])
    g.assign (wrapHoistedLet st.hoisted (← withLCtx st.hoistLCtx (← getLocalInstances) (mkAppM ``Nat.le_trans #[prf, m])))
    setGoals [m.mvarId!]; evalTactic (← `(tactic| omega))

end FastAstMeta
end FastAstSim

local macro "fast_ast" : tactic => `(tactic| run_tac runFastAst)

section SimWeights
variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

local notation "S_AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam

private def sharpOpCWFlat : (S_AOps).Op → Nat
  | .inl (.inl (.inl (.inl p))) => sharpPureOpCW p
  | .inl (.inl (.inl (.inr (.inl _)))) => 97216
  | .inl (.inl (.inl (.inr (.inr o)))) => sharpSymOpCW o
  | .inl (.inl (.inr o)) => sharpGrpOpCW o
  | .inl (.inr (.inl _)) => 118916
  | .inl (.inr (.inr _)) => 140616
  | .inr o => sharpSpqrOpCW o

private def fig8SharpOpCWFlat : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op → Nat
  | .inl (.inl p) => sharpPureOpCW p
  | .inl (.inr (.inl _)) => 97216
  | .inl (.inr (.inr o)) => sharpSymOpCW o
  | .inr o => sharpGrpOpCW o

private def sharpSampCWFlat : (ReductionDsl.atomicSamplers ℓ Pt).Samp → Nat
  | .base .pt => 92008
  | _ => 37758

omit [SampleableType Pt] in
private theorem sharpOpCWFlat_eq (o : (S_AOps).Op) :
    434 * sharpOpMacroLDyn o + sharpOpWCap o = sharpOpCWFlat C K Dh encPt encT decT lam o := by
  rcases o with (((p | (u | o)) | o) | (u | u)) | o
  · exact sharpPureOpCW_eq p
  · exact cw_c224
  · exact sharpSymOpCW_eq o
  · exact sharpGrpOpCW_eq o
  · exact cw_c274
  · exact cw_c324
  · exact sharpSpqrOpCW_eq o

omit [DecidableEq Pt] [Zero Pt] in
private theorem sharpSampCWFlat_eq (s : (ReductionDsl.atomicSamplers ℓ Pt).Samp) :
    434 * sharpSampM s = sharpSampCWFlat (ℓ := ℓ) (Pt := Pt) s := by
  cases s with
  | base b => cases b <;> first | exact cw_s212 | exact cw_s87
  | _ => exact cw_s87

local notation "S_CW(" I ", " qw ")" =>
  flatCWeightSpec (O := S_AOps) I (sharpOpCWFlat C K Dh encPt encT decT lam)
    (sharpSampCWFlat (ℓ := ℓ) (Pt := Pt)) qw

omit [SampleableType Pt] in
private theorem astExprM_liftFig8Expr_cw {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ)
    {Γ t} (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t) :
    astExprM (flatCWeightSpec I (sharpOpCWFlat C K Dh encPt encT decT lam) sW qW)
      (Game.PromotedCostedReds.SimFig8State.liftFig8Expr (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) e) =
      astExprM (flatCWeightSpec (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) I
        (fig8SharpOpCWFlat C Dh encPt encT lam) sW qW) e := by
  induction e with
  | op o _ ih =>
    dsimp only [Game.PromotedCostedReds.SimFig8State.liftFig8Expr, astExprM]
    have ho : sharpOpCWFlat C K Dh encPt encT decT lam (.inl (.inl o)) =
        fig8SharpOpCWFlat C Dh encPt encT lam o := by rcases o with (p | (u | o)) | o <;> rfl
    exact congrArg₂ (· + ·) ho ih
  | _ => simp only [Game.PromotedCostedReds.SimFig8State.liftFig8Expr, astExprM, *]; rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem astExprM_cw_congrI {S : Sig} {O : Ops S} {ι₁ ι₂ : Type}
    {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂} {I₁ : Iface S T₁} {I₂ : Iface S T₂}
    (cOpFlat : O.Op → ℕ) (sW₁ : I₁.smp.Samp → ℕ) (qW₁ : I₁.Tag → ℕ)
    (sW₂ : I₂.smp.Samp → ℕ) (qW₂ : I₂.Tag → ℕ) {Γ t} (e : Expr O Γ t) :
    astExprM (flatCWeightSpec I₁ cOpFlat sW₁ qW₁) e =
      astExprM (flatCWeightSpec I₂ cOpFlat sW₂ qW₂) e := by
  induction e <;> (simp only [astExprM, *]; rfl)

private theorem astCompM_liftCoinToFig8C_cw {Γ t}
    (c : Comp S_AOps (ReductionDsl.coinOnlyIface ℓ Pt) Γ t) :
    astCompM S_CW(fig8SmIface ℓ Pt, f8QWFlat)
      (Game.PromotedCostedReds.SimFig8Halted.liftCoinToFig8C c) =
      astCompM S_CW(ReductionDsl.coinOnlyIface ℓ Pt, Empty.elim) c := by
  induction c with
  | query g _ => exact nomatch g
  | _ =>
    simp only [Game.PromotedCostedReds.SimFig8Halted.liftCoinToFig8C, astCompM, *]
    repeat rw [astExprM_cw_congrI (O := S_AOps) (I₁ := fig8SmIface ℓ Pt)
      (I₂ := ReductionDsl.coinOnlyIface ℓ Pt) (sharpOpCWFlat C K Dh encPt encT decT lam)
      sharpSampCWFlat f8QWFlat sharpSampCWFlat Empty.elim]
    rfl

omit [SampleableType Pt] in
private theorem initKemTrackAtomicE_v0_ast_le {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ) {Γ} :
    astExprM (flatCWeightSpec (O := S_AOps) I (sharpOpCWFlat C K Dh encPt encT decT lam) sW qW)
      (initKemTrackAtomicE (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (Γ := ReductionDsl.BV256 :: Γ) .v0) ≤
      2703000 := by fast_ast

private def liftEmptyE2ESpec {ι : Type} {T : OracleSpec ι}
    (I' : Iface (atomicSig ℓ Pt) T)
    (sp : AstCostSpec (atomicSig ℓ Pt) S_AOps I') :
    AstCostSpec (CryptoVerification.E2E.Costed.e2eSig ℓ)
      (CryptoVerification.E2E.Costed.e2eOps ℓ
        Game.PromotedCostedReds.AtomicSessionBridge.zeroPqxdhPrims C K decT encT)
      (Game.PromotedCostedReds.AtomicSessionBridge.emptyE2EIface I') :=
  DynSpkRegimeTightFig8Core.mapStructSpec
    (Game.PromotedCostedReds.AtomicSessionBridge.emptyE2EIface I') sp
    (fun o => astExprM { sp with cVar := 0 }
      (Game.PromotedCostedReds.AtomicSessionBridge.liftOpExpr (Pt := Pt) (C := C) (K := K)
        (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        (Γ := [_]) o (.var .zero)))
    Empty.elim Empty.elim

private theorem astExprM_empty_eq_coin {ι : Type} {T : OracleSpec ι}
    {I' : Iface (atomicSig ℓ Pt) T} (hsmp : I'.smp = ReductionDsl.atomicSamplers ℓ Pt)
    (sp : AstCostSpec (atomicSig ℓ Pt) S_AOps I')
    {Γ t} (e : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ
      Game.PromotedCostedReds.AtomicSessionBridge.zeroPqxdhPrims C K decT encT) Γ t) :
    astExprM (liftE2ESpec I' hsmp sp) e =
      astExprM (liftEmptyE2ESpec (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam I' sp) e := by
  induction e <;> (
    dsimp only [astExprM]; try simp only [*]
    dsimp only [liftEmptyE2ESpec, liftE2ESpec, DynSpkRegimeTightFig8Core.mapStructSpec])

private theorem astExprM_liftExpr_empty {ι : Type} {T : OracleSpec ι}
    {I' : Iface (atomicSig ℓ Pt) T} (hsmp : I'.smp = ReductionDsl.atomicSamplers ℓ Pt)
    (sp : AstCostSpec (atomicSig ℓ Pt) S_AOps I')
    {Γ t} (e : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ
      Game.PromotedCostedReds.AtomicSessionBridge.zeroPqxdhPrims C K decT encT) Γ t) :
    astExprM sp (Game.PromotedCostedReds.AtomicSessionBridge.liftExpr (Pt := Pt) (C := C) (K := K)
      (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) e) =
      astExprM (liftEmptyE2ESpec (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam I' sp) e :=
  (astExprM_liftExpr hsmp sp e).trans
    (astExprM_empty_eq_coin (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam hsmp sp e)

private theorem astCompM_liftCompEmpty {ι : Type} {T : OracleSpec ι}
    {I' : Iface (atomicSig ℓ Pt) T} (hsmp : I'.smp = ReductionDsl.atomicSamplers ℓ Pt)
    (sp : AstCostSpec (atomicSig ℓ Pt) S_AOps I')
    {Γ t} (c : Comp (CryptoVerification.E2E.Costed.e2eOps ℓ
      Game.PromotedCostedReds.AtomicSessionBridge.zeroPqxdhPrims C K decT encT)
      (Game.PromotedCostedReds.AtomicSessionBridge.emptyE2EIface I') Γ t) :
    astCompM sp (Game.PromotedCostedReds.AtomicSessionBridge.liftCompEmpty (Pt := Pt) (C := C)
      (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) c) =
      astCompM (liftEmptyE2ESpec (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam I' sp) c := by
  induction c with
  | sample s _ => exact nomatch s
  | query g _ => exact nomatch g
  | _ =>
    simp only [Game.PromotedCostedReds.AtomicSessionBridge.liftCompEmpty, astCompM,
      astExprM_liftExpr_empty (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam hsmp sp,
      liftEmptyE2ESpec, DynSpkRegimeTightFig8Core.mapStructSpec, *]

local macro "sim_cw_fast" iface:term "," qwFlat:term : tactic =>
  `(tactic| (
    let sp := flatCWeightSpec (O := S_AOps) $iface (sharpOpCWFlat C K Dh encPt encT decT lam)
      (sharpSampCWFlat (ℓ := ℓ) (Pt := Pt)) $qwFlat
    let spE := liftEmptyE2ESpec (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam $iface sp
    have _ := astExprM_renExpr sp; have _ := astCompM_renComp sp
    have _ := astExprM_wk1Expr sp; have _ := astCompM_wk1Comp sp
    have _ := astExprM_renExpr spE; have _ := astCompM_renComp spE
    have _ := astExprM_wk1Expr spE; have _ := astCompM_wk1Comp spE
    have _ := fun {Γ t} e => astExprM_liftExpr_empty (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam rfl sp (Γ := Γ) (t := t) e
    have _ := fun {Γ t} c => astCompM_liftCompEmpty (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam rfl sp (Γ := Γ) (t := t) c
    have _ := fun {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
        (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t) =>
      astExprM_liftFig8Expr_cw C K Dh encPt encT decT lam (I := $iface)
        (sharpSampCWFlat (ℓ := ℓ) (Pt := Pt)) $qwFlat e
    fast_ast))

private theorem simFig8HaltedInitC_cw_le :
    sharpCW sharpSampM f8QW (simFig8HaltedInitC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam) ≤
      8000000 := by
  dsimp only [sharpCW, cWeight]
  rw [cWeightForm_eq_ast, cWeightSpec_eq_flat (fig8SmIface ℓ Pt) _ _ _ _
    (sharpOpCWFlat C K Dh encPt encT decT lam) sharpSampCWFlat f8QWFlat
    (sharpOpCWFlat_eq C K Dh encPt encT decT lam) sharpSampCWFlat_eq f8QWFlat_eq]
  have hKT := initKemTrackAtomicE_v0_ast_le C K Dh encPt encT decT lam
    (I := fig8SmIface ℓ Pt) sharpSampCWFlat f8QWFlat (Γ := [.unit])
  fast_ast

local macro "sim_f8_cw_fast" : tactic =>
  `(tactic| (
    let spC := S_CW(ReductionDsl.coinOnlyIface ℓ Pt, Empty.elim)
    let spCE := liftEmptyE2ESpec (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam
      (ReductionDsl.coinOnlyIface ℓ Pt) spC
    have _ := astExprM_renExpr spC; have _ := astCompM_renComp spC
    have _ := astExprM_wk1Expr spC; have _ := astCompM_wk1Comp spC
    have _ := astExprM_renExpr spCE; have _ := astCompM_renComp spCE
    have _ := astExprM_wk1Expr spCE; have _ := astCompM_wk1Comp spCE
    have _ := fun {Γ t} e => astExprM_liftExpr_empty (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam rfl spC (Γ := Γ) (t := t) e
    have _ := fun {Γ t} c => astCompM_liftCompEmpty (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam rfl spC (Γ := Γ) (t := t) c
    have _ := fun {Γ t} (c : Comp S_AOps (ReductionDsl.coinOnlyIface ℓ Pt) Γ t) =>
      astCompM_liftCoinToFig8C_cw C K Dh encPt encT decT lam c
    sim_cw_fast (fig8SmIface ℓ Pt), f8QWFlat))

set_option maxRecDepth 4096 in
private theorem simFig8HaltedStepSendC_cw_le (idA idB : IdentityKey) (qep q : ℕ) :
    astCompM S_CW(fig8SmIface ℓ Pt, f8QWFlat)
      (simFig8HaltedStepSendC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idA idB qep q) ≤
      115000000 := by
  sim_f8_cw_fast

private theorem simFig8StepCorrC_cw_le (idA idB : IdentityKey) (q : ℕ) :
    astCompM S_CW(fig8SmIface ℓ Pt, f8QWFlat)
      (simFig8StepCorrC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idA idB q) ≤
      38085354 := by
  sim_f8_cw_fast

set_option maxRecDepth 4096 in
private theorem simFig8FwdHook_cw_le (idA idB : IdentityKey) (qep q : ℕ) :
    astCompM S_CW(fig8SmIface ℓ Pt, f8QWFlat)
      (Game.PromotedCostedReds.SimFig8StepRecvSame.simFig8FwdHookSpec
        (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).comp ≤
      202337250 := by
  dsimp only [Game.PromotedCostedReds.SimFig8StepRecvSame.simFig8FwdHookSpec]
  sim_f8_cw_fast

set_option maxRecDepth 4096 in
private theorem simFig8RecvSame_cw_le (idA idB : IdentityKey) (qep q : ℕ) :
    astCompM S_CW(fig8SmIface ℓ Pt, f8QWFlat)
      (Game.PromotedCostedReds.SimFig8StepRecvSame.simFig8RecvSameSpec
        (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).comp ≤
      208596486 := by
  have _ := fun qep' q' => simFig8FwdHook_cw_le (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam idA idB qep' q'
  dsimp only [Game.PromotedCostedReds.SimFig8StepRecvSame.simFig8RecvSameSpec]
  sim_f8_cw_fast

set_option maxRecDepth 4096 in
private theorem simFig8RecvNew_cw_le (idA idB : IdentityKey) (qep q : ℕ) :
    astCompM S_CW(fig8SmIface ℓ Pt, f8QWFlat)
      (Game.PromotedCostedReds.SimFig8StepRecvNew.simFig8RecvNewSpec_of_fwd C K Dh encPt encT decT
        lam idA idB qep q
        (Game.PromotedCostedReds.SimFig8StepRecvSame.simFig8FwdHookSpec
          (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).comp
        (Game.PromotedCostedReds.SimFig8StepRecvSame.simFig8FwdHookSpec
          (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).hq
        (Game.PromotedCostedReds.SimFig8StepRecvSame.simFig8FwdHookSpec
          (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).hcost
        (Game.PromotedCostedReds.SimFig8StepRecvSame.simFig8FwdHookSpec
          (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).hdesc
        (Game.PromotedCostedReds.SimFig8StepRecvSame.simFig8FwdHookSpec
          (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).heval).comp ≤
      215000000 := by
  have _ := fun qep' q' => simFig8FwdHook_cw_le (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam idA idB qep' q'
  dsimp only [Game.PromotedCostedReds.SimFig8StepRecvNew.simFig8RecvNewSpec_of_fwd]
  sim_f8_cw_fast

set_option maxRecDepth 4096 in
private theorem simFig8HaltedRawStepC_cw_le (idA idB : IdentityKey) (qep q : ℕ) :
    sharpCW sharpSampM f8QW
      (simFig8HaltedRawStepC (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q) ≤
      625000000 := by
  dsimp only [sharpCW, cWeight, simFig8HaltedRawStepC]
  rw [cWeightForm_eq_ast, cWeightSpec_eq_flat (fig8SmIface ℓ Pt) _ _ _ _
    (sharpOpCWFlat C K Dh encPt encT decT lam) sharpSampCWFlat f8QWFlat
    (sharpOpCWFlat_eq C K Dh encPt encT decT lam) sharpSampCWFlat_eq f8QWFlat_eq]
  have _ := fun qep' q' => simFig8HaltedStepSendC_cw_le (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam idA idB qep' q'
  have _ := fun q' => simFig8StepCorrC_cw_le (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam idA idB q'
  have _ := fun qep' q' => simFig8RecvSame_cw_le (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam idA idB qep' q'
  have _ := fun qep' q' => simFig8RecvNew_cw_le (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam idA idB qep' q'
  sim_f8_cw_fast

private theorem simFig8HaltedFinishC_cw_le :
    sharpCW sharpSampM f8QW (simFig8HaltedFinishC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam) ≤
      100000 := by
  dsimp only [sharpCW, cWeight]
  rw [cWeightForm_eq_ast, cWeightSpec_eq_flat (fig8SmIface ℓ Pt) _ _ _ _
    (sharpOpCWFlat C K Dh encPt encT decT lam) sharpSampCWFlat f8QWFlat
    (sharpOpCWFlat_eq C K Dh encPt encT decT lam) sharpSampCWFlat_eq f8QWFlat_eq]
  fast_ast

private theorem simDeliverForgeInitHaltedC_cw_le :
    sharpCW sharpSampM dfQW
      (simDeliverForgeInitHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam) ≤ 4500000 := by
  dsimp only [sharpCW, cWeight]
  rw [cWeightForm_eq_ast, cWeightSpec_eq_flat (fig8SmIfaceDF ℓ Pt) _ _ _ _
    (sharpOpCWFlat C K Dh encPt encT decT lam) sharpSampCWFlat dfQWFlat
    (sharpOpCWFlat_eq C K Dh encPt encT decT lam) sharpSampCWFlat_eq dfQWFlat_eq]
  have hKT := initKemTrackAtomicE_v0_ast_le C K Dh encPt encT decT lam
    (I := fig8SmIfaceDF ℓ Pt) sharpSampCWFlat dfQWFlat (Γ := [.unit])
  fast_ast

set_option maxRecDepth 4096 in
private theorem dfSendStepHaltedC_cw_le (idA idB : IdentityKey) (qep q : ℕ) ⦃Γ⦄ :
    astCompM S_CW(fig8SmIfaceDF ℓ Pt, dfQWFlat)
      (dfSendStepHaltedC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idA idB qep q
        (Γ := _ :: dfHaltedT ℓ Pt :: Γ)
        (.var (.succ .zero)) (.fst .v0) (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
        (.snd (.snd (.snd .v0)))) ≤ 100000000 := by
  sim_cw_fast (fig8SmIfaceDF ℓ Pt), dfQWFlat

set_option maxRecDepth 4096 in
private theorem fwdRecvNewC_cw_le (idA idB : IdentityKey) (qep q : ℕ) :
    astCompM S_CW(fig8SmIfaceDF ℓ Pt, dfQWFlat)
      (fwdRecvNewC (ℓ := ℓ) (Pt := Pt) C K idA idB Dh encPt encT decT lam qep q) ≤
      271976008 := by
  sim_cw_fast (fig8SmIfaceDF ℓ Pt), dfQWFlat

set_option maxRecDepth 4096 in
private theorem fwdRecvSameC_cw_le (idA idB : IdentityKey) (qep q : ℕ) :
    astCompM S_CW(fig8SmIfaceDF ℓ Pt, dfQWFlat)
      (fwdRecvSameC (ℓ := ℓ) (Pt := Pt) C K idA idB Dh encPt encT decT lam qep q) ≤
      213432372 := by
  sim_cw_fast (fig8SmIfaceDF ℓ Pt), dfQWFlat

set_option maxRecDepth 4096 in
private theorem dfRecvHookC_cw_le (idA idB : IdentityKey) (qep q : ℕ) :
    astCompM S_CW(fig8SmIfaceDF ℓ Pt, dfQWFlat)
      (dfRecvHookC (ℓ := ℓ) (Pt := Pt) C K idA idB Dh encPt encT decT lam qep q) ≤
      525814776 := by
  have _ := fun qep' q' => fwdRecvNewC_cw_le (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam idA idB qep' q'
  have _ := fun qep' q' => fwdRecvSameC_cw_le (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam idA idB qep' q'
  sim_cw_fast (fig8SmIfaceDF ℓ Pt), dfQWFlat

private theorem dfCorrStepC_cw_le (idA idB : IdentityKey) (q : ℕ) ⦃t1 Γ⦄ :
    astCompM S_CW(fig8SmIfaceDF ℓ Pt, dfQWFlat)
      (Game.PromotedCostedReds.SimDeliverForgeStepSendCorrCost.dfCorrStepC
        (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) idA idB q
        (Γ := _ :: t1 :: dfHaltedT ℓ Pt :: Γ)
        (.fst (.var (.succ (.succ .zero)))) .v0) ≤ 37890488 := by
  sim_cw_fast (fig8SmIfaceDF ℓ Pt), dfQWFlat

set_option maxRecDepth 4096 in
private theorem dfStepHaltedC_cw_le (idA idB : IdentityKey) (qep q : ℕ) :
    sharpCW sharpSampM dfQW
      (dfStepHaltedC (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q) ≤ 668500000 := by
  dsimp only [sharpCW, cWeight, dfStepHaltedC,
    Game.PromotedCostedReds.SimDeliverForgeStepSendCorr.simDeliverForgeSendCorrSpec]
  rw [cWeightForm_eq_ast, cWeightSpec_eq_flat (fig8SmIfaceDF ℓ Pt) _ _ _ _
    (sharpOpCWFlat C K Dh encPt encT decT lam) sharpSampCWFlat dfQWFlat
    (sharpOpCWFlat_eq C K Dh encPt encT decT lam) sharpSampCWFlat_eq dfQWFlat_eq]
  have _ := fun qep' q' => dfSendStepHaltedC_cw_le (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam idA idB qep' q'
  have _ := fun qep' q' => dfRecvHookC_cw_le (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam idA idB qep' q'
  have _ := fun q' => dfCorrStepC_cw_le (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam idA idB q'
  sim_cw_fast (fig8SmIfaceDF ℓ Pt), dfQWFlat

private theorem simDeliverForgeFinishHaltedC_cw_le :
    sharpCW sharpSampM dfQW
      (simDeliverForgeFinishHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam) ≤ 100000 := by
  dsimp only [sharpCW, cWeight]
  rw [cWeightForm_eq_ast, cWeightSpec_eq_flat (fig8SmIfaceDF ℓ Pt) _ _ _ _
    (sharpOpCWFlat C K Dh encPt encT decT lam) sharpSampCWFlat dfQWFlat
    (sharpOpCWFlat_eq C K Dh encPt encT decT lam) sharpSampCWFlat_eq dfQWFlat_eq]
  fast_ast

end SimWeights

section SimExports
variable {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt]
  (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
  (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512)
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
  (hw0 : 0 < w)
  (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam)
  (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
    (extractPtPrfBaseIface ℓ Pt))
  (xSFig8 : ℕ)

local notation "S_PLS" => pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam

include hWin hℓ hW hPt in
private theorem close_sim_raw {capB capL M : ℕ} {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (qc : QueryCode
      (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (chalLen : I.Tag → ℕ) (qW : (withAtomicSmp I).Tag → ℕ)
    (hqW : ∀ g : (withAtomicSmp I).Tag, chalLen g + 24 ≤ qW g)
    (R_ext : CostedReduction (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))
      (withAtomicSmp I)
      (SessG ℓ) (e2eSessionCodec ℓ Pt) .unit .unit .bool .bool)
    (hSmall : RedOps (fun o => sessSmallHmacOpB o = true) (elimDynRed S_PLS R_ext))
    (hNodes : let RL := liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (elimDynRed S_PLS R_ext)
      compNodes RL.init + compNodes RL.handle + compNodes RL.finish ≤ 562037024)
    (hBnd : GRedBounded (instDynRed S_PLS defaultIdKey defaultIdKey R_ext) (fun _ => 1) (fun _ => 0) q q
      (ratchetCostBudget q (min qep (q + 4) + 1)))
    (hQC : Fig8BaseQCCaps (pos_of_ramWordWindow hWin) qc)
    (hQL : SessSharpQL (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) W I (pos_of_ramWordWindow hWin) chalLen qc)
    (hCW : let R_inst := instDynRed S_PLS defaultIdKey defaultIdKey R_ext
      sharpCW sharpSampM qW R_inst.init + sharpCW sharpSampM qW R_inst.handle +
        sharpCW sharpSampM qW R_inst.finish + 200000 ≤ M)
    (hL : 7248 + M / 434 ≤ capL) (hB' : 3146838 + M + 140509184 ≤ capB) (hMN : M ≤ 10 ^ 12) :
    Red1StaticCap capB capL
      (compileDynOuterSessRed C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin) n q
        (atomicSpqrStateSplitTbl ℓ Pt w) qc (elimDynRed S_PLS R_ext)) :=
  compileDynOuterSessRed_split_tight (qep := qep) (M := M) (litCap := 140509184)
    hWin hℓ hW hPt I qc chalLen _ hSmall
    ⟨hNodes, elimDynRedSess_litW_le_141M (qep' := min qep (q + 4) + 1) (W := W) (I := I)
      (by omega) hWin hW _ _ hBnd⟩
    hQC hQL
    ((elimDynRed_sessBase_sharpWeight_le (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT :=
      encT)
      (decT := decT) (lam := lam) hℓ I chalLen qW hqW defaultIdKey defaultIdKey R_ext).trans hCW)
    hL hB' hMN

include hWin hℓ hW hPt in
/-- **Raw sharp static cap** (`778,656,022` bits, `1,470,400` instrs) for `simFig8`. -/
theorem dynSessionRAMRedsTight_simFig8_raw :
    Red1StaticCap 778656022 1470400
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q hop2PrgParams
        hop2PrfParams xSFig8).simFig8 := by
  refine close_sim_raw (M := 635000000) hWin hℓ hW hPt C K Dh encPt encT decT lam
    (fig8SmIface ℓ Pt) _ f8ChalTagLen f8QW
    (fun g => by cases g <;> (dsimp only [f8ChalTagLen, f8QW]; omega))
    (dynSimFig8Ext (Pt := Pt) (ℓ := ℓ) C K Dh encPt encT decT lam qep q)
    (dynSimFig8_redOps_sessSmallHmac C K Dh encPt encT decT lam qep q)
    (dynSimFig8_lifted_sums C K Dh encPt encT decT lam qep q hWin hℓ hW).1
    (by rw [dynSimFig8_inst, v1SessionRedsHaltedClamped_simFig8_eq]
        exact Game.PromotedCostedReds.SimFig8Halted.simFig8RedProgHalted_gRedBounded ℓ C K _ _ Dh
          encPt encT decT lam (min qep (q + 4)) q (by omega))
    (qcSimF8_caps (qep := qep) hWin hℓ hW hPt C K Dh encPt encT decT lam)
    (f8SessQueryCodeAll_opCap_clamp_queryLBy_sharp (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ)
      (fig8AnsCap ℓ q n))
    ?_ (by norm_num) (by norm_num) (by norm_num)
  intro R_inst
  have hR : R_inst = simFig8RedProgHaltedReal (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
      Dh encPt encT decT lam (min qep (q + 4)) q := by
    dsimp only [R_inst]; rw [dynSimFig8_inst, v1SessionRedsHaltedClamped_simFig8_eq]
    unfold simFig8RedProgHalted; simp only [hℓ, ↓reduceIte]
  rw [hR]
  have := simFig8HaltedInitC_cw_le (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam
  have := simFig8HaltedRawStepC_cw_le (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam defaultIdKey defaultIdKey (min qep (q + 4)) q
  have := simFig8HaltedFinishC_cw_le (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam
  dsimp only [simFig8RedProgHaltedReal]; omega

include hWin hℓ hW hPt in
/-- **`M1` tight static cap** (`900M` bits, `1,560k` instrs) for `simFig8`. -/
theorem dynSessionRAMRedsTight_simFig8_tight36 :
    Red1StaticCap 900000000 1560000
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q hop2PrgParams
        hop2PrfParams xSFig8).simFig8 :=
  (dynSessionRAMRedsTight_simFig8_raw hWin hℓ hW hPt C K Dh encPt encT decT lam hw0 hop2PrgParams
    hop2PrfParams xSFig8).mono (by decide) (by decide)

include hWin hℓ hW hPt in
/-- **Raw sharp static cap** (`817,156,022` bits, `1,559,092` instrs) for `simDeliverForge`. -/
theorem dynSessionRAMRedsTight_simDeliverForge_raw :
    Red1StaticCap 817156022 1559092
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q hop2PrgParams
        hop2PrfParams xSFig8).simDeliverForge := by
  refine close_sim_raw (M := 673500000) hWin hℓ hW hPt C K Dh encPt encT decT lam
    (fig8SmIfaceDF ℓ Pt) _ dfChalTagLen dfQW
    (fun g => by cases g <;> (dsimp only [dfChalTagLen, dfQW]; omega))
    (dynSimDeliverForgeExt (Pt := Pt) (ℓ := ℓ) C K Dh encPt encT decT lam qep q)
    (dynSimDeliverForge_redOps_sessSmallHmac C K Dh encPt encT decT lam qep q)
    (dynSimDeliverForge_lifted_sums C K Dh encPt encT decT lam qep q hWin hℓ hW).1
    (by rw [dynSimDeliverForge_inst, v1SessionRedsHaltedClamped_simDeliverForge_eq]
        exact Game.PromotedCostedReds.SimDeliverForgeHalted.simDeliverForgeRedProgHalted_gRedBounded C K _ _ Dh encPt encT decT lam (min qep (q + 4)) q (by omega))
    (qcSimDF_caps (qep := qep) hWin hℓ hW hPt C K Dh encPt encT decT lam)
    (dfSessQueryCodeAll_opCap_clamp_queryLBy_sharp (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ)
      (fig8DFAnsCap ℓ q n))
    ?_ (by norm_num) (by norm_num) (by norm_num)
  intro R_inst
  have hR : R_inst =
      { σ := dfHaltedT ℓ Pt
        init := simDeliverForgeInitHaltedC C K Dh encPt encT decT lam
        handle := dfStepHaltedC ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam
          (min qep (q + 4)) q
        finish := simDeliverForgeFinishHaltedC C K Dh encPt encT decT lam } := by
    dsimp only [R_inst]; rw [dynSimDeliverForge_inst, v1SessionRedsHaltedClamped_simDeliverForge_eq]
    unfold Game.PromotedCostedReds.SimDeliverForgeHalted.simDeliverForgeRedProgHalted
      Game.PromotedCostedReds.SimDeliverForgeHaltedBase.simDeliverForgeRedProgHalted
    simp only [hℓ, ↓reduceDIte]
  rw [hR]
  have := simDeliverForgeInitHaltedC_cw_le (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam
  have := dfStepHaltedC_cw_le (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam defaultIdKey
    defaultIdKey (min qep (q + 4)) q
  have := simDeliverForgeFinishHaltedC_cw_le (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam
  dsimp only; omega

include hWin hℓ hW hPt in
/-- **`M1` tight static cap** (`900M` bits, `1,560k` instrs) for `simDeliverForge`. -/
theorem dynSessionRAMRedsTight_simDeliverForge_tight36 :
    Red1StaticCap 900000000 1560000
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q hop2PrgParams
        hop2PrfParams xSFig8).simDeliverForge :=
  (dynSessionRAMRedsTight_simDeliverForge_raw hWin hℓ hW hPt C K Dh encPt encT decT lam hw0
    hop2PrgParams hop2PrfParams xSFig8).mono (by decide) (by decide)

end SimExports
end SimClosers

end Computational.Proofs.WordRAM.Session.DynSpkRegimeTightClosers

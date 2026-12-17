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
open ReductionDsl (Comp CostedReduction Expr Iface Ops SMTag SMTagDF Sig Ty atomicFig8Ops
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
open Compile.Auto.AstMetric (astCompM astExprM)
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
open DynSpkRegimeTightFig8Core (SessSharpQL astCompM_renComp astExprM_renExpr
  cWeightForm_eq_ast cWeightSpec compLitCap_elimDynComp_eq compileSessBaseRed_tight_core qfCompLen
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

section SimWeights
variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

local notation "S_AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "S_CW(" I ", " qw ")" =>
  cWeightSpec (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I
    sharpOpMacroLDyn sharpOpWCap sharpSampM qw

omit [SampleableType Pt] in
private theorem astExprM_liftFig8Expr_cw {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ)
    {Γ t} (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t) :
    astExprM (cWeightSpec I sharpOpMacroLDyn sharpOpWCap sW qW)
      (Game.PromotedCostedReds.SimFig8State.liftFig8Expr (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) e) =
      astExprM (cWeightSpec (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) I
        (fun o => sharpOpMacroLDyn (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (.inl (.inl o)))
        (fun o => sharpOpWCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (.inl (.inl o))) sW qW) e := by
  induction e with
  | op _ _ ih =>
    dsimp only [Game.PromotedCostedReds.SimFig8State.liftFig8Expr, astExprM]
    exact congrArg (_ + ·) ih
  | _ => simp only [Game.PromotedCostedReds.SimFig8State.liftFig8Expr, astExprM, *]; rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem astExprM_cw_congrI {S : Sig} {O : Ops S} {ι₁ ι₂ : Type}
    {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂} {I₁ : Iface S T₁} {I₂ : Iface S T₂}
    (opM opW : O.Op → ℕ) (sW₁ : I₁.smp.Samp → ℕ) (qW₁ : I₁.Tag → ℕ)
    (sW₂ : I₂.smp.Samp → ℕ) (qW₂ : I₂.Tag → ℕ) {Γ t} (e : Expr O Γ t) :
    astExprM (cWeightSpec I₁ opM opW sW₁ qW₁) e = astExprM (cWeightSpec I₂ opM opW sW₂ qW₂) e := by
  induction e <;> (simp only [astExprM, *]; rfl)

private theorem astCompM_liftCoinToFig8C_cw {Γ t}
    (c : Comp S_AOps (ReductionDsl.coinOnlyIface ℓ Pt) Γ t) :
    astCompM S_CW(fig8SmIface ℓ Pt, f8QW)
      (Game.PromotedCostedReds.SimFig8Halted.liftCoinToFig8C c) =
      astCompM S_CW(ReductionDsl.coinOnlyIface ℓ Pt, Empty.elim) c := by
  induction c with
  | query g _ => exact nomatch g
  | _ =>
    simp only [Game.PromotedCostedReds.SimFig8Halted.liftCoinToFig8C, astCompM, *]
    repeat rw [astExprM_cw_congrI (O := S_AOps) (I₁ := fig8SmIface ℓ Pt)
      (I₂ := ReductionDsl.coinOnlyIface ℓ Pt) sharpOpMacroLDyn sharpOpWCap sharpSampM f8QW
      sharpSampM Empty.elim]
    rfl

omit [SampleableType Pt] in
private theorem initKemTrackAtomicE_v0_ast_le {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ) {Γ} :
    astExprM (cWeightSpec (O := S_AOps) I sharpOpMacroLDyn sharpOpWCap sW qW)
      (initKemTrackAtomicE (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (Γ := ReductionDsl.BV256 :: Γ) .v0) ≤
      2703000 := by auto_ast

local macro "sim_cw_auto" iface:term "," qw:term : tactic =>
  `(tactic| (
    let sp := cWeightSpec (O := S_AOps) $iface sharpOpMacroLDyn sharpOpWCap sharpSampM $qw
    have hRE1 := astExprM_renExpr sp; have hRC1 := astCompM_renComp sp
    have hLF := fun {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
        (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t) =>
      astExprM_liftFig8Expr_cw C K Dh encPt encT decT lam (I := $iface) sharpSampM $qw e
    auto_ast))

private theorem simFig8HaltedInitC_cw_le :
    sharpCW sharpSampM f8QW (simFig8HaltedInitC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam) ≤
      8000000 := by
  dsimp only [sharpCW, cWeight]; rw [cWeightForm_eq_ast]
  have hKT := initKemTrackAtomicE_v0_ast_le C K Dh encPt encT decT lam
    (I := fig8SmIface ℓ Pt) sharpSampM f8QW (Γ := [.unit])
  auto_ast

set_option maxRecDepth 8192 in
private theorem simFig8HaltedRawStepC_cw_le (idA idB : IdentityKey) (qep q : ℕ) :
    sharpCW sharpSampM f8QW
      (simFig8HaltedRawStepC (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q) ≤
      625000000 := by
  dsimp only [sharpCW, cWeight, simFig8HaltedRawStepC,
    Game.PromotedCostedReds.SimFig8StepRecvSame.simFig8FwdHookSpec,
    Game.PromotedCostedReds.SimFig8StepRecvSame.simFig8RecvSameSpec,
    Game.PromotedCostedReds.SimFig8StepRecvNew.simFig8RecvNewSpec_of_fwd]
  rw [cWeightForm_eq_ast]
  let spC := S_CW(ReductionDsl.coinOnlyIface ℓ Pt, Empty.elim)
  have hRE2 := astExprM_renExpr spC; have hRC2 := astCompM_renComp spC
  have hLC := fun {Γ t} (c : Comp S_AOps (ReductionDsl.coinOnlyIface ℓ Pt) Γ t) =>
    astCompM_liftCoinToFig8C_cw C K Dh encPt encT decT lam c
  sim_cw_auto (fig8SmIface ℓ Pt), f8QW

private theorem simFig8HaltedFinishC_cw_le :
    sharpCW sharpSampM f8QW (simFig8HaltedFinishC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam) ≤
      100000 := by
  dsimp only [sharpCW, cWeight]; rw [cWeightForm_eq_ast]; auto_ast

private theorem simDeliverForgeInitHaltedC_cw_le :
    sharpCW sharpSampM dfQW
      (simDeliverForgeInitHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam) ≤ 4500000 := by
  dsimp only [sharpCW, cWeight]; rw [cWeightForm_eq_ast]
  have hKT := initKemTrackAtomicE_v0_ast_le C K Dh encPt encT decT lam
    (I := fig8SmIfaceDF ℓ Pt) sharpSampM dfQW (Γ := [.unit])
  auto_ast

set_option maxRecDepth 8192 in
private theorem dfStepHaltedC_cw_le (idA idB : IdentityKey) (qep q : ℕ) :
    sharpCW sharpSampM dfQW
      (dfStepHaltedC (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q) ≤ 668500000 := by
  dsimp only [sharpCW, cWeight, dfStepHaltedC,
    Game.PromotedCostedReds.SimDeliverForgeStepSendCorr.simDeliverForgeSendCorrSpec]
  rw [cWeightForm_eq_ast]
  sim_cw_auto (fig8SmIfaceDF ℓ Pt), dfQW

private theorem simDeliverForgeFinishHaltedC_cw_le :
    sharpCW sharpSampM dfQW
      (simDeliverForgeFinishHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam) ≤ 100000 := by
  dsimp only [sharpCW, cWeight]; rw [cWeightForm_eq_ast]; auto_ast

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

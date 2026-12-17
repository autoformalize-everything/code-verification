/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindBoundsCommon
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigDdhBoundsCommon
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhProofs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndGapDhProofsBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndSigKemBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableCost
import Computational.Proofs.SignalPqxdh.Security.ReductionsKeyInd1KeySigKem
public import Computational.Specifications.Pqxdh.Bound
public import Computational.Proofs.LegacySpec.Pqxdh.Security.Headline  -- proof-setup: allow-public-import

/-!
# Arm-Level Cost and Program-Size Bounds for `fgKeyInd1KeyGapDhKindAtomicProg`

Proves per-arm `pqAtomicOps` step-cost bounds (`Comp.cost` and `Comp.costAt` by query kind) and
syntactic `Comp.size` bounds for the 14-way query handler of `fgKeyInd1KeyGapDhKindAtomicProg`.
-/

namespace Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindGapDhBoundsArms

public section

set_option autoImplicit false

open OracleSpec
open _root_.ReductionDsl (Expr Comp Var Ty Env Iface CostedReduction
  pqAtomicSig pqAtomicOps pqAtomicSamplers pqSigAndDdhIface pqKeyIndCodec
  B PB drKeyT bits bits_mono reductionSizeBudget atomicPureOps AtomicPureOp bundleT hdrT sidT)
open _root_.SignalPqxdh (Setup QueryBudget keyIndSpec KeyIndQuery F_X25519 TAG_EC_DJB TAG_KYBER_1024
  activeIdCount activeSpkCount activeOpkCount activeSendCount activeSendOpkCount)
open _root_.SignalPqxdh.Security (stepCostBudget keyIndQueryKind)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqBytesOps pqU32Ops sigAndDdhOracle
  gapDhDdhOracle pqChalIface pqPrimIface pqGapDhIface pqSamplers ChallengerOracle U32)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (
  Ext PT v letV bindV caseOptV caseSumV findMV mapMV foldMV anyMV
  isSomeE eCaseOpt eCaseSum eAny eFind eMap eLet eLet2 litB rNone
  keyIndRespTy initQTy accQTy keyIndStateTy simTy paramsTy params2Ty gdhStateTy gdhState2Ty
  emptySimE emptyStE smMk smUpd stMk stUpd smBase paMk pa2Mk
  paU paV paUp paPrinFlag paPrinIdx paSpkIdx paOpkMode paOpkIdx paMode
  pa2U pa2V pa2Up pa2OpkMode
  wrapBase2 wrapSim2 corruptB testB revealB registerGdhB revealSpkB
  finishAcceptGdhC chooseArm2C bernoulliRatioGdhC
  sBool sIndex sBytes32 sRandom64 sDrKey96
  qX25519 qX25519Base qPow8 qIsCanonical qSigPkGen qSigSign qSigVerify
  qKemKeyGen qKemEncaps qKemDecaps
  fgPosTy fgPatchEntryTy drKeyTy bits_0 bits_1 bits_2 bits_3 bits_32)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (
  activeSigBudget fgActiveTotalIndexCount optNatMatchesE gdh1KeyActiveStateTy
  initPrin1KeyActiveGdhB genSpk1KeyActiveGdhB genSpkGdhActiveB genOpkActiveGdhB)
open Computational.Proofs.SignalPqxdh.AtomicLift (
  TagLift mapExpr mapComp tlSigDdhKeyInd tlSigDdhKeyInd_sizeLe embedTy embedCtx
  compRename exprRename exprRename_cost compRename_cost exprRename_size compRename_size
  mapExpr_size mapComp_size_le compLitSize exprLitSize pqOpLitSize pqxdhOps_opSize finSidToNatExpr)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap aop)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (
  keyIndSentinel keyIndSentinel_le dispatchKeyIndQ
  finPairToNatE finTripleToNatE initPayToNatE accPayToNatE atomicRNoneE runAt2)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKCost (
  dispatchKeyIndQ_online_costAt_le dispatchKeyIndQ_ro_costAt_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK (
  KeyIndKFuels keyIndKFuelsOfBudget fgShadowAtomicTy fgSessCtrTy seqFgEntryTy gdhLift1Key liftGdhAtomic
  fgPatchShadowC initiateGdhActiveShadowInnerB acceptOpkGdh2ShadowB acceptNoOpkGdhShadowB
  gdhFinishK extractMode0KC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKCost (
  roParsedShadowAtomicC_cost_le initiateGdhActiveShadowInnerB_atomic_cost_le
  acceptOpkGdh2ShadowB_atomic_cost_le acceptNoOpkGdhShadowB_atomic_cost_le)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (
  initParams1KeyKindC gdhKindInitPrinLeg gdhKindGenSpkLeg gdhKindGenOpkLeg gdhWrapDelegNoFgLeg
  gdhKindInitiateSessLeg gdhKindAcceptOpkSessLeg gdhKindAcceptNoOpkSessLeg
  gdh1KeyActiveKindStateTy liftSigDdhNoFgArm liftSigDdhSessArm gdhKindRoArm
  gdh1KeyKindBaseInit gdh1KeyKindInitC gdh1KeyKindHandleC gdh1KeyKindFinishC
  fgKeyInd1KeyGapDhKindAtomicProg)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (
  liftGdhComp liftGdhComp_costUB sigChalQ_dsl sigChalQ_dsl_costUB)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindBoundsCommon (
  dispatchKeyIndQ_cost_le dispatchKeyIndQ_size_eq
  keyIndPayExprs_cost_le keyIndPayExprs_size_le
  runAt2_size stepCostBudget_ge_six_q_total_add_four bits_avlHeightCap_le_stepCostBudget)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigDdhBoundsCommon (
  mapComp_sigDdh_cost_le_eleven_costUB mapComp_liftGdhComp_cost_le_three_costUB
  letV_sigDdh_cost_le bindV_sigDdh_cost_le ite_sigDdh_cost_le ret_sigDdh_cost_le
  liftSigDdhNoFgArm_cost_le liftSigDdhSessArm_cost_le
  liftSigDdhNoFgArm_size_le liftSigDdhSessArm_size_le
  gdhNoFgLegs_common_cost_le
  liftBase_size_eq liftGdhComp_size_eq liftBase_litSize_eq liftGdhComp_litSize_eq
  partnerC_size chooseRespRandC_size chooseInitRandC_size finishAcceptGdhC_size
  chooseInitRandC_litSize finishAcceptGdhC_litSize
  roParsedShadowAtomicC_size_le)

/-- Uniform per-step `pqAtomicOps` cost budget across the 13 online arms of `gdh1KeyKindHandleC`. -/
@[expose] def gdhOnlineArmBudget (S : Setup) (f : KeyIndKFuels) : Nat :=
  1336 * f.kFg + 12500 * f.kOn + 25500 * min f.kOn S.N_dh +
    23500 * min f.kOn S.N_sess_tot + 102000

section ArmCosts

open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (
  natEq nat2Eq stPrin stSpks peIkAPk peSecIKAsign sbMk buMk)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh (
  letV_costUB bindV_costUB caseOptV_costUB eLet_costUB eCaseOpt_costUB eFind_costUB eAny_costUB
  litB_costUB u32OfNat_costUB sBytes32_costUB sRandom64_costUB qX25519Base_costUB
  qSigSign_costUB qKemKeyGen_costUB gPrim_costUB v_costUB encEC_costUB encKEM_costUB
  rNone_costUB rBundle_costUB smBase_costUB smFgL_costUB smRaw_costUB smLog_costUB smPows_costUB)

set_option allowUnsafeReducibility true in
attribute [local implicit_reducible] sigAndDdhOracle gapDhDdhOracle
  pqChalIface pqPrimIface pqGapDhIface _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface pqSamplers

theorem gdhKindRoArm_cost_le (S : Setup) (f : KeyIndKFuels) :
    (gdhKindRoArm S f).cost ≤ 4420 * bits f.kAvl + 1345 * f.kOn + 8700 := by
  have := roParsedShadowAtomicC_cost_le gdhLift1Key f
  unfold gdhKindRoArm runAt2
  simp only [Comp.cost, compRename_cost, exprRename_cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2]; omega

set_option linter.unusedSimpArgs false in
private theorem gdhSessLegs_atomic_cost_le (S : Setup) (f : KeyIndKFuels) :
    (∀ hasOpk, (mapComp tlSigDdhKeyInd (gdhKindInitiateSessLeg S f hasOpk)).cost ≤
      1336 * f.kFg + 12000 * f.kOn + 7000 * min f.kOn S.N_dh + 23000 * min f.kOn S.N_sess_tot + 55300) ∧
    (mapComp tlSigDdhKeyInd (gdhKindAcceptOpkSessLeg S f)).cost ≤
      1336 * f.kFg + 3000 * f.kOn + 25000 * min f.kOn S.N_dh + 35400 ∧
    (mapComp tlSigDdhKeyInd (gdhKindAcceptNoOpkSessLeg S f)).cost ≤
      1336 * f.kFg + 3000 * f.kOn + 25000 * min f.kOn S.N_dh + 35400 := by
  refine ⟨fun hasOpk => ?_, ?_, ?_⟩
  all_goals
    apply le_trans
    · dsimp only [gdhKindInitiateSessLeg, gdhKindAcceptOpkSessLeg, gdhKindAcceptNoOpkSessLeg]
      repeat (first | apply letV_sigDdh_cost_le | apply bindV_sigDdh_cost_le)
      · first
        | simpa only [liftGdhAtomic, gdhLift1Key] using
            initiateGdhActiveShadowInnerB_atomic_cost_le gdhLift1Key S f .zero .zero .zero .zero .zero hasOpk (.succ .zero)
        | simpa only [liftGdhAtomic, gdhLift1Key] using
            acceptOpkGdh2ShadowB_atomic_cost_le gdhLift1Key S f .zero .zero .zero .zero (.succ .zero)
        | simpa only [liftGdhAtomic, gdhLift1Key] using
            acceptNoOpkGdhShadowB_atomic_cost_le gdhLift1Key S f .zero .zero .zero (.succ .zero)
      · exact ret_sigDdh_cost_le _
    · simp only [pa2Mk, paU, paV, paUp, paOpkMode, smBase_costUB, v_costUB, Expr.costUB, bits_1]; linarith

set_option linter.unusedSimpArgs false in
private theorem gdhGenSpkLeg_atomic_cost_le (K : Nat) :
    (mapComp tlSigDdhKeyInd (gdhKindGenSpkLeg K)).cost ≤ 12000 * K + 101000 := by
  apply le_trans
  · dsimp only [gdhKindGenSpkLeg, genSpk1KeyActiveGdhB]; repeat apply letV_sigDdh_cost_le
    exact ite_sigDdh_cost_le _ _ _ (mapComp_sigDdh_cost_le_eleven_costUB _)
      (bindV_sigDdh_cost_le _ _ (mapComp_liftGdhComp_cost_le_three_costUB _) (ret_sigDdh_cost_le _))
  · simp only [genSpkGdhActiveB, optNatMatchesE, eLet2, paSpkIdx, paV, smUpd, smMk,
      smBase_costUB, smFgL_costUB, smRaw_costUB, smLog_costUB, smPows_costUB,
      stPrin, stSpks, stUpd, stMk, peIkAPk, peSecIKAsign, sbMk, buMk, rNone_costUB, rBundle_costUB, nat2Eq, natEq,
      letV_costUB, bindV_costUB, caseOptV_costUB, liftGdhComp_costUB, gPrim_costUB, sigChalQ_dsl_costUB,
      sBytes32_costUB, sRandom64_costUB, qX25519Base_costUB, qKemKeyGen_costUB, qSigSign_costUB,
      encEC_costUB, encKEM_costUB, eLet_costUB, eCaseOpt_costUB, eAny_costUB, eFind_costUB,
      u32OfNat_costUB, litB_costUB, v_costUB, Comp.costUB, Expr.costUB, List.length_nil, PNat.val_ofNat, bits_0, bits_1]
    omega

private theorem gdhOnlineArms_all_cost_le (S : Setup) (f : KeyIndKFuels) :
    let B := gdhOnlineArmBudget S f
    (liftSigDdhNoFgArm S (PayAtomic := .base (.fin S.N_id)) (aop (.finVal S.N_id) .v0) (gdhKindInitPrinLeg f.kOn)).cost ≤ B ∧
    (liftSigDdhNoFgArm S (PayAtomic := .base (.fin S.N_id)) (aop (.finVal S.N_id) .v0)
      (gdhWrapDelegNoFgLeg fun pa sm bSt u => wrapBase2 pa sm (corruptB f.kOn bSt u))).cost ≤ B ∧
    (liftSigDdhNoFgArm S (PayAtomic := .prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)))
      (finPairToNatE S.N_id S.N_recv .v0) (gdhKindGenSpkLeg f.kOn)).cost ≤ B ∧
    (liftSigDdhNoFgArm S (PayAtomic := .prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.base (.fin S.N_opk))))
      (finTripleToNatE S.N_id S.N_recv S.N_opk .v0) (gdhKindGenOpkLeg f.kOn)).cost ≤ B ∧
    (liftSigDdhSessArm S (PayAtomic := .prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_send_opk)) (bundleT (ℓ := 0) (Pt := Empty))))
      (initPayToNatE S.N_send_opk S .v0) (gdhKindInitiateSessLeg S f true)).cost ≤ B ∧
    (liftSigDdhSessArm S (PayAtomic := .prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_send_no_opk)) (bundleT (ℓ := 0) (Pt := Empty))))
      (initPayToNatE S.N_send_no_opk S .v0) (gdhKindInitiateSessLeg S f false)).cost ≤ B ∧
    (liftSigDdhSessArm S (PayAtomic := .prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.prod (.base (.fin S.N_opk)) (hdrT (ℓ := 0) (Pt := Empty)))))
      (accPayToNatE S.N_opk S .v0) (gdhKindAcceptOpkSessLeg S f)).cost ≤ B ∧
    (liftSigDdhSessArm S (PayAtomic := .prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.prod (.base (.fin S.N_no_opk)) (hdrT (ℓ := 0) (Pt := Empty)))))
      (accPayToNatE S.N_no_opk S .v0) (gdhKindAcceptNoOpkSessLeg S f)).cost ≤ B ∧
    (liftSigDdhNoFgArm S (PayAtomic := sidT S) (finSidToNatExpr S .v0)
      (gdhWrapDelegNoFgLeg fun pa sm bSt sid => wrapBase2 pa sm (testB f.kOn bSt sid))).cost ≤ B ∧
    (Comp.ret (I := pqSigAndDdhIface) (Γ := .unit :: [gdh1KeyActiveKindStateTy, (pqKeyIndCodec S).Q]) (.pair (atomicRNoneE (S := S)) .v1)).cost ≤ B ∧
    (liftSigDdhNoFgArm S (PayAtomic := sidT S) (finSidToNatExpr S .v0)
      (gdhWrapDelegNoFgLeg fun pa sm bSt sid => wrapBase2 pa sm (revealB f.kOn bSt sid))).cost ≤ B ∧
    (liftSigDdhNoFgArm S (PayAtomic := PB 32) .v0
      (gdhWrapDelegNoFgLeg fun pa sm bSt sk => wrapSim2 pa (registerGdhB sm bSt sk))).cost ≤ B ∧
    (liftSigDdhNoFgArm S (PayAtomic := .prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)))
      (finPairToNatE S.N_id S.N_recv .v0)
      (gdhWrapDelegNoFgLeg fun pa sm bSt x => wrapBase2 pa sm (revealSpkB f.kOn bSt x))).cost ≤ B := by
  intro B
  obtain ⟨_, _, _, _, _, _, _⟩ := gdhNoFgLegs_common_cost_le f.kOn
  have := gdhGenSpkLeg_atomic_cost_le f.kOn
  obtain ⟨hSi, _, _⟩ := gdhSessLegs_atomic_cost_le S f; have := hSi true; have := hSi false
  obtain ⟨_, _, _, _, _, _, _⟩ := keyIndPayExprs_cost_le S (A := gdh1KeyActiveKindStateTy) S.N_send_opk S.N_opk
  obtain ⟨_, _, _, _, _, _, _⟩ := keyIndPayExprs_cost_le S (A := gdh1KeyActiveKindStateTy) S.N_send_no_opk S.N_no_opk
  dsimp only [B, gdhOnlineArmBudget]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (simp only [atomicRNoneE, Comp.cost, Expr.cost, Expr.v1, pqAtomicOps, atomicPureOps]; omega)
    | (refine (liftSigDdhNoFgArm_cost_le S _ _).trans ?_; omega)
    | (refine (liftSigDdhSessArm_cost_le S _ _).trans ?_; omega)

theorem gdh1KeyKindHandleC_cost_le (S : Setup) (b : QueryBudget) {B : Nat}
    (hOn : gdhOnlineArmBudget S (keyIndKFuelsOfBudget S b) ≤ B)
    (hRo : (gdhKindRoArm S (keyIndKFuelsOfBudget S b)).cost ≤ B) :
    (gdh1KeyKindHandleC S b).cost ≤ B + 27 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h11, h12, h13, h14⟩ :=
    gdhOnlineArms_all_cost_le S (keyIndKFuelsOfBudget S b)
  unfold gdh1KeyKindHandleC; dsimp only
  have hv1 : (.v1 : Expr pqAtomicOps [gdh1KeyActiveKindStateTy, (pqKeyIndCodec S).Q] _).cost = 1 := rfl
  exact (dispatchKeyIndQ_cost_le S .v1 B _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (h1.trans hOn) (h2.trans hOn) (h3.trans hOn) (h4.trans hOn) (h5.trans hOn) (h6.trans hOn)
    (h7.trans hOn) (h8.trans hOn) (h9.trans hOn) hRo (h11.trans hOn) (h12.trans hOn)
    (h13.trans hOn) (h14.trans hOn)).trans (by omega)

theorem gdh1KeyKindHandleC_costAt_online_le (S : Setup) (b : QueryBudget)
    (s : gdh1KeyActiveKindStateTy.denote) (q : KeyIndQuery S)
    (hq : keyIndQueryKind q = ⟨0, by decide⟩) :
    (gdh1KeyKindHandleC S b).costAt (.cons s (.cons ((pqKeyIndCodec S).qenc q) .nil)) ≤
      gdhOnlineArmBudget S (keyIndKFuelsOfBudget S b) + 26 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h11, h12, h13, h14⟩ :=
    gdhOnlineArms_all_cost_le S (keyIndKFuelsOfBudget S b)
  unfold gdh1KeyKindHandleC; dsimp only
  exact (dispatchKeyIndQ_online_costAt_le S (gdhOnlineArmBudget S (keyIndKFuelsOfBudget S b)) s q hq
    _ _ _ _ _ _ _ _ _ (gdhKindRoArm S (keyIndKFuelsOfBudget S b)) _ _ _ _
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 h12 h13 h14).trans (by omega)

theorem gdh1KeyKindHandleC_costAt_ro_le (S : Setup) (b : QueryBudget)
    (s : gdh1KeyActiveKindStateTy.denote) (sec : List UInt8) :
    (gdh1KeyKindHandleC S b).costAt (.cons s (.cons ((pqKeyIndCodec S).qenc (.roQuery sec)) .nil)) ≤
      (gdhKindRoArm S (keyIndKFuelsOfBudget S b)).cost + 26 := by
  unfold gdh1KeyKindHandleC; dsimp only
  exact (dispatchKeyIndQ_ro_costAt_le S s sec
    _ _ _ _ _ _ _ _ _ (gdhKindRoArm S (keyIndKFuelsOfBudget S b)) _ _ _ _).trans (by omega)

end ArmCosts

section SizeBounds

open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (
  liftBase gPrim peMk peUpd peSecIKA0 peSecIKAsign peIkAPk peIkSignPk peCorrupted
  sbMk sbUpd sbSpkSk sbSpkPk sbSpkSig sbPqspkSk sbPqspkPk sbPqspkSig sbRevealed
  oeMk oeOpkSk oeOpkPk oeConsumed oeUpd
  buMk buIkB buSpkId buSpkB buSpkSig buOpkB buPqspkId buPqspkB buPqspkSig
  hdMk hdIkAPk hdEkAPk hdSpkId hdOpkId hdPqspkId hdKemCt
  seMk seUpd seSid seHonestPeer sePeerIk sePeerSpk sePeerOpk sePeerPqspk
  seSpkHon seOpkHon sePqspkHon seEkASk seFresh seDrReal seDrRand seHdr seTested seRevealed
  reMk reUpd reSid reRespIk reSpk reOpk rePqspk reHdr reSenderHonest reDrReal reDrRand reTested reRevealed
  stPrin stSpks stOpks stSess stResps stUsedO stUsedN stKyb stRo stAdv stSecb
  smFgL smRaw smLog smPows feMk feDk fePos1 fePos2 fePos3 fePos4 feSs
  rs rCorr rAccFresh rDh rInitPrin rBundle rPk rHdr rInitUnfresh rDrKey rSpkSk
  qK qJ qO qHdr qKJO paDhFlag paEphIdx freshE buildSecretsE catB consB eqU32
  isAdvPowsE isAdvRegC chooseRespRandC recordRespC hkdfOrRoC acceptKeysC ephSidMatchesE
  natEq nat2Eq nat3Eq sidEq orE mulRight optBytesEq optU32Eq kyberEq kyberCheckE nonZero32
  isSomeE optFst optSnd initSidE getDBytes u32OfNat encEC encKEM widenEC widenB eqB lenB
  slice32 takeKB dropB ddhQ qHkdfDerive96
  koskBundleOkPowsC koskSenderOkPowsC resolveSigPkC lookupSpkSkC honestPeerC checkProvC
  isGameSpkC isGameOpkC findHonestC chooseInitRandC partnerC
  computePosC computeOptPosInitC mkSecretPosC mkPairPosC entryMatchesC ddhEqC ddhEqOptC
  logFindC spkPowsC findMapStepC initDh1CandC respDh1CandC lookupFromPowsE respBundleKeyE)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh (bits_64 bits_96 bits_128 bits_160 bits_192)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK (
  emptyFgShadowE acceptOpkGdhCoreShadowB)

set_option allowUnsafeReducibility true in
attribute [local implicit_reducible] sigAndDdhOracle gapDhDdhOracle
  pqChalIface pqPrimIface pqGapDhIface _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface pqSamplers

@[local simp] private theorem act_gPrim_size {Γ : List PT} {t : PT} (c : Comp pqxdhOps pqPrimIface Γ t) :
    (gPrim c).size = c.size := liftBase_size_eq c
@[local simp] private theorem act_gPrim_litSize {Γ : List PT} {t : PT} (c : Comp pqxdhOps pqPrimIface Γ t) :
    compLitSize (gPrim c) = compLitSize c := liftBase_litSize_eq c
@[local simp] private theorem act_F_X25519_length : F_X25519.length = 32 := rfl

set_option linter.unusedSimpArgs false in
private theorem act_bernoulliRatioGdhC_size_and_lit {Δ : List PT} (A B : Nat) :
    (bernoulliRatioGdhC (Δ := Δ) A B).size ≤ 25 ∧ compLitSize (bernoulliRatioGdhC (Δ := Δ) A B) = 0 := by
  unfold bernoulliRatioGdhC
  split_ifs <;> simp [bindV, act_gPrim_size, act_gPrim_litSize, sIndex, v, Comp.size, Expr.size, compLitSize,
    exprLitSize, bits_1]

private theorem act_chooseArm2C_size_and_lit {Γ₁ Δ : List PT} [Ext Γ₁ Δ] {τ : PT} (w1 w2 : Nat)
    (c1 c2 : ∀ {Δ' : List PT} [Ext Γ₁ Δ'], Comp pqxdhOps pqGapDhIface Δ' τ) (B1 B2 L1 L2 : Nat)
    (hc1 : ∀ {Δ' : List PT} [Ext Γ₁ Δ'], (c1 (Δ' := Δ')).size ≤ B1 ∧ compLitSize (c1 (Δ' := Δ')) ≤ L1)
    (hc2 : ∀ {Δ' : List PT} [Ext Γ₁ Δ'], (c2 (Δ' := Δ')).size ≤ B2 ∧ compLitSize (c2 (Δ' := Δ')) ≤ L2) :
    (chooseArm2C (Γ₁ := Γ₁) (Δ := Δ) w1 w2 c1 c2).size ≤ B1 + B2 + 30 ∧
    compLitSize (chooseArm2C (Γ₁ := Γ₁) (Δ := Δ) w1 w2 c1 c2) ≤ L1 + L2 := by
  unfold chooseArm2C; split_ifs with hw1 hw2
  · exact ⟨hc2.1.trans (by omega), hc2.2.trans (by omega)⟩
  · exact ⟨hc1.1.trans (by omega), hc1.2.trans (by omega)⟩
  · obtain ⟨_, _⟩ := act_bernoulliRatioGdhC_size_and_lit (Δ := Δ) w1 w2
    obtain ⟨_, _⟩ := hc1 (Δ' := .bool :: Δ); obtain ⟨_, _⟩ := hc2 (Δ' := .bool :: Δ)
    simp only [bindV, v, Comp.size, Expr.size, compLitSize, exprLitSize]; exact ⟨by omega, by omega⟩

set_option linter.unusedSimpArgs false in
private theorem initParams1KeyKindC_size_and_lit (S : Setup) (b : QueryBudget)
    {Γ₁ Δ : List PT} [Ext Γ₁ Δ]
    (uv : Var Γ₁ (.prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32))) :
    (initParams1KeyKindC S b (Δ := Δ) uv).size ≤ 16 * bits (keyIndSentinel S b) + 400 ∧
    compLitSize (initParams1KeyKindC S b (Δ := Δ) uv) ≤ 10 := by
  unfold initParams1KeyKindC; dsimp only
  by_cases h0 : fgActiveTotalIndexCount S b.q_on = 0
  · simp only [h0, ↓reduceIte, paMk, v, Comp.size, Expr.size, compLitSize, exprLitSize, bits_0]
    exact ⟨by omega, by omega⟩
  · simp only [h0, ↓reduceIte]
    let B := 4 * bits (keyIndSentinel S b) + 60
    apply And.imp (le_trans (b := (B + B + 30) + (B + B + 30) + 30) · (by dsimp only [B]; omega))
      (le_trans (b := 0 + 0) · (by omega))
    refine act_chooseArm2C_size_and_lit (Γ₁ := Γ₁) (Δ := Δ) _ _ _ _ (B + B + 30) (B + B + 30) 0 0 ?_ ?_ <;>
    · intro Δ' _
      refine act_chooseArm2C_size_and_lit (Γ₁ := Γ₁) (Δ := Δ') _ _ _ _ B B 0 0 ?_ ?_ <;>
      · intro Δ'' _
        split_ifs <;>
          (simp only [paMk, bindV, act_gPrim_size, act_gPrim_litSize, gPrim, liftBase, sIndex, v,
            Comp.size, Expr.size, compLitSize, exprLitSize, pqOpLitSize, bits_0, bits_1, bits_2, bits_3]
           exact ⟨by omega, by omega⟩)

set_option linter.unusedSimpArgs false in
private theorem gdh1KeyKindInitC_size_le (S : Setup) (b : QueryBudget) :
    (gdh1KeyKindInitC S b).size ≤ 160 * bits (keyIndSentinel S b) + 10 * bits (activeSigBudget S b) + 5500 := by
  let p32 := Ty.prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32)
  obtain ⟨_, _⟩ := initParams1KeyKindC_size_and_lit S b (Γ₁ := [p32, p32]) (Δ := [p32, p32]) .zero
  have hBaseSz : (gdh1KeyKindBaseInit S b).size ≤ 16 * bits (keyIndSentinel S b) + bits (activeSigBudget S b) + 500 := by
    simp only [gdh1KeyKindBaseInit, emptySimE, smMk, emptyStE, stMk, letV, bindV,
      liftGdhComp_size_eq, act_gPrim_size, sBool, v, Comp.size, Expr.size, bits_0]; omega
  have hBaseLit : compLitSize (gdh1KeyKindBaseInit S b) ≤ 100 := by
    simp only [gdh1KeyKindBaseInit, emptySimE, smMk, emptyStE, stMk, letV, bindV,
      liftGdhComp_litSize_eq, act_gPrim_litSize, sBool, v, compLitSize, exprLitSize, pqOpLitSize,
      Nat.add_zero, Nat.zero_add]; omega
  have := mapComp_size_le tlSigDdhKeyInd tlSigDdhKeyInd_sizeLe (gdh1KeyKindBaseInit S b)
  have hEmp : (emptyFgShadowE (Γ := [.prod .unit (embedTy gdh1KeyActiveStateTy), .prod (PB 32) (PB 32)])).size ≤ 200 := by decide
  unfold gdh1KeyKindInitC; simp only [Comp.size, Expr.size]; omega

set_option linter.unusedSimpArgs false in
private theorem gdh1KeyKindFinishC_size_le (S : Setup) (b : QueryBudget) :
    let f := keyIndKFuelsOfBudget S b
    (gdh1KeyKindFinishC S b).size ≤ 200 * bits f.kOff + 250 * bits f.kOn + 21000 := by
  intro f
  have hFin : (gdhFinishK S f).size ≤ 20 * bits f.kOff + 25 * bits f.kOn + 2000 ∧
      compLitSize (gdhFinishK S f) ≤ 500 := by
    refine ⟨?_, ?_⟩ <;> {
      simp (config := { maxSteps := 1000000 }) only [
        gdhFinishK, extractMode0KC, logFindC, spkPowsC, findMapStepC, initDh1CandC, respDh1CandC,
        lookupFromPowsE, respBundleKeyE, slice32, smBase, smLog, smPows, paU, paV, paMode,
        stSpks, stSess, stResps, sbSpkSk, sbSpkPk, sePeerSpk, seHdr, reSid, reHdr, hdIkAPk,
        natEq, nat2Eq, orE, mulRight, optBytesEq, letV, bindV, caseOptV, findMV, mapMV, foldMV,
        eLet, eCaseOpt, eCaseSum, eFind, eMap, act_gPrim_size, act_gPrim_litSize, gPrim, liftBase, ddhQ,
        qPow8, qX25519, litB, takeKB, dropB, eqB, v, Comp.size, Expr.size, compLitSize, exprLitSize,
        pqOpLitSize, bits_0, bits_1, bits_2, bits_3, bits_32, bits_64, bits_96, bits_128, bits_160, bits_192,
        pqxdhOps, pqBytesOps, pqU32Ops, ReductionDsl.Ops.sum, Sum.elim_inl, Sum.elim_inr,
        List.length_nil, List.length_replicate, Nat.add_zero, Nat.zero_add]
      have := bits_mono (Nat.min_le_left f.kOn S.N_dh)
      have := bits_mono (Nat.min_le_left f.kOn S.N_sess_tot)
      have : f.kOn.min S.N_dh = min f.kOn S.N_dh := rfl
      have : f.kOn.min S.N_sess_tot = min f.kOn S.N_sess_tot := rfl
      omega }
  have hMap := mapComp_size_le tlSigDdhKeyInd tlSigDdhKeyInd_sizeLe (liftGdhComp (gdhFinishK S f))
  rw [liftGdhComp_size_eq, liftGdhComp_litSize_eq] at hMap
  have hEq : f = keyIndKFuelsOfBudget S b := rfl
  unfold gdh1KeyKindFinishC
  simp only [← hEq, runAt2_size, liftGdhAtomic, gdhLift1Key, Expr.size, Expr.v0, Expr.v1]; omega

private theorem gdhKindRoArm_size_le (S : Setup) (f : KeyIndKFuels) :
    (gdhKindRoArm S f).size ≤ 8 * bits (avlHeightCap f.kAvl) + 100 * bits f.kOn + 45000 := by
  have := roParsedShadowAtomicC_size_le f
  unfold gdhKindRoArm; simp only [runAt2_size, Comp.size, Expr.size, Expr.v0, Expr.v1, Expr.v2]; omega

set_option linter.unusedSimpArgs false in
private theorem gdhNoFgLegs_size_le (K : Nat) :
    (mapComp tlSigDdhKeyInd (gdhKindInitPrinLeg K)).size ≤ 120 * bits K + 16000 ∧
    (mapComp tlSigDdhKeyInd (gdhKindGenSpkLeg K)).size ≤ 120 * bits K + 16000 ∧
    (mapComp tlSigDdhKeyInd (gdhKindGenOpkLeg K)).size ≤ 120 * bits K + 16000 ∧
    (mapComp tlSigDdhKeyInd (gdhWrapDelegNoFgLeg fun pa sm bSt u => wrapBase2 pa sm (corruptB K bSt u))).size ≤ 120 * bits K + 16000 ∧
    (mapComp tlSigDdhKeyInd (gdhWrapDelegNoFgLeg fun pa sm bSt sid => wrapBase2 pa sm (testB K bSt sid))).size ≤ 120 * bits K + 16000 ∧
    (mapComp tlSigDdhKeyInd (gdhWrapDelegNoFgLeg fun pa sm bSt sid => wrapBase2 pa sm (revealB K bSt sid))).size ≤ 120 * bits K + 16000 ∧
    (mapComp tlSigDdhKeyInd (gdhWrapDelegNoFgLeg fun pa sm bSt sk => wrapSim2 pa (registerGdhB sm bSt sk))).size ≤ 120 * bits K + 16000 ∧
    (mapComp tlSigDdhKeyInd (gdhWrapDelegNoFgLeg fun pa sm bSt x => wrapBase2 pa sm (revealSpkB K bSt x))).size ≤ 120 * bits K + 16000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> {
    refine (mapComp_size_le tlSigDdhKeyInd tlSigDdhKeyInd_sizeLe _).trans ?_
    simp (config := { maxSteps := 1000000 }) only [
      gdhKindInitPrinLeg, gdhKindGenSpkLeg, gdhKindGenOpkLeg, gdhWrapDelegNoFgLeg,
      initPrin1KeyActiveGdhB, genSpk1KeyActiveGdhB, genSpkGdhActiveB, genOpkActiveGdhB,
      optNatMatchesE, sigChalQ_dsl, wrapBase2, wrapSim2, corruptB, testB, revealB, registerGdhB, revealSpkB, freshE, rs, rCorr,
      peUpd, sbUpd, reSid, reDrReal, reDrRand, reTested, reRevealed, reMk, reUpd,
      seHonestPeer, sePeerIk, sePeerOpk, sePeerPqspk, seSpkHon, seOpkHon, sePqspkHon,
      seEkASk, seFresh, seDrReal, seDrRand, seTested, seRevealed, consB,
      pa2Mk, paU, paV, paUp, paPrinFlag, paPrinIdx, paSpkIdx, paOpkMode, paOpkIdx,
      smBase, smUpd, smMk, smFgL, smRaw, smLog, smPows,
      stPrin, stSpks, stOpks, stSess, stResps, stUsedO, stUsedN, stKyb, stRo, stAdv, stSecb,
      stMk, stUpd, peMk, peIkAPk, peSecIKA0, peSecIKAsign, sbMk, sbSpkSk, buMk, oeMk,
      seMk, seUpd, seSid, sePeerSpk, seHdr, rNone, rInitPrin, rBundle, rPk, rDrKey, rSpkSk,
      natEq, nat2Eq, nat3Eq, sidEq, lenB, u32OfNat, encEC, encKEM, widenEC, widenB, eLet2,
      letV, bindV, caseOptV, eLet, eCaseOpt, eCaseSum, eAny, eFind, eMap,
      liftGdhComp_size_eq, liftGdhComp_litSize_eq, act_gPrim_size, act_gPrim_litSize,
      liftGdhComp, gPrim, liftBase, sBytes32, sRandom64, qX25519Base, qPow8, qKemKeyGen, qSigSign,
      litB, v, Comp.size, Expr.size, compLitSize, exprLitSize, pqOpLitSize,
      bits_0, bits_1, bits_32, List.length_nil, List.length_cons, Nat.add_zero, Nat.zero_add]
    try simp only [pqxdhOps, pqBytesOps, pqU32Ops, ReductionDsl.Ops.sum, Sum.elim_inl, Sum.elim_inr]
    omega }

set_option linter.unusedSimpArgs false in
private theorem gdhSessLegs_size_le (S : Setup) (f : KeyIndKFuels) :
    (∀ hasOpk, (mapComp tlSigDdhKeyInd (gdhKindInitiateSessLeg S f hasOpk)).size ≤ 80 * bits f.kFg + 400 * bits f.kOn + 45000) ∧
    (mapComp tlSigDdhKeyInd (gdhKindAcceptOpkSessLeg S f)).size ≤ 80 * bits f.kFg + 400 * bits f.kOn + 45000 ∧
    (mapComp tlSigDdhKeyInd (gdhKindAcceptNoOpkSessLeg S f)).size ≤ 80 * bits f.kFg + 400 * bits f.kOn + 45000 := by
  open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (
    letV_size bindV_size caseOptV_size caseSumV_size findMV_size anyMV_size
    eLet_size eCaseOpt_size eCaseSum_size eFind_size eAny_size eMap_size
    liftBase_size gPrim_size litB_size takeKB_size dropB_size lenB_size eqB_size u32OfNat_size eqU32_size
    encEC_size encKEM_size ddhQ_size v_size
    sBytes32_size sDrKey96_size qX25519_size qX25519Base_size qIsCanonical_size qPow8_size
    qSigVerify_size qKemEncaps_size qKemDecaps_size) in
  refine ⟨fun hasOpk => ?_, ?_, ?_⟩
  on_goal 1 => cases hasOpk
  all_goals
    refine (mapComp_size_le tlSigDdhKeyInd tlSigDdhKeyInd_sizeLe _).trans ?_
    simp (config := { maxSteps := 1000000 }) only [
      gdhKindInitiateSessLeg, initiateGdhActiveShadowInnerB, gdhKindAcceptOpkSessLeg, gdhKindAcceptNoOpkSessLeg,
      acceptOpkGdh2ShadowB, acceptOpkGdhCoreShadowB, acceptNoOpkGdhShadowB, fgPatchShadowC,
      finishAcceptGdhC_size, chooseInitRandC_size,
      koskBundleOkPowsC, koskSenderOkPowsC, isAdvPowsE, isAdvRegC, resolveSigPkC, lookupSpkSkC, honestPeerC,
      checkProvC, isGameSpkC, isGameOpkC, findHonestC, recordRespC, hkdfOrRoC, acceptKeysC,
      ephSidMatchesE, computePosC, computeOptPosInitC, mkSecretPosC, mkPairPosC, entryMatchesC, ddhEqC, ddhEqOptC,
      rAccFresh, rDh, fePos1, fePos2, fePos3, fePos4, feSs, feDk, feMk, buildSecretsE, rs,
      qK, qJ, qO, qHdr, qKJO, reSid, reRespIk, reSpk, reOpk, rePqspk, reHdr,
      reSenderHonest, reDrReal, reDrRand, reTested, reRevealed, reMk, reUpd,
      seHonestPeer, sePeerIk, sePeerOpk, sePeerPqspk, seSpkHon, seOpkHon, sePqspkHon,
      seEkASk, seFresh, seDrReal, seDrRand, seTested, seRevealed, seSid, sePeerSpk, seHdr, seMk, seUpd,
      catB, consB, paDhFlag, paEphIdx, paOpkMode, paU, pa2Mk, paV, paUp, pa2OpkMode,
      smBase, smFgL, smRaw, smLog, smPows, smMk, smUpd,
      stPrin, stSpks, stOpks, stSess, stResps, stUsedO, stUsedN, stKyb, stRo, stAdv, stSecb, stMk, stUpd,
      peSecIKA0, peIkAPk, peSecIKAsign, peIkSignPk, peCorrupted, sbSpkSk, sbSpkPk, sbPqspkSk, sbPqspkPk,
      buIkB, buSpkId, buSpkB, buSpkSig, buOpkB, buPqspkId, buPqspkB, buPqspkSig,
      oeOpkSk, oeOpkPk, oeConsumed, oeUpd, hdMk, hdIkAPk, hdEkAPk, hdSpkId, hdOpkId, hdPqspkId, hdKemCt,
      rNone, rHdr, rInitUnfresh, rDrKey, initSidE, isSomeE, optFst, optSnd, natEq, nat2Eq, nat3Eq, sidEq,
      optU32Eq, kyberEq, kyberCheckE, nonZero32, orE, mulRight, optBytesEq, getDBytes, slice32, eLet2,
      encEC_size, encKEM_size, letV_size, bindV_size, caseOptV_size, caseSumV_size, findMV_size, anyMV_size,
      eLet_size, eCaseOpt_size, eCaseSum_size, eAny_size, eFind_size, eMap_size,
      liftGdhComp_size_eq, liftBase_size, gPrim_size, litB_size, takeKB_size, dropB_size, lenB_size,
      eqB_size, u32OfNat_size, eqU32_size, sBytes32_size, sDrKey96_size, ddhQ_size,
      qX25519_size, qX25519Base_size, qIsCanonical_size, qPow8_size, qSigVerify_size, qKemEncaps_size, qKemDecaps_size,
      qHkdfDerive96, widenB, v_size, Comp.size, Expr.size, TAG_EC_DJB, TAG_KYBER_1024,
      bits_0, bits_1, bits_2, bits_3, bits_32, bits_64, bits_96, bits_128, bits_160, bits_192,
      ↓reduceIte, Bool.false_eq_true, pqxdhOps_opSize]
    simp (config := { maxSteps := 1000000 }) only [
      letV, bindV, caseOptV, caseSumV, findMV, anyMV, eLet, eLet2, eCaseOpt, eCaseSum, eAny, eFind, eMap,
      liftGdhComp_litSize_eq, act_gPrim_litSize, liftBase_litSize_eq,
      finishAcceptGdhC_litSize, chooseInitRandC_litSize,
      findHonestC, chooseRespRandC, partnerC, qKJO, qK, qJ, qO, qHdr, isSomeE, natEq,
      smBase, smFgL, smRaw, smLog, smPows, smMk, smUpd,
      stPrin, stSpks, stOpks, stSess, stResps, stUsedO, stUsedN, stKyb, stRo, stAdv, stSecb, stMk, stUpd,
      peIkAPk, sbSpkPk, sbPqspkPk, seSid, seHdr, reSid, reHdr, reMk, reUpd, hdIkAPk, optBytesEq, getDBytes,
      rDrKey, rAccFresh, encEC, encKEM, consB, widenB, sBytes32, sDrKey96, ddhQ,
      qX25519, qX25519Base, qIsCanonical, qPow8, qSigVerify, qKemEncaps, qKemDecaps, qHkdfDerive96,
      litB, takeKB, dropB, lenB, eqB, u32OfNat, eqU32, v,
      compLitSize, exprLitSize, pqOpLitSize, List.length_nil, List.length_cons, List.length_replicate,
      act_F_X25519_length, Nat.add_zero, Nat.zero_add, ↓reduceIte, Bool.false_eq_true]
    have := bits_mono (Nat.min_le_left f.kOn S.N_dh)
    have := bits_mono (Nat.min_le_left f.kOn S.N_sess_tot)
    have : f.kOn.min S.N_dh = min f.kOn S.N_dh := rfl
    have : f.kOn.min S.N_sess_tot = min f.kOn S.N_sess_tot := rfl
    omega

theorem fgKeyInd1KeyGapDhKindAtomicProg_size_le_aux (S : Setup) (b : QueryBudget) :
    (fgKeyInd1KeyGapDhKindAtomicProg S b).size ≤ reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) := by
  let f := keyIndKFuelsOfBudget S b
  have := gdh1KeyKindInitC_size_le S b
  have := gdhKindRoArm_size_le S f
  have hFin : (gdh1KeyKindFinishC S b).size ≤ 200 * bits f.kOff + 250 * bits f.kOn + 21000 :=
    gdh1KeyKindFinishC_size_le S b
  obtain ⟨_, _, _, _, _, _, _, _⟩ := gdhNoFgLegs_size_le f.kOn
  obtain ⟨hSi, _, _⟩ := gdhSessLegs_size_le S f; have := hSi true; have := hSi false
  obtain ⟨_, _, _, _, _, _, _⟩ := keyIndPayExprs_size_le S (A := gdh1KeyActiveKindStateTy) S.N_send_opk S.N_opk
  obtain ⟨_, _, _, _, _, _, _⟩ := keyIndPayExprs_size_le S (A := gdh1KeyActiveKindStateTy) S.N_send_no_opk S.N_no_opk
  have hHdl : (gdh1KeyKindHandleC S b).size ≤ 8 * bits (avlHeightCap f.kAvl) + 320 * bits f.kFg + 2660 * bits f.kOn + 355000 := by
    unfold gdh1KeyKindHandleC; dsimp only
    rw [dispatchKeyIndQ_size_eq]
    have hv1 : (.v1 : Expr pqAtomicOps [gdh1KeyActiveKindStateTy, (pqKeyIndCodec S).Q] _).size = 1 := rfl
    have hA11 : (Comp.ret (I := pqSigAndDdhIface) (Γ := .unit :: [gdh1KeyActiveKindStateTy, (pqKeyIndCodec S).Q])
        (.pair (atomicRNoneE (S := S)) .v1)).size ≤ 20 := by
      simp only [atomicRNoneE, Comp.size, Expr.size, Expr.v1, pqAtomicOps, atomicPureOps]; omega
    have := liftSigDdhNoFgArm_size_le S (gdhKindInitPrinLeg f.kOn) (aop (.finVal S.N_id) .v0)
    have := liftSigDdhNoFgArm_size_le S (gdhWrapDelegNoFgLeg fun pa2 sm bSt u => wrapBase2 pa2 sm (corruptB f.kOn bSt u)) (aop (.finVal S.N_id) .v0)
    have := liftSigDdhNoFgArm_size_le S (gdhKindGenSpkLeg f.kOn) (finPairToNatE S.N_id S.N_recv .v0)
    have := liftSigDdhNoFgArm_size_le S (gdhKindGenOpkLeg f.kOn) (finTripleToNatE S.N_id S.N_recv S.N_opk .v0)
    have := liftSigDdhSessArm_size_le S (gdhKindInitiateSessLeg S f true) (initPayToNatE S.N_send_opk S .v0)
    have := liftSigDdhSessArm_size_le S (gdhKindInitiateSessLeg S f false) (initPayToNatE S.N_send_no_opk S .v0)
    have := liftSigDdhSessArm_size_le S (gdhKindAcceptOpkSessLeg S f) (accPayToNatE S.N_opk S .v0)
    have := liftSigDdhSessArm_size_le S (gdhKindAcceptNoOpkSessLeg S f) (accPayToNatE S.N_no_opk S .v0)
    have := liftSigDdhNoFgArm_size_le S (gdhWrapDelegNoFgLeg fun pa2 sm bSt sid => wrapBase2 pa2 sm (testB f.kOn bSt sid)) (finSidToNatExpr S .v0)
    have := liftSigDdhNoFgArm_size_le S (gdhWrapDelegNoFgLeg fun pa2 sm bSt sid => wrapBase2 pa2 sm (revealB f.kOn bSt sid)) (finSidToNatExpr S .v0)
    have := liftSigDdhNoFgArm_size_le S (gdhWrapDelegNoFgLeg fun pa2 sm bSt sk => wrapSim2 pa2 (registerGdhB sm bSt sk)) .v0
    have := liftSigDdhNoFgArm_size_le S (gdhWrapDelegNoFgLeg fun pa2 sm bSt x => wrapBase2 pa2 sm (revealSpkB f.kOn bSt x)) (finPairToNatE S.N_id S.N_recv .v0)
    dsimp only [f] at *; omega
  have hCostGe := stepCostBudget_ge_six_q_total_add_four S b
  have := bits_mono ((keyIndSentinel_le S b).trans ((by omega : _ ≤ 6 * b.q_total + 4).trans hCostGe))
  have : bits (activeSigBudget S b) ≤ bits (stepCostBudget S b) :=
    bits_mono ((by unfold activeSigBudget; have := Nat.min_le_right b.q_on b.q_total; omega : _ ≤ 6 * b.q_total + 4).trans hCostGe)
  have := bits_mono ((show f.kOn ≤ b.q_total from Nat.min_le_right _ _).trans ((by omega : _ ≤ 6 * b.q_total + 4).trans hCostGe))
  have := bits_mono ((show f.kOff ≤ b.q_total from Nat.min_le_right _ _).trans ((by omega : _ ≤ 6 * b.q_total + 4).trans hCostGe))
  have := bits_mono ((show f.kFg ≤ b.q_total from Nat.min_le_left _ _).trans ((by omega : _ ≤ 6 * b.q_total + 4).trans hCostGe))
  have := bits_avlHeightCap_le_stepCostBudget S b (k := f.kAvl) (by
    dsimp only [f, keyIndKFuelsOfBudget]; have := Nat.min_le_right b.q_ro b.q_total; have := Nat.min_le_right b.q_on b.q_total; omega)
  have hBud : 390000 ≤ reductionSizeBudget := by decide
  dsimp only [CostedReduction.size, fgKeyInd1KeyGapDhKindAtomicProg]; omega

end SizeBounds

end

end Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindGapDhBoundsArms

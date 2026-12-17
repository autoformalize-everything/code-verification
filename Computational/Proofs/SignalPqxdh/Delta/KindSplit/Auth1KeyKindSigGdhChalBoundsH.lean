/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LegacySpec.Pqxdh.Security.Auth.Headline -- proof-setup: allow-public-import
public import Computational.Proofs.IntermediateSpecs.ReductionDsl.TargetCodecs
public import Computational.Proofs.LegacySpec.Pqxdh.Security.CostedBudgets -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.Soundness -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SoundnessTwoClass -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.AtomicLift
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeHoist
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeProofs
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeGapDhProofs -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeyGapDhBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeySigBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeySigStepBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeySigWire
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeyGapDhSessionSplit -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhSessionSplit
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhProofs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhEvalEq
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostRo
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHRefine
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElimQueryBound
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSiggdhEq

/-!
# Direct `H.eval` Challenge Query Caps for `a1s2KindProgH` and `a1g2KindProgH`

Proves the `P`-free direct `H.eval` challenge-oracle query bounds for the hoisted shadow-indexed
one-key `Auth` `sig` (`a1s2KindProgH`) and `gdh` (`a1g2KindProgH`) programs:
1. `isSigChalQuery` cap `2 * min S.N_spk_tot S.N_recv`:
   `a1g2KindProgH_sigBounded`, `a1s2KindProgH_sigBounded`, `a1g2KindHandleH_of_init_sigBounded`, `a1g2RecvLike_sigBounded`.
2. `isDdhChalQuery` cap `authGdhQueryBudget S b`:
   `a1g2KindProgH_ddhBounded`, `a1s2KindProgH_ddhBounded`, `a1g2KindHandleH_of_init_ddhBounded`, `a1g2RecvLike_ddhBounded`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhChalBoundsH

open OracleSpec OracleComp
open _root_.ReductionDsl (Ty Var Expr Comp Env Sig Ops Iface GameCodec CostedReduction
  pqAtomicSig pqAtomicOps PB isGameQuery onGame handlerImpl findML findML_queryBound
  isQueryBoundP_of_imp isQueryBoundP_or_add)
open _root_.SignalPqxdh (Primitives CryptoWellFormedPrimitivesδ PrimBaseSpec Setup QueryBudget Bytes
  AuthQuery AuthAdversary BoundedAdv authSpec sigAndDdhSpec
  isSigChalQuery isDdhChalQuery isPrimQuery isAuthRoQuery isAuthRoRootQuery isAuthOnlineQuery
  isAuthSendQuery isAuthRecvQuery primQueryBudget authMaxWireLen authMaxMsgLen)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqGapDhIface pqSigAndDdhIface
  gapDhDdhOracle sigAndDdhOracle
  chalIfaceSigQueryWeight chalIfaceDdhQueryWeight chalIfacePrimQueryWeight B)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface authCodec)
open _root_.SignalPqxdh.Security (authGdhQueryBudget gdhPrimQueryBudget
  authChalIfaceSigQueryWeight authChalIfaceDdhQueryWeight authChalIfacePrimQueryWeight
  samplerZeroQueryWeight)
open _root_.SignalPqxdh.Security.ReductionDsl (fgPatchEntryTy authRespTy)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (liftBase)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp
  liftGdhComp_queries_sig liftGdhComp_queries_ddh sigChalQ_dsl)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs
  (Ext v letV bindV caseOptV caseSumV findMV anyMV mapMV eCaseOpt eCaseSum eFind eAny eMap
   natEq nat2Eq nat3Eq sidEq optU32Eq isSomeE sendGuardE kyberCheckE firstMsgADE slice32
   bytesEmpty zero32 optFst optSnd q4
   onBaseF corruptB genOpkB registerB fgRegisterC a1gInitPrin2C
   fgSimTy a1gParams2Ty a1g2StTy a1sStTy a1sRS sendQTy recvQTy patchKeyTy rootEntryTy
   fsBase fsL fsRootL fsRaw fsLog fsResp fsPows fsUpd emptySimE pa2Role pa2U pa2TS encEC encKEM
   stPrin stSpks stOpks stSess stUsedS stUsedO stUsedN stKyb stAdv stSecb stUpd
   peMk peSecIKA0 peIkAPk peSecIKAsign peCorrupted sbMk sbSpkSk sbSpkPk sbPqspkSk sbPqspkPk
   oeOpkSk oeOpkPk oeConsumed oeUpd buMk buIkB buSpkId buSpkB buSpkSig buOpkB buPqspkId buPqspkB
   buPqspkSig hdMk hdIkAPk hdEkAPk hdSpkId hdOpkId hdPqspkId hdKemCt pmHdr pmEphAPk pmPqMsg pmAeadCt
   seMk aNone aInitPrin aBundle aPk aSendFresh aSendUnfresh aRecvHonest aRecvUnfresh
   pkP1 pkP2 pkP3 pkP4 pkSs feDk reRk rePos reRk1 reCk
   a1sG a1sTp a1sTpk a1sFg a1sMk a1sBase a1sCaseAPa2 a1sDummyPa
   a1g2InitDsl a1sInit2Dsl fgInit2Dsl ddhEqC ddhEqOptC entryMatchesC
   mkSecretPosC mkPairPosC twoSideC twoSideOptC
   findHonestC resolveSigPkC koskBundleOkPowsC koskSenderOkPowsC lookupSpkSkC
   isAdvPowsC isGameSpkC isGameOpkC
   extractHC findHonestHC honestPeerHC isGameSpkHC isGameOpkHC koskBundleOkPowsHC resolveSigPkHC
   bundleLenOkE gdhChalW gdhWS
   isAuthSessionQ authAdv_sessionBound_on authAdv_gameBound)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiAuthSigDdh embedTy embedVal projVal
  embedVal_projVal embedEnv exprRename exprRename_eval compRename compRename_eval
  mapExpr mapExpr_eval mapComp mapComp_eval comp_queries_zero_of_zero tlAuthSigDdh
  compRename_queries mapComp_queries_le tlAuthSigDdh_sigW tlAuthSigDdh_ddhW tlAuthSigDdh_primW
  samplerZeroQueryWeight_eq authQenc_eq)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK
  (AuthKindFuels wk1 wk2 liftExpr1 liftExpr2 dispatchAuthQ authQueryAtomicTy authSendQAtomicTy
   authRecvQAtomicTy authRespAtomicTy aNoneAtomicE aDrKeyAtomicE aRootKdfAtomicE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
  (dispatchAuthQ_queries_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase
  (dispatchAuthQEval dispatchAuthQ_eval_qenc)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs
  (aop avlSearchResTy avlSearchB192C avlSearchPair32C avlInsertAtPathC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableCost
  (avlSearchB192C_queries avlSearchPair32C_queries avlInsertAtPathC_queries)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK
  (seqFgEntryTy seqRootEntryTy sessAuxLegTy fgAuthShadowAuxTy a1g2ShadowStTy a1s2ShadowStTy
   fgCoreOutTy auxFgSessE auxFgCtrE auxFgRoAvlE auxFgRootSessE auxFgRootCtrE auxFgRootRoAvlE
   auxRawAvlE fgAuxMkE auxSessSliceE auxPutSessSliceE emptyFgAuthShadowAuxE
   wk0 liftCs0 liftCs1 liftGdh0 liftGdh1 saFgSess saFgCtr saRootSess saRootCtr
   patchWithShadowC rootPatchWithShadowC sampleRootPair64LegC roParsedPrePosC fgSessScanC
   rootSessScanC simPrependLogE simPrependRawAndLogE simPrependFgAndLogE simPrependRootE
   fgRecvShadowC fgRecvShadowB a1gInitPrin2LegC fgCorruptLegC fgGenOpkLegC fgRegisterLegC
   a1gHaltGuard2E a1sIsFrozenE a1sCaseAPa2AtomicE a1sSimAtomicE a1sSigBAtomicE a1sPutSimSigBE
   fgCoreArm_initPrin fgCoreArm_corrupt fgCoreArm_genOPK fgCoreArm_recv fgCoreArm_roQuery
   fgCoreArm_revealDh fgCoreArm_registerKey a1gWrapCoreArm a1sDelegateCoreArm a1sWrapNonSendArm
   a1gArm_initPrin a1gArm_corrupt a1gArm_genOPK a1gArm_recv a1gArm_roQuery
   a1gArm_revealDh a1gArm_registerKey
   a1sArm_initPrin a1sArm_corrupt a1sArm_genOPK a1sArm_recv a1sArm_roQuery
   a1sArm_revealDh a1sArm_registerKey a1g2KindInit a1s2KindInit a1g2KindFinish a1s2KindFinish)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH
  (sendBundleOkB5E roRootBoth32E fgGenSpk2CH a1gGenSpk2CH a1gGenSpk2LegCH fgCoreArm_genSPKH
   a1gArm_genSPKH a1sArm_genSPKH fgSend2ShadowCH a1sSendCheckLegCH fgCoreArm_sendH
   a1gArm_sendH a1sArm_sendH fgCoreArm_roRootQueryH a1gArm_roRootQueryH a1sArm_roRootQueryH
   a1g2KindHandleH a1s2KindHandleH a1g2KindProgH a1s2KindProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostRo
  (fgCoreArm_roQuery_sig_eq rootSessScanAtomic_sig_eq rootSessScanAtomic_ddh_le
   a1gArm_roQuery_ddh_le a1sArm_roQuery_ddh_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn
  (a1gArm_initPrin_ddh_le a1gArm_corrupt_ddh_le a1gArm_genOPK_ddh_le a1gArm_recv_ddh_le
   a1gArm_revealDh_ddh_le a1gArm_registerKey_ddh_le
   a1sArm_initPrin_ddh_le a1sArm_corrupt_ddh_le a1sArm_genOPK_ddh_le a1sArm_recv_ddh_le
   a1sArm_revealDh_ddh_le a1sArm_registerKey_ddh_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCost
  (a1g2KindInit_sig_eq a1s2KindInit_sig_eq a1g2KindFinish_sig_eq a1s2KindFinish_sig_eq
   a1g2KindInit_ddh_eq a1s2KindInit_ddh_eq a1g2KindFinish_ddh_le a1s2KindFinish_ddh_eq
   handle_ddh_le_five_q_total)

set_option allowUnsafeReducibility true in
attribute [local reducible]
  _root_.SignalPqxdh.Costed.sigAndDdhOracle
  _root_.SignalPqxdh.LegacyCosted.sigAndDdhOracle

/-! ### Syntactic `sig` and `ddh` per-arm bounds -/

private theorem liftCs0_queries_any {out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqSigAndDdhIface [] out) (wq : pqAuthSigAndDdhIface.Tag → ℕ) :
    Comp.queries (I := pqAuthSigAndDdhIface) wq samplerZeroQueryWeight (liftCs0 (Γ := Γ) c) =
      (mapComp tlAuthSigDdh c).queries wq (fun _ => 0) :=
  compRename_queries (ξ := fun {_} => wk0 (Γ := Γ)) wq samplerZeroQueryWeight (mapComp tlAuthSigDdh c)

private theorem liftCs1_queries_any {a out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqSigAndDdhIface [a] out) (argE : Expr pqAtomicOps Γ (embedTy a))
    (wq : pqAuthSigAndDdhIface.Tag → ℕ) :
    Comp.queries (I := pqAuthSigAndDdhIface) wq samplerZeroQueryWeight (liftCs1 c argE) =
      (mapComp tlAuthSigDdh c).queries wq (fun _ => 0) :=
  (Nat.zero_add _).trans
    (compRename_queries (ξ := fun {_} => wk1 (Γ := Γ)) wq samplerZeroQueryWeight (mapComp tlAuthSigDdh c))

private theorem a1gWrapCoreArm_queries_any (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (stE : Expr pqAtomicOps Γ a1g2ShadowStTy) (core : Comp pqAtomicOps pqAuthSigAndDdhIface Γ fgCoreOutTy)
    (wq : pqAuthSigAndDdhIface.Tag → ℕ) :
    (a1gWrapCoreArm F stE core).queries wq samplerZeroQueryWeight = core.queries wq samplerZeroQueryWeight := by
  simp [a1gWrapCoreArm, Comp.queries, compRename_queries]

private theorem a1sDelegateCoreArm_queries_any (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (stE : Expr pqAtomicOps Γ a1s2ShadowStTy) (core : Comp pqAtomicOps pqAuthSigAndDdhIface Γ fgCoreOutTy)
    (wq : pqAuthSigAndDdhIface.Tag → ℕ) :
    (a1sDelegateCoreArm F stE core).queries wq samplerZeroQueryWeight = core.queries wq samplerZeroQueryWeight :=
        by
  simp [a1sDelegateCoreArm, Comp.queries, compRename_queries]

private theorem a1sWrapNonSendArm_queries_any (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (stE : Expr pqAtomicOps Γ a1s2ShadowStTy) (core : Comp pqAtomicOps pqAuthSigAndDdhIface Γ fgCoreOutTy)
    (wq : pqAuthSigAndDdhIface.Tag → ℕ) :
    (a1sWrapNonSendArm F stE core).queries wq samplerZeroQueryWeight = core.queries wq samplerZeroQueryWeight := by
  simp [a1sWrapNonSendArm, a1sDelegateCoreArm, Comp.queries, compRename_queries]

private theorem liftGdh_mapComp_sig_zero {Γ : List (Ty pqSig)} {out : Ty pqSig}
    (c : Comp pqxdhOps pqGapDhIface Γ out) :
    (mapComp tlAuthSigDdh (liftGdhComp c)).queries authChalIfaceSigQueryWeight (fun _ => 0) = 0 :=
  Nat.eq_zero_of_le_zero <| (mapComp_queries_le tlAuthSigDdh chalIfaceSigQueryWeight (fun _ => 0)
    authChalIfaceSigQueryWeight tlAuthSigDdh_sigW (liftGdhComp c)).trans (le_of_eq (liftGdhComp_queries_sig c))

private theorem liftGdh_mapComp_ddh_le {Γ : List (Ty pqSig)} {out : Ty pqSig}
    (c : Comp pqxdhOps pqGapDhIface Γ out) :
    (mapComp tlAuthSigDdh (liftGdhComp c)).queries authChalIfaceDdhQueryWeight (fun _ => 0) ≤
      c.queries gdhChalW gdhWS :=
  (mapComp_queries_le tlAuthSigDdh chalIfaceDdhQueryWeight (fun _ => 0)
    authChalIfaceDdhQueryWeight tlAuthSigDdh_ddhW (liftGdhComp c)).trans
    (le_of_eq (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.a1g_liftGdhComp_queries_ddh c))

private theorem liftGdh0_sig_zero {out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqGapDhIface [] out) :
    (liftGdh0 (Γ := Γ) c).queries authChalIfaceSigQueryWeight samplerZeroQueryWeight = 0 := by
  rw [liftGdh0, liftCs0_queries_any]
  exact liftGdh_mapComp_sig_zero c

private theorem liftGdh1_sig_zero {a out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqGapDhIface [a] out) (argE : Expr pqAtomicOps Γ (embedTy a)) :
    (liftGdh1 c argE).queries authChalIfaceSigQueryWeight samplerZeroQueryWeight = 0 := by
  rw [liftGdh1, liftCs1_queries_any]
  exact liftGdh_mapComp_sig_zero c

private theorem liftGdh0_ddh_le {out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqGapDhIface [] out) :
    (liftGdh0 (Γ := Γ) c).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ c.queries gdhChalW gdhWS :=
        by
  rw [liftGdh0, liftCs0_queries_any]
  exact liftGdh_mapComp_ddh_le c

private theorem liftGdh1_ddh_le {a out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqGapDhIface [a] out) (argE : Expr pqAtomicOps Γ (embedTy a)) :
    (liftGdh1 c argE).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ c.queries gdhChalW gdhWS := by
  rw [liftGdh1, liftCs1_queries_any]
  exact liftGdh_mapComp_ddh_le c

set_option linter.unusedSimpArgs false in
private theorem a1gGenSpk2LegCH_sig_ddh (F : AuthKindFuels) :
    (mapComp tlAuthSigDdh (a1gGenSpk2LegCH F)).queries authChalIfaceSigQueryWeight (fun _ => 0) ≤ 2 ∧
    (mapComp tlAuthSigDdh (a1gGenSpk2LegCH F)).queries authChalIfaceDdhQueryWeight (fun _ => 0) = 0 := by
  refine ⟨(mapComp_queries_le tlAuthSigDdh chalIfaceSigQueryWeight (fun _ => 0)
      authChalIfaceSigQueryWeight tlAuthSigDdh_sigW (a1gGenSpk2LegCH F)).trans ?_,
    Nat.eq_zero_of_le_zero ((mapComp_queries_le tlAuthSigDdh chalIfaceDdhQueryWeight (fun _ => 0)
      authChalIfaceDdhQueryWeight tlAuthSigDdh_ddhW (a1gGenSpk2LegCH F)).trans ?_)⟩ <;>
  simp [a1gGenSpk2LegCH, a1gGenSpk2CH, fgGenSpk2CH, liftGdhComp, sigChalQ_dsl,
    letV, bindV, caseOptV, Comp.letC, Comp.iteC, Comp.caseOptC,
    Comp.sampleBytes32C, Comp.sampleRandom64C, Comp.queryPrimC, Comp.queryChal,
    chalIfaceSigQueryWeight, chalIfaceDdhQueryWeight, Comp.queries]

theorem a1gArm_genSPKH_sig_le (F : AuthKindFuels) :
    (a1gArm_genSPKH F).queries authChalIfaceSigQueryWeight samplerZeroQueryWeight ≤ 2 := by
  unfold a1gArm_genSPKH fgCoreArm_genSPKH
  erw [a1gWrapCoreArm_queries_any]
  simp only [Comp.queries, Nat.zero_add, Nat.add_zero]
  rw [liftCs1_queries_any]
  exact (a1gGenSpk2LegCH_sig_ddh F).1

theorem a1sArm_genSPKH_sig_le (F : AuthKindFuels) :
    (a1sArm_genSPKH F).queries authChalIfaceSigQueryWeight samplerZeroQueryWeight ≤ 2 := by
  unfold a1sArm_genSPKH fgCoreArm_genSPKH
  erw [a1sWrapNonSendArm_queries_any]
  simp only [Comp.queries, Nat.zero_add, Nat.add_zero]
  rw [liftCs1_queries_any]
  exact (a1gGenSpk2LegCH_sig_ddh F).1

theorem a1gArm_genSPKH_ddh_le (F : AuthKindFuels) :
    (a1gArm_genSPKH F).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 0 := by
  unfold a1gArm_genSPKH fgCoreArm_genSPKH
  erw [a1gWrapCoreArm_queries_any]
  simp only [Comp.queries, Nat.zero_add, Nat.add_zero]
  rw [liftCs1_queries_any, (a1gGenSpk2LegCH_sig_ddh F).2]

theorem a1sArm_genSPKH_ddh_le (F : AuthKindFuels) :
    (a1sArm_genSPKH F).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 0 := by
  unfold a1sArm_genSPKH fgCoreArm_genSPKH
  erw [a1sWrapNonSendArm_queries_any]
  simp only [Comp.queries, Nat.zero_add, Nat.add_zero]
  rw [liftCs1_queries_any, (a1gGenSpk2LegCH_sig_ddh F).2]

private theorem fgCoreArm_roRootQueryH_sig_zero (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy)) (sigBE : Expr pqAtomicOps Γ .nat)
    (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy) (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))) :
    (fgCoreArm_roRootQueryH F simE sigBE auxE inpE).queries
      authChalIfaceSigQueryWeight samplerZeroQueryWeight = 0 := by
  let T0 : Ty pqAtomicSig := .prod (embedTy fgSimTy) (.prod .nat (.prod fgAuthShadowAuxTy
    (.prod (.prod (PB 32) (PB 32)) (.prod (_root_.ReductionDsl.B 32) (_root_.ReductionDsl.B 32)))))
  let PT : Ty pqAtomicSig := embedTy _root_.SignalPqxdh.Security.ReductionDsl.fgPosTy
  let RV : Ty pqAtomicSig := .prod (.prod (PB 32) (PB 32)) .nat
  have hPos := liftGdh1_sig_zero (Γ := T0 :: Γ) (mkSecretPosC (.var .vz)) (aop (.pbytesTakeK 32 32) (.snd
      (.fst (.snd (.snd (.snd .v0))))))
  have hS := avlSearchPair32C_queries (I := pqAuthSigAndDdhIface) authChalIfaceSigQueryWeight
      samplerZeroQueryWeight F.K_cap
    (Γ := PT :: T0 :: Γ) (V := RV) (auxFgRootRoAvlE (.fst (.snd (.snd .v1)))) (.snd (.snd (.snd (.snd .v1))))
  have hScan := rootSessScanAtomic_sig_eq F.K_on (Γ := avlSearchResTy RV :: PT :: T0 :: Γ)
    (.pair (.pair (aop (.pbytesTakeK 32 32) (.fst (.fst (.snd (.snd (.snd .v2)))))) .v1)
      (.pair (.caseOpt (.fst .v0) (.nat 0) (.add (.snd .v0) (.nat 1))) (auxFgRootSessE (.fst (.snd (.snd .v2))))))
  have hD := liftGdh0_sig_zero (Γ := embedTy (.opt seqRootEntryTy) :: avlSearchResTy RV :: PT :: T0 :: Γ)
      sampleRootPair64LegC
  have hI := avlInsertAtPathC_queries (I := pqAuthSigAndDdhIface) authChalIfaceSigQueryWeight
      samplerZeroQueryWeight F.K_cap
    (Γ := .prod (PB 32) (PB 32) :: embedTy (.opt seqRootEntryTy) :: avlSearchResTy RV :: PT :: T0 :: Γ)
    (auxFgRootRoAvlE (.fst (.snd (.snd .v4)))) (.snd .v2) (.snd (.snd (.snd (.snd .v4)))) (.pair .v0 (auxFgRootCtrE
        (.fst (.snd (.snd .v4)))))
  simp only [fgCoreArm_roRootQueryH, Comp.queries, hPos, hS, hScan, hD, hI]
  omega

theorem a1gArm_roRootQueryH_sig_eq (F : AuthKindFuels) :
    (a1gArm_roRootQueryH F).queries authChalIfaceSigQueryWeight samplerZeroQueryWeight = 0 := by
  unfold a1gArm_roRootQueryH
  erw [a1gWrapCoreArm_queries_any]
  exact fgCoreArm_roRootQueryH_sig_zero F _ _ _ _

theorem a1sArm_roRootQueryH_sig_eq (F : AuthKindFuels) :
    (a1sArm_roRootQueryH F).queries authChalIfaceSigQueryWeight samplerZeroQueryWeight = 0 := by
  unfold a1sArm_roRootQueryH
  erw [a1sWrapNonSendArm_queries_any]
  exact fgCoreArm_roRootQueryH_sig_zero F _ _ _ _

private theorem fgCoreArm_roRootQueryH_ddh_le (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy)) (sigBE : Expr pqAtomicOps Γ .nat)
    (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy) (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))) :
    (fgCoreArm_roRootQueryH F simE sigBE auxE inpE).queries
      authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ F.K_on := by
  let T0 : Ty pqAtomicSig := .prod (embedTy fgSimTy) (.prod .nat (.prod fgAuthShadowAuxTy
    (.prod (.prod (PB 32) (PB 32)) (.prod (_root_.ReductionDsl.B 32) (_root_.ReductionDsl.B 32)))))
  let PT : Ty pqAtomicSig := embedTy _root_.SignalPqxdh.Security.ReductionDsl.fgPosTy
  let RV : Ty pqAtomicSig := .prod (.prod (PB 32) (PB 32)) .nat
  have hPos : (liftGdh1 (Γ := T0 :: Γ) (mkSecretPosC (.var .vz)) (aop (.pbytesTakeK 32 32)
      (.snd (.fst (.snd (.snd (.snd .v0))))))).queries
      authChalIfaceDdhQueryWeight samplerZeroQueryWeight = 0 :=
    Nat.eq_zero_of_le_zero ((liftGdh1_ddh_le _ _).trans
        (by simp [mkSecretPosC, letV, bindV, Comp.letC, Comp.queryPrimC, gdhChalW, Comp.queries]))
  have hS := avlSearchPair32C_queries (I := pqAuthSigAndDdhIface) authChalIfaceDdhQueryWeight
      samplerZeroQueryWeight F.K_cap
    (Γ := PT :: T0 :: Γ) (V := RV) (auxFgRootRoAvlE (.fst (.snd (.snd .v1)))) (.snd (.snd (.snd (.snd .v1))))
  have hScan := rootSessScanAtomic_ddh_le F.K_on (Γ := avlSearchResTy RV :: PT :: T0 :: Γ)
    (.pair (.pair (aop (.pbytesTakeK 32 32) (.fst (.fst (.snd (.snd (.snd .v2)))))) .v1)
      (.pair (.caseOpt (.fst .v0) (.nat 0) (.add (.snd .v0) (.nat 1))) (auxFgRootSessE (.fst (.snd (.snd .v2))))))
  have hD : (liftGdh0 (Γ := embedTy (.opt seqRootEntryTy) :: avlSearchResTy RV :: PT :: T0 :: Γ)
      sampleRootPair64LegC).queries
      authChalIfaceDdhQueryWeight samplerZeroQueryWeight = 0 :=
    Nat.eq_zero_of_le_zero ((liftGdh0_ddh_le _).trans
        (by simp [sampleRootPair64LegC, bindV, Comp.sampleBytes32C, gdhWS, Comp.queries]))
  have hI := avlInsertAtPathC_queries (I := pqAuthSigAndDdhIface) authChalIfaceDdhQueryWeight
      samplerZeroQueryWeight F.K_cap
    (Γ := .prod (PB 32) (PB 32) :: embedTy (.opt seqRootEntryTy) :: avlSearchResTy RV :: PT :: T0 :: Γ)
    (auxFgRootRoAvlE (.fst (.snd (.snd .v4)))) (.snd .v2) (.snd (.snd (.snd (.snd .v4)))) (.pair .v0 (auxFgRootCtrE
        (.fst (.snd (.snd .v4)))))
  simp only [fgCoreArm_roRootQueryH, Comp.queries, hPos, hS, hD, hI] at hScan ⊢
  omega

theorem a1gArm_roRootQueryH_ddh_le (F : AuthKindFuels) :
    (a1gArm_roRootQueryH F).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ F.K_on := by
  unfold a1gArm_roRootQueryH
  erw [a1gWrapCoreArm_queries_any]
  exact fgCoreArm_roRootQueryH_ddh_le F _ _ _ _

theorem a1sArm_roRootQueryH_ddh_le (F : AuthKindFuels) :
    (a1sArm_roRootQueryH F).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ F.K_on := by
  unfold a1sArm_roRootQueryH
  erw [a1sWrapNonSendArm_queries_any]
  exact fgCoreArm_roRootQueryH_ddh_le F _ _ _ _

set_option linter.unusedSimpArgs false in
private theorem a1sSendCheckLegCH_sig_ddh_zero (S : Setup) (F : AuthKindFuels) :
    (mapComp tlAuthSigDdh (a1sSendCheckLegCH S F)).queries authChalIfaceSigQueryWeight (fun _ => 0) = 0 ∧
    (mapComp tlAuthSigDdh (a1sSendCheckLegCH S F)).queries authChalIfaceDdhQueryWeight (fun _ => 0) = 0 := by
  refine ⟨Nat.eq_zero_of_le_zero ((mapComp_queries_le tlAuthSigDdh chalIfaceSigQueryWeight (fun _ => 0)
      authChalIfaceSigQueryWeight tlAuthSigDdh_sigW (a1sSendCheckLegCH S F)).trans ?_),
    Nat.eq_zero_of_le_zero ((mapComp_queries_le tlAuthSigDdh chalIfaceDdhQueryWeight (fun _ => 0)
      authChalIfaceDdhQueryWeight tlAuthSigDdh_ddhW (a1sSendCheckLegCH S F)).trans ?_)⟩ <;>
  simp [a1sSendCheckLegCH, extractHC, honestPeerHC, findHonestHC, isAdvPowsC, isGameSpkHC, isGameOpkHC,
    liftBase, Comp.liftChal, letV, bindV, caseOptV, caseSumV, findMV, anyMV,
    Comp.letC, Comp.iteC, Comp.caseOptC, Comp.caseSumC, Comp.findBoundedM, Comp.anyBoundedM,
    Comp.queryPrim, Comp.queryPrimC, chalIfaceSigQueryWeight, chalIfaceDdhQueryWeight, Comp.queries]

set_option linter.unusedSimpArgs false in
private theorem fgSend2ShadowCH_ddh_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (fgSend2ShadowCH S F opk).queries gdhChalW gdhWS ≤ 5 * F.K_ro := by
  cases opk <;> {
    simp [fgSend2ShadowCH, patchWithShadowC, rootPatchWithShadowC,
      entryMatchesC, ddhEqOptC, ddhEqC, twoSideC, twoSideOptC, mkSecretPosC, mkPairPosC,
      findHonestHC, isGameSpkHC, isGameOpkHC, koskBundleOkPowsHC, resolveSigPkHC, lookupSpkSkC,
      isAdvPowsC, Comp.liftChal, letV, bindV, caseOptV, caseSumV, findMV, anyMV,
      Comp.letC, Comp.iteC, Comp.caseOptC, Comp.caseSumC, Comp.findBoundedM, Comp.anyBoundedM,
      Comp.sampleBytes32C, Comp.sampleDrKey96C, Comp.queryPrim, Comp.queryPrimC, Comp.queryChal,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Comp.queryDdh, gdhChalW, gdhWS, Comp.queries]
    omega
  }

theorem a1gArm_sendH_ddh_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (a1gArm_sendH S F opk).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 5 * F.K_ro := by
  unfold a1gArm_sendH fgCoreArm_sendH
  erw [a1gWrapCoreArm_queries_any]
  simp only [Comp.queries, Nat.zero_add, Nat.add_zero]
  exact (liftGdh1_ddh_le _ _).trans (fgSend2ShadowCH_ddh_le S F opk)

theorem a1sArm_sendH_ddh_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (a1sArm_sendH S F opk).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 5 * F.K_ro := by
  unfold a1sArm_sendH fgCoreArm_sendH
  simp only [Comp.queries, Nat.zero_max]
  rw [liftCs1_queries_any, (a1sSendCheckLegCH_sig_ddh_zero S F).2, Nat.zero_add]
  erw [a1sDelegateCoreArm_queries_any]
  simp only [Comp.queries, Nat.zero_add, Nat.add_zero]
  exact (liftGdh1_ddh_le _ _).trans (fgSend2ShadowCH_ddh_le S F opk)

theorem a1g2KindHandleH_ddhQueries_le (S : Setup) (b : QueryBudget) :
    (a1g2KindHandleH S b).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 5 * b.q_total := by
  let F := AuthKindFuels.ofBudget S b
  have hKro : F.K_ro ≤ b.q_total := AuthKindFuels.K_ro_le_q_total S b
  have hKon : F.K_on ≤ b.q_total := AuthKindFuels.K_on_le_q_total S b
  dsimp only [a1g2KindHandleH]
  exact dispatchAuthQ_queries_le .v1 (a1gArm_initPrin F) (a1gArm_corrupt F) (a1gArm_genSPKH F) (a1gArm_genOPK F)
    (a1gArm_sendH S F true) (a1gArm_sendH S F false) (a1gArm_recv S F true) (a1gArm_recv S F false)
    (a1gArm_roQuery F) (a1gArm_roRootQueryH F) (a1gArm_revealDh F) (a1gArm_registerKey F)
    authChalIfaceDdhQueryWeight samplerZeroQueryWeight
    ((a1gArm_initPrin_ddh_le F).trans (by omega)) ((a1gArm_corrupt_ddh_le F).trans (by omega))
    ((a1gArm_genSPKH_ddh_le F).trans (by omega)) ((a1gArm_genOPK_ddh_le F).trans (by omega))
    ((a1gArm_sendH_ddh_le S F true).trans (by omega)) ((a1gArm_sendH_ddh_le S F false).trans (by omega))
    ((a1gArm_recv_ddh_le S F true).trans (by omega)) ((a1gArm_recv_ddh_le S F false).trans (by omega))
    (handle_ddh_le_five_q_total S b ((a1gArm_roQuery_ddh_le F).trans (by dsimp only [F]; omega)))
    (handle_ddh_le_five_q_total S b ((a1gArm_roRootQueryH_ddh_le F).trans (by dsimp only [F]; omega)))
    ((a1gArm_revealDh_ddh_le F).trans (by omega)) ((a1gArm_registerKey_ddh_le F).trans (by omega))

theorem a1s2KindHandleH_ddhQueries_le (S : Setup) (b : QueryBudget) :
    (a1s2KindHandleH S b).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 5 * b.q_total := by
  let F := AuthKindFuels.ofBudget S b
  have hKro : F.K_ro ≤ b.q_total := AuthKindFuels.K_ro_le_q_total S b
  have hKon : F.K_on ≤ b.q_total := AuthKindFuels.K_on_le_q_total S b
  dsimp only [a1s2KindHandleH]
  exact dispatchAuthQ_queries_le .v1 (a1sArm_initPrin F) (a1sArm_corrupt F) (a1sArm_genSPKH F) (a1sArm_genOPK F)
    (a1sArm_sendH S F true) (a1sArm_sendH S F false) (a1sArm_recv S F true) (a1sArm_recv S F false)
    (a1sArm_roQuery F) (a1sArm_roRootQueryH F) (a1sArm_revealDh F) (a1sArm_registerKey F)
    authChalIfaceDdhQueryWeight samplerZeroQueryWeight
    ((a1sArm_initPrin_ddh_le F).trans (by omega)) ((a1sArm_corrupt_ddh_le F).trans (by omega))
    ((a1sArm_genSPKH_ddh_le F).trans (by omega)) ((a1sArm_genOPK_ddh_le F).trans (by omega))
    ((a1sArm_sendH_ddh_le S F true).trans (by omega)) ((a1sArm_sendH_ddh_le S F false).trans (by omega))
    ((a1sArm_recv_ddh_le S F true).trans (by omega)) ((a1sArm_recv_ddh_le S F false).trans (by omega))
    (handle_ddh_le_five_q_total S b ((a1sArm_roQuery_ddh_le F).trans (by dsimp only [F]; omega)))
    (handle_ddh_le_five_q_total S b ((a1sArm_roRootQueryH_ddh_le F).trans (by dsimp only [F]; omega)))
    ((a1sArm_revealDh_ddh_le F).trans (by omega)) ((a1sArm_registerKey_ddh_le F).trans (by omega))

/-! ### Decidability instances & target-interface weights -/

@[expose] def IsSigQ : (PrimBaseSpec + sigAndDdhSpec).Domain → Prop := fun q => isSigChalQuery q = true
@[expose] def IsDdhQ : (PrimBaseSpec + sigAndDdhSpec).Domain → Prop := fun q => isDdhChalQuery q = true
instance : DecidablePred IsSigQ := fun q => inferInstanceAs (Decidable (isSigChalQuery q = true))
instance : DecidablePred IsDdhQ := fun q => inferInstanceAs (Decidable (isDdhChalQuery q = true))

private def IsSigLegQ : (PrimBaseSpec + sigAndDdhOracle.spec).Domain → Prop := fun q => isSigChalQuery q = true
@[expose] def IsDdhLegQ : (PrimBaseSpec + sigAndDdhOracle.spec).Domain → Prop := fun q => isDdhChalQuery q = true
private instance : DecidablePred IsSigLegQ := fun q => inferInstanceAs (Decidable (isSigChalQuery q = true))
instance : DecidablePred IsDdhLegQ := fun q => inferInstanceAs (Decidable (isDdhChalQuery q = true))

private theorem pqAuthSigAndDdhIface_sigW_hw : ∀ (g : pqAuthSigAndDdhIface.Tag) x,
    IsSigQ (pqAuthSigAndDdhIface.enc g x) → 1 ≤ authChalIfaceSigQueryWeight g := by
  rintro (t | (m | ⟨⟩)) x hx <;> simp [IsSigQ, isSigChalQuery, authChalIfaceSigQueryWeight] at hx ⊢

private theorem pqAuthSigAndDdhIface_fwdU_sigBound (n : ℕ) : (pqAuthSigAndDdhIface.fwdU n).IsQueryBoundP IsSigQ 0 :=
    by
  change IsQueryBoundP (liftM (OracleSpec.query (spec := PrimBaseSpec + sigAndDdhSpec) (.inl (.inl n))) : _) _ _
  rw [isQueryBoundP_query_iff]
  simp [IsSigQ, isSigChalQuery]

private theorem pqAuthSigAndDdhIface_ddhW_hw : ∀ (g : pqAuthSigAndDdhIface.Tag) x,
    IsDdhQ (pqAuthSigAndDdhIface.enc g x) → 1 ≤ authChalIfaceDdhQueryWeight g := by
  rintro (t | (m | ⟨⟩)) x hx <;> simp [IsDdhQ, isDdhChalQuery, authChalIfaceDdhQueryWeight] at hx ⊢

private theorem pqAuthSigAndDdhIface_fwdU_ddhBound (n : ℕ) : (pqAuthSigAndDdhIface.fwdU n).IsQueryBoundP IsDdhQ 0 :=
    by
  change IsQueryBoundP (liftM (OracleSpec.query (spec := PrimBaseSpec + sigAndDdhSpec) (.inl (.inl n))) : _) _ _
  rw [isQueryBoundP_query_iff]
  simp [IsDdhQ, isDdhChalQuery]

private theorem legacySigDdh_sigW_hw : ∀ (g : pqSigAndDdhIface.Tag) x,
    IsSigLegQ (pqSigAndDdhIface.enc g x) → 1 ≤ chalIfaceSigQueryWeight g := by
  rintro (t | (m | ⟨⟩)) x hx <;>
    simp [IsSigLegQ, isSigChalQuery, pqSigAndDdhIface, _root_.SignalPqxdh.LegacyCosted.pqChalIface,
      sigAndDdhOracle, chalIfaceSigQueryWeight] at hx ⊢

private theorem legacySigDdh_fwdU_sigBound (n : ℕ) : (pqSigAndDdhIface.fwdU n).IsQueryBoundP IsSigLegQ 0 := by
  change IsQueryBoundP (liftM (OracleSpec.query (spec := PrimBaseSpec + sigAndDdhOracle.spec) (.inl (.inl n))) : _)
      _ _
  rw [isQueryBoundP_query_iff]
  simp [IsSigLegQ, isSigChalQuery]

private theorem legacySigDdh_ddhW_hw : ∀ (g : pqSigAndDdhIface.Tag) x,
    IsDdhLegQ (pqSigAndDdhIface.enc g x) → 1 ≤ chalIfaceDdhQueryWeight g := by
  rintro (t | (m | ⟨⟩)) x hx <;>
    simp [IsDdhLegQ, isDdhChalQuery, pqSigAndDdhIface, _root_.SignalPqxdh.LegacyCosted.pqChalIface,
      sigAndDdhOracle, chalIfaceDdhQueryWeight] at hx ⊢

private theorem legacySigDdh_fwdU_ddhBound (n : ℕ) : (pqSigAndDdhIface.fwdU n).IsQueryBoundP IsDdhLegQ 0 := by
  change IsQueryBoundP (liftM (OracleSpec.query (spec := PrimBaseSpec + sigAndDdhOracle.spec) (.inl (.inl n))) : _)
      _ _
  rw [isQueryBoundP_query_iff]
  simp [IsDdhLegQ, isDdhChalQuery]

theorem atomicComp_sigZero {Γ : List (Ty pqAtomicSig)} {τ : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ τ)
    (hc : c.queries authChalIfaceSigQueryWeight samplerZeroQueryWeight = 0) (ρ : Env Γ) :
    (c.eval ρ).IsQueryBoundP IsSigQ 0 :=
  (c.queryBound_eval IsSigQ authChalIfaceSigQueryWeight samplerZeroQueryWeight
    pqAuthSigAndDdhIface_sigW_hw pqAuthSigAndDdhIface_fwdU_sigBound ρ).mono (le_of_eq hc)

private theorem atomicComp_ddhBound {Γ : List (Ty pqAtomicSig)} {τ : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ τ) {K : ℕ}
    (hc : c.queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ K) (ρ : Env Γ) :
    (c.eval ρ).IsQueryBoundP IsDdhQ K :=
  (c.queryBound_eval IsDdhQ authChalIfaceDdhQueryWeight samplerZeroQueryWeight
    pqAuthSigAndDdhIface_ddhW_hw pqAuthSigAndDdhIface_fwdU_ddhBound ρ).mono hc

private theorem atomicComp_ddhZero {Γ : List (Ty pqAtomicSig)} {τ : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ τ)
    (hc : c.queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight = 0) (ρ : Env Γ) :
    (c.eval ρ).IsQueryBoundP IsDdhQ 0 :=
  atomicComp_ddhBound c (le_of_eq hc) ρ

private theorem legacyComp_sigBound {Γ : List (Ty pqSig)} {τ : Ty pqSig}
    (c : Comp pqxdhOps pqSigAndDdhIface Γ τ) {K : ℕ}
    (hc : c.queries chalIfaceSigQueryWeight _root_.SignalPqxdh.LegacyCosted.samplerZeroQueryWeight ≤
        K) (ρ : Env Γ) :
    (c.eval ρ).IsQueryBoundP IsSigLegQ K :=
  (c.queryBound_eval IsSigLegQ chalIfaceSigQueryWeight _root_.SignalPqxdh.LegacyCosted.samplerZeroQueryWeight
    legacySigDdh_sigW_hw legacySigDdh_fwdU_sigBound ρ).mono hc

private theorem legacyComp_ddhBound {Γ : List (Ty pqSig)} {τ : Ty pqSig}
    (c : Comp pqxdhOps pqSigAndDdhIface Γ τ) {K : ℕ}
    (hc : c.queries chalIfaceDdhQueryWeight _root_.SignalPqxdh.LegacyCosted.samplerZeroQueryWeight ≤
        K) (ρ : Env Γ) :
    (c.eval ρ).IsQueryBoundP IsDdhLegQ K :=
  (c.queryBound_eval IsDdhLegQ chalIfaceDdhQueryWeight _root_.SignalPqxdh.LegacyCosted.samplerZeroQueryWeight
    legacySigDdh_ddhW_hw legacySigDdh_fwdU_ddhBound ρ).mono hc

private theorem legacyGdh_ddhBound {Γ : List (Ty pqSig)} {τ : Ty pqSig}
    (c : Comp pqxdhOps pqGapDhIface Γ τ) {K : ℕ} (hc : c.queries gdhChalW gdhWS ≤ K) (ρ : Env Γ) :
    ((liftGdhComp c).eval ρ).IsQueryBoundP IsDdhLegQ K := by
  refine legacyComp_ddhBound (liftGdhComp c) ?_ ρ
  have h2 : chalIfaceDdhQueryWeight = _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.wDdh1Key := by
    funext g; rcases g with _ | (_ | ⟨⟩) <;> rfl
  change (liftGdhComp c).queries chalIfaceDdhQueryWeight
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.wsZero1Key ≤ K
  rw [h2, _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.a1g_liftGdhComp_queries_ddh]
  exact hc

/-! ### Compositional `StepQPost` combinators -/

@[expose] def StepQPost {ι : Type} {Sp : OracleSpec ι} {α : Type}
    (P : ι → Prop) [DecidablePred P] (oa : OracleComp Sp α) (k : ℕ) (Post : α → Prop) : Prop :=
  oa.IsQueryBoundP P k ∧ ∀ a ∈ support oa, Post a

theorem stepQPost_ret {Sg : Sig} {O : Ops Sg} {ι : Type} {Sp : OracleSpec ι}
    {I : Iface Sg Sp} {P : ι → Prop} [DecidablePred P] {Γ : List (Ty Sg)} {τ : Ty Sg}
    (e : Expr O Γ τ) (ρ : Env Γ) {k : ℕ} {Post : τ.denote → Prop} (h : Post (e.eval ρ)) :
    StepQPost P ((Comp.ret (I := I) e).eval ρ) k Post := by
  refine ⟨by simp [Comp.eval], fun a ha => ?_⟩
  simp only [Comp.eval, support_pure, Set.mem_singleton_iff] at ha
  subst ha
  exact h

theorem stepQPost_let {Sg : Sig} {O : Ops Sg} {ι : Type} {Sp : OracleSpec ι}
    {I : Iface Sg Sp} {P : ι → Prop} [DecidablePred P] {Γ : List (Ty Sg)} {α τ : Ty Sg}
    (e : Expr O Γ α) (d : Comp O I (α :: Γ) τ) (ρ : Env Γ) {k : ℕ} {Post : τ.denote → Prop}
    (hd : StepQPost P (d.eval (.cons (e.eval ρ) ρ)) k Post) :
    StepQPost P ((Comp.bind (.ret e) d).eval ρ) k Post := by
  simpa only [Comp.eval, pure_bind] using hd

theorem stepQPost_bind {Sg : Sig} {O : Ops Sg} {ι : Type} {Sp : OracleSpec ι}
    {I : Iface Sg Sp} {P : ι → Prop} [DecidablePred P] {Γ : List (Ty Sg)} {α τ : Ty Sg}
    (c : Comp O I Γ α) (d : Comp O I (α :: Γ) τ) (ρ : Env Γ)
    {k1 k2 k : ℕ} {Mid : α.denote → Prop} {Post : τ.denote → Prop}
    (hc : StepQPost P (c.eval ρ) k1 Mid)
    (hd : ∀ x, Mid x → StepQPost P (d.eval (.cons x ρ)) k2 Post) (hk : k1 + k2 ≤ k) :
    StepQPost P ((Comp.bind c d).eval ρ) k Post := by
  dsimp only [Comp.eval]
  refine ⟨(isQueryBoundP_bind hc.1 fun x hx => (hd x (hc.2 x hx)).1).mono hk, fun y hy => ?_⟩
  rw [mem_support_bind_iff] at hy
  obtain ⟨x, hx, hy⟩ := hy
  exact (hd x (hc.2 x hx)).2 y hy

theorem stepQPost_bind0 {Sg : Sig} {O : Ops Sg} {ι : Type} {Sp : OracleSpec ι}
    {I : Iface Sg Sp} {P : ι → Prop} [DecidablePred P] {Γ : List (Ty Sg)} {α τ : Ty Sg}
    (c : Comp O I Γ α) (d : Comp O I (α :: Γ) τ) (ρ : Env Γ) {k : ℕ} {Post : τ.denote → Prop}
    (hc : (c.eval ρ).IsQueryBoundP P 0) (hd : ∀ x, StepQPost P (d.eval (.cons x ρ)) k Post) :
    StepQPost P ((Comp.bind c d).eval ρ) k Post :=
  stepQPost_bind c d ρ ⟨hc, fun _ _ => trivial⟩ (fun x _ => hd x) (Nat.zero_add k).le

theorem stepQPost_ite {Sg : Sig} {O : Ops Sg} {ι : Type} {Sp : OracleSpec ι}
    {I : Iface Sg Sp} {P : ι → Prop} [DecidablePred P] {Γ : List (Ty Sg)} {τ : Ty Sg}
    (b : Expr O Γ .bool) (t f : Comp O I Γ τ) (ρ : Env Γ) {k : ℕ} {Post : τ.denote → Prop}
    (ht : StepQPost P (t.eval ρ) k Post) (hf : StepQPost P (f.eval ρ) k Post) :
    StepQPost P ((Comp.ite b t f).eval ρ) k Post := by
  dsimp only [Comp.eval]; split <;> assumption

private theorem stepQPost_caseOpt {Sg : Sig} {O : Ops Sg} {ι : Type} {Sp : OracleSpec ι}
    {I : Iface Sg Sp} {P : ι → Prop} [DecidablePred P] {Γ : List (Ty Sg)} {α τ : Ty Sg}
    (e : Expr O Γ (.opt α)) (n : Comp O I Γ τ) (s : Comp O I (α :: Γ) τ) (ρ : Env Γ)
    {k : ℕ} {Post : τ.denote → Prop}
    (hn : StepQPost P (n.eval ρ) k Post) (hs : ∀ x, StepQPost P (s.eval (.cons x ρ)) k Post) :
    StepQPost P ((Comp.caseOpt e n s).eval ρ) k Post := by
  dsimp only [Comp.eval]
  cases e.eval ρ with | none => exact hn | some x => exact hs x

private theorem stepQPost_caseSum_v0 {Sg : Sig} {O : Ops Sg} {ι : Type} {Sp : OracleSpec ι}
    {I : Iface Sg Sp} {P : ι → Prop} [DecidablePred P] {Γ : List (Ty Sg)} {α β τ : Ty Sg}
    (res : (Ty.sum α β).denote) (l : Comp O I (α :: .sum α β :: Γ) τ) (r : Comp O I (β :: .sum α β :: Γ) τ)
    (ρ : Env Γ) {k : ℕ} {Post : τ.denote → Prop}
    (hl : ∀ x, res = Sum.inl x → StepQPost P (l.eval (.cons x (.cons res ρ))) k Post)
    (hr : ∀ y, res = Sum.inr y → StepQPost P (r.eval (.cons y (.cons res ρ))) k Post) :
    StepQPost P ((Comp.caseSum .v0 l r).eval (.cons res ρ)) k Post := by
  dsimp only [Comp.eval, Expr.eval, Expr.v0, Env.get]
  cases res with | inl x => exact hl x rfl | inr y => exact hr y rfl

private theorem stepQPost_findM {Sg : Sig} {O : Ops Sg} {ι : Type} {Sp : OracleSpec ι}
    {I : Iface Sg Sp} {P : ι → Prop} [DecidablePred P] {Γ : List (Ty Sg)} {α : Ty Sg}
    (K c0 k : ℕ) (l : Expr O Γ (.list α)) (p : Comp O I (α :: Γ) .bool) (ρ : Env Γ)
    (hp : ∀ x, (p.eval (.cons x ρ)).IsQueryBoundP P c0) (hk : ((l.eval ρ).take K).length * c0 ≤ k) :
    StepQPost P ((Comp.findM K l p).eval ρ) k (fun _ => True) :=
  ⟨(findML_queryBound (P := P) (k := c0) (fun x => p.eval (.cons x ρ)) hp ((l.eval ρ).take K)).mono hk, fun _ _ =>
      trivial⟩

private theorem stepQPost_map {ι : Type} {Sp : OracleSpec ι} {α β : Type}
    {P : ι → Prop} [DecidablePred P] (f : α → β) {oa : OracleComp Sp α} {k : ℕ}
    {PostA : α → Prop} {PostB : β → Prop} (h : StepQPost P oa k PostA) (hf : ∀ a, PostA a → PostB (f a)) :
    StepQPost P (f <$> oa) k PostB := by
  refine ⟨?_, fun b hb => ?_⟩
  · rw [map_eq_bind_pure_comp]
    exact (isQueryBoundP_bind h.1 fun a _ => isQueryBoundP_pure P (f a) 0).mono (by omega)
  · rw [support_map, Set.mem_image] at hb
    obtain ⟨a, ha, rfl⟩ := hb
    exact hf a (h.2 a ha)

private theorem stepQPost_bind_sig0 {Γ : List (Ty pqAtomicSig)} {α τ : Ty pqAtomicSig}
    {c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ α} {d : Comp pqAtomicOps pqAuthSigAndDdhIface (α :: Γ) τ}
    {ρ : Env Γ} {k : ℕ} {Post : τ.denote → Prop}
    (hc : c.queries authChalIfaceSigQueryWeight samplerZeroQueryWeight = 0)
    (hd : ∀ x, StepQPost IsSigQ (d.eval (.cons x ρ)) k Post) :
    StepQPost IsSigQ ((Comp.bind c d).eval ρ) k Post :=
  stepQPost_bind0 c d ρ (atomicComp_sigZero c hc ρ) hd

private theorem stepQPost_bind_ddh0 {Γ : List (Ty pqAtomicSig)} {α τ : Ty pqAtomicSig}
    {c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ α} {d : Comp pqAtomicOps pqAuthSigAndDdhIface (α :: Γ) τ}
    {ρ : Env Γ} {k : ℕ} {Post : τ.denote → Prop}
    (hc : c.queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight = 0)
    (hd : ∀ x, StepQPost IsDdhQ (d.eval (.cons x ρ)) k Post) :
    StepQPost IsDdhQ ((Comp.bind c d).eval ρ) k Post :=
  stepQPost_bind0 c d ρ (atomicComp_ddhZero c hc ρ) hd

/-! ### Bridge between legacy `sigAndDdhOracle.spec` and atomic `sigAndDdhSpec` -/

private theorem mem_support_comp_bind_ret {Sg : Sig} {O : Ops Sg} {ι : Type} {Sp : OracleSpec ι}
    {I : Iface Sg Sp} {Γ : List (Ty Sg)} {α β : Ty Sg}
    (c : Comp O I Γ α) (e : Expr O (α :: Γ) β) (ρ : Env Γ) {p : β.denote}
    (hp : p ∈ support ((Comp.bind c (.ret e)).eval ρ)) :
    ∃ r0 ∈ support (c.eval ρ), p = e.eval (.cons r0 ρ) := by
  change p ∈ support (c.eval ρ >>= fun r0 => pure (e.eval (.cons r0 ρ))) at hp
  rw [mem_support_bind_iff] at hp
  obtain ⟨r0, hr0, hp⟩ := hp
  simp only [support_pure, Set.mem_singleton_iff] at hp
  exact ⟨r0, hr0, hp⟩

private theorem mem_support_comp_bind {Sg : Sig} {O : Ops Sg} {ι : Type} {Sp : OracleSpec ι}
    {I : Iface Sg Sp} {Γ : List (Ty Sg)} {α β : Ty Sg}
    (c : Comp O I Γ α) (d : Comp O I (α :: Γ) β) (ρ : Env Γ) {p : β.denote}
    (hp : p ∈ support ((Comp.bind c d).eval ρ)) :
    ∃ r0 ∈ support (c.eval ρ), p ∈ support (d.eval (.cons r0 ρ)) := by
  change p ∈ support (c.eval ρ >>= fun r0 => d.eval (.cons r0 ρ)) at hp
  rwa [mem_support_bind_iff] at hp

private theorem mapComp_tlAuthSigDdh_eval_nil {a out : Ty pqSig}
    (c : Comp pqxdhOps pqSigAndDdhIface [a] out)
    (hc : c.queries (fun _ => 0) _root_.SignalPqxdh.LegacyCosted.samplerZeroQueryWeight = 0)
    (x : (embedTy a).denote) :
    (mapComp tlAuthSigDdh c).eval (.cons x .nil) = embedVal out <$> c.eval (.cons (projVal a x) .nil) := by
  have hEnv : (Env.cons x .nil : Env [embedTy a]) = embedEnv (.cons (projVal a x) .nil) := by
    simp [embedEnv, embedVal_projVal]
  erw [hEnv, mapComp_eval tlAuthSigDdh c hc (.cons (projVal a x) .nil)]

private theorem liftCs1_eval_local {a out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqSigAndDdhIface [a] out) (argE : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) :
    (liftCs1 c argE).eval ρ = embedVal out <$> c.eval (.cons (projVal a (argE.eval ρ)) .nil) := by
  simp only [liftCs1, Comp.eval, pure_bind]
  erw [compRename_eval (mapComp tlAuthSigDdh c) wk1 (.cons (argE.eval ρ) .nil) (.cons (argE.eval ρ) ρ)
    (fun {x} w => by cases w with | zero => rfl | succ u => nomatch u)]
  exact mapComp_tlAuthSigDdh_eval_nil c (comp_queries_zero_of_zero (fun _ => rfl) c) (argE.eval ρ)

private theorem stepQPost_liftCs1_sig {a out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqSigAndDdhIface [a] out) (argE : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ)
    {k : ℕ} {PostLeg : out.denote → Prop} {Post : (embedTy out).denote → Prop}
    (hc : StepQPost IsSigLegQ (c.eval (.cons (projVal a (argE.eval ρ)) .nil)) k PostLeg)
    (hPost : ∀ v, PostLeg v → Post (embedVal out v)) :
    StepQPost IsSigQ ((liftCs1 c argE).eval ρ) k Post := by
  rw [liftCs1_eval_local]
  exact stepQPost_map (embedVal out) hc hPost

theorem stepQPost_liftCs1_ddh {a out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqSigAndDdhIface [a] out) (argE : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ)
    {k : ℕ} {PostLeg : out.denote → Prop} {Post : (embedTy out).denote → Prop}
    (hc : StepQPost IsDdhLegQ (c.eval (.cons (projVal a (argE.eval ρ)) .nil)) k PostLeg)
    (hPost : ∀ v, PostLeg v → Post (embedVal out v)) :
    StepQPost IsDdhQ ((liftCs1 c argE).eval ρ) k Post := by
  rw [liftCs1_eval_local]
  exact stepQPost_map (embedVal out) hc hPost

private theorem liftExpr2_eval_local {a b c : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqxdhOps [a, b] c) (arg0 : Expr pqAtomicOps Γ (embedTy a))
    (arg1 : Expr pqAtomicOps Γ (embedTy b)) (ρ : Env Γ) :
    (liftExpr2 e arg0 arg1).eval ρ =
      embedVal c (e.eval (.cons (projVal a (arg0.eval ρ)) (.cons (projVal b (arg1.eval ρ)) .nil))) := by
  simp only [liftExpr2, Expr.eval]
  rw [exprRename_eval arg0 Var.succ ρ (.cons (arg1.eval ρ) ρ) (fun _ => rfl)]
  rw [exprRename_eval (mapExpr e) wk2 (.cons (arg0.eval ρ) (.cons (arg1.eval ρ) .nil))
    (.cons (arg0.eval ρ) (.cons (arg1.eval ρ) ρ))
    (fun v => by cases v with | zero => rfl | succ w => cases w with | zero => rfl | succ u => cases u)]
  conv_lhs => rw [← embedVal_projVal a (arg0.eval ρ), ← embedVal_projVal b (arg1.eval ρ)]
  exact mapExpr_eval e (.cons (projVal a (arg0.eval ρ)) (.cons (projVal b (arg1.eval ρ)) .nil))

/-! ### Part 1: Direct `isSigChalQuery` potential bounds -/

@[expose] def StepSigPot {α : Type} (pot : α → ℕ)
    (oa : OracleComp (PrimBaseSpec + sigAndDdhSpec) α) (n : ℕ) : Prop :=
  ∃ k ≤ n, oa.IsQueryBoundP IsSigQ k ∧ ∀ a ∈ support oa, pot a ≤ n - k

theorem stepSigPot_of_qPost {α : Type} {pot : α → ℕ}
    {oa : OracleComp (PrimBaseSpec + sigAndDdhSpec) α} {n : ℕ}
    (h : StepQPost IsSigQ oa 0 (fun a => pot a ≤ n)) : StepSigPot pot oa n :=
  ⟨0, Nat.zero_le n, h.1, fun a ha => by simpa using h.2 a ha⟩

private theorem stepSigPot_map {α β : Type} {potA : α → ℕ} {potB : β → ℕ}
    (f : α → β) (hf : ∀ a, potB (f a) ≤ potA a)
    {oa : OracleComp (PrimBaseSpec + sigAndDdhSpec) α} {n : ℕ} (h : StepSigPot potA oa n) :
    StepSigPot potB (f <$> oa) n := by
  obtain ⟨k, hk, hq, hs⟩ := h
  obtain ⟨hq', hs'⟩ :=
      stepQPost_map f (P := IsSigQ) (PostB := fun b => potB b ≤ n - k) ⟨hq, hs⟩ (fun a ha => (hf a).trans ha)
  exact ⟨k, hk, hq', hs'⟩

private theorem stepQPost_bind_pure {ι : Type} {Sp : OracleSpec ι} {α β : Type}
    {P : ι → Prop} [DecidablePred P] (f : α → β) {oa : OracleComp Sp α} {k : ℕ}
    {PostA : α → Prop} {PostB : β → Prop} (h : StepQPost P oa k PostA) (hf : ∀ a, PostA a → PostB (f a)) :
    StepQPost P (oa >>= fun a => pure (f a)) k PostB := by
  refine ⟨(isQueryBoundP_bind h.1 fun a _ => isQueryBoundP_pure P (f a) 0).mono (by omega), fun b hb => ?_⟩
  rw [mem_support_bind_iff] at hb
  obtain ⟨a, ha, hb⟩ := hb
  simp only [support_pure, Set.mem_singleton_iff] at hb
  subst hb
  exact hf a (h.2 a ha)

private theorem stepSigPot_bind_pure {α β : Type} {potA : α → ℕ} {potB : β → ℕ}
    {oa : OracleComp (PrimBaseSpec + sigAndDdhSpec) α} (f : α → β)
    (hf : ∀ a, potB (f a) ≤ potA a) {n : ℕ} (h : StepSigPot potA oa n) :
    StepSigPot potB (oa >>= fun a => pure (f a)) n := by
  obtain ⟨k, hk, hq, hs⟩ := h
  obtain ⟨hq', hs'⟩ :=
      stepQPost_bind_pure f (P := IsSigQ) (PostB := fun b => potB b ≤ n - k) ⟨hq, hs⟩ (fun a ha => (hf a).trans ha)
  exact ⟨k, hk, hq', hs'⟩

private theorem simulateQ_handlerImpl_sigPot {S : Setup} {σ : Ty pqAtomicSig}
    (pot : σ.denote → ℕ)
    (hnd : Comp pqAtomicOps pqAuthSigAndDdhIface [σ, (authCodec S).Q] (.prod (authCodec S).R σ))
    (hStep : ∀ s t, StepSigPot (fun p => pot p.2)
      (hnd.eval (.cons s (.cons ((authCodec S).qenc t) .nil))) (pot s))
    {α : Type} (oa : OracleComp (unifSpec + authSpec S) α) :
    ∀ s : σ.denote,
      ((simulateQ (handlerImpl (I := pqAuthSigAndDdhIface) (C := authCodec S) hnd) oa).run s).IsQueryBoundP
        IsSigQ (pot s) := by
  induction oa using OracleComp.inductionOn with
  | pure _ =>
      intro s
      simp [simulateQ_pure]
  | query_bind q mx ih =>
    intro s
    rw [simulateQ_query_bind, StateT.run_bind]
    rcases q with u | t
    · have h1 : (((handlerImpl (I := pqAuthSigAndDdhIface) (C := authCodec S) hnd) (.inl u)).run s).IsQueryBoundP
        IsSigQ 0 := by
        simpa [handlerImpl] using isQueryBoundP_bind (n := 0) (m := 0) (pqAuthSigAndDdhIface_fwdU_sigBound u)
          (fun a _ => isQueryBoundP_pure IsSigQ (a, s) 0)
      refine (isQueryBoundP_bind (m := pot s) h1 fun p hp => ?_).mono (by omega)
      simp only [handlerImpl, StateT.lift, StateT.run, mem_support_bind_iff, support_pure,
          Set.mem_singleton_iff] at hp
      obtain ⟨_, _, rfl⟩ := hp
      exact ih _ s
    · obtain ⟨k, hk_le, hqk, hsupp⟩ := hStep s t
      have h1 : (((handlerImpl (I := pqAuthSigAndDdhIface) (C := authCodec S) hnd) (.inr t)).run s).IsQueryBoundP
          IsSigQ k := by
        simpa [handlerImpl] using isQueryBoundP_bind (n := k) (m := 0) hqk
          (fun p _ => isQueryBoundP_pure IsSigQ ((authCodec S).rdec t p.1, p.2) 0)
      refine (isQueryBoundP_bind (m := pot s - k) h1 fun q0 hq0 => ?_).mono (by omega)
      simp only [handlerImpl, StateT.run, StateT.mk, mem_support_bind_iff, support_pure,
          Set.mem_singleton_iff] at hq0
      obtain ⟨p, hp, rfl⟩ := hq0
      exact (ih _ p.2).mono (hsupp p hp)

private theorem sigBounded_of_step {S : Setup} {σ rIn out : Ty pqAtomicSig}
    (pot : σ.denote → ℕ)
    (init : Comp pqAtomicOps pqAuthSigAndDdhIface [rIn] (.prod .unit σ))
    (handle : Comp pqAtomicOps pqAuthSigAndDdhIface [σ, (authCodec S).Q] (.prod (authCodec S).R σ))
    (finish : Comp pqAtomicOps pqAuthSigAndDdhIface [σ, .bool] out)
    (hInitSig : init.queries authChalIfaceSigQueryWeight samplerZeroQueryWeight = 0)
    (hFinSig : finish.queries authChalIfaceSigQueryWeight samplerZeroQueryWeight = 0)
    (x : rIn.denote) (N : ℕ)
    (hInitPot : ∀ p ∈ support (init.eval (.cons x .nil)), pot p.2 ≤ N)
    (hStep : ∀ (s : σ.denote) (t : AuthQuery S), StepSigPot (fun p => pot p.2)
      (handle.eval (.cons s (.cons ((authCodec S).qenc t) .nil))) (pot s))
    (A : OracleComp (unifSpec + authSpec S) Bool) :
    IsQueryBoundP (spec := PrimBaseSpec + sigAndDdhSpec)
      (({ σ := σ, init := init, handle := handle, finish := finish :
          CostedReduction pqAtomicOps pqAuthSigAndDdhIface (authSpec S) (authCodec S) rIn .unit .bool out }).eval
              (fun _ => A) x)
      (fun q => isSigChalQuery q = true) N := by
  change IsQueryBoundP _ IsSigQ _
  unfold CostedReduction.eval CostedReduction.impl
  refine (isQueryBoundP_bind (n := 0) (m := N) (atomicComp_sigZero _ hInitSig (.cons x .nil)) fun p hp =>
      ?_).mono (by omega)
  refine (isQueryBoundP_bind (n := N) (m := 0)
    ((simulateQ_handlerImpl_sigPot (S := S) pot handle hStep A p.2).mono (hInitPot p hp))
    fun q _ => atomicComp_sigZero _ hFinSig (.cons q.2 (.cons q.1 .nil))).mono (by omega)

private theorem a1gGenSpk2LegCH_sigPot (F : AuthKindFuels)
    (inp : (Ty.prod a1gParams2Ty (.prod fgSimTy (.prod .nat (.prod .nat .nat)))).denote) :
    StepSigPot (fun r => 2 * r.2.2) ((a1gGenSpk2LegCH F).eval (.cons inp .nil)) (2 * inp.2.2.1) := by
  unfold a1gGenSpk2LegCH
  dsimp only [letV, Comp.letC, Comp.iteC, Comp.eval]
  simp only [pure_bind]
  split
  · unfold a1gGenSpk2CH
    dsimp only [letV, caseOptV, Comp.letC, Comp.iteC, Comp.caseOptC, Comp.eval]
    simp only [pure_bind]
    split
    · exact ⟨0, Nat.zero_le _, by simp, fun r hr => by simp [Expr.eval, v] at hr; subst hr; exact le_rfl⟩
    · split
      · exact ⟨0, Nat.zero_le _, by simp, fun r hr => by simp [Expr.eval, v] at hr; subst hr; exact le_rfl⟩
      · rename_i uE _
        split
        · exact ⟨0, Nat.zero_le _, by simp, fun r hr => by simp [Expr.eval, v] at hr; subst hr; exact le_rfl⟩
        · rename_i hZ
          let n0 : ℕ := inp.2.2.1
          have hNe : n0 ≠ 0 := by
            change ¬ (decide (n0 = 0) = true) at hZ
            simpa using hZ
          refine ⟨2, show 2 ≤ 2 * n0 by omega, legacyComp_sigBound _ ?_ _, fun out hout => ?_⟩
          · simp [bindV, sigChalQ_dsl, Comp.sampleBytes32C, Comp.sampleRandom64C, Comp.queryPrimC,
              _root_.SignalPqxdh.LegacyCosted.samplerZeroQueryWeight, chalIfaceSigQueryWeight, Comp.queries]
          · simp only [bindV, Comp.eval, pure_bind, mem_support_bind_iff, support_pure,
              Set.mem_singleton_iff] at hout
            rcases hout with ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
            change 2 * (n0 - 1) ≤ 2 * n0 - 2
            omega
  · refine ⟨0, Nat.zero_le _, legacyComp_sigBound _ ?_ _, fun out hout => ?_⟩
    · have hW2 : chalIfaceSigQueryWeight = _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.wSig1Key := by
        funext g; rcases g with _ | (_ | ⟨⟩) <;> rfl
      simp only [bindV, Comp.queries, Nat.add_zero]
      change (liftGdhComp _).queries chalIfaceSigQueryWeight
          _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.wsZero1Key ≤ 0
      rw [hW2]
      exact le_of_eq (liftGdhComp_queries_sig _)
    · simp only [bindV, Comp.eval, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hout
      rcases hout with ⟨_, _, rfl⟩
      exact le_rfl

private theorem fgCoreArm_genSPKH_sigPot (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (paE : Expr pqAtomicOps Γ (embedTy a1gParams2Ty)) (simE : Expr pqAtomicOps Γ (embedTy fgSimTy))
    (sigBE : Expr pqAtomicOps Γ .nat) (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (xE : Expr pqAtomicOps Γ (.prod .nat .nat)) (ρ : Env Γ) :
    StepSigPot (fun r => 2 * r.2.1.2) ((fgCoreArm_genSPKH F paE simE sigBE auxE xE).eval ρ) (2 * sigBE.eval ρ) :=
        by
  unfold fgCoreArm_genSPKH
  dsimp only [Comp.eval]
  rw [pure_bind, liftCs1_eval_local]
  have hSigB : (projVal (.prod a1gParams2Ty (.prod fgSimTy (.prod .nat (.prod .nat .nat))))
      ((Expr.pair (exprRename Var.succ paE) (.pair (exprRename Var.succ simE)
        (.pair (exprRename Var.succ sigBE) (exprRename Var.succ xE)))).eval (.cons (auxE.eval ρ) ρ))).2.2.1 =
            sigBE.eval ρ :=
    exprRename_eval sigBE Var.succ ρ (.cons (auxE.eval ρ) ρ) (fun _ => rfl)
  rw [← hSigB]
  refine stepSigPot_bind_pure (potA := fun (x : (embedTy (authRespTy.prod (fgSimTy.prod .nat))).denote) =>
      2 * x.2.2) _
    (fun _ => ?_) (stepSigPot_map (potA := fun (r : (authRespTy.prod (fgSimTy.prod .nat)).denote) => 2 * r.2.2) _
      (fun _ => ?_) (a1gGenSpk2LegCH_sigPot F _))
  · dsimp only [Expr.eval, Env.get, Expr.v0, Expr.v1]
    exact le_rfl
  · dsimp only [embedVal]
    exact le_rfl

private theorem fgCoreArm_roQuery_sigPot (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy)) (sigBE : Expr pqAtomicOps Γ .nat)
    (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy) (secE : Expr pqAtomicOps Γ (PB 192)) (ρ : Env Γ) :
    StepSigPot (fun r => 2 * r.2.1.2) ((fgCoreArm_roQuery F simE sigBE auxE secE).eval ρ) (2 * sigBE.eval ρ) := by
  refine stepSigPot_of_qPost ?_
  unfold fgCoreArm_roQuery
  refine stepQPost_let _ _ ρ <| stepQPost_bind_sig0 (liftGdh1_sig_zero _ _) fun _ =>
    stepQPost_caseOpt _ _ _ _
      (stepQPost_bind_sig0 (avlSearchB192C_queries _ _ _ _ _) fun _ =>
        stepQPost_caseOpt _ _ _ _
          (stepQPost_bind_sig0 (liftGdh0_sig_zero _) fun _ =>
            stepQPost_bind_sig0 (avlInsertAtPathC_queries _ _ _ _ _ _ _) fun _ => stepQPost_ret _ _ le_rfl)
          (fun _ => stepQPost_ret _ _ le_rfl))
      (fun _ => stepQPost_bind_sig0 (avlSearchB192C_queries _ _ _ _ _) fun _ =>
        stepQPost_bind_sig0 (liftGdh1_sig_zero _ _) fun _ =>
          stepQPost_caseOpt _ _ _ _
            (stepQPost_caseOpt _ _ _ _
              (stepQPost_bind_sig0 (liftGdh0_sig_zero _) fun _ =>
                stepQPost_bind_sig0 (avlInsertAtPathC_queries _ _ _ _ _ _ _) fun _ => stepQPost_ret _ _ le_rfl)
              (fun _ => stepQPost_ret _ _ le_rfl))
            (fun _ => stepQPost_ret _ _ le_rfl))

private theorem fgCoreArm_roRootQueryH_sigPot (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy)) (sigBE : Expr pqAtomicOps Γ .nat)
    (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy) (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))) (ρ : Env Γ) :
    StepSigPot (fun r => 2 * r.2.1.2) ((fgCoreArm_roRootQueryH F simE sigBE auxE inpE).eval ρ) (2 * sigBE.eval ρ) :=
        by
  refine stepSigPot_of_qPost ?_
  unfold fgCoreArm_roRootQueryH
  refine stepQPost_let _ _ ρ <|
    stepQPost_bind_sig0 (by dsimp only [Comp.queries]; rw [liftGdh1_sig_zero]; rfl) fun _ =>
    stepQPost_bind_sig0 (avlSearchPair32C_queries _ _ _ _ _) fun _ =>
    stepQPost_bind_sig0 (by dsimp only [Comp.queries]; rw [liftGdh1_sig_zero]; rfl) fun _ =>
    stepQPost_caseOpt _ _ _ _
      (stepQPost_caseOpt _ _ _ _
        (stepQPost_bind_sig0 (liftGdh0_sig_zero _) fun _ =>
          stepQPost_bind_sig0 (avlInsertAtPathC_queries _ _ _ _ _ _ _) fun _ => stepQPost_ret _ _ le_rfl)
        (fun _ => stepQPost_ret _ _ le_rfl))
      (fun _ => stepQPost_ret _ _ le_rfl)

private theorem a1gWrapCoreArm_sigPot (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (stE : Expr pqAtomicOps Γ a1g2ShadowStTy) (core : Comp pqAtomicOps pqAuthSigAndDdhIface Γ fgCoreOutTy) (ρ : Env
        Γ)
    (hCore : StepSigPot (fun r => 2 * r.2.1.2) (core.eval ρ) (2 * (stE.eval ρ).1.2)) :
    StepSigPot (fun p => 2 * p.2.1.2) ((a1gWrapCoreArm F stE core).eval ρ) (2 * (stE.eval ρ).1.2) := by
  unfold a1gWrapCoreArm
  dsimp only [Comp.eval]
  split
  · exact ⟨0, Nat.zero_le _,
      by simp, fun p hp => by simp only [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact le_rfl⟩
  · rw [pure_bind, compRename_eval core Var.succ ρ (.cons ((stE.pair .unit).eval ρ) ρ) (fun _ => rfl)]
    refine stepSigPot_bind_pure (potA := fun (r : fgCoreOutTy.denote) => 2 * r.2.1.2) _ (fun _ => ?_) hCore
    dsimp only [Expr.eval, Env.get, Expr.v0, Expr.v1]
    exact le_rfl

private theorem a1sPutSimSigB_sigB {Γ : List (Ty pqAtomicSig)}
    (sLegE : Expr pqAtomicOps Γ (embedTy a1sStTy)) (simSigBE : Expr pqAtomicOps Γ (.prod (embedTy fgSimTy) .nat))
        (ρ : Env Γ) :
    ((a1sPutSimSigBE sLegE simSigBE).eval ρ).1.2 = (simSigBE.eval ρ).2 := by
  unfold a1sPutSimSigBE
  rw [liftExpr2_eval_local]
  rfl

private theorem a1sPutSimSigB_sim {Γ : List (Ty pqAtomicSig)}
    (sLegE : Expr pqAtomicOps Γ (embedTy a1sStTy)) (simSigBE : Expr pqAtomicOps Γ (.prod (embedTy fgSimTy) .nat))
        (ρ : Env Γ) :
    ((a1sPutSimSigBE sLegE simSigBE).eval ρ).1.1.2 = (simSigBE.eval ρ).1 := by
  unfold a1sPutSimSigBE
  rw [liftExpr2_eval_local]
  dsimp only [a1sMk, a1sG, Expr.eval, Env.get, Var.vz, Var.vs]
  exact embedVal_projVal fgSimTy (simSigBE.eval ρ).1

private theorem a1sDelegateCoreArm_sigPot (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (stE : Expr pqAtomicOps Γ a1s2ShadowStTy) (core : Comp pqAtomicOps pqAuthSigAndDdhIface Γ fgCoreOutTy) (ρ : Env
        Γ)
    (hCore : StepSigPot (fun r => 2 * r.2.1.2) (core.eval ρ) (2 * (stE.eval ρ).1.1.2)) :
    StepSigPot (fun p => 2 * p.2.1.1.2) ((a1sDelegateCoreArm F stE core).eval ρ) (2 * (stE.eval ρ).1.1.2) := by
  unfold a1sDelegateCoreArm
  dsimp only [Comp.eval]
  split
  · exact ⟨0, Nat.zero_le _,
      by simp, fun p hp => by simp only [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact le_rfl⟩
  · rw [pure_bind, compRename_eval core Var.succ ρ (.cons ((stE.pair .unit).eval ρ) ρ) (fun _ => rfl)]
    refine stepSigPot_bind_pure (potA := fun r => 2 * r.2.1.2) _ (fun r => ?_) hCore
    dsimp only [Expr.eval]
    rw [a1sPutSimSigB_sigB]
    exact le_rfl

private theorem a1sWrapNonSendArm_sigPot (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (stE : Expr pqAtomicOps Γ a1s2ShadowStTy) (core : Comp pqAtomicOps pqAuthSigAndDdhIface Γ fgCoreOutTy) (ρ : Env
        Γ)
    (hCore : StepSigPot (fun r => 2 * r.2.1.2) (core.eval ρ) (2 * (stE.eval ρ).1.1.2)) :
    StepSigPot (fun p => 2 * p.2.1.1.2) ((a1sWrapNonSendArm F stE core).eval ρ) (2 * (stE.eval ρ).1.1.2) := by
  unfold a1sWrapNonSendArm
  dsimp only [Comp.eval]
  split
  · exact ⟨0, Nat.zero_le _,
      by simp, fun p hp => by simp only [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact le_rfl⟩
  · exact a1sDelegateCoreArm_sigPot F stE core ρ hCore

private theorem core_simple_sigPot {a : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqGapDhIface [a] (authRespTy.prod fgSimTy))
    (sigBE : Expr pqAtomicOps Γ .nat) (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (argE : Expr pqAtomicOps (.prod .nat fgAuthShadowAuxTy :: Γ) (embedTy a)) (ρ : Env Γ) :
    StepSigPot (fun r : fgCoreOutTy.denote => 2 * r.2.1.2)
      ((Comp.bind (.ret (.pair sigBE auxE)) (.bind (liftGdh1 c argE)
        (.ret (.pair (.fst .v0) (.pair (.pair (.snd .v0) (.fst .v1)) (.snd .v1)))))).eval ρ) (2 * sigBE.eval ρ) :=
  stepSigPot_of_qPost <| stepQPost_let _ _ ρ <| stepQPost_bind_sig0 (liftGdh1_sig_zero c argE) fun _ =>
      stepQPost_ret _ _ le_rfl

private theorem core_sess_sigPot {a : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqGapDhIface [a] (authRespTy.prod (fgSimTy.prod sessAuxLegTy)))
    (sigBE : Expr pqAtomicOps Γ .nat) (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (argE : Expr pqAtomicOps (.prod .nat fgAuthShadowAuxTy :: Γ) (embedTy a)) (ρ : Env Γ) :
    StepSigPot (fun r : fgCoreOutTy.denote => 2 * r.2.1.2)
      ((Comp.bind (.ret (.pair sigBE auxE)) (.bind (liftGdh1 c argE)
        (.ret (.pair (.fst .v0) (.pair (.pair (.fst (.snd .v0)) (.fst .v1))
          (auxPutSessSliceE (.snd .v1) (.snd (.snd .v0)))))))).eval ρ) (2 * sigBE.eval ρ) :=
  stepSigPot_of_qPost <| stepQPost_let _ _ ρ <| stepQPost_bind_sig0 (liftGdh1_sig_zero c argE) fun _ =>
      stepQPost_ret _ _ le_rfl

private theorem a1sSendCheckLegCH_preserve_st (S : Setup) (F : AuthKindFuels)
    (inp : (Ty.prod a1sStTy sendQTy).denote) :
    ∀ out ∈ support ((a1sSendCheckLegCH S F).eval (.cons inp .nil)), ∀ rL, out = .inl rL → rL.2.1 = inp.1.1 := by
  intro out hout rL hEq
  subst hEq
  unfold a1sSendCheckLegCH at hout
  simp only [letV, bindV, Comp.letC, Comp.iteC, Comp.eval, pure_bind, mem_support_bind_iff] at hout
  obtain ⟨_, _, hout⟩ := hout
  split at hout <;> simp only [support_pure, Set.mem_singleton_iff] at hout
  · injection hout with hPair
    subst hPair
    rfl
  · nomatch hout

private theorem a1sSendCheckLegCH_embed_hit
    (ρ : Env [authSendQAtomicTy, a1s2ShadowStTy, authQueryAtomicTy])
    {out : (Ty.sum a1sRS .unit).denote}
    (hOut : ∀ rL, out = .inl rL → rL.2.1 = (projVal a1sStTy (ρ.get (.vs .vz)).1).1)
    {rL : (embedTy a1sRS).denote} (hEq : embedVal (.sum a1sRS .unit) out = Sum.inl rL) :
    rL.2.1 = (ρ.get (.vs .vz)).1.1 := by
  rcases out with legHit | _
  · injection hEq with hHit
    subst hHit
    have hPr := hOut legHit rfl
    change embedVal _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.a1gStTy legHit.2.1 = _
    rw [hPr]
    exact congrArg Prod.fst (embedVal_projVal a1sStTy (ρ.get (.vs .vz)).1)
  · nomatch hEq

private theorem a1sArm_sendH_sigPot (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (ρ : Env [authSendQAtomicTy, a1s2ShadowStTy, authQueryAtomicTy]) :
    StepSigPot (fun p => 2 * p.2.1.1.2) ((a1sArm_sendH S F opk).eval ρ) (2 * (ρ.get (.vs .vz)).1.1.2) := by
  refine stepSigPot_of_qPost ?_
  unfold a1sArm_sendH
  refine stepQPost_ite _ _ _ ρ (stepQPost_ret _ _ le_rfl) ?_
  have hChk : StepQPost IsSigQ ((liftCs1 (a1sSendCheckLegCH S F) (.pair (.fst .v1) .v0)).eval ρ) 0
      (fun res => ∀ rL, res = Sum.inl rL → rL.2.1 = (ρ.get (.vs .vz)).1.1) :=
    stepQPost_liftCs1_sig (a1sSendCheckLegCH S F) (.pair (.fst .v1) .v0) ρ
      ⟨legacyComp_sigBound _ (le_of_eq (by
        simp [a1sSendCheckLegCH, extractHC, honestPeerHC, findHonestHC, liftBase,
          letV, bindV, findMV, Comp.letC, Comp.iteC, Comp.findBoundedM, Comp.queryPrim,
          chalIfaceSigQueryWeight, Comp.queries])) _, a1sSendCheckLegCH_preserve_st S F _⟩
      (fun _ hOut _ hEq => a1sSendCheckLegCH_embed_hit ρ hOut hEq)
  refine stepQPost_bind _ _ ρ hChk (fun res hres => stepQPost_caseSum_v0 res _ _ ρ
    (fun rL hEq => stepQPost_ret _ _ (by change 2 * rL.2.1.2 ≤ _; rw [hres rL hEq]))
    (fun uR _ => ?_)) (Nat.zero_add 0).le
  obtain ⟨_, _, _, hs⟩ := a1sDelegateCoreArm_sigPot F .v3
    (fgCoreArm_sendH S F opk (a1sCaseAPa2AtomicE (.fst .v3)) (a1sSimAtomicE (.fst .v3))
      (a1sSigBAtomicE (.fst .v3)) (.snd .v3) .v2)
    (.cons uR (.cons res ρ)) (core_sess_sigPot (fgSend2ShadowCH S F opk) _ _ _ _)
  exact ⟨atomicComp_sigZero _ (by
    rw [a1sDelegateCoreArm_queries_any]
    dsimp only [fgCoreArm_sendH, Comp.queries]
    rw [Nat.zero_add, Nat.add_zero]
    exact liftGdh1_sig_zero _ _) _,
    fun p hp => (hs p hp).trans (Nat.sub_le _ _)⟩

private theorem a1g2KindHandleH_sigPot (S : Setup) (b : QueryBudget) (s : a1g2ShadowStTy.denote) (t : AuthQuery S)
    :
    StepSigPot (fun p => 2 * p.2.1.2)
      ((a1g2KindHandleH S b).eval (.cons s (.cons ((authCodec S).qenc t) .nil))) (2 * s.1.2) := by
  let F := AuthKindFuels.ofBudget S b
  change StepSigPot (fun p =>
      2 * p.2.1.2) ((a1g2KindHandleH S b).eval (.cons s (.cons (_root_.SignalPqxdh.Costed.authQenc t) .nil))) _
  dsimp only [a1g2KindHandleH]
  rw [dispatchAuthQ_eval_qenc .v1 (.cons s (.cons (_root_.SignalPqxdh.Costed.authQenc t) .nil)) t rfl]
  cases t <;>
    dsimp only [dispatchAuthQEval, _root_.SignalPqxdh.Costed.authQenc,
      a1gArm_initPrin, fgCoreArm_initPrin, a1gArm_corrupt, fgCoreArm_corrupt, a1gArm_genSPKH,
      a1gArm_genOPK, fgCoreArm_genOPK, a1gArm_sendH, fgCoreArm_sendH, a1gArm_recv, fgCoreArm_recv,
      a1gArm_roQuery, a1gArm_roRootQueryH, a1gArm_revealDh, fgCoreArm_revealDh, a1gArm_registerKey,
          fgCoreArm_registerKey] <;>
    refine a1gWrapCoreArm_sigPot F .v1 _ _ ?_
  · exact core_simple_sigPot (a1gInitPrin2LegC F) _ _ _ _
  · exact core_simple_sigPot (fgCorruptLegC F) _ _ _ _
  · exact fgCoreArm_genSPKH_sigPot F _ _ _ _ _ _
  · exact core_simple_sigPot (fgGenOpkLegC F) _ _ _ _
  · exact core_sess_sigPot (fgSend2ShadowCH S F true) _ _ _ _
  · exact core_sess_sigPot (fgSend2ShadowCH S F false) _ _ _ _
  · exact core_sess_sigPot (fgRecvShadowB S F true) _ _ _ _
  · exact core_sess_sigPot (fgRecvShadowB S F false) _ _ _ _
  · exact fgCoreArm_roQuery_sigPot F _ _ _ _ _
  · exact fgCoreArm_roRootQueryH_sigPot F _ _ _ _ _
  · exact stepSigPot_of_qPost (stepQPost_ret _ _ le_rfl)
  · exact core_simple_sigPot fgRegisterLegC _ _ _ _

theorem a1g2KindHandleH_of_init_sigBounded (S : Setup) (b : QueryBudget)
    (init : Comp pqAtomicOps pqAuthSigAndDdhIface [.prod (PB 32) (PB 32)] (.prod .unit a1g2ShadowStTy))
    (hInitSig : init.queries authChalIfaceSigQueryWeight samplerZeroQueryWeight = 0)
    (hInitPot : ∀ (uv : Bytes × Bytes), ∀ p ∈ support (init.eval (.cons uv .nil)),
      2 * p.2.1.2 ≤ 2 * min S.N_spk_tot S.N_recv)
    (A : BoundedAdv (AuthAdversary S) b) (U V : Bytes) :
    let prog : CostedReduction pqAtomicOps pqAuthSigAndDdhIface (authSpec S) (authCodec S)
      (.prod (PB 32) (PB 32)) .unit .bool (PB 32) :=
      { σ := a1g2ShadowStTy, init := init, handle := a1g2KindHandleH S b, finish := a1g2KindFinish S b }
    IsQueryBoundP (spec := PrimBaseSpec + sigAndDdhSpec) (prog.eval (fun _ => A.1.run) (U, V))
      (fun q => isSigChalQuery q = true) (2 * min S.N_spk_tot S.N_recv) :=
  sigBounded_of_step (fun s : a1g2ShadowStTy.denote => 2 * s.1.2)
    init (a1g2KindHandleH S b) (a1g2KindFinish S b)
    hInitSig (a1g2KindFinish_sig_eq S b) (U, V) (2 * min S.N_spk_tot S.N_recv)
    (hInitPot (U, V)) (a1g2KindHandleH_sigPot S b) A.1.run

theorem a1g2KindProgH_sigBounded (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (U V : Bytes) :
    IsQueryBoundP (spec := PrimBaseSpec + sigAndDdhSpec)
      ((a1g2KindProgH S b).eval (fun _ => A.1.run) (U, V))
      (fun q => isSigChalQuery q = true) (2 * min S.N_spk_tot S.N_recv) :=
  a1g2KindHandleH_of_init_sigBounded S b (a1g2KindInit S b) (a1g2KindInit_sig_eq S b)
    (fun uv p hp => by
      obtain ⟨r0, hr0, rfl⟩ := mem_support_comp_bind_ret _ _ _ hp
      rw [mapComp_tlAuthSigDdh_eval_nil (a1g2InitDsl S b.q_total) (comp_queries_zero_of_zero (fun _ => rfl) _) uv,
        support_map, Set.mem_image] at hr0
      obtain ⟨r1, hr1, rfl⟩ := hr0
      obtain ⟨_, _, rfl⟩ := mem_support_comp_bind_ret _ _ _ hr1
      change 2 * min b.q_total (min S.N_spk_tot S.N_recv) ≤ _
      have := Nat.min_le_right b.q_total (min S.N_spk_tot S.N_recv)
      omega)
    A U V

private theorem a1s2KindHandleH_sigPot (S : Setup) (b : QueryBudget) (s : a1s2ShadowStTy.denote) (t : AuthQuery S)
    :
    StepSigPot (fun p => 2 * p.2.1.1.2)
      ((a1s2KindHandleH S b).eval (.cons s (.cons ((authCodec S).qenc t) .nil))) (2 * s.1.1.2) := by
  let F := AuthKindFuels.ofBudget S b
  change StepSigPot (fun p =>
      2 * p.2.1.1.2) ((a1s2KindHandleH S b).eval (.cons s (.cons (_root_.SignalPqxdh.Costed.authQenc t) .nil))) _
  dsimp only [a1s2KindHandleH]
  rw [dispatchAuthQ_eval_qenc .v1 (.cons s (.cons (_root_.SignalPqxdh.Costed.authQenc t) .nil)) t rfl]
  cases t <;>
    dsimp only [dispatchAuthQEval, _root_.SignalPqxdh.Costed.authQenc,
      a1sArm_initPrin, fgCoreArm_initPrin, a1sArm_corrupt, fgCoreArm_corrupt, a1sArm_genSPKH,
      a1sArm_genOPK, fgCoreArm_genOPK, a1sArm_recv, fgCoreArm_recv, a1sArm_roQuery,
      a1sArm_roRootQueryH, a1sArm_revealDh, fgCoreArm_revealDh, a1sArm_registerKey, fgCoreArm_registerKey,
      a1sSimAtomicE, a1sSigBAtomicE]
  · exact a1sWrapNonSendArm_sigPot F .v1 _ _ (core_simple_sigPot (a1gInitPrin2LegC F) _ _ _ _)
  · exact a1sWrapNonSendArm_sigPot F .v1 _ _ (core_simple_sigPot (fgCorruptLegC F) _ _ _ _)
  · exact a1sWrapNonSendArm_sigPot F .v1 _ _ (fgCoreArm_genSPKH_sigPot F _ _ _ _ _ _)
  · exact a1sWrapNonSendArm_sigPot F .v1 _ _ (core_simple_sigPot (fgGenOpkLegC F) _ _ _ _)
  · exact a1sArm_sendH_sigPot S F true _
  · exact a1sArm_sendH_sigPot S F false _
  · exact a1sWrapNonSendArm_sigPot F .v1 _ _ (core_sess_sigPot (fgRecvShadowB S F true) _ _ _ _)
  · exact a1sWrapNonSendArm_sigPot F .v1 _ _ (core_sess_sigPot (fgRecvShadowB S F false) _ _ _ _)
  · exact a1sWrapNonSendArm_sigPot F .v1 _ _ (fgCoreArm_roQuery_sigPot F _ _ _ _ _)
  · exact a1sWrapNonSendArm_sigPot F .v1 _ _ (fgCoreArm_roRootQueryH_sigPot F _ _ _ _ _)
  · exact a1sWrapNonSendArm_sigPot F .v1 _ _ (stepSigPot_of_qPost (stepQPost_ret _ _ le_rfl))
  · exact a1sWrapNonSendArm_sigPot F .v1 _ _ (core_simple_sigPot fgRegisterLegC _ _ _ _)

theorem a1s2KindProgH_sigBounded (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (pk : Bytes) :
    IsQueryBoundP (spec := PrimBaseSpec + sigAndDdhSpec)
      ((a1s2KindProgH S b).eval (fun _ => A.1.run) pk)
      (fun q => isSigChalQuery q = true) (2 * min S.N_spk_tot S.N_recv) :=
  sigBounded_of_step (fun s : a1s2ShadowStTy.denote => 2 * s.1.1.2)
    (a1s2KindInit S b) (a1s2KindHandleH S b) a1s2KindFinish
    (a1s2KindInit_sig_eq S b) a1s2KindFinish_sig_eq pk (2 * min S.N_spk_tot S.N_recv)
    (fun p hp => by
      obtain ⟨r0, hr0, rfl⟩ := mem_support_comp_bind_ret _ _ _ hp
      rw [mapComp_tlAuthSigDdh_eval_nil (a1sInit2Dsl S b.q_total) (comp_queries_zero_of_zero (fun _ => rfl) _) pk,
        support_map, Set.mem_image] at hr0
      obtain ⟨r1, hr1, rfl⟩ := hr0
      obtain ⟨_, _, hr1⟩ := mem_support_comp_bind _ _ _ hr1
      obtain ⟨_, _, hr1⟩ := mem_support_comp_bind _ _ _ hr1
      obtain ⟨_, _, rfl⟩ := mem_support_comp_bind_ret _ _ _ hr1
      change 2 * min b.q_total (min S.N_spk_tot S.N_recv) ≤ _
      have := Nat.min_le_right b.q_total (min S.N_spk_tot S.N_recv)
      omega)
    (a1s2KindHandleH_sigPot S b) A.1.run

theorem a1g2RecvLike_sigBounded (S : Setup) (b : QueryBudget) (extraTy : Ty pqAtomicSig)
    (init : Comp pqAtomicOps pqAuthSigAndDdhIface [.prod (PB 32) (PB 32)] (.prod .unit
        (.prod a1g2ShadowStTy extraTy)))
    (handle : Comp pqAtomicOps pqAuthSigAndDdhIface [.prod a1g2ShadowStTy extraTy, authQueryAtomicTy]
      (.prod authRespAtomicTy (.prod a1g2ShadowStTy extraTy)))
    (finish : Comp pqAtomicOps pqAuthSigAndDdhIface [.prod a1g2ShadowStTy extraTy, .bool] (PB 32))
    (hInitSig : init.queries authChalIfaceSigQueryWeight samplerZeroQueryWeight = 0)
    (hFinSig : finish.queries authChalIfaceSigQueryWeight samplerZeroQueryWeight = 0)
    (hInitPot : ∀ (uv : Bytes × Bytes), ∀ p ∈ support (init.eval (.cons uv .nil)),
      2 * p.2.1.1.2 ≤ 2 * min S.N_spk_tot S.N_recv)
    (hNonSess : ∀ (s : a1g2ShadowStTy.denote) (e : extraTy.denote) (t : AuthQuery S), isAuthSessionQ t = false →
      handle.eval (.cons (s, e) (.cons ((authCodec S).qenc t) .nil)) =
        (fun p => (p.1, (p.2, e))) <$> (a1g2KindHandleH S b).eval (.cons s (.cons ((authCodec S).qenc t) .nil)))
    (hSessSig : ∀ (s : a1g2ShadowStTy.denote) (e : extraTy.denote) (t : AuthQuery S), isAuthSessionQ t = true →
      StepSigPot (fun p =>
          2 * p.2.1.1.2) (handle.eval (.cons (s, e) (.cons ((authCodec S).qenc t) .nil))) (2 * s.1.2))
    (A : BoundedAdv (AuthAdversary S) b) (uv : Bytes × Bytes) :
    let prog : CostedReduction pqAtomicOps pqAuthSigAndDdhIface (authSpec S) (authCodec S)
      (.prod (PB 32) (PB 32)) .unit .bool (PB 32) :=
      { σ := .prod a1g2ShadowStTy extraTy, init := init, handle := handle, finish := finish }
    IsQueryBoundP (spec := PrimBaseSpec + sigAndDdhSpec) (prog.eval (fun _ => A.1.run) uv)
      (fun q => isSigChalQuery q = true) (2 * min S.N_spk_tot S.N_recv) :=
  sigBounded_of_step (fun s : (Ty.prod a1g2ShadowStTy extraTy).denote => 2 * s.1.1.2)
    init handle finish hInitSig hFinSig uv (2 * min S.N_spk_tot S.N_recv) (hInitPot uv)
    (fun ⟨s, e⟩ t => by
      by_cases ht : isAuthSessionQ t = true
      · exact hSessSig s e t ht
      · erw [hNonSess s e t (Bool.eq_false_iff.mpr ht)]
        exact stepSigPot_map (fun (p : authRespAtomicTy.denote × a1g2ShadowStTy.denote) => (p.1, (p.2, e)))
          (fun _ => le_rfl) (a1g2KindHandleH_sigPot S b s t))
    A.1.run

/-! ### Part 2: Direct `isDdhChalQuery` potential bounds -/

private def shadowPhiMain (L Sl r s : ℕ) : ℕ := 4 * r * Sl + 4 * s * L + 4 * r * s + 2 * s * (s - 1)
private def shadowPhiRoot (Lr Srl rt s : ℕ) : ℕ := rt * Srl + s * Lr + rt * s + s * (s - 1)
private def shadowPhi4 (L Sl Lr Srl r rt s : ℕ) : ℕ := shadowPhiMain L Sl r s + shadowPhiRoot Lr Srl rt s

private theorem shadowPhiMain_ro {L L' Sl r' s : ℕ} (hL : L' ≤ L + 1) :
    4 * Sl + shadowPhiMain L' Sl r' s ≤ shadowPhiMain L Sl (r' + 1) s := by
  unfold shadowPhiMain
  have := Nat.mul_le_mul_left (4 * s) hL
  nlinarith

private theorem shadowPhiRoot_ro {Lr Lr' Srl rt' s : ℕ} (hLr : Lr' ≤ Lr + 1) :
    Srl + shadowPhiRoot Lr' Srl rt' s ≤ shadowPhiRoot Lr Srl (rt' + 1) s := by
  unfold shadowPhiRoot
  have := Nat.mul_le_mul_left s hLr
  nlinarith

private theorem shadowPhiMain_sess {L L' Sl Sl' r s' : ℕ} (hL : L' ≤ L + 1) (hSl : Sl' ≤ Sl + 1) :
    4 * L + shadowPhiMain L' Sl' r s' ≤ shadowPhiMain L Sl r (s' + 1) := by
  unfold shadowPhiMain
  have h1 := Nat.mul_le_mul_left (4 * s') hL
  have h2 := Nat.mul_le_mul_left (4 * r) hSl
  rcases s' with _ | k <;> simp_all <;> nlinarith

private theorem shadowPhiRoot_sess {Lr Lr' Srl Srl' rt s' : ℕ} (hLr : Lr' ≤ Lr + 1) (hSrl : Srl' ≤ Srl + 1) :
    Lr + shadowPhiRoot Lr' Srl' rt s' ≤ shadowPhiRoot Lr Srl rt (s' + 1) := by
  unfold shadowPhiRoot
  have h1 := Nat.mul_le_mul_left s' hLr
  have h2 := Nat.mul_le_mul_left rt hSrl
  rcases s' with _ | k <;> simp_all <;> nlinarith

private theorem projVal_list_length (a : Ty pqSig) (xs : (embedTy (.list a)).denote) :
    (projVal (.list a) xs).length = xs.length := List.length_map _

/-- `patchWithShadowC` makes `≤ 4 * fgL.length` `ddh` queries and grows `fgL` and `fgSess` by `≤ 1`. -/
theorem patchWithShadowC_ddh_post (K_ro : ℕ) {Γ₁ Δ : List (Ty pqSig)}
    (k : Var Γ₁ patchKeyTy) [Ext Γ₁ Δ]
    (fgL : Expr pqxdhOps Δ (.list fgPatchEntryTy)) (fgSess : Expr pqxdhOps Δ (.list seqFgEntryTy))
    (fgCtr : Expr pqxdhOps Δ .nat) (ρ : Env Δ) :
    StepQPost IsDdhLegQ ((liftGdhComp (patchWithShadowC K_ro k fgL fgSess fgCtr)).eval ρ)
      (4 * (fgL.eval ρ).length)
      (fun dr => dr.2.1.length ≤ (fgL.eval ρ).length + 1 ∧ dr.2.2.1.length ≤ (fgSess.eval ρ).length + 1) := by
  unfold patchWithShadowC
  dsimp only [liftGdhComp, letV, bindV, caseOptV, findMV, Comp.letC, Comp.caseOptC, Comp.findBoundedM,
      Comp.sampleDrKey96C]
  refine stepQPost_let _ _ ρ <| stepQPost_bind (k2 := 0) _ _ _
    (stepQPost_findM K_ro 4 (4 * (fgL.eval ρ).length) _ _ _
      (fun _ => legacyGdh_ddhBound (entryMatchesC k Var.vz) (by
        simp [entryMatchesC, ddhEqOptC, ddhEqC, letV, bindV, caseOptV, caseSumV, Comp.letC, Comp.iteC,
          Comp.caseOptC, Comp.caseSumC, Comp.queryChal,
              _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Comp.queryDdh,
          gdhChalW, Comp.queries]) _)
      (by change ((fgL.eval ρ).take K_ro).length * 4 ≤ _; rw [List.length_take]; have := Nat.min_le_right K_ro (fgL.eval ρ).length; omega))
    (fun _ _ => stepQPost_caseOpt (k := 0) _ _ _ _
      (stepQPost_bind0 _ _ _ (legacyComp_ddhBound _
          (by simp [_root_.SignalPqxdh.LegacyCosted.samplerZeroQueryWeight, Comp.queries]) _)
        fun _ => stepQPost_let _ _ _ <| stepQPost_ret _ _ ⟨le_rfl, le_rfl⟩)
      (fun _ => stepQPost_ret _ _ ⟨Nat.le_succ _, Nat.le_succ _⟩)) (by omega)

/-- `rootPatchWithShadowC` makes `≤ rootL.length` `ddh` queries and grows `rootL` and `rootSess` by `≤ 1`. -/
theorem rootPatchWithShadowC_ddh_post (K_ro : ℕ) {Δ : List (Ty pqSig)}
    (rk : Expr pqxdhOps Δ (B 32)) (pos : Expr pqxdhOps Δ _root_.SignalPqxdh.Security.ReductionDsl.fgPosTy)
    (rootL : Expr pqxdhOps Δ (.list rootEntryTy)) (rootSess : Expr pqxdhOps Δ (.list seqRootEntryTy))
    (rootCtr : Expr pqxdhOps Δ .nat) (ρ : Env Δ) :
    StepQPost IsDdhLegQ ((liftGdhComp (rootPatchWithShadowC K_ro rk pos rootL rootSess rootCtr)).eval ρ)
      (rootL.eval ρ).length
      (fun rkOut => rkOut.2.1.length ≤ (rootL.eval ρ).length + 1 ∧ rkOut.2.2.1.length ≤ (rootSess.eval ρ).length +
          1) := by
  unfold rootPatchWithShadowC
  dsimp only [liftGdhComp, letV, bindV, caseOptV, findMV, Comp.letC, Comp.iteC, Comp.caseOptC, Comp.findBoundedM,
      Comp.sampleBytes32C]
  refine stepQPost_let _ _ ρ <| stepQPost_bind (k2 := 0) _ _ _
    (stepQPost_findM K_ro 1 (rootL.eval ρ).length _ _ _
      (fun _ => legacyComp_ddhBound _ (by
        simp [ddhEqC, liftGdhComp, letV, caseSumV, Comp.letC, Comp.caseSumC, Comp.queryChal,
          _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Comp.queryDdh, chalIfaceDdhQueryWeight, Comp.queries]) _)
      (by change ((rootL.eval ρ).take K_ro).length * 1 ≤ _; rw [List.length_take]; have := Nat.min_le_right K_ro (rootL.eval ρ).length; omega))
    (fun _ _ => stepQPost_caseOpt (k := 0) _ _ _ _
      (stepQPost_bind0 _ _ _ (legacyComp_ddhBound _
          (by simp [_root_.SignalPqxdh.LegacyCosted.samplerZeroQueryWeight, Comp.queries]) _)
        fun _ => stepQPost_bind0 _ _ _ (legacyComp_ddhBound _
            (by simp [_root_.SignalPqxdh.LegacyCosted.samplerZeroQueryWeight, Comp.queries]) _)
        fun _ => stepQPost_let _ _ _ <| stepQPost_ret _ _ ⟨le_rfl, le_rfl⟩)
      (fun _ => stepQPost_ret _ _ ⟨Nat.le_succ _, Nat.le_succ _⟩)) (by omega)

set_option linter.unusedSimpArgs false in
private theorem fgSessScanC_ddh_le (K_on : ℕ) (arg : (Ty.prod patchKeyTy (.prod .nat (.list seqFgEntryTy))).denote)
    :
    ((liftGdhComp (fgSessScanC K_on)).eval (.cons arg .nil)).IsQueryBoundP IsDdhLegQ (4 * arg.2.2.length) := by
  unfold fgSessScanC
  dsimp only [liftGdhComp, letV, findMV, Comp.letC, Comp.findBoundedM]
  exact (stepQPost_let _ _ _ <| stepQPost_let _ _ _ <| stepQPost_findM K_on 4 (4 * arg.2.2.length) _ _ _
    (fun _ => legacyComp_ddhBound _ (by
      simp [entryMatchesC, ddhEqOptC, ddhEqC, liftGdhComp, letV, bindV, caseOptV, caseSumV, Comp.letC, Comp.iteC,
        Comp.caseOptC, Comp.caseSumC, Comp.queryPrimC, Comp.queryChal,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Comp.queryDdh, chalIfaceDdhQueryWeight, Comp.queries]) _)
    (by change (arg.2.2.take K_on).length * 4 ≤ _; rw [List.length_take]; have := Nat.min_le_right K_on arg.2.2.length; omega)).1

set_option linter.unusedSimpArgs false in
private theorem rootSessScanC_ddh_le (K_on : ℕ)
    (arg : (Ty.prod (.prod (B 32) _root_.SignalPqxdh.Security.ReductionDsl.fgPosTy)
        (.prod .nat (.list seqRootEntryTy))).denote) :
    ((liftGdhComp (rootSessScanC K_on)).eval (.cons arg .nil)).IsQueryBoundP IsDdhLegQ arg.2.2.length := by
  unfold rootSessScanC
  dsimp only [liftGdhComp, letV, findMV, Comp.letC, Comp.iteC, Comp.findBoundedM]
  exact (stepQPost_let _ _ _ <| stepQPost_let _ _ _ <| stepQPost_let _ _ _ <| stepQPost_findM K_on 1 arg.2.2.length
      _ _ _
    (fun _ => legacyComp_ddhBound _ (by
      simp [ddhEqC, liftGdhComp, letV, bindV, caseSumV, Comp.letC, Comp.iteC, Comp.caseSumC, Comp.queryPrimC,
        Comp.queryChal, _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Comp.queryDdh, chalIfaceDdhQueryWeight,
            Comp.queries]) _)
    (by change (arg.2.2.take K_on).length * 1 ≤ _; rw [List.length_take]; have := Nat.min_le_right K_on arg.2.2.length; omega)).1

theorem legGdh0_ddh {Δ : List (Ty pqSig)} {τ : Ty pqSig}
    (c : Comp pqxdhOps pqGapDhIface Δ τ) (hc : c.queries gdhChalW gdhWS = 0) (ρ : Env Δ) :
    ((liftGdhComp c).eval ρ).IsQueryBoundP IsDdhLegQ 0 :=
  legacyGdh_ddhBound c (le_of_eq hc) ρ

private theorem queries_liftChal_gdh0 {Δ : List (Ty pqSig)} {τ : Ty pqSig}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Δ τ) :
    (Comp.liftChal (C := gapDhDdhOracle) c).queries gdhChalW gdhWS = 0 := by
  induction c with | ret _ | sample _ | query _ _ => rfl | _ => simp_all [Comp.liftChal, Comp.queries]

theorem legGdh0_liftChal {Δ : List (Ty pqSig)} {τ : Ty pqSig}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Δ τ) (ρ : Env Δ) :
    ((liftGdhComp (Comp.liftChal (C := gapDhDdhOracle) c)).eval ρ).IsQueryBoundP IsDdhLegQ 0 :=
  legGdh0_ddh _ (queries_liftChal_gdh0 c) ρ

theorem legGdh0_sampleBytes32 {Δ : List (Ty pqSig)} (ρ : Env Δ) :
    ((liftGdhComp Comp.sampleBytes32C).eval ρ).IsQueryBoundP IsDdhLegQ 0 := legGdh0_ddh _ rfl ρ

theorem legGdh0_queryPrim {Δ : List (Ty pqSig)}
    (op : _root_.SignalPqxdh.LegacyCosted.PTag) (arg : Expr pqxdhOps Δ _) (ρ : Env Δ) :
    ((liftGdhComp (Comp.queryPrimC op arg)).eval ρ).IsQueryBoundP IsDdhLegQ 0 := legGdh0_ddh _ rfl ρ

theorem legGdh0_twoSide {Δ : List (Ty pqSig)} (arg : Expr pqxdhOps Δ _) (ρ : Env Δ) :
    ((liftGdhComp (twoSideC arg)).eval ρ).IsQueryBoundP IsDdhLegQ 0 :=
  legGdh0_ddh _ (by simp [twoSideC, mkSecretPosC, letV, bindV, Comp.letC, Comp.iteC, Comp.queryPrimC, gdhChalW,
                    Comp.queries]) ρ

theorem legGdh0_twoSideOpt {Δ : List (Ty pqSig)} (arg : Expr pqxdhOps Δ _) (ρ : Env Δ) :
    ((liftGdhComp (twoSideOptC arg)).eval ρ).IsQueryBoundP IsDdhLegQ 0 :=
  legGdh0_ddh _ (by simp [twoSideOptC, twoSideC, mkSecretPosC, letV, bindV, caseOptV, Comp.letC, Comp.iteC,
    Comp.caseOptC, Comp.queryPrimC, gdhChalW, Comp.queries]) ρ

theorem legGdh0_mkSecretPos {Δ : List (Ty pqSig)} (arg : Expr pqxdhOps Δ _) (ρ : Env Δ) :
    ((liftGdhComp (mkSecretPosC arg)).eval ρ).IsQueryBoundP IsDdhLegQ 0 := legGdh0_ddh _ rfl ρ

theorem stepDdhL_ret {Δ : List (Ty pqSig)} {τ : Ty pqSig} {e : Expr pqxdhOps Δ τ} {ρ : Env Δ}
    {k : ℕ} {Post : τ.denote → Prop} (h : Post (e.eval ρ)) :
    StepQPost IsDdhLegQ ((Comp.ret (I := pqSigAndDdhIface) e).eval ρ) k Post := stepQPost_ret e ρ h

theorem stepDdhL_let {Δ : List (Ty pqSig)} {α τ : Ty pqSig}
    {e : Expr pqxdhOps Δ α} {d : Comp pqxdhOps pqSigAndDdhIface (α :: Δ) τ} {ρ : Env Δ}
    {k : ℕ} {Post : τ.denote → Prop} (hd : StepQPost IsDdhLegQ (d.eval (.cons (e.eval ρ) ρ)) k Post) :
    StepQPost IsDdhLegQ ((Comp.bind (.ret e) d).eval ρ) k Post := stepQPost_let e d ρ hd

theorem stepDdhL_bind0 {Δ : List (Ty pqSig)} {α τ : Ty pqSig}
    {c : Comp pqxdhOps pqSigAndDdhIface Δ α} {d : Comp pqxdhOps pqSigAndDdhIface (α :: Δ) τ}
    {ρ : Env Δ} {k : ℕ} {Post : τ.denote → Prop}
    (hc : (c.eval ρ).IsQueryBoundP IsDdhLegQ 0) (hd : ∀ x, StepQPost IsDdhLegQ (d.eval (.cons x ρ)) k Post) :
    StepQPost IsDdhLegQ ((Comp.bind c d).eval ρ) k Post := stepQPost_bind0 c d ρ hc hd

theorem stepDdhL_bind {Δ : List (Ty pqSig)} {α τ : Ty pqSig}
    {c : Comp pqxdhOps pqSigAndDdhIface Δ α} {d : Comp pqxdhOps pqSigAndDdhIface (α :: Δ) τ}
    {ρ : Env Δ} {k1 k2 k : ℕ} {Mid : α.denote → Prop} {Post : τ.denote → Prop}
    (hc : StepQPost IsDdhLegQ (c.eval ρ) k1 Mid)
    (hd : ∀ x, Mid x → StepQPost IsDdhLegQ (d.eval (.cons x ρ)) k2 Post) (hk : k1 + k2 ≤ k) :
    StepQPost IsDdhLegQ ((Comp.bind c d).eval ρ) k Post := stepQPost_bind c d ρ hc hd hk

theorem stepDdhL_ite {Δ : List (Ty pqSig)} {τ : Ty pqSig}
    {b : Expr pqxdhOps Δ .bool} {t f : Comp pqxdhOps pqSigAndDdhIface Δ τ} {ρ : Env Δ}
    {k : ℕ} {Post : τ.denote → Prop}
    (ht : StepQPost IsDdhLegQ (t.eval ρ) k Post) (hf : StepQPost IsDdhLegQ (f.eval ρ) k Post) :
    StepQPost IsDdhLegQ ((Comp.ite b t f).eval ρ) k Post := stepQPost_ite b t f ρ ht hf

theorem stepDdhL_caseOpt {Δ : List (Ty pqSig)} {α τ : Ty pqSig}
    {e : Expr pqxdhOps Δ (.opt α)} {n : Comp pqxdhOps pqSigAndDdhIface Δ τ}
    {s : Comp pqxdhOps pqSigAndDdhIface (α :: Δ) τ} {ρ : Env Δ} {k : ℕ} {Post : τ.denote → Prop}
    (hn : StepQPost IsDdhLegQ (n.eval ρ) k Post) (hs : ∀ x, StepQPost IsDdhLegQ (s.eval (.cons x ρ)) k Post) :
    StepQPost IsDdhLegQ ((Comp.caseOpt e n s).eval ρ) k Post := stepQPost_caseOpt e n s ρ hn hs

private theorem fgSend2ShadowCH_ddh_post (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (inp : (Ty.prod a1gParams2Ty (.prod fgSimTy (.prod sessAuxLegTy sendQTy))).denote) :
    StepQPost IsDdhLegQ ((liftGdhComp (fgSend2ShadowCH S F opk)).eval (.cons inp .nil))
      (4 * inp.2.1.2.1.length + inp.2.1.2.2.1.length)
      (fun out => out.2.1.2.1.length ≤ inp.2.1.2.1.length + 1 ∧ out.2.2.1.length ≤ inp.2.2.1.1.length + 1 ∧
        out.2.1.2.2.1.length ≤ inp.2.1.2.2.1.length + 1 ∧ out.2.2.2.2.1.length ≤ inp.2.2.1.2.2.1.length + 1) := by
  have hRefl := And.intro (Nat.le_succ inp.2.1.2.1.length) (And.intro (Nat.le_succ inp.2.2.1.1.length)
    (And.intro (Nat.le_succ inp.2.1.2.2.1.length) (Nat.le_succ inp.2.2.1.2.2.1.length)))
  unfold fgSend2ShadowCH
  dsimp only [liftGdhComp, letV, bindV, caseOptV, Comp.letC, Comp.iteC, Comp.caseOptC]
  refine stepDdhL_let <| stepDdhL_let <| stepDdhL_let <| stepDdhL_let <|
    stepDdhL_ite (stepDdhL_ret hRefl) <| stepDdhL_ite (stepDdhL_ret hRefl) <|
    stepDdhL_let <| stepDdhL_let <| stepDdhL_let <| stepDdhL_let <| stepDdhL_let <| stepDdhL_let <|
    stepDdhL_ite (stepDdhL_ret hRefl) <| stepDdhL_ite (stepDdhL_ret hRefl) <|
    stepDdhL_caseOpt (stepDdhL_ret hRefl) fun _ => stepDdhL_bind0 (legGdh0_liftChal _ _) fun _ =>
    stepDdhL_let <| stepDdhL_ite (stepDdhL_ret hRefl) <|
    stepDdhL_bind0 (legGdh0_liftChal _ _) fun _ => stepDdhL_ite (stepDdhL_ret hRefl) <| stepDdhL_let <|
    stepDdhL_bind0 (legGdh0_sampleBytes32 _) fun _ => stepDdhL_bind0 (legGdh0_sampleBytes32 _) fun _ =>
    stepDdhL_bind0 (legGdh0_sampleBytes32 _) fun _ => stepDdhL_bind0 (legGdh0_sampleBytes32 _) fun _ =>
    stepDdhL_bind0 (legGdh0_liftChal _ _) fun _ => stepDdhL_bind0 (legGdh0_queryPrim _ _ _) fun _ =>
    stepDdhL_bind0 (legGdh0_queryPrim _ _ _) fun _ => stepDdhL_ite (stepDdhL_ret hRefl) <|
    stepDdhL_bind0 (legGdh0_queryPrim _ _ _) fun _ => stepDdhL_caseOpt (stepDdhL_ret hRefl) fun _ =>
    stepDdhL_bind0 (legGdh0_queryPrim _ _ _) fun _ => stepDdhL_let <| stepDdhL_let <|
    stepDdhL_bind0 (legGdh0_liftChal _ _) fun _ => stepDdhL_bind0 (legGdh0_twoSide _ _) fun _ =>
    stepDdhL_bind0 (legGdh0_twoSide _ _) fun _ => stepDdhL_bind0 (legGdh0_twoSide _ _) fun _ =>
    stepDdhL_bind0 (legGdh0_twoSideOpt _ _) fun _ => stepDdhL_let <|
    stepDdhL_bind (k2 := inp.2.1.2.2.1.length) (patchWithShadowC_ddh_post F.K_ro Var.vz _ _ _ _)
      (fun _ hdr => stepDdhL_bind0 (legGdh0_queryPrim _ _ _) fun _ =>
        stepDdhL_bind0 (legGdh0_queryPrim _ _ _) fun _ => stepDdhL_bind0 (legGdh0_mkSecretPos _ _) fun _ =>
        stepDdhL_bind (k2 := 0) (rootPatchWithShadowC_ddh_post F.K_ro _ _ _ _ _ _)
          (fun _ hrk => stepDdhL_bind0 (k := 0) (legGdh0_queryPrim _ _ _) fun _ =>
            stepDdhL_bind0 (legGdh0_queryPrim _ _ _) fun _ => stepDdhL_bind0 (legGdh0_queryPrim _ _ _) fun _ =>
            stepDdhL_caseOpt (stepDdhL_ret ⟨hdr.1, hdr.2, hrk.1, hrk.2⟩) fun _ =>
            stepDdhL_bind0 (legGdh0_queryPrim _ _ _) fun _ => stepDdhL_let <|
            stepDdhL_bind0 (legGdh0_queryPrim _ _ _) fun _ => stepDdhL_let <| stepDdhL_let <| stepDdhL_let <|
            stepDdhL_ret ⟨hdr.1, hdr.2, hrk.1, hrk.2⟩) (Nat.add_zero _).le) le_rfl

private theorem fgRecvShadowC_ddh_post (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (sim0 : fgSimTy.denote) (saux0 : sessAuxLegTy.denote) (x0 : recvQTy.denote)
    (inp0 : (Ty.prod fgSimTy (.prod sessAuxLegTy recvQTy)).denote) :
    StepQPost IsDdhLegQ
      ((liftGdhComp (fgRecvShadowC S F opk
        (.vz : Var [fgSimTy, recvQTy, sessAuxLegTy, fgSimTy, .prod fgSimTy (.prod sessAuxLegTy recvQTy)] fgSimTy)
        (.vs .vz : Var [recvQTy, sessAuxLegTy, fgSimTy, .prod fgSimTy (.prod sessAuxLegTy recvQTy)] sessAuxLegTy)
        (.vz : Var [recvQTy, sessAuxLegTy, fgSimTy, .prod fgSimTy (.prod sessAuxLegTy recvQTy)] recvQTy))).eval
        (.cons sim0 (.cons x0 (.cons saux0 (.cons inp0.1 (.cons inp0 .nil))))))
      (4 * sim0.2.1.length + sim0.2.2.1.length)
      (fun out => out.2.1.2.1.length ≤ sim0.2.1.length + 1 ∧ out.2.2.1.length ≤ saux0.1.length + 1 ∧
        out.2.1.2.2.1.length ≤ sim0.2.2.1.length + 1 ∧ out.2.2.2.2.1.length ≤ saux0.2.2.1.length + 1) := by
  have hRefl := And.intro (Nat.le_succ sim0.2.1.length) (And.intro (Nat.le_succ saux0.1.length)
    (And.intro (Nat.le_succ sim0.2.2.1.length) (Nat.le_succ saux0.2.2.1.length)))
  cases opk <;> {
    unfold fgRecvShadowC
    dsimp only [liftGdhComp, letV, bindV, caseOptV, Comp.letC, Comp.iteC, Comp.caseOptC]
    refine stepDdhL_let <| stepDdhL_let <| stepDdhL_let <| stepDdhL_let <| stepDdhL_let <|
      stepDdhL_ite (stepDdhL_ret hRefl) <| stepDdhL_ite (stepDdhL_ret hRefl) <|
      stepDdhL_bind0 (legGdh0_liftChal _ _) fun _ => stepDdhL_ite (stepDdhL_ret hRefl) <|
      stepDdhL_caseOpt (stepDdhL_ret hRefl) fun _ => stepDdhL_caseOpt (stepDdhL_ret hRefl) fun _ => ?_
    first | refine stepDdhL_let ?_ | refine stepDdhL_bind0 (legGdh0_ddh _ (by simp [Comp.queries]) _) fun _ => ?_
    refine stepDdhL_caseOpt (stepDdhL_ret hRefl) fun _ => stepDdhL_let <|
      stepDdhL_bind0 (legGdh0_queryPrim _ _ _) fun _ => stepDdhL_bind0 (legGdh0_queryPrim _ _ _) fun _ =>
      stepDdhL_ite (stepDdhL_ret hRefl) <| stepDdhL_bind0 (legGdh0_queryPrim _ _ _) fun _ =>
      stepDdhL_caseOpt (stepDdhL_ret hRefl) fun _ => stepDdhL_bind0 (legGdh0_twoSideOpt _ _) fun _ =>
      stepDdhL_let <| stepDdhL_let <| stepDdhL_bind0 (legGdh0_twoSide _ _) fun _ =>
      stepDdhL_bind0 (legGdh0_twoSide _ _) fun _ => stepDdhL_bind0 (legGdh0_twoSide _ _) fun _ => stepDdhL_let <|
      stepDdhL_bind (k2 := sim0.2.2.1.length) (patchWithShadowC_ddh_post F.K_ro Var.vz _ _ _ _)
        (fun _ hdk => stepDdhL_bind0 (legGdh0_twoSide _ _) fun _ =>
          stepDdhL_bind (k2 := 0) (rootPatchWithShadowC_ddh_post F.K_ro _ _ _ _ _ _)
            (fun _ hrk => stepDdhL_bind0 (k := 0) (legGdh0_queryPrim _ _ _) fun _ =>
              stepDdhL_bind0 (legGdh0_queryPrim _ _ _) fun _ => stepDdhL_bind0 (legGdh0_queryPrim _ _ _) fun _ =>
              stepDdhL_caseOpt (stepDdhL_ret ⟨hdk.1, hdk.2, hrk.1, hrk.2⟩) fun _ =>
              stepDdhL_bind0 (legGdh0_queryPrim _ _ _) fun _ => stepDdhL_bind0 (legGdh0_queryPrim _ _ _) fun _ =>
              stepDdhL_caseOpt (stepDdhL_ret ⟨hdk.1, hdk.2, hrk.1, hrk.2⟩) fun _ =>
              stepDdhL_bind0 (legGdh0_liftChal _ _) fun _ => stepDdhL_let <|
              stepDdhL_ret ⟨hdk.1, hdk.2, hrk.1, hrk.2⟩) (Nat.add_zero _).le) le_rfl
  }

private theorem fgRecvShadowB_ddh_post (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (inp : (Ty.prod fgSimTy (.prod sessAuxLegTy recvQTy)).denote) :
    StepQPost IsDdhLegQ ((liftGdhComp (fgRecvShadowB S F opk)).eval (.cons inp .nil))
      (4 * inp.1.2.1.length + inp.1.2.2.1.length)
      (fun out => out.2.1.2.1.length ≤ inp.1.2.1.length + 1 ∧ out.2.2.1.length ≤ inp.2.1.1.length + 1 ∧
        out.2.1.2.2.1.length ≤ inp.1.2.2.1.length + 1 ∧ out.2.2.2.2.1.length ≤ inp.2.1.2.2.1.length + 1) := by
  have hRefl := And.intro (Nat.le_succ inp.1.2.1.length) (And.intro (Nat.le_succ inp.2.1.1.length)
    (And.intro (Nat.le_succ inp.1.2.2.1.length) (Nat.le_succ inp.2.1.2.2.1.length)))
  unfold fgRecvShadowB
  dsimp only [liftGdhComp, letV, Comp.letC, Comp.iteC]
  exact stepDdhL_let <| stepDdhL_let <| stepDdhL_let <| stepDdhL_ite (stepDdhL_ret hRefl) <|
    stepDdhL_let <| fgRecvShadowC_ddh_post S F opk _ inp.2.1 inp.2.2 inp

private def CoreEq4 (sim : (embedTy fgSimTy).denote) (aux : fgAuthShadowAuxTy.denote) (r : fgCoreOutTy.denote) :
    Prop :=
  r.2.1.1.2.1.length = sim.2.1.length ∧ r.2.2.1.length = aux.1.length ∧
  r.2.1.1.2.2.1.length = sim.2.2.1.length ∧ r.2.2.2.2.2.1.length = aux.2.2.2.1.length

private def CoreRo4 (sim : (embedTy fgSimTy).denote) (aux : fgAuthShadowAuxTy.denote) (r : fgCoreOutTy.denote) :
    Prop :=
  r.2.1.1.2.1.length ≤ sim.2.1.length + 1 ∧ r.2.2.1.length = aux.1.length ∧
  r.2.1.1.2.2.1.length = sim.2.2.1.length ∧ r.2.2.2.2.2.1.length = aux.2.2.2.1.length

private def CoreRoot4 (sim : (embedTy fgSimTy).denote) (aux : fgAuthShadowAuxTy.denote) (r : fgCoreOutTy.denote) :
    Prop :=
  r.2.1.1.2.1.length = sim.2.1.length ∧ r.2.2.1.length = aux.1.length ∧
  r.2.1.1.2.2.1.length ≤ sim.2.2.1.length + 1 ∧ r.2.2.2.2.2.1.length = aux.2.2.2.1.length

private def CoreSess4 (sim : (embedTy fgSimTy).denote) (aux : fgAuthShadowAuxTy.denote) (r : fgCoreOutTy.denote) :
    Prop :=
  r.2.1.1.2.1.length ≤ sim.2.1.length + 1 ∧ r.2.2.1.length ≤ aux.1.length + 1 ∧
  r.2.1.1.2.2.1.length ≤ sim.2.2.1.length + 1 ∧ r.2.2.2.2.2.1.length ≤ aux.2.2.2.1.length + 1

theorem embedVal_fgSim_roLists (s : (embedTy fgSimTy).denote)
    (b0 : _root_.SignalPqxdh.Security.ReductionDsl.authStateTy.denote) (l0 : List fgPatchEntryTy.denote)
    (rl0 : List rootEntryTy.denote)
    (raw0 : List (Bytes × _root_.SignalPqxdh.Security.ReductionDsl.drKeyTy.denote))
    (log0 : ((B 192).list.prod
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.respRecTy.list.prod ((B 32).prod (B 32)).list)).denote) :
    (embedVal fgSimTy (b0, l0, rl0, raw0, log0)).2.1.length = l0.length ∧
    (embedVal fgSimTy (b0, l0, rl0, raw0, log0)).2.2.1.length = rl0.length ∧
    (projVal fgSimTy s).2.1.length = s.2.1.length ∧
    (projVal fgSimTy s).2.2.1.length = s.2.2.1.length :=
  ⟨List.length_map _, List.length_map _, projVal_list_length _ _, projVal_list_length _ _⟩

private theorem fgCoreArm_roQuery_ddh_post (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy)) (sigBE : Expr pqAtomicOps Γ .nat)
    (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy) (secE : Expr pqAtomicOps Γ (PB 192)) (ρ : Env Γ) :
    StepQPost IsDdhQ ((fgCoreArm_roQuery F simE sigBE auxE secE).eval ρ)
      (4 * (auxE.eval ρ).1.length) (CoreRo4 (simE.eval ρ) (auxE.eval ρ)) := by
  have hRawLen : ∀ {Δ0} (s0 : Expr pqAtomicOps Δ0 (embedTy fgSimTy)) sc (ρ0 : Env Δ0),
      ((simPrependRawAndLogE s0 sc).eval ρ0).2.1.length = (s0.eval ρ0).2.1.length ∧
      ((simPrependRawAndLogE s0 sc).eval ρ0).2.2.1.length = (s0.eval ρ0).2.2.1.length := by
    intro Δ0 s0 sc ρ0
    unfold simPrependRawAndLogE
    rw [liftExpr2_eval_local]
    dsimp only [fsUpd, fsBase, fsL, fsRootL, fsRaw, fsLog, Expr.eval, Var.vz, Var.vs, Env.get]
    obtain ⟨h1, h2, h3, h4⟩ := embedVal_fgSim_roLists (s0.eval ρ0) _ _ _ _ _
    exact ⟨h1.trans h3, h2.trans h4⟩
  have hFgLen : ∀ {Δ0} (s0 : Expr pqAtomicOps Δ0 (embedTy fgSimTy)) pksc (ρ0 : Env Δ0),
      ((simPrependFgAndLogE s0 pksc).eval ρ0).2.1.length = (s0.eval ρ0).2.1.length + 1 ∧
      ((simPrependFgAndLogE s0 pksc).eval ρ0).2.2.1.length = (s0.eval ρ0).2.2.1.length := by
    intro Δ0 s0 pksc ρ0
    unfold simPrependFgAndLogE
    rw [liftExpr2_eval_local]
    dsimp only [fsUpd, fsBase, fsL, fsRootL, fsRaw, fsLog, Expr.eval, Var.vz, Var.vs, Env.get]
    obtain ⟨h1, h2, h3, h4⟩ := embedVal_fgSim_roLists (s0.eval ρ0) _ _ _ _ _
    exact ⟨(h1.trans List.length_cons).trans (congrArg (· + 1) h3), h2.trans h4⟩
  have hLogLen : ∀ {Δ0} (s0 : Expr pqAtomicOps Δ0 (embedTy fgSimTy)) sec0 (ρ0 : Env Δ0),
      ((simPrependLogE s0 sec0).eval ρ0).2.1.length = (s0.eval ρ0).2.1.length ∧
      ((simPrependLogE s0 sec0).eval ρ0).2.2.1.length = (s0.eval ρ0).2.2.1.length := by
    intro Δ0 s0 sec0 ρ0
    unfold simPrependLogE
    rw [liftExpr2_eval_local]
    dsimp only [fsUpd, fsBase, fsL, fsRootL, fsRaw, fsLog, Expr.eval, Var.vz, Var.vs, Env.get]
    obtain ⟨h1, h2, h3, h4⟩ := embedVal_fgSim_roLists (s0.eval ρ0) _ _ _ _ _
    exact ⟨h1.trans h3, h2.trans h4⟩
  have hDr0 : ∀ {Δ0},
      (liftGdh0 (Γ := Δ0) Comp.sampleDrKey96C).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight = 0 :=
    Nat.eq_zero_of_le_zero ((liftGdh0_ddh_le _).trans (by simp [Comp.sampleDrKey96C, gdhWS, Comp.queries]))
  unfold fgCoreArm_roQuery
  refine stepQPost_let _ _ ρ <| stepQPost_bind_ddh0 (Nat.eq_zero_of_le_zero ((liftGdh1_ddh_le _ _).trans (by
    simp [roParsedPrePosC, mkSecretPosC, letV, bindV, Comp.letC, Comp.queryPrimC, gdhChalW,
        Comp.queries]))) fun _ =>
    stepQPost_caseOpt _ _ _ _
      (stepQPost_bind_ddh0 (avlSearchB192C_queries _ _ _ _ _) fun _ => stepQPost_caseOpt _ _ _ _
        (stepQPost_bind_ddh0 hDr0 fun _ => stepQPost_bind_ddh0 (avlInsertAtPathC_queries _ _ _ _ _ _ _) fun _ =>
          stepQPost_ret _ _ (by
            obtain ⟨h1, h2⟩ := hRawLen (.fst .v4) _ _
            dsimp only [CoreRo4, fgAuxMkE, auxFgSessE, auxFgRootSessE, Expr.eval, Expr.v0, Expr.v1, Expr.v3,
                Expr.v4, Env.get] at h1 h2 ⊢
            rw [h1, h2]
            exact ⟨Nat.le_succ _, rfl, rfl, rfl⟩))
        (fun _ => stepQPost_ret _ _ (by
          obtain ⟨h1, h2⟩ := hLogLen (.fst .v3) _ _
          dsimp only [CoreRo4, Expr.eval, Expr.v0, Expr.v3, Env.get] at h1 h2 ⊢
          rw [h1, h2]
          exact ⟨Nat.le_succ _, rfl, rfl, rfl⟩)))
      (fun _ => stepQPost_bind_ddh0 (avlSearchB192C_queries _ _ _ _ _) fun _ =>
        stepQPost_bind (k2 := 0) _ _ _
          (stepQPost_liftCs1_ddh (liftGdhComp (fgSessScanC F.K_on)) _ _
            ⟨(fgSessScanC_ddh_le F.K_on _).mono (by
              dsimp only [auxFgSessE, Expr.eval, Expr.v0, Expr.v1, Expr.v3, Env.get, projVal]
              rw [List.length_map]
              exact le_rfl),
             fun _ _ => trivial⟩ (Post := fun _ => True) (fun _ _ => trivial))
          (fun _ _ => stepQPost_caseOpt (k := 0) _ _ _ _
            (stepQPost_caseOpt _ _ _ _
              (stepQPost_bind_ddh0 hDr0 fun _ =>
                  stepQPost_bind_ddh0 (avlInsertAtPathC_queries _ _ _ _ _ _ _) fun _ =>
                stepQPost_ret _ _ (by
                  obtain ⟨h1, h2⟩ := hFgLen (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))) _ _
                  dsimp only [CoreRo4, fgAuxMkE, auxFgSessE, auxFgRootSessE, Expr.eval, Expr.v0, Expr.v1, Expr.v4,
                      Env.get] at h1 h2 ⊢
                  rw [h1, h2]
                  exact ⟨le_rfl, rfl, rfl, rfl⟩))
              (fun _ => stepQPost_ret _ _ (by
                obtain ⟨h1, h2⟩ := hLogLen (.fst .v5) _ _
                dsimp only [CoreRo4, Expr.eval, Expr.v0, Expr.v5, Env.get] at h1 h2 ⊢
                rw [h1, h2]
                exact ⟨Nat.le_succ _, rfl, rfl, rfl⟩)))
            (fun _ => stepQPost_ret _ _ (by
              obtain ⟨h1, h2⟩ := hLogLen (.fst .v5) _ _
              dsimp only [CoreRo4, Expr.eval, Expr.v0, Expr.v5, Env.get] at h1 h2 ⊢
              rw [h1, h2]
              exact ⟨Nat.le_succ _, rfl, rfl, rfl⟩))) (Nat.add_zero _).le)

private theorem fgCoreArm_roRootQueryH_ddh_post (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy)) (sigBE : Expr pqAtomicOps Γ .nat)
    (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy) (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))) (ρ : Env Γ) :
    StepQPost IsDdhQ ((fgCoreArm_roRootQueryH F simE sigBE auxE inpE).eval ρ)
      (auxE.eval ρ).2.2.2.1.length (CoreRoot4 (simE.eval ρ) (auxE.eval ρ)) := by
  have hRootLen : ∀ {Δ0} (s0 : Expr pqAtomicOps Δ0 (embedTy fgSimTy)) rke (ρ0 : Env Δ0),
      ((simPrependRootE s0 rke).eval ρ0).2.1.length = (s0.eval ρ0).2.1.length ∧
      ((simPrependRootE s0 rke).eval ρ0).2.2.1.length = (s0.eval ρ0).2.2.1.length + 1 := by
    intro Δ0 s0 rke ρ0
    unfold simPrependRootE
    rw [liftExpr2_eval_local]
    dsimp only [fsUpd, fsBase, fsL, fsRootL, fsRaw, fsLog, Expr.eval, Var.vz, Var.vs, Env.get]
    obtain ⟨h1, h2, h3, h4⟩ := embedVal_fgSim_roLists (s0.eval ρ0) _ _ _ _ _
    exact ⟨h1.trans h3, (h2.trans List.length_cons).trans (congrArg (· + 1) h4)⟩
  unfold fgCoreArm_roRootQueryH
  refine stepQPost_let _ _ ρ <| stepQPost_bind_ddh0 (Nat.eq_zero_of_le_zero (by
      simp only [Comp.queries, Nat.max_zero]
      exact (liftGdh1_ddh_le _ _).trans (by simp [mkSecretPosC, letV, bindV, Comp.queryPrimC, gdhChalW,
                                            Comp.queries])))
    fun _ => stepQPost_bind_ddh0 (avlSearchPair32C_queries _ _ _ _ _) fun _ =>
    stepQPost_bind (k2 := 0) _ _ _
      (stepQPost_ite _ _ _ _
        (stepQPost_liftCs1_ddh (liftGdhComp (rootSessScanC F.K_on)) _ _
          ⟨(rootSessScanC_ddh_le F.K_on _).mono (by
            dsimp only [auxFgRootSessE, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get, projVal]
            rw [List.length_map]
            exact le_rfl),
           fun _ _ => trivial⟩ (Post := fun _ => True) (fun _ _ => trivial))
        (stepQPost_ret _ _ trivial))
      (fun _ _ => stepQPost_caseOpt (k := 0) _ _ _ _
        (stepQPost_caseOpt _ _ _ _
          (stepQPost_bind_ddh0 (Nat.eq_zero_of_le_zero ((liftGdh0_ddh_le _).trans (by
              simp [sampleRootPair64LegC, bindV, Comp.sampleBytes32C, gdhWS, Comp.queries]))) fun _ =>
            stepQPost_bind_ddh0 (avlInsertAtPathC_queries _ _ _ _ _ _ _) fun _ => stepQPost_ret _ _ (by
              obtain ⟨h1, h2⟩ := hRootLen (.fst .v5) _ _
              dsimp only [CoreRoot4, fgAuxMkE, auxFgSessE, auxFgRootSessE, Expr.eval, Expr.v0, Expr.v1, Expr.v4,
                  Expr.v5, Env.get] at h1 h2 ⊢
              rw [h1, h2]
              exact ⟨rfl, rfl, le_rfl, rfl⟩))
          (fun _ => stepQPost_ret _ _ ⟨rfl, rfl, Nat.le_succ _, rfl⟩))
        (fun _ => stepQPost_ret _ _ ⟨rfl, rfl, Nat.le_succ _, rfl⟩)) (Nat.add_zero _).le

private theorem core_sess_ddh_post {a : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqGapDhIface [a] (authRespTy.prod (fgSimTy.prod sessAuxLegTy)))
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy)) (sigBE : Expr pqAtomicOps Γ .nat)
    (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (argE : Expr pqAtomicOps (.prod .nat fgAuthShadowAuxTy :: Γ) (embedTy a)) (ρ : Env Γ)
    (hc : StepQPost IsDdhLegQ
      ((liftGdhComp c).eval (.cons (projVal a (argE.eval (.cons (sigBE.eval ρ, auxE.eval ρ) ρ))) .nil))
      (4 * (simE.eval ρ).2.1.length + (simE.eval ρ).2.2.1.length)
      (fun out => out.2.1.2.1.length ≤ (simE.eval ρ).2.1.length + 1 ∧ out.2.2.1.length ≤ (auxE.eval ρ).1.length +
          1 ∧
        out.2.1.2.2.1.length ≤ (simE.eval ρ).2.2.1.length + 1 ∧ out.2.2.2.2.1.length ≤ (auxE.eval ρ).2.2.2.1.length +
            1)) :
    StepQPost IsDdhQ
      ((Comp.bind (.ret (.pair sigBE auxE)) (.bind (liftGdh1 c argE)
        (.ret (.pair (.fst .v0) (.pair (.pair (.fst (.snd .v0)) (.fst .v1))
          (auxPutSessSliceE (.snd .v1) (.snd (.snd .v0)))))))).eval ρ)
      (4 * (simE.eval ρ).2.1.length + (simE.eval ρ).2.2.1.length) (CoreSess4 (simE.eval ρ) (auxE.eval ρ)) :=
  stepQPost_let _ _ ρ <| stepQPost_bind (k2 := 0) _ _ _
    (stepQPost_liftCs1_ddh (liftGdhComp c) argE _ hc
      (Post := fun u =>
          u.2.1.2.1.length ≤ (simE.eval ρ).2.1.length + 1 ∧ u.2.2.1.length ≤ (auxE.eval ρ).1.length + 1 ∧
        u.2.1.2.2.1.length ≤ (simE.eval ρ).2.2.1.length + 1 ∧ u.2.2.2.2.1.length ≤ (auxE.eval ρ).2.2.2.1.length +
            1)
      (fun _ ⟨h1, h2, h3, h4⟩ => ⟨(List.length_map _).le.trans h1, (List.length_map _).le.trans h2,
        (List.length_map _).le.trans h3, (List.length_map _).le.trans h4⟩))
    (fun _ hr => stepQPost_ret (k := 0) _ _ hr) (by omega)

private theorem core_simple_ddh_eq4 {a : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqGapDhIface [a] (authRespTy.prod fgSimTy))
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy)) (sigBE : Expr pqAtomicOps Γ .nat)
    (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (argE : Expr pqAtomicOps (.prod .nat fgAuthShadowAuxTy :: Γ) (embedTy a)) (ρ : Env Γ)
    (hcQ : c.queries gdhChalW gdhWS = 0)
    (hcS : ∀ out ∈ support ((liftGdhComp c).eval
        (.cons (projVal a (argE.eval (.cons (sigBE.eval ρ, auxE.eval ρ) ρ))) .nil)),
      out.2.2.1.length = (simE.eval ρ).2.1.length ∧ out.2.2.2.1.length = (simE.eval ρ).2.2.1.length) :
    StepQPost IsDdhQ
      ((Comp.bind (.ret (.pair sigBE auxE)) (.bind (liftGdh1 c argE)
        (.ret (.pair (.fst .v0) (.pair (.pair (.snd .v0) (.fst .v1)) (.snd .v1)))))).eval ρ)
      0 (CoreEq4 (simE.eval ρ) (auxE.eval ρ)) :=
  stepQPost_let _ _ ρ <| stepQPost_bind (k2 := 0) _ _ _
    (stepQPost_liftCs1_ddh (liftGdhComp c) argE _ ⟨legGdh0_ddh c hcQ _, hcS⟩
      (Post := fun u => u.2.2.1.length = (simE.eval ρ).2.1.length ∧ u.2.2.2.1.length = (simE.eval ρ).2.2.1.length)
      (fun _ hv => ⟨(List.length_map _).trans hv.1, (List.length_map _).trans hv.2⟩))
    (fun _ hr => stepQPost_ret (k := 0) _ _ ⟨hr.1, rfl, hr.2, rfl⟩) (by omega)

private theorem fgCoreArm_sendH_ddh_post (S : Setup) (F : AuthKindFuels) (opk : Bool) {Γ : List (Ty pqAtomicSig)}
    (paE : Expr pqAtomicOps Γ (embedTy a1gParams2Ty)) (simE : Expr pqAtomicOps Γ (embedTy fgSimTy))
    (sigBE : Expr pqAtomicOps Γ .nat) (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (xE : Expr pqAtomicOps Γ authSendQAtomicTy) (ρ : Env Γ) :
    StepQPost IsDdhQ ((fgCoreArm_sendH S F opk paE simE sigBE auxE xE).eval ρ)
      (4 * (simE.eval ρ).2.1.length + (simE.eval ρ).2.2.1.length) (CoreSess4 (simE.eval ρ) (auxE.eval ρ)) := by
  unfold fgCoreArm_sendH
  refine core_sess_ddh_post (fgSend2ShadowCH S F opk) simE sigBE auxE _ ρ ?_
  let ρ0 : Env (.prod .nat fgAuthShadowAuxTy :: Γ) := .cons (sigBE.eval ρ, auxE.eval ρ) ρ
  have h := fgSend2ShadowCH_ddh_post S F opk (projVal _ ((Expr.pair (exprRename Var.succ paE)
    (.pair (exprRename Var.succ simE) (.pair (auxSessSliceE (.snd .v0)) (exprRename Var.succ xE)))).eval ρ0))
  have hSim : projVal fgSimTy ((exprRename Var.succ simE).eval ρ0) = projVal fgSimTy (simE.eval ρ) := by
    rw [exprRename_eval simE Var.succ ρ ρ0 (fun _ => rfl)]
  have eL : (projVal (.prod a1gParams2Ty (.prod fgSimTy (.prod sessAuxLegTy sendQTy)))
      ((Expr.pair (exprRename Var.succ paE)
    (.pair (exprRename Var.succ simE) (.pair (auxSessSliceE (.snd .v0)) (exprRename Var.succ xE)))).eval
        ρ0)).2.1.2.1.length = (simE.eval ρ).2.1.length := by
    change (projVal fgSimTy ((exprRename Var.succ simE).eval ρ0)).2.1.length = _
    rw [hSim]
    exact projVal_list_length _ _
  have eLr : (projVal (.prod a1gParams2Ty (.prod fgSimTy (.prod sessAuxLegTy sendQTy)))
      ((Expr.pair (exprRename Var.succ paE)
    (.pair (exprRename Var.succ simE) (.pair (auxSessSliceE (.snd .v0)) (exprRename Var.succ xE)))).eval
        ρ0)).2.1.2.2.1.length = (simE.eval ρ).2.2.1.length := by
    change (projVal fgSimTy ((exprRename Var.succ simE).eval ρ0)).2.2.1.length = _
    rw [hSim]
    exact projVal_list_length _ _
  have eSl : (projVal (.prod a1gParams2Ty (.prod fgSimTy (.prod sessAuxLegTy sendQTy)))
      ((Expr.pair (exprRename Var.succ paE)
    (.pair (exprRename Var.succ simE) (.pair (auxSessSliceE (.snd .v0)) (exprRename Var.succ xE)))).eval
        ρ0)).2.2.1.1.length = (auxE.eval ρ).1.length := projVal_list_length _ _
  have eSrl : (projVal (.prod a1gParams2Ty (.prod fgSimTy (.prod sessAuxLegTy sendQTy)))
      ((Expr.pair (exprRename Var.succ paE)
    (.pair (exprRename Var.succ simE) (.pair (auxSessSliceE (.snd .v0)) (exprRename Var.succ xE)))).eval
        ρ0)).2.2.1.2.2.1.length = (auxE.eval ρ).2.2.2.1.length := projVal_list_length _ _
  rw [eL, eLr, eSl, eSrl] at h
  exact h

private theorem fgCoreArm_recv_ddh_post (S : Setup) (F : AuthKindFuels) (opk : Bool) {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy)) (sigBE : Expr pqAtomicOps Γ .nat)
    (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy) (xE : Expr pqAtomicOps Γ authRecvQAtomicTy) (ρ : Env Γ) :
    StepQPost IsDdhQ ((fgCoreArm_recv S F opk simE sigBE auxE xE).eval ρ)
      (4 * (simE.eval ρ).2.1.length + (simE.eval ρ).2.2.1.length) (CoreSess4 (simE.eval ρ) (auxE.eval ρ)) := by
  unfold fgCoreArm_recv
  refine core_sess_ddh_post (fgRecvShadowB S F opk) simE sigBE auxE _ ρ ?_
  let ρ0 : Env (.prod .nat fgAuthShadowAuxTy :: Γ) := .cons (sigBE.eval ρ, auxE.eval ρ) ρ
  have h := fgRecvShadowB_ddh_post S F opk (projVal _ ((Expr.pair (exprRename Var.succ simE)
    (.pair (auxSessSliceE (.snd .v0)) (exprRename Var.succ xE))).eval ρ0))
  have hSim : projVal fgSimTy ((exprRename Var.succ simE).eval ρ0) = projVal fgSimTy (simE.eval ρ) := by
    rw [exprRename_eval simE Var.succ ρ ρ0 (fun _ => rfl)]
  have eL : (projVal (.prod fgSimTy (.prod sessAuxLegTy recvQTy)) ((Expr.pair (exprRename Var.succ simE)
    (.pair (auxSessSliceE (.snd .v0)) (exprRename Var.succ xE))).eval ρ0)).1.2.1.length = (simE.eval ρ).2.1.length :=
        by
    change (projVal fgSimTy ((exprRename Var.succ simE).eval ρ0)).2.1.length = _
    rw [hSim]
    exact projVal_list_length _ _
  have eLr : (projVal (.prod fgSimTy (.prod sessAuxLegTy recvQTy)) ((Expr.pair (exprRename Var.succ simE)
    (.pair (auxSessSliceE (.snd .v0)) (exprRename Var.succ xE))).eval ρ0)).1.2.2.1.length =
        (simE.eval ρ).2.2.1.length := by
    change (projVal fgSimTy ((exprRename Var.succ simE).eval ρ0)).2.2.1.length = _
    rw [hSim]
    exact projVal_list_length _ _
  have eSl : (projVal (.prod fgSimTy (.prod sessAuxLegTy recvQTy)) ((Expr.pair (exprRename Var.succ simE)
    (.pair (auxSessSliceE (.snd .v0)) (exprRename Var.succ xE))).eval ρ0)).2.1.1.length = (auxE.eval ρ).1.length :=
        projVal_list_length _ _
  have eSrl : (projVal (.prod fgSimTy (.prod sessAuxLegTy recvQTy)) ((Expr.pair (exprRename Var.succ simE)
    (.pair (auxSessSliceE (.snd .v0)) (exprRename Var.succ xE))).eval ρ0)).2.1.2.2.1.length =
        (auxE.eval ρ).2.2.2.1.length := projVal_list_length _ _
  rw [eL, eLr, eSl, eSrl] at h
  exact h

private theorem a1gGenSpk2LegCH_preserve_roLists (F : AuthKindFuels)
    (inp : (Ty.prod a1gParams2Ty (.prod fgSimTy (.prod .nat (.prod .nat .nat)))).denote) :
    ∀ out ∈ support ((a1gGenSpk2LegCH F).eval (.cons inp .nil)),
      out.2.1.2.1 = inp.2.1.2.1 ∧ out.2.1.2.2.1 = inp.2.1.2.2.1 := by
  intro out hout
  unfold a1gGenSpk2LegCH a1gGenSpk2CH fgGenSpk2CH at hout
  dsimp only [liftGdhComp, letV, bindV, caseOptV, Comp.letC, Comp.iteC, Comp.caseOptC, Comp.eval] at hout
  simp only [pure_bind] at hout
  split at hout
  · split at hout
    · simp only [support_pure, Set.mem_singleton_iff] at hout
      subst hout
      exact ⟨rfl, rfl⟩
    · split at hout
      · simp only [support_pure, Set.mem_singleton_iff] at hout
        subst hout
        exact ⟨rfl, rfl⟩
      · split at hout
        · simp only [support_pure, Set.mem_singleton_iff] at hout
          subst hout
          exact ⟨rfl, rfl⟩
        · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hout
          rcases hout with ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
          exact ⟨rfl, rfl⟩
  · simp only [mem_support_bind_iff] at hout
    obtain ⟨r0, hr0, hout⟩ := hout
    simp only [support_pure, Set.mem_singleton_iff] at hout
    subst hout
    split at hr0
    · simp only [support_pure, Set.mem_singleton_iff] at hr0
      subst hr0
      exact ⟨rfl, rfl⟩
    · split at hr0
      · simp only [support_pure, Set.mem_singleton_iff] at hr0
        subst hr0
        exact ⟨rfl, rfl⟩
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr0
        rcases hr0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
        exact ⟨rfl, rfl⟩

set_option linter.unusedSimpArgs false in
private theorem fgCoreArm_genSPKH_ddh_eq4 (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (paE : Expr pqAtomicOps Γ (embedTy a1gParams2Ty)) (simE : Expr pqAtomicOps Γ (embedTy fgSimTy))
    (sigBE : Expr pqAtomicOps Γ .nat) (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (xE : Expr pqAtomicOps Γ (.prod .nat .nat)) (ρ : Env Γ) :
    StepQPost IsDdhQ ((fgCoreArm_genSPKH F paE simE sigBE auxE xE).eval ρ) 0 (CoreEq4 (simE.eval ρ) (auxE.eval ρ)) :=
        by
  unfold fgCoreArm_genSPKH
  refine stepQPost_let _ _ ρ <| stepQPost_bind (k1 := 0) (k2 := 0) _ _ _
    (stepQPost_liftCs1_ddh (a1gGenSpk2LegCH F) _ _
      (PostLeg := fun out =>
          out.2.1.2.1.length = (simE.eval ρ).2.1.length ∧ out.2.1.2.2.1.length = (simE.eval ρ).2.2.1.length)
      ⟨legacyComp_ddhBound (a1gGenSpk2LegCH F) (le_of_eq (by
        simp [a1gGenSpk2LegCH, a1gGenSpk2CH, fgGenSpk2CH, liftGdhComp, sigChalQ_dsl, Comp.liftChal,
          letV, bindV, caseOptV, Comp.letC, Comp.iteC, Comp.caseOptC, Comp.sampleBytes32C, Comp.sampleRandom64C,
          Comp.queryPrim, Comp.queryPrimC, Comp.queryChal, _root_.SignalPqxdh.LegacyCosted.samplerZeroQueryWeight,
          chalIfaceDdhQueryWeight, gdhWS, _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.primW,
          _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.primWS, Comp.queries])) _,
       fun out hout => by
        obtain ⟨e1, e2⟩ := a1gGenSpk2LegCH_preserve_roLists F _ out hout
        rw [e1, e2]
        change (projVal fgSimTy ((exprRename Var.succ simE).eval _)).2.1.length = _ ∧
          (projVal fgSimTy ((exprRename Var.succ simE).eval _)).2.2.1.length = _
        rw [exprRename_eval simE Var.succ ρ _ (fun _ => rfl)]
        exact ⟨projVal_list_length _ _, projVal_list_length _ _⟩⟩
      (Post := fun u =>
          u.2.1.2.1.length = (simE.eval ρ).2.1.length ∧ u.2.1.2.2.1.length = (simE.eval ρ).2.2.1.length)
      (fun _ hv => ⟨(List.length_map _).trans hv.1, (List.length_map _).trans hv.2⟩))
    (fun _ hr => stepQPost_ret (k := 0) _ _ ⟨hr.1, rfl, hr.2, rfl⟩) (by omega)

private theorem a1gWrapCoreArm_ddh_post (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (stE : Expr pqAtomicOps Γ a1g2ShadowStTy) (core : Comp pqAtomicOps pqAuthSigAndDdhIface Γ fgCoreOutTy) (ρ : Env
        Γ)
    {k : ℕ} {Post4 : (embedTy fgSimTy).denote → fgAuthShadowAuxTy.denote → fgCoreOutTy.denote → Prop}
    (hRefl : ∀ r0 : authRespAtomicTy.denote,
      Post4 (stE.eval ρ).1.1.2 (stE.eval ρ).2 (r0, (((stE.eval ρ).1.1.2, (stE.eval ρ).1.2), (stE.eval ρ).2)))
    (hCore : StepQPost IsDdhQ (core.eval ρ) k (Post4 (stE.eval ρ).1.1.2 (stE.eval ρ).2)) :
    StepQPost IsDdhQ ((a1gWrapCoreArm F stE core).eval ρ) k
      (fun p => Post4 (stE.eval ρ).1.1.2 (stE.eval ρ).2 (p.1, ((p.2.1.1.2, p.2.1.2), p.2.2))) := by
  unfold a1gWrapCoreArm
  dsimp only [Comp.eval]
  split
  · exact ⟨by simp, fun p hp => by simp only [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact hRefl _⟩
  · rw [pure_bind, compRename_eval core Var.succ ρ (.cons ((stE.pair .unit).eval ρ) ρ) (fun _ => rfl)]
    exact stepQPost_bind_pure _ hCore fun _ hr => hr

private theorem a1sDelegateCoreArm_ddh_post (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (stE : Expr pqAtomicOps Γ a1s2ShadowStTy) (core : Comp pqAtomicOps pqAuthSigAndDdhIface Γ fgCoreOutTy) (ρ : Env
        Γ)
    {k : ℕ} {Post4 : (embedTy fgSimTy).denote → fgAuthShadowAuxTy.denote → fgCoreOutTy.denote → Prop}
    (hRefl : ∀ r0 : authRespAtomicTy.denote,
      Post4 (stE.eval ρ).1.1.1.2 (stE.eval ρ).2 (r0, (((stE.eval ρ).1.1.1.2, (stE.eval ρ).1.1.2), (stE.eval ρ).2)))
    (hCore : StepQPost IsDdhQ (core.eval ρ) k (Post4 (stE.eval ρ).1.1.1.2 (stE.eval ρ).2)) :
    StepQPost IsDdhQ ((a1sDelegateCoreArm F stE core).eval ρ) k
      (fun p => Post4 (stE.eval ρ).1.1.1.2 (stE.eval ρ).2 (p.1, ((p.2.1.1.1.2, p.2.1.1.2), p.2.2))) := by
  unfold a1sDelegateCoreArm
  dsimp only [Comp.eval]
  split
  · exact ⟨by simp, fun p hp => by simp only [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact hRefl _⟩
  · rw [pure_bind, compRename_eval core Var.succ ρ (.cons ((stE.pair .unit).eval ρ) ρ) (fun _ => rfl)]
    exact stepQPost_bind_pure _ hCore fun _ hr =>
        by dsimp only [Expr.eval]; rw [a1sPutSimSigB_sim, a1sPutSimSigB_sigB]; exact hr

private theorem a1sWrapNonSendArm_ddh_post (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (stE : Expr pqAtomicOps Γ a1s2ShadowStTy) (core : Comp pqAtomicOps pqAuthSigAndDdhIface Γ fgCoreOutTy) (ρ : Env
        Γ)
    {k : ℕ} {Post4 : (embedTy fgSimTy).denote → fgAuthShadowAuxTy.denote → fgCoreOutTy.denote → Prop}
    (hRefl : ∀ r0 : authRespAtomicTy.denote,
      Post4 (stE.eval ρ).1.1.1.2 (stE.eval ρ).2 (r0, (((stE.eval ρ).1.1.1.2, (stE.eval ρ).1.1.2), (stE.eval ρ).2)))
    (hCore : StepQPost IsDdhQ (core.eval ρ) k (Post4 (stE.eval ρ).1.1.1.2 (stE.eval ρ).2)) :
    StepQPost IsDdhQ ((a1sWrapNonSendArm F stE core).eval ρ) k
      (fun p => Post4 (stE.eval ρ).1.1.1.2 (stE.eval ρ).2 (p.1, ((p.2.1.1.1.2, p.2.1.1.2), p.2.2))) := by
  unfold a1sWrapNonSendArm
  dsimp only [Comp.eval]
  split
  · exact ⟨by simp, fun p hp => by simp only [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact hRefl _⟩
  · exact a1sDelegateCoreArm_ddh_post F stE core ρ hRefl hCore

private theorem simple4_preserve (F : AuthKindFuels) :
    (∀ inp out, out ∈ support ((liftGdhComp (a1gInitPrin2LegC F)).eval (.cons inp .nil)) →
      out.2.2.1 = inp.2.1.2.1 ∧ out.2.2.2.1 = inp.2.1.2.2.1) ∧
    (∀ inp out, out ∈ support ((liftGdhComp (fgCorruptLegC F)).eval (.cons inp .nil)) →
      out.2.2.1 = inp.1.2.1 ∧ out.2.2.2.1 = inp.1.2.2.1) ∧
    (∀ inp out, out ∈ support ((liftGdhComp (fgGenOpkLegC F)).eval (.cons inp .nil)) →
      out.2.2.1 = inp.1.2.1 ∧ out.2.2.2.1 = inp.1.2.2.1) ∧
    (∀ inp out, out ∈ support ((liftGdhComp fgRegisterLegC).eval (.cons inp .nil)) →
      out.2.2.1 = inp.1.2.1 ∧ out.2.2.2.1 = inp.1.2.2.1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro inp out hout
    unfold a1gInitPrin2LegC a1gInitPrin2C at hout
    dsimp only [liftGdhComp, letV, bindV, Comp.letC, Comp.iteC, Comp.eval] at hout
    simp only [pure_bind] at hout
    split at hout
    · simp only [support_pure, Set.mem_singleton_iff] at hout
      subst hout
      exact ⟨rfl, rfl⟩
    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hout
      rcases hout with ⟨_, _, _, _, rfl⟩
      exact ⟨rfl, rfl⟩
  · intro inp out hout
    unfold fgCorruptLegC onBaseF corruptB at hout
    dsimp only [liftGdhComp, letV, bindV, caseOptV, Comp.letC, Comp.caseOptC, Comp.eval] at hout
    simp only [pure_bind, mem_support_bind_iff] at hout
    obtain ⟨_, _, hout⟩ := hout
    simp only [support_pure, Set.mem_singleton_iff] at hout
    subst hout
    exact ⟨rfl, rfl⟩
  · intro inp out hout
    unfold fgGenOpkLegC onBaseF genOpkB at hout
    dsimp only [liftGdhComp, letV, bindV, caseOptV, Comp.letC, Comp.iteC, Comp.caseOptC, Comp.eval] at hout
    simp only [pure_bind, mem_support_bind_iff] at hout
    obtain ⟨_, _, hout⟩ := hout
    simp only [support_pure, Set.mem_singleton_iff] at hout
    subst hout
    exact ⟨rfl, rfl⟩
  · intro inp out hout
    unfold fgRegisterLegC fgRegisterC at hout
    dsimp only [liftGdhComp, letV, bindV, Comp.letC, Comp.iteC, Comp.eval] at hout
    simp only [pure_bind] at hout
    split at hout
    · simp only [support_pure, Set.mem_singleton_iff] at hout
      subst hout
      exact ⟨rfl, rfl⟩
    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hout
      rcases hout with ⟨_, _, _, _, rfl⟩
      exact ⟨rfl, rfl⟩

private theorem fgCoreArm_initPrin_ddh_eq4 (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (paE : Expr pqAtomicOps Γ (embedTy a1gParams2Ty)) (simE : Expr pqAtomicOps Γ (embedTy fgSimTy))
    (sigBE : Expr pqAtomicOps Γ .nat) (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (uE : Expr pqAtomicOps Γ .nat) (ρ : Env Γ) :
    StepQPost IsDdhQ ((fgCoreArm_initPrin F paE simE sigBE auxE uE).eval ρ) 0 (CoreEq4 (simE.eval ρ) (auxE.eval ρ)) :=
        by
  unfold fgCoreArm_initPrin
  refine core_simple_ddh_eq4 (a1gInitPrin2LegC F) simE sigBE auxE _ ρ
    (by simp [a1gInitPrin2LegC, a1gInitPrin2C, letV, bindV, Comp.letC, Comp.iteC, Comp.sampleBytes32C,
        Comp.queryPrimC, gdhChalW, gdhWS, Comp.queries])
    fun out hout => by
      obtain ⟨e1, e2⟩ := (simple4_preserve F).1 _ out hout
      rw [e1, e2]
      change (projVal fgSimTy ((exprRename Var.succ simE).eval _)).2.1.length = _ ∧
          (projVal fgSimTy ((exprRename Var.succ simE).eval _)).2.2.1.length = _
      rw [exprRename_eval simE Var.succ ρ _ (fun _ => rfl)]
      exact ⟨projVal_list_length _ _, projVal_list_length _ _⟩

private theorem fgCoreArm_corrupt_ddh_eq4 (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy)) (sigBE : Expr pqAtomicOps Γ .nat)
    (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy) (uE : Expr pqAtomicOps Γ .nat) (ρ : Env Γ) :
    StepQPost IsDdhQ ((fgCoreArm_corrupt F simE sigBE auxE uE).eval ρ) 0 (CoreEq4 (simE.eval ρ) (auxE.eval ρ)) :=
        by
  unfold fgCoreArm_corrupt
  refine core_simple_ddh_eq4 (fgCorruptLegC F) simE sigBE auxE _ ρ
    (by simp [fgCorruptLegC, onBaseF, corruptB, letV, bindV, caseOptV, Comp.letC, Comp.caseOptC, Comp.queries])
    fun out hout => by
      obtain ⟨e1, e2⟩ := (simple4_preserve F).2.1 _ out hout
      rw [e1, e2]
      change (projVal fgSimTy ((exprRename Var.succ simE).eval _)).2.1.length = _ ∧
          (projVal fgSimTy ((exprRename Var.succ simE).eval _)).2.2.1.length = _
      rw [exprRename_eval simE Var.succ ρ _ (fun _ => rfl)]
      exact ⟨projVal_list_length _ _, projVal_list_length _ _⟩

private theorem fgCoreArm_genOPK_ddh_eq4 (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy)) (sigBE : Expr pqAtomicOps Γ .nat)
    (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy) (xE : Expr pqAtomicOps Γ (.prod .nat (.prod .nat .nat))) (ρ : Env
        Γ) :
    StepQPost IsDdhQ ((fgCoreArm_genOPK F simE sigBE auxE xE).eval ρ) 0 (CoreEq4 (simE.eval ρ) (auxE.eval ρ)) := by
  unfold fgCoreArm_genOPK
  refine core_simple_ddh_eq4 (fgGenOpkLegC F) simE sigBE auxE _ ρ
    (by simp [fgGenOpkLegC, onBaseF, genOpkB, letV, bindV, Comp.letC, Comp.iteC, Comp.sampleBytes32,
        Comp.queryPrim, Comp.queries])
    fun out hout => by
      obtain ⟨e1, e2⟩ := (simple4_preserve F).2.2.1 _ out hout
      rw [e1, e2]
      change (projVal fgSimTy ((exprRename Var.succ simE).eval _)).2.1.length = _ ∧
          (projVal fgSimTy ((exprRename Var.succ simE).eval _)).2.2.1.length = _
      rw [exprRename_eval simE Var.succ ρ _ (fun _ => rfl)]
      exact ⟨projVal_list_length _ _, projVal_list_length _ _⟩

private theorem fgCoreArm_registerKey_ddh_eq4 (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy)) (sigBE : Expr pqAtomicOps Γ .nat)
    (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy) (skE : Expr pqAtomicOps Γ (PB 32)) (ρ : Env Γ) :
    StepQPost IsDdhQ ((fgCoreArm_registerKey simE sigBE auxE skE).eval ρ) 0 (CoreEq4 (simE.eval ρ) (auxE.eval ρ)) :=
        by
  unfold fgCoreArm_registerKey
  refine core_simple_ddh_eq4 fgRegisterLegC simE sigBE auxE _ ρ
    (by simp [fgRegisterLegC, fgRegisterC, letV, bindV, Comp.letC, Comp.iteC, Comp.queryPrimC, gdhChalW,
        Comp.queries])
    fun out hout => by
      obtain ⟨e1, e2⟩ := (simple4_preserve F).2.2.2 _ out hout
      rw [e1, e2]
      change (projVal fgSimTy ((exprRename Var.succ simE).eval _)).2.1.length = _ ∧
          (projVal fgSimTy ((exprRename Var.succ simE).eval _)).2.2.1.length = _
      rw [exprRename_eval simE Var.succ ρ _ (fun _ => rfl)]
      exact ⟨projVal_list_length _ _, projVal_list_length _ _⟩

private def isAuthRoQ {S : Setup} : AuthQuery S → Bool | .roQuery _ => true | _ => false
private def isAuthRootQ {S : Setup} : AuthQuery S → Bool | .roRootQuery _ _ => true | _ => false

/-- Bundled 4-branch DDH step specification for a shadow-indexed handler `hnd`. -/
private structure ShadowDdhSteps (S : Setup) {σ : Ty pqAtomicSig}
    (simOf : σ.denote → (embedTy fgSimTy).denote) (auxOf : σ.denote → fgAuthShadowAuxTy.denote)
    (hnd : Comp pqAtomicOps pqAuthSigAndDdhIface [σ, (authCodec S).Q] (.prod (authCodec S).R σ)) : Prop where
  roStep : ∀ s sec, StepQPost IsDdhQ (hnd.eval (.cons s (.cons ((authCodec S).qenc (.roQuery sec)) .nil)))
    (4 * (auxOf s).1.length)
    (fun p => (simOf p.2).2.1.length ≤ (simOf s).2.1.length + 1 ∧ (auxOf p.2).1.length = (auxOf s).1.length ∧
      (simOf p.2).2.2.1.length = (simOf s).2.2.1.length ∧ (auxOf p.2).2.2.2.1.length = (auxOf s).2.2.2.1.length)
  rootStep : ∀ s rk dh,
      StepQPost IsDdhQ (hnd.eval (.cons s (.cons ((authCodec S).qenc (.roRootQuery rk dh)) .nil)))
    (auxOf s).2.2.2.1.length
    (fun p => (simOf p.2).2.1.length = (simOf s).2.1.length ∧ (auxOf p.2).1.length = (auxOf s).1.length ∧
      (simOf p.2).2.2.1.length ≤ (simOf s).2.2.1.length + 1 ∧ (auxOf p.2).2.2.2.1.length =
          (auxOf s).2.2.2.1.length)
  sessStep : ∀ s t, isAuthSessionQ t = true →
      StepQPost IsDdhQ (hnd.eval (.cons s (.cons ((authCodec S).qenc t) .nil)))
    (4 * (simOf s).2.1.length + (simOf s).2.2.1.length)
    (fun p => (simOf p.2).2.1.length ≤ (simOf s).2.1.length + 1 ∧ (auxOf p.2).1.length ≤ (auxOf s).1.length + 1 ∧
      (simOf p.2).2.2.1.length ≤ (simOf s).2.2.1.length + 1 ∧ (auxOf p.2).2.2.2.1.length ≤ (auxOf s).2.2.2.1.length +
          1)
  otherStep : ∀ s t, isAuthRoQ t = false → isAuthRootQ t = false → isAuthSessionQ t = false →
    StepQPost IsDdhQ (hnd.eval (.cons s (.cons ((authCodec S).qenc t) .nil))) 0
      (fun p => (simOf p.2).2.1.length = (simOf s).2.1.length ∧ (auxOf p.2).1.length = (auxOf s).1.length ∧
        (simOf p.2).2.2.1.length = (simOf s).2.2.1.length ∧ (auxOf p.2).2.2.2.1.length = (auxOf s).2.2.2.1.length)

private theorem simulateQ_handlerImpl_ddhPhi {S : Setup} {σ : Ty pqAtomicSig}
    (simOf : σ.denote → (embedTy fgSimTy).denote) (auxOf : σ.denote → fgAuthShadowAuxTy.denote)
    (hnd : Comp pqAtomicOps pqAuthSigAndDdhIface [σ, (authCodec S).Q] (.prod (authCodec S).R σ))
    (hSt : ShadowDdhSteps S simOf auxOf hnd)
    {α : Type} (oa : OracleComp (unifSpec + authSpec S) α) :
    ∀ (rR rtR sR : ℕ) (s : σ.denote),
      oa.IsQueryBoundP (onGame (G := authSpec S) (fun t => isAuthRoQ t = true)) rR →
      oa.IsQueryBoundP (onGame (G := authSpec S) (fun t => isAuthRootQ t = true)) rtR →
      oa.IsQueryBoundP (onGame (G := authSpec S) (fun t => isAuthSessionQ t = true)) sR →
      ((simulateQ (handlerImpl (I := pqAuthSigAndDdhIface) (C := authCodec S) hnd) oa).run s).IsQueryBoundP IsDdhQ
        (shadowPhi4 (simOf s).2.1.length (auxOf s).1.length (simOf s).2.2.1.length (auxOf s).2.2.2.1.length rR rtR
            sR) := by
  induction oa using OracleComp.inductionOn with
  | pure _ =>
      intro rR rtR sR s _ _ _
      simp [simulateQ_pure]
  | query_bind q mx ih =>
    intro rR rtR sR s hRo hRt hSe
    rw [isQueryBoundP_query_bind_iff] at hRo hRt hSe
    rw [simulateQ_query_bind, StateT.run_bind]
    rcases q with u | t
    · have h1 : (((handlerImpl (I := pqAuthSigAndDdhIface) (C := authCodec S) hnd) (.inl u)).run s).IsQueryBoundP
        IsDdhQ 0 := by
        simpa [handlerImpl] using isQueryBoundP_bind (n := 0) (m := 0) (pqAuthSigAndDdhIface_fwdU_ddhBound u)
          (fun a _ => isQueryBoundP_pure IsDdhQ (a, s) 0)
      refine (isQueryBoundP_bind (m := shadowPhi4 (simOf s).2.1.length (auxOf s).1.length (simOf s).2.2.1.length
          (auxOf s).2.2.2.1.length rR rtR sR) h1 fun p hp => ?_).mono (by omega)
      simp only [handlerImpl, StateT.lift, StateT.run, mem_support_bind_iff, support_pure,
          Set.mem_singleton_iff] at hp
      obtain ⟨a0, _, rfl⟩ := hp
      exact ih a0 rR rtR sR s (by simpa only [onGame, ↓reduceIte] using hRo.2 a0)
        (by simpa only [onGame, ↓reduceIte] using hRt.2 a0) (by simpa only [onGame, ↓reduceIte] using hSe.2 a0)
    · have liftRun : ∀ {k : ℕ} {Post : ((authCodec S).R.prod σ).denote → Prop},
          StepQPost IsDdhQ (hnd.eval (.cons s (.cons ((authCodec S).qenc t) .nil))) k Post →
          (((handlerImpl (I := pqAuthSigAndDdhIface) (C := authCodec S) hnd) (.inr t)).run s).IsQueryBoundP IsDdhQ
              k ∧
            ∀ q0 ∈ support (((handlerImpl (I := pqAuthSigAndDdhIface) (C := authCodec S) hnd) (.inr t)).run s),
              ∃ p, q0 = ((authCodec S).rdec t p.1, p.2) ∧ Post p := fun hst =>
        ⟨by simpa [handlerImpl] using isQueryBoundP_bind (n := _) (m := 0) hst.1
              (fun p _ => isQueryBoundP_pure IsDdhQ ((authCodec S).rdec t p.1, p.2) 0),
         fun q0 hq0 => by
           simp only [handlerImpl, StateT.run, StateT.mk, mem_support_bind_iff, support_pure,
               Set.mem_singleton_iff] at hq0
           obtain ⟨p, hp, rfl⟩ := hq0
           exact ⟨p, rfl, hst.2 p hp⟩⟩
      by_cases hIsRo : isAuthRoQ t = true
      · cases t with
        | roQuery sec =>
          have hPos : 0 < rR := hRo.1.resolve_left (by simp [onGame, isAuthRoQ])
          obtain ⟨r', rfl⟩ : ∃ r', rR = r' + 1 := ⟨rR - 1, by omega⟩
          obtain ⟨hq1, hs1⟩ := liftRun (hSt.roStep s sec)
          refine (isQueryBoundP_bind (n := 4 * (auxOf s).1.length)
            (m := shadowPhiMain ((simOf s).2.1.length + 1) (auxOf s).1.length r' sR +
              shadowPhiRoot (simOf s).2.2.1.length (auxOf s).2.2.2.1.length rtR sR)
            hq1 fun q0 hq0 => ?_).mono ?_
          · obtain ⟨p, rfl, hL, hSl, hLr, hSrl⟩ := hs1 q0 hq0
            refine (ih _ r' rtR sR p.2
              (by simpa only [onGame, show isAuthRoQ (S := S) (.roQuery sec) = true from rfl, ↓reduceIte,
                  Nat.add_sub_cancel] using hRo.2 _)
              (by simpa only [onGame, show isAuthRootQ (S := S) (.roQuery sec) = false from rfl,
                  Bool.false_eq_true, ↓reduceIte] using hRt.2 _)
              (by simpa only [onGame, show isAuthSessionQ (S := S) (.roQuery sec) = false from rfl,
                  Bool.false_eq_true, ↓reduceIte] using hSe.2 _)).mono ?_
            unfold shadowPhi4 shadowPhiMain
            rw [hSl, hLr, hSrl]
            have := Nat.mul_le_mul_left (4 * sR) hL
            omega
          · unfold shadowPhi4
            have := shadowPhiMain_ro (L := (simOf s).2.1.length) (L' := (simOf s).2.1.length + 1)
              (Sl := (auxOf s).1.length) (r' := r') (s := sR) le_rfl; omega
        | _ => cases hIsRo
      · by_cases hIsRt : isAuthRootQ t = true
        · cases t with
          | roRootQuery rk dh =>
            have hPos : 0 < rtR := hRt.1.resolve_left (by simp [onGame, isAuthRootQ])
            obtain ⟨rt', rfl⟩ : ∃ rt', rtR = rt' + 1 := ⟨rtR - 1, by omega⟩
            obtain ⟨hq1, hs1⟩ := liftRun (hSt.rootStep s rk dh)
            refine (isQueryBoundP_bind (n := (auxOf s).2.2.2.1.length)
              (m := shadowPhiMain (simOf s).2.1.length (auxOf s).1.length rR sR +
                shadowPhiRoot ((simOf s).2.2.1.length + 1) (auxOf s).2.2.2.1.length rt' sR)
              hq1 fun q0 hq0 => ?_).mono ?_
            · obtain ⟨p, rfl, hL, hSl, hLr, hSrl⟩ := hs1 q0 hq0
              refine (ih _ rR rt' sR p.2
                (by simpa only [onGame, show isAuthRoQ (S := S) (.roRootQuery rk dh) = false from rfl,
                    Bool.false_eq_true, ↓reduceIte] using hRo.2 _)
                (by simpa only [onGame, show isAuthRootQ (S := S) (.roRootQuery rk dh) = true from rfl,
                    ↓reduceIte, Nat.add_sub_cancel] using hRt.2 _)
                (by simpa only [onGame, show isAuthSessionQ (S := S) (.roRootQuery rk dh) = false from rfl,
                    Bool.false_eq_true, ↓reduceIte] using hSe.2 _)).mono ?_
              unfold shadowPhi4 shadowPhiRoot
              rw [hL, hSl, hSrl]
              have := Nat.mul_le_mul_left sR hLr
              omega
            · unfold shadowPhi4
              have := shadowPhiRoot_ro (Lr := (simOf s).2.2.1.length) (Lr' := (simOf s).2.2.1.length + 1)
                (Srl := (auxOf s).2.2.2.1.length) (rt' := rt') (s := sR) le_rfl; omega
          | _ => cases hIsRt
        · have hF1 := Bool.eq_false_iff.mpr hIsRo
          have hF2 := Bool.eq_false_iff.mpr hIsRt
          by_cases hIsSe : isAuthSessionQ t = true
          · have hPos : 0 < sR := hSe.1.resolve_left (by simp [onGame, hIsSe])
            obtain ⟨s', rfl⟩ : ∃ s', sR = s' + 1 := ⟨sR - 1, by omega⟩
            obtain ⟨hq1, hs1⟩ := liftRun (hSt.sessStep s t hIsSe)
            refine (isQueryBoundP_bind (n := 4 * (simOf s).2.1.length + (simOf s).2.2.1.length)
              (m := shadowPhiMain ((simOf s).2.1.length + 1) ((auxOf s).1.length + 1) rR s' +
                shadowPhiRoot ((simOf s).2.2.1.length + 1) ((auxOf s).2.2.2.1.length + 1) rtR s')
              hq1 fun q0 hq0 => ?_).mono ?_
            · obtain ⟨p, rfl, hL, hSl, hLr, hSrl⟩ := hs1 q0 hq0
              refine (ih _ rR rtR s' p.2
                (by simpa only [onGame, hF1, Bool.false_eq_true, ↓reduceIte] using hRo.2 _)
                (by simpa only [onGame, hF2, Bool.false_eq_true, ↓reduceIte] using hRt.2 _)
                (by simpa only [onGame, hIsSe, ↓reduceIte, Nat.add_sub_cancel] using hSe.2 _)).mono ?_
              unfold shadowPhi4 shadowPhiMain shadowPhiRoot
              have := Nat.mul_le_mul_left (4 * s') hL
              have := Nat.mul_le_mul_left (4 * rR) hSl
              have := Nat.mul_le_mul_left s' hLr
              have := Nat.mul_le_mul_left rtR hSrl
              omega
            · unfold shadowPhi4
              have h1 := shadowPhiMain_sess (L := (simOf s).2.1.length) (L' := (simOf s).2.1.length + 1)
                (Sl := (auxOf s).1.length) (Sl' := (auxOf s).1.length + 1) (r := rR) (s' := s') le_rfl le_rfl
              have h2 := shadowPhiRoot_sess (Lr := (simOf s).2.2.1.length) (Lr' := (simOf s).2.2.1.length + 1)
                (Srl := (auxOf s).2.2.2.1.length) (Srl' := (auxOf s).2.2.2.1.length +
                    1) (rt := rtR) (s' := s') le_rfl le_rfl
              omega
          · have hF3 := Bool.eq_false_iff.mpr hIsSe
            obtain ⟨hq1, hs1⟩ := liftRun (hSt.otherStep s t hF1 hF2 hF3)
            refine (isQueryBoundP_bind (n := 0) (m := shadowPhi4 (simOf s).2.1.length (auxOf s).1.length
                (simOf s).2.2.1.length (auxOf s).2.2.2.1.length rR rtR sR) hq1 fun q0 hq0 => ?_).mono (by omega)
            obtain ⟨p, rfl, hL, hSl, hLr, hSrl⟩ := hs1 q0 hq0
            refine (ih _ rR rtR sR p.2
              (by simpa only [onGame, hF1, Bool.false_eq_true, ↓reduceIte] using hRo.2 _)
              (by simpa only [onGame, hF2, Bool.false_eq_true, ↓reduceIte] using hRt.2 _)
              (by simpa only [onGame, hF3, Bool.false_eq_true, ↓reduceIte] using hSe.2 _)).mono ?_
            rw [hL, hSl, hLr, hSrl]

private theorem authAdv_threeBudgets (S : Setup) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b) :
    A.1.run.IsQueryBoundP (onGame (G := authSpec S) (fun t => isAuthRoQ t = true)) (min b.q_ro b.q_total) ∧
    A.1.run.IsQueryBoundP (onGame (G := authSpec S) (fun t => isAuthRootQ t = true)) (min b.q_roRoot b.q_total) ∧
    A.1.run.IsQueryBoundP (onGame (G := authSpec S) (fun t => isAuthSessionQ t = true))
      (min (min b.q_on b.q_total) S.N_sess_tot) := by
  obtain ⟨hRoRaw, _, _, hRootRaw, hTotRaw, _⟩ := A.2
  have hTotImp : ∀ (P : AuthQuery S → Prop) [DecidablePred P],
      A.1.run.IsQueryBoundP (onGame (G := authSpec S) P) b.q_total :=
    fun _ => isQueryBoundP_of_imp (fun t ht => by rcases t with _ | _; exact ht.elim; rfl) hTotRaw
  refine ⟨?_, ?_, ?_⟩
  · by_cases h1 : b.q_ro ≤ b.q_total
    · rw [Nat.min_eq_left h1]
      exact isQueryBoundP_of_imp (fun t ht =>
          by rcases t with _ | gq; exact ht.elim; cases gq <;> simp_all [onGame, isAuthRoQ, isAuthRoQuery]) hRoRaw
    · rw [Nat.min_eq_right (Nat.le_of_not_le h1)]
      exact hTotImp _
  · by_cases h1 : b.q_roRoot ≤ b.q_total
    · rw [Nat.min_eq_left h1]
      exact isQueryBoundP_of_imp (fun t ht => by rcases t with _ | gq; exact ht.elim; cases gq <;> simp_all [
                                                 onGame, isAuthRootQ, isAuthRoRootQuery]) hRootRaw
    · rw [Nat.min_eq_right (Nat.le_of_not_le h1)]
      exact hTotImp _
  · by_cases h1 : b.q_on ≤ b.q_total
    · rw [Nat.min_eq_left h1]
      exact authAdv_sessionBound_on S b A
    · rw [Nat.min_eq_right (Nat.le_of_not_le h1)]
      by_cases h2 : b.q_total ≤ S.N_sess_tot
      · rw [Nat.min_eq_left h2]
        exact hTotImp _
      · rw [Nat.min_eq_right (Nat.le_of_not_le h2)]
        exact _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.authAdv_sessionBound S b A

private theorem ddhBounded_of_shadowSteps (S : Setup) (b : QueryBudget) {σ rIn out : Ty pqAtomicSig}
    (simOf : σ.denote → (embedTy fgSimTy).denote) (auxOf : σ.denote → fgAuthShadowAuxTy.denote)
    (init : Comp pqAtomicOps pqAuthSigAndDdhIface [rIn] (.prod .unit σ))
    (handle : Comp pqAtomicOps pqAuthSigAndDdhIface [σ, (authCodec S).Q] (.prod (authCodec S).R σ))
    (finish : Comp pqAtomicOps pqAuthSigAndDdhIface [σ, .bool] out)
    (hInitDdh : init.queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight = 0)
    (hHandleDdh : handle.queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 5 * b.q_total)
    (hFinDdh : finish.queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ b.q_total + S.N_dh +
        S.N_sess_tot)
    (x : rIn.denote)
    (hInit0 : ∀ p ∈ support (init.eval (.cons x .nil)),
      (simOf p.2).2.1.length = 0 ∧ (auxOf p.2).1.length = 0 ∧
      (simOf p.2).2.2.1.length = 0 ∧ (auxOf p.2).2.2.2.1.length = 0)
    (hSteps : ShadowDdhSteps S simOf auxOf handle)
    (A : BoundedAdv (AuthAdversary S) b) :
    IsQueryBoundP (spec := PrimBaseSpec + sigAndDdhSpec)
      (({ σ := σ, init := init, handle := handle, finish := finish :
          CostedReduction pqAtomicOps pqAuthSigAndDdhIface (authSpec S) (authCodec S) rIn .unit .bool out }).eval
              (fun _ => A.1.run) x)
      (fun q => isDdhChalQuery q = true) (authGdhQueryBudget S b) := by
  change IsQueryBoundP _ IsDdhQ _
  let M_ro := min b.q_ro b.q_total
  let M_root := min b.q_roRoot b.q_total
  let M_sess := min (min b.q_on b.q_total) S.N_sess_tot
  by_cases hQuad : 5 * b.q_total ^ 2 ≤ (4 * M_ro + M_root) * M_sess + 3 * M_sess * (M_sess - 1)
  · refine (({ σ := σ, init := init, handle := handle, finish := finish :
        CostedReduction pqAtomicOps pqAuthSigAndDdhIface (authSpec S) (authCodec S) rIn .unit .bool
            out }).queryBound_eval
      IsDdhQ authChalIfaceDdhQueryWeight
      samplerZeroQueryWeight pqAuthSigAndDdhIface_ddhW_hw pqAuthSigAndDdhIface_fwdU_ddhBound
      (fun _ => A.1.run) b.q_total (authAdv_gameBound S b A) x).mono ?_
    have hMul := Nat.mul_le_mul_left b.q_total hHandleDdh
    have hSq : b.q_total * (5 * b.q_total) = 5 * b.q_total ^ 2 := by ring
    unfold authGdhQueryBudget
    dsimp only [CostedReduction.totalQueries]
    rw [Nat.min_eq_left hQuad, hInitDdh]
    exact (Nat.add_le_add (Nat.add_le_add le_rfl (hMul.trans hSq.le)) hFinDdh).trans (by omega)
  · have hBil := Nat.le_of_not_le hQuad
    obtain ⟨hRoB, hRtB, hSeB⟩ := authAdv_threeBudgets S b A
    unfold CostedReduction.eval CostedReduction.impl authGdhQueryBudget
    dsimp only
    rw [Nat.min_eq_right hBil]
    refine (isQueryBoundP_bind (n := 0)
      (m := (4 * M_ro + M_root) * M_sess + 3 * M_sess * (M_sess - 1) + (b.q_total + S.N_dh + S.N_sess_tot))
      (atomicComp_ddhZero _ hInitDdh (.cons x .nil)) fun p hp => ?_).mono (by omega)
    obtain ⟨h0L, h0Sl, h0Lr, h0Srl⟩ := hInit0 p hp
    refine isQueryBoundP_bind ((simulateQ_handlerImpl_ddhPhi simOf auxOf handle hSteps A.1.run M_ro M_root M_sess
        p.2 hRoB hRtB hSeB).mono (by
      rw [h0L, h0Sl, h0Lr, h0Srl]
      unfold shadowPhi4 shadowPhiMain shadowPhiRoot
      nlinarith))
      fun q _ => atomicComp_ddhBound _ hFinDdh (.cons q.2 (.cons q.1 .nil))

private theorem a1g2KindHandleH_eval_qenc (S : Setup) (b : QueryBudget) (s : a1g2ShadowStTy.denote) (t : AuthQuery
    S) :
    let F := AuthKindFuels.ofBudget S b
    (a1g2KindHandleH S b : Comp pqAtomicOps pqAuthSigAndDdhIface [a1g2ShadowStTy,
        (authCodec S).Q] ((authCodec S).R.prod a1g2ShadowStTy)).eval
        (.cons s (.cons ((authCodec S).qenc t) .nil)) =
      dispatchAuthQEval (.cons s (.cons ((authCodec S).qenc t) .nil)) t
        (a1gArm_initPrin F) (a1gArm_corrupt F) (a1gArm_genSPKH F) (a1gArm_genOPK F)
        (a1gArm_sendH S F true) (a1gArm_sendH S F false) (a1gArm_recv S F true) (a1gArm_recv S F false)
        (a1gArm_roQuery F) (a1gArm_roRootQueryH F) (a1gArm_revealDh F) (a1gArm_registerKey F) := by
  dsimp only [a1g2KindHandleH]
  exact dispatchAuthQ_eval_qenc .v1 _ t rfl _ _ _ _ _ _ _ _ _ _ _ _

private theorem a1g2KindHandleH_ddhSteps_sess (S : Setup) (b : QueryBudget) (s : a1g2ShadowStTy.denote) (t :
    AuthQuery S) (ht : isAuthSessionQ t = true) :
    StepQPost IsDdhQ ((a1g2KindHandleH S b).eval (.cons s (.cons ((authCodec S).qenc t) .nil)))
      (4 * s.1.1.2.2.1.length + s.1.1.2.2.2.1.length)
      (fun p => p.2.1.1.2.2.1.length ≤ s.1.1.2.2.1.length + 1 ∧ p.2.2.1.length ≤ s.2.1.length + 1 ∧
        p.2.1.1.2.2.2.1.length ≤ s.1.1.2.2.2.1.length + 1 ∧ p.2.2.2.2.2.1.length ≤ s.2.2.2.2.1.length + 1) := by
  let F := AuthKindFuels.ofBudget S b
  erw [a1g2KindHandleH_eval_qenc]
  cases t with
  | sendOPK _ _ _ _ _ =>
    dsimp only [dispatchAuthQEval, authCodec, _root_.SignalPqxdh.Costed.authQenc, a1gArm_sendH]
    exact a1gWrapCoreArm_ddh_post (Post4 := CoreSess4) F .v1 _ _ (fun _ =>
        ⟨Nat.le_succ _, Nat.le_succ _, Nat.le_succ _,
            Nat.le_succ _⟩) (fgCoreArm_sendH_ddh_post S F true _ _ _ _ _ _)
  | sendNoOPK _ _ _ _ _ =>
    dsimp only [dispatchAuthQEval, authCodec, _root_.SignalPqxdh.Costed.authQenc, a1gArm_sendH]
    exact a1gWrapCoreArm_ddh_post (Post4 := CoreSess4) F .v1 _ _ (fun _ =>
        ⟨Nat.le_succ _, Nat.le_succ _, Nat.le_succ _,
            Nat.le_succ _⟩) (fgCoreArm_sendH_ddh_post S F false _ _ _ _ _ _)
  | recvOPK _ _ _ _ =>
    dsimp only [dispatchAuthQEval, authCodec, _root_.SignalPqxdh.Costed.authQenc, a1gArm_recv]
    exact a1gWrapCoreArm_ddh_post (Post4 := CoreSess4) F .v1 _ _ (fun _ =>
        ⟨Nat.le_succ _, Nat.le_succ _, Nat.le_succ _, Nat.le_succ _⟩) (fgCoreArm_recv_ddh_post S F true _ _ _ _ _)
  | recvNoOPK _ _ _ _ =>
    dsimp only [dispatchAuthQEval, authCodec, _root_.SignalPqxdh.Costed.authQenc, a1gArm_recv]
    exact a1gWrapCoreArm_ddh_post (Post4 := CoreSess4) F .v1 _ _ (fun _ =>
        ⟨Nat.le_succ _, Nat.le_succ _, Nat.le_succ _, Nat.le_succ _⟩) (fgCoreArm_recv_ddh_post S F false _ _ _ _ _)
  | _ => cases ht

private theorem a1gArm_registerKey_ddh_eq4 (F : AuthKindFuels) (ρ : Env [PB 32, a1g2ShadowStTy,
    authQueryAtomicTy]) :
    StepQPost IsDdhQ ((a1gArm_registerKey F).eval ρ) 0
      (fun p => p.2.1.1.2.2.1.length = (ρ.get (.vs .vz)).1.1.2.2.1.length ∧ p.2.2.1.length =
          (ρ.get (.vs .vz)).2.1.length ∧
        p.2.1.1.2.2.2.1.length = (ρ.get (.vs .vz)).1.1.2.2.2.1.length ∧ p.2.2.2.2.2.1.length =
            (ρ.get (.vs .vz)).2.2.2.2.1.length) := by
  dsimp only [a1gArm_registerKey]
  exact a1gWrapCoreArm_ddh_post (Post4 := CoreEq4) F .v1 _ _ (fun _ =>
      ⟨rfl, rfl, rfl, rfl⟩) (fgCoreArm_registerKey_ddh_eq4 F _ _ _ _ _)

private theorem a1gArm_genOPK_ddh_eq4 (F : AuthKindFuels) (ρ : Env [.prod .nat (.prod .nat .nat), a1g2ShadowStTy,
    authQueryAtomicTy]) :
    StepQPost IsDdhQ ((a1gArm_genOPK F).eval ρ) 0
      (fun p => p.2.1.1.2.2.1.length = (ρ.get (.vs .vz)).1.1.2.2.1.length ∧ p.2.2.1.length =
          (ρ.get (.vs .vz)).2.1.length ∧
        p.2.1.1.2.2.2.1.length = (ρ.get (.vs .vz)).1.1.2.2.2.1.length ∧ p.2.2.2.2.2.1.length =
            (ρ.get (.vs .vz)).2.2.2.2.1.length) := by
  dsimp only [a1gArm_genOPK]
  exact a1gWrapCoreArm_ddh_post (Post4 := CoreEq4) F .v1 _ _ (fun _ =>
      ⟨rfl, rfl, rfl, rfl⟩) (fgCoreArm_genOPK_ddh_eq4 F _ _ _ _ _)

private theorem a1gArm_initPrin_ddh_eq4 (F : AuthKindFuels) (ρ : Env [.nat, a1g2ShadowStTy, authQueryAtomicTy]) :
    StepQPost IsDdhQ ((a1gArm_initPrin F).eval ρ) 0
      (fun p => p.2.1.1.2.2.1.length = (ρ.get (.vs .vz)).1.1.2.2.1.length ∧ p.2.2.1.length =
          (ρ.get (.vs .vz)).2.1.length ∧
        p.2.1.1.2.2.2.1.length = (ρ.get (.vs .vz)).1.1.2.2.2.1.length ∧ p.2.2.2.2.2.1.length =
            (ρ.get (.vs .vz)).2.2.2.2.1.length) := by
  dsimp only [a1gArm_initPrin]
  exact a1gWrapCoreArm_ddh_post (Post4 := CoreEq4) F .v1 _ _ (fun _ =>
      ⟨rfl, rfl, rfl, rfl⟩) (fgCoreArm_initPrin_ddh_eq4 F _ _ _ _ _ _)

private theorem a1gArm_corrupt_ddh_eq4 (F : AuthKindFuels) (ρ : Env [.nat, a1g2ShadowStTy, authQueryAtomicTy]) :
    StepQPost IsDdhQ ((a1gArm_corrupt F).eval ρ) 0
      (fun p => p.2.1.1.2.2.1.length = (ρ.get (.vs .vz)).1.1.2.2.1.length ∧ p.2.2.1.length =
          (ρ.get (.vs .vz)).2.1.length ∧
        p.2.1.1.2.2.2.1.length = (ρ.get (.vs .vz)).1.1.2.2.2.1.length ∧ p.2.2.2.2.2.1.length =
            (ρ.get (.vs .vz)).2.2.2.2.1.length) := by
  dsimp only [a1gArm_corrupt]
  exact a1gWrapCoreArm_ddh_post (Post4 := CoreEq4) F .v1 _ _ (fun _ =>
      ⟨rfl, rfl, rfl, rfl⟩) (fgCoreArm_corrupt_ddh_eq4 F _ _ _ _ _)

private theorem a1gArm_genSPKH_ddh_eq4 (F : AuthKindFuels) (ρ : Env [.prod .nat .nat, a1g2ShadowStTy,
    authQueryAtomicTy]) :
    StepQPost IsDdhQ ((a1gArm_genSPKH F).eval ρ) 0
      (fun p => p.2.1.1.2.2.1.length = (ρ.get (.vs .vz)).1.1.2.2.1.length ∧ p.2.2.1.length =
          (ρ.get (.vs .vz)).2.1.length ∧
        p.2.1.1.2.2.2.1.length = (ρ.get (.vs .vz)).1.1.2.2.2.1.length ∧ p.2.2.2.2.2.1.length =
            (ρ.get (.vs .vz)).2.2.2.2.1.length) := by
  dsimp only [a1gArm_genSPKH]
  exact a1gWrapCoreArm_ddh_post (Post4 := CoreEq4) F .v1 _ _ (fun _ =>
      ⟨rfl, rfl, rfl, rfl⟩) (fgCoreArm_genSPKH_ddh_eq4 F _ _ _ _ _ _)

private theorem a1gArm_revealDh_ddh_eq4 (F : AuthKindFuels) (ρ : Env [.unit, a1g2ShadowStTy, authQueryAtomicTy]) :
    StepQPost IsDdhQ ((a1gArm_revealDh F).eval ρ) 0
      (fun p => p.2.1.1.2.2.1.length = (ρ.get (.vs .vz)).1.1.2.2.1.length ∧ p.2.2.1.length =
          (ρ.get (.vs .vz)).2.1.length ∧
        p.2.1.1.2.2.2.1.length = (ρ.get (.vs .vz)).1.1.2.2.2.1.length ∧ p.2.2.2.2.2.1.length =
            (ρ.get (.vs .vz)).2.2.2.2.1.length) := by
  dsimp only [a1gArm_revealDh, fgCoreArm_revealDh]
  exact a1gWrapCoreArm_ddh_post (Post4 := CoreEq4) F .v1 _ _ (fun _ =>
      ⟨rfl, rfl, rfl, rfl⟩) (stepQPost_ret _ _ ⟨rfl, rfl, rfl, rfl⟩)

private theorem a1g2KindHandleH_ddhSteps_other (S : Setup) (b : QueryBudget) (s : a1g2ShadowStTy.denote) (t :
    AuthQuery S)
    (hRoF : isAuthRoQ t = false) (hRtF : isAuthRootQ t = false) (hSeF : isAuthSessionQ t = false) :
    StepQPost IsDdhQ ((a1g2KindHandleH S b).eval (.cons s (.cons ((authCodec S).qenc t) .nil))) 0
      (fun p => p.2.1.1.2.2.1.length = s.1.1.2.2.1.length ∧ p.2.2.1.length = s.2.1.length ∧
        p.2.1.1.2.2.2.1.length = s.1.1.2.2.2.1.length ∧ p.2.2.2.2.2.1.length = s.2.2.2.2.1.length) := by
  let F := AuthKindFuels.ofBudget S b
  erw [a1g2KindHandleH_eval_qenc]
  cases t with
  | initPrin _ =>
      dsimp only [dispatchAuthQEval, authCodec, _root_.SignalPqxdh.Costed.authQenc]
      exact a1gArm_initPrin_ddh_eq4 F _
  | corruptIK _ =>
      dsimp only [dispatchAuthQEval, authCodec, _root_.SignalPqxdh.Costed.authQenc]
      exact a1gArm_corrupt_ddh_eq4 F _
  | genSPK _ _ =>
      dsimp only [dispatchAuthQEval, authCodec, _root_.SignalPqxdh.Costed.authQenc]
      exact a1gArm_genSPKH_ddh_eq4 F _
  | genOPK _ _ _ =>
      dsimp only [dispatchAuthQEval, authCodec, _root_.SignalPqxdh.Costed.authQenc]
      exact a1gArm_genOPK_ddh_eq4 F _
  | revealDhSecrets =>
      dsimp only [dispatchAuthQEval, authCodec, _root_.SignalPqxdh.Costed.authQenc]
      exact a1gArm_revealDh_ddh_eq4 F _
  | registerKey _ =>
      dsimp only [dispatchAuthQEval, authCodec, _root_.SignalPqxdh.Costed.authQenc]
      exact a1gArm_registerKey_ddh_eq4 F _
  | roQuery _ => cases hRoF
  | roRootQuery _ _ => cases hRtF
  | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => cases hSeF

private theorem a1g2KindHandleH_ddhSteps (S : Setup) (b : QueryBudget) :
    ShadowDdhSteps S (fun s : a1g2ShadowStTy.denote => s.1.1.2) (fun s => s.2) (a1g2KindHandleH S b) := by
  let F := AuthKindFuels.ofBudget S b
  refine ⟨?_, ?_, a1g2KindHandleH_ddhSteps_sess S b, a1g2KindHandleH_ddhSteps_other S b⟩
  · intro s sec
    erw [a1g2KindHandleH_eval_qenc]
    dsimp only [dispatchAuthQEval, authCodec, _root_.SignalPqxdh.Costed.authQenc, a1gArm_roQuery]
    exact a1gWrapCoreArm_ddh_post (Post4 := CoreRo4) F .v1 _ _ (fun _ => ⟨Nat.le_succ _, rfl, rfl, rfl⟩)
      (fgCoreArm_roQuery_ddh_post F _ _ _ _ _)
  · intro s rk dh
    erw [a1g2KindHandleH_eval_qenc]
    dsimp only [dispatchAuthQEval, authCodec, _root_.SignalPqxdh.Costed.authQenc, a1gArm_roRootQueryH]
    exact a1gWrapCoreArm_ddh_post (Post4 := CoreRoot4) F .v1 _ _ (fun _ => ⟨rfl, rfl, Nat.le_succ _, rfl⟩)
      (fgCoreArm_roRootQueryH_ddh_post F _ _ _ _ _)

theorem a1g2KindHandleH_of_init_ddhBounded (S : Setup) (b : QueryBudget)
    (init : Comp pqAtomicOps pqAuthSigAndDdhIface [.prod (PB 32) (PB 32)] (.prod .unit a1g2ShadowStTy))
    (hInitDdh : init.queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight = 0)
    (hInit0 : ∀ (uv : Bytes × Bytes), ∀ p ∈ support (init.eval (.cons uv .nil)),
      p.2.1.1.2.2.1.length = 0 ∧ p.2.2.1.length = 0 ∧
      p.2.1.1.2.2.2.1.length = 0 ∧ p.2.2.2.2.2.1.length = 0)
    (A : BoundedAdv (AuthAdversary S) b) (U V : Bytes) :
    let prog : CostedReduction pqAtomicOps pqAuthSigAndDdhIface (authSpec S) (authCodec S)
      (.prod (PB 32) (PB 32)) .unit .bool (PB 32) :=
      { σ := a1g2ShadowStTy, init := init, handle := a1g2KindHandleH S b, finish := a1g2KindFinish S b }
    IsQueryBoundP (spec := PrimBaseSpec + sigAndDdhSpec) (prog.eval (fun _ => A.1.run) (U, V))
      (fun q => isDdhChalQuery q = true) (authGdhQueryBudget S b) :=
  ddhBounded_of_shadowSteps S b (fun s : a1g2ShadowStTy.denote => s.1.1.2) (fun s => s.2)
    init (a1g2KindHandleH S b) (a1g2KindFinish S b)
    hInitDdh (a1g2KindHandleH_ddhQueries_le S b) (a1g2KindFinish_ddh_le S b) (U, V)
    (hInit0 (U, V)) (a1g2KindHandleH_ddhSteps S b) A

theorem a1g2KindProgH_ddhBounded (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (U V : Bytes) :
    IsQueryBoundP (spec := PrimBaseSpec + sigAndDdhSpec)
      ((a1g2KindProgH S b).eval (fun _ => A.1.run) (U, V))
      (fun q => isDdhChalQuery q = true) (authGdhQueryBudget S b) :=
  a1g2KindHandleH_of_init_ddhBounded S b (a1g2KindInit S b) (a1g2KindInit_ddh_eq S b)
    (fun uv p hp => by
      obtain ⟨r0, hr0, rfl⟩ := mem_support_comp_bind_ret _ _ _ hp
      rw [mapComp_tlAuthSigDdh_eval_nil (a1g2InitDsl S b.q_total) (comp_queries_zero_of_zero (fun _ => rfl) _) uv,
        support_map, Set.mem_image] at hr0
      obtain ⟨r1, hr1, rfl⟩ := hr0
      obtain ⟨_, hr2, rfl⟩ := mem_support_comp_bind_ret _ _ _ hr1
      obtain ⟨_, _, hr2⟩ := mem_support_comp_bind _ _ _ hr2
      obtain ⟨_, _, hr2⟩ := mem_support_comp_bind _ _ _ hr2
      obtain ⟨_, _, rfl⟩ := mem_support_comp_bind_ret _ _ _ hr2
      exact ⟨rfl, rfl, rfl, rfl⟩)
    A U V

private theorem a1sArm_sendH_ddh_post (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (ρ : Env [authSendQAtomicTy, a1s2ShadowStTy, authQueryAtomicTy]) :
    StepQPost IsDdhQ ((a1sArm_sendH S F opk).eval ρ)
      (4 * (ρ.get (.vs .vz)).1.1.1.2.2.1.length + (ρ.get (.vs .vz)).1.1.1.2.2.2.1.length)
      (fun p => p.2.1.1.1.2.2.1.length ≤ (ρ.get (.vs .vz)).1.1.1.2.2.1.length + 1 ∧
        p.2.2.1.length ≤ (ρ.get (.vs .vz)).2.1.length + 1 ∧
        p.2.1.1.1.2.2.2.1.length ≤ (ρ.get (.vs .vz)).1.1.1.2.2.2.1.length + 1 ∧
        p.2.2.2.2.2.1.length ≤ (ρ.get (.vs .vz)).2.2.2.2.1.length + 1) := by
  have hRefl := And.intro (Nat.le_succ (ρ.get (.vs .vz)).1.1.1.2.2.1.length)
    (And.intro (Nat.le_succ (ρ.get (.vs .vz)).2.1.length)
      (And.intro (Nat.le_succ (ρ.get (.vs .vz)).1.1.1.2.2.2.1.length) (Nat.le_succ
          (ρ.get (.vs .vz)).2.2.2.2.1.length)))
  unfold a1sArm_sendH
  with_reducible refine stepQPost_ite _ _ _ ρ ?_ ?_
  · exact stepQPost_ret _ _ hRefl
  have hChk : StepQPost IsDdhQ ((liftCs1 (a1sSendCheckLegCH S F) (.pair (.fst .v1) .v0)).eval ρ) 0
      (fun res => ∀ rL, res = Sum.inl rL → rL.2.1 = (ρ.get (.vs .vz)).1.1) :=
    stepQPost_liftCs1_ddh (a1sSendCheckLegCH S F) (.pair (.fst .v1) .v0) ρ
      ⟨legacyComp_ddhBound _ (le_of_eq (by
        simp [a1sSendCheckLegCH, extractHC, honestPeerHC, findHonestHC, liftBase,
          letV, bindV, findMV, Comp.letC, Comp.iteC, Comp.findBoundedM, Comp.queryPrim,
          chalIfaceDdhQueryWeight, Comp.queries])) _, a1sSendCheckLegCH_preserve_st S F _⟩
      (fun _ hOut _ hEq => a1sSendCheckLegCH_embed_hit ρ hOut hEq)
  with_reducible refine stepQPost_bind (k1 := 0) _ _ ρ hChk ?_ (Nat.zero_add _).le
  intro res hres
  with_reducible refine stepQPost_caseSum_v0 res _ _ ρ ?_ ?_
  · intro rL hEq
    refine stepQPost_ret _ _ ?_
    change rL.2.1.1.2.2.1.length ≤ _ ∧ _ ∧ rL.2.1.1.2.2.2.1.length ≤ _ ∧ _
    rw [hres rL hEq]
    exact hRefl
  · intro uR _
    have hCore : StepQPost IsDdhQ
        ((fgCoreArm_sendH S F opk (a1sCaseAPa2AtomicE (.fst .v3)) (a1sSimAtomicE (.fst .v3))
          (a1sSigBAtomicE (.fst .v3)) (.snd .v3) .v2).eval (.cons uR (.cons res ρ)))
        (4 * ((Expr.v3 : Expr pqAtomicOps _ a1s2ShadowStTy).eval (.cons uR (.cons res ρ))).1.1.1.2.2.1.length +
          ((Expr.v3 : Expr pqAtomicOps _ a1s2ShadowStTy).eval (.cons uR (.cons res ρ))).1.1.1.2.2.2.1.length)
        (CoreSess4 ((Expr.v3 : Expr pqAtomicOps _ a1s2ShadowStTy).eval (.cons uR (.cons res ρ))).1.1.1.2
          ((Expr.v3 : Expr pqAtomicOps _ a1s2ShadowStTy).eval (.cons uR (.cons res ρ))).2) := by
      have h := fgCoreArm_sendH_ddh_post S F opk
        (a1sCaseAPa2AtomicE (.fst .v3)) (a1sSimAtomicE (.fst .v3))
        (a1sSigBAtomicE (.fst .v3)) (.snd .v3) .v2 (.cons uR (.cons res ρ))
      generalize ((fgCoreArm_sendH S F opk (a1sCaseAPa2AtomicE (.fst .v3)) (a1sSimAtomicE (.fst .v3))
        (a1sSigBAtomicE (.fst .v3)) (.snd .v3) .v2).eval (.cons uR (.cons res ρ))) = comp at h ⊢
      exact h
    have hDel := a1sDelegateCoreArm_ddh_post (Post4 := CoreSess4) F .v3
      (fgCoreArm_sendH S F opk (a1sCaseAPa2AtomicE (.fst .v3)) (a1sSimAtomicE (.fst .v3))
        (a1sSigBAtomicE (.fst .v3)) (.snd .v3) .v2)
      (.cons uR (.cons res ρ))
      (fun _ => hRefl) hCore
    generalize ((a1sDelegateCoreArm F .v3
      (fgCoreArm_sendH S F opk (a1sCaseAPa2AtomicE (.fst .v3)) (a1sSimAtomicE (.fst .v3))
        (a1sSigBAtomicE (.fst .v3)) (.snd .v3) .v2)).eval (.cons uR (.cons res ρ))) = comp at hDel ⊢
    exact hDel

private theorem a1s2KindHandleH_eval_qenc (S : Setup) (b : QueryBudget) (s : a1s2ShadowStTy.denote) (t : AuthQuery
    S) :
    let F := AuthKindFuels.ofBudget S b
    (a1s2KindHandleH S b : Comp pqAtomicOps pqAuthSigAndDdhIface [a1s2ShadowStTy,
        (authCodec S).Q] ((authCodec S).R.prod a1s2ShadowStTy)).eval
        (.cons s (.cons ((authCodec S).qenc t) .nil)) =
      dispatchAuthQEval (.cons s (.cons ((authCodec S).qenc t) .nil)) t
        (a1sArm_initPrin F) (a1sArm_corrupt F) (a1sArm_genSPKH F) (a1sArm_genOPK F)
        (a1sArm_sendH S F true) (a1sArm_sendH S F false) (a1sArm_recv S F true) (a1sArm_recv S F false)
        (a1sArm_roQuery F) (a1sArm_roRootQueryH F) (a1sArm_revealDh F) (a1sArm_registerKey F) := by
  dsimp only [a1s2KindHandleH]
  exact dispatchAuthQ_eval_qenc .v1 _ t rfl _ _ _ _ _ _ _ _ _ _ _ _

private theorem a1s2KindHandleH_ddhSteps_sess (S : Setup) (b : QueryBudget) (s : a1s2ShadowStTy.denote) (t :
    AuthQuery S) (ht : isAuthSessionQ t = true) :
    StepQPost IsDdhQ ((a1s2KindHandleH S b).eval (.cons s (.cons ((authCodec S).qenc t) .nil)))
      (4 * s.1.1.1.2.2.1.length + s.1.1.1.2.2.2.1.length)
      (fun p => p.2.1.1.1.2.2.1.length ≤ s.1.1.1.2.2.1.length + 1 ∧ p.2.2.1.length ≤ s.2.1.length + 1 ∧
        p.2.1.1.1.2.2.2.1.length ≤ s.1.1.1.2.2.2.1.length + 1 ∧ p.2.2.2.2.2.1.length ≤ s.2.2.2.2.1.length + 1) :=
            by
  let F := AuthKindFuels.ofBudget S b
  erw [a1s2KindHandleH_eval_qenc]
  cases t with
  | sendOPK _ _ _ _ _ =>
    dsimp only [dispatchAuthQEval, authCodec, _root_.SignalPqxdh.Costed.authQenc]
    exact a1sArm_sendH_ddh_post S F true _
  | sendNoOPK _ _ _ _ _ =>
    dsimp only [dispatchAuthQEval, authCodec, _root_.SignalPqxdh.Costed.authQenc]
    exact a1sArm_sendH_ddh_post S F false _
  | recvOPK _ _ _ _ =>
    dsimp only [dispatchAuthQEval, authCodec, _root_.SignalPqxdh.Costed.authQenc, a1sArm_recv, a1sSimAtomicE,
        a1sSigBAtomicE]
    exact a1sWrapNonSendArm_ddh_post (Post4 := CoreSess4) F .v1 _ _ (fun _ =>
        ⟨Nat.le_succ _, Nat.le_succ _, Nat.le_succ _, Nat.le_succ _⟩) (fgCoreArm_recv_ddh_post S F true _ _ _ _ _)
  | recvNoOPK _ _ _ _ =>
    dsimp only [dispatchAuthQEval, authCodec, _root_.SignalPqxdh.Costed.authQenc, a1sArm_recv, a1sSimAtomicE,
        a1sSigBAtomicE]
    exact a1sWrapNonSendArm_ddh_post (Post4 := CoreSess4) F .v1 _ _ (fun _ =>
        ⟨Nat.le_succ _, Nat.le_succ _, Nat.le_succ _, Nat.le_succ _⟩) (fgCoreArm_recv_ddh_post S F false _ _ _ _ _)
  | _ => cases ht

private theorem a1sArm_registerKey_ddh_eq4 (F : AuthKindFuels) (ρ : Env [PB 32, a1s2ShadowStTy,
    authQueryAtomicTy]) :
    StepQPost IsDdhQ ((a1sArm_registerKey F).eval ρ) 0
      (fun p => p.2.1.1.1.2.2.1.length = (ρ.get (.vs .vz)).1.1.1.2.2.1.length ∧ p.2.2.1.length =
          (ρ.get (.vs .vz)).2.1.length ∧
        p.2.1.1.1.2.2.2.1.length = (ρ.get (.vs .vz)).1.1.1.2.2.2.1.length ∧ p.2.2.2.2.2.1.length =
            (ρ.get (.vs .vz)).2.2.2.2.1.length) := by
  dsimp only [a1sArm_registerKey, a1sSimAtomicE, a1sSigBAtomicE]
  exact a1sWrapNonSendArm_ddh_post (Post4 := CoreEq4) F .v1 _ _ (fun _ =>
      ⟨rfl, rfl, rfl, rfl⟩) (fgCoreArm_registerKey_ddh_eq4 F _ _ _ _ _)

private theorem a1sArm_genOPK_ddh_eq4 (F : AuthKindFuels) (ρ : Env [.prod .nat (.prod .nat .nat), a1s2ShadowStTy,
    authQueryAtomicTy]) :
    StepQPost IsDdhQ ((a1sArm_genOPK F).eval ρ) 0
      (fun p => p.2.1.1.1.2.2.1.length = (ρ.get (.vs .vz)).1.1.1.2.2.1.length ∧ p.2.2.1.length =
          (ρ.get (.vs .vz)).2.1.length ∧
        p.2.1.1.1.2.2.2.1.length = (ρ.get (.vs .vz)).1.1.1.2.2.2.1.length ∧ p.2.2.2.2.2.1.length =
            (ρ.get (.vs .vz)).2.2.2.2.1.length) := by
  dsimp only [a1sArm_genOPK, a1sSimAtomicE, a1sSigBAtomicE]
  exact a1sWrapNonSendArm_ddh_post (Post4 := CoreEq4) F .v1 _ _ (fun _ =>
      ⟨rfl, rfl, rfl, rfl⟩) (fgCoreArm_genOPK_ddh_eq4 F _ _ _ _ _)

private theorem a1sArm_initPrin_ddh_eq4 (F : AuthKindFuels) (ρ : Env [.nat, a1s2ShadowStTy, authQueryAtomicTy]) :
    StepQPost IsDdhQ ((a1sArm_initPrin F).eval ρ) 0
      (fun p => p.2.1.1.1.2.2.1.length = (ρ.get (.vs .vz)).1.1.1.2.2.1.length ∧ p.2.2.1.length =
          (ρ.get (.vs .vz)).2.1.length ∧
        p.2.1.1.1.2.2.2.1.length = (ρ.get (.vs .vz)).1.1.1.2.2.2.1.length ∧ p.2.2.2.2.2.1.length =
            (ρ.get (.vs .vz)).2.2.2.2.1.length) := by
  dsimp only [a1sArm_initPrin, a1sSimAtomicE, a1sSigBAtomicE]
  exact a1sWrapNonSendArm_ddh_post (Post4 := CoreEq4) F .v1 _ _ (fun _ =>
      ⟨rfl, rfl, rfl, rfl⟩) (fgCoreArm_initPrin_ddh_eq4 F _ _ _ _ _ _)

private theorem a1sArm_corrupt_ddh_eq4 (F : AuthKindFuels) (ρ : Env [.nat, a1s2ShadowStTy, authQueryAtomicTy]) :
    StepQPost IsDdhQ ((a1sArm_corrupt F).eval ρ) 0
      (fun p => p.2.1.1.1.2.2.1.length = (ρ.get (.vs .vz)).1.1.1.2.2.1.length ∧ p.2.2.1.length =
          (ρ.get (.vs .vz)).2.1.length ∧
        p.2.1.1.1.2.2.2.1.length = (ρ.get (.vs .vz)).1.1.1.2.2.2.1.length ∧ p.2.2.2.2.2.1.length =
            (ρ.get (.vs .vz)).2.2.2.2.1.length) := by
  dsimp only [a1sArm_corrupt, a1sSimAtomicE, a1sSigBAtomicE]
  exact a1sWrapNonSendArm_ddh_post (Post4 := CoreEq4) F .v1 _ _ (fun _ =>
      ⟨rfl, rfl, rfl, rfl⟩) (fgCoreArm_corrupt_ddh_eq4 F _ _ _ _ _)

private theorem a1sArm_genSPKH_ddh_eq4 (F : AuthKindFuels) (ρ : Env [.prod .nat .nat, a1s2ShadowStTy,
    authQueryAtomicTy]) :
    StepQPost IsDdhQ ((a1sArm_genSPKH F).eval ρ) 0
      (fun p => p.2.1.1.1.2.2.1.length = (ρ.get (.vs .vz)).1.1.1.2.2.1.length ∧ p.2.2.1.length =
          (ρ.get (.vs .vz)).2.1.length ∧
        p.2.1.1.1.2.2.2.1.length = (ρ.get (.vs .vz)).1.1.1.2.2.2.1.length ∧ p.2.2.2.2.2.1.length =
            (ρ.get (.vs .vz)).2.2.2.2.1.length) := by
  dsimp only [a1sArm_genSPKH, a1sSimAtomicE, a1sSigBAtomicE]
  exact a1sWrapNonSendArm_ddh_post (Post4 := CoreEq4) F .v1 _ _ (fun _ =>
      ⟨rfl, rfl, rfl, rfl⟩) (fgCoreArm_genSPKH_ddh_eq4 F _ _ _ _ _ _)

private theorem a1sArm_revealDh_ddh_eq4 (F : AuthKindFuels) (ρ : Env [.unit, a1s2ShadowStTy, authQueryAtomicTy]) :
    StepQPost IsDdhQ ((a1sArm_revealDh F).eval ρ) 0
      (fun p => p.2.1.1.1.2.2.1.length = (ρ.get (.vs .vz)).1.1.1.2.2.1.length ∧ p.2.2.1.length =
          (ρ.get (.vs .vz)).2.1.length ∧
        p.2.1.1.1.2.2.2.1.length = (ρ.get (.vs .vz)).1.1.1.2.2.2.1.length ∧ p.2.2.2.2.2.1.length =
            (ρ.get (.vs .vz)).2.2.2.2.1.length) := by
  dsimp only [a1sArm_revealDh, fgCoreArm_revealDh, a1sSimAtomicE, a1sSigBAtomicE]
  exact a1sWrapNonSendArm_ddh_post (Post4 := CoreEq4) F .v1 _ _ (fun _ =>
      ⟨rfl, rfl, rfl, rfl⟩) (stepQPost_ret _ _ ⟨rfl, rfl, rfl, rfl⟩)

private theorem a1s2KindHandleH_ddhSteps_other (S : Setup) (b : QueryBudget) (s : a1s2ShadowStTy.denote) (t :
    AuthQuery S)
    (hRoF : isAuthRoQ t = false) (hRtF : isAuthRootQ t = false) (hSeF : isAuthSessionQ t = false) :
    StepQPost IsDdhQ ((a1s2KindHandleH S b).eval (.cons s (.cons ((authCodec S).qenc t) .nil))) 0
      (fun p => p.2.1.1.1.2.2.1.length = s.1.1.1.2.2.1.length ∧ p.2.2.1.length = s.2.1.length ∧
        p.2.1.1.1.2.2.2.1.length = s.1.1.1.2.2.2.1.length ∧ p.2.2.2.2.2.1.length = s.2.2.2.2.1.length) := by
  let F := AuthKindFuels.ofBudget S b
  erw [a1s2KindHandleH_eval_qenc]
  cases t with
  | initPrin _ =>
      dsimp only [dispatchAuthQEval, authCodec, _root_.SignalPqxdh.Costed.authQenc]
      exact a1sArm_initPrin_ddh_eq4 F _
  | corruptIK _ =>
      dsimp only [dispatchAuthQEval, authCodec, _root_.SignalPqxdh.Costed.authQenc]
      exact a1sArm_corrupt_ddh_eq4 F _
  | genSPK _ _ =>
      dsimp only [dispatchAuthQEval, authCodec, _root_.SignalPqxdh.Costed.authQenc]
      exact a1sArm_genSPKH_ddh_eq4 F _
  | genOPK _ _ _ =>
      dsimp only [dispatchAuthQEval, authCodec, _root_.SignalPqxdh.Costed.authQenc]
      exact a1sArm_genOPK_ddh_eq4 F _
  | revealDhSecrets =>
      dsimp only [dispatchAuthQEval, authCodec, _root_.SignalPqxdh.Costed.authQenc]
      exact a1sArm_revealDh_ddh_eq4 F _
  | registerKey _ =>
      dsimp only [dispatchAuthQEval, authCodec, _root_.SignalPqxdh.Costed.authQenc]
      exact a1sArm_registerKey_ddh_eq4 F _
  | roQuery _ => cases hRoF
  | roRootQuery _ _ => cases hRtF
  | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => cases hSeF

private theorem a1s2KindHandleH_ddhSteps (S : Setup) (b : QueryBudget) :
    ShadowDdhSteps S (fun s : a1s2ShadowStTy.denote => s.1.1.1.2) (fun s => s.2) (a1s2KindHandleH S b) := by
  let F := AuthKindFuels.ofBudget S b
  refine ⟨?_, ?_, a1s2KindHandleH_ddhSteps_sess S b, a1s2KindHandleH_ddhSteps_other S b⟩
  · intro s sec
    erw [a1s2KindHandleH_eval_qenc]
    dsimp only [dispatchAuthQEval, authCodec, _root_.SignalPqxdh.Costed.authQenc, a1sArm_roQuery, a1sSimAtomicE,
        a1sSigBAtomicE]
    exact a1sWrapNonSendArm_ddh_post (Post4 := CoreRo4) F .v1 _ _ (fun _ => ⟨Nat.le_succ _, rfl, rfl, rfl⟩)
      (fgCoreArm_roQuery_ddh_post F _ _ _ _ _)
  · intro s rk dh
    erw [a1s2KindHandleH_eval_qenc]
    dsimp only [dispatchAuthQEval, authCodec, _root_.SignalPqxdh.Costed.authQenc, a1sArm_roRootQueryH,
        a1sSimAtomicE, a1sSigBAtomicE]
    exact a1sWrapNonSendArm_ddh_post (Post4 := CoreRoot4) F .v1 _ _ (fun _ => ⟨rfl, rfl, Nat.le_succ _, rfl⟩)
      (fgCoreArm_roRootQueryH_ddh_post F _ _ _ _ _)

theorem a1s2KindProgH_ddhBounded (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (pk : Bytes) :
    IsQueryBoundP (spec := PrimBaseSpec + sigAndDdhSpec)
      ((a1s2KindProgH S b).eval (fun _ => A.1.run) pk)
      (fun q => isDdhChalQuery q = true) (authGdhQueryBudget S b) :=
  ddhBounded_of_shadowSteps S b (fun s : a1s2ShadowStTy.denote => s.1.1.1.2) (fun s => s.2)
    (a1s2KindInit S b) (a1s2KindHandleH S b) a1s2KindFinish
    (a1s2KindInit_ddh_eq S b) (a1s2KindHandleH_ddhQueries_le S b)
    (by rw [a1s2KindFinish_ddh_eq]; omega) pk
    (fun p hp => by
      obtain ⟨r0, hr0, rfl⟩ := mem_support_comp_bind_ret _ _ _ hp
      rw [mapComp_tlAuthSigDdh_eval_nil (a1sInit2Dsl S b.q_total) (comp_queries_zero_of_zero (fun _ => rfl) _) pk,
        support_map, Set.mem_image] at hr0
      obtain ⟨r1, hr1, rfl⟩ := hr0
      obtain ⟨_, _, hr1⟩ := mem_support_comp_bind _ _ _ hr1
      obtain ⟨_, _, hr1⟩ := mem_support_comp_bind _ _ _ hr1
      obtain ⟨_, _, rfl⟩ := mem_support_comp_bind_ret _ _ _ hr1
      exact ⟨rfl, rfl, rfl, rfl⟩)
    (a1s2KindHandleH_ddhSteps S b) A

theorem a1g2RecvLike_ddhBounded (S : Setup) (b : QueryBudget) (extraTy : Ty pqAtomicSig)
    (init : Comp pqAtomicOps pqAuthSigAndDdhIface [.prod (PB 32) (PB 32)] (.prod .unit
        (.prod a1g2ShadowStTy extraTy)))
    (handle : Comp pqAtomicOps pqAuthSigAndDdhIface [.prod a1g2ShadowStTy extraTy, authQueryAtomicTy]
      (.prod authRespAtomicTy (.prod a1g2ShadowStTy extraTy)))
    (finish : Comp pqAtomicOps pqAuthSigAndDdhIface [.prod a1g2ShadowStTy extraTy, .bool] (PB 32))
    (hInitDdh : init.queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight = 0)
    (hHandleDdh : handle.queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 5 * b.q_total)
    (hFinDdh : finish.queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ b.q_total + S.N_dh +
        S.N_sess_tot)
    (hInit0 : ∀ (uv : Bytes × Bytes), ∀ p ∈ support (init.eval (.cons uv .nil)),
      p.2.1.1.1.2.2.1.length = 0 ∧ p.2.1.2.1.length = 0 ∧
      p.2.1.1.1.2.2.2.1.length = 0 ∧ p.2.1.2.2.2.2.1.length = 0)
    (hNonSess : ∀ (s : a1g2ShadowStTy.denote) (e : extraTy.denote) (t : AuthQuery S), isAuthSessionQ t = false →
      handle.eval (.cons (s, e) (.cons ((authCodec S).qenc t) .nil)) =
        (fun p => (p.1, (p.2, e))) <$> (a1g2KindHandleH S b).eval (.cons s (.cons ((authCodec S).qenc t) .nil)))
    (hSessDdh : ∀ (s : a1g2ShadowStTy.denote) (e : extraTy.denote) (t : AuthQuery S), isAuthSessionQ t = true →
      StepQPost IsDdhQ (handle.eval (.cons (s, e) (.cons ((authCodec S).qenc t) .nil)))
        (4 * s.1.1.2.2.1.length + s.1.1.2.2.2.1.length)
        (fun p => p.2.1.1.1.2.2.1.length ≤ s.1.1.2.2.1.length + 1 ∧ p.2.1.2.1.length ≤ s.2.1.length + 1 ∧
          p.2.1.1.1.2.2.2.1.length ≤ s.1.1.2.2.2.1.length + 1 ∧ p.2.1.2.2.2.2.1.length ≤ s.2.2.2.2.1.length + 1))
    (A : BoundedAdv (AuthAdversary S) b) (uv : Bytes × Bytes) :
    let prog : CostedReduction pqAtomicOps pqAuthSigAndDdhIface (authSpec S) (authCodec S)
      (.prod (PB 32) (PB 32)) .unit .bool (PB 32) :=
      { σ := .prod a1g2ShadowStTy extraTy, init := init, handle := handle, finish := finish }
    IsQueryBoundP (spec := PrimBaseSpec + sigAndDdhSpec) (prog.eval (fun _ => A.1.run) uv)
      (fun q => isDdhChalQuery q = true) (authGdhQueryBudget S b) :=
  let hG := a1g2KindHandleH_ddhSteps S b
  ddhBounded_of_shadowSteps S b
    (fun s : (Ty.prod a1g2ShadowStTy extraTy).denote => s.1.1.1.2) (fun s => s.1.2)
    init handle finish hInitDdh hHandleDdh hFinDdh uv (hInit0 uv)
    ⟨fun ⟨s, e⟩ sec =>
        by erw [hNonSess s e (.roQuery sec) rfl]; exact stepQPost_map _ (hG.roStep s sec) fun _ h => h,
     fun ⟨s, e⟩ rk dh =>
         by erw [hNonSess s e (.roRootQuery rk dh) rfl]; exact stepQPost_map _ (hG.rootStep s rk dh) fun _ h => h,
     fun ⟨s, e⟩ t ht => hSessDdh s e t ht,
     fun ⟨s, e⟩ t h1 h2 h3 =>
         by erw [hNonSess s e t h3]; exact stepQPost_map _ (hG.otherStep s t h1 h2 h3) fun _ h => h⟩ A

end Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhChalBoundsH

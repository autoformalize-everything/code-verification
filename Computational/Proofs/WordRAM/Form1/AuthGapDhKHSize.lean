/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LegacySpec.Pqxdh.Security.CostedBudgets -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.AtomicLift -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostRo -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeyGapDhBounds

/-!
# Static Size Bounds for the Hoisted `a1g2KindProgH` / `a1s2KindProgH` (E8 lane A2)

Proves `a1s2KindProgH_size_le` and `a1g2KindProgH_size_le` (plus hoisted arm bounds
`a1gArm_genSPKH_size_sharp_le` and `a1gArm_roRootQueryH_size_le`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.AuthGapDhKHSize

open _root_.SignalPqxdh (Setup QueryBudget F_X25519)
open _root_.SignalPqxdh.Security (stepCostBudget)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqGapDhIface pqSigAndDdhIface)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface)
open _root_.SignalPqxdh.Security.ReductionDsl (fgPosTy)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (liftBase)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (
  v letV bindV caseOptV caseSumV findMV mapMV eAny eFind eMap eCaseOpt eCaseSum
  natEq nat2Eq nat3Eq sidEq optU32Eq isSomeE sendGuardE kyberCheckE firstMsgADE encEC encKEM
  slice32 bytesEmpty zero32 optFst optSnd stPrin stSpks stOpks stSess stUsedS stUsedO stUsedN
  stKyb stAdv stSecb stUpd peMk peSecIKA0 peIkAPk peSecIKAsign peCorrupted
  sbMk sbSpkSk sbSpkPk sbPqspkSk sbPqspkPk oeOpkSk oeOpkPk oeConsumed oeUpd
  buMk buIkB buSpkId buSpkB buSpkSig buOpkB buPqspkId buPqspkB buPqspkSig
  hdMk hdIkAPk hdEkAPk hdSpkId hdOpkId hdPqspkId hdKemCt pmHdr pmEphAPk pmPqMsg pmAeadCt seMk
  aNone aInitPrin aBundle aPk aSendFresh aSendUnfresh aRecvHonest aRecvUnfresh
  findHonestC resolveSigPkC rootEntryTy fgSimTy a1gParams2Ty a1sRS
  fsBase fsL fsRootL fsRaw fsLog fsResp fsPows fsUpd pa2U pa2Role pkP1 pkP2 pkP3 pkP4 pkSs
  feDk reRk rePos reRk1 reCk q4 mkSecretPosC twoSideC twoSideOptC ddhEqC ddhEqOptC entryMatchesC
  koskBundleOkPowsC koskSenderOkPowsC lookupSpkSkC a1sG a1sTp a1sTpk a1sFg a1sMk a1sBase
  bits_0 bits_1)
open _root_.ReductionDsl (Ty Expr Comp CostedReduction bits bits_mono bits_mul bits_le_succ
  reductionSizeBudget pqAtomicSig pqAtomicOps PB AtomicPureOp atomicPureOps)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (embedTy exprRename_size compRename
  compRename_size mapComp mapExpr_size exprLitSize compLitSize mapComp_size_le tlAuthSigDdh
  tlAuthSigDdh_sizeLe)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (
  aop avlHeightCap avlSearchResTy)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableCost (
  avlSearchPair32C_size_le avlInsertAtPathC_size_le)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  AuthKindFuels wk1 liftExpr1 liftExpr2 authQueryAtomicTy authSendQAtomicTy aNoneAtomicE
  dispatchAuthQ aRootKdfAtomicE)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase (
  dispatchAuthQ_size_le)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (
  seqRootEntryTy fgAuthShadowAuxTy a1g2ShadowStTy a1s2ShadowStTy fgCoreOutTy fgRootRoAvlTy
  auxFgSessE auxFgCtrE auxFgRoAvlE auxFgRootSessE auxFgRootCtrE auxFgRootRoAvlE auxRawAvlE
  fgAuxMkE auxSessSliceE auxPutSessSliceE wk0 liftCs0 liftCs1 liftGdh0 liftGdh1
  saFgSess saFgCtr saRootSess saRootCtr patchWithShadowC rootPatchWithShadowC
  sampleRootPair64LegC simPrependRootE a1gWrapCoreArm a1sIsFrozenE a1sCaseAPa2AtomicE
  a1sSimAtomicE a1sSigBAtomicE a1sDelegateCoreArm a1sWrapNonSendArm
  a1gHaltGuard2E_size_le a1sIsFrozenE_size_le a1sCaseAPa2AtomicE_size_le a1sPutSimSigBE_size_le
  a1gArm_initPrin a1gArm_corrupt a1gArm_genOPK a1gArm_recv a1gArm_roQuery a1gArm_revealDh
  a1gArm_registerKey a1sArm_initPrin a1sArm_corrupt a1sArm_genOPK a1sArm_recv a1sArm_roQuery
  a1sArm_revealDh a1sArm_registerKey)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (
  sendBundleOkB5E fgGenSpk2CH a1gGenSpk2CH a1gGenSpk2LegCH fgCoreArm_genSPKH a1gArm_genSPKH
  a1sArm_genSPKH fgSend2ShadowCH a1sSendCheckLegCH fgCoreArm_sendH a1gArm_sendH a1sArm_sendH
  roRootBoth32E fgCoreArm_roRootQueryH a1gArm_roRootQueryH a1sArm_roRootQueryH
  a1g2KindHandleH a1g2KindProgH a1s2KindHandleH a1s2KindProgH)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostRo (
  authKind1ArmSizeBound mkSecretPosAtomic_size_le rootSessScanAtomic_size_le
  a1gArm_roQuery_size_le a1sArm_roQuery_size_le)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn (
  authKind0ArmSizeBound a1gArm_initPrin_size_sharp_le a1gArm_corrupt_size_sharp_le
  a1gArm_genOPK_size_sharp_le a1gArm_recv_size_le a1gArm_revealDh_size_sharp_le
  a1gArm_registerKey_size_sharp_le a1sArm_initPrin_size_sharp_le a1sArm_corrupt_size_sharp_le
  a1sArm_genOPK_size_sharp_le a1sArm_recv_size_le a1sArm_revealDh_size_sharp_le
  a1sArm_registerKey_size_sharp_le)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCost (
  a1g2KindInit_size_le a1g2KindFinish_size_le a1s2KindInit_size_le a1s2KindFinish_size_le)

/-! ## 1. Wrapper & leg-size helpers -/

private theorem liftCs1_size {a out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqSigAndDdhIface [a] out) (argE : Expr pqAtomicOps Γ (embedTy a)) :
    (liftCs1 c argE).size = 2 + argE.size + (mapComp tlAuthSigDdh c).size := by
  have h := compRename_size (ξ := fun {_} => wk1 (Γ := Γ)) (mapComp tlAuthSigDdh c)
  change (argE.size + 1) + (compRename (fun {_} => wk1) (mapComp tlAuthSigDdh c)).size + 1 = _
  omega

private theorem a1gWrapCoreArm_size_le (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (stE : Expr pqAtomicOps Γ a1g2ShadowStTy)
    (core : Comp pqAtomicOps pqAuthSigAndDdhIface Γ fgCoreOutTy) :
    (a1gWrapCoreArm F stE core).size ≤ 4 * stE.size + bits F.K_on + 75 + core.size := by
  have hHalt := a1gHaltGuard2E_size_le F.K_on (.fst (.fst (.fst stE))) (.snd (.fst (.fst stE)))
  simp only [Expr.size] at hHalt
  simp only [a1gWrapCoreArm, aNoneAtomicE, Expr.v0, Expr.v1, Comp.size, Expr.size, compRename_size]
  omega

private theorem a1sDelegateCoreArm_size_le (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (stE : Expr pqAtomicOps Γ a1s2ShadowStTy)
    (core : Comp pqAtomicOps pqAuthSigAndDdhIface Γ fgCoreOutTy) :
    (a1sDelegateCoreArm F stE core).size ≤ 4 * stE.size + bits F.K_on + 120 + core.size := by
  have hPa := a1sCaseAPa2AtomicE_size_le (.fst stE)
  have hHalt := a1gHaltGuard2E_size_le F.K_on (a1sCaseAPa2AtomicE (.fst stE))
    (a1sSimAtomicE (.fst stE))
  have hPut := a1sPutSimSigBE_size_le (Γ := fgCoreOutTy :: .prod a1s2ShadowStTy .unit :: Γ)
    (.fst (.fst .v1)) (.fst (.snd .v0))
  simp only [a1sSimAtomicE, Expr.v0, Expr.v1, Expr.size] at hPa hHalt hPut
  simp only [a1sDelegateCoreArm, a1sSimAtomicE, aNoneAtomicE, Expr.v0, Expr.v1,
    Comp.size, Expr.size, compRename_size]
  omega

private theorem a1sWrapNonSendArm_size_le (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (stE : Expr pqAtomicOps Γ a1s2ShadowStTy)
    (core : Comp pqAtomicOps pqAuthSigAndDdhIface Γ fgCoreOutTy) :
    (a1sWrapNonSendArm F stE core).size ≤ 6 * stE.size + bits F.K_on + 145 + core.size := by
  have hFrz := a1sIsFrozenE_size_le (.fst stE)
  have hDel := a1sDelegateCoreArm_size_le F stE core
  simp only [Expr.size] at hFrz
  simp only [a1sWrapNonSendArm, aNoneAtomicE, Comp.size, Expr.size]; omega

private theorem pqBytesOps_opSize_zero (o : SignalPqxdh.LegacyCosted.pqBytesOps.Op) :
    SignalPqxdh.LegacyCosted.pqBytesOps.opSize o = 0 := rfl

private theorem pqU32Ops_opSize_zero (o : SignalPqxdh.LegacyCosted.pqU32Ops.Op) :
    SignalPqxdh.LegacyCosted.pqU32Ops.opSize o = 0 := rfl

private theorem mapComp_liftGdhComp_size_le {Δ : List (Ty pqSig)} {out : Ty pqSig}
    (c : Comp pqxdhOps pqGapDhIface Δ out) :
    (mapComp tlAuthSigDdh (liftGdhComp c)).size ≤ 10 * c.size + compLitSize c := by
  have hlit : compLitSize (liftGdhComp c) = compLitSize c := by
    induction c <;> simp_all [liftGdhComp, compLitSize]
    rename_i g _; rcases g with _ | ⟨⟩ <;> rfl
  have h := mapComp_size_le tlAuthSigDdh tlAuthSigDdh_sizeLe (liftGdhComp c)
  rw [SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp_size, hlit] at h
  exact h

local macro "leg_base_simp" : tactic => `(tactic|
  simp only [Bool.false_eq_true, ↓reduceIte, liftGdhComp, Comp.liftChal, liftBase, patchWithShadowC,
    rootPatchWithShadowC, sampleRootPair64LegC, entryMatchesC, ddhEqOptC, ddhEqC, twoSideC,
    twoSideOptC, mkSecretPosC, SignalPqxdh.Security.ReductionDsl.AuthHs.mkPairPosC, findHonestC,
    resolveSigPkC, koskBundleOkPowsC, koskSenderOkPowsC, lookupSpkSkC,
    SignalPqxdh.Security.ReductionDsl.AuthHs.findHonestHC,
    SignalPqxdh.Security.ReductionDsl.AuthHs.isGameSpkHC,
    SignalPqxdh.Security.ReductionDsl.AuthHs.isGameOpkHC,
    SignalPqxdh.Security.ReductionDsl.AuthHs.koskBundleOkPowsHC,
    SignalPqxdh.Security.ReductionDsl.AuthHs.resolveSigPkHC,
    SignalPqxdh.Security.ReductionDsl.AuthHs.honestPeerHC,
    SignalPqxdh.Security.ReductionDsl.AuthHs.extractHC,
    SignalPqxdh.Security.ReductionDsl.AuthHs.bundleLenOkE,
    sendBundleOkB5E, fgGenSpk2CH, a1gGenSpk2CH, a1gGenSpk2LegCH,
    SignalPqxdh.Security.ReductionDsl.AuthHs.isAdvPowsC,
    SignalPqxdh.Security.ReductionDsl.AuthHs.isGameSpkC,
    SignalPqxdh.Security.ReductionDsl.AuthHs.isGameOpkC,
    pkP1, pkP2, pkP3, pkP4, pkSs, feDk, reRk, rePos, reRk1, reCk,
    SignalPqxdh.Security.ReductionDsl.AuthHs.feP1, SignalPqxdh.Security.ReductionDsl.AuthHs.feP2,
    SignalPqxdh.Security.ReductionDsl.AuthHs.feP3, SignalPqxdh.Security.ReductionDsl.AuthHs.feP4,
    SignalPqxdh.Security.ReductionDsl.AuthHs.feSs, fsBase, fsL, fsRootL, fsRaw, fsLog, fsResp,
    fsPows, fsUpd, SignalPqxdh.Security.ReductionDsl.AuthHs.fsMk, stPrin, stSpks, stOpks, stSess,
    stUsedS, stUsedO, stUsedN, stKyb, stAdv, stSecb, stUpd,
    SignalPqxdh.Security.ReductionDsl.AuthHs.stHasWon,
    SignalPqxdh.Security.ReductionDsl.AuthHs.stSOE, SignalPqxdh.Security.ReductionDsl.AuthHs.stSNE,
    SignalPqxdh.Security.ReductionDsl.AuthHs.stROE, SignalPqxdh.Security.ReductionDsl.AuthHs.stRNE,
    SignalPqxdh.Security.ReductionDsl.AuthHs.stRo, SignalPqxdh.Security.ReductionDsl.AuthHs.stRoot,
    SignalPqxdh.Security.ReductionDsl.AuthHs.stMk, pa2U, pa2Role,
    SignalPqxdh.Security.ReductionDsl.AuthHs.pa2V, SignalPqxdh.Security.ReductionDsl.AuthHs.pa2TS,
    peMk, peSecIKA0, peIkAPk, peSecIKAsign, peCorrupted,
    SignalPqxdh.Security.ReductionDsl.AuthHs.peIkSignPk,
    SignalPqxdh.Security.ReductionDsl.AuthHs.peUpd,
    sbMk, sbSpkSk, sbSpkPk, sbPqspkSk, sbPqspkPk, oeOpkSk, oeOpkPk, oeConsumed, oeUpd,
    SignalPqxdh.Security.ReductionDsl.AuthHs.oeMk, buMk, buIkB, buSpkId, buSpkB, buSpkSig,
    buOpkB, buPqspkId, buPqspkB, buPqspkSig, hdMk, hdIkAPk, hdEkAPk, hdSpkId, hdOpkId,
    hdPqspkId, hdKemCt, pmHdr, pmEphAPk, pmPqMsg, pmAeadCt, seMk, aNone, aInitPrin, aBundle, aPk,
    aSendFresh, aSendUnfresh, aRecvHonest, aRecvUnfresh,
    SignalPqxdh.Security.ReductionDsl.AuthHs.aCorr, SignalPqxdh.Security.ReductionDsl.AuthHs.rs,
    a1sG, a1sTp, a1sTpk, a1sFg, a1sMk, a1sBase, saFgSess, saFgCtr, saRootSess, saRootCtr,
    natEq, nat2Eq, nat3Eq, sidEq, optU32Eq, isSomeE, sendGuardE, kyberCheckE, firstMsgADE,
    SignalPqxdh.Security.ReductionDsl.AuthHs.kyberEq, SignalPqxdh.Security.ReductionDsl.AuthHs.eLet,
    SignalPqxdh.Security.ReductionDsl.AuthHs.eLet2, encEC, encKEM, slice32, bytesEmpty, zero32,
    optFst, optSnd, q4, letV, bindV, caseOptV, caseSumV, findMV, mapMV, eAny, eFind, eMap,
    eCaseOpt, eCaseSum, v, SignalPqxdh.Security.ReductionDsl.AuthHs.anyMV, Comp.iteC, Comp.letC,
    Comp.caseOptC, Comp.caseSumC, Comp.findBoundedM, Comp.anyBoundedM, Comp.mapBoundedM,
    Comp.sampleBytes32, Comp.sampleRandom64, Comp.sampleDrKey96, Comp.sampleBytes32C,
    Comp.sampleRandom64C, Comp.sampleDrKey96C, Comp.queryPrim, Comp.queryPrimC, Comp.queryChal,
    SignalPqxdh.Security.ReductionDsl.AuthHs.Comp.queryDdh,
    SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.sigChalQ_dsl, Expr.litUnit, Expr.litBool,
    Expr.litNat, Expr.noneE, Expr.someE, Expr.boolNot, Expr.boolAnd, Expr.boolOr, Expr.listNil,
    Expr.listCons, Expr.findBounded, Expr.anyBounded, Expr.mapBounded, Expr.litBytes,
    Expr.bytesAppend, Expr.bytesCons, Expr.bytesWiden, Expr.bytesTakeK, Expr.bytesDrop,
    Expr.bytesLen, Expr.bytesBeq, Expr.bytesVarint, Expr.u32OfNat, Expr.u32Beq])

local macro "leg_size_simp" : tactic => `(tactic| (
  leg_base_simp;
  simp only [Comp.size, Expr.size, pqxdhOps, ReductionDsl.Ops.sum, Sum.elim_inl, Sum.elim_inr,
    pqBytesOps_opSize_zero, pqU32Ops_opSize_zero, bits_0, bits_1,
    show bits 32 = 6 from rfl, show bits 33 = 6 from rfl, show bits 64 = 7 from rfl,
    show bits 96 = 7 from rfl, show bits 158 = 8 from rfl, show bits 192 = 8 from rfl,
    show bits 1536 = 11 from rfl, show bits 1568 = 11 from rfl,
    show bits 1569 = 11 from rfl, show bits 3168 = 12 from rfl];
  simp (discharger := decide) only [Nat.max_eq_left, Nat.max_eq_right, Nat.reduceAdd]))

local macro "leg_litsz_simp" : tactic => `(tactic| (
  leg_base_simp;
  simp only [compLitSize, exprLitSize, Computational.Proofs.SignalPqxdh.AtomicLift.pqOpLitSize,
    List.length_nil, List.length_cons, List.length_replicate,
    show F_X25519.length = 32 from rfl]))

/-! ## 2. Hoisted arms (`genSPKH`, `sendH`, `roRootQueryH`) -/

private def authKind0ArmSizeBoundH (S : Setup) (F : AuthKindFuels) : ℕ :=
  105 * bits F.K_on + 25 * bits F.K_ro + 75 * bits (min F.K_on S.N_dh) + 65000

set_option linter.unusedSimpArgs false in
private theorem fgCore_genSPKH_size_le (F : AuthKindFuels) {Γ}
    (paE : Expr pqAtomicOps Γ (embedTy a1gParams2Ty))
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy))
    (sigBE : Expr pqAtomicOps Γ .nat) (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (xE : Expr pqAtomicOps Γ (.prod .nat .nat)) :
    (fgCoreArm_genSPKH F paE simE sigBE auxE xE).size ≤
      paE.size + simE.size + sigBE.size + auxE.size + xE.size + 14050 + 40 * bits F.K_on := by
  have hsz0 : (a1gGenSpk2LegCH F).size ≤ 1300 + 4 * bits F.K_on := by
    simp only [a1gGenSpk2LegCH, a1gGenSpk2CH, fgGenSpk2CH]; leg_size_simp; omega
  have hlit0 : compLitSize (a1gGenSpk2LegCH F) ≤ 250 := by
    simp only [a1gGenSpk2LegCH, a1gGenSpk2CH, fgGenSpk2CH]; leg_litsz_simp; omega
  have hsz := mapComp_size_le tlAuthSigDdh tlAuthSigDdh_sizeLe (a1gGenSpk2LegCH F)
  simp only [fgCoreArm_genSPKH, liftCs1_size, exprRename_size, Expr.v0, Expr.v1,
    Comp.size, Expr.size, Nat.zero_add, Nat.add_zero]
  omega

set_option linter.unusedSimpArgs false in
theorem a1gArm_genSPKH_size_sharp_le (F : AuthKindFuels) :
    (a1gArm_genSPKH F).size ≤ 42 * bits F.K_on + 16000 := by
  have hW := a1gWrapCoreArm_size_le F (Γ := [.prod .nat .nat, a1g2ShadowStTy, authQueryAtomicTy])
    .v1 (fgCoreArm_genSPKH F (.fst (.fst (.fst .v1))) (.snd (.fst (.fst .v1)))
      (.snd (.fst .v1)) (.snd .v1) .v0)
  have hK := fgCore_genSPKH_size_le F (Γ := [.prod .nat .nat, a1g2ShadowStTy, authQueryAtomicTy])
    (.fst (.fst (.fst .v1))) (.snd (.fst (.fst .v1))) (.snd (.fst .v1)) (.snd .v1) .v0
  change (a1gWrapCoreArm F .v1 _).size ≤ _
  simp only [Expr.v0, Expr.v1, Expr.size] at hW hK ⊢; omega

set_option linter.unusedSimpArgs false in
private theorem a1sArm_genSPKH_size_sharp_le (F : AuthKindFuels) :
    (a1sArm_genSPKH F).size ≤ 42 * bits F.K_on + 16000 := by
  have hPaS := a1sCaseAPa2AtomicE_size_le
    (Γ := [.prod .nat .nat, a1s2ShadowStTy, authQueryAtomicTy]) (.fst .v1)
  have hW := a1sWrapNonSendArm_size_le F
    (Γ := [.prod .nat .nat, a1s2ShadowStTy, authQueryAtomicTy]) .v1
    (fgCoreArm_genSPKH F (a1sCaseAPa2AtomicE (.fst .v1)) (a1sSimAtomicE (.fst .v1))
      (a1sSigBAtomicE (.fst .v1)) (.snd .v1) .v0)
  have hK := fgCore_genSPKH_size_le F (Γ := [.prod .nat .nat, a1s2ShadowStTy, authQueryAtomicTy])
    (a1sCaseAPa2AtomicE (.fst .v1)) (a1sSimAtomicE (.fst .v1)) (a1sSigBAtomicE (.fst .v1))
    (.snd .v1) .v0
  change (a1sWrapNonSendArm F .v1 _).size ≤ _
  simp only [a1sSimAtomicE, a1sSigBAtomicE, Expr.v0, Expr.v1, Expr.size] at hPaS hW hK ⊢; omega

set_option linter.unusedSimpArgs false in
private theorem fgCore_sendH_size_le (S : Setup) (F : AuthKindFuels) (opk : Bool) {Γ}
    (paE : Expr pqAtomicOps Γ (embedTy a1gParams2Ty))
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy))
    (sigBE : Expr pqAtomicOps Γ .nat) (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (xE : Expr pqAtomicOps Γ authSendQAtomicTy) :
    (fgCoreArm_sendH S F opk paE simE sigBE auxE xE).size ≤
      paE.size + simE.size + sigBE.size + auxE.size + xE.size +
        49150 + 80 * bits F.K_on + 20 * bits F.K_ro + 60 * bits (min F.K_on S.N_dh) := by
  have hsz0 : (fgSend2ShadowCH S F opk).size ≤
      4800 + 8 * bits F.K_on + 2 * bits F.K_ro + 6 * bits (min F.K_on S.N_dh) := by
    cases opk <;> (simp only [fgSend2ShadowCH]; leg_size_simp; omega)
  have hlit0 : compLitSize (fgSend2ShadowCH S F opk) ≤ 1000 := by
    cases opk <;> (simp only [fgSend2ShadowCH]; leg_litsz_simp; omega)
  have hS := mapComp_liftGdhComp_size_le (fgSend2ShadowCH S F opk)
  simp only [fgCoreArm_sendH, liftGdh1, auxSessSliceE, auxFgSessE, auxFgCtrE, auxFgRootSessE,
    auxFgRootCtrE, auxPutSessSliceE, fgAuxMkE, auxFgRoAvlE, auxFgRootRoAvlE, auxRawAvlE,
    aNoneAtomicE, liftCs1_size, exprRename_size, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
    Comp.size, Expr.size, Nat.zero_add, Nat.add_zero, Nat.zero_max]
  omega

set_option linter.unusedSimpArgs false in
private theorem a1gArm_sendH_size_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (a1gArm_sendH S F opk).size ≤ authKind0ArmSizeBoundH S F := by
  have hW := a1gWrapCoreArm_size_le F (Γ := [authSendQAtomicTy, a1g2ShadowStTy, authQueryAtomicTy])
    .v1 (fgCoreArm_sendH S F opk (.fst (.fst (.fst .v1))) (.snd (.fst (.fst .v1)))
      (.snd (.fst .v1)) (.snd .v1) .v0)
  have hK := fgCore_sendH_size_le S F opk
    (Γ := [authSendQAtomicTy, a1g2ShadowStTy, authQueryAtomicTy])
    (.fst (.fst (.fst .v1))) (.snd (.fst (.fst .v1))) (.snd (.fst .v1)) (.snd .v1) .v0
  change (a1gWrapCoreArm F .v1 _).size ≤ _
  simp only [authKind0ArmSizeBoundH, Expr.v0, Expr.v1, Expr.size] at hW hK ⊢; omega

set_option linter.unusedSimpArgs false in
private theorem a1sArm_sendH_size_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (a1sArm_sendH S F opk).size ≤ authKind0ArmSizeBoundH S F := by
  let Γ0 : List (Ty pqAtomicSig) := [authSendQAtomicTy, a1s2ShadowStTy, authQueryAtomicTy]
  let Γ2 : List (Ty pqAtomicSig) := embedTy .unit :: embedTy (.sum a1sRS .unit) :: Γ0
  have hFrzS := a1sIsFrozenE_size_le (Γ := Γ0) (.fst .v1)
  have hChkS : (mapComp tlAuthSigDdh (a1sSendCheckLegCH S F)).size ≤
      10500 + 20 * bits F.K_on + 10 * bits (min F.K_on S.N_dh) := by
    have h0 : (a1sSendCheckLegCH S F).size ≤ 1000 + 2 * bits F.K_on + bits (min F.K_on S.N_dh) := by
      simp only [a1sSendCheckLegCH]; leg_size_simp; omega
    have h1 : compLitSize (a1sSendCheckLegCH S F) ≤ 100 := by
      simp only [a1sSendCheckLegCH]; leg_litsz_simp; omega
    have h2 := mapComp_size_le tlAuthSigDdh tlAuthSigDdh_sizeLe (a1sSendCheckLegCH S F)
    omega
  have hPaS := a1sCaseAPa2AtomicE_size_le (Γ := Γ2) (.fst .v3)
  let core := fgCoreArm_sendH S F opk (Γ := Γ2) (a1sCaseAPa2AtomicE (.fst .v3))
    (a1sSimAtomicE (.fst .v3)) (a1sSigBAtomicE (.fst .v3)) (.snd .v3) .v2
  have hcS := fgCore_sendH_size_le S F opk (Γ := Γ2) (a1sCaseAPa2AtomicE (.fst .v3))
    (a1sSimAtomicE (.fst .v3)) (a1sSigBAtomicE (.fst .v3)) (.snd .v3) .v2
  change core.size ≤ _ at hcS
  have hDelS := a1sDelegateCoreArm_size_le F (Γ := Γ2) .v3 core
  change (Comp.ite (a1sIsFrozenE (.fst .v1)) (.ret (.pair aNoneAtomicE .v1))
    (.bind (liftCs1 (a1sSendCheckLegCH S F) (.pair (.fst .v1) .v0))
      (.caseSum .v0 (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v3))))
        (a1sDelegateCoreArm F .v3 core)))).size ≤ _
  simp only [authKind0ArmSizeBoundH, aNoneAtomicE, liftCs1_size, Comp.size,
    Nat.zero_add, Nat.add_zero, Nat.zero_max]
  simp only [a1sSimAtomicE, a1sSigBAtomicE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.size] at *
  omega

private abbrev RoRootTup0Ty : Ty pqAtomicSig :=
  .prod (embedTy fgSimTy)
    (.prod .nat (.prod fgAuthShadowAuxTy
      (.prod (.prod (PB 32) (PB 32))
        (.prod (_root_.ReductionDsl.B 32) (_root_.ReductionDsl.B 32)))))

private abbrev RootValTy : Ty pqAtomicSig := .prod (.prod (PB 32) (PB 32)) .nat

private theorem fgCoreArm_roRootQueryH_size_le (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy)) (sigBE : Expr pqAtomicOps Γ .nat)
    (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))) :
    (fgCoreArm_roRootQueryH F simE sigBE auxE inpE).size ≤
      2 * bits F.K_cap + bits F.K_on + 2900 +
        simE.size + sigBE.size + auxE.size + 3 * inpE.size := by
  let R0 := RoRootTup0Ty :: Γ; let R1 := embedTy fgPosTy :: R0
  let R2 := avlSearchResTy RootValTy :: R1; let R3 := embedTy (.opt seqRootEntryTy) :: R2
  let R4 := .prod (PB 32) (PB 32) :: R3
  have hCap : bits (avlHeightCap F.K_cap) ≤ bits F.K_cap + 3 := by
    have hm := bits_mul 2 (bits F.K_cap); have hb2 : bits 2 = 2 := rfl
    have hs := bits_le_succ (bits F.K_cap); dsimp only [avlHeightCap]; omega
  have hPos := mkSecretPosAtomic_size_le (Γ := R0)
    (aop (.pbytesTakeK 32 32) (.snd (.fst (.snd (.snd (.snd .v0))))))
  have hSrch := avlSearchPair32C_size_le (I := pqAuthSigAndDdhIface) F.K_cap (Γ := R1)
    (V := RootValTy) (auxFgRootRoAvlE (.fst (.snd (.snd .v1)))) (.snd (.snd (.snd (.snd .v1))))
  have hScan := rootSessScanAtomic_size_le F.K_on (Γ := R2)
    (.pair (.pair (aop (.pbytesTakeK 32 32) (.fst (.fst (.snd (.snd (.snd .v2)))))) .v1)
      (.pair (.caseOpt (.fst .v0) (.nat 0) (.add (.snd .v0) (.nat 1)))
        (auxFgRootSessE (.fst (.snd (.snd .v2))))))
  have hSamp : (liftGdh0 (Γ := R3) sampleRootPair64LegC).size ≤ 110 := by
    rw [liftGdh0, show (liftCs0 (Γ := R3) _).size = _ from compRename_size wk0 _]
    refine Nat.le_trans (mapComp_size_le tlAuthSigDdh tlAuthSigDdh_sizeLe _) ?_
    simp only [sampleRootPair64LegC, liftGdhComp, bindV, v, Comp.sampleBytes32C,
      Comp.size, Expr.size, compLitSize, exprLitSize]; omega
  have hIns := avlInsertAtPathC_size_le (I := pqAuthSigAndDdhIface) F.K_cap (Γ := R4)
    (auxFgRootRoAvlE (.fst (.snd (.snd .v4)))) (.snd .v2) (.snd (.snd (.snd (.snd .v4))))
    (.pair .v0 (auxFgRootCtrE (.fst (.snd (.snd .v4)))))
  have hRootKdf : ∀ {Δ} (e : Expr pqAtomicOps Δ (.prod (PB 32) (PB 32))),
      (aRootKdfAtomicE e).size ≤ e.size + 20 := fun e => by
    simp only [aRootKdfAtomicE, liftExpr1, _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.aRootKdf,
      exprRename_size, mapExpr_size, Expr.size, exprLitSize]; omega
  have hMissResp := hRootKdf (Δ := fgRootRoAvlTy :: R4) .v1
  have hAvlHitResp := hRootKdf (Δ := RootValTy :: R3) (.fst .v0)
  have hSessHitResp := hRootKdf (Δ := embedTy seqRootEntryTy :: R3) (.snd (.snd (.snd .v0)))
  have hMissSim : (simPrependRootE (Γ := fgRootRoAvlTy :: R4) (.fst .v5)
      (.pair (.ite (roRootBoth32E (.fst (.snd (.snd (.snd .v5)))))
        (aop (.pbytesTakeK 32 32) (.fst (.fst (.snd (.snd (.snd .v5))))))
        (aop (.pbytesLit 32 []) .unit)) (.pair .v4 .v1))).size ≤ 100 := by
    simp only [simPrependRootE, liftExpr2, fsUpd, fsBase, fsL, fsRootL, fsRaw, fsLog, fsResp,
      fsPows, Expr.listCons, roRootBoth32E, aop, exprRename_size, mapExpr_size, Expr.size,
      exprLitSize, Expr.v1, Expr.v4, Expr.v5, pqAtomicOps, atomicPureOps,
      AtomicPureOp.opSize, List.length_nil, show bits 32 = 6 from rfl]
    omega
  dsimp only [fgCoreArm_roRootQueryH, roRootBoth32E, auxFgSessE, auxFgCtrE, auxFgRoAvlE,
    auxFgRootSessE, auxFgRootCtrE, auxFgRootRoAvlE, auxRawAvlE, fgAuxMkE, aop,
    Comp.size, Expr.size, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
    pqAtomicOps, atomicPureOps, AtomicPureOp.opSize, List.length_nil] at *
  simp only [show bits 0 = 1 from rfl, show bits 1 = 1 from rfl, show bits 32 = 6 from rfl] at *
  omega

theorem a1gArm_roRootQueryH_size_le (F : AuthKindFuels) :
    (a1gArm_roRootQueryH F).size ≤ authKind1ArmSizeBound F := by
  have hW := a1gWrapCoreArm_size_le F
    (Γ := [.prod (PB 32) (PB 32), a1g2ShadowStTy, authQueryAtomicTy]) .v1
    (fgCoreArm_roRootQueryH F (.snd (.fst (.fst .v1))) (.snd (.fst .v1)) (.snd .v1) .v0)
  have hC := fgCoreArm_roRootQueryH_size_le F
    (Γ := [.prod (PB 32) (PB 32), a1g2ShadowStTy, authQueryAtomicTy])
    (.snd (.fst (.fst .v1))) (.snd (.fst .v1)) (.snd .v1) .v0
  dsimp only [a1gArm_roRootQueryH, authKind1ArmSizeBound, Expr.size, Expr.v0, Expr.v1] at hW hC ⊢
  omega

private theorem a1sArm_roRootQueryH_size_le (F : AuthKindFuels) :
    (a1sArm_roRootQueryH F).size ≤ authKind1ArmSizeBound F := by
  have hPaS := a1sCaseAPa2AtomicE_size_le
    (Γ := [.prod (PB 32) (PB 32), a1s2ShadowStTy, authQueryAtomicTy]) (.fst .v1)
  have hW := a1sWrapNonSendArm_size_le F
    (Γ := [.prod (PB 32) (PB 32), a1s2ShadowStTy, authQueryAtomicTy]) .v1
    (fgCoreArm_roRootQueryH F (a1sSimAtomicE (.fst .v1)) (a1sSigBAtomicE (.fst .v1))
      (.snd .v1) .v0)
  have hC := fgCoreArm_roRootQueryH_size_le F
    (Γ := [.prod (PB 32) (PB 32), a1s2ShadowStTy, authQueryAtomicTy])
    (a1sSimAtomicE (.fst .v1)) (a1sSigBAtomicE (.fst .v1)) (.snd .v1) .v0
  dsimp only [a1sArm_roRootQueryH, a1sSimAtomicE, a1sSigBAtomicE, authKind1ArmSizeBound,
    Expr.size, Expr.v0, Expr.v1] at hPaS hW hC ⊢
  omega

/-! ## 3. Program size bounds (`a1s2KindProgH`, `a1g2KindProgH`) -/

private theorem handle_size_le_of_sum (S : Setup) (b : QueryBudget) {sz : ℕ}
    (hsz : sz ≤ let F := AuthKindFuels.ofBudget S b
      15000000 + 1100 * bits F.K_on + 250 * bits F.K_ro +
        50 * bits F.K_cap + 300 * bits (min F.K_on S.N_dh)) :
    sz ≤ 16000000 + 1700 * bits (stepCostBudget S b) := by
  let F := AuthKindFuels.ofBudget S b
  have hBudget : bits (3 * b.q_total + 1) ≤ bits (stepCostBudget S b) := by
    apply bits_mono
    have hLead := _root_.SignalPqxdh.Security.le_stepCostBudget_of_lead_le
      _root_.SignalPqxdh.Security.two_pow_16_le_stepCostLead S b
    have hmul : 2 ^ 16 * (b.q_total + 1) ≤ 2 ^ 16 * (b.q_total + 1) * (b.q_total + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  have hKon : bits F.K_on ≤ bits (3 * b.q_total + 1) :=
    bits_mono (le_trans (AuthKindFuels.K_on_le_q_total S b) (by omega))
  have hKro : bits F.K_ro ≤ bits (3 * b.q_total + 1) :=
    bits_mono (le_trans (AuthKindFuels.K_ro_le_q_total S b) (by omega))
  have hKcap : bits F.K_cap ≤ bits (3 * b.q_total + 1) := by
    apply bits_mono
    change F.M_off + 2 * F.M_on + 1 ≤ 3 * b.q_total + 1
    have h1 : F.M_off ≤ b.q_total := Nat.min_le_right _ _
    have h2 : F.M_on ≤ b.q_total := Nat.min_le_right _ _
    omega
  have hMdh : bits (min F.K_on S.N_dh) ≤ bits F.K_on := bits_mono (Nat.min_le_left _ _)
  change sz ≤ 15000000 + 1100 * bits F.K_on + 250 * bits F.K_ro + 50 * bits F.K_cap +
    300 * bits (min F.K_on S.N_dh) at hsz
  omega

/-- Static size of the hoisted `a1g2KindProgH` fits the reduction size budget. -/
theorem a1g2KindProgH_size_le (S : Setup) (b : QueryBudget) :
    (a1g2KindProgH S b).size ≤ reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) := by
  have hH : (a1g2KindProgH S b).handle.size ≤ 16000000 + 1700 * bits (stepCostBudget S b) := by
    change (a1g2KindHandleH S b).size ≤ _
    refine handle_size_le_of_sum S b ?_
    unfold a1g2KindHandleH; dsimp only; generalize AuthKindFuels.ofBudget S b = F
    have h := dispatchAuthQ_size_le (qE := .v1) (a1gArm_initPrin F) (a1gArm_corrupt F)
      (a1gArm_genSPKH F) (a1gArm_genOPK F) (a1gArm_sendH S F true) (a1gArm_sendH S F false)
      (a1gArm_recv S F true) (a1gArm_recv S F false) (a1gArm_roQuery F) (a1gArm_roRootQueryH F)
      (a1gArm_revealDh F) (a1gArm_registerKey F)
    have h1 := a1gArm_initPrin_size_sharp_le F; have h2 := a1gArm_corrupt_size_sharp_le F
    have h3 := a1gArm_genSPKH_size_sharp_le F; have h4 := a1gArm_genOPK_size_sharp_le F
    have h5 := a1gArm_sendH_size_le S F true; have h6 := a1gArm_sendH_size_le S F false
    have h7 := a1gArm_recv_size_le S F true; have h8 := a1gArm_recv_size_le S F false
    have h9 := a1gArm_roQuery_size_le F; have h10 := a1gArm_roRootQueryH_size_le F
    have h11 := a1gArm_revealDh_size_sharp_le F; have h12 := a1gArm_registerKey_size_sharp_le F
    simp only [authKind0ArmSizeBound, authKind0ArmSizeBoundH, authKind1ArmSizeBound,
      Expr.v1, Expr.size] at h h5 h6 h7 h8 h9 h10 ⊢
    omega
  have hI := a1g2KindInit_size_le S b; have hF := a1g2KindFinish_size_le S b
  unfold reductionSizeBudget; dsimp only [CostedReduction.size, a1g2KindProgH] at hH ⊢; omega

/-- Static size of the hoisted `a1s2KindProgH` fits the reduction size budget. -/
theorem a1s2KindProgH_size_le (S : Setup) (b : QueryBudget) :
    (a1s2KindProgH S b).size ≤ reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) := by
  have hH : (a1s2KindProgH S b).handle.size ≤ 16000000 + 1700 * bits (stepCostBudget S b) := by
    change (a1s2KindHandleH S b).size ≤ _
    refine handle_size_le_of_sum S b ?_
    unfold a1s2KindHandleH; dsimp only; generalize AuthKindFuels.ofBudget S b = F
    have h := dispatchAuthQ_size_le (qE := .v1) (a1sArm_initPrin F) (a1sArm_corrupt F)
      (a1sArm_genSPKH F) (a1sArm_genOPK F) (a1sArm_sendH S F true) (a1sArm_sendH S F false)
      (a1sArm_recv S F true) (a1sArm_recv S F false) (a1sArm_roQuery F) (a1sArm_roRootQueryH F)
      (a1sArm_revealDh F) (a1sArm_registerKey F)
    have h1 := a1sArm_initPrin_size_sharp_le F; have h2 := a1sArm_corrupt_size_sharp_le F
    have h3 := a1sArm_genSPKH_size_sharp_le F; have h4 := a1sArm_genOPK_size_sharp_le F
    have h5 := a1sArm_sendH_size_le S F true; have h6 := a1sArm_sendH_size_le S F false
    have h7 := a1sArm_recv_size_le S F true; have h8 := a1sArm_recv_size_le S F false
    have h9 := a1sArm_roQuery_size_le F; have h10 := a1sArm_roRootQueryH_size_le F
    have h11 := a1sArm_revealDh_size_sharp_le F; have h12 := a1sArm_registerKey_size_sharp_le F
    simp only [authKind0ArmSizeBound, authKind0ArmSizeBoundH, authKind1ArmSizeBound,
      Expr.v1, Expr.size] at h h5 h6 h7 h8 h9 h10 ⊢
    omega
  have hI := a1s2KindInit_size_le S b; have hF := a1s2KindFinish_size_le
  unfold reductionSizeBudget; dsimp only [CostedReduction.size, a1s2KindProgH] at hH ⊢; omega

end Computational.Proofs.WordRAM.Form1.AuthGapDhKHSize

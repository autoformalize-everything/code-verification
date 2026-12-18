/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.AtomicLift -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfCost -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.Size
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBaseRo

/-!
# Cost, Size, `.random64`, and Query Bounds for `AuthM5KBase`

Provides modular step-cost, syntax-tree size, literal-size, `.random64`-coin, and primitive-query
bounds for every shared Audit M5 building block in `AuthM5KBase`:
- atomic shadow RO arms and sync (`roM5ShadowArmC`, `roRootM5ShadowArmC`, `syncM5ShadowRespC`),
- generic `liftM5Comp1` / `liftM5PrimChal1` transfer lemmas,
- shared one-key M5 base handlers (`m5InitPrin1KeyB`, `m5CorruptB`, `m5GenSpkB`, `m5GenOpkB`,
  `m5RegisterB`),
- shared M5 send/recv prepare, finish, cache, schedule, and finalize blocks.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseCost

open OracleSpec OracleComp
open _root_.SignalPqxdh (Setup Bytes authMaxMsgLen authMaxWireLen)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface pqChalIface ChallengerOracle
  PTag PSamp B)
open _root_.ReductionDsl (Ty Var Expr Comp Iface pqAtomicSig pqAtomicOps PB bits drKeyT)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (
  TagLift AtomicIface embedTy mapExpr mapComp exprRename compRename
  exprRename_cost exprRename_size mapExpr_size exprLitSize compLitSize pqOpLitSize
  compRename_cost compRename_size compRename_queries
  mapComp_cost_two_mul_le mapComp_size_le mapComp_queries_le
  sampR64W r64W)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (
  avlHeightCap)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  roAvlTy roRootAvlTy roBothAvlTy roListAtomicTy roRootListAtomicTy authRespAtomicTy
  liftExpr1 liftExpr2 aNoneAtomicE aDrKeyAtomicE aRootKdfAtomicE
  roShadowStepC roRootShadowStepC syncRoBothC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBaseRo (
  roShadowStepC_queries_zero roShadowStepC_cost_le roShadowStepC_size_le
  roRootShadowStepC_queries_zero roRootShadowStepC_cost_le roRootShadowStepC_size_le
  syncRoBothC_queries_zero syncRoBothC_cost_le syncRoBothC_size_le)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (
  PT Ext v bindV letV caseOptV caseSumV findMV anyMV consumeFirstMV
  eLet eCaseOpt eCaseSum eFind eAny eMap litB bytesLen bytesBeq bytesBeqWM u32OfNat u32Beq
  boolOr boolBeq natEq nat2Eq nat3Eq bytes2Eq optU32Eq sidEq kyberEq kyberCheckE
  isSomeE optFst optSnd encEC encKEM firstMsgADE buildSecretsE takeKB catB
  samplePrim queryPrim liftPrimComp primW primWS
  drKeyTy msgKeysTy authStateTy authHybridStateTy sendQTy recvQTy sessionIdTy recvFinishTagTy
  preKeyBundleTy
  peMk peUpd peSecIKA0 peIkAPk peSecIKAsign peIkSignPk peCorrupted
  sbMk sbSpkSk sbSpkPk sbPqspkSk sbPqspkPk
  oeMk oeUpd oeOpkSk oeOpkPk oeConsumed
  pkbIkB pkbSpkId pkbSpkB pkbSpkSig pkbOpkB? pkbPqspkId pkbPqspkB pkbPqspkSig
  hdrIkAPk hdrEkAPk hdrSpkId hdrOpkId? hdrPqspkId hdrKemCt hdMk
  pkmHdr pkmEphAPk pkmPqRatchetMsg pkmAeadCt pmMk
  buMk seMk soMk snoMk roMk rnoMk soMarkMatched snoMarkMatched ikrMk rkrMk iasMk
  soA0 soB0 soSb soOb soA1 soPk1 soCt soM soMatched
  snoA0 snoB0 snoSb snoA1 snoPk1 snoCt snoM snoMatched
  roBCorr roA0 roB0 roSb roOb roA1 roPk1 roCt roM
  rnoBCorr rnoA0 rnoB0 rnoSb rnoA1 rnoPk1 rnoCt rnoM
  aseEkASk aseFresh aseSpkHonest asePqspkHonest aseChallenged
  ikrPqspkPk ikrKemCt ikrKemSs rkrPqspkPk rkrKemCt rkrKemSs
  bytesCons bytesVarint eLet2 widenB optU32Eq optU32Eq_cost bits_4096
  iasSid iasIkAPk iasPeerIkPk iasPeerSpkPk iasPeerOpkPk? iasEkAPk iasPeerPqspkPk iasKemCt
  iasEphAPk iasDrKey iasRk1 iasMkSeed iasCk1_1
  asSecb asHasWonAuth asPrincipals asSpkBundles asOpkEntries asSessions
  asUsedSendSessions asUsedRecvOPK asUsedRecvNoOPK asUsedKyberTriples
  asSentOPKEvents asSentNoOPKEvents asRecvdOPKEvents asRecvdNoOPKEvents
  asRoCache asRootRoCache asAdvKeys stMk stUpd
  ahsBase ahsInitKemRecs ahsRecvKemRecs ahsIdealSessions ahsMk ahsUpd
  aNone aInitPrin aPk aCorr aBundle aSendFresh aSendUnfresh aRecvHonest aRecvUnfresh
  findHonestC isAdvRegC isGameSpkC isGameOpkC koskBundleOkC koskSenderOkC resolveSigPkC
  checkBundleProvenanceExactC checkBundleSpkHonIdealC matchIdealAuthHandshakeC
  matchSentOPKC matchSentNoOPKC hkdfRoC rootRoC
  allHonestEcPksAuthDslK hasDuplicateBytesDsl hasBadSigAuthDsl
  hasKemPkCollisionAuthDsl hasBadKemShCrRecordsDsl notAllChallengedCleanDsl
  bits_0 bits_32 authMaxMsgLen_val authMaxWireLen_val
  cost_boolOr cost_boolBeq cost_litB cost_catB cost_encEC cost_encKEM cost_takeKB
  cost_bytesLen cost_bytesBeq cost_bytesBeqWM cost_u32OfNat cost_u32Beq
  cost_samplePrim cost_queryPrim cost_letC cost_liftPrimComp
  firstMsgADE_cost buildSecretsE_cost sidEq_cost kyberCheckE_cost
  koskBundleOkC_cost koskSenderOkC_cost checkBundleProvenanceExactC_cost
  matchIdealAuthHandshakeC_cost hkdfRoC_cost rootRoC_cost
  hasDuplicateBytesDsl_cost hasBadSigAuthDsl_cost hasKemPkCollisionAuthDsl_cost
  hasBadKemShCrRecordsDsl_cost notAllChallengedCleanDsl_cost
  queries_letC koskBundleOkC_queries koskSenderOkC_queries
  checkBundleProvenanceExactC_queries matchIdealAuthHandshakeC_queries)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (
  roCacheLegTy rootRoCacheLegTy idealRootCacheTy m5MkSaltCacheTy authM5StateTy bKeyTy mkKeyTy
  m5Hyb m5Irc m5Mkc m5Base m5Upd m5SetBase bKeyEq mkKeyEq isTargetB2RootKeyE
  authM5AtomicTy authM5ShadowStTy m5RoCacheE m5RootRoCacheE m5HasWonE m5SetRoCacheE
  m5SetRootRoCacheE roM5ShadowArmC roRootM5ShadowArmC syncM5ShadowRespC liftM5Comp1
  liftM5PrimChal1 m5InitPrin1KeyB m5CorruptB m5GenSpkB m5GenOpkB m5RegisterB
  preparedM5SendTy pmsSid pmsUEntry pmsPeer? pmsFlags pmsIsFresh pmsIsIdeal pmsSpkHon
  pmsOpkHon pmsPqspkHon pmsBundle pmsM01 pmsKeys7 pmsEkASk pmsEkAPk pmsSs pmsKemCt
  pmsEphASk pmsEphAPk pmsSpqrCoins pmsDrKey pmsRkCk pmsRk1 pmsCk1_0 pmsMsgPlain pmsCaches
  pmsRoCache pmsRootRoCache m5PersistPreparedSendE finishAuthM5SendNoPE prepareAuthM5SendKC
  finishNonIdealSendKC finishUnifSendKC m5RecvSchedResTy preparedM5RecvTy pmrSecrets pmrDhR
  pmrAd pmrMsg pmrMatched? pmrSameEph pmrHstDec prepareAuthM5RecvKC finishAuthM5RecvKC
  evalIdealRootCacheKC evalMkSaltCacheKC evalCorruptedTailKC finishRecvG3_7TailKC
  evalRecvScheduleG3_7KC finalizeAuthM5BodyKC finalizeAuthM5HybKC finalizeAuthM5ClosedKC)

/-! ## Section 1: Generic `liftPrimComp` / `liftM5*` and Atomic Shadow RO Bounds -/

theorem liftPrimComp_size {C : ChallengerOracle} {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    (liftPrimComp (C := C) c).size = c.size := by
  induction c <;> (simp only [liftPrimComp, Comp.size, *]; try rfl)

theorem liftPrimComp_litSize {C : ChallengerOracle} {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    compLitSize (liftPrimComp (C := C) c) = compLitSize c := by
  induction c <;> (simp only [liftPrimComp, compLitSize, *]; try rfl)

theorem liftPrimComp_queries {C : ChallengerOracle} {Γ : List PT} {t : PT}
    (w : (pqChalIface C).Tag → ℕ) (ws : PSamp → ℕ)
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    (liftPrimComp (C := C) c).queries w ws = c.queries (fun g => w (.inl g)) ws := by
  induction c <;> simp only [liftPrimComp, Comp.queries, *]

theorem liftM5Comp1_cost_two_mul_le {ι : Type} {T : OracleSpec ι}
    {I : Iface pqSig T} {A : AtomicIface T}
    (tl : TagLift I A) {a r : PT} (c : Comp pqxdhOps I [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) :
    2 * (liftM5Comp1 tl c e).cost ≤
      2 * e.cost + 4 + 3 * c.cost + 78 * c.queries (fun _ => 0) (sampR64W tl.hsmp) := by
  have hM := mapComp_cost_two_mul_le tl c
  simp only [liftM5Comp1, Comp.cost, compRename_cost]
  omega

theorem liftM5Comp1_size_le {ι : Type} {T : OracleSpec ι}
    {I : Iface pqSig T} {A : AtomicIface T}
    (tl : TagLift I A) (htl : tl.QuerySizeLe) {a r : PT} (c : Comp pqxdhOps I [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) :
    (liftM5Comp1 tl c e).size ≤ e.size + 2 + 10 * c.size + compLitSize c := by
  have hM := mapComp_size_le tl htl c
  simp only [liftM5Comp1, Comp.size, compRename_size]
  omega

theorem liftM5Comp1_queries_le {ι : Type} {T : OracleSpec ι}
    {I : Iface pqSig T} {A : AtomicIface T}
    (tl : TagLift I A) (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) (w' : A.Tag → ℕ)
    (hw : ∀ {Γ} (g : I.Tag) (e : Expr pqAtomicOps Γ (embedTy (I.dom g))),
      (tl.mapQuery g e).queries w' (fun _ => 0) ≤ w g)
    {a r : PT} (c : Comp pqxdhOps I [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) :
    (liftM5Comp1 tl c e).queries w' (fun _ => 0) ≤ c.queries w ws := by
  have hM := mapComp_queries_le tl w ws w' hw c
  simp only [liftM5Comp1, Comp.queries, compRename_queries, Nat.zero_add]
  exact hM

theorem liftM5PrimChal1_cost_two_mul_le {C : ChallengerOracle}
    {A : AtomicIface (_root_.SignalPqxdh.PrimBaseSpec + C.spec)}
    (tl : TagLift (pqChalIface C) A) {a r : PT} (c : Comp pqxdhOps pqPrimIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) :
    2 * (liftM5PrimChal1 tl c e).cost ≤
      2 * e.cost + 4 + 3 * c.cost + 78 * c.queries (fun _ => 0) (sampR64W (I := pqPrimIface) rfl) := by
  have h := liftM5Comp1_cost_two_mul_le tl (liftPrimComp (C := C) c) e
  have hq : (liftPrimComp (C := C) c).queries (fun _ => 0) (sampR64W tl.hsmp) =
      c.queries (fun _ => 0) (sampR64W (I := pqPrimIface) rfl) :=
    liftPrimComp_queries (C := C) (fun _ => 0) (sampR64W (I := pqPrimIface) rfl) c
  rw [cost_liftPrimComp, hq] at h
  exact h

theorem liftM5PrimChal1_size_le {C : ChallengerOracle}
    {A : AtomicIface (_root_.SignalPqxdh.PrimBaseSpec + C.spec)}
    (tl : TagLift (pqChalIface C) A) (htl : tl.QuerySizeLe) {a r : PT}
    (c : Comp pqxdhOps pqPrimIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) :
    (liftM5PrimChal1 tl c e).size ≤ e.size + 2 + 10 * c.size + compLitSize c := by
  have h := liftM5Comp1_size_le tl htl (liftPrimComp (C := C) c) e
  rw [liftPrimComp_size, liftPrimComp_litSize] at h
  exact h

theorem liftM5PrimChal1_queries_le {C : ChallengerOracle}
    {A : AtomicIface (_root_.SignalPqxdh.PrimBaseSpec + C.spec)}
    (tl : TagLift (pqChalIface C) A) (w : (pqChalIface C).Tag → ℕ) (ws : PSamp → ℕ)
    (w' : A.Tag → ℕ)
    (hw : ∀ {Γ} (g : (pqChalIface C).Tag) (e : Expr pqAtomicOps Γ (embedTy ((pqChalIface C).dom g))),
      (tl.mapQuery g e).queries w' (fun _ => 0) ≤ w g)
    {a r : PT} (c : Comp pqxdhOps pqPrimIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) :
    (liftM5PrimChal1 tl c e).queries w' (fun _ => 0) ≤ c.queries (fun g => w (.inl g)) ws := by
  have h := liftM5Comp1_queries_le tl w ws w' hw (liftPrimComp (C := C) c) e
  rw [liftPrimComp_queries] at h
  exact h

private theorem liftExpr1_cost_le {a b : PT} {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqxdhOps [a] b) (argE : Expr pqAtomicOps Γ (embedTy a)) {C : ℕ}
    (hc : (mapExpr e).cost + 1 ≤ C) : (liftExpr1 e argE).cost ≤ argE.cost + C := by
  simp only [liftExpr1, Expr.cost, exprRename_cost]; omega

private theorem liftExpr1_size_le {a b : PT} {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqxdhOps [a] b) (argE : Expr pqAtomicOps Γ (embedTy a)) {S : ℕ}
    (hs : e.size + exprLitSize e + 1 ≤ S) : (liftExpr1 e argE).size ≤ argE.size + S := by
  simp only [liftExpr1, Expr.size, exprRename_size, mapExpr_size]; omega

private theorem liftExpr2_cost_le {a b c : PT} {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqxdhOps [a, b] c)
    (a0 : Expr pqAtomicOps Γ (embedTy a)) (a1 : Expr pqAtomicOps Γ (embedTy b)) {C : ℕ}
    (hc : (mapExpr e).cost + 2 ≤ C) : (liftExpr2 e a0 a1).cost ≤ a0.cost + a1.cost + C := by
  simp only [liftExpr2, Expr.cost, exprRename_cost]; omega

private theorem liftExpr2_size_le {a b c : PT} {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqxdhOps [a, b] c)
    (a0 : Expr pqAtomicOps Γ (embedTy a)) (a1 : Expr pqAtomicOps Γ (embedTy b)) {S : ℕ}
    (hs : e.size + exprLitSize e + 2 ≤ S) : (liftExpr2 e a0 a1).size ≤ a0.size + a1.size + S := by
  simp only [liftExpr2, Expr.size, exprRename_size, mapExpr_size]; omega

theorem m5RoCacheE_cost {Γ : List (Ty pqAtomicSig)} (mstE : Expr pqAtomicOps Γ authM5AtomicTy) :
    (m5RoCacheE mstE).cost ≤ mstE.cost + 25 := by unfold m5RoCacheE; apply liftExpr1_cost_le; decide

theorem m5RootRoCacheE_cost {Γ : List (Ty pqAtomicSig)} (mstE : Expr pqAtomicOps Γ authM5AtomicTy) :
    (m5RootRoCacheE mstE).cost ≤ mstE.cost + 26 := by unfold m5RootRoCacheE; apply liftExpr1_cost_le; decide

theorem m5HasWonE_cost {Γ : List (Ty pqAtomicSig)} (mstE : Expr pqAtomicOps Γ authM5AtomicTy) :
    (m5HasWonE mstE).cost ≤ mstE.cost + 10 := by unfold m5HasWonE; apply liftExpr1_cost_le; decide

theorem m5SetRoCacheE_cost {Γ : List (Ty pqAtomicSig)}
    (mstE : Expr pqAtomicOps Γ authM5AtomicTy) (roE : Expr pqAtomicOps Γ roListAtomicTy) :
    (m5SetRoCacheE mstE roE).cost ≤ mstE.cost + roE.cost + 270 := by
  unfold m5SetRoCacheE; exact Nat.le_trans (liftExpr2_cost_le (C := 270) _ _ _ (by decide)) (by omega)

theorem m5SetRootRoCacheE_cost {Γ : List (Ty pqAtomicSig)}
    (mstE : Expr pqAtomicOps Γ authM5AtomicTy) (rootE : Expr pqAtomicOps Γ roRootListAtomicTy) :
    (m5SetRootRoCacheE mstE rootE).cost ≤ mstE.cost + rootE.cost + 270 := by
  unfold m5SetRootRoCacheE; exact Nat.le_trans (liftExpr2_cost_le (C := 270) _ _ _ (by decide)) (by omega)

theorem m5RoCacheE_size {Γ : List (Ty pqAtomicSig)} (mstE : Expr pqAtomicOps Γ authM5AtomicTy) :
    (m5RoCacheE mstE).size ≤ mstE.size + 30 := by unfold m5RoCacheE; apply liftExpr1_size_le; decide

theorem m5RootRoCacheE_size {Γ : List (Ty pqAtomicSig)} (mstE : Expr pqAtomicOps Γ authM5AtomicTy) :
    (m5RootRoCacheE mstE).size ≤ mstE.size + 30 := by unfold m5RootRoCacheE; apply liftExpr1_size_le; decide

theorem m5HasWonE_size {Γ : List (Ty pqAtomicSig)} (mstE : Expr pqAtomicOps Γ authM5AtomicTy) :
    (m5HasWonE mstE).size ≤ mstE.size + 12 := by unfold m5HasWonE; apply liftExpr1_size_le; decide

theorem m5SetRoCacheE_size {Γ : List (Ty pqAtomicSig)}
    (mstE : Expr pqAtomicOps Γ authM5AtomicTy) (roE : Expr pqAtomicOps Γ roListAtomicTy) :
    (m5SetRoCacheE mstE roE).size ≤ mstE.size + roE.size + 280 := by
  unfold m5SetRoCacheE; exact Nat.le_trans (liftExpr2_size_le (S := 280) _ _ _ (by decide)) (by omega)

theorem m5SetRootRoCacheE_size {Γ : List (Ty pqAtomicSig)}
    (mstE : Expr pqAtomicOps Γ authM5AtomicTy) (rootE : Expr pqAtomicOps Γ roRootListAtomicTy) :
    (m5SetRootRoCacheE mstE rootE).size ≤ mstE.size + rootE.size + 280 := by
  unfold m5SetRootRoCacheE; exact Nat.le_trans (liftExpr2_size_le (S := 280) _ _ _ (by decide)) (by omega)

private theorem aDrKeyAtomicE_cs {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (drKeyT (ℓ := 0) (Pt := Empty))) :
    (aDrKeyAtomicE e).cost ≤ e.cost + 15 ∧ (aDrKeyAtomicE e).size ≤ e.size + 15 :=
  ⟨by unfold aDrKeyAtomicE; apply liftExpr1_cost_le; decide, by unfold aDrKeyAtomicE; apply liftExpr1_size_le; decide⟩

private theorem aRootKdfAtomicE_cs {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))) :
    (aRootKdfAtomicE e).cost ≤ e.cost + 25 ∧ (aRootKdfAtomicE e).size ≤ e.size + 25 :=
  ⟨by unfold aRootKdfAtomicE; apply liftExpr1_cost_le; decide, by unfold aRootKdfAtomicE; apply liftExpr1_size_le; decide⟩

theorem roM5ShadowArmC_queries_zero {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    (checkAuth : Bool) (w : A.toIface.Tag → ℕ) (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (msE : Expr pqAtomicOps Γ authM5ShadowStTy) (secE : Expr pqAtomicOps Γ (PB 192)) :
    (roM5ShadowArmC A checkAuth cap msE secE).queries w (fun _ => 0) = 0 := by
  cases checkAuth <;> simp [roM5ShadowArmC, Comp.queries, roShadowStepC_queries_zero]

theorem roM5ShadowArmC_cost_le {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    (checkAuth : Bool) (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (msE : Expr pqAtomicOps Γ authM5ShadowStTy) (secE : Expr pqAtomicOps Γ (PB 192)) :
    (roM5ShadowArmC A checkAuth cap msE secE).cost ≤ 4420 * bits cap + 1540 + msE.cost + secE.cost := by
  unfold roM5ShadowArmC
  let Γ1 := Ty.prod authM5ShadowStTy (PB 192) :: Γ
  let Γ2 := Ty.prod (drKeyT (ℓ := 0) (Pt := Empty)) (.prod roListAtomicTy roAvlTy) :: Γ1
  have hw := m5HasWonE_cost (Γ := Γ1) (.fst (.fst .v0))
  have h1 := roShadowStepC_cost_le A cap (Γ := Γ1) (m5RoCacheE (.fst (.fst .v0))) (.fst (.snd (.fst .v0))) (.snd .v0)
  have h2 := m5RoCacheE_cost (Γ := Γ1) (.fst (.fst .v0))
  have h3 := (aDrKeyAtomicE_cs (Γ := Γ2) (.fst .v0)).1
  have h4 := m5SetRoCacheE_cost (Γ := Γ2) (.fst (.fst .v1)) (.fst (.snd .v0))
  cases checkAuth <;> (
    dsimp only [aNoneAtomicE, Expr.v0, Expr.v1] at hw h1 h2 h3 h4 ⊢
    simp only [Bool.false_eq_true, ite_true, ite_false, Comp.cost, Expr.cost] at hw h1 h2 h3 h4 ⊢
    omega)

theorem roM5ShadowArmC_var_cost_le {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    (checkAuth : Bool) (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (msE : Expr pqAtomicOps Γ authM5ShadowStTy) (secE : Expr pqAtomicOps Γ (PB 192))
    (hms : msE.cost ≤ 5) (hsec : secE.cost ≤ 5) :
    (roM5ShadowArmC A checkAuth cap msE secE).cost ≤ 4420 * bits cap + 1550 := by
  have := roM5ShadowArmC_cost_le A checkAuth cap msE secE; omega

theorem roM5ShadowArmC_size_le {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    (checkAuth : Bool) (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (msE : Expr pqAtomicOps Γ authM5ShadowStTy) (secE : Expr pqAtomicOps Γ (PB 192)) :
    (roM5ShadowArmC A checkAuth cap msE secE).size ≤ 2360 + 2 * bits (avlHeightCap cap) + msE.size + secE.size := by
  unfold roM5ShadowArmC
  let Γ1 := Ty.prod authM5ShadowStTy (PB 192) :: Γ
  let Γ2 := Ty.prod (drKeyT (ℓ := 0) (Pt := Empty)) (.prod roListAtomicTy roAvlTy) :: Γ1
  have hw := m5HasWonE_size (Γ := Γ1) (.fst (.fst .v0))
  have h1 := roShadowStepC_size_le A cap (Γ := Γ1) (m5RoCacheE (.fst (.fst .v0))) (.fst (.snd (.fst .v0))) (.snd .v0)
  have h2 := m5RoCacheE_size (Γ := Γ1) (.fst (.fst .v0))
  have h3 := (aDrKeyAtomicE_cs (Γ := Γ2) (.fst .v0)).2
  have h4 := m5SetRoCacheE_size (Γ := Γ2) (.fst (.fst .v1)) (.fst (.snd .v0))
  cases checkAuth <;> (
    dsimp only [aNoneAtomicE, Expr.v0, Expr.v1] at hw h1 h2 h3 h4 ⊢
    simp only [Bool.false_eq_true, ite_true, ite_false, Comp.size, Expr.size] at hw h1 h2 h3 h4 ⊢
    omega)

theorem roRootM5ShadowArmC_queries_zero {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    (checkAuth : Bool) (w : A.toIface.Tag → ℕ) (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (msE : Expr pqAtomicOps Γ authM5ShadowStTy) (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))) :
    (roRootM5ShadowArmC A checkAuth cap msE inpE).queries w (fun _ => 0) = 0 := by
  cases checkAuth <;> simp [roRootM5ShadowArmC, Comp.queries, roRootShadowStepC_queries_zero]

theorem roRootM5ShadowArmC_cost_le {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    (checkAuth : Bool) (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (msE : Expr pqAtomicOps Γ authM5ShadowStTy) (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))) :
    (roRootM5ShadowArmC A checkAuth cap msE inpE).cost ≤ 4080 * bits cap + 1150 + msE.cost + inpE.cost := by
  unfold roRootM5ShadowArmC
  let Γ1 := Ty.prod authM5ShadowStTy (.prod (PB 32) (PB 32)) :: Γ
  let Γ2 := Ty.prod (.prod (PB 32) (PB 32)) (.prod roRootListAtomicTy roRootAvlTy) :: Γ1
  have hw := m5HasWonE_cost (Γ := Γ1) (.fst (.fst .v0))
  have h1 := roRootShadowStepC_cost_le A cap (Γ := Γ1) (m5RootRoCacheE (.fst (.fst .v0))) (.snd (.snd
      (.fst .v0))) (.snd .v0)
  have h2 := m5RootRoCacheE_cost (Γ := Γ1) (.fst (.fst .v0))
  have h3 := (aRootKdfAtomicE_cs (Γ := Γ2) (.fst .v0)).1
  have h4 := m5SetRootRoCacheE_cost (Γ := Γ2) (.fst (.fst .v1)) (.fst (.snd .v0))
  cases checkAuth <;> (
    dsimp only [aNoneAtomicE, Expr.v0, Expr.v1] at hw h1 h2 h3 h4 ⊢
    simp only [Bool.false_eq_true, ite_true, ite_false, Comp.cost, Expr.cost] at hw h1 h2 h3 h4 ⊢
    omega)

theorem roRootM5ShadowArmC_var_cost_le {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    (checkAuth : Bool) (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (msE : Expr pqAtomicOps Γ authM5ShadowStTy) (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32)))
    (hms : msE.cost ≤ 5) (hinp : inpE.cost ≤ 5) :
    (roRootM5ShadowArmC A checkAuth cap msE inpE).cost ≤ 4420 * bits cap + 1350 := by
  have := roRootM5ShadowArmC_cost_le A checkAuth cap msE inpE; have := _root_.ReductionDsl.one_le_bits cap; omega

theorem roRootM5ShadowArmC_size_le {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    (checkAuth : Bool) (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (msE : Expr pqAtomicOps Γ authM5ShadowStTy) (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))) :
    (roRootM5ShadowArmC A checkAuth cap msE inpE).size ≤ 2410 + 2 * bits (avlHeightCap cap) + msE.size + inpE.size := by
  unfold roRootM5ShadowArmC
  let Γ1 := Ty.prod authM5ShadowStTy (.prod (PB 32) (PB 32)) :: Γ
  let Γ2 := Ty.prod (.prod (PB 32) (PB 32)) (.prod roRootListAtomicTy roRootAvlTy) :: Γ1
  have hw := m5HasWonE_size (Γ := Γ1) (.fst (.fst .v0))
  have h1 := roRootShadowStepC_size_le A cap (Γ := Γ1) (m5RootRoCacheE (.fst (.fst .v0))) (.snd (.snd
      (.fst .v0))) (.snd .v0)
  have h2 := m5RootRoCacheE_size (Γ := Γ1) (.fst (.fst .v0))
  have h3 := (aRootKdfAtomicE_cs (Γ := Γ2) (.fst .v0)).2
  have h4 := m5SetRootRoCacheE_size (Γ := Γ2) (.fst (.fst .v1)) (.fst (.snd .v0))
  cases checkAuth <;> (
    dsimp only [aNoneAtomicE, Expr.v0, Expr.v1] at hw h1 h2 h3 h4 ⊢
    simp only [Bool.false_eq_true, ite_true, ite_false, Comp.size, Expr.size] at hw h1 h2 h3 h4 ⊢
    omega)

theorem syncM5ShadowRespC_queries_zero {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (rsmE : Expr pqAtomicOps Γ (.prod authRespAtomicTy authM5AtomicTy))
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy) :
    (syncM5ShadowRespC (I := I) cap rsmE roBothE).queries w ws = 0 := by
  simp [syncM5ShadowRespC, Comp.queries, syncRoBothC_queries_zero]

theorem syncM5ShadowRespC_cost_le {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (rsmE : Expr pqAtomicOps Γ (.prod authRespAtomicTy authM5AtomicTy))
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy) :
    (syncM5ShadowRespC (I := I) cap rsmE roBothE).cost ≤ 8500 * bits cap + 2050 + rsmE.cost + roBothE.cost := by
  unfold syncM5ShadowRespC
  let Γ1 := Ty.prod (.prod authRespAtomicTy authM5AtomicTy) roBothAvlTy :: Γ
  have h1 := syncRoBothC_cost_le (I := I) cap (Γ := Γ1) (m5RoCacheE (.snd (.fst .v0))) (m5RootRoCacheE (.snd
      (.fst .v0))) (.snd .v0)
  have h2 := m5RoCacheE_cost (Γ := Γ1) (.snd (.fst .v0))
  have h3 := m5RootRoCacheE_cost (Γ := Γ1) (.snd (.fst .v0))
  dsimp only [Expr.v0, Expr.v1] at h1 h2 h3 ⊢; simp only [Comp.cost, Expr.cost] at h1 h2 h3 ⊢; omega

theorem syncM5ShadowRespC_size_le {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (rsmE : Expr pqAtomicOps Γ (.prod authRespAtomicTy authM5AtomicTy))
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy) :
    (syncM5ShadowRespC (I := I) cap rsmE roBothE).size ≤ 3860 + 4 * bits (avlHeightCap cap) + rsmE.size + roBothE.size := by
  unfold syncM5ShadowRespC
  let Γ1 := Ty.prod (.prod authRespAtomicTy authM5AtomicTy) roBothAvlTy :: Γ
  have h1 := syncRoBothC_size_le (I := I) cap (Γ := Γ1) (m5RoCacheE (.snd (.fst .v0))) (m5RootRoCacheE (.snd
      (.fst .v0))) (.snd .v0)
  have h2 := m5RoCacheE_size (Γ := Γ1) (.snd (.fst .v0))
  have h3 := m5RootRoCacheE_size (Γ := Γ1) (.snd (.fst .v0))
  dsimp only [Expr.v0, Expr.v1] at h1 h2 h3 ⊢; simp only [Comp.size, Expr.size] at h1 h2 h3 ⊢; omega

/-! ## Section 2: `pqxdhOps` Helpers — Cost, `.random64`, Prim Queries, Size, and Literal Size -/

@[local simp] private theorem samplePrim_r64_eq {Γ : List PT} (s : PSamp) :
    (samplePrim (Γ := Γ) s).queries (fun _ => 0) (sampR64W rfl) = r64W s := rfl

@[local simp] private theorem queryPrim_r64_eq {Γ : List PT} (g : PTag)
    (e : Expr pqxdhOps Γ g.dom) :
    (queryPrim g e).queries (fun _ => 0) (sampR64W rfl) = 0 := rfl

@[local simp] private theorem samplePrim_prim_eq {Γ : List PT} (s : PSamp) :
    (samplePrim (Γ := Γ) s).queries primW primWS = 0 := rfl

@[local simp] private theorem queryPrim_prim_eq {Γ : List PT} (g : PTag)
    (e : Expr pqxdhOps Γ g.dom) :
    (queryPrim g e).queries primW primWS = 1 := rfl

@[local simp] private theorem v_size {Γ₁ Δ : List PT} {t : PT} (x : Var Γ₁ t) [Ext Γ₁ Δ] :
    (v (Δ := Δ) x).size = 1 := rfl

@[local simp] private theorem v_litSize {Γ₁ Δ : List PT} {t : PT} (x : Var Γ₁ t) [Ext Γ₁ Δ] :
    exprLitSize (v (Δ := Δ) x) = 0 := rfl

@[local simp] private theorem v_cost {Γ₁ Δ : List PT} {t : PT} (x : Var Γ₁ t) [Ext Γ₁ Δ] :
    (v (Δ := Δ) x).cost = 1 := rfl

private theorem bool_ite_eq_cond {α : Sort*} (b : Bool) (t e : α) :
    (if b = true then t else e) = cond b t e := by
  cases b <;> rfl

@[local simp] private theorem m5_pqxdhOps_opSize_inl (o : _root_.SignalPqxdh.LegacyCosted.BOp) :
    pqxdhOps.opSize (@Sum.inl _root_.SignalPqxdh.LegacyCosted.BOp _root_.SignalPqxdh.LegacyCosted.UOp o) = 0 := rfl

@[local simp] private theorem m5_pqxdhOps_opSize_inr (o : _root_.SignalPqxdh.LegacyCosted.UOp) :
    pqxdhOps.opSize (@Sum.inr _root_.SignalPqxdh.LegacyCosted.BOp _root_.SignalPqxdh.LegacyCosted.UOp o) = 0 := rfl

@[local simp] private theorem findHonestC_queries_m5 (S : Setup) (K : ℕ) {Γ Δ : List PT}
    (st : Var Γ authStateTy) [Ext Γ Δ] (pk : Expr pqxdhOps Δ (B 32)) :
    (findHonestC S K st pk).queries primW primWS = min K S.N_dh * 2 := by
  simp [findHonestC, letV, bindV, findMV, Comp.queries, queries_letC, queryPrim_prim_eq]

@[local simp] private theorem resolveSigPkC_queries_m5 (S : Setup) (K : ℕ) {Γ Δ : List PT}
    (st : Var Γ authStateTy) [Ext Γ Δ] (pk : Expr pqxdhOps Δ (B 32)) :
    (resolveSigPkC S K st pk).queries primW primWS = min K S.N_dh * 2 := by
  simp [resolveSigPkC, letV, bindV, findHonestC_queries_m5, Comp.queries, queries_letC]

@[local simp] private theorem checkBundleSpkHonIdealC_queries_m5 (S : Setup) (K : ℕ)
    {Γ₁ Γ₂ Δ : List PT} (st : Var Γ₁ authStateTy) (bu : Var Γ₂ preKeyBundleTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (checkBundleSpkHonIdealC S K st bu (Δ := Δ)).queries primW primWS = min K S.N_dh * 4 := by
  simp [checkBundleSpkHonIdealC, findHonestC_queries_m5, bindV, letV, caseOptV, anyMV,
    queries_letC, Comp.queries, queryPrim_prim_eq]
  omega

@[local simp] private theorem hkdfRoC_queries_m5 (K : ℕ) {Γ Δ : List PT}
    (st : Var Γ authStateTy) [Ext Γ Δ] (sec : Expr pqxdhOps Δ (B 192)) :
    (hkdfRoC K st sec).queries primW primWS = 0 := by
  simp [hkdfRoC, letV, caseOptV, bindV, Comp.queries, queries_letC, samplePrim_prim_eq]

@[local simp] private theorem rootRoC_queries_m5 (K : ℕ) {Γ Δ : List PT}
    (st : Var Γ authStateTy) [Ext Γ Δ] (rk dh : Expr pqxdhOps Δ (B 32)) :
    (rootRoC K st rk dh).queries primW primWS = 0 := by
  simp [rootRoC, letV, caseOptV, bindV, Comp.queries, queries_letC, samplePrim_prim_eq]

/-! ### Shared Base M5 Handlers (`m5InitPrin1KeyB`, `m5CorruptB`, `m5GenSpkB`, `m5GenOpkB`, `m5RegisterB`) -/

set_option hygiene false in
local macro "m5_base_cost_tac" d:ident : tactic => `(tactic| (
  unfold $d
  simp only [bool_ite_eq_cond]
  cases checkAuth <;>
    (dsimp only [cond, id]
     simp only [m5Base, m5Hyb, m5SetBase, m5Upd, m5Irc, m5Mkc,
       ahsBase, ahsUpd, ahsMk, ahsInitKemRecs, ahsRecvKemRecs, ahsIdealSessions,
       stUpd, stMk, peMk, peUpd, peSecIKA0, peIkAPk, peSecIKAsign, peIkSignPk, sbMk, buMk, oeMk,
       aNone, aInitPrin, aCorr, aBundle, aPk,
       asSecb, asHasWonAuth, asPrincipals, asSpkBundles, asOpkEntries, asSessions,
       asUsedSendSessions, asUsedRecvOPK, asUsedRecvNoOPK, asUsedKyberTriples,
       asSentOPKEvents, asSentNoOPKEvents, asRecvdOPKEvents, asRecvdNoOPKEvents,
       asRoCache, asRootRoCache, asAdvKeys,
       letV, bindV, caseOptV, eAny, eFind, eMap, natEq, nat2Eq, nat3Eq,
       cost_letC, cost_samplePrim, cost_queryPrim, cost_encEC, cost_encKEM, cost_u32OfNat,
       cost_bytesLen, PSamp.cost, _root_.SignalPqxdh.LegacyCosted.Ty.wd,
       v_cost, Comp.cost, Expr.cost, PNat.val_ofNat, bits_32]
     try simp (discharger := clear *- ; omega) only [Nat.max_eq_left]
     omega)))

set_option linter.unusedSimpArgs false in
theorem m5InitPrin1KeyB_cost_le (checkAuth : Bool) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (u : Var Γ₂ .nat) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (m5InitPrin1KeyB checkAuth K mst u (Δ := Δ)).cost ≤ 600 + K * 20 := by
  m5_base_cost_tac m5InitPrin1KeyB

set_option linter.unusedSimpArgs false in
theorem m5CorruptB_cost_le (checkAuth : Bool) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (u : Var Γ₂ .nat) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (m5CorruptB checkAuth K mst u (Δ := Δ)).cost ≤ 600 + K * 60 := by
  m5_base_cost_tac m5CorruptB

set_option linter.unusedSimpArgs false in
theorem m5GenSpkB_cost_le (checkAuth : Bool) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ (.prod .nat .nat)) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (m5GenSpkB checkAuth K mst x (Δ := Δ)).cost ≤ 12000 + K * 40 := by
  m5_base_cost_tac m5GenSpkB

set_option linter.unusedSimpArgs false in
theorem m5GenOpkB_cost_le (checkAuth : Bool) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ (.prod .nat (.prod .nat .nat))) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (m5GenOpkB checkAuth K mst x (Δ := Δ)).cost ≤ 600 + K * 40 := by
  m5_base_cost_tac m5GenOpkB

set_option linter.unusedSimpArgs false in
theorem m5RegisterB_cost_le (checkAuth : Bool) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (sk : Var Γ₂ (B 32)) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (m5RegisterB checkAuth mst sk (Δ := Δ)).cost ≤ 600 := by
  m5_base_cost_tac m5RegisterB

theorem m5InitPrin1KeyB_r64_eq (checkAuth : Bool) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (u : Var Γ₂ .nat) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (m5InitPrin1KeyB checkAuth K mst u (Δ := Δ)).queries (fun _ => 0) (sampR64W rfl) = 0 := by
  cases checkAuth <;>
    simp [m5InitPrin1KeyB, letV, bindV, queries_letC, Comp.queries, samplePrim_r64_eq,
      queryPrim_r64_eq, r64W]

theorem m5CorruptB_r64_eq (checkAuth : Bool) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (u : Var Γ₂ .nat) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (m5CorruptB checkAuth K mst u (Δ := Δ)).queries (fun _ => 0) (sampR64W rfl) = 0 := by
  cases checkAuth <;>
    simp [m5CorruptB, letV, caseOptV, queries_letC, Comp.queries]

theorem m5GenSpkB_r64_le (checkAuth : Bool) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ (.prod .nat .nat)) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (m5GenSpkB checkAuth K mst x (Δ := Δ)).queries (fun _ => 0) (sampR64W rfl) ≤ 3 := by
  cases checkAuth <;>
    (simp [m5GenSpkB, letV, bindV, caseOptV, queries_letC, Comp.queries, samplePrim_r64_eq,
      queryPrim_r64_eq, r64W]; try omega)

theorem m5GenOpkB_r64_eq (checkAuth : Bool) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ (.prod .nat (.prod .nat .nat))) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (m5GenOpkB checkAuth K mst x (Δ := Δ)).queries (fun _ => 0) (sampR64W rfl) = 0 := by
  cases checkAuth <;>
    simp [m5GenOpkB, letV, bindV, queries_letC, Comp.queries, samplePrim_r64_eq,
      queryPrim_r64_eq, r64W]

theorem m5RegisterB_r64_eq (checkAuth : Bool) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (sk : Var Γ₂ (B 32)) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (m5RegisterB checkAuth mst sk (Δ := Δ)).queries (fun _ => 0) (sampR64W rfl) = 0 := by
  cases checkAuth <;>
    simp [m5RegisterB, letV, bindV, queries_letC, Comp.queries, queryPrim_r64_eq]

theorem m5InitPrin1KeyB_prim_le (checkAuth : Bool) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (u : Var Γ₂ .nat) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (m5InitPrin1KeyB checkAuth K mst u (Δ := Δ)).queries primW primWS ≤ 1 := by
  cases checkAuth <;>
    simp [m5InitPrin1KeyB, letV, bindV, queries_letC, Comp.queries, samplePrim_prim_eq,
      queryPrim_prim_eq]

theorem m5CorruptB_prim_eq (checkAuth : Bool) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (u : Var Γ₂ .nat) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (m5CorruptB checkAuth K mst u (Δ := Δ)).queries primW primWS = 0 := by
  cases checkAuth <;>
    simp [m5CorruptB, letV, caseOptV, queries_letC, Comp.queries]

theorem m5GenSpkB_prim_le (checkAuth : Bool) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ (.prod .nat .nat)) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (m5GenSpkB checkAuth K mst x (Δ := Δ)).queries primW primWS ≤ 4 := by
  cases checkAuth <;>
    (simp [m5GenSpkB, letV, bindV, caseOptV, queries_letC, Comp.queries, samplePrim_prim_eq,
      queryPrim_prim_eq]; try omega)

theorem m5GenOpkB_prim_le (checkAuth : Bool) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ (.prod .nat (.prod .nat .nat))) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (m5GenOpkB checkAuth K mst x (Δ := Δ)).queries primW primWS ≤ 1 := by
  cases checkAuth <;>
    simp [m5GenOpkB, letV, bindV, queries_letC, Comp.queries, samplePrim_prim_eq,
      queryPrim_prim_eq]

theorem m5RegisterB_prim_le (checkAuth : Bool) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (sk : Var Γ₂ (B 32)) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (m5RegisterB checkAuth mst sk (Δ := Δ)).queries primW primWS ≤ 2 := by
  cases checkAuth <;>
    (simp [m5RegisterB, letV, bindV, queries_letC, Comp.queries, queryPrim_prim_eq]; try omega)

/-! ### Section 3: Shared M5 Expressions, Send Prepare & Finish Bounds -/

theorem bKeyEq_cost {Γ : List PT} (a b : Expr pqxdhOps Γ bKeyTy) :
    (bKeyEq a b).cost ≤ a.cost + b.cost + 200 := by
  simp only [bKeyEq, eLet, eCaseSum, sidEq_cost, cost_bytesBeq, v_cost, Expr.cost, PNat.val_ofNat]
  omega

theorem mkKeyEq_cost {Γ : List PT} (a b : Expr pqxdhOps Γ mkKeyTy) :
    (mkKeyEq a b).cost ≤ 2 * a.cost + 2 * b.cost + 300 := by
  have h := bKeyEq_cost (.fst a) (.fst b)
  simp only [mkKeyEq, cost_bytesBeq, Expr.cost, PNat.val_ofNat] at h ⊢
  omega

theorem isTargetB2RootKeyE_cost {Γ : List PT} (tk? : Expr pqxdhOps Γ (.opt bKeyTy))
    (rk : Expr pqxdhOps Γ (B 32)) :
    (isTargetB2RootKeyE tk? rk).cost ≤ tk?.cost + rk.cost + 90 := by
  simp only [isTargetB2RootKeyE, eLet, eCaseOpt, eCaseSum, cost_bytesBeq, v_cost, Expr.cost,
    PNat.val_ofNat]
  omega

theorem m5PersistPreparedSendE_cost {Γ : List PT}
    (mst : Expr pqxdhOps Γ authM5StateTy) (p : Expr pqxdhOps Γ preparedM5SendTy) :
    (m5PersistPreparedSendE mst p).cost ≤ mst.cost + p.cost + 400 := by
  simp only [m5PersistPreparedSendE, m5SetBase, m5Base, m5Hyb, m5Upd, m5Irc, m5Mkc,
    ahsBase, ahsUpd, ahsMk, ahsInitKemRecs, ahsRecvKemRecs, ahsIdealSessions,
    stUpd, stMk, pmsRoCache, pmsRootRoCache, pmsCaches,
    asSecb, asHasWonAuth, asPrincipals, asSpkBundles, asOpkEntries, asSessions,
    asUsedSendSessions, asUsedRecvOPK, asUsedRecvNoOPK, asUsedKyberTriples,
    asSentOPKEvents, asSentNoOPKEvents, asRecvdOPKEvents, asRecvdNoOPKEvents,
    asAdvKeys, eLet, v_cost, Expr.cost]
  omega

theorem finishAuthM5SendNoPE_cost {Γ : List PT}
    (p : Expr pqxdhOps Γ preparedM5SendTy)
    (mkSeed ck1_1 : Expr pqxdhOps Γ (B 32))
    (spqrSalt? : Expr pqxdhOps Γ (.opt (B 32)))
    (pqMsg : Expr pqxdhOps Γ (B authMaxWireLen))
    (mk : Expr pqxdhOps Γ msgKeysTy)
    (ad : Expr pqxdhOps Γ (B 8318))
    (aeadCt : Expr pqxdhOps Γ (B authMaxWireLen))
    (msgPlain : Expr pqxdhOps Γ (B authMaxMsgLen))
    (mst : Expr pqxdhOps Γ authM5StateTy) :
    (finishAuthM5SendNoPE p mkSeed ck1_1 spqrSalt? pqMsg mk ad aeadCt msgPlain mst).cost ≤
      p.cost + mst.cost + mkSeed.cost + ck1_1.cost + spqrSalt?.cost + pqMsg.cost +
      mk.cost + ad.cost + aeadCt.cost + msgPlain.cost + 9500 := by
  simp only [finishAuthM5SendNoPE, m5Hyb, m5Upd, m5Irc, m5Mkc,
    ahsBase, ahsUpd, ahsMk, ahsInitKemRecs, ahsRecvKemRecs, ahsIdealSessions,
    stUpd, stMk, pmsSid, pmsUEntry, pmsPeer?, pmsFlags, pmsIsFresh, pmsIsIdeal,
    pmsSpkHon, pmsOpkHon, pmsPqspkHon, pmsBundle, pmsM01, pmsKeys7,
    pmsEkASk, pmsEkAPk, pmsSs, pmsKemCt, pmsEphASk, pmsEphAPk, pmsDrKey, pmsRk1,
    pmsCk1_0, pmsRoCache, pmsRootRoCache, pmsCaches,
    peIkAPk, pkbIkB, pkbSpkId, pkbSpkB, pkbOpkB?, pkbPqspkId, pkbPqspkB,
    hdMk, pmMk, seMk, soMk, snoMk, ikrMk, iasMk, aSendFresh, aSendUnfresh,
    isSomeE, optFst, optSnd,
    asSecb, asHasWonAuth, asPrincipals, asSpkBundles, asOpkEntries, asSessions,
    asUsedSendSessions, asUsedRecvOPK, asUsedRecvNoOPK, asUsedKyberTriples,
    asSentOPKEvents, asSentNoOPKEvents, asRecvdOPKEvents, asRecvdNoOPKEvents,
    asAdvKeys, eLet, eCaseOpt, cost_bytesBeq, v_cost, Expr.cost, authMaxMsgLen_val]
  omega

private theorem cond_ite_none_cost_le {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ : List PT} {τ : PT} (b : Bool) (c : Expr pqxdhOps Γ .bool)
    (body : Comp pqxdhOps I Γ (.opt τ)) :
    ((if b then fun x => Comp.ite c (.ret .none) x else id) body).cost ≤ c.cost + body.cost + 3 := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, id_eq]; omega
  · simp only [↓reduceIte, Comp.cost, Expr.cost]; omega

private theorem cond_ite_none_size_le {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ : List PT} {τ : PT} (b : Bool) (c : Expr pqxdhOps Γ .bool)
    (body : Comp pqxdhOps I Γ (.opt τ)) :
    ((if b then fun x => Comp.ite c (.ret .none) x else id) body).size ≤ c.size + body.size + 4 ∧
    compLitSize ((if b then fun x => Comp.ite c (.ret .none) x else id) body) ≤
      exprLitSize c + compLitSize body := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, id_eq]; omega
  · simp only [↓reduceIte, Comp.size, Expr.size, compLitSize, exprLitSize]; omega

theorem prepareAuthM5SendKC_cost_le (checkAuth : Bool) (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List PT} (idealFreshAead : Expr pqxdhOps Δ .bool)
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (prepareAuthM5SendKC checkAuth S K_on K_ro opk idealFreshAead mst x).cost ≤
      idealFreshAead.cost + 35000 + K_on * 3600 + min K_on S.N_dh * 1900 + K_ro * 550 := by
  simp only [prepareAuthM5SendKC, letV, cost_letC]
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right
    (Nat.add_le_add_left (cond_ite_none_cost_le checkAuth _ _) _) _) _) _) ?_
  cases opk <;>
    (simp only [Bool.false_eq_true, ↓reduceIte, m5Base, m5Hyb, ahsBase, findHonestC,
      resolveSigPkC, checkBundleSpkHonIdealC,
      koskBundleOkC_cost, checkBundleProvenanceExactC_cost, hkdfRoC_cost, rootRoC_cost, buildSecretsE_cost, sidEq_cost,
      asSecb, asHasWonAuth, asPrincipals, asSpkBundles, asUsedSendSessions, asRoCache, asRootRoCache,
      peSecIKA0, peIkAPk, peIkSignPk, peCorrupted, sbSpkPk, pkbIkB, pkbSpkB, pkbSpkSig, pkbOpkB?, pkbPqspkB, pkbPqspkSig,
      isSomeE, letV, bindV, caseOptV, findMV, anyMV, eAny, eFind, eCaseOpt, natEq,
      cost_letC, cost_samplePrim, cost_queryPrim, cost_bytesLen, cost_bytesBeq,
      cost_boolOr, cost_encEC, cost_encKEM, PSamp.cost, _root_.SignalPqxdh.LegacyCosted.Ty.wd,
      v_cost, Comp.cost, Expr.cost, PNat.val_ofNat, authMaxMsgLen_val, bits_4096];
     simp (discharger := clear * -; omega) only [Nat.max_eq_right];
     omega)

theorem prepareAuthM5SendKC_r64_eq (checkAuth : Bool) (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List PT} (idealFreshAead : Expr pqxdhOps Δ .bool)
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (prepareAuthM5SendKC checkAuth S K_on K_ro opk idealFreshAead mst x).queries
      (fun _ => 0) (sampR64W rfl) = 0 := by
  cases checkAuth <;> cases opk <;>
    simp [prepareAuthM5SendKC, findHonestC, koskBundleOkC, isAdvRegC, isGameSpkC, isGameOpkC,
      resolveSigPkC, checkBundleProvenanceExactC, checkBundleSpkHonIdealC, hkdfRoC, rootRoC,
      letV, bindV, caseOptV, findMV, anyMV, queries_letC, Comp.queries,
      samplePrim_r64_eq, queryPrim_r64_eq, r64W]

theorem prepareAuthM5SendKC_prim_le (checkAuth : Bool) (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List PT} (idealFreshAead : Expr pqxdhOps Δ .bool)
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (prepareAuthM5SendKC checkAuth S K_on K_ro opk idealFreshAead mst x).queries primW primWS ≤
      min K_on S.N_dh * 20 + 13 := by
  simp only [prepareAuthM5SendKC, bool_ite_eq_cond]
  cases checkAuth <;> cases opk <;>
    (dsimp only [cond, id];
     simp only [findHonestC_queries_m5, koskBundleOkC_queries,
      resolveSigPkC_queries_m5, checkBundleProvenanceExactC_queries,
      checkBundleSpkHonIdealC_queries_m5, hkdfRoC_queries_m5, rootRoC_queries_m5,
      letV, bindV, caseOptV, queries_letC, Comp.queries, samplePrim_prim_eq, queryPrim_prim_eq];
     omega)

theorem finishNonIdealSendKC_cost_le {Γ₁ Γ₂ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (finishNonIdealSendKC p mst (Δ := Δ)).cost ≤ 68000 := by
  let spTy : PT := .prod (B 32) (.prod (.opt (B 32)) (B authMaxWireLen))
  have hPers := m5PersistPreparedSendE_cost (Γ := .opt spTy :: B 32 :: B 32 :: Δ) (v mst) (v p)
  have hFin := finishAuthM5SendNoPE_cost
    (Γ := B authMaxWireLen :: msgKeysTy :: B 8318 :: spTy :: .opt spTy :: B 32 :: B 32 :: Δ)
    (v p) (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.var (.succ (.succ (.succ (.succ (.succ .zero))))))
    (.fst (.snd (.var (.succ (.succ (.succ .zero))))))
    (.snd (.snd (.var (.succ (.succ (.succ .zero))))))
    (.var (.succ .zero)) (.var (.succ (.succ .zero))) (.var .zero) (pmsMsgPlain (v p)) (v mst)
  simp only [finishNonIdealSendKC, bindV, letV, caseOptV, firstMsgADE_cost, aNone,
    pmsCk1_0, pmsDrKey, pmsSpqrCoins, pmsUEntry, pmsBundle, pmsEphAPk, pmsMsgPlain,
    peIkAPk, pkbIkB, cost_letC, cost_queryPrim, _root_.SignalPqxdh.LegacyCosted.Ty.wd,
    v, Ext.wk, Comp.cost, Expr.cost, PNat.val_ofNat, authMaxMsgLen_val, authMaxWireLen_val]
    at hPers hFin ⊢
  omega

theorem finishNonIdealSendKC_r64_eq {Γ₁ Γ₂ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (finishNonIdealSendKC p mst (Δ := Δ)).queries (fun _ => 0) (sampR64W rfl) = 0 := by
  simp [finishNonIdealSendKC, bindV, letV, caseOptV, queries_letC, Comp.queries, queryPrim_r64_eq]

theorem finishNonIdealSendKC_prim_le {Γ₁ Γ₂ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (finishNonIdealSendKC p mst (Δ := Δ)).queries primW primWS ≤ 5 := by
  simp [finishNonIdealSendKC, bindV, letV, caseOptV, queries_letC, Comp.queries, queryPrim_prim_eq]

theorem finishUnifSendKC_cost_le {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy) (nonB2 : Var Γ₃ (.list (B 32)))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (finishUnifSendKC p mst nonB2 (Δ := Δ)).cost ≤ 95000 := by
  have hB8184 : bits 8184 = 13 := by decide
  have hB8 : bits 8 = 4 := by decide
  let spTy : PT := .prod (B 32) (.prod (.opt (B 32)) (B authMaxWireLen))
  let Γsp : List PT := spTy :: .opt spTy :: .prod (B 32) (B 32) :: .list (B 32) :: Δ
  let Γad : List PT := B 8318 :: Γsp
  let Γt : List PT := B 32 :: B 8184 :: msgKeysTy :: Γad
  have hPers := m5PersistPreparedSendE_cost
    (Γ := .opt spTy :: .prod (B 32) (B 32) :: .list (B 32) :: Δ) (v mst) (v p)
  have hCat : (catB (Γ := Γt) 8184 8
      (Expr.op (O := pqxdhOps) (Sum.inl (.take 8184))
        (.pair (.sub (bytesLen 8184 (.var (.succ .zero))) (.nat 8)) (.var (.succ .zero))))
      (takeKB 32 8 (.var .zero))).cost ≤ 18000 := by
    simp only [catB, takeKB, bytesLen, Expr.cost, pqxdhOps, _root_.ReductionDsl.Ops.sum,
      _root_.SignalPqxdh.LegacyCosted.pqBytesOps, Sum.elim_inl, PNat.val_ofNat, hB8184, hB8]
    omega
  have hFin1 := finishAuthM5SendNoPE_cost
    (Γ := B (8184 + 8) :: Γt)
    (v p) (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
    (.snd (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
    (.fst (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.snd (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.var (.succ (.succ (.succ .zero)))) (.var (.succ (.succ (.succ (.succ .zero)))))
    (.var .zero) (pmsMsgPlain (v p)) (v mst)
  have hFin2 := finishAuthM5SendNoPE_cost
    (Γ := B authMaxWireLen :: msgKeysTy :: Γad)
    (v p) (.fst (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.fst (.snd (.var (.succ (.succ (.succ .zero))))))
    (.snd (.snd (.var (.succ (.succ (.succ .zero))))))
    (.var (.succ .zero)) (.var (.succ (.succ .zero))) (.var .zero) (pmsMsgPlain (v p)) (v mst)
  simp only [finishUnifSendKC, bindV, letV, caseOptV, firstMsgADE_cost, aNone,
    pmsIsIdeal, pmsFlags, pmsDrKey, pmsCk1_0, pmsRkCk, pmsKeys7, pmsSpqrCoins, pmsUEntry,
    pmsBundle, pmsEphAPk, pmsMsgPlain, peIkAPk, pkbIkB,
    cost_letC, cost_samplePrim, cost_queryPrim, PSamp.cost,
    _root_.SignalPqxdh.LegacyCosted.Ty.wd, v, Ext.wk,
    Comp.cost, Expr.cost, PNat.val_ofNat, authMaxMsgLen_val, authMaxWireLen_val]
    at hPers hFin1 hFin2 ⊢
  omega

theorem finishUnifSendKC_r64_eq {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy) (nonB2 : Var Γ₃ (.list (B 32)))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (finishUnifSendKC p mst nonB2 (Δ := Δ)).queries (fun _ => 0) (sampR64W rfl) = 0 := by
  simp [finishUnifSendKC, bindV, letV, caseOptV, queries_letC, Comp.queries,
    samplePrim_r64_eq, queryPrim_r64_eq, r64W]

theorem finishUnifSendKC_prim_le {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy) (nonB2 : Var Γ₃ (.list (B 32)))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (finishUnifSendKC p mst nonB2 (Δ := Δ)).queries primW primWS ≤ 5 := by
  simp [finishUnifSendKC, bindV, letV, caseOptV, queries_letC, Comp.queries,
    samplePrim_prim_eq, queryPrim_prim_eq]

/-! ### Section 4: Shared M5 Recv Prepare, Finish, Cache, Schedule, and Finalize Bounds -/

theorem prepareAuthM5RecvKC_cost_le (checkAuth : Bool) (S : Setup) (K_on : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List PT} (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ recvQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (prepareAuthM5RecvKC checkAuth S K_on opk mst x (Δ := Δ)).cost ≤
      34000 + K_on * 260 + min K_on S.N_dh * 8100 := by
  simp only [prepareAuthM5RecvKC, letV, cost_letC]
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right
    (Nat.add_le_add_left (cond_ite_none_cost_le checkAuth _ _) _) _) _) _) ?_
  cases opk <;>
    (simp only [Bool.false_eq_true, ↓reduceIte, ahsBase, ahsUpd, ahsMk,
      ahsInitKemRecs, ahsRecvKemRecs, ahsIdealSessions,
      koskSenderOkC_cost, findHonestC, matchIdealAuthHandshakeC_cost,
      kyberCheckE_cost, buildSecretsE_cost, firstMsgADE_cost,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.optU32Eq_cost,
      peSecIKA0, peIkAPk, peCorrupted, sbSpkSk, sbSpkPk, sbPqspkSk, sbPqspkPk,
      oeOpkSk, oeOpkPk, oeConsumed, hdrIkAPk, hdrEkAPk, hdrSpkId, hdrOpkId?, hdrPqspkId, hdrKemCt,
      pkmHdr, pkmEphAPk, pkmPqRatchetMsg, iasEphAPk, rkrMk,
      asHasWonAuth, asPrincipals, asSpkBundles, asOpkEntries,
      asUsedRecvOPK, asUsedRecvNoOPK, asUsedKyberTriples,
      letV, bindV, caseOptV, findMV, eAny, eFind, eCaseOpt, natEq, nat2Eq, nat3Eq,
      cost_letC, cost_queryPrim, cost_bytesBeq, cost_bytesLen, cost_u32OfNat, cost_u32Beq,
      cost_boolOr, _root_.SignalPqxdh.LegacyCosted.Ty.wd, v_cost, Comp.cost, Expr.cost,
      PNat.val_ofNat, bits_32];
     simp (discharger := clear * -; omega) only [Nat.max_eq_right];
     omega)

theorem prepareAuthM5RecvKC_r64_eq (checkAuth : Bool) (S : Setup) (K_on : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List PT} (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ recvQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (prepareAuthM5RecvKC checkAuth S K_on opk mst x (Δ := Δ)).queries
      (fun _ => 0) (sampR64W rfl) = 0 := by
  cases checkAuth <;> cases opk <;>
    simp [prepareAuthM5RecvKC, koskSenderOkC, findHonestC, isAdvRegC, matchIdealAuthHandshakeC,
      letV, bindV, caseOptV, findMV, queries_letC, Comp.queries, queryPrim_r64_eq]

theorem prepareAuthM5RecvKC_prim_le (checkAuth : Bool) (S : Setup) (K_on : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List PT} (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ recvQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (prepareAuthM5RecvKC checkAuth S K_on opk mst x (Δ := Δ)).queries primW primWS ≤
      min K_on S.N_dh * 14 + 11 := by
  simp only [prepareAuthM5RecvKC, bool_ite_eq_cond]
  cases checkAuth <;> cases opk <;>
    (dsimp only [cond, id];
     simp only [koskSenderOkC_queries, findHonestC_queries_m5,
      matchIdealAuthHandshakeC_queries, letV, bindV, caseOptV, findMV,
      queries_letC, Comp.queries, queryPrim_prim_eq];
     omega)

theorem finishAuthM5RecvKC_cost_le (checkAuth : Bool) (S : Setup) (K_on : ℕ)
    {Γ₁ Δ : List PT} (tag : Var Γ₁ recvFinishTagTy)
    (schedRes : Expr pqxdhOps Δ m5RecvSchedResTy) [Ext Γ₁ Δ] :
    (finishAuthM5RecvKC checkAuth S K_on tag schedRes).cost ≤
      schedRes.cost + 800 + K_on * 50 + min K_on S.N_dh * 20100 := by
  simp only [finishAuthM5RecvKC, bool_ite_eq_cond]
  cases checkAuth <;>
    (dsimp only [cond, id];
     simp only [findHonestC, matchSentOPKC, matchSentNoOPKC,
      letV, bindV, caseOptV, caseSumV, findMV, consumeFirstMV, eMap, natEq, nat2Eq, nat3Eq,
      oeMk, oeUpd, roMk, rnoMk, stMk, stUpd, ahsMk, ahsUpd, aNone, aRecvHonest, aRecvUnfresh,
      peIkAPk, peCorrupted, sbSpkPk, sbPqspkPk, oeOpkSk, oeOpkPk, hdrIkAPk, hdrEkAPk, hdrKemCt, pkmHdr,
      soA0, soB0, soSb, soOb, soA1, soPk1, soCt, soM, soMatched, soMarkMatched,
      snoA0, snoB0, snoSb, snoA1, snoPk1, snoCt, snoM, snoMatched, snoMarkMatched,
      roBCorr, roA0, roB0, roSb, roOb, roA1, roPk1, roCt, roM,
      rnoBCorr, rnoA0, rnoB0, rnoSb, rnoA1, rnoPk1, rnoCt, rnoM,
      asSecb, asHasWonAuth, asPrincipals, asSpkBundles, asOpkEntries, asSessions,
      asUsedSendSessions, asUsedRecvOPK, asUsedRecvNoOPK, asUsedKyberTriples,
      asSentOPKEvents, asSentNoOPKEvents, asRecvdOPKEvents, asRecvdNoOPKEvents,
      asAdvKeys, ahsBase, ahsInitKemRecs, ahsRecvKemRecs, ahsIdealSessions,
      cost_letC, cost_queryPrim, cost_bytesBeq, cost_bytesBeqWM, cost_boolOr,
      _root_.SignalPqxdh.LegacyCosted.Ty.wd, v_cost, Comp.cost, Expr.cost, PNat.val_ofNat,
      authMaxWireLen_val, authMaxMsgLen_val];
     simp (discharger := clear *- ; omega) only [Nat.max_eq_left]; omega)

theorem finishAuthM5RecvKC_r64_eq (checkAuth : Bool) (S : Setup) (K_on : ℕ)
    {Γ₁ Δ : List PT} (tag : Var Γ₁ recvFinishTagTy)
    (schedRes : Expr pqxdhOps Δ m5RecvSchedResTy) [Ext Γ₁ Δ] :
    (finishAuthM5RecvKC checkAuth S K_on tag schedRes).queries (fun _ => 0) (sampR64W rfl) = 0 := by
  cases checkAuth <;>
    simp [finishAuthM5RecvKC, findHonestC, matchSentOPKC, matchSentNoOPKC,
      letV, bindV, caseOptV, caseSumV, findMV, consumeFirstMV,
      queries_letC, Comp.queries, queryPrim_r64_eq]

theorem finishAuthM5RecvKC_prim_le (checkAuth : Bool) (S : Setup) (K_on : ℕ)
    {Γ₁ Δ : List PT} (tag : Var Γ₁ recvFinishTagTy)
    (schedRes : Expr pqxdhOps Δ m5RecvSchedResTy) [Ext Γ₁ Δ] :
    (finishAuthM5RecvKC checkAuth S K_on tag schedRes).queries primW primWS ≤
      min K_on S.N_dh * 12 := by
  cases checkAuth <;>
    (simp [finishAuthM5RecvKC, findHonestC_queries_m5, matchSentOPKC, matchSentNoOPKC,
      letV, bindV, caseOptV, caseSumV, consumeFirstMV,
      queries_letC, Comp.queries, queryPrim_prim_eq];
     omega)

theorem evalIdealRootCacheKC_cost_le (K_on : ℕ) {Γ : List PT}
    (irc : Expr pqxdhOps Γ idealRootCacheTy) (sid : Expr pqxdhOps Γ sessionIdTy)
    (dh : Expr pqxdhOps Γ (B 32)) :
    (evalIdealRootCacheKC K_on irc sid dh).cost ≤ irc.cost + sid.cost + dh.cost + 160 + K_on * 150 := by
  simp only [evalIdealRootCacheKC, letV, bindV, caseOptV, eFind, sidEq_cost,
    cost_letC, cost_samplePrim, cost_bytesBeq, PSamp.cost, _root_.SignalPqxdh.LegacyCosted.Ty.wd, v_cost,
    Comp.cost, Expr.cost, PNat.val_ofNat]
  simp (discharger := clear *- ; omega) only [Nat.max_eq_left]
  omega

theorem evalIdealRootCacheKC_r64_eq (K_on : ℕ) {Γ : List PT}
    (irc : Expr pqxdhOps Γ idealRootCacheTy) (sid : Expr pqxdhOps Γ sessionIdTy)
    (dh : Expr pqxdhOps Γ (B 32)) :
    (evalIdealRootCacheKC K_on irc sid dh).queries (fun _ => 0) (sampR64W rfl) = 0 := by
  simp [evalIdealRootCacheKC, letV, bindV, caseOptV, queries_letC, Comp.queries,
    samplePrim_r64_eq, r64W]

theorem evalIdealRootCacheKC_prim_eq (K_on : ℕ) {Γ : List PT}
    (irc : Expr pqxdhOps Γ idealRootCacheTy) (sid : Expr pqxdhOps Γ sessionIdTy)
    (dh : Expr pqxdhOps Γ (B 32)) :
    (evalIdealRootCacheKC K_on irc sid dh).queries primW primWS = 0 := by
  simp [evalIdealRootCacheKC, letV, bindV, caseOptV, queries_letC, Comp.queries,
    samplePrim_prim_eq]

theorem evalMkSaltCacheKC_cost_le (K_on : ℕ) {Γ : List PT}
    (mkc : Expr pqxdhOps Γ m5MkSaltCacheTy) (sid : Expr pqxdhOps Γ sessionIdTy)
    (effSalt : Expr pqxdhOps Γ (B 32)) :
    (evalMkSaltCacheKC K_on mkc sid effSalt).cost ≤
      mkc.cost + sid.cost + effSalt.cost + 180 + K_on * 150 := by
  simp only [evalMkSaltCacheKC, letV, bindV, caseOptV, eFind, sidEq_cost,
    cost_letC, cost_samplePrim, cost_bytesBeq, PSamp.cost, _root_.SignalPqxdh.LegacyCosted.Ty.wd, v_cost,
    Comp.cost, Expr.cost, PNat.val_ofNat]
  simp (discharger := clear *- ; omega) only [Nat.max_eq_left]
  omega

theorem evalMkSaltCacheKC_r64_eq (K_on : ℕ) {Γ : List PT}
    (mkc : Expr pqxdhOps Γ m5MkSaltCacheTy) (sid : Expr pqxdhOps Γ sessionIdTy)
    (effSalt : Expr pqxdhOps Γ (B 32)) :
    (evalMkSaltCacheKC K_on mkc sid effSalt).queries (fun _ => 0) (sampR64W rfl) = 0 := by
  simp [evalMkSaltCacheKC, letV, bindV, caseOptV, queries_letC, Comp.queries,
    samplePrim_r64_eq, r64W]

theorem evalMkSaltCacheKC_prim_eq (K_on : ℕ) {Γ : List PT}
    (mkc : Expr pqxdhOps Γ m5MkSaltCacheTy) (sid : Expr pqxdhOps Γ sessionIdTy)
    (effSalt : Expr pqxdhOps Γ (B 32)) :
    (evalMkSaltCacheKC K_on mkc sid effSalt).queries primW primWS = 0 := by
  simp [evalMkSaltCacheKC, letV, bindV, caseOptV, queries_letC, Comp.queries,
    samplePrim_prim_eq]

theorem evalCorruptedTailKC_cost_le {Γ : List PT}
    (drKey : Expr pqxdhOps Γ drKeyTy) (rk1 ck1_0 : Expr pqxdhOps Γ (B 32))
    (ad : Expr pqxdhOps Γ (B 8318)) (pqMsg aeadCt : Expr pqxdhOps Γ (B authMaxWireLen)) :
    (evalCorruptedTailKC drKey rk1 ck1_0 ad pqMsg aeadCt).cost ≤
      drKey.cost + rk1.cost + ck1_0.cost + ad.cost + pqMsg.cost + aeadCt.cost + 50000 := by
  simp only [evalCorruptedTailKC, letV, bindV, caseOptV,
    cost_letC, cost_queryPrim, _root_.SignalPqxdh.LegacyCosted.Ty.wd, v_cost, Comp.cost, Expr.cost,
    PNat.val_ofNat, authMaxWireLen_val]
  omega

theorem evalCorruptedTailKC_r64_eq {Γ : List PT}
    (drKey : Expr pqxdhOps Γ drKeyTy) (rk1 ck1_0 : Expr pqxdhOps Γ (B 32))
    (ad : Expr pqxdhOps Γ (B 8318)) (pqMsg aeadCt : Expr pqxdhOps Γ (B authMaxWireLen)) :
    (evalCorruptedTailKC drKey rk1 ck1_0 ad pqMsg aeadCt).queries (fun _ => 0) (sampR64W rfl) = 0 := by
  simp [evalCorruptedTailKC, letV, bindV, caseOptV, queries_letC, Comp.queries, queryPrim_r64_eq]

theorem evalCorruptedTailKC_prim_le {Γ : List PT}
    (drKey : Expr pqxdhOps Γ drKeyTy) (rk1 ck1_0 : Expr pqxdhOps Γ (B 32))
    (ad : Expr pqxdhOps Γ (B 8318)) (pqMsg aeadCt : Expr pqxdhOps Γ (B authMaxWireLen)) :
    (evalCorruptedTailKC drKey rk1 ck1_0 ad pqMsg aeadCt).queries primW primWS ≤ 5 := by
  simp [evalCorruptedTailKC, letV, bindV, caseOptV, queries_letC, Comp.queries, queryPrim_prim_eq]

theorem finishRecvG3_7TailKC_cost_le {Γ : List PT}
    (drKey : Expr pqxdhOps Γ drKeyTy) (rk1 mkSeed ck1_1 : Expr pqxdhOps Γ (B 32))
    (ad : Expr pqxdhOps Γ (B 8318)) (pqMsg aeadCt : Expr pqxdhOps Γ (B authMaxWireLen))
    (roC : Expr pqxdhOps Γ _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.roCacheLegTy)
    (rootC : Expr pqxdhOps Γ _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.rootRoCacheLegTy)
    (irc : Expr pqxdhOps Γ idealRootCacheTy) (mkc : Expr pqxdhOps Γ m5MkSaltCacheTy) :
    (finishRecvG3_7TailKC drKey rk1 mkSeed ck1_1 ad pqMsg aeadCt roC rootC irc mkc).cost ≤
      drKey.cost + rk1.cost + mkSeed.cost + ck1_1.cost + ad.cost + pqMsg.cost + aeadCt.cost +
      roC.cost + rootC.cost + irc.cost + mkc.cost + 50000 := by
  simp only [finishRecvG3_7TailKC, letV, bindV, caseOptV,
    cost_letC, cost_queryPrim, _root_.SignalPqxdh.LegacyCosted.Ty.wd, v_cost, Comp.cost, Expr.cost,
    PNat.val_ofNat, authMaxWireLen_val]
  omega

theorem finishRecvG3_7TailKC_r64_eq {Γ : List PT}
    (drKey : Expr pqxdhOps Γ drKeyTy) (rk1 mkSeed ck1_1 : Expr pqxdhOps Γ (B 32))
    (ad : Expr pqxdhOps Γ (B 8318)) (pqMsg aeadCt : Expr pqxdhOps Γ (B authMaxWireLen))
    (roC : Expr pqxdhOps Γ _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.roCacheLegTy)
    (rootC : Expr pqxdhOps Γ _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.rootRoCacheLegTy)
    (irc : Expr pqxdhOps Γ idealRootCacheTy) (mkc : Expr pqxdhOps Γ m5MkSaltCacheTy) :
    (finishRecvG3_7TailKC drKey rk1 mkSeed ck1_1 ad pqMsg aeadCt roC rootC irc mkc).queries
      (fun _ => 0) (sampR64W rfl) = 0 := by
  simp [finishRecvG3_7TailKC, letV, bindV, caseOptV, queries_letC, Comp.queries, queryPrim_r64_eq]

theorem finishRecvG3_7TailKC_prim_le {Γ : List PT}
    (drKey : Expr pqxdhOps Γ drKeyTy) (rk1 mkSeed ck1_1 : Expr pqxdhOps Γ (B 32))
    (ad : Expr pqxdhOps Γ (B 8318)) (pqMsg aeadCt : Expr pqxdhOps Γ (B authMaxWireLen))
    (roC : Expr pqxdhOps Γ _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.roCacheLegTy)
    (rootC : Expr pqxdhOps Γ _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.rootRoCacheLegTy)
    (irc : Expr pqxdhOps Γ idealRootCacheTy) (mkc : Expr pqxdhOps Γ m5MkSaltCacheTy) :
    (finishRecvG3_7TailKC drKey rk1 mkSeed ck1_1 ad pqMsg aeadCt roC rootC irc mkc).queries
      primW primWS ≤ 3 := by
  simp [finishRecvG3_7TailKC, letV, bindV, caseOptV, queries_letC, Comp.queries, queryPrim_prim_eq]

theorem evalRecvScheduleG3_7KC_cost_le (K_on K_ro : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (p : Var Γ₂ preparedM5RecvTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (evalRecvScheduleG3_7KC K_on K_ro mst p (Δ := Δ)).cost ≤
      52000 + K_on * 160 + K_ro * 550 := by
  simp only [evalRecvScheduleG3_7KC, finishRecvG3_7TailKC, evalIdealRootCacheKC,
    letV, bindV, caseOptV, eFind, sidEq_cost, cost_letC, Comp.cost,
    hkdfRoC_cost, rootRoC_cost, cost_samplePrim, cost_queryPrim, cost_bytesBeq,
    PSamp.cost, _root_.SignalPqxdh.LegacyCosted.Ty.wd,
    ahsBase, pmrHstDec, pmrMatched?, pmrSecrets, pmrDhR, pmrAd, pmrMsg, pmrSameEph,
    pkmPqRatchetMsg, pkmAeadCt, iasSid, iasDrKey, iasRk1, iasMkSeed, iasCk1_1,
    asRoCache, asRootRoCache, m5Irc, m5Mkc, v_cost, Expr.cost,
    PNat.val_ofNat, authMaxWireLen_val]
  simp (discharger := clear *- ; omega) only [Nat.max_eq_left]
  omega

theorem evalRecvScheduleG3_7KC_r64_eq (K_on K_ro : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (p : Var Γ₂ preparedM5RecvTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (evalRecvScheduleG3_7KC K_on K_ro mst p (Δ := Δ)).queries (fun _ => 0) (sampR64W rfl) = 0 := by
  simp [evalRecvScheduleG3_7KC, hkdfRoC, rootRoC, evalIdealRootCacheKC, finishRecvG3_7TailKC,
    letV, bindV, caseOptV, queries_letC, Comp.queries, samplePrim_r64_eq, queryPrim_r64_eq, r64W]

theorem evalRecvScheduleG3_7KC_prim_le (K_on K_ro : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (p : Var Γ₂ preparedM5RecvTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (evalRecvScheduleG3_7KC K_on K_ro mst p (Δ := Δ)).queries primW primWS ≤ 5 := by
  simp only [evalRecvScheduleG3_7KC, finishRecvG3_7TailKC, letV, bindV, caseOptV,
    queries_letC, Comp.queries, hkdfRoC_queries_m5, rootRoC_queries_m5,
    evalIdealRootCacheKC_prim_eq, queryPrim_prim_eq]
  omega

theorem finalizeAuthM5HybKC_cost_le (checkAuth : Bool) (S : Setup) (K_on : ℕ) {Γ : List PT} :
    (finalizeAuthM5HybKC checkAuth S K_on (Γ := Γ)).cost ≤
      120 + min K_on S.N_dh * 420 + min K_on S.N_dh ^ 2 * 1088 + K_on * 100 + K_on ^ 2 * 9511 := by
  have hBody : (finalizeAuthM5BodyKC checkAuth S K_on (Γ := Γ)).cost ≤
      70 + min K_on S.N_dh * 48 + (4 * min K_on S.N_dh) ^ 2 * 68 + K_on * 100 + K_on ^ 2 * 9511 := by
    simp only [finalizeAuthM5BodyKC, bool_ite_eq_cond]
    cases checkAuth <;>
      (dsimp only [cond];
       simp only [hasDuplicateBytesDsl_cost, hasBadSigAuthDsl_cost,
        hasKemPkCollisionAuthDsl_cost, hasBadKemShCrRecordsDsl_cost, notAllChallengedCleanDsl_cost,
        asHasWonAuth, cost_boolOr, cost_boolBeq, cost_samplePrim, PSamp.cost,
        _root_.SignalPqxdh.LegacyCosted.Ty.wd, Comp.cost, Expr.cost, PNat.val_ofNat]; omega)
  simp only [finalizeAuthM5HybKC, allHonestEcPksAuthDslK, ahsBase, asPrincipals,
    asSpkBundles, asOpkEntries, asSessions, peIkAPk, sbSpkPk, oeOpkPk,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.aseEkASk,
    cost_queryPrim, _root_.SignalPqxdh.LegacyCosted.Ty.wd, Comp.cost, Expr.cost, PNat.val_ofNat]
  have hSq : (4 * min K_on S.N_dh) ^ 2 * 68 = min K_on S.N_dh ^ 2 * 1088 := by ring
  omega

theorem finalizeAuthM5ClosedKC_cost_le (checkAuth : Bool) (S : Setup) (K_on : ℕ) :
    (finalizeAuthM5ClosedKC checkAuth S K_on).cost ≤
      150 + min K_on S.N_dh * 420 + min K_on S.N_dh ^ 2 * 1088 + K_on * 100 + K_on ^ 2 * 9511 := by
  have h := finalizeAuthM5HybKC_cost_le checkAuth S K_on (Γ := [.prod authM5StateTy (.prod .bool .bool)])
  simp only [finalizeAuthM5ClosedKC, m5Hyb, Comp.cost, Expr.cost]
  omega

theorem finalizeAuthM5ClosedKC_r64_eq (checkAuth : Bool) (S : Setup) (K_on : ℕ) :
    (finalizeAuthM5ClosedKC checkAuth S K_on).queries (fun _ => 0) (sampR64W rfl) = 0 := by
  cases checkAuth <;>
    simp [finalizeAuthM5ClosedKC, finalizeAuthM5HybKC, finalizeAuthM5BodyKC,
      allHonestEcPksAuthDslK, Comp.queries, samplePrim_r64_eq, queryPrim_r64_eq, r64W]

theorem finalizeAuthM5ClosedKC_prim_le (checkAuth : Bool) (S : Setup) (K_on : ℕ) :
    (finalizeAuthM5ClosedKC checkAuth S K_on).queries primW primWS ≤ min K_on S.N_dh * 5 := by
  cases checkAuth <;>
    (simp [finalizeAuthM5ClosedKC, finalizeAuthM5HybKC, finalizeAuthM5BodyKC,
      allHonestEcPksAuthDslK, Comp.queries, samplePrim_prim_eq, queryPrim_prim_eq];
     omega)

/-! ### Section 5: Syntax-Tree Size and Literal-Size Bounds for `pqxdhOps` Blocks -/

set_option hygiene false in
local macro "m5_base_size_tac" d:ident : tactic => `(tactic| (
  unfold $d
  cases checkAuth <;>
    (simp [m5Base, m5Hyb, m5SetBase, m5Upd, m5Irc, m5Mkc,
      ahsBase, ahsUpd, ahsMk, ahsInitKemRecs, ahsRecvKemRecs, ahsIdealSessions,
      stUpd, stMk, peMk, peUpd, peSecIKA0, peIkAPk, peSecIKAsign, peIkSignPk, sbMk, buMk, oeMk,
      aNone, aInitPrin, aCorr, aBundle, aPk,
      asSecb, asHasWonAuth, asPrincipals, asSpkBundles, asOpkEntries, asSessions,
      asUsedSendSessions, asUsedRecvOPK, asUsedRecvNoOPK, asUsedKyberTriples,
      asSentOPKEvents, asSentNoOPKEvents, asRecvdOPKEvents, asRecvdNoOPKEvents,
      asRoCache, asRootRoCache, asAdvKeys,
      letV, bindV, caseOptV, eAny, eFind, eMap, nat3Eq, nat2Eq, natEq, encEC, encKEM,
      bytesCons, u32OfNat, bytesLen, samplePrim, queryPrim,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      Comp.size, Expr.size, compLitSize, exprLitSize, pqOpLitSize, v]
     try omega)))

theorem m5InitPrin1KeyB_size_le (checkAuth : Bool) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (u : Var Γ₂ .nat) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (m5InitPrin1KeyB checkAuth K mst u (Δ := Δ)).size ≤ 300 + bits K ∧
    compLitSize (m5InitPrin1KeyB checkAuth K mst u (Δ := Δ)) ≤ 10 := by
  m5_base_size_tac m5InitPrin1KeyB

theorem m5CorruptB_size_le (checkAuth : Bool) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (u : Var Γ₂ .nat) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (m5CorruptB checkAuth K mst u (Δ := Δ)).size ≤ 350 + 2 * bits K ∧
    compLitSize (m5CorruptB checkAuth K mst u (Δ := Δ)) ≤ 10 := by
  m5_base_size_tac m5CorruptB

theorem m5GenSpkB_size_le (checkAuth : Bool) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ (.prod .nat .nat)) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (m5GenSpkB checkAuth K mst x (Δ := Δ)).size ≤ 450 + 2 * bits K ∧
    compLitSize (m5GenSpkB checkAuth K mst x (Δ := Δ)) ≤ 20 := by
  m5_base_size_tac m5GenSpkB

theorem m5GenOpkB_size_le (checkAuth : Bool) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ (.prod .nat (.prod .nat .nat))) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (m5GenOpkB checkAuth K mst x (Δ := Δ)).size ≤ 350 + bits K ∧
    compLitSize (m5GenOpkB checkAuth K mst x (Δ := Δ)) ≤ 10 := by
  m5_base_size_tac m5GenOpkB

theorem m5RegisterB_size_le (checkAuth : Bool) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (sk : Var Γ₂ (B 32)) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (m5RegisterB checkAuth mst sk (Δ := Δ)).size ≤ 300 ∧
    compLitSize (m5RegisterB checkAuth mst sk (Δ := Δ)) ≤ 10 := by
  m5_base_size_tac m5RegisterB

theorem bKeyEq_size_le {Γ : List PT} (a b : Expr pqxdhOps Γ bKeyTy) :
    (bKeyEq a b).size ≤ a.size + b.size + 160 ∧
    exprLitSize (bKeyEq a b) = exprLitSize a + exprLitSize b := by
  simp [bKeyEq, eLet, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet2,
    eCaseSum, sidEq, nat2Eq, nat3Eq, natEq, bytesBeq,
    Expr.size, exprLitSize, pqOpLitSize, v]

theorem mkKeyEq_size_le {Γ : List PT} (a b : Expr pqxdhOps Γ mkKeyTy) :
    (mkKeyEq a b).size ≤ 2 * a.size + 2 * b.size + 200 ∧
    exprLitSize (mkKeyEq a b) = 2 * exprLitSize a + 2 * exprLitSize b := by
  have h := bKeyEq_size_le (.fst a) (.fst b)
  simp [mkKeyEq, bytesBeq, Expr.size, exprLitSize, pqOpLitSize] at h ⊢; omega

theorem isTargetB2RootKeyE_size_le {Γ : List PT} (tk? : Expr pqxdhOps Γ (.opt bKeyTy))
    (rk : Expr pqxdhOps Γ (B 32)) :
    (isTargetB2RootKeyE tk? rk).size ≤ tk?.size + rk.size + 30 ∧
    exprLitSize (isTargetB2RootKeyE tk? rk) = exprLitSize tk? + exprLitSize rk := by
  simp [isTargetB2RootKeyE, eLet, eCaseOpt, eCaseSum, bytesBeq,
    Expr.size, exprLitSize, pqOpLitSize, v]

theorem m5PersistPreparedSendE_size_le {Γ : List PT}
    (mst : Expr pqxdhOps Γ authM5StateTy) (p : Expr pqxdhOps Γ preparedM5SendTy) :
    (m5PersistPreparedSendE mst p).size ≤ mst.size + p.size + 320 ∧
    exprLitSize (m5PersistPreparedSendE mst p) = exprLitSize mst + exprLitSize p := by
  simp [m5PersistPreparedSendE, m5SetBase, m5Base, m5Hyb, m5Upd, m5Irc, m5Mkc,
    ahsBase, ahsUpd, ahsMk, ahsInitKemRecs, ahsRecvKemRecs, ahsIdealSessions,
    stUpd, stMk, pmsRoCache, pmsRootRoCache, pmsCaches,
    asSecb, asHasWonAuth, asPrincipals, asSpkBundles, asOpkEntries, asSessions,
    asUsedSendSessions, asUsedRecvOPK, asUsedRecvNoOPK, asUsedKyberTriples,
    asSentOPKEvents, asSentNoOPKEvents, asRecvdOPKEvents, asRecvdNoOPKEvents,
    asAdvKeys, eLet, Expr.size, exprLitSize, v]

theorem finishAuthM5SendNoPE_size_le {Γ : List PT}
    (p : Expr pqxdhOps Γ preparedM5SendTy)
    (mkSeed ck1_1 : Expr pqxdhOps Γ (B 32))
    (spqrSalt? : Expr pqxdhOps Γ (.opt (B 32)))
    (pqMsg : Expr pqxdhOps Γ (B authMaxWireLen))
    (mk : Expr pqxdhOps Γ msgKeysTy)
    (ad : Expr pqxdhOps Γ (B 8318))
    (aeadCt : Expr pqxdhOps Γ (B authMaxWireLen))
    (msgPlain : Expr pqxdhOps Γ (B authMaxMsgLen))
    (mst : Expr pqxdhOps Γ authM5StateTy) :
    (finishAuthM5SendNoPE p mkSeed ck1_1 spqrSalt? pqMsg mk ad aeadCt msgPlain mst).size ≤
      p.size + mst.size + mkSeed.size + ck1_1.size + spqrSalt?.size + pqMsg.size +
      mk.size + ad.size + aeadCt.size + msgPlain.size + 950 ∧
    exprLitSize (finishAuthM5SendNoPE p mkSeed ck1_1 spqrSalt? pqMsg mk ad aeadCt msgPlain mst) =
      exprLitSize p + exprLitSize mst + exprLitSize mkSeed + exprLitSize ck1_1 +
      exprLitSize spqrSalt? + exprLitSize pqMsg + exprLitSize mk + exprLitSize ad +
      exprLitSize aeadCt + exprLitSize msgPlain := by
  simp [finishAuthM5SendNoPE, m5Hyb, m5Upd, m5Irc, m5Mkc,
    ahsBase, ahsUpd, ahsMk, ahsInitKemRecs, ahsRecvKemRecs, ahsIdealSessions,
    stUpd, stMk, pmsSid, pmsUEntry, pmsPeer?, pmsFlags, pmsIsFresh, pmsIsIdeal,
    pmsSpkHon, pmsOpkHon, pmsPqspkHon, pmsBundle, pmsM01, pmsKeys7,
    pmsEkASk, pmsEkAPk, pmsSs, pmsKemCt, pmsEphASk, pmsEphAPk, pmsDrKey, pmsRk1,
    pmsCk1_0, pmsRoCache, pmsRootRoCache, pmsCaches,
    peIkAPk, pkbIkB, pkbSpkId, pkbSpkB, pkbOpkB?, pkbPqspkId, pkbPqspkB,
    hdMk, pmMk, seMk, soMk, snoMk, ikrMk, iasMk, aSendFresh, aSendUnfresh,
    isSomeE, optFst, optSnd, bytesBeq,
    asSecb, asHasWonAuth, asPrincipals, asSpkBundles, asOpkEntries, asSessions,
    asUsedSendSessions, asUsedRecvOPK, asUsedRecvNoOPK, asUsedKyberTriples,
    asSentOPKEvents, asSentNoOPKEvents, asRecvdOPKEvents, asRecvdNoOPKEvents,
    asAdvKeys, eLet, eCaseOpt, Expr.size, exprLitSize, pqOpLitSize,
    v]
  omega

theorem prepareAuthM5SendKC_size_le (checkAuth : Bool) (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List PT} (idealFreshAead : Expr pqxdhOps Δ .bool)
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (prepareAuthM5SendKC checkAuth S K_on K_ro opk idealFreshAead mst x).size ≤
      idealFreshAead.size + 1350 + 8 * bits K_on + 12 * bits (min K_on S.N_dh) + 2 * bits K_ro ∧
    compLitSize (prepareAuthM5SendKC checkAuth S K_on K_ro opk idealFreshAead mst x) ≤
      exprLitSize idealFreshAead + 100 := by
  simp only [prepareAuthM5SendKC, letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    Comp.size, compLitSize]
  constructor
  · refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right
      (Nat.add_le_add_left (cond_ite_none_size_le checkAuth _ _).1 _) _) _) _) ?_
    cases opk <;>
      (simp only [Bool.false_eq_true, ↓reduceIte, m5Base, m5Hyb, ahsBase,
        findHonestC, koskBundleOkC, isAdvRegC, isGameSpkC, isGameOpkC, resolveSigPkC,
        checkBundleProvenanceExactC, checkBundleSpkHonIdealC, hkdfRoC, rootRoC,
        buildSecretsE, sidEq, nat3Eq, nat2Eq, natEq, bytes2Eq, bytesBeq, bytesLen, boolOr,
        isSomeE, encEC, encKEM, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesCons,
        catB, litB, peIkSignPk,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet2,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.widenB,
        asSecb, asHasWonAuth, asPrincipals, asSpkBundles, asOpkEntries, asUsedSendSessions,
        asRoCache, asRootRoCache, asAdvKeys,
        peSecIKA0, peIkAPk, peCorrupted, sbSpkPk, sbPqspkPk, oeOpkPk,
        pkbIkB, pkbSpkB, pkbSpkSig, pkbOpkB?, pkbPqspkB, pkbPqspkSig,
        letV, bindV, caseOptV, findMV, anyMV, eAny, eFind, eCaseOpt, eCaseSum, eLet,
        samplePrim, queryPrim,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
        Comp.size, Expr.size, m5_pqxdhOps_opSize_inl, v, Ext.wk];
       omega)
  · refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left
      (cond_ite_none_size_le checkAuth _ _).2 _) _) ?_
    cases opk <;>
      (simp only [Bool.false_eq_true, ↓reduceIte, m5Base, m5Hyb, ahsBase,
        findHonestC, koskBundleOkC, isAdvRegC, isGameSpkC, isGameOpkC, resolveSigPkC,
        checkBundleProvenanceExactC, checkBundleSpkHonIdealC, hkdfRoC, rootRoC,
        buildSecretsE, sidEq, nat3Eq, nat2Eq, natEq, bytes2Eq, bytesBeq, bytesLen, boolOr,
        isSomeE, encEC, encKEM, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesCons,
        catB, litB, peIkSignPk,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet2,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.widenB,
        asSecb, asHasWonAuth, asPrincipals, asSpkBundles, asOpkEntries, asUsedSendSessions,
        asRoCache, asRootRoCache, asAdvKeys,
        peSecIKA0, peIkAPk, peCorrupted, sbSpkPk, sbPqspkPk, oeOpkPk,
        pkbIkB, pkbSpkB, pkbSpkSig, pkbOpkB?, pkbPqspkB, pkbPqspkSig,
        letV, bindV, caseOptV, findMV, anyMV, eAny, eFind, eCaseOpt, eCaseSum, eLet,
        samplePrim, queryPrim,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
        compLitSize, exprLitSize, pqOpLitSize,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.F_X25519_length,
        Nat.zero_add, Nat.add_zero, v, Ext.wk];
       omega)

theorem finishNonIdealSendKC_size_le {Γ₁ Γ₂ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (finishNonIdealSendKC p mst (Δ := Δ)).size ≤ 1600 ∧
    compLitSize (finishNonIdealSendKC p mst (Δ := Δ)) ≤ 50 := by
  let spTy : PT := .prod (B 32) (.prod (.opt (B 32)) (B authMaxWireLen))
  have hP := m5PersistPreparedSendE_size_le (Γ := .opt spTy :: B 32 :: B 32 :: Δ) (v mst) (v p)
  have hF := finishAuthM5SendNoPE_size_le
    (Γ := B authMaxWireLen :: msgKeysTy :: B 8318 :: spTy :: .opt spTy :: B 32 :: B 32 :: Δ)
    (v p) (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.var (.succ (.succ (.succ (.succ (.succ .zero))))))
    (.fst (.snd (.var (.succ (.succ (.succ .zero))))))
    (.snd (.snd (.var (.succ (.succ (.succ .zero))))))
    (.var (.succ .zero)) (.var (.succ (.succ .zero))) (.var .zero) (pmsMsgPlain (v p)) (v mst)
  simp only [finishNonIdealSendKC, bindV, letV, caseOptV, firstMsgADE, encEC, natEq, bits_0,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesCons,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesVarint, bytesLen, catB, litB, aNone,
    pmsCk1_0, pmsDrKey, pmsSpqrCoins, pmsUEntry, pmsBundle, pmsEphAPk, pmsMsgPlain,
    peIkAPk, pkbIkB, queryPrim,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    Comp.size, Expr.size, compLitSize, exprLitSize, pqOpLitSize,
    m5_pqxdhOps_opSize_inl, List.length_cons, List.length_nil, v, Ext.wk] at hP hF ⊢
  omega

theorem finishUnifSendKC_size_le {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy) (nonB2 : Var Γ₃ (.list (B 32)))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (finishUnifSendKC p mst nonB2 (Δ := Δ)).size ≤ 2700 ∧
    compLitSize (finishUnifSendKC p mst nonB2 (Δ := Δ)) ≤ 60 := by
  have hB8 : bits 8 = 4 := by decide
  let spTy : PT := .prod (B 32) (.prod (.opt (B 32)) (B authMaxWireLen))
  let Γsp : List PT := spTy :: .opt spTy :: .prod (B 32) (B 32) :: .list (B 32) :: Δ
  let Γad : List PT := B 8318 :: Γsp
  have hP := m5PersistPreparedSendE_size_le
    (Γ := .opt spTy :: .prod (B 32) (B 32) :: .list (B 32) :: Δ) (v mst) (v p)
  have hF1 := finishAuthM5SendNoPE_size_le
    (Γ := B (8184 + 8) :: B 32 :: B 8184 :: msgKeysTy :: Γad)
    (v p) (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
    (.snd (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
    (.fst (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.snd (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.var (.succ (.succ (.succ .zero)))) (.var (.succ (.succ (.succ (.succ .zero)))))
    (.var .zero) (pmsMsgPlain (v p)) (v mst)
  have hF2 := finishAuthM5SendNoPE_size_le
    (Γ := B authMaxWireLen :: msgKeysTy :: Γad)
    (v p) (.fst (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.fst (.snd (.var (.succ (.succ (.succ .zero))))))
    (.snd (.snd (.var (.succ (.succ (.succ .zero))))))
    (.var (.succ .zero)) (.var (.succ (.succ .zero))) (.var .zero) (pmsMsgPlain (v p)) (v mst)
  simp only [finishUnifSendKC, bindV, letV, caseOptV, firstMsgADE, encEC, natEq, bits_0, hB8,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesCons,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesVarint, catB, takeKB, litB, bytesLen, aNone,
    pmsIsIdeal, pmsFlags, pmsDrKey, pmsCk1_0, pmsRkCk, pmsKeys7, pmsSpqrCoins, pmsUEntry,
    pmsBundle, pmsEphAPk, pmsMsgPlain, peIkAPk, pkbIkB, samplePrim, queryPrim,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    Comp.size, Expr.size, compLitSize, exprLitSize, pqOpLitSize,
    m5_pqxdhOps_opSize_inl, List.length_cons, List.length_nil, v, Ext.wk] at hP hF1 hF2 ⊢
  omega

theorem prepareAuthM5RecvKC_size_le (checkAuth : Bool) (S : Setup) (K_on : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List PT} (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ recvQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (prepareAuthM5RecvKC checkAuth S K_on opk mst x (Δ := Δ)).size ≤
      1400 + 8 * bits K_on + 4 * bits (min K_on S.N_dh) ∧
    compLitSize (prepareAuthM5RecvKC checkAuth S K_on opk mst x (Δ := Δ)) ≤ 100 := by
  simp only [prepareAuthM5RecvKC, letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    Comp.size, compLitSize]
  constructor
  · refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right
      (Nat.add_le_add_left (cond_ite_none_size_le checkAuth _ _).1 _) _) _) _) ?_
    cases opk <;>
      (simp only [Bool.false_eq_true, ↓reduceIte, ahsBase, ahsUpd, ahsMk,
        ahsInitKemRecs, ahsRecvKemRecs, ahsIdealSessions,
        koskSenderOkC, findHonestC, isAdvRegC, matchIdealAuthHandshakeC,
        kyberCheckE, kyberEq, buildSecretsE, firstMsgADE, encEC,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesCons,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesVarint, optU32Eq, catB, litB,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.widenB,
        peSecIKA0, peIkAPk, peCorrupted, sbSpkSk, sbSpkPk, sbPqspkSk, sbPqspkPk,
        oeOpkSk, oeOpkPk, oeConsumed, hdrIkAPk, hdrEkAPk, hdrSpkId, hdrOpkId?, hdrPqspkId, hdrKemCt,
        pkmHdr, pkmEphAPk, pkmPqRatchetMsg, rkrMk, isSomeE,
        iasIkAPk, iasPeerIkPk, iasPeerSpkPk, iasPeerOpkPk?, iasEkAPk, iasPeerPqspkPk, iasKemCt,
        iasEphAPk,
        asHasWonAuth, asPrincipals, asSpkBundles, asOpkEntries,
        asUsedRecvOPK, asUsedRecvNoOPK, asUsedKyberTriples, asAdvKeys,
        letV, bindV, caseOptV, findMV, eAny, eFind, eCaseOpt, eLet,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet2,
        natEq, nat2Eq, nat3Eq, u32OfNat, u32Beq, bytesBeq, bytesLen, boolOr, queryPrim,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
        Comp.size, Expr.size, m5_pqxdhOps_opSize_inl, m5_pqxdhOps_opSize_inr, bits_0, bits_32,
        v, Ext.wk];
       omega)
  · refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left
      (cond_ite_none_size_le checkAuth _ _).2 _) _) ?_
    cases opk <;>
      (simp only [Bool.false_eq_true, ↓reduceIte, ahsBase, ahsUpd, ahsMk,
        ahsInitKemRecs, ahsRecvKemRecs, ahsIdealSessions,
        koskSenderOkC, findHonestC, isAdvRegC, matchIdealAuthHandshakeC,
        kyberCheckE, kyberEq, buildSecretsE, firstMsgADE, encEC,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesCons,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesVarint, optU32Eq, catB, litB,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.widenB,
        peSecIKA0, peIkAPk, peCorrupted, sbSpkSk, sbSpkPk, sbPqspkSk, sbPqspkPk,
        oeOpkSk, oeOpkPk, oeConsumed, hdrIkAPk, hdrEkAPk, hdrSpkId, hdrOpkId?, hdrPqspkId, hdrKemCt,
        pkmHdr, pkmEphAPk, pkmPqRatchetMsg, rkrMk, isSomeE,
        iasIkAPk, iasPeerIkPk, iasPeerSpkPk, iasPeerOpkPk?, iasEkAPk, iasPeerPqspkPk, iasKemCt,
        iasEphAPk,
        asHasWonAuth, asPrincipals, asSpkBundles, asOpkEntries,
        asUsedRecvOPK, asUsedRecvNoOPK, asUsedKyberTriples, asAdvKeys,
        letV, bindV, caseOptV, findMV, eAny, eFind, eCaseOpt, eLet,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet2,
        natEq, nat2Eq, nat3Eq, u32OfNat, u32Beq, bytesBeq, bytesLen, boolOr, queryPrim,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
        compLitSize, exprLitSize, pqOpLitSize, List.length_cons, List.length_nil,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.F_X25519_length,
        Nat.zero_add, Nat.add_zero, v, Ext.wk];
       omega)

theorem finishAuthM5RecvKC_size_le (checkAuth : Bool) (S : Setup) (K_on : ℕ)
    {Γ₁ Δ : List PT} (tag : Var Γ₁ recvFinishTagTy)
    (schedRes : Expr pqxdhOps Δ m5RecvSchedResTy) [Ext Γ₁ Δ] :
    (finishAuthM5RecvKC checkAuth S K_on tag schedRes).size ≤
      schedRes.size + 2300 + 2 * bits K_on + 6 * bits (min K_on S.N_dh) ∧
    compLitSize (finishAuthM5RecvKC checkAuth S K_on tag schedRes) ≤ exprLitSize schedRes + 20 := by
  simp only [finishAuthM5RecvKC, bool_ite_eq_cond]
  cases checkAuth <;>
    (dsimp only [cond, id];
     simp only [findHonestC, matchSentOPKC, matchSentNoOPKC,
      letV, bindV, caseOptV, caseSumV, findMV, consumeFirstMV, eMap, natEq, nat2Eq, nat3Eq,
      oeMk, oeUpd, roMk, rnoMk, stMk, stUpd, ahsMk, ahsUpd, aNone, aRecvHonest, aRecvUnfresh,
      peIkAPk, peCorrupted, sbSpkPk, sbPqspkPk, oeOpkSk, oeOpkPk, hdrIkAPk, hdrEkAPk, hdrKemCt, pkmHdr,
      soA0, soB0, soSb, soOb, soA1, soPk1, soCt, soM, soMatched, soMarkMatched,
      snoA0, snoB0, snoSb, snoA1, snoPk1, snoCt, snoM, snoMatched, snoMarkMatched,
      roBCorr, roA0, roB0, roSb, roOb, roA1, roPk1, roCt, roM,
      rnoBCorr, rnoA0, rnoB0, rnoSb, rnoA1, rnoPk1, rnoCt, rnoM,
      asSecb, asHasWonAuth, asPrincipals, asSpkBundles, asOpkEntries, asSessions,
      asUsedSendSessions, asUsedRecvOPK, asUsedRecvNoOPK, asUsedKyberTriples,
      asSentOPKEvents, asSentNoOPKEvents, asRecvdOPKEvents, asRecvdNoOPKEvents,
      asAdvKeys, ahsBase, ahsInitKemRecs, ahsRecvKemRecs, ahsIdealSessions,
      bytesBeq, bytesBeqWM, boolOr, queryPrim, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      Comp.size, Expr.size, compLitSize, exprLitSize, pqOpLitSize,
      m5_pqxdhOps_opSize_inl, v, Ext.wk];
     omega)

theorem evalIdealRootCacheKC_size_le (K_on : ℕ) {Γ : List PT}
    (irc : Expr pqxdhOps Γ idealRootCacheTy) (sid : Expr pqxdhOps Γ sessionIdTy)
    (dh : Expr pqxdhOps Γ (B 32)) :
    (evalIdealRootCacheKC K_on irc sid dh).size ≤ irc.size + sid.size + dh.size + 180 + bits K_on ∧
    compLitSize (evalIdealRootCacheKC K_on irc sid dh) = exprLitSize irc + exprLitSize sid + exprLitSize dh := by
  simp [evalIdealRootCacheKC, letV, bindV, caseOptV, eFind, sidEq, nat3Eq, nat2Eq, natEq,
    bytesBeq, samplePrim, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    eLet2, eLet, eCaseSum, Comp.size, Expr.size, compLitSize, exprLitSize, pqOpLitSize, v]; omega

theorem evalMkSaltCacheKC_size_le (K_on : ℕ) {Γ : List PT}
    (mkc : Expr pqxdhOps Γ m5MkSaltCacheTy) (sid : Expr pqxdhOps Γ sessionIdTy)
    (effSalt : Expr pqxdhOps Γ (B 32)) :
    (evalMkSaltCacheKC K_on mkc sid effSalt).size ≤ mkc.size + sid.size + effSalt.size + 180 + bits K_on ∧
    compLitSize (evalMkSaltCacheKC K_on mkc sid effSalt) = exprLitSize mkc + exprLitSize sid + exprLitSize effSalt := by
  simp [evalMkSaltCacheKC, letV, bindV, caseOptV, eFind, sidEq, nat3Eq, nat2Eq, natEq,
    bytesBeq, samplePrim, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    eLet2, eLet, eCaseSum, Comp.size, Expr.size, compLitSize, exprLitSize, pqOpLitSize, v]; omega

theorem evalCorruptedTailKC_size_le {Γ : List PT}
    (drKey : Expr pqxdhOps Γ drKeyTy) (rk1 ck1_0 : Expr pqxdhOps Γ (B 32))
    (ad : Expr pqxdhOps Γ (B 8318)) (pqMsg aeadCt : Expr pqxdhOps Γ (B authMaxWireLen)) :
    (evalCorruptedTailKC drKey rk1 ck1_0 ad pqMsg aeadCt).size ≤
      drKey.size + rk1.size + ck1_0.size + ad.size + pqMsg.size + aeadCt.size + 100 ∧
    compLitSize (evalCorruptedTailKC drKey rk1 ck1_0 ad pqMsg aeadCt) =
      exprLitSize drKey + exprLitSize rk1 + exprLitSize ck1_0 +
      exprLitSize ad + exprLitSize pqMsg + exprLitSize aeadCt := by
  simp [evalCorruptedTailKC, letV, bindV, caseOptV, queryPrim,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    Comp.size, Expr.size, compLitSize, exprLitSize, v]; omega

theorem finishRecvG3_7TailKC_size_le {Γ : List PT}
    (drKey : Expr pqxdhOps Γ drKeyTy) (rk1 mkSeed ck1_1 : Expr pqxdhOps Γ (B 32))
    (ad : Expr pqxdhOps Γ (B 8318)) (pqMsg aeadCt : Expr pqxdhOps Γ (B authMaxWireLen))
    (roC : Expr pqxdhOps Γ _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.roCacheLegTy)
    (rootC : Expr pqxdhOps Γ _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.rootRoCacheLegTy)
    (irc : Expr pqxdhOps Γ idealRootCacheTy) (mkc : Expr pqxdhOps Γ m5MkSaltCacheTy) :
    (finishRecvG3_7TailKC drKey rk1 mkSeed ck1_1 ad pqMsg aeadCt roC rootC irc mkc).size ≤
      drKey.size + rk1.size + mkSeed.size + ck1_1.size + ad.size + pqMsg.size + aeadCt.size +
      roC.size + rootC.size + irc.size + mkc.size + 200 ∧
    compLitSize (finishRecvG3_7TailKC drKey rk1 mkSeed ck1_1 ad pqMsg aeadCt roC rootC irc mkc) =
      exprLitSize drKey + exprLitSize rk1 + exprLitSize mkSeed + exprLitSize ck1_1 +
      exprLitSize ad + exprLitSize pqMsg + exprLitSize aeadCt +
      exprLitSize roC + exprLitSize rootC + exprLitSize irc + exprLitSize mkc := by
  simp [finishRecvG3_7TailKC, letV, bindV, caseOptV, queryPrim,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    Comp.size, Expr.size, compLitSize, exprLitSize, v]; omega

theorem evalRecvScheduleG3_7KC_size_le (K_on K_ro : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (p : Var Γ₂ preparedM5RecvTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (evalRecvScheduleG3_7KC K_on K_ro mst p (Δ := Δ)).size ≤ 1200 + bits K_on + 2 * bits K_ro ∧
    compLitSize (evalRecvScheduleG3_7KC K_on K_ro mst p (Δ := Δ)) ≤ 10 := by
  simp only [evalRecvScheduleG3_7KC, finishRecvG3_7TailKC, evalIdealRootCacheKC, hkdfRoC, rootRoC,
    ahsBase, pmrHstDec, pmrMatched?, pmrSecrets, pmrDhR, pmrAd, pmrMsg, pmrSameEph,
    pkmPqRatchetMsg, pkmAeadCt, iasSid, iasDrKey, iasRk1, iasMkSeed, iasCk1_1,
    asRoCache, asRootRoCache, m5Irc, m5Mkc, letV, bindV, caseOptV, eFind, sidEq, nat3Eq, nat2Eq, natEq,
    eLet2, eLet, eCaseSum, bytes2Eq, bytesBeq, samplePrim, queryPrim,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    Comp.size, Expr.size, compLitSize, exprLitSize, pqOpLitSize,
    m5_pqxdhOps_opSize_inl, Nat.add_zero, v, Ext.wk]
  constructor <;> omega

theorem finalizeAuthM5ClosedKC_size_le (checkAuth : Bool) (S : Setup) (K_on : ℕ) :
    (finalizeAuthM5ClosedKC checkAuth S K_on).size ≤ 650 + 8 * bits K_on + 10 * bits (min K_on S.N_dh) ∧
    compLitSize (finalizeAuthM5ClosedKC checkAuth S K_on) ≤ 10 := by
  have hB4 : bits (4 * min K_on S.N_dh) ≤ bits (min K_on S.N_dh) + 3 := by
    have h1 := _root_.ReductionDsl.bits_mul 4 (min K_on S.N_dh)
    have h4 : bits 4 = 3 := by decide
    omega
  simp only [finalizeAuthM5ClosedKC, finalizeAuthM5HybKC, finalizeAuthM5BodyKC, bool_ite_eq_cond]
  cases checkAuth <;>
    (dsimp only [cond];
     simp only [hasDuplicateBytesDsl, hasBadSigAuthDsl,
      hasKemPkCollisionAuthDsl, hasBadKemShCrRecordsDsl, notAllChallengedCleanDsl,
      ahsBase, ahsInitKemRecs, ahsRecvKemRecs, asHasWonAuth, asPrincipals, asSpkBundles, asOpkEntries, asSessions,
      peIkAPk, sbSpkPk, sbPqspkPk, oeOpkPk, aseEkASk, aseFresh, aseSpkHonest, asePqspkHonest, aseChallenged,
      ikrPqspkPk, ikrKemCt, ikrKemSs, rkrPqspkPk, rkrKemCt, rkrKemSs,
      boolOr, boolBeq, bytesBeq, eLet, eAny, samplePrim, queryPrim,
      Comp.size, Expr.size, compLitSize, exprLitSize, pqOpLitSize,
      m5_pqxdhOps_opSize_inl, v, Ext.wk];
     omega)

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseCost

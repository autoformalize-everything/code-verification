/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfCore  -- proof-setup: allow-public-import
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCost
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.GsuppFiniteA
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.NativeAnsFinite
import Computational.Proofs.WordRAM.Form1.AutoV3.PipelineTransport
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfCoreStatic
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeArms
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps

/-!
# Unified Audit-M5 PRF Word-RAM Simulation, Domain, & Honest-Response Exports (`AuthM5WPrfShapeBase`)

Untrusted, proof-side only (`Computational/Proofs/WordRAM/Form1/Pqxdh/`, `std3` axioms only).
Certifies all 4 Audit-M5 PRF arms (`ckSend`, `mkSend`, `ckRecv`, `mkRecv`) directly via the shared
relational abstract interpreter `PqAuthRegimeArms` (`evalCompR`) and exports the `Reach`, `HonSt`,
`init`/`handle`/`finish` fits/domain/short-query/`exactX`, and honest-run preservation obligations
for `AuthM5WPrfCert`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfShapeBase

open Classical (propDecidable)
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits ShortAnsAt)
open _root_.ReductionDsl (Comp CostedReduction Env Expr Iface PB Sig Ty Var anyML bits bundleV
  consumeFirstML findML foldML iterM mapML pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery Bytes PreKeyMsg QueryBudget Setup authSpec primSpec
  prfMsgKeysSpec)
open _root_.SignalPqxdh.Costed (AuthPTag authCodec msgKeyPrfOracle pqAuthPrimIface pqPrfMkIface
  preKeyMsgT preKeyMsgV)
open _root_.SignalPqxdh.LegacyCosted (B pqPrimIface pqSig pqxdhOps)
open _root_.SignalPqxdh.Security (authKindCounts authQueryKind)
open _root_.SignalPqxdh.Security.RAM (authGame authWireMin ckWire)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (Ext PT authRespTy authStateTy
  idealAuthSessionTy idealShadowTy letV bindV caseOptV liftPrimComp recvdNoOPKEventTy
  recvdOPKEventTy recvQTy sendQTy sentNoOPKEventTy sentOPKEventTy)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.SignalPqxdh.AtomicLift (AtomicIface TagLift aiAuthPrim aiPrfMk
  compRename embedCtx embedTy embedVar mapComp mapExpr tlAuthPrim tlPrfMk)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  aNoneAtomicE authQueryAtomicTy authRecvQAtomicTy authRespAtomicTy authSendQAtomicTy dispatchAuthQ
  emptyRoBothAvlE roBothAvlTy syncRoBothC syncRoHeadB192C syncRoHeadPair32C)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCost
  (ofBudget_bits_K_cap_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (RSM5
  authM5AtomicTy authM5ShadowStTy authM5StateTy bKeyTy finalizeAuthM5ClosedKC liftM5Comp1
  liftM5PrimChal1 m5CorruptB m5GenOpkB m5GenSpkB m5InitPrin1KeyB m5RegisterB m5RoCacheE
  m5RootRoCacheE roM5ShadowArmC roRootM5ShadowArmC syncM5ShadowRespC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH (shA
  prepareAuthM5RecvHC prepareAuthM5SendHC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend (ckAtomMstE
  ckAtomRebuildShadowE ckAtomSetMstE ckSendArm_roQuery ckSendArm_roRootQuery ckSendBaseArmC
  ckSendInitDslK ckSendKindFinishC ckSendKindInitC ckSendShadowStTy ckSendStTy mkAtomMstE
  mkAtomRebuildShadowE mkAtomSetMstE mkSendArm_roQuery mkSendArm_roRootQuery mkSendBaseArmC
  mkSendInitDslK mkSendKindFinishC mkSendKindInitC mkSendShadowStTy mkSendStTy slotOfSidTy
  syncCkSendShadowRespC syncMkSendShadowRespC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendH (ckSendArm_recvH
  ckSendArm_sendH ckSendKindFinishCH ckSendKindHandleCH ckSendKindInitCH ckSendLegRecvHC
  ckSendLegSendHC ckSendShadowStHTy mkSendArm_recvH mkSendArm_sendH mkSendKindFinishCH
  mkSendKindHandleCH mkSendKindInitCH mkSendLegRecvHC mkSendLegSendHC mkSendShadowStHTy
  prfCkSend1KeyKindProgH prfMkSend1KeyKindProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlot
  (m5SlotMetaAtomTy m5SlotMetaTy m5SlotResLegTy m5SlotShadowStTy prfCkRecvInitLegC
  prfCkRecvKindFinishC prfCkRecvKindInitC prfMkRecvInitLegC prfMkRecvKindFinishC
  prfMkRecvKindInitC slotBaseArmChalC slotBaseArmPrimC slotForgedAtomE slotHaltedAtomE slotRoArmC
  slotRoRootArmC slotSyncMetaC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotH (ckRecvArm_recvH
  ckRecvArm_sendH m5SlotRecvChalClosedHC m5SlotRecvChalHC m5SlotRecvPrimClosedHC m5SlotRecvPrimHC
  m5SlotSendClosedHC m5SlotSendHC m5SlotShadowStHTy mkRecvArm_recvH mkRecvArm_sendH
  prfCkRecv1KeyKindProgH prfCkRecvKindFinishCH prfCkRecvKindHandleCH prfCkRecvKindInitCH
  prfMkRecv1KeyKindProgH prfMkRecvKindFinishCH prfMkRecvKindHandleCH prfMkRecvKindInitCH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shadowArmC
  shadowBindC shadowFstC shadowInitC)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bytes_len)
open Computational.Proofs.WordRAM.Compile.Auto.AbsDomain (AbsEnv AbsVal BoolAbs OptTag SumTag)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (compOps_of_compOpsB redOpsB)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX loopX_mono)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW
  gsupp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF pqAuthMFOpB)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfDefs (canonM5CkRecvR canonM5CkSendR
  canonM5MkRecvR canonM5MkSendR m5CkRecvSplitNums m5CkRecvSplitNums_cOff m5CkRecvSplitNums_cOn
  m5CkSendSplitNums m5CkSendSplitNums_cOff m5CkSendSplitNums_cOn m5MkRecvSplitNums
  m5MkRecvSplitNums_cOff m5MkRecvSplitNums_cOn m5MkSendSplitNums m5MkSendSplitNums_cOff
  m5MkSendSplitNums_cOn)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfStatsSend (ckSendH_pqAuthMFOpB
  mkSendH_pqAuthMFOpB)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfStatsSlot (ckRecvH_pqAuthMFOpB
  mkRecvH_pqAuthMFOpB)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Form1.AutoV3.PipelineTransport (gsupp_query_iff mem_gsupp_bind_iff)
open Computational.Proofs.WordRAM.Form1.PqAuthAnsBg (AuthDomShort)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge pqPrfMkAnsBridge)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfCore (AuCkShortDom M5PrfFlavor
  M5PrfShapePack auCkAns auMkAns authGame_kind_Zero_or_One ckFlavor compQFit_mono_ans_dom
  ge6_of_ge64 mkFlavor pos64)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfCoreStatic (b108 b32M b93p bKeyShpH
  bKeyShpW bRecH capsOk_ckSendRecv capsOk_ckSendSend capsOk_finTrue capsOk_mkSendRecv
  capsOk_mkSendSend capsOk_o1_hm_hr capsOk_slotSend ckSend_inRange_all ckShadowStH ckShadowStW
  ckStHH ckStHW ckStShpH ckStShpW compLoopCaps_embedPrim env1 eval_ckSendInit_dom
  eval_ckSendInit_hon eval_ckSendRecv_dom eval_ckSendRecv_hon eval_ckSendRecv_honSt
  eval_ckSendRecv_short32 eval_ckSendRecv_shortKem eval_ckSendSend_dom eval_ckSendSend_hon
  eval_ckSendSend_short eval_finTrue_dom eval_finTrue_short eval_mkSendInit_dom
  eval_mkSendInit_hon eval_mkSendRecv_dom eval_mkSendRecv_hon eval_mkSendRecv_honSt
  eval_mkSendRecv_short32 eval_mkSendRecv_shortKem eval_mkSendSend_dom eval_mkSendSend_hon
  eval_mkSendSend_short eval_slotSend_dom eval_slotSend_hon eval_slotSend_short lits_ckSendInit
  lits_ckSendRecv lits_ckSendSend lits_finTrue lits_mkSendInit lits_mkSendRecv lits_mkSendSend
  lits_slotSend mkSend_inRange_all mkShadowStH mkShadowStW mkSlotX mkStHH mkStHW mkStShpH mkStShpW
  o4 prfAuthStShpH prfAuthStShpW prfIasShpH prfIasShpW prfIdealShpH prfIdealShpW prfM5ShadowStShpH
  prfM5ShadowStShpW prfM5StShpH prfM5StShpW prfRecvdNoOPKShpH prfRecvdNoOPKShpW prfRecvdOPKShpH
  prfRecvdOPKShpW prfRespOnOutW prfRespSendOutH prfSentNoOPKShpH prfSentNoOPKShpW prfSentOPKShpH
  prfSentOPKShpW rawMkLift1 rawMkPrimLift1 recvShLen32 sendShadowShp sendShadowStHTy sendShadowStTy
  sendStShp sendStTy slotMetaShpH slotMetaShpW slotShadowStH slotShadowStW slotStHH slotStHW
  tsCkRecv tsFin tsMkRecv tsSend tsSlotRecv)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkIntRes (AuMkShortDom AuShortPTag)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthPTagInRange canonAuthPTag
  canonAuthPTagQuery canonAuthPrimC canonAuthPrimR canonPrfMkC canonPrfMkQuery canonPrfMkR
  mapQueryComp tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (ArmSplitNums)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (AuthMkDomShort)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (shortAnsAt_wireIso_iff)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeArms (CompOkAt SyncInTy authPTagInRangeB
  avlHeightCap_le_two_bits_add_two b1568 b29 b32 b93 bC bW c1 cK canonDomCast checkFin checkHon1
  checkHon2 checkShort checkWp1 checkWp2 compLitsLeBI compNatLitsOk_of_leBI compOkAt_bind
  compOkAt_canonAuthPrimC_dom compOkAt_canonPrfMkC_dom compOkAt_clampPhase1_pbPair32
  compOkAt_compRename_eq compOkAt_dispatchAuthQ compOkAt_liftM5Comp1_raw compOkAt_of_checkFin
  compOkAt_of_checkHon1 compOkAt_of_checkHon2 compOkAt_of_checkShort compOkAt_of_checkWp1
  compOkAt_of_checkWp2 compOkAt_of_evalCompR compOkAt_mono compOkAt_reSampMk_transport
  compOkAt_reSamp_transport compOkAt_ret compOkAt_shadowArmC compOkAt_shadowBindC
  compOkAt_shadowFstC compOkAt_shadowInitC compQFit_canonPrfMkC_reSamp_short compQFit_compRename_eq
  compQFit_dispatchAuthQ compQFit_of_noQueriesB compQPred compRename_eq_renameM drKeyShpW embedPrim
  gsupp_canonAuthPrimC_reSamp_honest gsupp_canonPrfMkC_reSamp_honest initKemRecShpW
  mapComp_tlPrfMk_liftPrimComp msgKeysShpH msgKeysShpW n0N nNext o1 opkShpH opkShpW p8PeerShpH
  p8PeerShpW prfMkTagInRangeB prinShpH prinShpW pullEnv_of_get r1 rawPrimLift1 recvKemRecShpW
  recvShH recvShShortH recvShW renHead renHead2 respOffOutW respOffOutW_noDh_and_len roBothAvlShpW
  sendShH sendShW sessShpW sidShp spkShpH spkShpW syncBodyC tsSync wpOk wpOkFin wpOkFin_eval
  wpOk_eval)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeComp (CompNatLitsOk RIfHooks
  compLoopCaps evalCompR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeDomain (FuelTag LinB NatB REnv RShp
  WorkP pqBaseAbs sat_pbDom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeExpr (CapsOk RegimeCtx TagsSmall
  regimeCtx_of_unboundedAuthSide_step)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimePrim (AuthAtomicSmpOk AuthPTagDomSmall
  HonestMkAnsR HonestPrimAnsR PrfMkDomSmall authQueryBaseShpH_sat authQueryOffShpC_sat
  authQueryOnShp_sat authQueryRecvShortKemShpH_sat authQueryRecvShpH_sat authQuerySendShpH_sat
  auth_recvQ_ct_le auth_sendQ_len_le bMaxM encode_rdec_le_of_respFitR
  encode_rdec_le_of_respRecvOutH linOfM pqMkBitsQ pqMkCanonExtra pqMkHonestSiteD pqMkHooksDom
  pqMkHooksDom_sound_plus pqMkHooksHonest pqMkHooksHonest_sound pqMkHooksShort pqMkHooksShort_sound
  pqMkRawAns pqMkRawSiteDPlus pqMkReSampAns pqMkShortRawAns pqMkShortReSampAns pqPrimBitsQ
  pqPrimHonestSiteD pqPrimHooksDom pqPrimHooksDom_sound_plus pqPrimHooksHonest
  pqPrimHooksHonest_sound pqPrimRawAns pqPrimRawSiteDPlus pqPrimReSampAns pqPrimShortRawAns
  pqPrimShortReSampAns respBaseOutH respBaseOutH_to_respFitR respRecvOutH respRecvShortKemOutH
  respRecvShortKemOutH_to_respFitR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn1 clampPhase1
  redOpsB_pqAuthMFOpB_clampIn1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiPrJ kiPrWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthArmLeaves (auMkJ auMkWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (canonPrfMkC_pqAuthMFOpB
  redOpsB_canonAuthPrimR_pqAuthMFOpB redOpsB_canonPrfMkR_pqAuthMFOpB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthPrimCapG auPrfMkCapG
  pqECNatAuthPrimG pqECNatPrfMkG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (CkInHonest UnboundedAuthSide
  authNIO pqChalAnsBudget pqPrimAnsBudget)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth authQ_valFitsW_of_fits)

attribute [local instance] propDecidable

/-! ## §1. Shared PRF Shapes, Budget Helpers, Downcasts, & Fast-Path Lemmas -/

section SharedBase

private theorem wireEval_compRename_eq {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ Δ t} (ξ : ∀ {a}, Var Γ a → Var Δ a) {c : Comp pqAtomicOps I Γ t}
    {ρ : Env Δ} {ρ0 : Env Γ}
    (heq : Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.RelAbsDomain.pullEnv ρ (fun ⦃a⦄ => ξ (a := a)) = ρ0) :
    wireEval (compRename ξ c) ρ = wireEval c ρ0 := by
  rw [compRename_eq_renameM,
    Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.RelAbsDomain.wireEval_renameM c _ ρ0 ρ
      (fun _ v => by rw [← heq]; exact (Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.RelAbsDomain.pullEnv_get ρ _ v).symm)]

private theorem gsupp_imp {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {A : AnsPred I} {α : Type} {oa : OracleComp (unifSpec + wireSpec I) α} {P Q : α → Prop}
    (h : ∀ x ∈ gsupp I A oa, P x) (hPQ : ∀ x, P x → Q x) :
    ∀ x ∈ gsupp I A oa, Q x := fun x hx => hPQ x (h x hx)

private theorem valFitsW_of_sat_rshp {w M N0 : ℕ} {F : AuthKindFuels}
    (hCtx : RegimeCtx w M N0 F) {t : Ty pqAtomicSig} {s : RShp t}
    (hCap : RShp.capsOk t s = true) {v : t.denote}
    (hv : AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M 0 N0 t s) v) :
    ValFitsW w sEnc t v :=
  Computational.Proofs.WordRAM.Compile.Auto.AbsDomain.valFitsW_of_sat pqBaseAbs w t
    (RShp.toAbsVal M 0 N0 t s) v
    (RShp.toAbsVal_caps hCtx.hw64 hCtx.hM (Nat.zero_le _) hCtx.hGlob t s hCap) hv

private theorem auth_q_fit {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) {t : AuthQuery S}
    (hq : ((authGame S).encQ t).length ≤ n) :
    ValFitsW w sEnc (authCodec S).Q ((authCodec S).qenc t) :=
  authQ_valFitsW_of_fits hs.2.2.2.1 hs.1.1 t
    (lt_of_le_of_lt (hq.trans hs.2.2.1)
      (lt_of_lt_of_le (by decide : 2 ^ 20 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hs.1.1)))

private def prfN0 (b : QueryBudget) (k : ℕ) : ℕ :=
  max (2 ^ 32) (b.q_total + 2 ^ 20) + 1560 * (k + b.q_total / 500 + 1)

private theorem prfN0_ge32 (b : QueryBudget) (k : ℕ) : 2 ^ 32 ≤ prfN0 b k := by
  unfold prfN0; omega

private theorem prfN0_ge_three_q (b : QueryBudget) : 3 * b.q_total ≤ prfN0 b 0 := by
  unfold prfN0; omega

private theorem prfN0_step (b : QueryBudget) (k : ℕ) : prfN0 b k + 1560 ≤ prfN0 b (k + 1) := by
  unfold prfN0; omega

private theorem prf_n_div18_le {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) : n / 18 ≤ 116508 ∧ n / 18 ≤ 2 ^ 17 := by
  have hn : n ≤ 2 ^ 20 := hs.2.2.1
  omega

private theorem nat_toNext : RShp.le .nat n0N nNext = true := by krfl
private theorem prfM5StH_toNext : RShp.le authM5AtomicTy (prfM5StShpH n0N) (prfM5StShpH nNext) = true := by krfl

private theorem prf_ctx {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) {M k : ℕ} (hM : M ≤ 2 ^ 17) (hk : k ≤ b.q_total + 1) :
    RegimeCtx w M (prfN0 b k) (AuthKindFuels.ofBudget S b) :=
  regimeCtx_of_unboundedAuthSide_step hs (hM.trans (by decide)) (by omega)

private theorem rshp_toAbsVal_mono_M {M₁ M₂ idx N0 : ℕ} (hM : M₁ ≤ M₂) :
    ∀ (t : Ty pqAtomicSig) (s : RShp t),
      AbsVal.Le pqBaseAbs t (RShp.toAbsVal M₁ idx N0 t s) (RShp.toAbsVal M₂ idx N0 t s)
  | .base b₀, a => by
      cases b₀ with
      | pbytes _ | bytes _ =>
          have h1 : a.eval M₁ ≤ a.eval M₂ := by
            simp only [LinB.eval]; exact Nat.add_le_add_left (Nat.mul_le_mul_left a.aM hM) a.c
          exact ⟨h1, h1, show 9 * a.eval M₁ + 1 ≤ 9 * a.eval M₂ + 1 by omega⟩
      | _ => exact ⟨le_rfl, le_rfl, le_rfl⟩
  | .unit, _ => trivial
  | .bool, _ => Computational.Proofs.WordRAM.Compile.Auto.AbsDomain.BoolAbs.le_refl _
  | .nat, _ => ⟨le_rfl, id⟩
  | .opt t, (_, a) =>
      ⟨Computational.Proofs.WordRAM.Compile.Auto.AbsDomain.OptTag.le_refl _,
       rshp_toAbsVal_mono_M hM t a⟩
  | .prod t u, (a, b) => ⟨rshp_toAbsVal_mono_M hM t a, rshp_toAbsVal_mono_M hM u b⟩
  | .sum t u, (_, a, b) =>
      ⟨Computational.Proofs.WordRAM.Compile.Auto.AbsDomain.SumTag.le_refl _,
       rshp_toAbsVal_mono_M hM t a, rshp_toAbsVal_mono_M hM u b⟩
  | .list t, (_, a) => ⟨le_rfl, rshp_toAbsVal_mono_M hM t a⟩
  | .tbl t, a => rshp_toAbsVal_mono_M hM t a

private def rshpNatLeB : (t : Ty pqAtomicSig) → RShp t → RShp t → Bool
  | .base _, _, _ | .unit, _, _ | .bool, _, _ => true
  | .nat, a, b => NatB.le a b
  | .opt t, (_, a), (_, b) => rshpNatLeB t a b
  | .prod t u, (a1, a2), (b1, b2) => rshpNatLeB t a1 b1 && rshpNatLeB u a2 b2
  | .sum t u, (_, a1, a2), (_, b1, b2) => rshpNatLeB t a1 b1 && rshpNatLeB u a2 b2
  | .list t, (l1, a), (l2, b) => NatB.le l1 l2 && rshpNatLeB t a b
  | .tbl t, a, b => rshpNatLeB t a b

private theorem sat_replace_N0_of_natLeB {w M1 M2 idx N1 N2 : ℕ} :
    ∀ (t : Ty pqAtomicSig) (sW sH : RShp t), rshpNatLeB t sW sH = true →
      ∀ (v : t.denote),
        AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M1 idx N2 t sW) v →
        AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M2 idx N1 t sH) v →
        AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M2 idx N2 t sH) v
  | .base _, _, _, _, _, _, hH | .unit, _, _, _, _, _, hH | .bool, _, _, _, _, _, hH => hH
  | .nat, _, _, h, _, hW, _ => Nat.le_trans hW (NatB.le_eval h)
  | .opt t, (tgW, aW), (tgH, aH), h, v, hW, hH => by
      cases v with
      | none => cases tgH <;> exact hH
      | some x =>
          cases tgW <;> cases tgH <;>
            (first | exact False.elim hW | exact False.elim hH | exact sat_replace_N0_of_natLeB t aW aH h x hW hH)
  | .prod t u, (a1, a2), (b1, b2), h, v, hW, hH => by
      simp only [rshpNatLeB, Bool.and_eq_true] at h
      exact ⟨sat_replace_N0_of_natLeB t a1 b1 h.1 v.1 hW.1 hH.1,
        sat_replace_N0_of_natLeB u a2 b2 h.2 v.2 hW.2 hH.2⟩
  | .sum t u, (tgW, a1, a2), (tgH, b1, b2), h, v, hW, hH => by
      simp only [rshpNatLeB, Bool.and_eq_true] at h
      cases v with
      | inl x =>
          cases tgW <;> cases tgH <;>
            (first | exact False.elim hW | exact False.elim hH | exact sat_replace_N0_of_natLeB t a1 b1 h.1 x hW hH)
      | inr y =>
          cases tgW <;> cases tgH <;>
            (first | exact False.elim hW | exact False.elim hH | exact sat_replace_N0_of_natLeB u a2 b2 h.2 y hW hH)
  | .list t, (l1, a), (l2, b), h, v, hW, hH => by
      simp only [rshpNatLeB, Bool.and_eq_true] at h
      exact ⟨Nat.le_trans hW.1 (NatB.le_eval h.1),
        fun x hx => sat_replace_N0_of_natLeB t a b h.2 x (hW.2 x hx) (hH.2 x hx)⟩
  | .tbl t, a, b, h, v, hW, hH =>
      fun i hi => sat_replace_N0_of_natLeB t a b h (v i) (hW i hi) (hH i hi)

private theorem sat_rshp_step {w M a b : ℕ} {t : Ty pqAtomicSig} {sNext s0 : RShp t}
    (hle : RShp.leShift 1560 t sNext s0 = true) (h : a + 1560 ≤ b) {v : t.denote}
    (hv : AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M 0 a t sNext) v) :
    AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M 0 b t s0) v :=
  AbsVal.sat_mono pqBaseAbs w t _ _ v (RShp.toAbsVal_mono_N0 h t s0)
    (AbsVal.sat_mono pqBaseAbs w t _ _ v (RShp.toAbsVal_leShift (k := 1560) t sNext s0 hle) hv)

private theorem sat_rshp_toNext {w M N0 : ℕ} {t : Ty pqAtomicSig} {s0 sNext : RShp t}
    (hle : RShp.le t s0 sNext = true) {v : t.denote}
    (hv : AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M 0 N0 t s0) v) :
    AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M 0 N0 t sNext) v :=
  AbsVal.sat_mono pqBaseAbs w t _ _ v (RShp.toAbsVal_le t s0 sNext hle) hv

private theorem sat_rshp_mono_M {w M₁ M₂ N0 : ℕ} {t : Ty pqAtomicSig} {s : RShp t}
    (h : M₁ ≤ M₂) {v : t.denote}
    (hv : AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M₁ 0 N0 t s) v) :
    AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M₂ 0 N0 t s) v :=
  AbsVal.sat_mono pqBaseAbs w t _ _ v (rshp_toAbsVal_mono_M h t s) hv

private theorem encode_nat_le12 {k : ℕ} (hk : k < 31) : (BitCodec.encode k).length ≤ 12 := by
  have := Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_nat_len_le k
  have := Nat.log_lt_of_lt_pow (by positivity) (by omega : k + 1 < 2 ^ 5); omega

private theorem bEnc_le {bs : Bytes} {L : ℕ} (h : bs.length ≤ L) :
    (BitCodec.encode bs).length ≤ 9 * L + 2 := by
  rw [encode_bytes_len]; omega

private theorem pbLen_const {w M idx N0 : ℕ} {k : ℕ+} {c : ℕ} {bs : Bytes}
    (h : AbsVal.Sat pqBaseAbs w (PB k) (RShp.toAbsVal M idx N0 (PB k) (bC c)) bs) :
    bs.length ≤ c := by
  simpa [bC, LinB.const, LinB.eval, RShp.toAbsVal, PqAuthRegimeDomain.BaseShp.toAbsVal,
    PqAuthRegimeDomain.pbDom, PqAuthRegimeDomain.pqLevPred] using h.1

private theorem enc_pkm_le {ik ek kct eph pqm act : Bytes} {k1 k2 k3 k4 k5 k6 : ℕ}
    (spkId : UInt32) (opk? : Option UInt32) (pqId : UInt32)
    (h1 : ik.length ≤ k1) (h2 : ek.length ≤ k2) (h3 : kct.length ≤ k3)
    (h4 : eph.length ≤ k4) (h5 : pqm.length ≤ k5) (h6 : act.length ≤ k6) :
    (BitCodec.encode (⟨⟨ik, ek, spkId, opk?, pqId, kct⟩, eph, pqm, act⟩ :
      PreKeyMsg)).length ≤
      9 * (k1 + k2 + k3 + k4 + k5 + k6) + 200 := by
  have hu32 : ∀ u : UInt32, (BitCodec.encode u).length = 32 := fun _ => by simp [BitCodec.encode]
  have hopk : (BitCodec.encode opk?).length ≤ 33 := by cases opk? <;> simp [BitCodec.encode]
  have hL : (BitCodec.encode (⟨⟨ik, ek, spkId, opk?, pqId, kct⟩, eph, pqm, act⟩ :
      PreKeyMsg)).length =
      (BitCodec.encode ik).length + (BitCodec.encode ek).length + (BitCodec.encode spkId).length +
      (BitCodec.encode opk?).length + (BitCodec.encode pqId).length + (BitCodec.encode kct).length +
      (BitCodec.encode eph).length + (BitCodec.encode pqm).length + (BitCodec.encode act).length := by
    change ((BitCodec.encode ik ++ BitCodec.encode ek ++ BitCodec.encode spkId ++
      BitCodec.encode opk? ++ BitCodec.encode pqId ++ BitCodec.encode kct) ++
      BitCodec.encode eph ++ BitCodec.encode pqm ++ BitCodec.encode act).length = _
    simp only [List.length_append]
  have e1 := bEnc_le h1; have e2 := bEnc_le h2; have e3 := bEnc_le h3
  have e4 := bEnc_le h4; have e5 := bEnc_le h5; have e6 := bEnc_le h6
  rw [hL, hu32, hu32]; omega

private theorem prfRespOnOutW_noDh_and_len {S : Setup} {w M idx N0 : ℕ} (t : AuthQuery S)
    {v : (authCodec S).R.denote}
    (hv : AbsVal.Sat pqBaseAbs w (authCodec S).R
      (RShp.toAbsVal M idx N0 (authCodec S).R prfRespOnOutW) v) :
    NoDhSecretsAuth v ∧ (BitCodec.encode ((authCodec S).rdec t v)).length ≤ 20000000 := by
  have hb := @pbLen_const w M idx N0
  have ht : ∀ k, k < 31 → (BitCodec.encode k).length ≤ 12 := fun k hk => encode_nat_le12 hk
  have hu32 : ∀ u : UInt32, (BitCodec.encode u).length = 32 := fun _ => by simp [BitCodec.encode]
  rcases v with ⟨⟩ | ⟨a, b⟩ | a | ⟨a, b⟩ | ⟨ik, spkId, spk, spkSig, opk?, pqId, pq, pqSig⟩ |
    ⟨⟨ik, ek, spkId, opk?, pqId, kct⟩, eph, pqm, act⟩ |
    ⟨⟨d1, d2, d3⟩, rk, ck, ⟨⟨ik, ek, spkId, opk?, pqId, kct⟩, eph, pqm, act⟩⟩ |
    ⟨⟩ | ⟨⟨d1, d2, d3⟩, rk, ck, pt⟩ | ⟨d1, d2, d3⟩ | ⟨a, b⟩ | v
  · exact ⟨trivial, (ht 0 (by decide)).trans (by decide)⟩
  · have := bEnc_le (hb hv.1); have := bEnc_le (hb hv.2); have := ht 1 (by decide)
    exact ⟨trivial, by
      change (BitCodec.encode (1 : ℕ) ++ BitCodec.encode a ++ BitCodec.encode b).length ≤ _
      dsimp only at *; simp only [List.length_append]; omega⟩
  · have := bEnc_le (hb hv); have := ht 2 (by decide)
    exact ⟨trivial, by
      change (BitCodec.encode (2 : ℕ) ++ BitCodec.encode a).length ≤ _
      simp only [List.length_append]; omega⟩
  · have := bEnc_le (hb hv.1); have := bEnc_le (hb hv.2); have := ht 3 (by decide)
    exact ⟨trivial, by
      change (BitCodec.encode (3 : ℕ) ++ BitCodec.encode a ++ BitCodec.encode b).length ≤ _
      dsimp only at *; simp only [List.length_append]; omega⟩
  · obtain ⟨h1, -, h2, h3, h4, -, h5, h6⟩ := hv
    have hopk : (BitCodec.encode opk?).length ≤ 9 * 14563 + 45 := by
      cases opk? with
      | none => simp [BitCodec.encode]
      | some p =>
          have := bEnc_le (hb h4.2)
          change (true :: (BitCodec.encode p.1 ++ BitCodec.encode p.2)).length ≤ _
          dsimp only at *; simp only [List.length_cons, List.length_append, hu32]; omega
    have := bEnc_le (hb h1); have := bEnc_le (hb h2); have := bEnc_le (hb h3)
    have := bEnc_le (hb h5); have := bEnc_le (hb h6); have := ht 4 (by decide)
    exact ⟨trivial, by
      change (BitCodec.encode (4 : ℕ) ++ (BitCodec.encode ik ++ BitCodec.encode spkId ++
        BitCodec.encode spk ++ BitCodec.encode spkSig ++ BitCodec.encode opk? ++
        BitCodec.encode pqId ++ BitCodec.encode pq ++ BitCodec.encode pqSig)).length ≤ _
      dsimp only at *; simp only [List.length_append, hu32]; omega⟩
  · obtain ⟨⟨s1, s2, -, -, -, s3⟩, s4, s5, s6⟩ := hv
    have := enc_pkm_le spkId opk? pqId (hb s1) (hb s2) (hb s3) (hb s4) (hb s5) (hb s6); have := ht 5 (by decide)
    exact ⟨trivial, by
      change (BitCodec.encode (5 : ℕ) ++ BitCodec.encode (⟨⟨ik, ek, spkId, opk?, pqId, kct⟩, eph, pqm, act⟩ : PreKeyMsg)).length ≤ _
      dsimp only at *; simp only [List.length_append]; omega⟩
  · obtain ⟨⟨hd1, hd2, hd3⟩, hrk, hck, ⟨⟨s1, s2, -, -, -, s3⟩, s4, s5, s6⟩⟩ := hv
    have := enc_pkm_le spkId opk? pqId (hb s1) (hb s2) (hb s3) (hb s4) (hb s5) (hb s6)
    have := bEnc_le (hb hd1); have := bEnc_le (hb hd2); have := bEnc_le (hb hd3)
    have := bEnc_le (hb hrk); have := bEnc_le (hb hck); have := ht 6 (by decide)
    exact ⟨trivial, by
      change (BitCodec.encode (6 : ℕ) ++ (BitCodec.encode d1 ++ BitCodec.encode d2 ++ BitCodec.encode d3) ++
        BitCodec.encode rk ++ BitCodec.encode ck ++ BitCodec.encode (⟨⟨ik, ek, spkId, opk?, pqId, kct⟩, eph, pqm, act⟩ : PreKeyMsg)).length ≤ _
      dsimp only at *; simp only [List.length_append]; omega⟩
  · exact ⟨trivial, (ht 7 (by decide)).trans (by decide)⟩
  · obtain ⟨⟨hd1, hd2, hd3⟩, hrk, hck, hpt⟩ := hv
    have := bEnc_le (hb hd1); have := bEnc_le (hb hd2); have := bEnc_le (hb hd3)
    have := bEnc_le (hb hrk); have := bEnc_le (hb hck); have := bEnc_le (hb hpt); have := ht 8 (by decide)
    exact ⟨trivial, by
      change (BitCodec.encode (8 : ℕ) ++ (BitCodec.encode d1 ++ BitCodec.encode d2 ++ BitCodec.encode d3) ++
        BitCodec.encode rk ++ BitCodec.encode ck ++ BitCodec.encode pt).length ≤ _
      dsimp only at *; simp only [List.length_append]; omega⟩
  · obtain ⟨hd1, hd2, hd3⟩ := hv
    have := bEnc_le (hb hd1); have := bEnc_le (hb hd2); have := bEnc_le (hb hd3); have := ht 9 (by decide)
    exact ⟨trivial, by
      change (BitCodec.encode (9 : ℕ) ++ (BitCodec.encode d1 ++ BitCodec.encode d2 ++ BitCodec.encode d3)).length ≤ _
      dsimp only at *; simp only [List.length_append]; omega⟩
  · have := bEnc_le (hb hv.1); have := bEnc_le (hb hv.2); have := ht 10 (by decide)
    exact ⟨trivial, by
      change (BitCodec.encode (10 : ℕ) ++ BitCodec.encode a ++ BitCodec.encode b).length ≤ _
      dsimp only at *; simp only [List.length_append]; omega⟩
  · cases hv

private theorem encode_rdec_le_of_prfRespSendOutH {S : Setup} {w idx N0 n : ℕ}
    (hn : authWireMin ≤ n) (t : AuthQuery S) {rv : (authCodec S).R.denote}
    (hr : AbsVal.Sat pqBaseAbs w (authCodec S).R
      (RShp.toAbsVal (n / 18) idx N0 (authCodec S).R (prfRespSendOutH S)) rv) :
    (BitCodec.encode ((authCodec S).rdec t rv)).length ≤ n := by
  have hMin : 400000 ≤ n := le_trans (by decide : 400000 ≤ authWireMin) hn
  have hb := @pbLen_const w (n / 18) idx N0
  rcases rv with ⟨⟩ | _ | _ | _ | _ | ⟨⟨ik, ek, spkId, opk?, pqId, kct⟩, eph, pqm, act⟩ |
    ⟨⟨d1, d2, d3⟩, rk, ck, ⟨⟨ik, ek, spkId, opk?, pqId, kct⟩, eph, pqm, act⟩⟩ | _ | _ | _ | _ | _
  · have := encode_nat_le12 (k := 0) (by decide); change (BitCodec.encode (0 : ℕ)).length ≤ n; omega
  · cases hr
  · cases hr
  · cases hr
  · cases hr
  · obtain ⟨⟨s1, s2, -, -, -, s3⟩, s4, s5, s6⟩ := hr
    have h6 : act.length ≤ 32 + 1 * (n / 18) := s6.1
    have hm := enc_pkm_le spkId opk? pqId (hb s1) (hb s2) (hb s3) (hb s4) (hb s5) h6
    have := encode_nat_le12 (k := 5) (by decide)
    change (BitCodec.encode (5 : ℕ) ++ BitCodec.encode (⟨⟨ik, ek, spkId, opk?, pqId, kct⟩, eph, pqm, act⟩ :
      PreKeyMsg)).length ≤ n
    simp only [List.length_append]; dsimp only at hm; omega
  · obtain ⟨⟨hd1, hd2, hd3⟩, hrk, hck, ⟨⟨s1, s2, -, -, -, s3⟩, s4, s5, s6⟩⟩ := hr
    have h6 : act.length ≤ 32 + 1 * (n / 18) := s6.1
    have hm := enc_pkm_le spkId opk? pqId (hb s1) (hb s2) (hb s3) (hb s4) (hb s5) h6
    have h1 := bEnc_le (hb hd1); have h2 := bEnc_le (hb hd2); have h3 := bEnc_le (hb hd3)
    have h4 := bEnc_le (hb hrk); have h5 := bEnc_le (hb hck); have := encode_nat_le12 (k := 6) (by decide)
    change (BitCodec.encode (6 : ℕ) ++ (BitCodec.encode d1 ++ BitCodec.encode d2 ++ BitCodec.encode d3) ++
      BitCodec.encode rk ++ BitCodec.encode ck ++ BitCodec.encode (⟨⟨ik, ek, spkId, opk?, pqId, kct⟩, eph, pqm, act⟩ :
      PreKeyMsg)).length ≤ n
    simp only [List.length_append]; dsimp only at hm h1 h2 h3 h4 h5; omega
  · cases hr
  · cases hr
  · cases hr
  · cases hr
  · cases hr

/-! ### `embedPrim` Downcasts (`pqPrfMkIface` → `pqAuthPrimIface`) & `AuShortPTag` Transport -/

private theorem gsupp_iterM_eq {S₀ : Sig} {ι₁ ι₂ : Type} {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂}
    {I₁ : Iface S₀ T₁} {I₂ : Iface S₀ T₂} {A₁ : AnsPred I₁} {A₂ : AnsPred I₂} {α : Type}
    {s₁ : α → OracleComp (unifSpec + wireSpec I₁) α} {s₂ : α → OracleComp (unifSpec + wireSpec I₂) α}
    (hs : ∀ a, gsupp I₁ A₁ (s₁ a) = gsupp I₂ A₂ (s₂ a)) :
    ∀ k a, gsupp I₁ A₁ (iterM s₁ k a) = gsupp I₂ A₂ (iterM s₂ k a)
  | 0, _ => by ext y; simp [gsupp, iterM]
  | k + 1, a => by
      ext y; simp only [iterM,
        mem_gsupp_bind_iff, hs, gsupp_iterM_eq hs k]

private theorem gsupp_foldML_eq {S₀ : Sig} {ι₁ ι₂ : Type} {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂}
    {I₁ : Iface S₀ T₁} {I₂ : Iface S₀ T₂} {A₁ : AnsPred I₁} {A₂ : AnsPred I₂} {α β : Type}
    {s₁ : α → β → OracleComp (unifSpec + wireSpec I₁) β} {s₂ : α → β → OracleComp (unifSpec + wireSpec I₂) β}
    (hs : ∀ x a, gsupp I₁ A₁ (s₁ x a) = gsupp I₂ A₂ (s₂ x a)) :
    ∀ xs z, gsupp I₁ A₁ (foldML s₁ z xs) = gsupp I₂ A₂ (foldML s₂ z xs)
  | [], _ => by ext y; simp [gsupp, foldML]
  | x :: xs, z => by
      ext y; simp only [foldML,
        mem_gsupp_bind_iff, hs, gsupp_foldML_eq hs xs]

private def embedInl (sf : SampFn pqAuthPrimIface) : ∀ {Γ t},
    Comp pqAtomicOps (reSampI pqAuthPrimIface sf) Γ t → Comp pqAtomicOps (reSampI pqPrfMkIface sf) Γ t
  | _, _, .ret e => .ret e
  | _, _, .bind c k => .bind (embedInl sf c) (embedInl sf k)
  | _, _, .ite b c d => .ite b (embedInl sf c) (embedInl sf d)
  | _, _, .caseOpt e n s => .caseOpt e (embedInl sf n) (embedInl sf s)
  | _, _, .caseSum e l r => .caseSum e (embedInl sf l) (embedInl sf r)
  | _, _, .sample s e => .sample (I := reSampI pqPrfMkIface sf) s e
  | _, _, .query g e => .query (I := reSampI pqPrfMkIface sf) (.inl g) e
  | _, _, .iter n e bd => .iter n e (embedInl sf bd)
  | _, _, .findM K l p => .findM K l (embedInl sf p)
  | _, _, .anyM K l p => .anyM K l (embedInl sf p)
  | _, _, .mapM K l f => .mapM K l (embedInl sf f)
  | _, _, .consumeFirstM K l p mk => .consumeFirstM K l (embedInl sf p) mk
  | _, _, .foldM K l z f => .foldM K l z (embedInl sf f)

private theorem embedInl_eq_embedPrim {Γ t} (c : Comp pqAtomicOps pqAuthPrimIface Γ t) :
    embedInl pqAuthPrimIface.smp.samp c = embedPrim msgKeyPrfOracle c := by
  induction c with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      dsimp only [embedInl, embedPrim]; rw [ih1, ih2]; rfl
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      dsimp only [embedInl, embedPrim]; rw [ih]; rfl

private theorem embedInl_reSampC (sf : SampFn pqAuthPrimIface)
    {Γ t} (c : Comp pqAtomicOps pqAuthPrimIface Γ t) :
    embedInl sf (reSampC sf c) = reSampC (I := pqPrfMkIface) sf (embedPrim msgKeyPrfOracle c) := by
  induction c with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      dsimp only [embedInl, reSampC, embedPrim]; rw [ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      dsimp only [embedInl, reSampC, embedPrim]; rw [ih]

private theorem gsupp_embedInl_eq (sf : SampFn pqAuthPrimIface)
    {A2 : AnsPred (reSampI pqPrfMkIface sf)} {A1 : AnsPred (reSampI pqAuthPrimIface sf)}
    (hA : ∀ g x y, A2 (.inl g) x y ↔ A1 g x y) :
    ∀ {Γ t} (c : Comp pqAtomicOps (reSampI pqAuthPrimIface sf) Γ t) (ρ : Env Γ),
      gsupp (reSampI pqPrfMkIface sf) A2 (wireEval (embedInl sf c) ρ) =
        gsupp (reSampI pqAuthPrimIface sf) A1 (wireEval c ρ) := by
  intro Γ t c; induction c with
  | ret _ => intro ρ; ext y; simp [embedInl, wireEval, gsupp]
  | sample _ _ =>
      intro ρ; dsimp only [embedInl, wireEval]
      exact (Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.LoweringPipe.gsupp_coins_eq_support_local _ _ _).trans
        (Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.LoweringPipe.gsupp_coins_eq_support_local _ _ _).symm
  | query g e =>
      intro ρ; ext y
      exact (gsupp_query_iff A2 (.inl g) (e.eval ρ) y).trans
        ((hA g (e.eval ρ) y).trans (gsupp_query_iff A1 g (e.eval ρ) y).symm)
  | bind _ _ ih1 ih2 => intro ρ; ext y; simp only [embedInl, wireEval, mem_gsupp_bind_iff, ih1, ih2]
  | ite _ _ _ ih1 ih2 => intro ρ; dsimp only [embedInl, wireEval]; split_ifs <;> [exact ih1 ρ; exact ih2 ρ]
  | caseOpt e _ _ ihn ihs => intro ρ; dsimp only [embedInl, wireEval]; cases e.eval ρ <;> [exact ihn ρ; exact ihs _]
  | caseSum e _ _ ihl ihr => intro ρ; dsimp only [embedInl, wireEval]; cases e.eval ρ <;> [exact ihl _; exact ihr _]
  | iter m e _ ih => intro ρ; exact gsupp_iterM_eq (fun a => ih (.cons a ρ)) m (e.eval ρ)
  | foldM K l z _ ih =>
      intro ρ; exact gsupp_foldML_eq (fun x a => ih (.cons x (.cons a ρ))) ((l.eval ρ).take K) (z.eval ρ)
  | findM K l _ ih =>
      intro ρ; dsimp only [embedInl, wireEval]; generalize (l.eval ρ).take K = xs
      induction xs with
      | nil => ext y; simp [gsupp, findML]
      | cons x xs ihs =>
          ext y; simp only [findML, mem_gsupp_bind_iff, ih]
          exact exists_congr fun b => and_congr Iff.rfl (by cases b <;> [exact Set.ext_iff.mp ihs y; simp [gsupp]])
  | anyM K l _ ih =>
      intro ρ; dsimp only [embedInl, wireEval]; generalize (l.eval ρ).take K = xs
      induction xs with
      | nil => ext y; simp [gsupp, anyML]
      | cons x xs ihs =>
          ext y; simp only [anyML, mem_gsupp_bind_iff, ih]
          exact exists_congr fun b => and_congr Iff.rfl (by cases b <;> [exact Set.ext_iff.mp ihs y; simp [gsupp]])
  | mapM K l _ ih =>
      intro ρ; dsimp only [embedInl, wireEval]; generalize (l.eval ρ).take K = xs
      induction xs with
      | nil => ext y; simp [gsupp, mapML]
      | cons x xs ihs =>
          ext y; simp only [mapML, mem_gsupp_bind_iff, ih, ihs]
          exact exists_congr fun _ => and_congr Iff.rfl (exists_congr fun _ => and_congr Iff.rfl (by simp [gsupp]))
  | consumeFirstM K l _ mk ih =>
      intro ρ; dsimp only [embedInl, wireEval]; generalize (l.eval ρ).take K = xs
      induction xs with
      | nil => ext y; simp [gsupp, consumeFirstML]
      | cons x xs ihs =>
          ext y; simp only [consumeFirstML, mem_gsupp_bind_iff, ih]
          refine exists_congr fun b => and_congr Iff.rfl ?_
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte, mem_gsupp_bind_iff, ihs]
            exact exists_congr fun _ => and_congr Iff.rfl (by simp [gsupp])
          · simp [gsupp]

private theorem gsupp_embedPrim_eq {A : AnsPred pqPrfMkIface} {Ap : AnsPred pqAuthPrimIface}
    (hA : ∀ t x y, A (.inl t) x y ↔ Ap t x y) {Γ t} (c : Comp pqAtomicOps pqAuthPrimIface Γ t) (ρ : Env Γ) :
    gsupp pqPrfMkIface A (wireEval (embedPrim msgKeyPrfOracle c) ρ) = gsupp pqAuthPrimIface Ap (wireEval c ρ) := by
  rw [← embedInl_eq_embedPrim]; exact gsupp_embedInl_eq pqAuthPrimIface.smp.samp hA c ρ

private theorem compQFit_embedInl_iff (sf : SampFn pqAuthPrimIface)
    {A2 : AnsPred (reSampI pqPrfMkIface sf)} {A1 : AnsPred (reSampI pqAuthPrimIface sf)}
    {Q2 : ∀ g : pqPrfMkIface.Tag, (pqPrfMkIface.dom g).denote → Prop}
    {Q1 : ∀ g : AuthPTag, g.dom.denote → Prop}
    (hA : ∀ g x y, A2 (.inl g) x y ↔ A1 g x y) (hQ : ∀ g x, Q2 (.inl g) x ↔ Q1 g x) :
    ∀ {Γ t} (c : Comp pqAtomicOps (reSampI pqAuthPrimIface sf) Γ t) (ρ : Env Γ),
      compQFit A2 Q2 (embedInl sf c) ρ ↔ compQFit A1 Q1 c ρ := by
  intro Γ t c; induction c with
  | ret _ | sample _ _ => intro _; exact Iff.rfl
  | query g e => intro ρ; exact hQ g (e.eval ρ)
  | bind c k ih1 ih2 =>
      intro ρ; exact and_congr (ih1 ρ) (forall_congr' fun x => by
        rw [gsupp_embedInl_eq sf hA]; exact imp_congr Iff.rfl (ih2 (.cons x ρ)))
  | ite _ _ _ ih1 ih2 => intro ρ; dsimp only [embedInl, compQFit]; split_ifs <;> [exact ih1 ρ; exact ih2 ρ]
  | caseOpt e _ _ ihn ihs => intro ρ; dsimp only [embedInl, compQFit]; cases e.eval ρ <;> [exact ihn ρ; exact ihs _]
  | caseSum e _ _ ihl ihr => intro ρ; dsimp only [embedInl, compQFit]; cases e.eval ρ <;> [exact ihl _; exact ihr _]
  | iter _ _ body ih =>
      intro ρ; exact forall_congr' fun j => imp_congr Iff.rfl (forall_congr' fun a => by
        rw [gsupp_iterM_eq (fun a' => gsupp_embedInl_eq sf hA body (.cons a' ρ))]
        exact imp_congr Iff.rfl (ih (.cons a ρ)))
  | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih =>
      intro ρ; exact forall_congr' fun x => imp_congr Iff.rfl (ih (.cons x ρ))
  | foldM _ _ _ f ih =>
      intro ρ; exact forall_congr' fun j => imp_congr Iff.rfl (forall_congr' fun x =>
        imp_congr Iff.rfl (forall_congr' fun a => by
          rw [gsupp_foldML_eq (fun x' a' => gsupp_embedInl_eq sf hA f (.cons x' (.cons a' ρ)))]
          exact imp_congr Iff.rfl (ih (.cons x (.cons a ρ)))))

private theorem compFitsW_of_embedPrim {w : ℕ} {A : AnsPred pqPrfMkIface} {Ap : AnsPred pqAuthPrimIface}
    (hA : ∀ t x y, A (.inl t) x y ↔ Ap t x y)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) :
    ∀ (ρ : Env Γ), compFitsW w sEnc A (embedPrim msgKeyPrfOracle c) ρ → compFitsW w sEnc Ap c ρ := by
  induction c with
  | ret _ | sample _ _ => intro _ h; exact h
  | query g e => intro ρ h; exact ⟨h.1, fun y hy => h.2 y ((hA g (e.eval ρ) y).2 hy)⟩
  | bind c k ih1 ih2 =>
      intro ρ h; exact ⟨ih1 ρ h.1, fun x hx =>
        let h2 := h.2 x (by rw [gsupp_embedPrim_eq hA]; exact hx)
        ⟨h2.1, ih2 (.cons x ρ) h2.2⟩⟩
  | ite b c d ih1 ih2 =>
      intro ρ h; refine ⟨h.1, ?_⟩; dsimp only [embedPrim, compFitsW] at h ⊢
      split_ifs at h ⊢ <;> [exact ih1 ρ h.2; exact ih2 ρ h.2]
  | caseOpt e n s ihn ihs =>
      intro ρ h; refine ⟨h.1, ?_⟩; dsimp only [embedPrim, compFitsW] at h ⊢
      cases he : e.eval ρ <;> rw [he] at h <;> [exact ihn ρ h.2; exact ihs _ h.2]
  | caseSum e l r ihl ihr =>
      intro ρ h; refine ⟨h.1, ?_⟩; dsimp only [embedPrim, compFitsW] at h ⊢
      cases he : e.eval ρ <;> rw [he] at h <;> [exact ihl _ h.2; exact ihr _ h.2]
  | iter m e body ih =>
      intro ρ h; refine ⟨h.1, h.2.1, fun j hj a ha => ?_⟩
      have h2 := h.2.2 j hj a (by rw [gsupp_iterM_eq (fun a' => gsupp_embedPrim_eq hA body (.cons a' ρ))]; exact ha)
      exact ⟨h2.1, ih (.cons a ρ) h2.2⟩
  | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih =>
      intro ρ h; exact ⟨h.1, h.2.1, fun x hx => ih (.cons x ρ) (h.2.2 x hx)⟩
  | consumeFirstM _ _ _ _ ih =>
      intro ρ h; exact ⟨h.1, h.2.1, fun x hx => ⟨ih (.cons x ρ) (h.2.2 x hx).1, (h.2.2 x hx).2⟩⟩
  | foldM _ _ _ f ih =>
      intro ρ h; refine ⟨h.1, h.2.1, h.2.2.1, fun j hj x hx a ha => ?_⟩
      have h2 := h.2.2.2 j hj x hx a
        (by rw [gsupp_foldML_eq (fun x' a' => gsupp_embedPrim_eq hA f (.cons x' (.cons a' ρ)))]; exact ha)
      exact ⟨h2.1, ih (.cons x (.cons a ρ)) h2.2⟩

private theorem dynX_le_of_embedPrim {A : AnsPred pqPrfMkIface} {Ap : AnsPred pqAuthPrimIface}
    {W : SiteD pqAtomicOps pqPrfMkIface} {Wp : SiteD pqAtomicOps pqAuthPrimIface}
    (hf : Wp.f = W.f) (hs : ∀ s x, Wp.s s x ≤ W.s s x) (hq : ∀ t x, Wp.q t x ≤ W.q (.inl t) x)
    (hA : ∀ t x y, A (.inl t) x y ↔ Ap t x y)
    (hFin : GsuppFiniteAll pqAuthPrimIface Ap)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) :
    ∀ (ρ : Env Γ), dynX Ap Wp c ρ ≤ dynX A W (embedPrim msgKeyPrfOracle c) ρ := by
  have hSupSet : ∀ (S₁ S₂ : Set ℕ), S₂.Finite → (∀ v ∈ S₁, ∃ w ∈ S₂, v ≤ w) → sSup S₁ ≤ sSup S₂ := by
    intro S₁ S₂ hF hSub
    by_cases hne : S₁.Nonempty
    · refine csSup_le hne fun v hv => ?_
      obtain ⟨w, hw, hle⟩ := hSub v hv
      exact hle.trans (le_csSup hF.bddAbove hw)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]; exact Nat.zero_le _
  induction c with
  | ret e => intro ρ; simp only [embedPrim, dynX, hf]; exact le_rfl
  | sample s e => intro ρ; simp only [embedPrim, dynX, hf]; exact Nat.add_le_add_left (hs s (e.eval ρ)) _
  | query g e => intro ρ; simp only [embedPrim, dynX, hf]; exact Nat.add_le_add_left (hq g (e.eval ρ)) _
  | bind c k ih1 ih2 =>
      intro ρ; simp only [embedPrim, dynX]
      refine Nat.add_le_add (ih1 ρ) (hSupSet _ _ ?_ ?_)
      · rw [gsupp_embedPrim_eq hA]; exact (hFin _).image _
      · rintro _ ⟨x, hx, rfl⟩
        exact ⟨_, ⟨x, by rw [gsupp_embedPrim_eq hA]; exact hx, rfl⟩, ih2 (.cons x ρ)⟩
  | ite b c d ih1 ih2 =>
      intro ρ; simp only [embedPrim, dynX, hf]; refine Nat.add_le_add_left ?_ _
      split_ifs <;> [exact ih1 ρ; exact ih2 ρ]
  | caseOpt e n s ihn ihs =>
      intro ρ; simp only [embedPrim, dynX, hf]; refine Nat.add_le_add_left ?_ _
      cases e.eval ρ <;> [exact ihn ρ; exact ihs _]
  | caseSum e l r ihl ihr =>
      intro ρ; simp only [embedPrim, dynX, hf]; refine Nat.add_le_add_left ?_ _
      cases e.eval ρ <;> [exact ihl _; exact ihr _]
  | iter m e body ih =>
      intro ρ; simp only [embedPrim, dynX, hf]
      refine Nat.add_le_add_left (Nat.mul_le_mul_left m (hSupSet _ _ ?_ ?_)) _
      · refine (((Set.finite_Iio m).biUnion fun k _ =>
          ((gsupp_iterM_eq (fun a => gsupp_embedPrim_eq hA body (.cons a ρ)) k (e.eval ρ)) ▸
            hFin (iterM (fun a => wireEval body (.cons a ρ)) k (e.eval ρ))).image
            (fun a => dynX A W (embedPrim msgKeyPrfOracle body) (.cons a ρ))).subset ?_)
        rintro v ⟨k, hk, a, ha, rfl⟩; exact Set.mem_biUnion (x := k) hk ⟨a, ha, rfl⟩
      · rintro v ⟨k, hk, a, ha, rfl⟩
        exact ⟨_, ⟨k, hk, a, by rw [gsupp_iterM_eq (fun a' => gsupp_embedPrim_eq hA body (.cons a' ρ))]; exact ha, rfl⟩,
          ih (.cons a ρ)⟩
  | findM K l p ih | anyM K l p ih | mapM K l p ih =>
      intro ρ; simp only [embedPrim, dynX, hf]
      exact Nat.add_le_add_left (loopX_mono K (l.eval ρ) _ _
        fun x _ => ih (.cons x ρ)) _
  | consumeFirstM K l p mk ih =>
      intro ρ; simp only [embedPrim, dynX, hf]
      exact Nat.add_le_add_left (loopX_mono K (l.eval ρ) _ _
        fun x _ => Nat.add_le_add_right (ih (.cons x ρ)) _) _
  | foldM K l z f ih =>
      intro ρ; simp only [embedPrim, dynX, hf]
      refine Nat.add_le_add_left (Nat.mul_le_mul_left K (hSupSet _ _ ?_ ?_)) _
      · refine (((Set.finite_Iio K).biUnion fun k _ =>
          (List.finite_toSet ((l.eval ρ).take K)).biUnion fun x _ =>
            ((gsupp_foldML_eq (fun x' a' => gsupp_embedPrim_eq hA f (.cons x' (.cons a' ρ)))
                ((l.eval ρ).take k) (z.eval ρ)) ▸
              hFin (foldML (fun x' a' => wireEval f (.cons x' (.cons a' ρ)))
                (z.eval ρ) ((l.eval ρ).take k))).image
              (fun a => dynX A W (embedPrim msgKeyPrfOracle f) (.cons x (.cons a ρ)))).subset ?_)
        rintro v ⟨k, hk, x, hx, a, ha, rfl⟩
        exact Set.mem_biUnion (x := k) hk (Set.mem_biUnion (x := x) hx ⟨a, ha, rfl⟩)
      · rintro v ⟨k, hk, x, hx, a, ha, rfl⟩
        exact ⟨_, ⟨k, hk, x, hx, a,
          by rw [gsupp_foldML_eq (fun x' a' => gsupp_embedPrim_eq hA f (.cons x' (.cons a' ρ)))]; exact ha, rfl⟩,
          ih (.cons x (.cons a ρ))⟩

private theorem gsuppFiniteAll_pqPrimRawAns_loc :
    GsuppFiniteAll pqAuthPrimIface pqPrimRawAns :=
  Computational.Proofs.WordRAM.Compile.GsuppFiniteA.gsupp_finite_of_ansFinite pqPrimRawAns fun g x =>
    Computational.Proofs.WordRAM.Compile.NativeAnsFinite.nativeAnsA_finite
      pqAuthPrimAnsBridge
      (auAuthPrimCapG authAnsCap g) g x

private theorem pqMkRawAns_inl_iff (g : AuthPTag) (x : g.dom.denote) (y : g.cod.denote) :
    pqMkRawAns (.inl g) x y ↔ pqPrimRawAns g x y := by
  rcases g with g | g <;> cases g <;> exact Iff.rfl

private theorem shortAnsAt_mk_inl_iff (g : AuthPTag) (x : g.dom.denote) (y : g.cod.denote) :
    ShortAnsAt (primSpec + prfMsgKeysSpec) pqChalAnsBudget
      (pqPrfMkAnsBridge.toQ (.inl g) x) (pqPrfMkAnsBridge.ansFwd (.inl g) x y) ↔
    ShortAnsAt primSpec pqPrimAnsBudget
      (pqAuthPrimAnsBridge.toQ g x) (pqAuthPrimAnsBridge.ansFwd g x y) := by
  unfold ShortAnsAt
  rw [pqPrfMkAnsBridge.sigma_split, pqAuthPrimAnsBridge.sigma_split,
    List.length_append, List.length_append]
  have hEnc : pqPrfMkAnsBridge.ansEnc (pqPrfMkAnsBridge.toQ (.inl g) x)
      (pqPrfMkAnsBridge.ansFwd (.inl g) x y) =
    pqAuthPrimAnsBridge.ansEnc (pqAuthPrimAnsBridge.toQ g x)
      (pqAuthPrimAnsBridge.ansFwd g x y) := rfl
  have hBud : pqChalAnsBudget (pqPrfMkAnsBridge.toQ (.inl g) x) =
      pqPrimAnsBudget (pqAuthPrimAnsBridge.toQ g x) := rfl
  rw [hEnc, hBud]; exact Nat.add_le_add_iff_left.trans Nat.add_le_add_iff_left.symm

private theorem pqMkShortRawAns_inl_iff (g : AuthPTag) (x : g.dom.denote) (y : g.cod.denote) :
    pqMkShortRawAns (.inl g) x y ↔ pqPrimShortRawAns g x y :=
  and_congr (shortAnsAt_mk_inl_iff g x y) (pqMkRawAns_inl_iff g x y)

private theorem compOkAt_of_embedPrim_mk_dom {w : ℕ}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) {ρ : Env Γ} {P : t.denote → Prop} {cap : ℕ}
    (h : CompOkAt pqPrfMkIface w pqMkRawAns
      (fun g x => AuthMkDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17) g x ∧ PrfMkDomSmall g x)
      (pqMkRawSiteDPlus w) (embedPrim msgKeyPrfOracle c) ρ P cap) :
    CompOkAt pqAuthPrimIface w pqPrimRawAns
      (fun g x => AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17) g x ∧ AuthPTagDomSmall g x)
      (pqPrimRawSiteDPlus w) c ρ P cap := by
  refine ⟨compFitsW_of_embedPrim pqMkRawAns_inl_iff c ρ h.1,
    fun y hy => h.2.1 y (by rw [gsupp_embedPrim_eq pqMkRawAns_inl_iff]; exact hy),
    (compQFit_embedInl_iff pqAuthPrimIface.smp.samp pqMkRawAns_inl_iff (fun _ _ => Iff.rfl) c ρ).1
      (by rw [embedInl_eq_embedPrim]; exact h.2.2.1), ?_⟩
  exact (dynX_le_of_embedPrim rfl (fun _ _ => le_rfl) (fun t' x' => by
    dsimp only [pqPrimRawSiteDPlus, pqMkRawSiteDPlus, pqPrimBitsQ, pqMkBitsQ, pqMkCanonExtra]
    have hEnc : BitCodec.encode (pqPrfMkAnsBridge.toQ (.inl t') x') =
        false :: BitCodec.encode (pqAuthPrimAnsBridge.toQ t' x') := rfl
    have hCap : auAuthPrimCapG authAnsCap t' = auPrfMkCapG authAnsCap (.inl t') := by
      rcases t' with t' | t' <;> cases t' <;> rfl
    rw [hEnc, List.length_cons, hCap]; omega) pqMkRawAns_inl_iff gsuppFiniteAll_pqPrimRawAns_loc c ρ).trans h.2.2.2

private theorem compQFit_of_embedPrim_mk_short {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) {ρ : Env Γ}
    (h : compQFit pqMkShortRawAns AuMkShortDom (embedPrim msgKeyPrfOracle c) ρ) :
    compQFit pqPrimShortRawAns AuShortPTag c ρ :=
  (compQFit_embedInl_iff pqAuthPrimIface.smp.samp pqMkShortRawAns_inl_iff (fun _ _ => Iff.rfl) c ρ).1
    (by rw [embedInl_eq_embedPrim]; exact h)

private theorem gsupp_of_embedPrim_mk_hon {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) {ρ : Env Γ} {P : t.denote → Prop}
    (h : ∀ y ∈ gsupp pqPrfMkIface HonestMkAnsR (wireEval (embedPrim msgKeyPrfOracle c) ρ), P y) :
    ∀ y ∈ gsupp pqAuthPrimIface HonestPrimAnsR (wireEval c ρ), P y :=
  fun y hy => h y (by rw [gsupp_embedPrim_eq (fun _ _ _ => Iff.rfl)]; exact hy)

private theorem embedPrim_canonAuthPrimC {Γ t} (c : Comp pqAtomicOps pqAuthPrimIface Γ t) :
    embedPrim msgKeyPrfOracle (canonAuthPrimC tightWidths c) =
      canonPrfMkC tightWidths (embedPrim msgKeyPrfOracle c) := by
  dsimp only [canonAuthPrimC, canonPrfMkC]
  induction c with
  | query g e =>
      simp only [mapQueryComp, embedPrim,
        canonPrfMkQuery]
      rcases g with g | g <;> cases g <;>
        (try dsimp only [canonAuthPTagQuery, embedPrim]; try split_ifs with h) <;>
        first | rfl | (rcases h with ⟨rfl, rfl⟩; rfl)
  | ret _ | sample _ _ => rfl
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      dsimp only [mapQueryComp, embedPrim]; rw [ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      dsimp only [mapQueryComp, embedPrim]; rw [ih]

private theorem compQPred_prfMk_embedPrim {Γ t} (c : Comp pqAtomicOps pqAuthPrimIface Γ t) :
    compQPred (prfMkTagInRangeB tightWidths) (embedPrim msgKeyPrfOracle c) =
      compQPred (authPTagInRangeB tightWidths) c := by
  induction c <;> simp [compQPred, embedPrim, prfMkTagInRangeB, *]

private theorem compQFit_canonAuthPrimC_reSamp_auShort {w : ℕ} (hw0 : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t)
    (hRng : compQPred (authPTagInRangeB tightWidths) c = true) {ρ : Env Γ}
    (hq : compQFit pqPrimShortRawAns AuShortPTag c ρ) :
    compQFit (I := kiPrJ w hw0) (pqPrimShortReSampAns w hw0) AuShortPTag
      (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths c)) ρ := by
  have hTo : compQFit pqMkShortRawAns AuMkShortDom (embedPrim msgKeyPrfOracle c) ρ := by
    rw [← embedInl_eq_embedPrim]
    exact (compQFit_embedInl_iff pqAuthPrimIface.smp.samp pqMkShortRawAns_inl_iff (fun _ _ => Iff.rfl) c ρ).2 hq
  have hRes := compQFit_canonPrfMkC_reSamp_short hw0 (embedPrim msgKeyPrfOracle c)
    (by rw [compQPred_prfMk_embedPrim]; exact hRng) hTo
  refine (compQFit_embedInl_iff (pqBaseSampFn w hw0) (A1 := pqPrimShortReSampAns w hw0)
    (A2 := pqMkShortReSampAns w hw0) (Q1 := AuShortPTag) (Q2 := AuMkShortDom)
    (fun g x y => pqMkShortRawAns_inl_iff g x y) (fun _ _ => Iff.rfl) _ ρ).1 ?_
  rw [embedInl_reSampC, embedPrim_canonAuthPrimC]; exact hRes

set_option linter.style.haveILetI false in
private theorem compQFit_ckShort_to_wire {w : ℕ} (hw0 : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps (kiPrJ w hw0) Γ t) (ρ : Env Γ)
    (h : compQFit (I := kiPrJ w hw0) (pqPrimShortReSampAns w hw0) AuShortPTag c ρ) :
    letI := (kiPrWS w hw0).domCodec
    letI := (kiPrWS w hw0).pairCodec
    compQFit (fun g x y => ShortAnsAt (wireSpec (kiPrJ w hw0))
        (pqPrimAnsBudget ∘ (kiPrWS w hw0).wireIso.toQ) ⟨g, x⟩ y ∧ auCkAns w hw0 g x y)
      AuCkShortDom c ρ :=
  letI := (kiPrWS w hw0).domCodec
  letI := (kiPrWS w hw0).pairCodec
  compQFit_mono_ans_dom (I := kiPrJ w hw0)
    (fun g x y ⟨hS, hA⟩ =>
      ⟨(shortAnsAt_wireIso_iff (kiPrWS w hw0).wireIso pqPrimAnsBudget ⟨g, x⟩
          (pqAuthPrimAnsBridge.ansFwd g x y)).mpr
        (by rw [show (kiPrWS w hw0).wireIso.ansBack ⟨g, x⟩
              (pqAuthPrimAnsBridge.ansFwd g x y) = y from
              pqAuthPrimAnsBridge.back_fwd g x y]
            exact hS), hA⟩)
    (fun _ _ hq => hq) c ρ h

set_option linter.style.haveILetI false in
private theorem compQFit_mkShort_to_wire {w : ℕ} (hw6 : 6 ≤ w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps (auMkJ w hw6) Γ t) (ρ : Env Γ)
    (h : compQFit (I := auMkJ w hw6) (pqMkShortReSampAns w (by omega)) AuMkShortDom c ρ) :
    letI := (auMkWS w hw6).domCodec
    letI := (auMkWS w hw6).pairCodec
    compQFit (fun g x y => ShortAnsAt (wireSpec (auMkJ w hw6))
        (pqChalAnsBudget ∘ (auMkWS w hw6).wireIso.toQ) ⟨g, x⟩ y ∧ auMkAns w (by omega) g x y)
      AuMkShortDom c ρ :=
  letI := (auMkWS w hw6).domCodec
  letI := (auMkWS w hw6).pairCodec
  compQFit_mono_ans_dom (I := auMkJ w hw6)
    (fun g x y ⟨hS, hA⟩ =>
      ⟨(shortAnsAt_wireIso_iff (auMkWS w hw6).wireIso pqChalAnsBudget ⟨g, x⟩
          (pqPrfMkAnsBridge.ansFwd g x y)).mpr
        (by rw [show (auMkWS w hw6).wireIso.ansBack ⟨g, x⟩
              (pqPrfMkAnsBridge.ansFwd g x y) = y from
              pqPrfMkAnsBridge.back_fwd g x y]
            exact hS), hA⟩)
    (fun _ _ hq => hq) c ρ h

/-! ### Shared Short-Path & Honest-Path Early-Return Lemmas -/

private def ShortPrimOK {Γ : List PT} {a : PT}
    (c : Comp pqxdhOps pqPrimIface Γ a) (ρ : Env (embedCtx Γ))
    (P : (embedTy a).denote → Prop) : Prop :=
  compQFit pqMkShortRawAns AuMkShortDom (mapComp tlPrfMk (liftPrimComp (C := _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle) c)) ρ ∧
  ∀ v ∈ gsupp pqPrfMkIface pqMkShortRawAns
      (wireEval (mapComp tlPrfMk (liftPrimComp (C := _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle) c)) ρ), P v

private theorem shortPrimOK_letV {Γ : List PT} {a b : PT} {e : Expr pqxdhOps Γ a}
    {k : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b}
    {ρ : Env (embedCtx Γ)} {P : (embedTy b).denote → Prop}
    (hk : ShortPrimOK (k .zero) (.cons ((mapExpr e).eval ρ) ρ) P) :
    ShortPrimOK (letV e k) ρ P :=
  ⟨⟨trivial, fun _ hx => (mem_gsupp_pure hx).symm ▸ hk.1⟩,
   fun v hv => by
     obtain ⟨x, hx, hv'⟩ := mem_gsupp_bind hv
     cases mem_gsupp_pure hx; exact hk.2 v hv'⟩

private theorem shortPrimOK_ite_true {Γ : List PT} {a : PT} {b : Expr pqxdhOps Γ .bool}
    {c d : Comp pqxdhOps pqPrimIface Γ a} {ρ : Env (embedCtx Γ)} {P : (embedTy a).denote → Prop}
    (hb : (mapExpr b).eval ρ = true) (hc : ShortPrimOK c ρ P) :
    ShortPrimOK (.ite b c d) ρ P := by
  refine ⟨?_, ?_⟩
  · dsimp only [liftPrimComp, mapComp, compQFit]; rw [hb]; exact hc.1
  · intro v hv; dsimp only [liftPrimComp, mapComp, wireEval] at hv; rw [hb] at hv; exact hc.2 v hv

private theorem shortPrimOK_ite_both {Γ : List PT} {a : PT} {b : Expr pqxdhOps Γ .bool}
    {c d : Comp pqxdhOps pqPrimIface Γ a} {ρ : Env (embedCtx Γ)} {P : (embedTy a).denote → Prop}
    (hc : ShortPrimOK c ρ P) (hd : ShortPrimOK d ρ P) :
    ShortPrimOK (.ite b c d) ρ P := by
  refine ⟨?_, ?_⟩
  · dsimp only [liftPrimComp, mapComp, compQFit]; split_ifs <;> [exact hc.1; exact hd.1]
  · intro v hv; dsimp only [liftPrimComp, mapComp, wireEval] at hv; split_ifs at hv <;> [exact hc.2 v hv; exact hd.2 v hv]

private theorem shortPrimOK_ret {Γ : List PT} {a : PT} {e : Expr pqxdhOps Γ a}
    {ρ : Env (embedCtx Γ)} {P : (embedTy a).denote → Prop} (h : P ((mapExpr e).eval ρ)) :
    ShortPrimOK (.ret e) ρ P :=
  ⟨trivial, fun _ hv => (mem_gsupp_pure hv).symm ▸ h⟩

private theorem prepareAuthM5RecvHC_short_ne32 (checkAuth : Bool) (S : Setup) (K_on : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ]
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ recvQTy) (sh : Var Γ₃ idealShadowTy)
    (ρ : Env (embedCtx Δ))
    (hne : ¬((ρ.get (embedVar (Ext.wk x))).2.2.2.1.1.length = 32 ∧
      (ρ.get (embedVar (Ext.wk x))).2.2.2.1.2.1.length = 32 ∧
      (ρ.get (embedVar (Ext.wk x))).2.2.2.2.1.length = 32)) :
    ShortPrimOK (prepareAuthM5RecvHC checkAuth S K_on opk mst x sh) ρ (fun p? => p? = none) := by
  have hFalse : ∀ (b1 b2 b3 : Bool) (h1 h2 e1 : Bytes),
      ¬(h1.length = 32 ∧ h2.length = 32 ∧ e1.length = 32) →
      (!(((((b1 && b2) && b3) && decide (h1.length = 32)) && decide (h2.length = 32)) &&
        decide (e1.length = 32))) = true := by
    intro _ _ _ h1 h2 e1 h
    by_cases c1 : h1.length = 32
    · by_cases c2 : h2.length = 32
      · simp [decide_eq_false (fun c3 => h ⟨c1, c2, c3⟩)]
      · simp [decide_eq_false c2]
    · simp [decide_eq_false c1]
  unfold prepareAuthM5RecvHC
  refine shortPrimOK_letV (shortPrimOK_letV ?_)
  cases checkAuth
  · rw [ite_eq_right Bool.false_ne_true]; dsimp only [id]
    exact shortPrimOK_letV (shortPrimOK_letV (shortPrimOK_letV
      (shortPrimOK_ite_true (hFalse _ _ _ _ _ _ hne) (shortPrimOK_ret rfl))))
  · rw [ite_eq_left rfl]
    exact shortPrimOK_ite_both (shortPrimOK_ret rfl)
      (shortPrimOK_letV (shortPrimOK_letV (shortPrimOK_letV
        (shortPrimOK_ite_true (hFalse _ _ _ _ _ _ hne) (shortPrimOK_ret rfl)))))

private def ShortMkOK {Γ : List PT} {a : PT}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Γ a)
    (ρ : Env (embedCtx Γ)) : Prop :=
  compQFit pqMkShortRawAns AuMkShortDom (mapComp tlPrfMk c) ρ

private theorem shortMkOK_letV {Γ : List PT} {a b : PT} {e : Expr pqxdhOps Γ a}
    {k : Var (a :: Γ) a → Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface (a :: Γ) b}
    {ρ : Env (embedCtx Γ)} (hk : ShortMkOK (k .zero) (.cons ((mapExpr e).eval ρ) ρ)) :
    ShortMkOK (letV e k) ρ :=
  ⟨trivial, fun _ hx => (mem_gsupp_pure hx).symm ▸ hk⟩

private theorem shortMkOK_bind_prim_none {Γ : List PT} {a b : PT}
    {p : Comp pqxdhOps pqPrimIface Γ (.opt a)}
    {n : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface (.opt a :: Γ) b}
    {s : Var (a :: .opt a :: Γ) a → Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface (a :: .opt a :: Γ) b}
    {ρ : Env (embedCtx Γ)}
    (hp : ShortPrimOK p ρ (fun x => x = none)) (hn : ShortMkOK n (.cons (t := embedTy (.opt a)) none ρ)) :
    ShortMkOK (bindV (liftPrimComp p) fun p? => caseOptV (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v p?) n s) ρ := by
  refine ⟨hp.1, fun p? hp? => ?_⟩
  have hpN := hp.2 p? hp?
  dsimp only [mapComp, compQFit, Expr.eval, Env.get, mapExpr, embedVar]
  rw [hpN]; exact hn

private theorem shortMkOK_ret {Γ : List PT} {a : PT} {e : Expr pqxdhOps Γ a} {ρ : Env (embedCtx Γ)} :
    ShortMkOK (.ret e) ρ := trivial

private theorem shortPrim_letV_mk {Γ : List PT} {a b : PT} {e : Expr pqxdhOps Γ a}
    {k : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b}
    {ρ : Env (embedCtx Γ)}
    (hk : ShortMkOK (liftPrimComp (C := _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle) (k .zero))
      (.cons ((mapExpr e).eval ρ) ρ)) :
    ShortMkOK (liftPrimComp (C := _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle) (letV e k)) ρ :=
  ⟨trivial, fun _ hx => (mem_gsupp_pure hx).symm ▸ hk⟩

private theorem shortPrim_bind_none {Γ : List PT} {a b : PT}
    {p : Comp pqxdhOps pqPrimIface Γ (.opt a)}
    {n : Comp pqxdhOps pqPrimIface (.opt a :: Γ) b}
    {s : Var (a :: .opt a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: .opt a :: Γ) b}
    {ρ : Env (embedCtx Γ)}
    (hp : ShortPrimOK p ρ (fun x => x = none))
    (hn : ShortMkOK (liftPrimComp (C := _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle) n)
      (.cons (t := embedTy (.opt a)) none ρ)) :
    ShortMkOK (liftPrimComp (C := _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle)
      (bindV p fun p? => caseOptV (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v p?) n s)) ρ := by
  refine ⟨hp.1, fun p? hp? => ?_⟩
  have hpN := hp.2 p? hp?
  dsimp only [liftPrimComp, mapComp, compQFit, Expr.eval, Env.get, mapExpr, embedVar]
  rw [hpN]; exact hn

private def HonPrimOK {Γ : List PT} {a : PT}
    (c : Comp pqxdhOps pqPrimIface Γ a) (ρ : Env (embedCtx Γ))
    (P : (embedTy a).denote → Prop) : Prop :=
  ∀ v ∈ gsupp pqAuthPrimIface HonestPrimAnsR (wireEval (mapComp tlAuthPrim c) ρ), P v

private theorem honPrimOK_letV {Γ : List PT} {a b : PT} {e : Expr pqxdhOps Γ a}
    {k : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b}
    {ρ : Env (embedCtx Γ)} {P : (embedTy b).denote → Prop}
    (hk : HonPrimOK (k .zero) (.cons ((mapExpr e).eval ρ) ρ) P) :
    HonPrimOK (letV e k) ρ P := fun v hv => by
  obtain ⟨_, h1, hv'⟩ := mem_gsupp_bind hv; cases mem_gsupp_pure h1; exact hk v hv'

private theorem honPrimOK_ite_true {Γ : List PT} {a : PT} {b : Expr pqxdhOps Γ .bool}
    {c d : Comp pqxdhOps pqPrimIface Γ a} {ρ : Env (embedCtx Γ)} {P : (embedTy a).denote → Prop}
    (hb : (mapExpr b).eval ρ = true) (hc : HonPrimOK c ρ P) :
    HonPrimOK (.ite b c d) ρ P := fun v hv => by
  dsimp only [mapComp, wireEval] at hv; rw [hb] at hv; exact hc v hv

private theorem honPrimOK_ite_both {Γ : List PT} {a : PT} {b : Expr pqxdhOps Γ .bool}
    {c d : Comp pqxdhOps pqPrimIface Γ a} {ρ : Env (embedCtx Γ)} {P : (embedTy a).denote → Prop}
    (hc : HonPrimOK c ρ P) (hd : HonPrimOK d ρ P) :
    HonPrimOK (.ite b c d) ρ P := fun v hv => by
  dsimp only [mapComp, wireEval] at hv; split_ifs at hv <;> [exact hc v hv; exact hd v hv]

private theorem honPrimOK_ret {Γ : List PT} {a : PT} {e : Expr pqxdhOps Γ a}
    {ρ : Env (embedCtx Γ)} {P : (embedTy a).denote → Prop} (h : P ((mapExpr e).eval ρ)) :
    HonPrimOK (.ret e) ρ P := fun _ hv => (mem_gsupp_pure hv).symm ▸ h

private theorem prepareAuthM5SendHC_hon_neLen (checkAuth : Bool) (S : Setup) (K_on K_ro : ℕ)
    (opk : Bool) {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (skip : Expr pqxdhOps Δ .bool) (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ sendQTy)
    (ρ : Env (embedCtx Δ))
    (hne : (ρ.get (embedVar (Ext.wk x))).2.2.2.1.length ≠
      (ρ.get (embedVar (Ext.wk x))).2.2.2.2.length) :
    HonPrimOK (prepareAuthM5SendHC checkAuth S K_on K_ro opk skip mst x) ρ (fun v => v = none) := by
  have hD : ∀ (m0 m1 : Bytes), m0.length ≠ m1.length → (!decide (m0.length = m1.length)) = true :=
    fun _ _ h => by simp [decide_eq_false h]
  unfold prepareAuthM5SendHC
  refine honPrimOK_letV (honPrimOK_letV ?_)
  cases checkAuth
  · rw [ite_eq_right Bool.false_ne_true]; dsimp only [id]
    exact honPrimOK_letV (honPrimOK_letV (honPrimOK_letV (honPrimOK_letV (honPrimOK_letV (honPrimOK_letV
      (honPrimOK_ite_true (hD _ _ hne) (honPrimOK_ret rfl)))))))
  · rw [ite_eq_left rfl]
    exact honPrimOK_ite_both (honPrimOK_ret rfl)
      (honPrimOK_letV (honPrimOK_letV (honPrimOK_letV (honPrimOK_letV (honPrimOK_letV (honPrimOK_letV
        (honPrimOK_ite_true (hD _ _ hne) (honPrimOK_ret rfl))))))))

private theorem prepareAuthM5SendHC_hon_neLen_of_mem (checkAuth : Bool) (S : Setup) (K_on K_ro : ℕ)
    (opk : Bool) {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (skip : Expr pqxdhOps Δ .bool) (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ sendQTy)
    (ρ : Env (embedCtx Δ)) {p? : (embedTy (.opt _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.preparedM5SendTy)).denote}
    (hp? : p? ∈ gsupp pqAuthPrimIface HonestPrimAnsR
      (wireEval (mapComp tlAuthPrim (prepareAuthM5SendHC checkAuth S K_on K_ro opk skip mst x)) ρ))
    (hne : (ρ.get (embedVar (Ext.wk x))).2.2.2.1.length ≠
      (ρ.get (embedVar (Ext.wk x))).2.2.2.2.length) :
    p? = none :=
  prepareAuthM5SendHC_hon_neLen checkAuth S K_on K_ro opk skip mst x ρ hne p? hp?

private theorem prepareAuthM5SendHC_honMk_neLen_of_mem (checkAuth : Bool) (S : Setup) (K_on K_ro : ℕ)
    (opk : Bool) {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (skip : Expr pqxdhOps Δ .bool) (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ sendQTy)
    (ρ : Env (embedCtx Δ))
    {p? : (embedTy (.opt _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.preparedM5SendTy)).denote}
    (hp? : p? ∈ gsupp pqPrfMkIface HonestMkAnsR
      (wireEval (mapComp tlPrfMk (liftPrimComp (C := _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle)
        (prepareAuthM5SendHC checkAuth S K_on K_ro opk skip mst x))) ρ))
    (hne : (ρ.get (embedVar (Ext.wk x))).2.2.2.1.length ≠
      (ρ.get (embedVar (Ext.wk x))).2.2.2.2.length) :
    p? = none := by
  rw [mapComp_tlPrfMk_liftPrimComp] at hp?
  rw [gsupp_embedPrim_eq (fun _ _ _ => Iff.rfl)] at hp?
  exact prepareAuthM5SendHC_hon_neLen_of_mem checkAuth S K_on K_ro opk skip mst x ρ hp? hne

end SharedBase

/-! ## §1b. Direct `pqxdhOps` Evaluators (`PqEvalDirect`) -/

section PqEvalDirect
open _root_.SignalPqxdh.LegacyCosted (PSamp PTag)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeDomain (pqOpEval)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeExpr (evalExprR exprLoopCaps popTag)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeArms (exprLitsLeB)

private def mkToPrimHooks (H : RIfHooks pqPrfMkIface) : RIfHooks pqAuthPrimIface where
  qryEval t sa := H.qryEval (.inl t) sa
  smpEval s a := H.smpEval s a

private theorem evalCompR_embedPrim (H : RIfHooks pqPrfMkIface) (litNat : Bool) :
    ∀ {Γ t} (ts : List FuelTag) (ε : REnv Γ) (c : Comp pqAtomicOps pqAuthPrimIface Γ t),
      evalCompR pqPrfMkIface H litNat ts ε (embedPrim msgKeyPrfOracle c) =
        evalCompR pqAuthPrimIface (mkToPrimHooks H) litNat ts ε c
  | _, _, _, _, .ret _ | _, _, _, _, .sample _ _ | _, _, _, _, .query _ _ => rfl
  | _, _, ts, ε, .bind c k => by
      dsimp only [embedPrim, evalCompR, bind, Option.bind]
      rw [evalCompR_embedPrim H litNat ts ε c]
      cases evalCompR pqAuthPrimIface (mkToPrimHooks H) litNat ts ε c with
      | none => rfl
      | some p =>
          rcases p with ⟨sc, wc, ts1⟩
          dsimp only [Option.bind]
          rw [evalCompR_embedPrim H litNat ts1 (.cons sc ε) k]
  | _, _, ts, ε, .ite b c d => by
      dsimp only [embedPrim, evalCompR, bind, Option.bind]
      cases evalExprR litNat ts ε b with
      | none => rfl
      | some pb =>
          rcases pb with ⟨sb, wb, ts1⟩
          dsimp only [Option.bind]
          rw [evalCompR_embedPrim H litNat ts1 ε c]
          cases evalCompR pqAuthPrimIface (mkToPrimHooks H) litNat ts1 ε c with
          | none => rfl
          | some pc =>
              rcases pc with ⟨sc, wc, ts2⟩
              dsimp only [Option.bind]
              rw [evalCompR_embedPrim H litNat ts2 ε d]
  | _, _, ts, ε, .caseOpt e n s => by
      dsimp only [embedPrim, evalCompR, bind, Option.bind]
      cases evalExprR litNat ts ε e with
      | none => rfl
      | some pe =>
          rcases pe with ⟨⟨tg, ae⟩, we, ts1⟩
          dsimp only [Option.bind]
          rw [evalCompR_embedPrim H litNat ts1 ε n]
          cases evalCompR pqAuthPrimIface (mkToPrimHooks H) litNat ts1 ε n with
          | none => rfl
          | some pn =>
              rcases pn with ⟨sn, wn, ts2⟩
              dsimp only [Option.bind]
              rw [evalCompR_embedPrim H litNat ts2 (.cons ae ε) s]
  | _, _, ts, ε, .caseSum e l r => by
      dsimp only [embedPrim, evalCompR, bind, Option.bind]
      cases evalExprR litNat ts ε e with
      | none => rfl
      | some pe =>
          rcases pe with ⟨⟨tg, al, ar⟩, we, ts1⟩
          dsimp only [Option.bind]
          rw [evalCompR_embedPrim H litNat ts1 (.cons al ε) l]
          cases evalCompR pqAuthPrimIface (mkToPrimHooks H) litNat ts1 (.cons al ε) l with
          | none => rfl
          | some pl =>
              rcases pl with ⟨sl, wl, ts2⟩
              dsimp only [Option.bind]
              rw [evalCompR_embedPrim H litNat ts2 (.cons ar ε) r]
  | _, _, ts, ε, .iter _ e bd => by
      dsimp only [embedPrim, evalCompR, bind, Option.bind]
      cases popTag ts with
      | none => rfl
      | some pt =>
          rcases pt with ⟨tg, ts0⟩
          dsimp only [Option.bind]
          cases evalExprR litNat ts0 ε e with
          | none => rfl
          | some pe =>
              rcases pe with ⟨se, we, ts1⟩
              dsimp only [Option.bind]
              have hB : ∀ x, evalCompR pqPrfMkIface H litNat ts1 (.cons x ε) (embedPrim msgKeyPrfOracle bd) =
                  evalCompR pqAuthPrimIface (mkToPrimHooks H) litNat ts1 (.cons x ε) bd := fun x =>
                evalCompR_embedPrim H litNat ts1 (.cons x ε) bd
              rw [hB se]
              cases evalCompR pqAuthPrimIface (mkToPrimHooks H) litNat ts1 (.cons se ε) bd with
              | none => rfl
              | some pb1 =>
                  rcases pb1 with ⟨sb1, wb1, ts2⟩
                  dsimp only [Option.bind]
                  by_cases h1 : RShp.le _ sb1 se = true
                  · simp only [h1, ↓reduceIte]
                  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
                    rw [hB (RShp.join _ se sb1)]
                    cases evalCompR pqAuthPrimIface (mkToPrimHooks H) litNat ts1 (.cons (RShp.join _ se sb1) ε) bd with
                    | none => rfl
                    | some pb2 =>
                        rcases pb2 with ⟨sb2, wb2, ts3⟩
                        dsimp only [Option.bind]
                        by_cases h2 : RShp.le _ sb2 (RShp.join _ se sb1) = true
                        · simp only [h2, ↓reduceIte]
                        · simp only [h2, Bool.false_eq_true, ↓reduceIte]
                          cases ε.noI with
                          | false => rfl
                          | true => simp only [↓reduceIte]; rw [hB (RShp.bumpI 2 _ (RShp.join _ se sb1))]
  | _, _, ts, ε, .findM _ l p | _, _, ts, ε, .anyM _ l p | _, _, ts, ε, .mapM _ l p => by
      dsimp only [embedPrim, evalCompR, bind, Option.bind]
      cases popTag ts with
      | none => rfl
      | some pt =>
          rcases pt with ⟨tg, ts0⟩
          dsimp only [Option.bind]
          cases evalExprR litNat ts0 ε l with
          | none => rfl
          | some pl =>
              rcases pl with ⟨⟨ll, sl⟩, wl, ts1⟩
              dsimp only [Option.bind]
              rw [evalCompR_embedPrim H litNat ts1 (.cons sl ε) p]
  | _, _, ts, ε, .consumeFirstM _ l p mk => by
      dsimp only [embedPrim, evalCompR, bind, Option.bind]
      cases popTag ts with
      | none => rfl
      | some pt =>
          rcases pt with ⟨tg, ts0⟩
          dsimp only [Option.bind]
          cases evalExprR litNat ts0 ε l with
          | none => rfl
          | some pl =>
              rcases pl with ⟨⟨ll, sl⟩, wl, ts1⟩
              dsimp only [Option.bind]
              have hP : ∀ x, evalCompR pqPrfMkIface H litNat ts1 (.cons x ε) (embedPrim msgKeyPrfOracle p) =
                  evalCompR pqAuthPrimIface (mkToPrimHooks H) litNat ts1 (.cons x ε) p := fun x =>
                evalCompR_embedPrim H litNat ts1 (.cons x ε) p
              rw [hP sl]
              cases evalCompR pqAuthPrimIface (mkToPrimHooks H) litNat ts1 (.cons sl ε) p with
              | none => rfl
              | some pp =>
                  rcases pp with ⟨sp, wp, ts2⟩
                  dsimp only [Option.bind]
                  cases evalExprR litNat ts2 (.cons sl ε) mk with
                  | none => rfl
                  | some pm =>
                      rcases pm with ⟨sm, wm, ts3⟩
                      dsimp only [Option.bind]
                      by_cases h1 : RShp.le _ sm sl = true
                      · simp only [h1, ↓reduceIte]
                      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
                        rw [hP (RShp.join _ sl sm)]
  | _, _, ts, ε, .foldM _ l z f => by
      dsimp only [embedPrim, evalCompR, bind, Option.bind]
      cases popTag ts with
      | none => rfl
      | some pt =>
          rcases pt with ⟨tg, ts0⟩
          dsimp only [Option.bind]
          cases evalExprR litNat ts0 ε l with
          | none => rfl
          | some pl =>
              rcases pl with ⟨⟨ll, sl⟩, wl, ts1⟩
              dsimp only [Option.bind]
              cases evalExprR litNat ts1 ε z with
              | none => rfl
              | some pz =>
                  rcases pz with ⟨sz, wz, ts2⟩
                  dsimp only [Option.bind]
                  have hF : ∀ x, evalCompR pqPrfMkIface H litNat ts2 (.cons sl (.cons x ε)) (embedPrim msgKeyPrfOracle f) =
                      evalCompR pqAuthPrimIface (mkToPrimHooks H) litNat ts2 (.cons sl (.cons x ε)) f := fun x =>
                    evalCompR_embedPrim H litNat ts2 (.cons sl (.cons x ε)) f
                  rw [hF sz]
                  cases evalCompR pqAuthPrimIface (mkToPrimHooks H) litNat ts2 (.cons sl (.cons sz ε)) f with
                  | none => rfl
                  | some pf1 =>
                      rcases pf1 with ⟨sf1, wf1, ts3⟩
                      dsimp only [Option.bind]
                      by_cases h1 : RShp.le _ sf1 sz = true
                      · simp only [h1, ↓reduceIte]
                      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
                        rw [hF (RShp.join _ sz sf1)]
                        cases evalCompR pqAuthPrimIface (mkToPrimHooks H) litNat ts2 (.cons sl (.cons (RShp.join _ sz sf1) ε)) f with
                        | none => rfl
                        | some pf2 =>
                            rcases pf2 with ⟨sf2, wf2, ts4⟩
                            dsimp only [Option.bind]
                            by_cases h2 : RShp.le _ sf2 (RShp.join _ sz sf1) = true
                            · simp only [h2, ↓reduceIte]
                            · simp only [h2, Bool.false_eq_true, ↓reduceIte]
                              cases (REnv.cons sl ε).noI with
                              | false => rfl
                              | true => simp only [↓reduceIte]; rw [hF (RShp.bumpI 2 _ (RShp.join _ sz sf1))]

private def exprLoopCapsPq : ∀ {Γ t}, Expr pqxdhOps Γ t → List ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => []
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .op _ a
  | _, _, .len a | _, _, .tconst a => exprLoopCapsPq a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b =>
      exprLoopCapsPq a ++ exprLoopCapsPq b
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b =>
      exprLoopCapsPq c ++ exprLoopCapsPq a ++ exprLoopCapsPq b
  | _, _, .appendL K a b | _, _, .findB K a b | _, _, .anyB K a b | _, _, .mapB K a b =>
      K :: (exprLoopCapsPq a ++ exprLoopCapsPq b)
  | _, _, .foldrB K l z f => K :: (exprLoopCapsPq l ++ exprLoopCapsPq z ++ exprLoopCapsPq f)

private theorem exprLoopCaps_mapOpExpr {Γ} : (o : pqxdhOps.Op) →
    (e' : Expr pqAtomicOps Γ (embedTy (pqxdhOps.dom o))) →
    exprLoopCaps (Computational.Proofs.SignalPqxdh.AtomicLift.mapOpExpr o e') = exprLoopCaps e'
  | .inl (.lit _ _), _ | .inl (.cat _ _), _ | .inl (.cons _ _), _ | .inl (.widen _ _), _
  | .inl (.takeK _ _), _ | .inl (.take _), _ | .inl (.drop _), _ | .inl (.len _), _
  | .inl (.eq _ _), _ | .inl .varint, _ | .inr (.lit _), _ | .inr .ofNat, _
  | .inr .toNat, _ | .inr .eq, _ => rfl

private theorem exprLoopCaps_mapExpr : ∀ {Γ t} (e : Expr pqxdhOps Γ t),
    exprLoopCaps (mapExpr e) = exprLoopCapsPq e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a =>
      exprLoopCaps_mapExpr a
  | _, _, .op o a => (exprLoopCaps_mapOpExpr o (mapExpr a)).trans (exprLoopCaps_mapExpr a)
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b => by
      simp only [mapExpr, exprLoopCaps, exprLoopCapsPq, exprLoopCaps_mapExpr a, exprLoopCaps_mapExpr b]
  | _, _, .appendL _ a b | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b => by
      simp only [mapExpr, exprLoopCaps, exprLoopCapsPq, exprLoopCaps_mapExpr a, exprLoopCaps_mapExpr b]
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b
  | _, _, .foldrB _ c a b => by
      simp only [mapExpr, exprLoopCaps, exprLoopCapsPq, exprLoopCaps_mapExpr c,
        exprLoopCaps_mapExpr a, exprLoopCaps_mapExpr b]

private def compLoopCapsPq {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} :
    ∀ {Γ t}, Comp pqxdhOps I Γ t → List ℕ
  | _, _, .ret e | _, _, .query _ e => exprLoopCapsPq e
  | _, _, .sample _ _ => []
  | _, _, .bind c k => compLoopCapsPq c ++ compLoopCapsPq k
  | _, _, .ite e c d | _, _, .caseOpt e c d | _, _, .caseSum e c d =>
      exprLoopCapsPq e ++ compLoopCapsPq c ++ compLoopCapsPq d
  | _, _, .iter K e bd | _, _, .findM K e bd | _, _, .anyM K e bd | _, _, .mapM K e bd =>
      K :: (exprLoopCapsPq e ++ compLoopCapsPq bd)
  | _, _, .consumeFirstM K l p mk => K :: (exprLoopCapsPq l ++ compLoopCapsPq p ++ exprLoopCapsPq mk)
  | _, _, .foldM K l z f => K :: (exprLoopCapsPq l ++ exprLoopCapsPq z ++ compLoopCapsPq f)

private theorem compLoopCaps_mapComp {ι : Type} {T : OracleSpec ι}
    {I : Iface pqSig T} {A : AtomicIface T} (tl : TagLift I A)
    (hS : ∀ {Γ} (s : I.smp.Samp) (u : Expr pqxdhOps Γ (I.smp.sDom s)),
      compLoopCaps A.toIface (mapComp tl (.sample s u)) = [])
    (hQ : ∀ {Γ} (g : I.Tag) (e : Expr pqxdhOps Γ (I.dom g)),
      compLoopCaps A.toIface (mapComp tl (.query g e)) = exprLoopCapsPq e) :
    ∀ {Γ t} (c : Comp pqxdhOps I Γ t), compLoopCaps A.toIface (mapComp tl c) = compLoopCapsPq c
  | _, _, .ret e => exprLoopCaps_mapExpr e
  | _, _, .sample s u => hS s u
  | _, _, .query g e => hQ g e
  | _, _, .bind c k => by
      simp only [mapComp, compLoopCaps, compLoopCapsPq,
        compLoopCaps_mapComp tl hS hQ c, compLoopCaps_mapComp tl hS hQ k]
  | _, _, .ite e c d | _, _, .caseOpt e c d | _, _, .caseSum e c d => by
      simp only [mapComp, compLoopCaps, compLoopCapsPq, exprLoopCaps_mapExpr e,
        compLoopCaps_mapComp tl hS hQ c, compLoopCaps_mapComp tl hS hQ d]
  | _, _, .iter _ e bd | _, _, .findM _ e bd | _, _, .anyM _ e bd | _, _, .mapM _ e bd => by
      simp only [mapComp, compLoopCaps, compLoopCapsPq, exprLoopCaps_mapExpr e,
        compLoopCaps_mapComp tl hS hQ bd]
  | _, _, .consumeFirstM _ l p mk => by
      simp only [mapComp, compLoopCaps, compLoopCapsPq, exprLoopCaps_mapExpr l,
        compLoopCaps_mapComp tl hS hQ p, exprLoopCaps_mapExpr mk]
  | _, _, .foldM _ l z f => by
      simp only [mapComp, compLoopCaps, compLoopCapsPq, exprLoopCaps_mapExpr l,
        exprLoopCaps_mapExpr z, compLoopCaps_mapComp tl hS hQ f]

private theorem compLoopCaps_mapPrim {Γ t} (c : Comp pqxdhOps pqPrimIface Γ t) :
    compLoopCaps pqAuthPrimIface (mapComp tlAuthPrim c) = compLoopCapsPq c :=
  compLoopCaps_mapComp tlAuthPrim (fun s _ => by cases s <;> rfl)
    (fun g e => by cases g <;> exact exprLoopCaps_mapExpr e) c

private theorem compLoopCaps_mapMk {Γ t} (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Γ t) :
    compLoopCaps pqPrfMkIface (mapComp tlPrfMk c) = compLoopCapsPq c :=
  compLoopCaps_mapComp tlPrfMk (fun s _ => by cases s <;> rfl)
    (fun g e => by cases g with | inl t => cases t <;> exact exprLoopCaps_mapExpr e | inr _ => exact exprLoopCaps_mapExpr e) c

private def exprLitsLeBPq (B : ℕ) : ∀ {Γ t}, Expr pqxdhOps Γ t → Bool
  | _, _, .nat n => decide (n ≤ B)
  | _, _, .mulK k a => decide (k ≤ 1024) && exprLitsLeBPq B a
  | _, _, .divK k a | _, _, .modK k a => decide (k ≤ B) && exprLitsLeBPq B a
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil => true
  | _, _, .not a | _, _, .some a | _, _, .inl a | _, _, .inr a | _, _, .fst a | _, _, .snd a
  | _, _, .len a | _, _, .op _ a | _, _, .tconst a => exprLitsLeBPq B a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b
  | _, _, .appendL _ a b | _, _, .findB _ a b | _, _, .anyB _ a b
  | _, _, .mapB _ a b => exprLitsLeBPq B a && exprLitsLeBPq B b
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b
  | _, _, .foldrB _ c a b => exprLitsLeBPq B c && exprLitsLeBPq B a && exprLitsLeBPq B b

private theorem exprLitsLeB_mapOpExpr (B : ℕ) {Γ} : (o : pqxdhOps.Op) →
    (e' : Expr pqAtomicOps Γ (embedTy (pqxdhOps.dom o))) →
    exprLitsLeB B (Computational.Proofs.SignalPqxdh.AtomicLift.mapOpExpr o e') = exprLitsLeB B e'
  | .inl (.lit _ _), _ | .inl (.cat _ _), _ | .inl (.cons _ _), _ | .inl (.widen _ _), _
  | .inl (.takeK _ _), _ | .inl (.take _), _ | .inl (.drop _), _ | .inl (.len _), _
  | .inl (.eq _ _), _ | .inl .varint, _ | .inr (.lit _), _ | .inr .ofNat, _
  | .inr .toNat, _ | .inr .eq, _ => rfl

private theorem exprLitsLeB_mapExpr (B : ℕ) : ∀ {Γ t} (e : Expr pqxdhOps Γ t),
    exprLitsLeB B (mapExpr e) = exprLitsLeBPq B e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .not a | _, _, .some a | _, _, .inl a | _, _, .inr a | _, _, .fst a | _, _, .snd a
  | _, _, .len a | _, _, .tconst a => exprLitsLeB_mapExpr B a
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a => by
      simp only [mapExpr, exprLitsLeB, exprLitsLeBPq, exprLitsLeB_mapExpr B a]
  | _, _, .op o a => (exprLitsLeB_mapOpExpr B o (mapExpr a)).trans (exprLitsLeB_mapExpr B a)
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b
  | _, _, .appendL _ a b | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b => by
      simp only [mapExpr, exprLitsLeB, exprLitsLeBPq, exprLitsLeB_mapExpr B a, exprLitsLeB_mapExpr B b]
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b
  | _, _, .foldrB _ c a b => by
      simp only [mapExpr, exprLitsLeB, exprLitsLeBPq, exprLitsLeB_mapExpr B c,
        exprLitsLeB_mapExpr B a, exprLitsLeB_mapExpr B b]

private def compLitsLeBPq {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    (smpOk : I.smp.Samp → Bool) (B : ℕ) : ∀ {Γ t}, Comp pqxdhOps I Γ t → Bool
  | _, _, .ret e | _, _, .query _ e => exprLitsLeBPq B e
  | _, _, .sample s _ => smpOk s
  | _, _, .bind c k => compLitsLeBPq smpOk B c && compLitsLeBPq smpOk B k
  | _, _, .ite e c d | _, _, .caseOpt e c d | _, _, .caseSum e c d =>
      exprLitsLeBPq B e && compLitsLeBPq smpOk B c && compLitsLeBPq smpOk B d
  | _, _, .iter _ e bd | _, _, .findM _ e bd | _, _, .anyM _ e bd | _, _, .mapM _ e bd =>
      exprLitsLeBPq B e && compLitsLeBPq smpOk B bd
  | _, _, .consumeFirstM _ l p mk => exprLitsLeBPq B l && compLitsLeBPq smpOk B p && exprLitsLeBPq B mk
  | _, _, .foldM _ l z f => exprLitsLeBPq B l && exprLitsLeBPq B z && compLitsLeBPq smpOk B f

private def psampLitsLeB (B : ℕ) : PSamp → Bool
  | .index n => decide (n ≤ B)
  | _ => true

private theorem compLitsLeBI_mapComp {ι : Type} {T : OracleSpec ι}
    {I : Iface pqSig T} {A : AtomicIface T} (tl : TagLift I A) (hA : A.toIface.smp = _root_.ReductionDsl.atomicBaseSamplers 0 Empty)
    (smpOk : I.smp.Samp → Bool) (B : ℕ)
    (hS : ∀ {Γ} (s : I.smp.Samp) (u : Expr pqxdhOps Γ (I.smp.sDom s)),
      compLitsLeBI A.toIface hA B (mapComp tl (.sample s u)) = smpOk s)
    (hQ : ∀ {Γ} (g : I.Tag) (e : Expr pqxdhOps Γ (I.dom g)),
      compLitsLeBI A.toIface hA B (mapComp tl (.query g e)) = exprLitsLeBPq B e) :
    ∀ {Γ t} (c : Comp pqxdhOps I Γ t), compLitsLeBI A.toIface hA B (mapComp tl c) = compLitsLeBPq smpOk B c
  | _, _, .ret e => exprLitsLeB_mapExpr B e
  | _, _, .sample s u => hS s u
  | _, _, .query g e => hQ g e
  | _, _, .bind c k => by
      simp only [mapComp, compLitsLeBI, compLitsLeBPq,
        compLitsLeBI_mapComp tl hA smpOk B hS hQ c, compLitsLeBI_mapComp tl hA smpOk B hS hQ k]
  | _, _, .ite e c d | _, _, .caseOpt e c d | _, _, .caseSum e c d => by
      simp only [mapComp, compLitsLeBI, compLitsLeBPq, exprLitsLeB_mapExpr B e,
        compLitsLeBI_mapComp tl hA smpOk B hS hQ c, compLitsLeBI_mapComp tl hA smpOk B hS hQ d]
  | _, _, .iter _ e bd | _, _, .findM _ e bd | _, _, .anyM _ e bd | _, _, .mapM _ e bd => by
      simp only [mapComp, compLitsLeBI, compLitsLeBPq, exprLitsLeB_mapExpr B e,
        compLitsLeBI_mapComp tl hA smpOk B hS hQ bd]
  | _, _, .consumeFirstM _ l p mk => by
      simp only [mapComp, compLitsLeBI, compLitsLeBPq, exprLitsLeB_mapExpr B l,
        compLitsLeBI_mapComp tl hA smpOk B hS hQ p, exprLitsLeB_mapExpr B mk]
  | _, _, .foldM _ l z f => by
      simp only [mapComp, compLitsLeBI, compLitsLeBPq, exprLitsLeB_mapExpr B l,
        exprLitsLeB_mapExpr B z, compLitsLeBI_mapComp tl hA smpOk B hS hQ f]

private theorem compLitsLeBI_mapPrim (B : ℕ) {Γ t} (c : Comp pqxdhOps pqPrimIface Γ t) :
    compLitsLeBI pqAuthPrimIface rfl B (mapComp tlAuthPrim c) = compLitsLeBPq (psampLitsLeB B) B c :=
  compLitsLeBI_mapComp tlAuthPrim rfl (psampLitsLeB B) B
    (fun s _ => by cases s with | index n => exact Bool.and_true (decide (n ≤ B)) | _ => rfl)
    (fun g e => by cases g <;> exact exprLitsLeB_mapExpr B e) c

private theorem compLitsLeBI_mapMk (B : ℕ) {Γ t} (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Γ t) :
    compLitsLeBI pqPrfMkIface rfl B (mapComp tlPrfMk c) = compLitsLeBPq (psampLitsLeB B) B c :=
  compLitsLeBI_mapComp tlPrfMk rfl (psampLitsLeB B) B
    (fun s _ => by cases s with | index n => exact Bool.and_true (decide (n ≤ B)) | _ => rfl)
    (fun g e => by cases g with | inl t => cases t <;> exact exprLitsLeB_mapExpr B e | inr _ => exact exprLitsLeB_mapExpr B e) c

private inductive REnvP : List (Ty pqSig) → Type
  | nil : REnvP []
  | cons {t Γ} : RShp (embedTy t) → REnvP Γ → REnvP (t :: Γ)

private def REnvP.get : ∀ {Γ t}, REnvP Γ → Var Γ t → RShp (embedTy t)
  | _, _, .cons a _, .zero => a
  | _, _, .cons _ ε, .succ v => ε.get v

private def REnvP.toREnv : ∀ {Γ}, REnvP Γ → REnv (embedCtx Γ)
  | _, .nil => .nil
  | _, .cons a ε => .cons a ε.toREnv

private def REnvP.noI : ∀ {Γ}, REnvP Γ → Bool
  | _, .nil => true
  | t :: _, .cons a ε => RShp.le (embedTy t) a (RShp.collapseI (.const 0) (embedTy t) a) && ε.noI

private theorem REnvP.get_toREnv : ∀ {Γ t} (ε : REnvP Γ) (v : Var Γ t),
    ε.toREnv.get (embedVar v) = ε.get v
  | _, _, .cons _ _, .zero => rfl
  | _, _, .cons _ ε, .succ v => REnvP.get_toREnv ε v

private theorem REnvP.noI_toREnv : ∀ {Γ} (ε : REnvP Γ), ε.toREnv.noI = ε.noI
  | _, .nil => rfl
  | _ :: _, .cons a ε => by simp only [REnvP.toREnv, REnv.noI, REnvP.noI, REnvP.noI_toREnv ε]

private def evalPqOp (o : pqxdhOps.Op) (sa : RShp (embedTy (pqxdhOps.dom o))) :
    Option (RShp (embedTy (pqxdhOps.cod o)) × WorkP) :=
  match o with
  | .inl (.lit w v) => pqOpEval (.pbytesLit w v) sa
  | .inl (.cat m n) => pqOpEval (.pbytesCat m n) sa
  | .inl (.cons b w) => pqOpEval (.pbytesCons b w) sa
  | .inl (.widen w d) => pqOpEval (.pbytesWiden w d) sa
  | .inl (.takeK w k) => pqOpEval (.pbytesTakeK w k) sa
  | .inl (.take w) => pqOpEval (.pbytesTake w) sa
  | .inl (.drop w) => pqOpEval (.pbytesDrop w) sa
  | .inl (.len w) => pqOpEval (.pbytesLen w) sa
  | .inl (.eq m n) => pqOpEval (.pbytesEq m n) sa
  | .inl .varint => pqOpEval .pbVarint sa
  | .inr (.lit k) => pqOpEval (.pu32Lit k) sa
  | .inr .ofNat => pqOpEval .pu32OfNat sa
  | .inr .toNat => pqOpEval .pu32ToNat sa
  | .inr .eq => pqOpEval .pu32Eq sa

private def evalExprRPq (litNat : Bool := true) : ∀ {Γ t}, List FuelTag → REnvP Γ →
    Expr pqxdhOps Γ t → Option (RShp (embedTy t) × WorkP × List FuelTag)
  | _, _, ts, ε, .var v => some (ε.get v, WorkP.zero, ts)
  | _, _, ts, _, .unit => some ((), WorkP.zero, ts)
  | _, _, ts, _, .bool b => some (BoolAbs.ofBool b, WorkP.zero, ts)
  | _, _, ts, _, .nat k =>
      some (if litNat then (if k ≤ 1024 then NatB.const k else NatB.ofN) else NatB.ofN, WorkP.zero, ts)
  | _, _, ts, ε, .add a b => do
      let (sa, wa, ts1) ← evalExprRPq litNat ts ε a
      let (sb, wb, ts2) ← evalExprRPq litNat ts1 ε b
      let s := sa.add sb
      if s.fitsOk then some (s, wa.add wb, ts2) else none
  | _, _, ts, ε, .sub a b => do
      let (sa, wa, ts1) ← evalExprRPq litNat ts ε a
      let (_, wb, ts2) ← evalExprRPq litNat ts1 ε b
      some (sa, wa.add wb, ts2)
  | _, _, ts, ε, .mulK _ a => do
      let (sa, wa, ts1) ← evalExprRPq litNat ts ε a
      let s := sa.smul 1024
      if s.fitsOk then some (s, wa, ts1) else none
  | _, _, ts, ε, .divK _ a | _, _, ts, ε, .modK _ a => evalExprRPq litNat ts ε a
  | _, .tbl t, ts, ε, .tconst a => evalExprRPq (t := t) litNat ts ε a
  | _, _, ts, ε, .lt a b | _, _, ts, ε, .eqN a b => do
      let (_, wa, ts1) ← evalExprRPq litNat ts ε a
      let (_, wb, ts2) ← evalExprRPq litNat ts1 ε b
      some (.top, wa.add wb, ts2)
  | _, _, ts, ε, .not a => do
      let (sa, wa, ts1) ← evalExprRPq litNat ts ε a; some (BoolAbs.not sa, wa, ts1)
  | _, _, ts, ε, .and a b => do
      let (sa, wa, ts1) ← evalExprRPq litNat ts ε a
      let (sb, wb, ts2) ← evalExprRPq litNat ts1 ε b
      some (BoolAbs.and sa sb, wa.add wb, ts2)
  | _, _, ts, ε, .ite c a b => do
      let (sc, wc, ts1) ← evalExprRPq litNat ts ε c
      let (sa, wa, ts2) ← evalExprRPq litNat ts1 ε a
      let (sb, wb, ts3) ← evalExprRPq litNat ts2 ε b
      match sc with
      | BoolAbs.bot => some (RShp.bot _, wc, ts3)
      | _ => some (RShp.join _ sa sb, wc.add (wa.join wb), ts3)
  | _, _, ts, ε, .pair a b => do
      let (sa, wa, ts1) ← evalExprRPq litNat ts ε a
      let (sb, wb, ts2) ← evalExprRPq litNat ts1 ε b
      some ((sa, sb), wa.add wb, ts2)
  | _, _, ts, ε, .fst a => do
      let (sa, wa, ts1) ← evalExprRPq litNat ts ε a; some (sa.1, wa, ts1)
  | _, _, ts, ε, .snd a => do
      let (sa, wa, ts1) ← evalExprRPq litNat ts ε a; some (sa.2, wa, ts1)
  | _, _, ts, ε, .inl a => do
      let (sa, wa, ts1) ← evalExprRPq litNat ts ε a; some ((.inl, sa, RShp.bot _), wa, ts1)
  | _, _, ts, ε, .inr a => do
      let (sa, wa, ts1) ← evalExprRPq litNat ts ε a; some ((.inr, RShp.bot _, sa), wa, ts1)
  | _, _, ts, _, .none => some ((.none, RShp.bot _), WorkP.zero, ts)
  | _, _, ts, ε, .some a => do
      let (sa, wa, ts1) ← evalExprRPq litNat ts ε a; some ((.some, sa), wa, ts1)
  | _, _, ts, ε, .caseOpt e n s => do
      let ((tg, ae), we, ts1) ← evalExprRPq litNat ts ε e
      let (sn, wn, ts2) ← evalExprRPq litNat ts1 ε n
      let (ss, ws, ts3) ← evalExprRPq litNat ts2 (.cons ae ε) s
      match tg with
      | .bot => some (RShp.bot _, we, ts3)
      | .none => some (sn, we.add wn, ts3)
      | .some => some (ss, we.add ws, ts3)
      | .any => some (RShp.join _ sn ss, we.add (wn.join ws), ts3)
  | _, _, ts, ε, .caseSum e l r => do
      let ((tg, al, ar), we, ts1) ← evalExprRPq litNat ts ε e
      let (sl, wl, ts2) ← evalExprRPq litNat ts1 (.cons al ε) l
      let (sr, wr, ts3) ← evalExprRPq litNat ts2 (.cons ar ε) r
      match tg with
      | .bot => some (RShp.bot _, we, ts3)
      | .inl => some (sl, we.add wl, ts3)
      | .inr => some (sr, we.add wr, ts3)
      | .any => some (RShp.join _ sl sr, we.add (wl.join wr), ts3)
  | _, _, ts, ε, .letE a b => do
      let (sa, wa, ts1) ← evalExprRPq litNat ts ε a
      let (sb, wb, ts2) ← evalExprRPq litNat ts1 (.cons sa ε) b
      some (sb, wa.add wb, ts2)
  | _, _, ts, ε, .op o a => do
      let (sa, wa, ts1) ← evalExprRPq litNat ts ε a
      let (s', wo) ← evalPqOp o sa
      some (s', wa.add wo, ts1)
  | _, _, ts, _, .nil => some ((NatB.const 0, RShp.bot _), WorkP.zero, ts)
  | _, _, ts, ε, .cons x l => do
      let (sx, wx, ts1) ← evalExprRPq litNat ts ε x
      let ((ll, sl), wl, ts2) ← evalExprRPq litNat ts1 ε l
      let ll' := ll.add (NatB.const 1)
      if ll'.fitsOk then some ((ll', RShp.join _ sx sl), wx.add wl, ts2) else none
  | _, _, ts, ε, .len l => do
      let ((ll, _), wl, ts1) ← evalExprRPq litNat ts ε l; some (ll, wl, ts1)
  | _, _, ts, ε, .take n l => do
      let (_, wn, ts1) ← evalExprRPq litNat ts ε n
      let ((ll, sl), wl, ts2) ← evalExprRPq litNat ts1 ε l
      some ((ll, sl), wn.add wl, ts2)
  | _, _, ts, ε, .appendL _ a b => do
      let (tg, ts0) ← popTag ts
      let ((_, sa), wa, ts1) ← evalExprRPq litNat ts0 ε a
      let ((_, sb), wb, ts2) ← evalExprRPq litNat ts1 ε b
      some ((tg.toNatB, RShp.join _ sa sb), wa.add wb, ts2)
  | _, _, ts, ε, .findB _ l p => do
      let (tg, ts0) ← popTag ts
      let ((_, sl), wl, ts1) ← evalExprRPq litNat ts0 ε l
      let (_, wp, ts2) ← evalExprRPq litNat ts1 (.cons sl ε) p
      let wt ← WorkP.mulTag tg wp
      some ((.any, sl), wl.add wt, ts2)
  | _, _, ts, ε, .anyB _ l p => do
      let (tg, ts0) ← popTag ts
      let ((_, sl), wl, ts1) ← evalExprRPq litNat ts0 ε l
      let (_, wp, ts2) ← evalExprRPq litNat ts1 (.cons sl ε) p
      let wt ← WorkP.mulTag tg wp
      some (.top, wl.add wt, ts2)
  | _, _, ts, ε, .mapB _ l f => do
      let (tg, ts0) ← popTag ts
      let ((ll, sl), wl, ts1) ← evalExprRPq litNat ts0 ε l
      let (sf, wf, ts2) ← evalExprRPq litNat ts1 (.cons sl ε) f
      let wt ← WorkP.mulTag tg wf
      some ((ll, sf), wl.add wt, ts2)
  | _, _, ts, ε, .foldrB _ l z f => do
      let (tg, ts0) ← popTag ts
      let ((_, sl), wl, ts1) ← evalExprRPq litNat ts0 ε l
      let (sz, wz, ts2) ← evalExprRPq litNat ts1 ε z
      let (sf1, wf1, ts3) ← evalExprRPq litNat ts2 (.cons sl (.cons sz ε)) f
      if RShp.le _ sf1 sz then
        let wt ← WorkP.mulTag tg wf1; some (sz, (wl.add wz).add wt, ts3)
      else
        let inv0 := RShp.join _ sz sf1
        let (sf2, wf2, _) ← evalExprRPq litNat ts2 (.cons sl (.cons inv0 ε)) f
        if RShp.le _ sf2 inv0 then
          let wt ← WorkP.mulTag tg wf2; some (inv0, (wl.add wz).add wt, ts3)
        else if (REnvP.cons sl ε).noI then
          let invI := RShp.bumpDiff _ sf2 inv0
          let (sf3, wf3, _) ← evalExprRPq litNat ts2 (.cons sl (.cons invI ε)) f
          if RShp.leStep _ sf3 invI then
            let wt ← WorkP.mulTag tg wf3
            some (RShp.collapseI tg _ invI, (wl.add wz).add wt, ts3)
          else none
        else none
  | _, _, ts, ε, .tget m i => do
      let (sm, wm, ts1) ← evalExprRPq litNat ts ε m
      let (_, wi, ts2) ← evalExprRPq litNat ts1 ε i
      some (sm, wm.add wi, ts2)
  | _, _, ts, ε, .tset m i v => do
      let (sm, wm, ts1) ← evalExprRPq litNat ts ε m
      let (_, wi, ts2) ← evalExprRPq litNat ts1 ε i
      let (sv, wv, ts3) ← evalExprRPq litNat ts2 ε v
      some (RShp.join _ sm sv, (wm.add wi).add wv, ts3)

private theorem evalExprR_mapOpExpr (litNat : Bool) {Γ} (ts : List FuelTag) (ε : REnv Γ) :
    (o : pqxdhOps.Op) → (e' : Expr pqAtomicOps Γ (embedTy (pqxdhOps.dom o))) →
    evalExprR litNat ts ε (Computational.Proofs.SignalPqxdh.AtomicLift.mapOpExpr o e') =
      (do let (sa, wa, ts1) ← evalExprR litNat ts ε e'
          let (s', wo) ← evalPqOp o sa; some (s', wa.add wo, ts1))
  | .inl (.lit _ _), _ | .inl (.cat _ _), _ | .inl (.cons _ _), _ | .inl (.widen _ _), _
  | .inl (.takeK _ _), _ | .inl (.take _), _ | .inl (.drop _), _ | .inl (.len _), _
  | .inl (.eq _ _), _ | .inl .varint, _ | .inr (.lit _), _ | .inr .ofNat, _
  | .inr .toNat, _ | .inr .eq, _ => rfl

private theorem evalExprR_mapExpr (litNat : Bool) : ∀ {Γ t} (ts : List FuelTag) (ε : REnvP Γ)
    (e : Expr pqxdhOps Γ t),
    evalExprR litNat ts ε.toREnv (mapExpr e) = evalExprRPq litNat ts ε e
  | _, _, ts, ε, .var v => by simp only [mapExpr, evalExprR, evalExprRPq, REnvP.get_toREnv]
  | _, _, _, _, .unit | _, _, _, _, .bool _ | _, _, _, _, .nat _
  | _, _, _, _, .none | _, _, _, _, .nil => rfl
  | _, _, ts, ε, .divK _ a | _, _, ts, ε, .modK _ a | _, _, ts, ε, .tconst a =>
      evalExprR_mapExpr litNat ts ε a
  | _, _, ts, ε, .mulK _ a | _, _, ts, ε, .not a | _, _, ts, ε, .fst a | _, _, ts, ε, .snd a
  | _, _, ts, ε, .inl a | _, _, ts, ε, .inr a | _, _, ts, ε, .some a | _, _, ts, ε, .len a => by
      simp only [mapExpr, evalExprR, evalExprRPq, evalExprR_mapExpr litNat ts ε a]
  | _, _, ts, ε, .op o a => by
      rw [mapExpr, evalExprR_mapOpExpr, evalExprR_mapExpr litNat ts ε a]; rfl
  | _, _, ts, ε, .add a b | _, _, ts, ε, .sub a b | _, _, ts, ε, .lt a b | _, _, ts, ε, .eqN a b
  | _, _, ts, ε, .and a b | _, _, ts, ε, .pair a b | _, _, ts, ε, .cons a b | _, _, ts, ε, .take a b
  | _, _, ts, ε, .tget a b => by
      simp only [mapExpr, evalExprR, evalExprRPq, evalExprR_mapExpr litNat ts ε a]
      cases evalExprRPq litNat ts ε a with
      | none => rfl
      | some p => simp only [bind, Option.bind_some, evalExprR_mapExpr litNat _ ε b]
  | _, _, ts, ε, .letE a b => by
      dsimp only [mapExpr, evalExprR, evalExprRPq, bind, Option.bind]
      rw [evalExprR_mapExpr litNat ts ε a]
      cases evalExprRPq litNat ts ε a with
      | none => rfl
      | some p =>
          rcases p with ⟨sa, wa, ts1⟩
          dsimp only [Option.bind]
          rw [show REnv.cons sa ε.toREnv = (REnvP.cons sa ε).toREnv from rfl,
            evalExprR_mapExpr litNat ts1 (.cons sa ε) b]
  | _, _, ts, ε, .ite c a b => by
      dsimp only [mapExpr, evalExprR, evalExprRPq, bind, Option.bind]
      rw [evalExprR_mapExpr litNat ts ε c]
      cases evalExprRPq litNat ts ε c with
      | none => rfl
      | some p =>
          rcases p with ⟨sc, wc, ts1⟩
          dsimp only [Option.bind]
          rw [evalExprR_mapExpr litNat ts1 ε a]
          cases evalExprRPq litNat ts1 ε a with
          | none => rfl
          | some q =>
              rcases q with ⟨sa, wa, ts2⟩
              dsimp only [Option.bind]
              rw [evalExprR_mapExpr litNat ts2 ε b]
              cases sc <;> rfl
  | _, _, ts, ε, .tset c a b => by
      dsimp only [mapExpr, evalExprR, evalExprRPq, bind, Option.bind]
      rw [evalExprR_mapExpr litNat ts ε c]
      cases evalExprRPq litNat ts ε c with
      | none => rfl
      | some p =>
          rcases p with ⟨sc, wc, ts1⟩
          dsimp only [Option.bind]
          rw [evalExprR_mapExpr litNat ts1 ε a]
          cases evalExprRPq litNat ts1 ε a with
          | none => rfl
          | some q =>
              rcases q with ⟨sa, wa, ts2⟩
              dsimp only [Option.bind]
              rw [evalExprR_mapExpr litNat ts2 ε b]
  | _, _, ts, ε, .caseOpt e n s => by
      dsimp only [mapExpr, evalExprR, evalExprRPq, bind, Option.bind]
      rw [evalExprR_mapExpr litNat ts ε e]
      cases evalExprRPq litNat ts ε e with
      | none => rfl
      | some p =>
          rcases p with ⟨⟨tg, ae⟩, we, ts1⟩
          dsimp only [Option.bind]
          rw [evalExprR_mapExpr litNat ts1 ε n]
          cases evalExprRPq litNat ts1 ε n with
          | none => rfl
          | some q =>
              rcases q with ⟨sn, wn, ts2⟩
              dsimp only [Option.bind]
              rw [show REnv.cons ae ε.toREnv = (REnvP.cons ae ε).toREnv from rfl,
                evalExprR_mapExpr litNat ts2 (.cons ae ε) s]
              cases tg <;> rfl
  | _, _, ts, ε, .caseSum e l r => by
      dsimp only [mapExpr, evalExprR, evalExprRPq, bind, Option.bind]
      rw [evalExprR_mapExpr litNat ts ε e]
      cases evalExprRPq litNat ts ε e with
      | none => rfl
      | some p =>
          rcases p with ⟨⟨tg, al, ar⟩, we, ts1⟩
          dsimp only [Option.bind]
          rw [show REnv.cons al ε.toREnv = (REnvP.cons al ε).toREnv from rfl,
            evalExprR_mapExpr litNat ts1 (.cons al ε) l]
          cases evalExprRPq litNat ts1 (.cons al ε) l with
          | none => rfl
          | some q =>
              rcases q with ⟨sl, wl, ts2⟩
              dsimp only [Option.bind]
              rw [show REnv.cons ar ε.toREnv = (REnvP.cons ar ε).toREnv from rfl,
                evalExprR_mapExpr litNat ts2 (.cons ar ε) r]
              cases tg <;> rfl
  | _, _, ts, ε, .appendL _ a b => by
      dsimp only [mapExpr, evalExprR, evalExprRPq, bind, Option.bind]
      cases popTag ts with
      | none => rfl
      | some p =>
          rcases p with ⟨tg, ts0⟩
          dsimp only [Option.bind]
          rw [evalExprR_mapExpr litNat ts0 ε a]
          cases evalExprRPq litNat ts0 ε a with
          | none => rfl
          | some q =>
              rcases q with ⟨⟨la, sa⟩, wa, ts1⟩
              dsimp only [Option.bind]
              rw [evalExprR_mapExpr litNat ts1 ε b]
  | _, _, ts, ε, .findB _ l p | _, _, ts, ε, .anyB _ l p | _, _, ts, ε, .mapB _ l p => by
      dsimp only [mapExpr, evalExprR, evalExprRPq, bind, Option.bind]
      cases popTag ts with
      | none => rfl
      | some pt =>
          rcases pt with ⟨tg, ts0⟩
          dsimp only [Option.bind]
          rw [evalExprR_mapExpr litNat ts0 ε l]
          cases evalExprRPq litNat ts0 ε l with
          | none => rfl
          | some pl =>
              rcases pl with ⟨⟨ll, sl⟩, wl, ts1⟩
              dsimp only [Option.bind]
              rw [show REnv.cons sl ε.toREnv = (REnvP.cons sl ε).toREnv from rfl,
                evalExprR_mapExpr litNat ts1 (.cons sl ε) p]
  | _, _, ts, ε, .foldrB _ l z f => by
      dsimp only [mapExpr, evalExprR, evalExprRPq, bind, Option.bind]
      cases popTag ts with
      | none => rfl
      | some pt =>
          rcases pt with ⟨tg, ts0⟩
          dsimp only [Option.bind]
          rw [evalExprR_mapExpr litNat ts0 ε l]
          cases evalExprRPq litNat ts0 ε l with
          | none => rfl
          | some pl =>
              rcases pl with ⟨⟨ll, sl⟩, wl, ts1⟩
              dsimp only [Option.bind]
              rw [evalExprR_mapExpr litNat ts1 ε z]
              cases evalExprRPq litNat ts1 ε z with
              | none => rfl
              | some pz =>
                  rcases pz with ⟨sz, wz, ts2⟩
                  dsimp only [Option.bind]
                  have hF : ∀ x, evalExprR litNat ts2 (.cons sl (.cons x ε.toREnv)) (mapExpr f) =
                      evalExprRPq litNat ts2 (.cons sl (.cons x ε)) f := fun x =>
                    evalExprR_mapExpr litNat ts2 (.cons sl (.cons x ε)) f
                  rw [hF sz]
                  cases evalExprRPq litNat ts2 (.cons sl (.cons sz ε)) f with
                  | none => rfl
                  | some pf1 =>
                      rcases pf1 with ⟨sf1, wf1, ts3⟩
                      dsimp only [Option.bind]
                      by_cases h1 : RShp.le _ sf1 sz = true
                      · simp only [h1, ↓reduceIte]
                      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
                        rw [hF (RShp.join _ sz sf1)]
                        cases evalExprRPq litNat ts2 (.cons sl (.cons (RShp.join _ sz sf1) ε)) f with
                        | none => rfl
                        | some pf2 =>
                            rcases pf2 with ⟨sf2, wf2, ts4⟩
                            dsimp only [Option.bind]
                            by_cases h2 : RShp.le _ sf2 (RShp.join _ sz sf1) = true
                            · simp only [h2, ↓reduceIte]
                            · simp only [h2, Bool.false_eq_true, ↓reduceIte]
                              rw [show (REnv.cons sl ε.toREnv).noI = (REnvP.cons sl ε).noI from
                                REnvP.noI_toREnv (.cons sl ε)]
                              cases (REnvP.cons sl ε).noI with
                              | false => rfl
                              | true =>
                                  simp only [↓reduceIte]
                                  rw [hF (RShp.bumpDiff _ sf2 (RShp.join _ sz sf1))]

private def evalSampAtomic {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    (H : RIfHooks A.toIface) : (s : PSamp) → Option (RShp (embedTy s.ty) × WorkP)
  | .bool => H.smpEval .bool ()
  | .index N => H.smpEval (.index N) ()
  | .bytes32 => do
      let (s0, w0) ← H.smpEval (.base .bv256) ()
      let (s1, w1) ← pqOpEval .bv256ToPbytes32 s0
      some (s1, w0.add w1)
  | .random64 => do
      let (s0, w0) ← H.smpEval (.base .bv256) ()
      let (s1, w1) ← H.smpEval (.base .bv256) ()
      let (a0, wa0) ← pqOpEval .bv256ToPbytes32 s0
      let (a1, wa1) ← pqOpEval .bv256ToPbytes32 s1
      let (sc, wc) ← pqOpEval (.pbytesCat 32 32) (a0, a1)
      some (sc, w0.add (w1.add ((wa0.add wa1).add wc)))
  | .drKey96 => do
      let (s0, w0) ← H.smpEval (.base .bv256) ()
      let (s1, w1) ← H.smpEval (.base .bv256) ()
      let (s2, w2) ← H.smpEval (.base .bv256) ()
      let (a0, wa0) ← pqOpEval .bv256ToPbytes32 s0
      let (a1, wa1) ← pqOpEval .bv256ToPbytes32 s1
      let (a2, wa2) ← pqOpEval .bv256ToPbytes32 s2
      some ((a0, (a1, a2)), w0.add (w1.add (w2.add (wa0.add (wa1.add wa2)))))
  | .msgKeys80 => do
      let (s0, w0) ← H.smpEval (.base .bv256) ()
      let (s1, w1) ← H.smpEval (.base .bv256) ()
      let (s2, w2) ← H.smpEval (.base .bv128) ()
      let (a0, wa0) ← pqOpEval .bv256ToPbytes32 s0
      let (a1, wa1) ← pqOpEval .bv256ToPbytes32 s1
      let (b2, wb2) ← pqOpEval .bv128ToBytes16 s2
      let (a2, wa2) ← pqOpEval (.bytesToPbytes 16) b2
      some ((a0, (a1, a2)), w0.add (w1.add (w2.add (wa0.add (wa1.add (wb2.add wa2))))))

private theorem evalCompR_mapSamp {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    (H : RIfHooks A.toIface) (litNat : Bool)
    {Γ : List (Ty pqAtomicSig)} (ts : List FuelTag) (ε : REnv Γ) (s : PSamp) :
    evalCompR A.toIface H litNat ts ε (Computational.Proofs.SignalPqxdh.AtomicLift.mapSamp A s) =
      (do let (so, ws) ← evalSampAtomic A H s; some (so, ws, ts)) := by
  have hZero : ∀ w : WorkP, WorkP.zero.add w = w := fun ⟨_, _, _, _, _, _, _, _, _⟩ => by
    simp [WorkP.zero, WorkP.add]
  have hAssoc : ∀ a b c : WorkP, (a.add b).add c = a.add (b.add c) :=
    fun ⟨_, _, _, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _, _, _⟩ => by
      simp [WorkP.add, Nat.add_assoc]
  cases s with
  | bool =>
      dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.mapSamp, evalSampAtomic, evalCompR, evalExprR, bind, Option.bind]
      cases H.smpEval .bool () with | none => rfl | some p => rcases p with ⟨s0, w0⟩; dsimp only [Option.bind]; simp [hZero]
  | index N =>
      dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.mapSamp, evalSampAtomic, evalCompR, evalExprR, bind, Option.bind]
      cases H.smpEval (.index N) () with | none => rfl | some p => rcases p with ⟨s0, w0⟩; dsimp only [Option.bind]; simp [hZero]
  | bytes32 =>
      dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.mapSamp, Computational.Proofs.SignalPqxdh.AtomicLift.aop,
        evalSampAtomic, evalCompR, evalExprR, Expr.v0, bind, Option.bind]
      cases H.smpEval (.base .bv256) () with
      | none => rfl
      | some p0 =>
          rcases p0 with ⟨s0, w0⟩
          change RShp (.base .bv256) at s0
          dsimp only [Option.bind, REnv.get]
          cases pqOpEval .bv256ToPbytes32 s0 with
          | none => rfl | some pa => rcases pa with ⟨a0, wa0⟩; dsimp only [Option.bind]; simp [hZero]
  | random64 =>
      dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.mapSamp, Computational.Proofs.SignalPqxdh.AtomicLift.aop,
        evalSampAtomic, evalCompR, evalExprR, Expr.v0, Expr.v1, bind, Option.bind]
      cases H.smpEval (.base .bv256) () with
      | none => rfl
      | some p0 =>
          rcases p0 with ⟨s0, w0⟩
          change RShp (.base .bv256) at s0
          dsimp only [Option.bind, REnv.get]
          cases pqOpEval .bv256ToPbytes32 s0 with
          | none => rfl
          | some pa =>
              rcases pa with ⟨a0, wa0⟩
              dsimp only [Option.bind]
              cases pqOpEval (.pbytesCat 32 32) (a0, a0) with
              | none => rfl | some pc => rcases pc with ⟨c0, wc0⟩; dsimp only [Option.bind]; simp [hZero, hAssoc]
  | drKey96 =>
      dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.mapSamp, Computational.Proofs.SignalPqxdh.AtomicLift.aop,
        evalSampAtomic, evalCompR, evalExprR, Expr.v0, Expr.v1, Expr.v2, bind, Option.bind]
      cases H.smpEval (.base .bv256) () with
      | none => rfl
      | some p0 =>
          rcases p0 with ⟨s0, w0⟩
          change RShp (.base .bv256) at s0
          dsimp only [Option.bind, REnv.get]
          cases pqOpEval .bv256ToPbytes32 s0 with
          | none => rfl | some pa => rcases pa with ⟨a0, wa0⟩; dsimp only [Option.bind]; simp [hZero]
  | msgKeys80 =>
      dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.mapSamp, Computational.Proofs.SignalPqxdh.AtomicLift.aop,
        evalSampAtomic, evalCompR, evalExprR, Expr.v0, Expr.v1, Expr.v2, bind, Option.bind]
      cases H.smpEval (.base .bv256) () with
      | none => rfl
      | some p0 =>
          rcases p0 with ⟨s0, w0⟩
          change RShp (.base .bv256) at s0
          dsimp only [Option.bind, REnv.get]
          cases H.smpEval (.base .bv128) () with
          | none => rfl
          | some p2 =>
              rcases p2 with ⟨s2, w2⟩
              change RShp (.base .bv128) at s2
              dsimp only [Option.bind, REnv.get]
              cases pqOpEval .bv256ToPbytes32 s0 with
              | none => rfl
              | some pa =>
                  rcases pa with ⟨a0, wa0⟩
                  dsimp only [Option.bind]
                  cases pqOpEval .bv128ToBytes16 s2 with
                  | none => rfl
                  | some pb =>
                      rcases pb with ⟨b2, wb2⟩
                      dsimp only [Option.bind]
                      cases pqOpEval (.bytesToPbytes 16) b2 with
                      | none => rfl | some pc => rcases pc with ⟨c2, wc2⟩; dsimp only [Option.bind]; simp [hZero]

private def evalQryPrim (H : RIfHooks pqAuthPrimIface) :
    (g : pqPrimIface.Tag) → RShp (embedTy (pqPrimIface.dom g)) →
      Option (RShp (embedTy (pqPrimIface.cod g)) × WorkP)
  | .x25519, sa => H.qryEval (.inl .x25519) sa
  | .x25519Base, sa => H.qryEval (.inl .x25519Base) sa
  | .isCanonical, sa => H.qryEval (.inl .isCanonical) sa
  | .pow8, sa => H.qryEval (.inl .pow8) sa
  | .sigPkGen, sa => H.qryEval (.inl .sigPkGen) sa
  | .sigSign m, sa => H.qryEval (.inl (.sigSign m)) sa
  | .sigVerify m, sa => H.qryEval (.inl (.sigVerify m)) sa
  | .kemKeyGen, sa => H.qryEval (.inl .kemKeyGen) sa
  | .kemEncaps, sa => H.qryEval (.inl .kemEncaps) sa
  | .kemDecaps, sa => H.qryEval (.inl .kemDecaps) sa
  | .hkdfDerive96 w, sa => H.qryEval (.inl (.hkdfDerive96 w)) sa
  | .rootCreateChain, sa => H.qryEval (.inr .rootCreateChain) sa
  | .chainKdfSeed, sa => H.qryEval (.inr .chainKdfSeed) sa
  | .chainKdfNext, sa => H.qryEval (.inr .chainKdfNext) sa
  | .spqrInitSend p c, sa => H.qryEval (.inr (.spqrInitSend p c)) sa
  | .spqrInitRecv p c, sa => H.qryEval (.inr (.spqrInitRecv p c)) sa
  | .deriveMsgKeys s, sa => H.qryEval (.inr (.deriveMsgKeys s)) sa
  | .aeadEnc a m c, sa => H.qryEval (.inr (.aeadEnc a m c)) sa
  | .aeadDec a c m, sa => H.qryEval (.inr (.aeadDec a c m)) sa

private def evalQryMk (H : RIfHooks pqPrfMkIface) :
    (g : _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface.Tag) →
      RShp (embedTy (_root_.SignalPqxdh.LegacyCosted.pqPrfMkIface.dom g)) →
      Option (RShp (embedTy (_root_.SignalPqxdh.LegacyCosted.pqPrfMkIface.cod g)) × WorkP)
  | .inl t, sa => evalQryPrim (mkToPrimHooks H) t sa
  | .inr s, sa => H.qryEval (.inr s) sa

private def evalCompRPq {ι : Type} {T : OracleSpec ι} (I : Iface pqSig T)
    (evalS : (s : I.smp.Samp) → Option (RShp (embedTy (I.smp.sTy s)) × WorkP))
    (evalQ : (g : I.Tag) → RShp (embedTy (I.dom g)) → Option (RShp (embedTy (I.cod g)) × WorkP))
    (litNat : Bool := true) : ∀ {Γ t}, List FuelTag → REnvP Γ → Comp pqxdhOps I Γ t →
      Option (RShp (embedTy t) × WorkP × List FuelTag)
  | _, _, ts, ε, .ret e => evalExprRPq litNat ts ε e
  | _, _, ts, ε, .bind c k => do
      let (sc, wc, ts1) ← evalCompRPq I evalS evalQ litNat ts ε c
      let (sk, wk, ts2) ← evalCompRPq I evalS evalQ litNat ts1 (.cons sc ε) k
      some (sk, wc.add wk, ts2)
  | _, _, ts, ε, .ite b c d => do
      let (sb, wb, ts1) ← evalExprRPq litNat ts ε b
      let (sc, wc, ts2) ← evalCompRPq I evalS evalQ litNat ts1 ε c
      let (sd, wd, ts3) ← evalCompRPq I evalS evalQ litNat ts2 ε d
      match sb with
      | BoolAbs.bot => some (RShp.bot _, wb, ts3)
      | BoolAbs.tt => some (sc, wb.add wc, ts3)
      | BoolAbs.ff => some (sd, wb.add wd, ts3)
      | BoolAbs.top => some (RShp.join _ sc sd, wb.add (wc.join wd), ts3)
  | _, _, ts, ε, .caseOpt e n s => do
      let ((tg, ae), we, ts1) ← evalExprRPq litNat ts ε e
      let (sn, wn, ts2) ← evalCompRPq I evalS evalQ litNat ts1 ε n
      let (ss, ws, ts3) ← evalCompRPq I evalS evalQ litNat ts2 (.cons ae ε) s
      match tg with
      | .bot => some (RShp.bot _, we, ts3)
      | .none => some (sn, we.add wn, ts3)
      | .some => some (ss, we.add ws, ts3)
      | .any => some (RShp.join _ sn ss, we.add (wn.join ws), ts3)
  | _, _, ts, ε, .caseSum e l r => do
      let ((tg, al, ar), we, ts1) ← evalExprRPq litNat ts ε e
      let (sl, wl, ts2) ← evalCompRPq I evalS evalQ litNat ts1 (.cons al ε) l
      let (sr, wr, ts3) ← evalCompRPq I evalS evalQ litNat ts2 (.cons ar ε) r
      match tg with
      | .bot => some (RShp.bot _, we, ts3)
      | .inl => some (sl, we.add wl, ts3)
      | .inr => some (sr, we.add wr, ts3)
      | .any => some (RShp.join _ sl sr, we.add (wl.join wr), ts3)
  | _, _, ts, _, .sample s _ => do
      let (so, ws) ← evalS s
      some (so, ws, ts)
  | _, _, ts, ε, .query g e => do
      let (se, we, ts1) ← evalExprRPq litNat ts ε e
      let (so, wq) ← evalQ g se
      some (so, we.add wq, ts1)
  | _, _, ts, ε, .iter _ e bd => do
      let (tg, ts0) ← popTag ts
      let (se, we, ts1) ← evalExprRPq litNat ts0 ε e
      let (sb1, wb1, ts2) ← evalCompRPq I evalS evalQ litNat ts1 (.cons se ε) bd
      if RShp.le _ sb1 se then
        let wt ← WorkP.mulTag tg wb1; some (se, we.add wt, ts2)
      else
        let inv0 := RShp.join _ se sb1
        let (sb2, wb2, _) ← evalCompRPq I evalS evalQ litNat ts1 (.cons inv0 ε) bd
        if RShp.le _ sb2 inv0 then
          let wt ← WorkP.mulTag tg wb2; some (inv0, we.add wt, ts2)
        else if ε.noI then
          let invI := RShp.bumpI 2 _ inv0
          let (sb3, wb3, _) ← evalCompRPq I evalS evalQ litNat ts1 (.cons invI ε) bd
          if RShp.leStep _ sb3 invI then
            let wt ← WorkP.mulTag tg wb3; some (RShp.collapseI tg _ invI, we.add wt, ts2)
          else none
        else none
  | _, _, ts, ε, .findM _ l p => do
      let (tg, ts0) ← popTag ts
      let ((_, sl), wl, ts1) ← evalExprRPq litNat ts0 ε l
      let (_, wp, ts2) ← evalCompRPq I evalS evalQ litNat ts1 (.cons sl ε) p
      let wt ← WorkP.mulTag tg wp
      some ((.any, sl), wl.add wt, ts2)
  | _, _, ts, ε, .anyM _ l p => do
      let (tg, ts0) ← popTag ts
      let ((_, sl), wl, ts1) ← evalExprRPq litNat ts0 ε l
      let (_, wp, ts2) ← evalCompRPq I evalS evalQ litNat ts1 (.cons sl ε) p
      let wt ← WorkP.mulTag tg wp
      some (.top, wl.add wt, ts2)
  | _, _, ts, ε, .mapM _ l f => do
      let (tg, ts0) ← popTag ts
      let ((ll, sl), wl, ts1) ← evalExprRPq litNat ts0 ε l
      let (sf, wf, ts2) ← evalCompRPq I evalS evalQ litNat ts1 (.cons sl ε) f
      let wt ← WorkP.mulTag tg wf
      some ((ll, sf), wl.add wt, ts2)
  | _, _, ts, ε, .consumeFirstM _ l p mk => do
      let (tg, ts0) ← popTag ts
      let ((ll, sl), wl, ts1) ← evalExprRPq litNat ts0 ε l
      let (_, wp, ts2) ← evalCompRPq I evalS evalQ litNat ts1 (.cons sl ε) p
      let (sm, wm, ts3) ← evalExprRPq litNat ts2 (.cons sl ε) mk
      if RShp.le _ sm sl then
        let wt ← WorkP.mulTag tg (wp.add wm); some ((.top, (ll, sl)), wl.add wt, ts3)
      else
        let sj := RShp.join _ sl sm
        let (_, wp2, _) ← evalCompRPq I evalS evalQ litNat ts1 (.cons sj ε) p
        let (sm2, wm2, _) ← evalExprRPq litNat ts2 (.cons sj ε) mk
        if RShp.le _ sm2 sj then
          let wt ← WorkP.mulTag tg (wp2.add wm2); some ((.top, (ll, sj)), wl.add wt, ts3)
        else none
  | _, _, ts, ε, .foldM _ l z f => do
      let (tg, ts0) ← popTag ts
      let ((_, sl), wl, ts1) ← evalExprRPq litNat ts0 ε l
      let (sz, wz, ts2) ← evalExprRPq litNat ts1 ε z
      let (sf1, wf1, ts3) ← evalCompRPq I evalS evalQ litNat ts2 (.cons sl (.cons sz ε)) f
      if RShp.le _ sf1 sz then
        let wt ← WorkP.mulTag tg wf1; some (sz, (wl.add wz).add wt, ts3)
      else
        let inv0 := RShp.join _ sz sf1
        let (sf2, wf2, _) ← evalCompRPq I evalS evalQ litNat ts2 (.cons sl (.cons inv0 ε)) f
        if RShp.le _ sf2 inv0 then
          let wt ← WorkP.mulTag tg wf2; some (inv0, (wl.add wz).add wt, ts3)
        else if (REnvP.cons sl ε).noI then
          let invI := RShp.bumpI 2 _ inv0
          let (sf3, wf3, _) ← evalCompRPq I evalS evalQ litNat ts2 (.cons sl (.cons invI ε)) f
          if RShp.leStep _ sf3 invI then
            let wt ← WorkP.mulTag tg wf3
            some (RShp.collapseI tg _ invI, (wl.add wz).add wt, ts3)
          else none
        else none

private theorem evalCompR_mapComp {ι : Type} {T : OracleSpec ι}
    {I : Iface pqSig T} {A : AtomicIface T} (tl : TagLift I A)
    (H : RIfHooks A.toIface)
    (evalS : (s : I.smp.Samp) → Option (RShp (embedTy (I.smp.sTy s)) × WorkP))
    (evalQ : (g : I.Tag) → RShp (embedTy (I.dom g)) → Option (RShp (embedTy (I.cod g)) × WorkP))
    (litNat : Bool)
    (hS : ∀ {Γ} (ts : List FuelTag) (ε : REnvP Γ) (s : I.smp.Samp) (u : Expr pqxdhOps Γ (I.smp.sDom s)),
      evalCompR A.toIface H litNat ts ε.toREnv (mapComp tl (.sample s u)) =
        (do let (so, ws) ← evalS s; some (so, ws, ts)))
    (hQ : ∀ {Γ} (ts : List FuelTag) (ε : REnvP Γ) (g : I.Tag) (e : Expr pqxdhOps Γ (I.dom g)),
      evalCompR A.toIface H litNat ts ε.toREnv (mapComp tl (.query g e)) =
        (do let (se, we, ts1) ← evalExprRPq litNat ts ε e; let (so, wq) ← evalQ g se; some (so, we.add wq, ts1))) :
    ∀ {Γ t} (ts : List FuelTag) (ε : REnvP Γ) (c : Comp pqxdhOps I Γ t),
      evalCompR A.toIface H litNat ts ε.toREnv (mapComp tl c) =
        evalCompRPq I evalS evalQ litNat ts ε c
  | _, _, ts, ε, .ret e => evalExprR_mapExpr litNat ts ε e
  | _, _, ts, ε, .sample s u => hS ts ε s u
  | _, _, ts, ε, .query g e => hQ ts ε g e
  | _, _, ts, ε, .bind c k => by
      dsimp only [mapComp, evalCompR, evalCompRPq, bind, Option.bind]
      rw [evalCompR_mapComp tl H evalS evalQ litNat hS hQ ts ε c]
      cases evalCompRPq I evalS evalQ litNat ts ε c with
      | none => rfl
      | some p =>
          rcases p with ⟨sc, wc, ts1⟩
          dsimp only [Option.bind]
          rw [show REnv.cons sc ε.toREnv = (REnvP.cons sc ε).toREnv from rfl,
            evalCompR_mapComp tl H evalS evalQ litNat hS hQ ts1 (.cons sc ε) k]
  | _, _, ts, ε, .ite b c d => by
      dsimp only [mapComp, evalCompR, evalCompRPq, bind, Option.bind]
      rw [evalExprR_mapExpr litNat ts ε b]
      cases evalExprRPq litNat ts ε b with
      | none => rfl
      | some pb =>
          rcases pb with ⟨sb, wb, ts1⟩
          dsimp only [Option.bind]
          rw [evalCompR_mapComp tl H evalS evalQ litNat hS hQ ts1 ε c]
          cases evalCompRPq I evalS evalQ litNat ts1 ε c with
          | none => rfl
          | some pc =>
              rcases pc with ⟨sc, wc, ts2⟩
              dsimp only [Option.bind]
              rw [evalCompR_mapComp tl H evalS evalQ litNat hS hQ ts2 ε d]
              cases evalCompRPq I evalS evalQ litNat ts2 ε d with
              | none => rfl
              | some pd => rcases pd with ⟨sd, wd, ts3⟩; cases sb <;> rfl
  | _, _, ts, ε, .caseOpt e n s => by
      dsimp only [mapComp, evalCompR, evalCompRPq, bind, Option.bind]
      rw [evalExprR_mapExpr litNat ts ε e]
      cases evalExprRPq litNat ts ε e with
      | none => rfl
      | some pe =>
          rcases pe with ⟨⟨tg, ae⟩, we, ts1⟩
          dsimp only [Option.bind]
          rw [evalCompR_mapComp tl H evalS evalQ litNat hS hQ ts1 ε n]
          cases evalCompRPq I evalS evalQ litNat ts1 ε n with
          | none => rfl
          | some pn =>
              rcases pn with ⟨sn, wn, ts2⟩
              dsimp only [Option.bind]
              rw [show REnv.cons ae ε.toREnv = (REnvP.cons ae ε).toREnv from rfl,
                evalCompR_mapComp tl H evalS evalQ litNat hS hQ ts2 (.cons ae ε) s]
              cases evalCompRPq I evalS evalQ litNat ts2 (.cons ae ε) s with
              | none => rfl
              | some ps => rcases ps with ⟨ss, ws, ts3⟩; cases tg <;> rfl
  | _, _, ts, ε, .caseSum e l r => by
      dsimp only [mapComp, evalCompR, evalCompRPq, bind, Option.bind]
      rw [evalExprR_mapExpr litNat ts ε e]
      cases evalExprRPq litNat ts ε e with
      | none => rfl
      | some pe =>
          rcases pe with ⟨⟨tg, al, ar⟩, we, ts1⟩
          dsimp only [Option.bind]
          rw [show REnv.cons al ε.toREnv = (REnvP.cons al ε).toREnv from rfl,
            evalCompR_mapComp tl H evalS evalQ litNat hS hQ ts1 (.cons al ε) l]
          cases evalCompRPq I evalS evalQ litNat ts1 (.cons al ε) l with
          | none => rfl
          | some pl =>
              rcases pl with ⟨sl, wl, ts2⟩
              dsimp only [Option.bind]
              rw [show REnv.cons ar ε.toREnv = (REnvP.cons ar ε).toREnv from rfl,
                evalCompR_mapComp tl H evalS evalQ litNat hS hQ ts2 (.cons ar ε) r]
              cases evalCompRPq I evalS evalQ litNat ts2 (.cons ar ε) r with
              | none => rfl
              | some pr => rcases pr with ⟨sr, wr, ts3⟩; cases tg <;> rfl
  | _, _, ts, ε, .iter _ e bd => by
      dsimp only [mapComp, evalCompR, evalCompRPq, bind, Option.bind]
      cases popTag ts with
      | none => rfl
      | some pt =>
          rcases pt with ⟨tg, ts0⟩
          dsimp only [Option.bind]
          rw [evalExprR_mapExpr litNat ts0 ε e]
          cases evalExprRPq litNat ts0 ε e with
          | none => rfl
          | some pe =>
              rcases pe with ⟨se, we, ts1⟩
              dsimp only [Option.bind]
              have hB : ∀ x, evalCompR A.toIface H litNat ts1 (.cons x ε.toREnv) (mapComp tl bd) =
                  evalCompRPq I evalS evalQ litNat ts1 (.cons x ε) bd := fun x =>
                evalCompR_mapComp tl H evalS evalQ litNat hS hQ ts1 (.cons x ε) bd
              rw [hB se]
              cases evalCompRPq I evalS evalQ litNat ts1 (.cons se ε) bd with
              | none => rfl
              | some pb1 =>
                  rcases pb1 with ⟨sb1, wb1, ts2⟩
                  dsimp only [Option.bind]
                  by_cases h1 : RShp.le _ sb1 se = true
                  · simp only [h1, ↓reduceIte]
                  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
                    rw [hB (RShp.join _ se sb1)]
                    cases evalCompRPq I evalS evalQ litNat ts1 (.cons (RShp.join _ se sb1) ε) bd with
                    | none => rfl
                    | some pb2 =>
                        rcases pb2 with ⟨sb2, wb2, ts3⟩
                        dsimp only [Option.bind]
                        by_cases h2 : RShp.le _ sb2 (RShp.join _ se sb1) = true
                        · simp only [h2, ↓reduceIte]
                        · simp only [h2, Bool.false_eq_true, ↓reduceIte, REnvP.noI_toREnv]
                          cases ε.noI with
                          | false => rfl
                          | true => simp only [↓reduceIte]; rw [hB (RShp.bumpI 2 _ (RShp.join _ se sb1))]
  | _, _, ts, ε, .findM _ l p | _, _, ts, ε, .anyM _ l p | _, _, ts, ε, .mapM _ l p => by
      dsimp only [mapComp, evalCompR, evalCompRPq, bind, Option.bind]
      cases popTag ts with
      | none => rfl
      | some pt =>
          rcases pt with ⟨tg, ts0⟩
          dsimp only [Option.bind]
          rw [evalExprR_mapExpr litNat ts0 ε l]
          cases evalExprRPq litNat ts0 ε l with
          | none => rfl
          | some pl =>
              rcases pl with ⟨⟨ll, sl⟩, wl, ts1⟩
              dsimp only [Option.bind]
              rw [show REnv.cons sl ε.toREnv = (REnvP.cons sl ε).toREnv from rfl,
                evalCompR_mapComp tl H evalS evalQ litNat hS hQ ts1 (.cons sl ε) p]
  | _, _, ts, ε, .consumeFirstM _ l p mk => by
      dsimp only [mapComp, evalCompR, evalCompRPq, bind, Option.bind]
      cases popTag ts with
      | none => rfl
      | some pt =>
          rcases pt with ⟨tg, ts0⟩
          dsimp only [Option.bind]
          rw [evalExprR_mapExpr litNat ts0 ε l]
          cases evalExprRPq litNat ts0 ε l with
          | none => rfl
          | some pl =>
              rcases pl with ⟨⟨ll, sl⟩, wl, ts1⟩
              dsimp only [Option.bind]
              have hP : ∀ x, evalCompR A.toIface H litNat ts1 (.cons x ε.toREnv) (mapComp tl p) =
                  evalCompRPq I evalS evalQ litNat ts1 (.cons x ε) p := fun x =>
                evalCompR_mapComp tl H evalS evalQ litNat hS hQ ts1 (.cons x ε) p
              rw [hP sl]
              cases evalCompRPq I evalS evalQ litNat ts1 (.cons sl ε) p with
              | none => rfl
              | some pp =>
                  rcases pp with ⟨sp, wp, ts2⟩
                  dsimp only [Option.bind]
                  have hM : ∀ x, evalExprR litNat ts2 (.cons x ε.toREnv) (mapExpr mk) =
                      evalExprRPq litNat ts2 (.cons x ε) mk := fun x =>
                    evalExprR_mapExpr litNat ts2 (.cons x ε) mk
                  rw [hM sl]
                  cases evalExprRPq litNat ts2 (.cons sl ε) mk with
                  | none => rfl
                  | some pm =>
                      rcases pm with ⟨sm, wm, ts3⟩
                      dsimp only [Option.bind]
                      by_cases h1 : RShp.le _ sm sl = true
                      · simp only [h1, ↓reduceIte]
                      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
                        rw [hP (RShp.join _ sl sm)]
                        cases evalCompRPq I evalS evalQ litNat ts1 (.cons (RShp.join _ sl sm) ε) p with
                        | none => rfl
                        | some pp2 =>
                            rcases pp2 with ⟨sp2, wp2, ts4⟩
                            dsimp only [Option.bind]
                            rw [hM (RShp.join _ sl sm)]
  | _, _, ts, ε, .foldM _ l z f => by
      dsimp only [mapComp, evalCompR, evalCompRPq, bind, Option.bind]
      cases popTag ts with
      | none => rfl
      | some pt =>
          rcases pt with ⟨tg, ts0⟩
          dsimp only [Option.bind]
          rw [evalExprR_mapExpr litNat ts0 ε l]
          cases evalExprRPq litNat ts0 ε l with
          | none => rfl
          | some pl =>
              rcases pl with ⟨⟨ll, sl⟩, wl, ts1⟩
              dsimp only [Option.bind]
              rw [evalExprR_mapExpr litNat ts1 ε z]
              cases evalExprRPq litNat ts1 ε z with
              | none => rfl
              | some pz =>
                  rcases pz with ⟨sz, wz, ts2⟩
                  dsimp only [Option.bind]
                  have hF : ∀ x, evalCompR A.toIface H litNat ts2 (.cons sl (.cons x ε.toREnv)) (mapComp tl f) =
                      evalCompRPq I evalS evalQ litNat ts2 (.cons sl (.cons x ε)) f := fun x =>
                    evalCompR_mapComp tl H evalS evalQ litNat hS hQ ts2 (.cons sl (.cons x ε)) f
                  rw [hF sz]
                  cases evalCompRPq I evalS evalQ litNat ts2 (.cons sl (.cons sz ε)) f with
                  | none => rfl
                  | some pf1 =>
                      rcases pf1 with ⟨sf1, wf1, ts3⟩
                      dsimp only [Option.bind]
                      by_cases h1 : RShp.le _ sf1 sz = true
                      · simp only [h1, ↓reduceIte]
                      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
                        rw [hF (RShp.join _ sz sf1)]
                        cases evalCompRPq I evalS evalQ litNat ts2 (.cons sl (.cons (RShp.join _ sz sf1) ε)) f with
                        | none => rfl
                        | some pf2 =>
                            rcases pf2 with ⟨sf2, wf2, ts4⟩
                            dsimp only [Option.bind]
                            by_cases h2 : RShp.le _ sf2 (RShp.join _ sz sf1) = true
                            · simp only [h2, ↓reduceIte]
                            · simp only [h2, Bool.false_eq_true, ↓reduceIte]
                              rw [show (REnv.cons sl ε.toREnv).noI = (REnvP.cons sl ε).noI from
                                REnvP.noI_toREnv (.cons sl ε)]
                              cases (REnvP.cons sl ε).noI with
                              | false => rfl
                              | true => simp only [↓reduceIte]; rw [hF (RShp.bumpI 2 _ (RShp.join _ sz sf1))]

private theorem evalCompR_mapPrim (H : RIfHooks pqAuthPrimIface) (litNat : Bool)
    {Γ t} (ts : List FuelTag) (ε : REnvP Γ) (c : Comp pqxdhOps pqPrimIface Γ t) :
    evalCompR pqAuthPrimIface H litNat ts ε.toREnv (mapComp tlAuthPrim c) =
      evalCompRPq pqPrimIface (evalSampAtomic aiAuthPrim H) (evalQryPrim H) litNat ts ε c :=
  evalCompR_mapComp tlAuthPrim H (evalSampAtomic aiAuthPrim H) (evalQryPrim H) litNat
    (fun ts ε s _ => evalCompR_mapSamp aiAuthPrim H litNat ts ε.toREnv s)
    (fun ts ε g e => by
      have hQ : evalCompR pqAuthPrimIface H litNat ts ε.toREnv (mapComp tlAuthPrim (.query g e)) =
          (do let (se, we, ts1) ← evalExprR litNat ts ε.toREnv (mapExpr e)
              let (so, wq) ← evalQryPrim H g se; some (so, we.add wq, ts1)) := by
        cases g <;> rfl
      exact hQ.trans (congrArg
        (fun r => do let (se, we, ts1) ← r; let (so, wq) ← evalQryPrim H g se; some (so, we.add wq, ts1))
        (evalExprR_mapExpr litNat ts ε e)))
    ts ε c

private theorem evalCompR_mapMkPrim (H : RIfHooks pqPrfMkIface) (litNat : Bool)
    {Γ t} (ts : List FuelTag) (ε : REnvP Γ) (c : Comp pqxdhOps pqPrimIface Γ t) :
    evalCompR pqPrfMkIface H litNat ts ε.toREnv (embedPrim msgKeyPrfOracle (mapComp tlAuthPrim c)) =
      evalCompRPq pqPrimIface (evalSampAtomic aiAuthPrim (mkToPrimHooks H)) (evalQryPrim (mkToPrimHooks H)) litNat ts ε c :=
  (evalCompR_embedPrim H litNat ts ε.toREnv (mapComp tlAuthPrim c)).trans
    (evalCompR_mapPrim (mkToPrimHooks H) litNat ts ε c)

private theorem evalCompR_mapMk (H : RIfHooks pqPrfMkIface) (litNat : Bool)
    {Γ t} (ts : List FuelTag) (ε : REnvP Γ) (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Γ t) :
    evalCompR pqPrfMkIface H litNat ts ε.toREnv (mapComp tlPrfMk c) =
      evalCompRPq _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface (evalSampAtomic aiPrfMk H) (evalQryMk H) litNat ts ε c :=
  evalCompR_mapComp tlPrfMk H (evalSampAtomic aiPrfMk H) (evalQryMk H) litNat
    (fun ts ε s _ => evalCompR_mapSamp aiPrfMk H litNat ts ε.toREnv s)
    (fun ts ε g e => by
      have hQ : evalCompR pqPrfMkIface H litNat ts ε.toREnv (mapComp tlPrfMk (.query g e)) =
          (do let (se, we, ts1) ← evalExprR litNat ts ε.toREnv (mapExpr e)
              let (so, wq) ← evalQryMk H g se; some (so, we.add wq, ts1)) := by
        cases g with
        | inl t => cases t <;> rfl
        | inr s => rfl
      exact hQ.trans (congrArg
        (fun r => do let (se, we, ts1) ← r; let (so, wq) ← evalQryMk H g se; some (so, we.add wq, ts1))
        (evalExprR_mapExpr litNat ts ε e)))
    ts ε c

private theorem compLoopCapsPq_liftPrim :
    ∀ {Γ t} (c : Comp pqxdhOps pqPrimIface Γ t),
    compLoopCapsPq
      (liftPrimComp (C := _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle) c) = compLoopCapsPq c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k => by
      simp only [liftPrimComp, compLoopCapsPq, compLoopCapsPq_liftPrim c, compLoopCapsPq_liftPrim k]
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d => by
      simp only [liftPrimComp, compLoopCapsPq, compLoopCapsPq_liftPrim c, compLoopCapsPq_liftPrim d]
  | _, _, .iter _ _ bd | _, _, .findM _ _ bd | _, _, .anyM _ _ bd | _, _, .mapM _ _ bd
  | _, _, .consumeFirstM _ _ bd _ | _, _, .foldM _ _ _ bd => by
      simp only [liftPrimComp, compLoopCapsPq, compLoopCapsPq_liftPrim bd]

private theorem compLitsLeBPq_liftPrim (B : ℕ) :
    ∀ {Γ t} (c : Comp pqxdhOps pqPrimIface Γ t),
    compLitsLeBPq (psampLitsLeB B) B
      (liftPrimComp (C := _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle) c) =
      compLitsLeBPq (psampLitsLeB B) B c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k => by
      simp only [liftPrimComp, compLitsLeBPq, compLitsLeBPq_liftPrim B c, compLitsLeBPq_liftPrim B k]
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d => by
      simp only [liftPrimComp, compLitsLeBPq, compLitsLeBPq_liftPrim B c, compLitsLeBPq_liftPrim B d]
  | _, _, .iter _ _ bd | _, _, .findM _ _ bd | _, _, .anyM _ _ bd | _, _, .mapM _ _ bd
  | _, _, .consumeFirstM _ _ bd _ | _, _, .foldM _ _ _ bd => by
      simp only [liftPrimComp, compLitsLeBPq, compLitsLeBPq_liftPrim B bd]

private theorem evalCompRPq_liftPrim (H : RIfHooks pqPrfMkIface) (litNat : Bool) :
    ∀ {Γ t} (ts : List FuelTag) (ε : REnvP Γ) (c : Comp pqxdhOps pqPrimIface Γ t),
    evalCompRPq (_root_.SignalPqxdh.LegacyCosted.pqChalIface _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle)
        (evalSampAtomic aiPrfMk H) (evalQryMk H) litNat ts ε
        (liftPrimComp (C := _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle) c) =
      evalCompRPq pqPrimIface (evalSampAtomic aiAuthPrim (mkToPrimHooks H)) (evalQryPrim (mkToPrimHooks H)) litNat ts ε c
  | _, _, _, _, .ret _ | _, _, _, _, .sample _ _ | _, _, _, _, .query _ _ => rfl
  | _, _, ts, ε, .bind c k => by
      dsimp only [liftPrimComp, evalCompRPq, bind, Option.bind]
      rw [evalCompRPq_liftPrim H litNat ts ε c]
      cases evalCompRPq pqPrimIface (evalSampAtomic aiAuthPrim (mkToPrimHooks H)) (evalQryPrim (mkToPrimHooks H)) litNat ts ε c with
      | none => rfl
      | some p =>
          rcases p with ⟨sc, wc, ts1⟩
          dsimp only [Option.bind]
          rw [evalCompRPq_liftPrim H litNat ts1 (.cons sc ε) k]
  | _, _, ts, ε, .ite b c d => by
      dsimp only [liftPrimComp, evalCompRPq, bind, Option.bind]
      cases evalExprRPq litNat ts ε b with
      | none => rfl
      | some pb =>
          rcases pb with ⟨sb, wb, ts1⟩
          dsimp only [Option.bind]
          rw [evalCompRPq_liftPrim H litNat ts1 ε c]
          cases evalCompRPq pqPrimIface (evalSampAtomic aiAuthPrim (mkToPrimHooks H)) (evalQryPrim (mkToPrimHooks H)) litNat ts1 ε c with
          | none => rfl
          | some pc =>
              rcases pc with ⟨sc, wc, ts2⟩
              dsimp only [Option.bind]
              rw [evalCompRPq_liftPrim H litNat ts2 ε d]
  | _, _, ts, ε, .caseOpt e n s => by
      dsimp only [liftPrimComp, evalCompRPq, bind, Option.bind]
      cases evalExprRPq litNat ts ε e with
      | none => rfl
      | some pe =>
          rcases pe with ⟨⟨tg, ae⟩, we, ts1⟩
          dsimp only [Option.bind]
          rw [evalCompRPq_liftPrim H litNat ts1 ε n]
          cases evalCompRPq pqPrimIface (evalSampAtomic aiAuthPrim (mkToPrimHooks H)) (evalQryPrim (mkToPrimHooks H)) litNat ts1 ε n with
          | none => rfl
          | some pn =>
              rcases pn with ⟨sn, wn, ts2⟩
              dsimp only [Option.bind]
              rw [evalCompRPq_liftPrim H litNat ts2 (.cons ae ε) s]
  | _, _, ts, ε, .caseSum e l r => by
      dsimp only [liftPrimComp, evalCompRPq, bind, Option.bind]
      cases evalExprRPq litNat ts ε e with
      | none => rfl
      | some pe =>
          rcases pe with ⟨⟨tg, al, ar⟩, we, ts1⟩
          dsimp only [Option.bind]
          rw [evalCompRPq_liftPrim H litNat ts1 (.cons al ε) l]
          cases evalCompRPq pqPrimIface (evalSampAtomic aiAuthPrim (mkToPrimHooks H)) (evalQryPrim (mkToPrimHooks H)) litNat ts1 (.cons al ε) l with
          | none => rfl
          | some pl =>
              rcases pl with ⟨sl, wl, ts2⟩
              dsimp only [Option.bind]
              rw [evalCompRPq_liftPrim H litNat ts2 (.cons ar ε) r]
  | _, _, ts, ε, .iter _ e bd => by
      dsimp only [liftPrimComp, evalCompRPq, bind, Option.bind]
      cases popTag ts with
      | none => rfl
      | some pt =>
          rcases pt with ⟨tg, ts0⟩
          dsimp only [Option.bind]
          cases evalExprRPq litNat ts0 ε e with
          | none => rfl
          | some pe =>
              rcases pe with ⟨se, we, ts1⟩
              dsimp only [Option.bind]
              have hB : ∀ x, evalCompRPq (_root_.SignalPqxdh.LegacyCosted.pqChalIface _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle)
                    (evalSampAtomic aiPrfMk H) (evalQryMk H) litNat ts1 (.cons x ε)
                    (liftPrimComp (C := _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle) bd) =
                  evalCompRPq pqPrimIface (evalSampAtomic aiAuthPrim (mkToPrimHooks H))
                    (evalQryPrim (mkToPrimHooks H)) litNat ts1 (.cons x ε) bd := fun x =>
                evalCompRPq_liftPrim H litNat ts1 (.cons x ε) bd
              rw [hB se]
              cases evalCompRPq pqPrimIface (evalSampAtomic aiAuthPrim (mkToPrimHooks H)) (evalQryPrim (mkToPrimHooks H)) litNat ts1 (.cons se ε) bd with
              | none => rfl
              | some p1 =>
                  rcases p1 with ⟨sb1, wb1, ts2⟩
                  dsimp only [Option.bind]
                  by_cases h1 : RShp.le _ sb1 se = true
                  · simp only [h1, ↓reduceIte]
                  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
                    rw [hB (RShp.join _ se sb1)]
                    cases evalCompRPq pqPrimIface (evalSampAtomic aiAuthPrim (mkToPrimHooks H)) (evalQryPrim (mkToPrimHooks H)) litNat ts1 (.cons (RShp.join _ se sb1) ε) bd with
                    | none => rfl
                    | some p2 =>
                        rcases p2 with ⟨sb2, wb2, _⟩
                        dsimp only [Option.bind]
                        by_cases h2 : RShp.le _ sb2 (RShp.join _ se sb1) = true
                        · simp only [h2, ↓reduceIte]
                        · simp only [h2, Bool.false_eq_true, ↓reduceIte]
                          cases ε.noI with
                          | false => rfl
                          | true => simp only [↓reduceIte]; rw [hB (RShp.bumpI 2 _ (RShp.join _ se sb1))]
  | _, _, ts, ε, .findM _ l p | _, _, ts, ε, .anyM _ l p | _, _, ts, ε, .mapM _ l p => by
      dsimp only [liftPrimComp, evalCompRPq, bind, Option.bind]
      cases popTag ts with
      | none => rfl
      | some pt =>
          rcases pt with ⟨tg, ts0⟩
          dsimp only [Option.bind]
          cases evalExprRPq litNat ts0 ε l with
          | none => rfl
          | some pl =>
              rcases pl with ⟨⟨ll, sl⟩, wl, ts1⟩
              dsimp only [Option.bind]
              rw [evalCompRPq_liftPrim H litNat ts1 (.cons sl ε) p]
  | _, _, ts, ε, .consumeFirstM _ l p mk => by
      dsimp only [liftPrimComp, evalCompRPq, bind, Option.bind]
      cases popTag ts with
      | none => rfl
      | some pt =>
          rcases pt with ⟨tg, ts0⟩
          dsimp only [Option.bind]
          cases evalExprRPq litNat ts0 ε l with
          | none => rfl
          | some pl =>
              rcases pl with ⟨⟨ll, sl⟩, wl, ts1⟩
              dsimp only [Option.bind]
              have hP : ∀ x, evalCompRPq (_root_.SignalPqxdh.LegacyCosted.pqChalIface _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle)
                    (evalSampAtomic aiPrfMk H) (evalQryMk H) litNat ts1 (.cons x ε)
                    (liftPrimComp (C := _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle) p) =
                  evalCompRPq pqPrimIface (evalSampAtomic aiAuthPrim (mkToPrimHooks H))
                    (evalQryPrim (mkToPrimHooks H)) litNat ts1 (.cons x ε) p := fun x =>
                evalCompRPq_liftPrim H litNat ts1 (.cons x ε) p
              rw [hP sl]
              cases evalCompRPq pqPrimIface (evalSampAtomic aiAuthPrim (mkToPrimHooks H)) (evalQryPrim (mkToPrimHooks H)) litNat ts1 (.cons sl ε) p with
              | none => rfl
              | some pp =>
                  rcases pp with ⟨sp, wp, ts2⟩
                  dsimp only [Option.bind]
                  cases evalExprRPq litNat ts2 (.cons sl ε) mk with
                  | none => rfl
                  | some pm =>
                      rcases pm with ⟨sm, wm, ts3⟩
                      dsimp only [Option.bind]
                      by_cases h1 : RShp.le _ sm sl = true
                      · simp only [h1, ↓reduceIte]
                      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
                        rw [hP (RShp.join _ sl sm)]
  | _, _, ts, ε, .foldM _ l z f => by
      dsimp only [liftPrimComp, evalCompRPq, bind, Option.bind]
      cases popTag ts with
      | none => rfl
      | some pt =>
          rcases pt with ⟨tg, ts0⟩
          dsimp only [Option.bind]
          cases evalExprRPq litNat ts0 ε l with
          | none => rfl
          | some pl =>
              rcases pl with ⟨⟨ll, sl⟩, wl, ts1⟩
              dsimp only [Option.bind]
              cases evalExprRPq litNat ts1 ε z with
              | none => rfl
              | some pz =>
                  rcases pz with ⟨sz, wz, ts2⟩
                  dsimp only [Option.bind]
                  have hF : ∀ x, evalCompRPq (_root_.SignalPqxdh.LegacyCosted.pqChalIface _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle)
                        (evalSampAtomic aiPrfMk H) (evalQryMk H) litNat ts2 (.cons sl (.cons x ε))
                        (liftPrimComp (C := _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle) f) =
                      evalCompRPq pqPrimIface (evalSampAtomic aiAuthPrim (mkToPrimHooks H))
                        (evalQryPrim (mkToPrimHooks H)) litNat ts2 (.cons sl (.cons x ε)) f := fun x =>
                    evalCompRPq_liftPrim H litNat ts2 (.cons sl (.cons x ε)) f
                  rw [hF sz]
                  cases evalCompRPq pqPrimIface (evalSampAtomic aiAuthPrim (mkToPrimHooks H)) (evalQryPrim (mkToPrimHooks H)) litNat ts2 (.cons sl (.cons sz ε)) f with
                  | none => rfl
                  | some p1 =>
                      rcases p1 with ⟨sf1, wf1, ts3⟩
                      dsimp only [Option.bind]
                      by_cases h1 : RShp.le _ sf1 sz = true
                      · simp only [h1, ↓reduceIte]
                      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
                        rw [hF (RShp.join _ sz sf1)]
                        cases evalCompRPq pqPrimIface (evalSampAtomic aiAuthPrim (mkToPrimHooks H)) (evalQryPrim (mkToPrimHooks H)) litNat ts2 (.cons sl (.cons (RShp.join _ sz sf1) ε)) f with
                        | none => rfl
                        | some p2 =>
                            rcases p2 with ⟨sf2, wf2, _⟩
                            dsimp only [Option.bind]
                            by_cases h2 : RShp.le _ sf2 (RShp.join _ sz sf1) = true
                            · simp only [h2, ↓reduceIte]
                            · simp only [h2, Bool.false_eq_true, ↓reduceIte]
                              cases (REnvP.cons sl ε).noI with
                              | false => rfl
                              | true => simp only [↓reduceIte]; rw [hF (RShp.bumpI 2 _ (RShp.join _ sz sf1))]

private theorem optBind_congr {α β : Type} {a b : Option α} {f g : α → Option β}
    (hab : a = b) (hfg : ∀ x, f x = g x) : Option.bind a f = Option.bind b g := by
  subst hab; cases a with | none => rfl | some x => exact hfg x

private theorem optBind2_congr {α β γ : Type} {a b : Option α} {f g : α → Option β} {h : α → β → Option γ}
    (hab : a = b) (hfg : ∀ x, f x = g x) :
    Option.bind a (fun x => Option.bind (f x) (h x)) =
      Option.bind b (fun x => Option.bind (g x) (h x)) := by
  subst hab; cases a with | none => rfl | some x => dsimp only [Option.bind]; rw [hfg x]

private theorem compLoopCapsPq_slotRecvChal (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    compLoopCapsPq (m5SlotRecvChalClosedHC S K_on K_ro opk) =
      compLoopCapsPq (m5SlotRecvPrimClosedHC S K_on K_ro opk) := by
  dsimp only [m5SlotRecvChalClosedHC, m5SlotRecvPrimClosedHC, m5SlotRecvChalHC, m5SlotRecvPrimHC,
    bindV, letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, caseOptV, compLoopCapsPq]
  repeat (first
    | exact compLoopCapsPq_liftPrim _
    | apply congrArg₂ (· ++ ·)
    | rfl)

private theorem compLitsLeBPq_slotRecvChal (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    compLitsLeBPq (psampLitsLeB 4096) 4096 (m5SlotRecvChalClosedHC S K_on K_ro opk) =
      compLitsLeBPq (psampLitsLeB 4096) 4096 (m5SlotRecvPrimClosedHC S K_on K_ro opk) := by
  dsimp only [m5SlotRecvChalClosedHC, m5SlotRecvPrimClosedHC, m5SlotRecvChalHC, m5SlotRecvPrimHC,
    bindV, letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, caseOptV, compLitsLeBPq]
  repeat (first
    | exact compLitsLeBPq_liftPrim 4096 _
    | apply congrArg₂ (· && ·)
    | rfl)

private theorem optBind_id3 {α β γ : Type} : ∀ x : Option (α × β × γ),
    Option.bind x (fun q => some (q.1, q.2.1, q.2.2)) = x
  | none => rfl
  | some (_, _, _) => rfl

private theorem eval_slotTargetForged_chal_eq_prim
    (H : RIfHooks pqPrfMkIface) (litNat : Bool)
    (hMk : ∀ sMs sSp, evalQryMk H (.inr (32 : ℕ+)) sSp =
      evalQryPrim (mkToPrimHooks H) (.deriveMsgKeys 32) (sMs, sSp))
    {Γ : List PT} (ts : List FuelTag) (ε : REnvP Γ)
    (mkSeed : Expr pqxdhOps Γ (B 32))
    (hSeed : ∃ sMs, evalExprRPq litNat ts ε mkSeed = some (sMs, WorkP.zero, ts))
    (dk : Expr pqxdhOps Γ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.drKeyTy)
    (p : Expr pqxdhOps Γ Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.preparedM5RecvTy)
    (hDk : ∃ sDk, evalExprRPq litNat ts ε dk = some (sDk, WorkP.zero, ts))
    (hP : ∃ sP, evalExprRPq litNat ts ε p = some (sP, WorkP.zero, ts)) :
    evalCompRPq (_root_.SignalPqxdh.LegacyCosted.pqChalIface _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle)
        (evalSampAtomic aiPrfMk H) (evalQryMk H) litNat ts ε
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlot.evalSlotTargetForgedChalKC dk p) =
      evalCompRPq pqPrimIface (evalSampAtomic aiAuthPrim (mkToPrimHooks H)) (evalQryPrim (mkToPrimHooks H)) litNat ts ε
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlot.evalSlotTargetForgedPrimKC mkSeed dk p) := by
  have hZeroL : ∀ w : WorkP, WorkP.zero.add w = w := fun ⟨_, _, _, _, _, _, _, _, _⟩ => by
    simp [WorkP.zero, WorkP.add]
  rcases hSeed with ⟨sMs, hSeed⟩; rcases hDk with ⟨sDk, hDk⟩; rcases hP with ⟨sP, hP⟩
  dsimp only [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlot.evalSlotTargetForgedChalKC,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlot.evalSlotTargetForgedPrimKC,
    bindV, letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, caseOptV,
    evalCompRPq, evalExprRPq, bind]
  rw [hSeed]; simp only [Option.bind_some]
  rw [hDk]; simp only [Option.bind_some]
  rw [hP]
  simp only [Option.bind_some, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v,
    Ext.wk, REnvP.get, evalExprRPq, hZeroL, optBind_id3]
  refine optBind2_congr ((evalCompRPq_liftPrim H litNat _ _ _).trans rfl) fun pSp => ?_
  refine optBind_congr ?_ fun _ => rfl
  refine optBind2_congr ?_ fun _ => ?_
  · exact congrArg (fun r => Option.bind r fun p => some (p.1, WorkP.zero.add p.2, pSp.2.2)) (hMk sMs pSp.1.2.2)
  · exact optBind2_congr ((evalCompRPq_liftPrim H litNat _ _ _).trans rfl) fun _ => rfl

private theorem eval_slotRecvChal_eq_prim
    (H : RIfHooks pqPrfMkIface) (litNat : Bool)
    (hMk : ∀ sMs sSp, evalQryMk H (.inr (32 : ℕ+)) sSp =
      evalQryPrim (mkToPrimHooks H) (.deriveMsgKeys 32) (sMs, sSp))
    (S : Setup) (K_on K_ro : ℕ) (opk : Bool) (ts : List FuelTag)
    (ε : REnvP [.prod (.prod (.prod authM5StateTy m5SlotMetaTy) recvQTy) idealShadowTy]) :
    evalCompRPq _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface (evalSampAtomic aiPrfMk H) (evalQryMk H) litNat ts ε
        (m5SlotRecvChalClosedHC S K_on K_ro opk) =
      evalCompRPq pqPrimIface (evalSampAtomic aiAuthPrim (mkToPrimHooks H)) (evalQryPrim (mkToPrimHooks H)) litNat ts ε
        (m5SlotRecvPrimClosedHC S K_on K_ro opk) := by
  dsimp only [m5SlotRecvChalClosedHC, m5SlotRecvPrimClosedHC, m5SlotRecvChalHC, m5SlotRecvPrimHC,
    bindV, letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, caseOptV,
    evalCompRPq, bind]
  refine optBind2_congr rfl fun _ => optBind2_congr rfl fun _ =>
    optBind2_congr rfl fun _ => optBind2_congr rfl fun _ => ?_
  refine optBind2_congr (evalCompRPq_liftPrim H litNat _ _ _) fun _ => ?_
  refine optBind_congr rfl fun _ => optBind_congr rfl fun _ => optBind_congr ?_ fun _ => rfl
  refine optBind2_congr (evalCompRPq_liftPrim H litNat _ _ _) fun _ => ?_
  refine optBind_congr rfl fun _ => optBind_congr rfl fun _ => optBind_congr ?_ fun _ => rfl
  refine optBind2_congr rfl fun _ => optBind2_congr rfl fun _ => optBind2_congr rfl fun _ => ?_
  refine optBind2_congr
    (optBind_congr rfl fun _ => optBind_congr rfl fun _ =>
      optBind_congr (eval_slotTargetForged_chal_eq_prim H litNat hMk _ _ _ ⟨_, rfl⟩ _ _ ⟨_, rfl⟩ ⟨_, rfl⟩)
        fun _ => rfl)
    fun _ => ?_
  refine optBind2_congr rfl fun _ => ?_
  exact optBind2_congr (evalCompRPq_liftPrim H litNat _ _ _) fun _ => rfl

private theorem mkToPrimHooks_honest : mkToPrimHooks pqMkHooksHonest = pqPrimHooksHonest := by
  dsimp only [mkToPrimHooks, pqMkHooksHonest, pqPrimHooksHonest]
  congr 1

end PqEvalDirect

/-! ## §2. Shared & Per-Arm `krfl` Certificates -/

section KrflCerts

private abbrev roM5BodyC {ι : Type} {T : OracleSpec ι} (A : AtomicIface T) (cap : ℕ) :
    Comp pqAtomicOps A.toIface [.prod authM5ShadowStTy (PB 192)]
      (.prod authRespAtomicTy authM5ShadowStTy) :=
  .ite (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.m5HasWonE (.fst (.fst .v0)))
    (.ret (.pair aNoneAtomicE (.fst .v0)))
    (.bind (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.roShadowStepC A cap
        (m5RoCacheE (.fst (.fst .v0))) (.fst (.snd (.fst .v0))) (.snd .v0))
      (.ret (.pair (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.aDrKeyAtomicE (.fst .v0))
        (.pair (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.m5SetRoCacheE
            (.fst (.fst .v1)) (.fst (.snd .v0)))
          (.pair (.snd (.snd .v0)) (.snd (.snd (.fst .v1))))))))

private abbrev roRootM5BodyC {ι : Type} {T : OracleSpec ι} (A : AtomicIface T) (cap : ℕ) :
    Comp pqAtomicOps A.toIface [.prod authM5ShadowStTy (.prod (PB 32) (PB 32))]
      (.prod authRespAtomicTy authM5ShadowStTy) :=
  .ite (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.m5HasWonE (.fst (.fst .v0)))
    (.ret (.pair aNoneAtomicE (.fst .v0)))
    (.bind (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.roRootShadowStepC A cap
        (m5RootRoCacheE (.fst (.fst .v0))) (.snd (.snd (.fst .v0))) (.snd .v0))
      (.ret (.pair (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.aRootKdfAtomicE (.fst .v0))
        (.pair (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.m5SetRootRoCacheE
            (.fst (.fst .v1)) (.fst (.snd .v0)))
          (.pair (.fst (.snd (.fst .v1))) (.snd (.snd .v0)))))))

private theorem embedPrim_roM5Body (cap : ℕ) :
    embedPrim msgKeyPrfOracle (roM5BodyC aiAuthPrim cap) = roM5BodyC aiPrfMk cap := by krfl

private theorem embedPrim_roRootM5Body (cap : ℕ) :
    embedPrim msgKeyPrfOracle (roRootM5BodyC aiAuthPrim cap) = roRootM5BodyC aiPrfMk cap := by krfl

private theorem embedPrim_slotRo (cap : ℕ) :
    embedPrim msgKeyPrfOracle (slotRoArmC aiAuthPrim cap (Γ := [])) =
      slotRoArmC aiPrfMk cap (Γ := []) := by krfl

private theorem embedPrim_slotRoRoot (cap : ℕ) :
    embedPrim msgKeyPrfOracle (slotRoRootArmC aiAuthPrim cap (Γ := [])) =
      slotRoRootArmC aiPrfMk cap (Γ := []) := by krfl

/-! ### Shared `sync`, `ro`, `roRoot`, `slotRo`, `slotRoRoot`, `base`, `finTrue`, & `slotSend` Certs -/

private theorem eval_prfSyncBody_dom (cap : ℕ) :
    checkWp1 (roBothAvlShpW nNext) 1000000 0 0 25000000
      (evalCompR pqPrfMkIface pqMkHooksDom true tsSync
        (.cons ((nNext, (bMaxM, (b32, (b32, b32)))),
          ((nNext, ((bMaxM, bMaxM), (b32, b32))), roBothAvlShpW n0N)) .nil)
        (syncBodyC (I := pqPrfMkIface) cap)) = true := by krfl

private theorem eval_prfSyncBody_hon (cap : ℕ) :
    checkHon1 (roBothAvlShpW nNext)
      (evalCompR pqPrfMkIface pqMkHooksHonest true tsSync
        (.cons ((nNext, (bMaxM, (b32, (b32, b32)))),
          ((nNext, ((bMaxM, bMaxM), (b32, b32))), roBothAvlShpW n0N)) .nil)
        (syncBodyC (I := pqPrfMkIface) cap)) = true := by krfl

private theorem eval_prfRo_dom (cap : ℕ) :
    checkWp2 respOffOutW (prfM5ShadowStShpW nNext) 600000 0 0 15000000
      (evalCompR pqPrfMkIface pqMkHooksDom true [cK, cK]
        (.cons (prfM5ShadowStShpW n0N, bMaxM) .nil)
        (roM5BodyC aiPrfMk cap)) = true := by krfl

private theorem eval_prfRo_hon (cap : ℕ) (S : Setup) :
    checkHon2 (respBaseOutH S) (prfM5ShadowStShpH nNext)
      (evalCompR pqPrfMkIface pqMkHooksHonest true [cK, cK]
        (.cons (prfM5ShadowStShpH n0N, bMaxM) .nil)
        (roM5BodyC aiPrfMk cap)) = true := by krfl

private theorem eval_prfRoRoot_dom (cap : ℕ) :
    checkWp2 respOffOutW (prfM5ShadowStShpW nNext) 600000 0 0 15000000
      (evalCompR pqPrfMkIface pqMkHooksDom true [cK, cK]
        (.cons (prfM5ShadowStShpW n0N, (bMaxM, bMaxM)) .nil)
        (roRootM5BodyC aiPrfMk cap)) = true := by krfl

private theorem eval_prfRoRoot_hon (cap : ℕ) (S : Setup) :
    checkHon2 (respBaseOutH S) (prfM5ShadowStShpH nNext)
      (evalCompR pqPrfMkIface pqMkHooksHonest true [cK, cK]
        (.cons (prfM5ShadowStShpH n0N, (bMaxM, bMaxM)) .nil)
        (roRootM5BodyC aiPrfMk cap)) = true := by krfl

private theorem eval_slotRo_dom (cap : ℕ) :
    checkWp2 respOffOutW (slotShadowStW nNext) 600000 0 0 15000000
      (evalCompR pqPrfMkIface pqMkHooksDom true [cK, cK]
        (.cons bMaxM (.cons (slotShadowStW n0N) .nil))
        (slotRoArmC aiPrfMk cap)) = true := by krfl

private theorem eval_slotRo_hon (cap : ℕ) (S : Setup) :
    checkHon2 (respBaseOutH S) (slotShadowStH nNext)
      (evalCompR pqPrfMkIface pqMkHooksHonest true [cK, cK]
        (.cons bMaxM (.cons (slotShadowStH n0N) .nil))
        (slotRoArmC aiPrfMk cap)) = true := by krfl

private theorem eval_slotRoRoot_dom (cap : ℕ) :
    checkWp2 respOffOutW (slotShadowStW nNext) 600000 0 0 16000000
      (evalCompR pqPrfMkIface pqMkHooksDom true [cK, cK]
        (.cons (bMaxM, bMaxM) (.cons (slotShadowStW n0N) .nil))
        (slotRoRootArmC aiPrfMk cap)) = true := by krfl

private theorem eval_slotRoRoot_hon (cap : ℕ) (S : Setup) :
    checkHon2 (respBaseOutH S) (slotShadowStH nNext)
      (evalCompR pqPrfMkIface pqMkHooksHonest true [cK, cK]
        (.cons (bMaxM, bMaxM) (.cons (slotShadowStH n0N) .nil))
        (slotRoRootArmC aiPrfMk cap)) = true := by krfl

private theorem eval_emptyRoBothAvl_dom :
    checkWp1 (roBothAvlShpW n0N) 700000 0 0 0
      (evalCompR pqPrfMkIface pqMkHooksDom true [] .nil
        (.ret (I := pqPrfMkIface) emptyRoBothAvlE)) = true := by krfl

private abbrev BaseStep (arg : PT) :=
  ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
    Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5

private abbrev m5Step1 {arg : PT} (step : BaseStep arg) :
    Comp pqxdhOps pqPrimIface [.prod authM5StateTy arg] RSM5 :=
  letV (.fst (.var .zero)) fun mst => letV (.snd (.var (.succ .zero))) fun x => step mst x

section DirectPrfCerts
attribute [local irreducible] checkWp1 checkWp2 checkShort checkHon1 checkHon2
  evalCompR evalCompRPq compLoopCaps compLitsLeBI

private theorem eval_prfInitPrin_dom (checkAuth : Bool) (K : ℕ) :
    checkWp2 prfRespOnOutW (prfM5StShpW nNext) 20000000 0 0 0
      (evalCompR pqPrfMkIface pqMkHooksDom true [o1] (.cons (prfM5StShpW n0N, n0N) .nil)
        (rawMkPrimLift1 (m5Step1 (fun mst x => m5InitPrin1KeyB checkAuth K mst x)))) = true := by
  refine (congrArg (checkWp2 prfRespOnOutW (prfM5StShpW nNext) 20000000 0 0 0)
    (evalCompR_mapMkPrim pqMkHooksDom true [o1] (.cons (prfM5StShpW n0N, n0N) .nil)
      (m5Step1 (fun mst x => m5InitPrin1KeyB checkAuth K mst x)))).trans ?_
  cases checkAuth <;> as_aux_lemma => krfl

private theorem eval_prfInitPrin_short (checkAuth : Bool) (K : ℕ) :
    checkShort (evalCompR pqPrfMkIface pqMkHooksShort true [o1] (.cons (prfM5StShpW n0N, n0N) .nil)
      (rawMkPrimLift1 (m5Step1 (fun mst x => m5InitPrin1KeyB checkAuth K mst x)))) = true := by
  refine (congrArg checkShort
    (evalCompR_mapMkPrim pqMkHooksShort true [o1] (.cons (prfM5StShpW n0N, n0N) .nil)
      (m5Step1 (fun mst x => m5InitPrin1KeyB checkAuth K mst x)))).trans ?_
  cases checkAuth <;> as_aux_lemma => krfl

private theorem eval_prfInitPrin_hon (checkAuth : Bool) (K : ℕ) (S : Setup) :
    checkHon2 (respBaseOutH S) (prfM5StShpH nNext)
      (evalCompR pqPrfMkIface pqMkHooksHonest true [o1] (.cons (prfM5StShpH n0N, n0N) .nil)
        (rawMkPrimLift1 (m5Step1 (fun mst x => m5InitPrin1KeyB checkAuth K mst x)))) = true := by
  refine (congrArg (checkHon2 (respBaseOutH S) (prfM5StShpH nNext))
    (evalCompR_mapMkPrim pqMkHooksHonest true [o1] (.cons (prfM5StShpH n0N, n0N) .nil)
      (m5Step1 (fun mst x => m5InitPrin1KeyB checkAuth K mst x)))).trans ?_
  cases checkAuth <;> as_aux_lemma => krfl

private theorem eval_prfCorrupt_dom (checkAuth : Bool) (K : ℕ) :
    checkWp2 prfRespOnOutW (prfM5StShpW nNext) 1000000 0 0 0
      (evalCompR pqPrfMkIface pqMkHooksDom true [o1, o1] (.cons (prfM5StShpW n0N, n0N) .nil)
        (rawMkPrimLift1 (m5Step1 (fun mst x => m5CorruptB checkAuth K mst x)))) = true := by
  refine (congrArg (checkWp2 prfRespOnOutW (prfM5StShpW nNext) 1000000 0 0 0)
    (evalCompR_mapMkPrim pqMkHooksDom true [o1, o1] (.cons (prfM5StShpW n0N, n0N) .nil)
      (m5Step1 (fun mst x => m5CorruptB checkAuth K mst x)))).trans ?_
  cases checkAuth <;> as_aux_lemma => krfl

private theorem eval_prfCorrupt_short (checkAuth : Bool) (K : ℕ) :
    checkShort (evalCompR pqPrfMkIface pqMkHooksShort true [o1, o1] (.cons (prfM5StShpW n0N, n0N) .nil)
      (rawMkPrimLift1 (m5Step1 (fun mst x => m5CorruptB checkAuth K mst x)))) = true := by
  refine (congrArg checkShort
    (evalCompR_mapMkPrim pqMkHooksShort true [o1, o1] (.cons (prfM5StShpW n0N, n0N) .nil)
      (m5Step1 (fun mst x => m5CorruptB checkAuth K mst x)))).trans ?_
  cases checkAuth <;> as_aux_lemma => krfl

private theorem eval_prfCorrupt_hon (checkAuth : Bool) (K : ℕ) (S : Setup) :
    checkHon2 (respBaseOutH S) (prfM5StShpH nNext)
      (evalCompR pqPrfMkIface pqMkHooksHonest true [o1, o1] (.cons (prfM5StShpH n0N, n0N) .nil)
        (rawMkPrimLift1 (m5Step1 (fun mst x => m5CorruptB checkAuth K mst x)))) = true := by
  refine (congrArg (checkHon2 (respBaseOutH S) (prfM5StShpH nNext))
    (evalCompR_mapMkPrim pqMkHooksHonest true [o1, o1] (.cons (prfM5StShpH n0N, n0N) .nil)
      (m5Step1 (fun mst x => m5CorruptB checkAuth K mst x)))).trans ?_
  cases checkAuth <;> as_aux_lemma => krfl

private theorem eval_prfGenSpk_dom (checkAuth : Bool) (K : ℕ) :
    checkWp2 prfRespOnOutW (prfM5StShpW nNext) 85000000 0 0 0
      (evalCompR pqPrfMkIface pqMkHooksDom true [o1, o1] (.cons (prfM5StShpW n0N, (n0N, n0N)) .nil)
        (rawMkPrimLift1 (m5Step1 (fun mst x => m5GenSpkB checkAuth K mst x)))) = true := by
  refine (congrArg (checkWp2 prfRespOnOutW (prfM5StShpW nNext) 85000000 0 0 0)
    (evalCompR_mapMkPrim pqMkHooksDom true [o1, o1] (.cons (prfM5StShpW n0N, (n0N, n0N)) .nil)
      (m5Step1 (fun mst x => m5GenSpkB checkAuth K mst x)))).trans ?_
  cases checkAuth <;> as_aux_lemma => krfl

private theorem eval_prfGenSpk_short (checkAuth : Bool) (K : ℕ) :
    checkShort (evalCompR pqPrfMkIface pqMkHooksShort true [o1, o1] (.cons (prfM5StShpW n0N, (n0N, n0N)) .nil)
      (rawMkPrimLift1 (m5Step1 (fun mst x => m5GenSpkB checkAuth K mst x)))) = true := by
  refine (congrArg checkShort
    (evalCompR_mapMkPrim pqMkHooksShort true [o1, o1] (.cons (prfM5StShpW n0N, (n0N, n0N)) .nil)
      (m5Step1 (fun mst x => m5GenSpkB checkAuth K mst x)))).trans ?_
  cases checkAuth <;> as_aux_lemma => krfl

private theorem eval_prfGenSpk_hon (checkAuth : Bool) (K : ℕ) (S : Setup) :
    checkHon2 (respBaseOutH S) (prfM5StShpH nNext)
      (evalCompR pqPrfMkIface pqMkHooksHonest true [o1, o1] (.cons (prfM5StShpH n0N, (n0N, n0N)) .nil)
        (rawMkPrimLift1 (m5Step1 (fun mst x => m5GenSpkB checkAuth K mst x)))) = true := by
  refine (congrArg (checkHon2 (respBaseOutH S) (prfM5StShpH nNext))
    (evalCompR_mapMkPrim pqMkHooksHonest true [o1, o1] (.cons (prfM5StShpH n0N, (n0N, n0N)) .nil)
      (m5Step1 (fun mst x => m5GenSpkB checkAuth K mst x)))).trans ?_
  cases checkAuth <;> as_aux_lemma => krfl

private theorem eval_prfGenOpk_dom (checkAuth : Bool) (K : ℕ) :
    checkWp2 prfRespOnOutW (prfM5StShpW nNext) 20000000 0 0 0
      (evalCompR pqPrfMkIface pqMkHooksDom true [o1] (.cons (prfM5StShpW n0N, (n0N, (n0N, n0N))) .nil)
        (rawMkPrimLift1 (m5Step1 (fun mst x => m5GenOpkB checkAuth K mst x)))) = true := by
  refine (congrArg (checkWp2 prfRespOnOutW (prfM5StShpW nNext) 20000000 0 0 0)
    (evalCompR_mapMkPrim pqMkHooksDom true [o1] (.cons (prfM5StShpW n0N, (n0N, (n0N, n0N))) .nil)
      (m5Step1 (fun mst x => m5GenOpkB checkAuth K mst x)))).trans ?_
  cases checkAuth <;> as_aux_lemma => krfl

private theorem eval_prfGenOpk_short (checkAuth : Bool) (K : ℕ) :
    checkShort (evalCompR pqPrfMkIface pqMkHooksShort true [o1] (.cons (prfM5StShpW n0N, (n0N, (n0N, n0N))) .nil)
      (rawMkPrimLift1 (m5Step1 (fun mst x => m5GenOpkB checkAuth K mst x)))) = true := by
  refine (congrArg checkShort
    (evalCompR_mapMkPrim pqMkHooksShort true [o1] (.cons (prfM5StShpW n0N, (n0N, (n0N, n0N))) .nil)
      (m5Step1 (fun mst x => m5GenOpkB checkAuth K mst x)))).trans ?_
  cases checkAuth <;> as_aux_lemma => krfl

private theorem eval_prfGenOpk_hon (checkAuth : Bool) (K : ℕ) (S : Setup) :
    checkHon2 (respBaseOutH S) (prfM5StShpH nNext)
      (evalCompR pqPrfMkIface pqMkHooksHonest true [o1] (.cons (prfM5StShpH n0N, (n0N, (n0N, n0N))) .nil)
        (rawMkPrimLift1 (m5Step1 (fun mst x => m5GenOpkB checkAuth K mst x)))) = true := by
  refine (congrArg (checkHon2 (respBaseOutH S) (prfM5StShpH nNext))
    (evalCompR_mapMkPrim pqMkHooksHonest true [o1] (.cons (prfM5StShpH n0N, (n0N, (n0N, n0N))) .nil)
      (m5Step1 (fun mst x => m5GenOpkB checkAuth K mst x)))).trans ?_
  cases checkAuth <;> as_aux_lemma => krfl

private theorem eval_prfRegister_dom (checkAuth : Bool) :
    checkWp2 prfRespOnOutW (prfM5StShpW nNext) 80000000 0 0 0
      (evalCompR pqPrfMkIface pqMkHooksDom true [] (.cons (prfM5StShpW n0N, bMaxM) .nil)
        (rawMkPrimLift1 (m5Step1 (fun mst x => m5RegisterB checkAuth mst x)))) = true := by
  refine (congrArg (checkWp2 prfRespOnOutW (prfM5StShpW nNext) 80000000 0 0 0)
    (evalCompR_mapMkPrim pqMkHooksDom true [] (.cons (prfM5StShpW n0N, bMaxM) .nil)
      (m5Step1 (fun mst x => m5RegisterB checkAuth mst x)))).trans ?_
  cases checkAuth <;> as_aux_lemma => krfl

private theorem eval_prfRegister_short (checkAuth : Bool) :
    checkShort (evalCompR pqPrfMkIface pqMkHooksShort true [] (.cons (prfM5StShpW n0N, bMaxM) .nil)
      (rawMkPrimLift1 (m5Step1 (fun mst x => m5RegisterB checkAuth mst x)))) = true := by
  refine (congrArg checkShort
    (evalCompR_mapMkPrim pqMkHooksShort true [] (.cons (prfM5StShpW n0N, bMaxM) .nil)
      (m5Step1 (fun mst x => m5RegisterB checkAuth mst x)))).trans ?_
  cases checkAuth <;> as_aux_lemma => krfl

private theorem eval_prfRegister_hon (checkAuth : Bool) (S : Setup) :
    checkHon2 (respBaseOutH S) (prfM5StShpH nNext)
      (evalCompR pqPrfMkIface pqMkHooksHonest true [] (.cons (prfM5StShpH n0N, bMaxM) .nil)
        (rawMkPrimLift1 (m5Step1 (fun mst x => m5RegisterB checkAuth mst x)))) = true := by
  refine (congrArg (checkHon2 (respBaseOutH S) (prfM5StShpH nNext))
    (evalCompR_mapMkPrim pqMkHooksHonest true [] (.cons (prfM5StShpH n0N, bMaxM) .nil)
      (m5Step1 (fun mst x => m5RegisterB checkAuth mst x)))).trans ?_
  cases checkAuth <;> as_aux_lemma => krfl

/-! ### Per-Arm `recv` Certs (`ckRecv`, `mkRecv`) -/

private theorem eval_ckRecvInit_dom (S : Setup) (b : QueryBudget) :
    checkWp1 (prfM5StShpW n0N, slotMetaShpW n0N) 100 0 0 0
      (evalCompR pqAuthPrimIface pqPrimHooksDom true [] (.cons (b32, b32) .nil)
        (rawPrimLift1 (prfCkRecvInitLegC S b))) = true := by
  refine (congrArg (checkWp1 (prfM5StShpW n0N, slotMetaShpW n0N) 100 0 0 0)
    (evalCompR_mapPrim pqPrimHooksDom true [] (.cons (b32, b32) .nil)
      (prfCkRecvInitLegC S b))).trans ?_
  as_aux_lemma => krfl

private theorem eval_ckRecvInit_hon (S : Setup) (b : QueryBudget) :
    checkHon1 (prfM5StShpH n0N, slotMetaShpH n0N)
      (evalCompR pqAuthPrimIface pqPrimHooksHonest true [] (.cons (b32, b32) .nil)
        (rawPrimLift1 (prfCkRecvInitLegC S b))) = true := by
  refine (congrArg (checkHon1 (prfM5StShpH n0N, slotMetaShpH n0N))
    (evalCompR_mapPrim pqPrimHooksHonest true [] (.cons (b32, b32) .nil)
      (prfCkRecvInitLegC S b))).trans ?_
  as_aux_lemma => krfl

private theorem eval_mkRecvInit_dom (S : Setup) (b : QueryBudget) :
    checkWp1 (prfM5StShpW n0N, slotMetaShpW n0N) 60000 0 0 0
      (evalCompR pqPrfMkIface pqMkHooksDom true [] (.cons () .nil)
        (rawMkLift1 (prfMkRecvInitLegC S b))) = true := by
  refine (congrArg (checkWp1 (prfM5StShpW n0N, slotMetaShpW n0N) 60000 0 0 0)
    (evalCompR_mapMk pqMkHooksDom true [] (.cons () .nil)
      (prfMkRecvInitLegC S b))).trans ?_
  as_aux_lemma => krfl

private theorem eval_mkRecvInit_hon (S : Setup) (b : QueryBudget) :
    checkHon1 (prfM5StShpH n0N, slotMetaShpH n0N)
      (evalCompR pqPrfMkIface pqMkHooksHonest true [] (.cons () .nil)
        (rawMkLift1 (prfMkRecvInitLegC S b))) = true := by
  refine (congrArg (checkHon1 (prfM5StShpH n0N, slotMetaShpH n0N))
    (evalCompR_mapMk pqMkHooksHonest true [] (.cons () .nil)
      (prfMkRecvInitLegC S b))).trans ?_
  as_aux_lemma => krfl

private theorem eval_slotRecvP_dom (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    checkWp1 (((prfRespOnOutW, prfM5StShpW nNext), slotMetaShpW nNext), prfIdealShpW nNext)
      4450000000 900000000 200000 0
      (evalCompR pqAuthPrimIface pqPrimHooksDom true (tsSlotRecv opk)
        (env1 (((prfM5StShpW n0N, slotMetaShpW n0N), recvShW), prfIdealShpW n0N))
        (rawPrimLift1 (m5SlotRecvPrimClosedHC S K_on K_ro opk))) = true := by
  refine (congrArg (checkWp1 (((prfRespOnOutW, prfM5StShpW nNext), slotMetaShpW nNext), prfIdealShpW nNext)
      4450000000 900000000 200000 0)
    (evalCompR_mapPrim pqPrimHooksDom true (tsSlotRecv opk)
      (.cons (((prfM5StShpW n0N, slotMetaShpW n0N), recvShW), prfIdealShpW n0N) .nil)
      (m5SlotRecvPrimClosedHC S K_on K_ro opk))).trans ?_
  cases opk <;> as_aux_lemma => krfl

private theorem eval_slotRecvP_short32 (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    checkShort
      (evalCompR pqPrfMkIface pqMkHooksShort true (tsSlotRecv opk)
        (env1 (((prfM5StShpW n0N, slotMetaShpW n0N), recvShLen32), prfIdealShpW n0N))
        (rawMkPrimLift1 (m5SlotRecvPrimClosedHC S K_on K_ro opk))) = true := by
  refine (congrArg checkShort
    (evalCompR_mapMkPrim pqMkHooksShort true (tsSlotRecv opk)
      (.cons (((prfM5StShpW n0N, slotMetaShpW n0N), recvShLen32), prfIdealShpW n0N) .nil)
      (m5SlotRecvPrimClosedHC S K_on K_ro opk))).trans ?_
  cases opk <;> as_aux_lemma => krfl

private theorem eval_slotRecvP_hon (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    checkHon1 (t := embedTy _) (((respRecvOutH S, prfM5StShpH nNext), slotMetaShpH nNext), prfIdealShpH nNext)
      (evalCompR pqAuthPrimIface pqPrimHooksHonest true (tsSlotRecv opk)
        (env1 (((prfM5StShpH n0N, slotMetaShpH n0N), recvShH), prfIdealShpH n0N))
        (rawPrimLift1 (m5SlotRecvPrimClosedHC S K_on K_ro opk))) = true := by
  refine (congrArg (checkHon1 (t := embedTy _) (((respRecvOutH S, prfM5StShpH nNext), slotMetaShpH nNext), prfIdealShpH nNext))
    (evalCompR_mapPrim pqPrimHooksHonest true (tsSlotRecv opk)
      (.cons (((prfM5StShpH n0N, slotMetaShpH n0N), recvShH), prfIdealShpH n0N) .nil)
      (m5SlotRecvPrimClosedHC S K_on K_ro opk))).trans ?_
  cases opk <;> as_aux_lemma => krfl

private theorem eval_slotRecvP_honSt (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    checkHon1 (t := embedTy _) (((RShp.join authRespAtomicTy prfRespOnOutW (respRecvOutH S), prfM5StShpH nNext),
        slotMetaShpH nNext), prfIdealShpH nNext)
      (evalCompR pqAuthPrimIface pqPrimHooksHonest true (tsSlotRecv opk)
        (env1 (((prfM5StShpH n0N, slotMetaShpH n0N), recvShW), prfIdealShpH n0N))
        (rawPrimLift1 (m5SlotRecvPrimClosedHC S K_on K_ro opk))) = true := by
  refine (congrArg (checkHon1 (t := embedTy _) (((RShp.join authRespAtomicTy prfRespOnOutW (respRecvOutH S), prfM5StShpH nNext),
        slotMetaShpH nNext), prfIdealShpH nNext))
    (evalCompR_mapPrim pqPrimHooksHonest true (tsSlotRecv opk)
      (.cons (((prfM5StShpH n0N, slotMetaShpH n0N), recvShW), prfIdealShpH n0N) .nil)
      (m5SlotRecvPrimClosedHC S K_on K_ro opk))).trans ?_
  cases opk <;> as_aux_lemma => krfl

private theorem eval_slotRecvP_shortKem (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    checkHon1 (t := embedTy _) (((respRecvShortKemOutH S, prfM5StShpH nNext), slotMetaShpH nNext), prfIdealShpH nNext)
      (evalCompR pqAuthPrimIface pqPrimHooksHonest true (tsSlotRecv opk)
        (env1 (((prfM5StShpH n0N, slotMetaShpH n0N), recvShShortH), prfIdealShpH n0N))
        (rawPrimLift1 (m5SlotRecvPrimClosedHC S K_on K_ro opk))) = true := by
  refine (congrArg (checkHon1 (t := embedTy _) (((respRecvShortKemOutH S, prfM5StShpH nNext), slotMetaShpH nNext), prfIdealShpH nNext))
    (evalCompR_mapPrim pqPrimHooksHonest true (tsSlotRecv opk)
      (.cons (((prfM5StShpH n0N, slotMetaShpH n0N), recvShShortH), prfIdealShpH n0N) .nil)
      (m5SlotRecvPrimClosedHC S K_on K_ro opk))).trans ?_
  cases opk <;> as_aux_lemma => krfl

private theorem eval_slotRecvC_dom (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    checkWp1 (((prfRespOnOutW, prfM5StShpW nNext), slotMetaShpW nNext), prfIdealShpW nNext)
      4150000000 900000000 200000 0
      (evalCompR pqPrfMkIface pqMkHooksDom true (tsSlotRecv opk)
        (env1 (((prfM5StShpW n0N, slotMetaShpW n0N), recvShW), prfIdealShpW n0N))
        (rawMkLift1 (m5SlotRecvChalClosedHC S K_on K_ro opk))) = true := by
  refine (congrArg (checkWp1 (((prfRespOnOutW, prfM5StShpW nNext), slotMetaShpW nNext), prfIdealShpW nNext)
      4150000000 900000000 200000 0)
    (evalCompR_mapMk pqMkHooksDom true (tsSlotRecv opk)
      (.cons (((prfM5StShpW n0N, slotMetaShpW n0N), recvShW), prfIdealShpW n0N) .nil)
      (m5SlotRecvChalClosedHC S K_on K_ro opk))).trans ?_
  cases opk <;> as_aux_lemma => krfl

private theorem eval_slotRecvC_short32 (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    checkShort
      (evalCompR pqPrfMkIface pqMkHooksShort true (tsSlotRecv opk)
        (env1 (((prfM5StShpW n0N, slotMetaShpW n0N), recvShLen32), prfIdealShpW n0N))
        (rawMkLift1 (m5SlotRecvChalClosedHC S K_on K_ro opk))) = true := by
  have hEq : evalCompR pqPrfMkIface pqMkHooksShort true (tsSlotRecv opk)
        (env1 (((prfM5StShpW n0N, slotMetaShpW n0N), recvShLen32), prfIdealShpW n0N))
        (rawMkLift1 (m5SlotRecvChalClosedHC S K_on K_ro opk)) =
      evalCompR pqPrfMkIface pqMkHooksShort true (tsSlotRecv opk)
        (env1 (((prfM5StShpW n0N, slotMetaShpW n0N), recvShLen32), prfIdealShpW n0N))
        (rawMkPrimLift1 (m5SlotRecvPrimClosedHC S K_on K_ro opk)) := by
    have h1 := (evalCompR_mapMk pqMkHooksShort true (tsSlotRecv opk)
        (.cons (((prfM5StShpW n0N, slotMetaShpW n0N), recvShLen32), prfIdealShpW n0N) .nil)
        (m5SlotRecvChalClosedHC S K_on K_ro opk)).trans
      (eval_slotRecvChal_eq_prim pqMkHooksShort true (fun _ _ => rfl) S K_on K_ro opk (tsSlotRecv opk)
        (.cons (((prfM5StShpW n0N, slotMetaShpW n0N), recvShLen32), prfIdealShpW n0N) .nil))
    exact h1.trans (evalCompR_mapMkPrim pqMkHooksShort true (tsSlotRecv opk)
      (.cons (((prfM5StShpW n0N, slotMetaShpW n0N), recvShLen32), prfIdealShpW n0N) .nil)
      (m5SlotRecvPrimClosedHC S K_on K_ro opk)).symm
  rw [hEq]; exact eval_slotRecvP_short32 S K_on K_ro opk

private theorem eval_slotRecvC_hon (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    checkHon1 (t := embedTy _) (((respRecvOutH S, prfM5StShpH nNext), slotMetaShpH nNext), prfIdealShpH nNext)
      (evalCompR pqPrfMkIface pqMkHooksHonest true (tsSlotRecv opk)
        (env1 (((prfM5StShpH n0N, slotMetaShpH n0N), recvShH), prfIdealShpH n0N))
        (rawMkLift1 (m5SlotRecvChalClosedHC S K_on K_ro opk))) = true := by
  have hEq : evalCompR pqPrfMkIface pqMkHooksHonest true (tsSlotRecv opk)
        (env1 (((prfM5StShpH n0N, slotMetaShpH n0N), recvShH), prfIdealShpH n0N))
        (rawMkLift1 (m5SlotRecvChalClosedHC S K_on K_ro opk)) =
      evalCompR pqAuthPrimIface pqPrimHooksHonest true (tsSlotRecv opk)
        (env1 (((prfM5StShpH n0N, slotMetaShpH n0N), recvShH), prfIdealShpH n0N))
        (rawPrimLift1 (m5SlotRecvPrimClosedHC S K_on K_ro opk)) := by
    have h1 := (evalCompR_mapMk pqMkHooksHonest true (tsSlotRecv opk)
        (.cons (((prfM5StShpH n0N, slotMetaShpH n0N), recvShH), prfIdealShpH n0N) .nil)
        (m5SlotRecvChalClosedHC S K_on K_ro opk)).trans
      (eval_slotRecvChal_eq_prim pqMkHooksHonest true (fun _ _ => rfl) S K_on K_ro opk (tsSlotRecv opk) _)
    rw [mkToPrimHooks_honest] at h1
    exact h1.trans (evalCompR_mapPrim pqPrimHooksHonest true (tsSlotRecv opk)
      (.cons (((prfM5StShpH n0N, slotMetaShpH n0N), recvShH), prfIdealShpH n0N) .nil)
      (m5SlotRecvPrimClosedHC S K_on K_ro opk)).symm
  rw [hEq]; exact eval_slotRecvP_hon S K_on K_ro opk

private theorem eval_slotRecvC_honSt (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    checkHon1 (t := embedTy _) (((RShp.join authRespAtomicTy prfRespOnOutW (respRecvOutH S), prfM5StShpH nNext),
        slotMetaShpH nNext), prfIdealShpH nNext)
      (evalCompR pqPrfMkIface pqMkHooksHonest true (tsSlotRecv opk)
        (env1 (((prfM5StShpH n0N, slotMetaShpH n0N), recvShW), prfIdealShpH n0N))
        (rawMkLift1 (m5SlotRecvChalClosedHC S K_on K_ro opk))) = true := by
  have hEq : evalCompR pqPrfMkIface pqMkHooksHonest true (tsSlotRecv opk)
        (env1 (((prfM5StShpH n0N, slotMetaShpH n0N), recvShW), prfIdealShpH n0N))
        (rawMkLift1 (m5SlotRecvChalClosedHC S K_on K_ro opk)) =
      evalCompR pqAuthPrimIface pqPrimHooksHonest true (tsSlotRecv opk)
        (env1 (((prfM5StShpH n0N, slotMetaShpH n0N), recvShW), prfIdealShpH n0N))
        (rawPrimLift1 (m5SlotRecvPrimClosedHC S K_on K_ro opk)) := by
    have h1 := (evalCompR_mapMk pqMkHooksHonest true (tsSlotRecv opk)
        (.cons (((prfM5StShpH n0N, slotMetaShpH n0N), recvShW), prfIdealShpH n0N) .nil)
        (m5SlotRecvChalClosedHC S K_on K_ro opk)).trans
      (eval_slotRecvChal_eq_prim pqMkHooksHonest true (fun _ _ => rfl) S K_on K_ro opk (tsSlotRecv opk) _)
    rw [mkToPrimHooks_honest] at h1
    exact h1.trans (evalCompR_mapPrim pqPrimHooksHonest true (tsSlotRecv opk)
      (.cons (((prfM5StShpH n0N, slotMetaShpH n0N), recvShW), prfIdealShpH n0N) .nil)
      (m5SlotRecvPrimClosedHC S K_on K_ro opk)).symm
  rw [hEq]; exact eval_slotRecvP_honSt S K_on K_ro opk

private theorem eval_slotRecvC_shortKem (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    checkHon1 (t := embedTy _) (((respRecvShortKemOutH S, prfM5StShpH nNext), slotMetaShpH nNext), prfIdealShpH nNext)
      (evalCompR pqPrfMkIface pqMkHooksHonest true (tsSlotRecv opk)
        (env1 (((prfM5StShpH n0N, slotMetaShpH n0N), recvShShortH), prfIdealShpH n0N))
        (rawMkLift1 (m5SlotRecvChalClosedHC S K_on K_ro opk))) = true := by
  have hEq : evalCompR pqPrfMkIface pqMkHooksHonest true (tsSlotRecv opk)
        (env1 (((prfM5StShpH n0N, slotMetaShpH n0N), recvShShortH), prfIdealShpH n0N))
        (rawMkLift1 (m5SlotRecvChalClosedHC S K_on K_ro opk)) =
      evalCompR pqAuthPrimIface pqPrimHooksHonest true (tsSlotRecv opk)
        (env1 (((prfM5StShpH n0N, slotMetaShpH n0N), recvShShortH), prfIdealShpH n0N))
        (rawPrimLift1 (m5SlotRecvPrimClosedHC S K_on K_ro opk)) := by
    have h1 := (evalCompR_mapMk pqMkHooksHonest true (tsSlotRecv opk)
        (.cons (((prfM5StShpH n0N, slotMetaShpH n0N), recvShShortH), prfIdealShpH n0N) .nil)
        (m5SlotRecvChalClosedHC S K_on K_ro opk)).trans
      (eval_slotRecvChal_eq_prim pqMkHooksHonest true (fun _ _ => rfl) S K_on K_ro opk (tsSlotRecv opk) _)
    rw [mkToPrimHooks_honest] at h1
    exact h1.trans (evalCompR_mapPrim pqPrimHooksHonest true (tsSlotRecv opk)
      (.cons (((prfM5StShpH n0N, slotMetaShpH n0N), recvShShortH), prfIdealShpH n0N) .nil)
      (m5SlotRecvPrimClosedHC S K_on K_ro opk)).symm
  rw [hEq]; exact eval_slotRecvP_shortKem S K_on K_ro opk

end DirectPrfCerts

/-! ### `compLitsLeBI`, `CapsOk`, `TagsSmall`, & `inRange` Certs -/

private theorem lits_emptyRoBothAvl :
    compLitsLeBI pqPrfMkIface rfl 4096 (.ret (I := pqPrfMkIface) (emptyRoBothAvlE (Γ := []))) = true := by krfl
private theorem lits_prfSync (cap : ℕ) :
    compLitsLeBI pqPrfMkIface rfl 4096 (syncBodyC (I := pqPrfMkIface) cap) = true := by krfl
private theorem lits_prfRo (cap : ℕ) :
    compLitsLeBI pqPrfMkIface rfl 4096 (roM5BodyC aiPrfMk cap) = true := by krfl
private theorem lits_prfRoRoot (cap : ℕ) :
    compLitsLeBI pqPrfMkIface rfl 4096 (roRootM5BodyC aiPrfMk cap) = true := by krfl
private theorem lits_slotRo (cap : ℕ) :
    compLitsLeBI pqPrfMkIface rfl 4096 (slotRoArmC aiPrfMk cap (Γ := [])) = true := by krfl
private theorem lits_slotRoRoot (cap : ℕ) :
    compLitsLeBI pqPrfMkIface rfl 4096 (slotRoRootArmC aiPrfMk cap (Γ := [])) = true := by krfl
private theorem compLitsLeBI_embedPrim {Γ t} (c : Comp pqAtomicOps pqAuthPrimIface Γ t) :
    compLitsLeBI pqPrfMkIface rfl 4096 (embedPrim msgKeyPrfOracle c) =
      compLitsLeBI pqAuthPrimIface rfl 4096 c := by
  induction c <;> simp [compLitsLeBI, embedPrim, *]

section DirectStaticCerts
attribute [local irreducible] compLoopCaps compLitsLeBI

private theorem lits_prfInitPrin (checkAuth : Bool) (K : ℕ) :
    compLitsLeBI pqPrfMkIface rfl 4096 (rawMkPrimLift1 (m5Step1 (fun mst x => m5InitPrin1KeyB checkAuth K mst x))) = true := by
  refine ((compLitsLeBI_embedPrim _).trans (compLitsLeBI_mapPrim 4096 _)).trans ?_
  cases checkAuth <;> as_aux_lemma => krfl
private theorem lits_prfCorrupt (checkAuth : Bool) (K : ℕ) :
    compLitsLeBI pqPrfMkIface rfl 4096 (rawMkPrimLift1 (m5Step1 (fun mst x => m5CorruptB checkAuth K mst x))) = true := by
  refine ((compLitsLeBI_embedPrim _).trans (compLitsLeBI_mapPrim 4096 _)).trans ?_
  cases checkAuth <;> as_aux_lemma => krfl
private theorem lits_prfGenSpk (checkAuth : Bool) (K : ℕ) :
    compLitsLeBI pqPrfMkIface rfl 4096 (rawMkPrimLift1 (m5Step1 (fun mst x => m5GenSpkB checkAuth K mst x))) = true := by
  refine ((compLitsLeBI_embedPrim _).trans (compLitsLeBI_mapPrim 4096 _)).trans ?_
  cases checkAuth <;> as_aux_lemma => krfl
private theorem lits_prfGenOpk (checkAuth : Bool) (K : ℕ) :
    compLitsLeBI pqPrfMkIface rfl 4096 (rawMkPrimLift1 (m5Step1 (fun mst x => m5GenOpkB checkAuth K mst x))) = true := by
  refine ((compLitsLeBI_embedPrim _).trans (compLitsLeBI_mapPrim 4096 _)).trans ?_
  cases checkAuth <;> as_aux_lemma => krfl
private theorem lits_prfRegister (checkAuth : Bool) :
    compLitsLeBI pqPrfMkIface rfl 4096 (rawMkPrimLift1 (m5Step1 (fun mst x => m5RegisterB checkAuth mst x))) = true := by
  refine ((compLitsLeBI_embedPrim _).trans (compLitsLeBI_mapPrim 4096 _)).trans ?_
  cases checkAuth <;> as_aux_lemma => krfl
private theorem lits_slotRecvP (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    compLitsLeBI pqAuthPrimIface rfl 4096 (rawPrimLift1 (m5SlotRecvPrimClosedHC S K_on K_ro opk)) = true := by
  refine (compLitsLeBI_mapPrim 4096 (m5SlotRecvPrimClosedHC S K_on K_ro opk)).trans ?_
  cases opk <;> as_aux_lemma => krfl

private theorem lits_slotRecvC (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    compLitsLeBI pqPrfMkIface rfl 4096 (rawMkLift1 (m5SlotRecvChalClosedHC S K_on K_ro opk)) = true := by
  rw [compLitsLeBI_mapMk, compLitsLeBPq_slotRecvChal, ← compLitsLeBI_mapPrim]
  exact lits_slotRecvP S K_on K_ro opk

end DirectStaticCerts

private theorem lits_ckRecvInit (S : Setup) (b : QueryBudget) {N0 : ℕ} (hK : b.q_total ≤ N0) :
    CompNatLitsOk pqAuthPrimIface N0 (AuthAtomicSmpOk N0) (rawPrimLift1 (prfCkRecvInitLegC S b)) :=
  ⟨⟨(Nat.min_le_left _ _).trans hK, trivial⟩, ⟨⟨trivial, trivial⟩, compNatLitsOk_of_leBI _ rfl (Nat.zero_le N0) _ (by krfl)⟩⟩

private theorem lits_mkRecvInit (S : Setup) (b : QueryBudget) {N0 : ℕ} (hK : b.q_total ≤ N0) :
    CompNatLitsOk pqPrfMkIface N0 (AuthAtomicSmpOk N0) (rawMkLift1 (prfMkRecvInitLegC S b)) :=
  ⟨⟨(Nat.min_le_left _ _).trans hK, trivial⟩, ⟨⟨trivial, trivial⟩, compNatLitsOk_of_leBI _ rfl (Nat.zero_le N0) _ (by krfl)⟩⟩

private theorem tagsSmall_prf {N0 : ℕ} (hN : 4 ≤ N0) (opk : Bool) :
    TagsSmall N0 tsFin ∧ TagsSmall N0 tsSend ∧ TagsSmall N0 (tsCkRecv opk) ∧
      TagsSmall N0 (tsMkRecv opk) ∧ TagsSmall N0 (tsSlotRecv opk) ∧
      TagsSmall N0 tsSync ∧ TagsSmall N0 [cK, cK] ∧ TagsSmall N0 [o1] ∧ TagsSmall N0 [o1, o1] := by
  refine ⟨by simp [tsFin, TagsSmall, FuelTag.small, o1, o4],
    by simp [tsSend, TagsSmall, FuelTag.small, o1, r1],
    by cases opk <;> simp [tsCkRecv, TagsSmall, FuelTag.small, o1, r1],
    by cases opk <;> simp [tsMkRecv, TagsSmall, FuelTag.small, o1, r1],
    by cases opk <;> simp [tsSlotRecv, TagsSmall, FuelTag.small, o1, r1],
    by simp [tsSync, TagsSmall, FuelTag.small, c1, cK]; omega,
    by simp [TagsSmall, FuelTag.small, cK], by simp [TagsSmall, FuelTag.small, o1],
    by simp [TagsSmall, FuelTag.small, o1]⟩

private theorem capsOk_prfCore (F : AuthKindFuels) :
    CapsOk F (compLoopCaps pqPrfMkIface (syncBodyC (I := pqPrfMkIface) F.K_cap)) tsSync ∧
    CapsOk F (compLoopCaps pqPrfMkIface (roM5BodyC aiPrfMk F.K_cap)) [cK, cK] ∧
    CapsOk F (compLoopCaps pqPrfMkIface (roRootM5BodyC aiPrfMk F.K_cap)) [cK, cK] ∧
    CapsOk F (compLoopCaps pqPrfMkIface (slotRoArmC aiPrfMk F.K_cap (Γ := []))) [cK, cK] ∧
    CapsOk F (compLoopCaps pqPrfMkIface (slotRoRootArmC aiPrfMk F.K_cap (Γ := []))) [cK, cK] := by
  let hA := Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlHeightCap F.K_cap
  rw [show compLoopCaps pqPrfMkIface (syncBodyC (I := pqPrfMkIface) F.K_cap) = [1, hA, hA, 1, hA, hA] by krfl,
    show compLoopCaps pqPrfMkIface (roM5BodyC aiPrfMk F.K_cap) = [hA, hA] by krfl,
    show compLoopCaps pqPrfMkIface (roRootM5BodyC aiPrfMk F.K_cap) = [hA, hA] by krfl,
    show compLoopCaps pqPrfMkIface (slotRoArmC aiPrfMk F.K_cap (Γ := [])) = [hA, hA] by krfl,
    show compLoopCaps pqPrfMkIface (slotRoRootArmC aiPrfMk F.K_cap (Γ := [])) = [hA, hA] by krfl]
  have h1 : 1 ≤ c1.eval F := by simp [c1, FuelTag.eval]
  have hk : hA ≤ cK.eval F := by
    have h := avlHeightCap_le_two_bits_add_two F.K_cap
    dsimp only [hA, cK, FuelTag.eval]; omega
  exact ⟨⟨h1, hk, hk, h1, hk, hk, trivial⟩, ⟨hk, hk, trivial⟩, ⟨hk, hk, trivial⟩,
    ⟨hk, hk, trivial⟩, ⟨hk, hk, trivial⟩⟩

section DirectCapsCerts
attribute [local irreducible] compLoopCaps

private theorem capsOk_prfBase (F : AuthKindFuels) (checkAuth : Bool) :
    CapsOk F (compLoopCaps pqPrfMkIface (rawMkPrimLift1 (m5Step1 (fun mst x => m5InitPrin1KeyB checkAuth F.K_on mst x)))) [o1] ∧
    CapsOk F (compLoopCaps pqPrfMkIface (rawMkPrimLift1 (m5Step1 (fun mst x => m5CorruptB checkAuth F.K_on mst x)))) [o1, o1] ∧
    CapsOk F (compLoopCaps pqPrfMkIface (rawMkPrimLift1 (m5Step1 (fun mst x => m5GenSpkB checkAuth F.K_on mst x)))) [o1, o1] ∧
    CapsOk F (compLoopCaps pqPrfMkIface (rawMkPrimLift1 (m5Step1 (fun mst x => m5GenOpkB checkAuth F.K_on mst x)))) [o1] ∧
    CapsOk F (compLoopCaps pqPrfMkIface (rawMkPrimLift1 (m5Step1 (fun mst x => m5RegisterB checkAuth mst x)))) [] := by
  have hc1 : compLoopCaps pqPrfMkIface (rawMkPrimLift1 (m5Step1 (fun mst x => m5InitPrin1KeyB checkAuth F.K_on mst x))) = [F.K_on] := by
    refine ((compLoopCaps_embedPrim _).trans (compLoopCaps_mapPrim _)).trans ?_; cases checkAuth <;> as_aux_lemma => krfl
  have hc2 : compLoopCaps pqPrfMkIface (rawMkPrimLift1 (m5Step1 (fun mst x => m5CorruptB checkAuth F.K_on mst x))) = [F.K_on, F.K_on] := by
    refine ((compLoopCaps_embedPrim _).trans (compLoopCaps_mapPrim _)).trans ?_; cases checkAuth <;> as_aux_lemma => krfl
  have hc3 : compLoopCaps pqPrfMkIface (rawMkPrimLift1 (m5Step1 (fun mst x => m5GenSpkB checkAuth F.K_on mst x))) = [F.K_on, F.K_on] := by
    refine ((compLoopCaps_embedPrim _).trans (compLoopCaps_mapPrim _)).trans ?_; cases checkAuth <;> as_aux_lemma => krfl
  have hc4 : compLoopCaps pqPrfMkIface (rawMkPrimLift1 (m5Step1 (fun mst x => m5GenOpkB checkAuth F.K_on mst x))) = [F.K_on] := by
    refine ((compLoopCaps_embedPrim _).trans (compLoopCaps_mapPrim _)).trans ?_; cases checkAuth <;> as_aux_lemma => krfl
  have hc5 : compLoopCaps pqPrfMkIface (rawMkPrimLift1 (m5Step1 (fun mst x => m5RegisterB checkAuth mst x))) = [] := by
    refine ((compLoopCaps_embedPrim _).trans (compLoopCaps_mapPrim _)).trans ?_; cases checkAuth <;> as_aux_lemma => krfl
  rw [hc1, hc2, hc3, hc4, hc5]
  have h1 : F.K_on ≤ o1.eval F := by simp [o1, FuelTag.eval]
  exact ⟨⟨h1, trivial⟩, ⟨h1, h1, trivial⟩, ⟨h1, h1, trivial⟩, ⟨h1, trivial⟩, trivial⟩

private theorem capsOk_slotRecvL (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    CapsOk F (let m := min F.K_on S.N_dh
      [F.K_on, m] ++ List.replicate (if opk then 5 else 4) F.K_on ++
        [m, m, F.K_ro, F.K_ro, F.K_ro, F.K_on, F.K_ro, F.K_ro, F.K_ro,
         F.K_on, F.K_on, F.K_on, F.K_on, m, m, m, m]) (tsSlotRecv opk) := by
  obtain ⟨h1, hm, hr⟩ := capsOk_o1_hm_hr S F
  cases opk
  · exact ⟨h1, hm, h1, h1, h1, h1, hm, hm, hr, hr, hr, h1, hr, hr, hr, h1, h1, h1, h1, hm, hm, hm, hm, trivial⟩
  · exact ⟨h1, hm, h1, h1, h1, h1, h1, hm, hm, hr, hr, hr, h1, hr, hr, hr, h1, h1, h1, h1, hm, hm, hm, hm, trivial⟩

private theorem capsOk_slotRecvP (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    CapsOk F (compLoopCaps pqAuthPrimIface (rawPrimLift1 (m5SlotRecvPrimClosedHC S F.K_on F.K_ro opk))) (tsSlotRecv opk) ∧
    CapsOk F (compLoopCaps pqPrfMkIface (rawMkPrimLift1 (m5SlotRecvPrimClosedHC S F.K_on F.K_ro opk))) (tsSlotRecv opk) := by
  have hc : compLoopCaps pqAuthPrimIface (rawPrimLift1 (m5SlotRecvPrimClosedHC S F.K_on F.K_ro opk)) =
      let m := min F.K_on S.N_dh
      [F.K_on, m] ++ List.replicate (if opk then 5 else 4) F.K_on ++
        [m, m, F.K_ro, F.K_ro, F.K_ro, F.K_on, F.K_ro, F.K_ro, F.K_ro,
         F.K_on, F.K_on, F.K_on, F.K_on, m, m, m, m] := by
    refine (compLoopCaps_mapPrim _).trans ?_; cases opk <;> as_aux_lemma => krfl
  rw [rawMkPrimLift1, compLoopCaps_embedPrim, hc]
  exact ⟨capsOk_slotRecvL S F opk, capsOk_slotRecvL S F opk⟩

private theorem capsOk_slotRecvC (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    CapsOk F (compLoopCaps pqPrfMkIface (rawMkLift1 (m5SlotRecvChalClosedHC S F.K_on F.K_ro opk))) (tsSlotRecv opk) := by
  rw [compLoopCaps_mapMk, compLoopCapsPq_slotRecvChal, ← compLoopCaps_mapPrim]
  exact (capsOk_slotRecvP S F opk).1

end DirectCapsCerts

private theorem ckRecv_inRange_all (S : Setup) (b : QueryBudget) :
    compQPred (authPTagInRangeB tightWidths) (clampPhase1 (prfCkRecv1KeyKindProgH S b).init) = true ∧
    compQPred (authPTagInRangeB tightWidths) (prfCkRecv1KeyKindProgH S b).handle = true ∧
    compQPred (authPTagInRangeB tightWidths) (prfCkRecv1KeyKindProgH S b).finish = true :=
  ⟨by krfl, by krfl, by krfl⟩

private theorem mkRecv_inRange_all (S : Setup) (b : QueryBudget) :
    compQPred (prfMkTagInRangeB tightWidths) (prfMkRecv1KeyKindProgH S b).init = true ∧
    compQPred (prfMkTagInRangeB tightWidths) (prfMkRecv1KeyKindProgH S b).handle = true ∧
    compQPred (prfMkTagInRangeB tightWidths) (prfMkRecv1KeyKindProgH S b).finish = true :=
  ⟨by krfl, by krfl, by krfl⟩

end KrflCerts

/-! ## §3. Shared `CompOkAt` Certificate Drivers, `PrfMode`, & Generic Dispatchers -/

section SharedCombinators

private theorem cert_prim_dom1 {w M N0 : ℕ} {F : AuthKindFuels}
    (hCtx : RegimeCtx w M N0 F) (hM : M ≤ 116508)
    {Γ t} {ts : List FuelTag} {ε : REnv Γ} {c : Comp pqAtomicOps pqAuthPrimIface Γ t}
    {outS : RShp t} {c0 c1 c2 c3 : ℕ}
    (hE : checkWp1 outS c0 c1 c2 c3 (evalCompR pqAuthPrimIface pqPrimHooksDom true ts ε c) = true)
    (hCaps : CapsOk F (compLoopCaps pqAuthPrimIface c) ts) (hSm : TagsSmall N0 ts)
    (hLits : CompNatLitsOk
      pqAuthPrimIface N0 (AuthAtomicSmpOk N0) c)
    (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ) (hρ : AbsEnv.Sat pqBaseAbs w (ε.toAbsEnv M 0 N0) ρ)
    {P : t.denote → Prop} {cap : ℕ}
    (hP : ∀ y, AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M 0 N0 t outS) y → P y)
    (hCap : c0 + c1 * F.K_on + c2 * F.K_ro + c3 * (2 * bits F.K_cap + 2) ≤ cap) :
    CompOkAt pqAuthPrimIface w pqPrimRawAns
      (fun g x => AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17) g x ∧ AuthPTagDomSmall g x)
      (pqPrimRawSiteDPlus w) c ρ P cap :=
  compOkAt_of_checkWp1 pqAuthPrimIface rfl hCtx (pqPrimHooksDom_sound_plus hCtx.hw192 hM)
    hE hCaps hSm hLits ρ hF hρ hP hCap

private theorem cert_mk_dom1 {w M N0 : ℕ} {F : AuthKindFuels}
    (hCtx : RegimeCtx w M N0 F) (hM : M ≤ 116508)
    {Γ t} {ts : List FuelTag} {ε : REnv Γ} {c : Comp pqAtomicOps pqPrfMkIface Γ t}
    {outS : RShp t} {c0 c1 c2 c3 : ℕ}
    (hE : checkWp1 outS c0 c1 c2 c3 (evalCompR pqPrfMkIface pqMkHooksDom true ts ε c) = true)
    (hCaps : CapsOk F (compLoopCaps pqPrfMkIface c) ts) (hSm : TagsSmall N0 ts)
    (hLits : CompNatLitsOk
      pqPrfMkIface N0 (AuthAtomicSmpOk N0) c)
    (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ) (hρ : AbsEnv.Sat pqBaseAbs w (ε.toAbsEnv M 0 N0) ρ)
    {P : t.denote → Prop} {cap : ℕ}
    (hP : ∀ y, AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M 0 N0 t outS) y → P y)
    (hCap : c0 + c1 * F.K_on + c2 * F.K_ro + c3 * (2 * bits F.K_cap + 2) ≤ cap) :
    CompOkAt pqPrfMkIface w pqMkRawAns
      (fun g x => AuthMkDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17) g x ∧ PrfMkDomSmall g x)
      (pqMkRawSiteDPlus w) c ρ P cap :=
  compOkAt_of_checkWp1 pqPrfMkIface rfl hCtx (pqMkHooksDom_sound_plus hCtx.hw192 hM)
    hE hCaps hSm hLits ρ hF hρ hP hCap

private theorem cert_mk_dom2 {w M N0 : ℕ} {F : AuthKindFuels}
    (hCtx : RegimeCtx w M N0 F) (hM : M ≤ 116508)
    {Γ t1 t2} {ts : List FuelTag} {ε : REnv Γ}
    {c : Comp pqAtomicOps pqPrfMkIface Γ (.prod t1 t2)}
    {out1 : RShp t1} {out2 : RShp t2} {c0 c1 c2 c3 : ℕ}
    (hE : checkWp2 out1 out2 c0 c1 c2 c3 (evalCompR pqPrfMkIface pqMkHooksDom true ts ε c) = true)
    (hCaps : CapsOk F (compLoopCaps pqPrfMkIface c) ts) (hSm : TagsSmall N0 ts)
    (hLits : CompNatLitsOk
      pqPrfMkIface N0 (AuthAtomicSmpOk N0) c)
    (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ) (hρ : AbsEnv.Sat pqBaseAbs w (ε.toAbsEnv M 0 N0) ρ)
    {cap : ℕ} (hCap : c0 + c1 * F.K_on + c2 * F.K_ro + c3 * (2 * bits F.K_cap + 2) ≤ cap) :
    CompOkAt pqPrfMkIface w pqMkRawAns
      (fun g x => AuthMkDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17) g x ∧ PrfMkDomSmall g x)
      (pqMkRawSiteDPlus w) c ρ
      (fun y => AbsVal.Sat pqBaseAbs w t1 (RShp.toAbsVal M 0 N0 t1 out1) y.1 ∧
        AbsVal.Sat pqBaseAbs w t2 (RShp.toAbsVal M 0 N0 t2 out2) y.2) cap :=
  compOkAt_of_checkWp2 pqPrfMkIface rfl hCtx (pqMkHooksDom_sound_plus hCtx.hw192 hM)
    hE hCaps hSm hLits ρ hF hρ (fun _ h1 h2 => ⟨h1, h2⟩) hCap

private theorem cert_mk_fin {w M N0 : ℕ} {F : AuthKindFuels}
    (hCtx : RegimeCtx w M N0 F) (hM : M ≤ 116508)
    {Γ} {ts : List FuelTag} {ε : REnv Γ} {c : Comp pqAtomicOps pqPrfMkIface Γ .bool}
    {c0 cOn cOn2 : ℕ}
    (hE : checkFin c0 cOn cOn2 (evalCompR pqPrfMkIface pqMkHooksDom true ts ε c) = true)
    (hCaps : CapsOk F (compLoopCaps pqPrfMkIface c) ts) (hSm : TagsSmall N0 ts)
    (hLits : CompNatLitsOk
      pqPrfMkIface N0 (AuthAtomicSmpOk N0) c)
    (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ) (hρ : AbsEnv.Sat pqBaseAbs w (ε.toAbsEnv M 0 N0) ρ)
    {cap : ℕ} (hCap : c0 + cOn * F.K_on + cOn2 * (F.K_on * F.K_on) ≤ cap) :
    CompOkAt pqPrfMkIface w pqMkRawAns
      (fun g x => AuthMkDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17) g x ∧ PrfMkDomSmall g x)
      (pqMkRawSiteDPlus w) c ρ (fun _ => True) cap :=
  compOkAt_of_checkFin pqPrfMkIface rfl hCtx (pqMkHooksDom_sound_plus hCtx.hw192 hM)
    hE hCaps hSm hLits ρ hF hρ hCap

private theorem cert_mk_short1 {w M N0 : ℕ} {F : AuthKindFuels}
    (hCtx : RegimeCtx w M N0 F) (hM : M ≤ 116508)
    {Γ t} {ts : List FuelTag} {ε : REnv Γ} {c : Comp pqAtomicOps pqPrfMkIface Γ t}
    (hE : checkShort (evalCompR pqPrfMkIface pqMkHooksShort true ts ε c) = true)
    (hCaps : CapsOk F (compLoopCaps pqPrfMkIface c) ts) (hSm : TagsSmall N0 ts)
    (hLits : CompNatLitsOk
      pqPrfMkIface N0 (AuthAtomicSmpOk N0) c)
    (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ) (hρ : AbsEnv.Sat pqBaseAbs w (ε.toAbsEnv M 0 N0) ρ) :
    compQFit pqMkShortRawAns AuMkShortDom c ρ :=
  (compOkAt_of_checkShort pqPrfMkIface rfl hCtx (pqMkHooksShort_sound hM)
    hE hCaps hSm hLits ρ hF hρ).choose_spec.2.2.1

private theorem cert_prim_hon1 {w M N0 : ℕ} {F : AuthKindFuels} (hCtx : RegimeCtx w M N0 F)
    {Γ t} {ts : List FuelTag} {ε : REnv Γ} {c : Comp pqAtomicOps pqAuthPrimIface Γ t}
    {outS : RShp t}
    (hE : checkHon1 outS (evalCompR pqAuthPrimIface pqPrimHooksHonest true ts ε c) = true)
    (hCaps : CapsOk F (compLoopCaps pqAuthPrimIface c) ts) (hSm : TagsSmall N0 ts)
    (hLits : CompNatLitsOk
      pqAuthPrimIface N0 (AuthAtomicSmpOk N0) c)
    (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ) (hρ : AbsEnv.Sat pqBaseAbs w (ε.toAbsEnv M 0 N0) ρ) :
    ∃ cap, CompOkAt pqAuthPrimIface w HonestPrimAnsR (fun _ _ => True) (pqPrimHonestSiteD w) c ρ
      (fun y => AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M 0 N0 t outS) y) cap :=
  compOkAt_of_checkHon1 pqAuthPrimIface rfl hCtx pqPrimHooksHonest_sound
    hE hCaps hSm hLits ρ hF hρ fun _ h => h

private theorem cert_mk_hon1 {w M N0 : ℕ} {F : AuthKindFuels} (hCtx : RegimeCtx w M N0 F)
    {Γ t} {ts : List FuelTag} {ε : REnv Γ} {c : Comp pqAtomicOps pqPrfMkIface Γ t}
    {outS : RShp t}
    (hE : checkHon1 outS (evalCompR pqPrfMkIface pqMkHooksHonest true ts ε c) = true)
    (hCaps : CapsOk F (compLoopCaps pqPrfMkIface c) ts) (hSm : TagsSmall N0 ts)
    (hLits : CompNatLitsOk
      pqPrfMkIface N0 (AuthAtomicSmpOk N0) c)
    (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ) (hρ : AbsEnv.Sat pqBaseAbs w (ε.toAbsEnv M 0 N0) ρ) :
    ∃ cap, CompOkAt pqPrfMkIface w HonestMkAnsR (fun _ _ => True) (pqMkHonestSiteD w) c ρ
      (fun y => AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M 0 N0 t outS) y) cap :=
  compOkAt_of_checkHon1 pqPrfMkIface rfl hCtx pqMkHooksHonest_sound
    hE hCaps hSm hLits ρ hF hρ fun _ h => h

private theorem cert_mk_hon2 {w M N0 : ℕ} {F : AuthKindFuels} (hCtx : RegimeCtx w M N0 F)
    {Γ t1 t2} {ts : List FuelTag} {ε : REnv Γ}
    {c : Comp pqAtomicOps pqPrfMkIface Γ (.prod t1 t2)} {out1 : RShp t1} {out2 : RShp t2}
    (hE : checkHon2 out1 out2 (evalCompR pqPrfMkIface pqMkHooksHonest true ts ε c) = true)
    (hCaps : CapsOk F (compLoopCaps pqPrfMkIface c) ts) (hSm : TagsSmall N0 ts)
    (hLits : CompNatLitsOk
      pqPrfMkIface N0 (AuthAtomicSmpOk N0) c)
    (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ) (hρ : AbsEnv.Sat pqBaseAbs w (ε.toAbsEnv M 0 N0) ρ) :
    ∃ cap, CompOkAt pqPrfMkIface w HonestMkAnsR (fun _ _ => True) (pqMkHonestSiteD w) c ρ
      (fun y => AbsVal.Sat pqBaseAbs w t1 (RShp.toAbsVal M 0 N0 t1 out1) y.1 ∧
        AbsVal.Sat pqBaseAbs w t2 (RShp.toAbsVal M 0 N0 t2 out2) y.2) cap :=
  compOkAt_of_checkHon2 pqPrfMkIface rfl hCtx pqMkHooksHonest_sound
    hE hCaps hSm hLits ρ hF hρ fun _ h1 h2 => ⟨h1, h2⟩

/-! ### `GMem`, Shadow, Lift, & `PrfMode` Polymorphic Combinators -/

private structure GMem {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    (A : AnsPred I) {α : Type} (oa : OracleComp (unifSpec + wireSpec I) α) (x : α) : Prop where
  val : x ∈ gsupp I A oa

private theorem gmem_of_compOkAt {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {w : ℕ} {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : SiteD pqAtomicOps I} {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {c : Comp pqAtomicOps I Γ t} {ρ : Env Γ} {P : t.denote → Prop} {cap : ℕ}
    (h : CompOkAt I w A Q W c ρ P cap) {v : t.denote} (hv : GMem I A (wireEval c ρ) v) : P v :=
  h.2.1 v hv.val

private theorem gmem_of_embedPrim_mk_hon {Γ t} (c : Comp pqAtomicOps pqAuthPrimIface Γ t)
    {ρ : Env Γ} {P : t.denote → Prop}
    (h : ∀ y, GMem pqPrfMkIface HonestMkAnsR (wireEval (embedPrim msgKeyPrfOracle c) ρ) y → P y)
    {y : t.denote} (hy : GMem pqAuthPrimIface HonestPrimAnsR (wireEval c ρ) y) : P y :=
  gsupp_of_embedPrim_mk_hon c (fun z hz => h z ⟨hz⟩) y hy.val

private theorem gmem_wireEval_bind {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    {c : Comp pqAtomicOps I Γ a} {k : Comp pqAtomicOps I (a :: Γ) b} {ρ : Env Γ} {v : b.denote}
    (h : GMem I A (wireEval (.bind c k) ρ) v) :
    ∃ x : a.denote, GMem I A (wireEval c ρ) x ∧ GMem I A (wireEval k (.cons x ρ)) v := by
  obtain ⟨x, hx, hk⟩ := mem_gsupp_bind h.val
  exact ⟨x, ⟨hx⟩, ⟨hk⟩⟩

private theorem gmem_wireEval_ret {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Γ : List (Ty pqAtomicSig)} {a : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ a} {ρ : Env Γ} {v : a.denote}
    (h : GMem I A (wireEval (.ret e) ρ) v) : v = e.eval ρ :=
  mem_gsupp_pure h.val

private theorem gmem_wireEval_let {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ a} {k : Comp pqAtomicOps I (a :: Γ) b} {ρ : Env Γ} {v : b.denote}
    (h : GMem I A (wireEval (.bind (.ret e) k) ρ) v) :
    GMem I A (wireEval k (.cons (e.eval ρ) ρ)) v := by
  obtain ⟨x, hx, hk⟩ := gmem_wireEval_bind h
  rwa [gmem_wireEval_ret hx] at hk

private theorem gmem_wireEval_ite {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {b : Expr pqAtomicOps Γ .bool} {c1 c2 : Comp pqAtomicOps I Γ t}
    {ρ : Env Γ} {v : t.denote}
    (h : GMem I A (wireEval (.ite b c1 c2) ρ) v) :
    GMem I A (wireEval c1 ρ) v ∨ GMem I A (wireEval c2 ρ) v := by
  rcases h with ⟨h⟩; dsimp only [wireEval] at h
  split_ifs at h
  · exact Or.inl ⟨h⟩
  · exact Or.inr ⟨h⟩

private theorem gmem_wireEval_caseOpt_none {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ (.opt a)} {c1 : Comp pqAtomicOps I Γ b} {c2 : Comp pqAtomicOps I (a :: Γ) b}
    {ρ : Env Γ} {v : b.denote}
    (h : GMem I A (wireEval (.caseOpt e c1 c2) ρ) v) (he : e.eval ρ = none) :
    GMem I A (wireEval c1 ρ) v := by
  rcases h with ⟨h⟩; dsimp only [wireEval] at h; rw [he] at h; exact ⟨h⟩

private theorem gmem_shadowArmC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {a σR sh r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (arm : Comp pqAtomicOps I (a :: σR :: Γ) (.prod r σR))
    (av : a.denote) (sR : σR.denote) (sH : sh.denote) (ρ : Env Γ)
    {v : r.denote × (σR.denote × sh.denote)}
    (hv : GMem I A (wireEval (shadowArmC (sh := sh) arm) (.cons av (.cons (sR, sH) ρ))) v) :
    GMem I A (wireEval arm (.cons av (.cons sR ρ))) (v.1, v.2.1) ∧ v.2.2 = sH := by
  unfold shadowArmC at hv
  have hv := gmem_wireEval_let hv
  obtain ⟨p, hp, hv⟩ := gmem_wireEval_bind hv
  have hvEq := gmem_wireEval_ret hv
  rw [wireEval_compRename_eq (ξ := _)
    (pullEnv_of_get _ _ (.cons av (.cons sR ρ)) fun _ x => by
      cases x with | zero => rfl | succ x => cases x <;> rfl)] at hp
  exact ⟨⟨by rw [congrArg (fun z => (z.1, z.2.1)) hvEq]; exact hp.val⟩, congrArg (fun z => z.2.2) hvEq⟩

private theorem gmem_shadowBindC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {a σR sh t r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (pre : Comp pqAtomicOps I (a :: σR :: sh :: Γ) (.prod t sh))
    (post : Comp pqAtomicOps I (t :: a :: σR :: Γ) (.prod r σR))
    (av : a.denote) (sR : σR.denote) (sH : sh.denote) (ρ : Env Γ)
    {v : r.denote × (σR.denote × sh.denote)}
    (hv : GMem I A (wireEval (shadowBindC pre post) (.cons av (.cons (sR, sH) ρ))) v) :
    ∃ tv : t.denote × sh.denote,
      GMem I A (wireEval pre (.cons av (.cons sR (.cons sH ρ)))) tv ∧
      GMem I A (wireEval post (.cons tv.1 (.cons av (.cons sR ρ)))) (v.1, v.2.1) ∧
      v.2.2 = tv.2 := by
  unfold shadowBindC at hv
  have hv := gmem_wireEval_let (gmem_wireEval_let hv)
  obtain ⟨tv, htv, hv⟩ := gmem_wireEval_bind hv
  rw [wireEval_compRename_eq (ξ := _)
    (pullEnv_of_get _ _ (.cons av (.cons sR (.cons sH ρ))) fun _ x => by
      cases x with | zero => rfl | succ x => cases x with | zero => rfl | succ x => cases x <;> rfl)] at htv
  obtain ⟨p, hp, hv⟩ := gmem_wireEval_bind hv
  have hvEq := gmem_wireEval_ret hv
  have hp := gmem_wireEval_let hp
  rw [wireEval_compRename_eq (ξ := _)
    (pullEnv_of_get _ _ (.cons tv.1 (.cons av (.cons sR ρ))) fun _ x => by
      cases x with | zero => rfl | succ x => cases x with | zero => rfl | succ x => cases x <;> rfl)] at hp
  exact ⟨tv, htv, ⟨by rw [congrArg (fun z => (z.1, z.2.1)) hvEq]; exact hp.val⟩, congrArg (fun z => z.2.2) hvEq⟩

private theorem gmem_liftM5Comp1 {ι : Type} {T : OracleSpec ι}
    {I : AtomicIface T}
    {J : Iface pqSig T}
    (tl : TagLift J I)
    {A : AnsPred I.toIface} {a b : PT} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps J [a] b) (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ)
    {v : (embedTy b).denote}
    (hv : GMem I.toIface A (wireEval (liftM5Comp1 tl c e) ρ) v) :
    GMem I.toIface A (wireEval (mapComp tl c) (.cons (e.eval ρ) .nil)) v := by
  unfold liftM5Comp1 at hv
  have hv := gmem_wireEval_let hv
  rwa [wireEval_compRename_eq (ξ := _)
    (pullEnv_of_get _ _ (.cons (e.eval ρ) .nil) fun _ x => by
      cases x with | zero => rfl | succ u => nomatch u)] at hv

private theorem gmem_liftM5PrimChal1 {a b : PT} {Γ : List (Ty pqAtomicSig)}
    {A : AnsPred pqPrfMkIface} (c : Comp pqxdhOps pqPrimIface [a] b)
    (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) {v : (embedTy b).denote}
    (hv : GMem pqPrfMkIface A (wireEval (liftM5PrimChal1 tlPrfMk c e) ρ) v) :
    GMem pqPrfMkIface A (wireEval (rawMkPrimLift1 c) (.cons (e.eval ρ) .nil)) v := by
  unfold liftM5PrimChal1 at hv
  have h1 := gmem_liftM5Comp1 tlPrfMk (liftPrimComp c) e ρ hv
  rwa [mapComp_tlPrfMk_liftPrimComp] at h1

private theorem gmem_caseSum_inl {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Γ : List (Ty pqAtomicSig)} {a b c : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ (.sum a b)} {cL : Comp pqAtomicOps I (a :: Γ) c}
    {cR : Comp pqAtomicOps I (b :: Γ) c} {ρ : Env Γ} {x : a.denote} {v : c.denote}
    (he : e.eval ρ = .inl x) (hv : GMem I A (wireEval (.caseSum e cL cR) ρ) v) :
    GMem I A (wireEval cL (.cons x ρ)) v := by
  rcases hv with ⟨hv⟩; refine ⟨?_⟩; dsimp only [wireEval] at hv; rw [he] at hv; exact hv

private theorem gmem_caseSum_inr {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Γ : List (Ty pqAtomicSig)} {a b c : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ (.sum a b)} {cL : Comp pqAtomicOps I (a :: Γ) c}
    {cR : Comp pqAtomicOps I (b :: Γ) c} {ρ : Env Γ} {y : b.denote} {v : c.denote}
    (he : e.eval ρ = .inr y) (hv : GMem I A (wireEval (.caseSum e cL cR) ρ) v) :
    GMem I A (wireEval cR (.cons y ρ)) v := by
  rcases hv with ⟨hv⟩; refine ⟨?_⟩; dsimp only [wireEval] at hv; rw [he] at hv; exact hv

private theorem gsupp_dispatchAuthQ {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {S : Setup} {sTy out : Ty pqAtomicSig}
    (a0 a1 : Comp pqAtomicOps I (.nat :: [sTy, authQueryAtomicTy]) out)
    (a2 : Comp pqAtomicOps I (.prod .nat .nat :: [sTy, authQueryAtomicTy]) out)
    (a3 : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: [sTy, authQueryAtomicTy]) out)
    (a4 a5 : Comp pqAtomicOps I (authSendQAtomicTy :: [sTy, authQueryAtomicTy]) out)
    (a6 a7 : Comp pqAtomicOps I (authRecvQAtomicTy :: [sTy, authQueryAtomicTy]) out)
    (a8 : Comp pqAtomicOps I (PB 192 :: [sTy, authQueryAtomicTy]) out)
    (a9 : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: [sTy, authQueryAtomicTy]) out)
    (a10 : Comp pqAtomicOps I (.unit :: [sTy, authQueryAtomicTy]) out)
    (a11 : Comp pqAtomicOps I (PB 32 :: [sTy, authQueryAtomicTy]) out)
    (st : sTy.denote) (q : AuthQuery S) (P : out.denote → Prop)
    (h0 : ∀ u, q = .initPrin u →
      ∀ v, GMem I A (wireEval a0 (.cons u.val (.cons st (.cons ((authCodec S).qenc q) .nil)))) v → P v)
    (h1 : ∀ u, q = .corruptIK u →
      ∀ v, GMem I A (wireEval a1 (.cons u.val (.cons st (.cons ((authCodec S).qenc q) .nil)))) v → P v)
    (h2 : ∀ u j, q = .genSPK u j →
      ∀ v, GMem I A (wireEval a2 (.cons (u.val, j.val) (.cons st (.cons ((authCodec S).qenc q) .nil)))) v → P v)
    (h3 : ∀ u j o, q = .genOPK u j o →
      ∀ v, GMem I A (wireEval a3 (.cons (u.val, (j.val, o.val)) (.cons st (.cons ((authCodec S).qenc q) .nil)))) v → P v)
    (h4 : ∀ u i bu m0 m1, q = .sendOPK u i bu m0 m1 →
      ∀ v, GMem I A (wireEval a4 (.cons (u.val, (i.val, (bundleV bu, (m0, m1))))
        (.cons st (.cons ((authCodec S).qenc q) .nil)))) v → P v)
    (h5 : ∀ u i bu m0 m1, q = .sendNoOPK u i bu m0 m1 →
      ∀ v, GMem I A (wireEval a5 (.cons (u.val, (i.val, (bundleV bu, (m0, m1))))
        (.cons st (.cons ((authCodec S).qenc q) .nil)))) v → P v)
    (h6 : ∀ k j o msg, q = .recvOPK k j o msg →
      ∀ v, GMem I A (wireEval a6 (.cons (k.val, (j.val, (o.val, preKeyMsgV msg)))
        (.cons st (.cons ((authCodec S).qenc q) .nil)))) v → P v)
    (h7 : ∀ k j l msg, q = .recvNoOPK k j l msg →
      ∀ v, GMem I A (wireEval a7 (.cons (k.val, (j.val, (l.val, preKeyMsgV msg)))
        (.cons st (.cons ((authCodec S).qenc q) .nil)))) v → P v)
    (h8 : ∀ sec, q = .roQuery sec →
      ∀ v, GMem I A (wireEval a8 (.cons sec (.cons st (.cons ((authCodec S).qenc q) .nil)))) v → P v)
    (h9 : ∀ rk dh, q = .roRootQuery rk dh →
      ∀ v, GMem I A (wireEval a9 (.cons (rk, dh) (.cons st (.cons ((authCodec S).qenc q) .nil)))) v → P v)
    (h10 : q = .revealDhSecrets →
      ∀ v, GMem I A (wireEval a10 (.cons () (.cons st (.cons ((authCodec S).qenc q) .nil)))) v → P v)
    (h11 : ∀ sk, q = .registerKey sk →
      ∀ v, GMem I A (wireEval a11 (.cons sk (.cons st (.cons ((authCodec S).qenc q) .nil)))) v → P v) :
    ∀ v ∈ gsupp I A (wireEval (dispatchAuthQ (.var (.succ .zero)) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)
        (.cons st (.cons ((authCodec S).qenc q) .nil))), P v := by
  intro v hv0
  have hv : GMem I A (wireEval (dispatchAuthQ (.var (.succ .zero)) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)
      (.cons st (.cons ((authCodec S).qenc q) .nil))) v := ⟨hv0⟩
  dsimp only [dispatchAuthQ] at hv
  cases q with
  | initPrin u => exact h0 u rfl v (gmem_caseSum_inl rfl hv)
  | registerKey sk =>
      iterate 11 replace hv := gmem_caseSum_inr rfl hv
      rw [wireEval_compRename_eq (ξ := _) rfl] at hv; exact h11 sk rfl v hv
  | _ =>
      repeat (replace hv := gmem_caseSum_inr rfl hv)
      have hv := gmem_caseSum_inl rfl hv
      rw [wireEval_compRename_eq (ξ := _) rfl] at hv
      first
      | exact h1 _ rfl v hv | exact h2 _ _ rfl v hv | exact h3 _ _ _ rfl v hv
      | exact h4 _ _ _ _ _ rfl v hv | exact h5 _ _ _ _ _ rfl v hv
      | exact h6 _ _ _ _ rfl v hv | exact h7 _ _ _ _ rfl v hv
      | exact h8 _ rfl v hv | exact h9 _ _ rfl v hv | exact h10 rfl v hv

private theorem compQFit_shadowBindC_gen {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {a σR sh t r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (pre : Comp pqAtomicOps I (a :: σR :: sh :: Γ) (.prod t sh))
    (post : Comp pqAtomicOps I (t :: a :: σR :: Γ) (.prod r σR))
    (av : a.denote) (sR : σR.denote) (sH : sh.denote) (ρ : Env Γ)
    (hPre : compQFit A Q pre (.cons av (.cons sR (.cons sH ρ))))
    (hPost : ∀ z, compQFit A Q post (.cons z (.cons av (.cons sR ρ)))) :
    compQFit A Q (shadowBindC pre post) (.cons av (.cons (t := .prod σR sh) (sR, sH) ρ)) := by
  unfold shadowBindC
  refine ⟨trivial, fun _ h1 => ⟨trivial, fun _ h2 => ?_⟩⟩
  cases mem_gsupp_pure h1; cases mem_gsupp_pure h2
  refine ⟨compQFit_compRename_eq _
      (pullEnv_of_get _ _ (.cons av (.cons sR (.cons sH ρ))) fun _ v => by
        cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v <;> rfl) hPre,
    fun z _ => ⟨⟨trivial, fun _ ht1 => ?_⟩, fun _ _ => trivial⟩⟩
  cases mem_gsupp_pure ht1
  exact compQFit_compRename_eq _
    (pullEnv_of_get _ _ (.cons z.1 (.cons av (.cons sR ρ))) fun _ v => by
      cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v <;> rfl)
    (hPost z.1)

private theorem compQFit_shadowArmC_gen {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {a σR sh r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (arm : Comp pqAtomicOps I (a :: σR :: Γ) (.prod r σR))
    (av : a.denote) (sR : σR.denote) (sH : sh.denote) (ρ : Env Γ)
    (hArm : compQFit A Q arm (.cons av (.cons sR ρ))) :
    compQFit A Q (shadowArmC (sh := sh) arm) (.cons av (.cons (t := .prod σR sh) (sR, sH) ρ)) := by
  unfold shadowArmC
  refine ⟨trivial, fun _ h1 => ⟨?_, fun _ _ => trivial⟩⟩
  cases mem_gsupp_pure h1
  exact compQFit_compRename_eq _
    (pullEnv_of_get _ _ (.cons av (.cons sR ρ)) fun _ v => by
      cases v with | zero => rfl | succ v => cases v <;> rfl) hArm

private theorem compQFit_shadowFstC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {σR sh r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqAtomicOps I (σR :: Γ) r)
    (sR : σR.denote) (sH : sh.denote) (ρ : Env Γ)
    (hC : compQFit A Q c (.cons sR ρ)) :
    compQFit A Q (shadowFstC (sh := sh) c) (.cons (t := .prod σR sh) (sR, sH) ρ) := by
  unfold shadowFstC
  refine ⟨trivial, fun _ h1 => ?_⟩
  cases mem_gsupp_pure h1
  exact compQFit_compRename_eq _
    (pullEnv_of_get _ _ (.cons sR ρ) fun _ v => by cases v <;> rfl) hC

private theorem compQFit_liftM5Comp1_gen {ι : Type} {T : OracleSpec ι}
    {I : AtomicIface T}
    {J : Iface pqSig T}
    (tl : TagLift J I)
    {A : AnsPred I.toIface} {Q : ∀ g : I.toIface.Tag, (I.toIface.dom g).denote → Prop}
    {a b : PT} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps J [a] b) (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ)
    (hQ : compQFit A Q (mapComp tl c) (.cons (e.eval ρ) .nil)) :
    compQFit A Q (liftM5Comp1 tl c e) ρ := by
  unfold liftM5Comp1
  refine ⟨trivial, fun x hx => ?_⟩
  cases mem_gsupp_pure hx
  exact compQFit_compRename_eq
    (fun {u} (v : Var [embedTy a] u) => match v with | .zero => .zero)
    (pullEnv_of_get _ _ (.cons (e.eval ρ) .nil) fun _ v => by
      cases v with | zero => rfl | succ u => nomatch u) hQ

private theorem compOkAt_liftM5PrimChal1_mk_dom {w : ℕ} {a b : PT} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqPrimIface [a] b) (e : Expr pqAtomicOps Γ (embedTy a))
    (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ) (hfe : exprFitsW w sEnc e ρ)
    (hwe : exprWork (pqAuthEMF w).opX e ρ = 0)
    {P : (embedTy b).denote → Prop} {cap : ℕ}
    (hc : CompOkAt pqPrfMkIface w pqMkRawAns
      (fun g x => AuthMkDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17) g x ∧ PrfMkDomSmall g x)
      (pqMkRawSiteDPlus w) (rawMkPrimLift1 c) (.cons (e.eval ρ) .nil) P cap) :
    CompOkAt pqPrfMkIface w pqMkRawAns
      (fun g x => AuthMkDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17) g x ∧ PrfMkDomSmall g x)
      (pqMkRawSiteDPlus w) (liftM5PrimChal1 tlPrfMk c e) ρ P cap := by
  unfold liftM5PrimChal1
  refine compOkAt_liftM5Comp1_raw tlPrfMk (liftPrimComp c) e ρ hF hfe hwe ?_
  rw [mapComp_tlPrfMk_liftPrimComp]; exact hc

private theorem compQFit_liftM5PrimChal1_mk_short {a b : PT} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqPrimIface [a] b) (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ)
    (hQ : compQFit pqMkShortRawAns AuMkShortDom (rawMkPrimLift1 c) (.cons (e.eval ρ) .nil)) :
    compQFit pqMkShortRawAns AuMkShortDom (liftM5PrimChal1 tlPrfMk c e) ρ := by
  unfold liftM5PrimChal1
  refine compQFit_liftM5Comp1_gen tlPrfMk (liftPrimComp c) e ρ ?_
  rw [mapComp_tlPrfMk_liftPrimComp]; exact hQ

private theorem embedPrim_syncRoBoth (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (roE : Expr pqAtomicOps Γ (.list (.prod (PB 192) (.prod (PB 32) (.prod (PB 32) (PB 32))))))
    (rtE : Expr pqAtomicOps Γ (.list (.prod (.prod (PB 32) (PB 32)) (.prod (PB 32) (PB 32)))))
    (avlE : Expr pqAtomicOps Γ roBothAvlTy) :
    embedPrim msgKeyPrfOracle (syncRoBothC (I := pqAuthPrimIface) cap roE rtE avlE) =
      syncRoBothC (I := pqPrfMkIface) cap roE rtE avlE := by
  unfold syncRoBothC
  have h1 : ∀ (e1 : Expr pqAtomicOps (SyncInTy :: Γ) _) (e2 : Expr pqAtomicOps (SyncInTy :: Γ) _),
      embedPrim msgKeyPrfOracle (syncRoHeadB192C (I := pqAuthPrimIface) cap e1 e2) =
        syncRoHeadB192C (I := pqPrfMkIface) cap e1 e2 := fun _ _ => by krfl
  have h2 : ∀ (e1 : Expr pqAtomicOps (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.roAvlTy :: SyncInTy :: Γ) _)
      (e2 : Expr pqAtomicOps (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.roAvlTy :: SyncInTy :: Γ) _),
      embedPrim msgKeyPrfOracle (syncRoHeadPair32C (I := pqAuthPrimIface) cap e1 e2) =
        syncRoHeadPair32C (I := pqPrfMkIface) cap e1 e2 := fun _ _ => by krfl
  dsimp only [embedPrim]; rw [h1, h2]

private structure PrfMode where
  ι : Type
  T : OracleSpec ι
  AI : AtomicIface T
  rawAns : AnsPred AI.toIface
  domQ : ∀ g : AI.toIface.Tag, (AI.toIface.dom g).denote → Prop
  siteD : ℕ → SiteD pqAtomicOps AI.toIface
  shortAns : AnsPred AI.toIface
  shortQ : ∀ g : AI.toIface.Tag, (AI.toIface.dom g).denote → Prop
  honAns : AnsPred AI.toIface
  honSiteD : ℕ → SiteD pqAtomicOps AI.toIface
  hooksDom : RIfHooks AI.toIface
  hooksHon : RIfHooks AI.toIface
  domCert1 : ∀ {w M N0 : ℕ} {F : AuthKindFuels}, RegimeCtx w M N0 F → M ≤ 116508 →
    ∀ {Γ t} {ts : List FuelTag} {ε : REnv Γ} {c : Comp pqAtomicOps AI.toIface Γ t}
      {outS : RShp t} {c0 c1 c2 c3 : ℕ},
      checkWp1 outS c0 c1 c2 c3 (evalCompR AI.toIface hooksDom true ts ε c) = true →
      CapsOk F (compLoopCaps AI.toIface c) ts → TagsSmall N0 ts →
      CompNatLitsOk AI.toIface N0 (AuthAtomicSmpOk N0) c →
      ∀ (ρ : Env Γ), EnvFitsW w sEnc ρ → AbsEnv.Sat pqBaseAbs w (ε.toAbsEnv M 0 N0) ρ →
      ∀ {P : t.denote → Prop} {cap : ℕ},
        (∀ y, AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M 0 N0 t outS) y → P y) →
        c0 + c1 * F.K_on + c2 * F.K_ro + c3 * (2 * bits F.K_cap + 2) ≤ cap →
        CompOkAt AI.toIface w rawAns domQ (siteD w) c ρ P cap
  honCert1 : ∀ {w M N0 : ℕ} {F : AuthKindFuels}, RegimeCtx w M N0 F →
    ∀ {Γ t} {ts : List FuelTag} {ε : REnv Γ} {c : Comp pqAtomicOps AI.toIface Γ t} {outS : RShp t},
      checkHon1 outS (evalCompR AI.toIface hooksHon true ts ε c) = true →
      CapsOk F (compLoopCaps AI.toIface c) ts → TagsSmall N0 ts →
      CompNatLitsOk AI.toIface N0 (AuthAtomicSmpOk N0) c →
      ∀ (ρ : Env Γ), EnvFitsW w sEnc ρ → AbsEnv.Sat pqBaseAbs w (ε.toAbsEnv M 0 N0) ρ →
      ∃ cap, CompOkAt AI.toIface w honAns (fun _ _ => True) (honSiteD w) c ρ
        (fun y => AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M 0 N0 t outS) y) cap
  honSiteD_opX : ∀ w, (honSiteD w).f = (pqAuthEMF w).opX
  toMk : ∀ {Γ t}, Comp pqAtomicOps AI.toIface Γ t → Comp pqAtomicOps pqPrfMkIface Γ t
  ofToMk_dom : ∀ {w Γ t} {ρ : Env Γ} {P : t.denote → Prop} {cap : ℕ}
    (c : Comp pqAtomicOps AI.toIface Γ t),
    CompOkAt pqPrfMkIface w pqMkRawAns
      (fun g x => AuthMkDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17) g x ∧ PrfMkDomSmall g x)
      (pqMkRawSiteDPlus w) (toMk c) ρ P cap →
    CompOkAt AI.toIface w rawAns domQ (siteD w) c ρ P cap
  ofToMk_short : ∀ {Γ t} {ρ : Env Γ} (c : Comp pqAtomicOps AI.toIface Γ t),
    compQFit pqMkShortRawAns AuMkShortDom (toMk c) ρ → compQFit shortAns shortQ c ρ
  ofToMk_hon : ∀ {Γ t} {ρ : Env Γ} {P : t.denote → Prop} {y : t.denote}
    (c : Comp pqAtomicOps AI.toIface Γ t),
    (∀ z, GMem pqPrfMkIface HonestMkAnsR (wireEval (toMk c) ρ) z → P z) →
    GMem AI.toIface honAns (wireEval c ρ) y → P y
  liftPrim1 : ∀ {a b : PT} {Γ : List (Ty pqAtomicSig)},
    Comp pqxdhOps pqPrimIface [a] b → Expr pqAtomicOps Γ (embedTy a) →
    Comp pqAtomicOps AI.toIface Γ (embedTy b)
  liftPrim1_dom : ∀ {w a b Γ} {P : (embedTy b).denote → Prop} {cap : ℕ}
    (c : Comp pqxdhOps pqPrimIface [a] b) (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ),
    EnvFitsW w sEnc ρ → exprFitsW w sEnc e ρ →
    exprWork (pqAuthEMF w).opX e ρ = 0 →
    CompOkAt pqPrfMkIface w pqMkRawAns
      (fun g x => AuthMkDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17) g x ∧ PrfMkDomSmall g x)
      (pqMkRawSiteDPlus w) (rawMkPrimLift1 c) (.cons (e.eval ρ) .nil) P cap →
    CompOkAt AI.toIface w rawAns domQ (siteD w) (liftPrim1 c e) ρ P cap
  liftPrim1_short : ∀ {a b Γ} (c : Comp pqxdhOps pqPrimIface [a] b)
    (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ),
    compQFit pqMkShortRawAns AuMkShortDom (rawMkPrimLift1 c) (.cons (e.eval ρ) .nil) →
    compQFit shortAns shortQ (liftPrim1 c e) ρ
  liftPrim1_hon : ∀ {a b Γ} {P : (embedTy b).denote → Prop} {y : (embedTy b).denote}
    (c : Comp pqxdhOps pqPrimIface [a] b) (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ),
    (∀ z, GMem pqPrfMkIface HonestMkAnsR (wireEval (rawMkPrimLift1 c) (.cons (e.eval ρ) .nil)) z → P z) →
    GMem AI.toIface honAns (wireEval (liftPrim1 c e) ρ) y → P y
  siteD_opX : ∀ w, (siteD w).f = (pqAuthEMF w).opX
  toMk_syncRoBoth : ∀ {Γ} (cap : ℕ) roE rtE avlE,
    toMk (syncRoBothC (I := AI.toIface) cap (Γ := Γ) roE rtE avlE) =
      syncRoBothC (I := pqPrfMkIface) cap roE rtE avlE
  toMk_roM5Body : ∀ cap, toMk (roM5BodyC AI cap) = roM5BodyC aiPrfMk cap
  toMk_roRootM5Body : ∀ cap, toMk (roRootM5BodyC AI cap) = roRootM5BodyC aiPrfMk cap
  toMk_slotRo : ∀ cap,
    toMk (slotRoArmC AI cap (Γ := [])) = slotRoArmC aiPrfMk cap (Γ := [])
  toMk_slotRoRoot : ∀ cap,
    toMk (slotRoRootArmC AI cap (Γ := [])) = slotRoRootArmC aiPrfMk cap (Γ := [])

private structure CapsBox {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    {Γ t} (F : AuthKindFuels) (c : Comp pqAtomicOps I Γ t) (ts : List FuelTag) : Prop where
  get : CapsOk F (compLoopCaps I c) ts

private abbrev primMode : PrfMode where
  ι := _
  T := _root_.SignalPqxdh.PrimBaseSpec
  AI := aiAuthPrim
  rawAns := pqPrimRawAns
  domQ := fun g x => AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17) g x ∧ AuthPTagDomSmall g x
  siteD := pqPrimRawSiteDPlus
  shortAns := pqPrimShortRawAns
  shortQ := AuShortPTag
  honAns := HonestPrimAnsR
  honSiteD := pqPrimHonestSiteD
  hooksDom := pqPrimHooksDom
  hooksHon := pqPrimHooksHonest
  domCert1 := fun hCtx hM => cert_prim_dom1 hCtx hM
  honCert1 := fun hCtx => cert_prim_hon1 hCtx
  honSiteD_opX _ := rfl
  toMk c := embedPrim msgKeyPrfOracle c
  ofToMk_dom c h := compOkAt_of_embedPrim_mk_dom c h
  ofToMk_short c h := compQFit_of_embedPrim_mk_short c h
  ofToMk_hon c h hy := gmem_of_embedPrim_mk_hon c h hy
  liftPrim1 c e := liftM5Comp1 tlAuthPrim c e
  liftPrim1_dom c e ρ hF hfe hwe hc :=
    compOkAt_liftM5Comp1_raw tlAuthPrim c e ρ hF hfe hwe (compOkAt_of_embedPrim_mk_dom (rawPrimLift1 c) hc)
  liftPrim1_short c e ρ hQ :=
    compQFit_liftM5Comp1_gen tlAuthPrim c e ρ (compQFit_of_embedPrim_mk_short (rawPrimLift1 c) hQ)
  liftPrim1_hon c e ρ h hy :=
    gmem_of_embedPrim_mk_hon (rawPrimLift1 c) h (gmem_liftM5Comp1 tlAuthPrim c e ρ hy)
  siteD_opX _ := rfl
  toMk_syncRoBoth cap roE rtE avlE := embedPrim_syncRoBoth cap roE rtE avlE
  toMk_roM5Body := embedPrim_roM5Body
  toMk_roRootM5Body := embedPrim_roRootM5Body
  toMk_slotRo := embedPrim_slotRo
  toMk_slotRoRoot := embedPrim_slotRoRoot

private abbrev mkMode : PrfMode where
  ι := _
  T := _root_.SignalPqxdh.PrimBaseSpec + prfMsgKeysSpec
  AI := aiPrfMk
  rawAns := pqMkRawAns
  domQ := fun g x => AuthMkDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17) g x ∧ PrfMkDomSmall g x
  siteD := pqMkRawSiteDPlus
  shortAns := pqMkShortRawAns
  shortQ := AuMkShortDom
  honAns := HonestMkAnsR
  honSiteD := pqMkHonestSiteD
  hooksDom := pqMkHooksDom
  hooksHon := pqMkHooksHonest
  domCert1 := fun hCtx hM => cert_mk_dom1 hCtx hM
  honCert1 := fun hCtx => cert_mk_hon1 hCtx
  honSiteD_opX _ := rfl
  toMk c := c
  ofToMk_dom _ h := h
  ofToMk_short _ h := h
  ofToMk_hon _ h hy := h _ hy
  liftPrim1 c e := liftM5PrimChal1 tlPrfMk c e
  liftPrim1_dom c e ρ hF hfe hwe hc := compOkAt_liftM5PrimChal1_mk_dom c e ρ hF hfe hwe hc
  liftPrim1_short c e ρ hQ := compQFit_liftM5PrimChal1_mk_short c e ρ hQ
  liftPrim1_hon c e ρ h hy := h _ (gmem_liftM5PrimChal1 c e ρ hy)
  siteD_opX _ := rfl
  toMk_syncRoBoth _ _ _ _ := rfl
  toMk_roM5Body _ := rfl
  toMk_roRootM5Body _ := rfl
  toMk_slotRo _ := rfl
  toMk_slotRoRoot _ := rfl

private theorem prf_domShort_canon {g : AuthPTag} {x : g.dom.denote}
    (h : AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17) g x) :
    AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)
      (canonAuthPTag tightWidths g)
      (canonDomCast tightWidths g x) := by
  rcases g with g | g <;> cases g <;> exact h

private theorem compOkAt_syncRoBoth_dom (m : PrfMode) {w M N0 : ℕ} {F : AuthKindFuels}
    (hCtx : RegimeCtx w M N0 F) (hM : M ≤ 116508) (hN : 4096 ≤ N0)
    {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ)
    (roE : Expr pqAtomicOps Γ (.list (.prod (PB 192) (.prod (PB 32) (.prod (PB 32) (PB 32))))))
    (rtE : Expr pqAtomicOps Γ (.list (.prod (.prod (PB 32) (PB 32)) (.prod (PB 32) (PB 32)))))
    (avlE : Expr pqAtomicOps Γ roBothAvlTy)
    (hFro : exprFitsW w sEnc roE ρ) (hFrt : exprFitsW w sEnc rtE ρ) (hFavl : exprFitsW w sEnc avlE ρ)
    (hWro : exprWork (pqAuthEMF w).opX roE ρ = 0)
    (hWrt : exprWork (pqAuthEMF w).opX rtE ρ = 0)
    (hWavl : exprWork (pqAuthEMF w).opX avlE ρ = 0)
    (hRo : AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal M 0 N0 _ (nNext, (bMaxM, (b32, (b32, b32))))) (roE.eval ρ))
    (hRt : AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal M 0 N0 _ (nNext, ((bMaxM, bMaxM), (b32, b32)))) (rtE.eval ρ))
    (hAvl : AbsVal.Sat pqBaseAbs w roBothAvlTy (RShp.toAbsVal M 0 N0 roBothAvlTy (roBothAvlShpW n0N)) (avlE.eval ρ)) :
    CompOkAt m.AI.toIface w m.rawAns m.domQ (m.siteD w) (syncRoBothC (I := m.AI.toIface) F.K_cap roE rtE avlE) ρ
      (fun y => AbsVal.Sat pqBaseAbs w roBothAvlTy (RShp.toAbsVal M 0 N0 roBothAvlTy (roBothAvlShpW nNext)) y)
      (1000000 + 25000000 * (2 * bits F.K_cap + 2)) := by
  refine m.ofToMk_dom _ ?_
  rw [m.toMk_syncRoBoth]
  unfold syncRoBothC
  rw [← Nat.zero_add (1000000 + 25000000 * (2 * bits F.K_cap + 2))]
  refine compOkAt_bind hF
    (compOkAt_ret (e := .pair roE (.pair rtE avlE)) (cap := 0) ⟨hFro, hFrt, hFavl⟩
      (P := fun z => z = (roE.eval ρ, rtE.eval ρ, avlE.eval ρ)) rfl
      (by dsimp only [exprWork, pqMkRawSiteDPlus]
          rw [hWro, hWrt, hWavl])) ?_
  intro z hfz hz; subst hz
  have hB := cert_mk_dom1 hCtx hM (eval_prfSyncBody_dom F.K_cap) (capsOk_prfCore F).1
    (tagsSmall_prf (by clear * - hN; omega) true).2.2.2.2.2.1
    (compNatLitsOk_of_leBI _ rfl hN _ (lits_prfSync F.K_cap))
    (.cons (roE.eval ρ, rtE.eval ρ, avlE.eval ρ) .nil) ⟨hfz, trivial⟩ ⟨⟨hRo, hRt, hAvl⟩, trivial⟩
    (fun _ h => h) (cap := 1000000 + 25000000 * (2 * bits F.K_cap + 2)) (by clear * -; omega)
  exact compOkAt_compRename_eq (renHead (u := SyncInTy) (Γ := Γ))
    (ρ := .cons (roE.eval ρ, rtE.eval ρ, avlE.eval ρ) ρ)
    (ρ0 := .cons (roE.eval ρ, rtE.eval ρ, avlE.eval ρ) .nil) rfl hB

private theorem gmem_syncRoBoth_hon (m : PrfMode) {w M N0 : ℕ} {F : AuthKindFuels}
    (hCtx : RegimeCtx w M N0 F) (hN : 4096 ≤ N0)
    {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ)
    (roE : Expr pqAtomicOps Γ (.list (.prod (PB 192) (.prod (PB 32) (.prod (PB 32) (PB 32))))))
    (rtE : Expr pqAtomicOps Γ (.list (.prod (.prod (PB 32) (PB 32)) (.prod (PB 32) (PB 32)))))
    (avlE : Expr pqAtomicOps Γ roBothAvlTy)
    (hFro : exprFitsW w sEnc roE ρ) (hFrt : exprFitsW w sEnc rtE ρ) (hFavl : exprFitsW w sEnc avlE ρ)
    (hRo : AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal M 0 N0 _ (nNext, (bMaxM, (b32, (b32, b32))))) (roE.eval ρ))
    (hRt : AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal M 0 N0 _ (nNext, ((bMaxM, bMaxM), (b32, b32)))) (rtE.eval ρ))
    (hAvl : AbsVal.Sat pqBaseAbs w roBothAvlTy (RShp.toAbsVal M 0 N0 roBothAvlTy (roBothAvlShpW n0N)) (avlE.eval ρ))
    {y : roBothAvlTy.denote}
    (hy : GMem m.AI.toIface m.honAns (wireEval (syncRoBothC (I := m.AI.toIface) F.K_cap roE rtE avlE) ρ) y) :
    AbsVal.Sat pqBaseAbs w roBothAvlTy (RShp.toAbsVal M 0 N0 roBothAvlTy (roBothAvlShpW nNext)) y := by
  have hfz : ValFitsW w sEnc SyncInTy (roE.eval ρ, rtE.eval ρ, avlE.eval ρ) :=
    ⟨exprFitsW_val w sEnc roE ρ hF hFro,
     exprFitsW_val w sEnc rtE ρ hF hFrt,
     exprFitsW_val w sEnc avlE ρ hF hFavl⟩
  obtain ⟨_, hB⟩ := cert_mk_hon1 hCtx (eval_prfSyncBody_hon F.K_cap) (capsOk_prfCore F).1
    (tagsSmall_prf (by clear * - hN; omega) true).2.2.2.2.2.1
    (compNatLitsOk_of_leBI _ rfl hN _ (lits_prfSync F.K_cap))
    (.cons (roE.eval ρ, rtE.eval ρ, avlE.eval ρ) .nil) ⟨hfz, trivial⟩ ⟨⟨hRo, hRt, hAvl⟩, trivial⟩
  refine m.ofToMk_hon _ (fun z hz => ?_) hy
  rw [m.toMk_syncRoBoth] at hz
  unfold syncRoBothC at hz
  have hz' : GMem pqPrfMkIface HonestMkAnsR
      (wireEval (compRename (renHead (u := SyncInTy) (Γ := Γ)) (syncBodyC (I := pqPrfMkIface) F.K_cap))
        (.cons (roE.eval ρ, rtE.eval ρ, avlE.eval ρ) ρ)) z := gmem_wireEval_let hz
  rw [wireEval_compRename_eq (renHead (u := SyncInTy) (Γ := Γ))
    (ρ := .cons (roE.eval ρ, rtE.eval ρ, avlE.eval ρ) ρ)
    (ρ0 := .cons (roE.eval ρ, rtE.eval ρ, avlE.eval ρ) .nil) rfl] at hz'
  exact gmem_of_compOkAt hB hz'

private theorem compQFit_syncRoBoth_noQ {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {Γ : List (Ty pqAtomicSig)}
    (cap : ℕ)
    (roE : Expr pqAtomicOps Γ (.list (.prod (PB 192) (.prod (PB 32) (.prod (PB 32) (PB 32))))))
    (rtE : Expr pqAtomicOps Γ (.list (.prod (.prod (PB 32) (PB 32)) (.prod (PB 32) (PB 32)))))
    (avlE : Expr pqAtomicOps Γ roBothAvlTy) (ρ : Env Γ) :
    compQFit A Q (syncRoBothC (I := I) cap roE rtE avlE) ρ := by
  have hB : compQPred (fun _ => false) (syncBodyC (I := I) cap) = true := by krfl
  unfold syncRoBothC
  refine ⟨trivial, fun z _ => ?_⟩
  exact compQFit_compRename_eq (renHead (Γ := Γ)) (ρ := .cons z ρ) (ρ0 := .cons z .nil) rfl
    (compQFit_of_noQueriesB _ hB (.cons z .nil))

private theorem exprFitsW_m5RoCacheE {w : ℕ} {Γ : List (Ty pqAtomicSig)}
    (mstE : Expr pqAtomicOps Γ authM5AtomicTy) (ρ : Env Γ) (hE : exprFitsW w sEnc mstE ρ) :
    exprFitsW w sEnc (m5RoCacheE mstE) ρ := ⟨hE, trivial⟩

private theorem exprFitsW_m5RootRoCacheE {w : ℕ} {Γ : List (Ty pqAtomicSig)}
    (mstE : Expr pqAtomicOps Γ authM5AtomicTy) (ρ : Env Γ) (hE : exprFitsW w sEnc mstE ρ) :
    exprFitsW w sEnc (m5RootRoCacheE mstE) ρ := ⟨hE, trivial⟩

private theorem eval_m5RoCacheE {Γ : List (Ty pqAtomicSig)}
    (mstE : Expr pqAtomicOps Γ authM5AtomicTy) (ρ : Env Γ) :
    (m5RoCacheE mstE).eval ρ = (mstE.eval ρ).1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 := rfl

private theorem eval_m5RootRoCacheE {Γ : List (Ty pqAtomicSig)}
    (mstE : Expr pqAtomicOps Γ authM5AtomicTy) (ρ : Env Γ) :
    (m5RootRoCacheE mstE).eval ρ = (mstE.eval ρ).1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 := rfl

private theorem exprWork_m5RoCacheE (f : (o : pqAtomicOps.Op) → (pqAtomicOps.dom o).denote → ℕ)
    {Γ : List (Ty pqAtomicSig)} (mstE : Expr pqAtomicOps Γ authM5AtomicTy) (ρ : Env Γ) :
    exprWork f (m5RoCacheE mstE) ρ =
      exprWork f mstE ρ :=
  Nat.add_zero _

private theorem exprWork_m5RootRoCacheE (f : (o : pqAtomicOps.Op) → (pqAtomicOps.dom o).denote → ℕ)
    {Γ : List (Ty pqAtomicSig)} (mstE : Expr pqAtomicOps Γ authM5AtomicTy) (ρ : Env Γ) :
    exprWork f (m5RootRoCacheE mstE) ρ =
      exprWork f mstE ρ :=
  Nat.add_zero _

private abbrev syncRespGenC (m : PrfMode) {stTy : Ty pqAtomicSig} (cap : ℕ)
    {Γ : List (Ty pqAtomicSig)} (getMstE : Expr pqAtomicOps (.prod (.prod authRespAtomicTy stTy) roBothAvlTy :: Γ) authM5AtomicTy)
    (rsE : Expr pqAtomicOps Γ (.prod authRespAtomicTy stTy)) (roBothE : Expr pqAtomicOps Γ roBothAvlTy) :
    Comp pqAtomicOps m.AI.toIface Γ (.prod authRespAtomicTy (.prod stTy roBothAvlTy)) :=
  .bind (.ret (.pair rsE roBothE))
    (.bind (syncRoBothC cap (m5RoCacheE getMstE) (m5RootRoCacheE getMstE) (.snd .v0))
      (.ret (.pair (.fst (.fst .v1)) (.pair (.snd (.fst .v1)) .v0))))

private theorem compOkAt_syncResp_dom (m : PrfMode) {w N0 : ℕ} {F : AuthKindFuels}
    (hCtx : RegimeCtx w 0 N0 F) (hN : 4096 ≤ N0) {stTy : Ty pqAtomicSig} (stS : RShp stTy)
    {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ)
    (getMstE : Expr pqAtomicOps (.prod (.prod authRespAtomicTy stTy) roBothAvlTy :: Γ) authM5AtomicTy)
    (rsE : Expr pqAtomicOps Γ (.prod authRespAtomicTy stTy)) (roBothE : Expr pqAtomicOps Γ roBothAvlTy)
    (hFrs : exprFitsW w sEnc rsE ρ) (hFavl : exprFitsW w sEnc roBothE ρ)
    (hWrs : exprWork (pqAuthEMF w).opX rsE ρ = 0) (hWavl : exprWork (pqAuthEMF w).opX roBothE ρ = 0)
    (hFget : exprFitsW w sEnc getMstE (.cons (rsE.eval ρ, roBothE.eval ρ) ρ))
    (hWget : exprWork (pqAuthEMF w).opX getMstE (.cons (rsE.eval ρ, roBothE.eval ρ) ρ) = 0)
    (hRs : AbsVal.Sat pqBaseAbs w (.prod authRespAtomicTy stTy) (RShp.toAbsVal 0 0 N0 _ (prfRespOnOutW, stS)) (rsE.eval ρ))
    (hMst : AbsVal.Sat pqBaseAbs w authM5AtomicTy (RShp.toAbsVal 0 0 N0 _ (prfM5StShpW nNext))
      (getMstE.eval (.cons (rsE.eval ρ, roBothE.eval ρ) ρ)))
    (hAvl : AbsVal.Sat pqBaseAbs w roBothAvlTy (RShp.toAbsVal 0 0 N0 roBothAvlTy (roBothAvlShpW n0N)) (roBothE.eval ρ)) :
    CompOkAt m.AI.toIface w m.rawAns m.domQ (m.siteD w) (syncRespGenC m F.K_cap getMstE rsE roBothE) ρ
      (fun p => AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal 0 0 N0 _ prfRespOnOutW) p.1 ∧
        AbsVal.Sat pqBaseAbs w (.prod stTy roBothAvlTy) (RShp.toAbsVal 0 0 N0 _ (stS, roBothAvlShpW nNext)) p.2)
      (1000000 + 25000000 * (2 * bits F.K_cap + 2)) := by
  refine compOkAt_mono
    (compOkAt_bind (w1 := 0) (w2 := (1000000 + 25000000 * (2 * bits F.K_cap + 2)) + 0) hF
      (compOkAt_ret (cap := 0) ⟨hFrs, hFavl⟩ (P := fun p => p = (rsE.eval ρ, roBothE.eval ρ)) rfl
        (by dsimp only [exprWork]; rw [m.siteD_opX, hWrs, hWavl]))
      fun p hfp hp => by
        subst hp
        let ρS : Env (.prod (.prod authRespAtomicTy stTy) roBothAvlTy :: Γ) := .cons (rsE.eval ρ, roBothE.eval ρ) ρ
        exact compOkAt_bind (w1 := 1000000 + 25000000 * (2 * bits F.K_cap + 2)) (w2 := 0) ⟨hfp, hF⟩
          (compOkAt_syncRoBoth_dom m hCtx (Nat.zero_le _) hN ρS ⟨hfp, hF⟩
            (m5RoCacheE getMstE) (m5RootRoCacheE getMstE) (.snd .v0)
            (exprFitsW_m5RoCacheE _ ρS hFget) (exprFitsW_m5RootRoCacheE _ ρS hFget) trivial
            ((exprWork_m5RoCacheE _ _ ρS).trans hWget) ((exprWork_m5RootRoCacheE _ _ ρS).trans hWget) rfl
            ((eval_m5RoCacheE _ ρS).symm ▸ hMst.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
            ((eval_m5RootRoCacheE _ ρS).symm ▸ hMst.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) hAvl)
          fun avl _ havl => compOkAt_ret (cap := 0) ⟨trivial, ⟨trivial, trivial⟩⟩ ⟨hRs.1, ⟨hRs.2, havl⟩⟩ (by rfl))
    (fun _ h => h) (by clear * -; omega)

private theorem gmem_syncResp_hon (m : PrfMode) {w M N0 : ℕ} {F : AuthKindFuels}
    (hCtx : RegimeCtx w M N0 F) (hN : 4096 ≤ N0) {stTy : Ty pqAtomicSig}
    {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ)
    (getMstE : Expr pqAtomicOps (.prod (.prod authRespAtomicTy stTy) roBothAvlTy :: Γ) authM5AtomicTy)
    (rsE : Expr pqAtomicOps Γ (.prod authRespAtomicTy stTy)) (roBothE : Expr pqAtomicOps Γ roBothAvlTy)
    (hFrs : exprFitsW w sEnc rsE ρ) (hFavl : exprFitsW w sEnc roBothE ρ)
    (hFget : exprFitsW w sEnc getMstE (.cons (rsE.eval ρ, roBothE.eval ρ) ρ))
    (hMst : AbsVal.Sat pqBaseAbs w authM5AtomicTy (RShp.toAbsVal M 0 N0 _ (prfM5StShpH nNext))
      (getMstE.eval (.cons (rsE.eval ρ, roBothE.eval ρ) ρ)))
    (hAvl : AbsVal.Sat pqBaseAbs w roBothAvlTy (RShp.toAbsVal M 0 N0 roBothAvlTy (roBothAvlShpW n0N)) (roBothE.eval ρ))
    {p : (Ty.prod authRespAtomicTy (.prod stTy roBothAvlTy)).denote}
    (hp : GMem m.AI.toIface m.honAns (wireEval (syncRespGenC m F.K_cap getMstE rsE roBothE) ρ) p) :
    p.1 = (rsE.eval ρ).1 ∧ p.2.1 = (rsE.eval ρ).2 ∧
    AbsVal.Sat pqBaseAbs w roBothAvlTy (RShp.toAbsVal M 0 N0 roBothAvlTy (roBothAvlShpW nNext)) p.2.2 := by
  have hp := gmem_wireEval_let hp
  obtain ⟨avl, havl, hp⟩ := gmem_wireEval_bind hp
  have hpEq := gmem_wireEval_ret hp
  have hF0 : ValFitsW w sEnc (.prod (.prod authRespAtomicTy stTy) roBothAvlTy) (rsE.eval ρ, roBothE.eval ρ) :=
    ⟨exprFitsW_val w sEnc rsE ρ hF hFrs, exprFitsW_val w sEnc roBothE ρ hF hFavl⟩
  let ρS : Env (.prod (.prod authRespAtomicTy stTy) roBothAvlTy :: Γ) := .cons (rsE.eval ρ, roBothE.eval ρ) ρ
  have hSync := gmem_syncRoBoth_hon m hCtx hN ρS ⟨hF0, hF⟩
    (m5RoCacheE getMstE) (m5RootRoCacheE getMstE) (.snd .v0)
    (exprFitsW_m5RoCacheE _ ρS hFget) (exprFitsW_m5RootRoCacheE _ ρS hFget) trivial
    ((eval_m5RoCacheE _ ρS).symm ▸ hMst.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    ((eval_m5RootRoCacheE _ ρS).symm ▸ hMst.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) hAvl havl
  exact ⟨congrArg Prod.fst hpEq, congrArg (fun z => z.2.1) hpEq, congrArg (fun z => z.2.2) hpEq ▸ hSync⟩

private theorem compOkAt_syncM5ShadowRespC_dom (m : PrfMode) {w N0 : ℕ} {F : AuthKindFuels}
    (hCtx : RegimeCtx w 0 N0 F) (hN : 4096 ≤ N0)
    {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ)
    (rsE : Expr pqAtomicOps Γ (.prod authRespAtomicTy authM5AtomicTy))
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy)
    (hFrs : exprFitsW w sEnc rsE ρ) (hFavl : exprFitsW w sEnc roBothE ρ)
    (hWrs : exprWork (pqAuthEMF w).opX rsE ρ = 0) (hWavl : exprWork (pqAuthEMF w).opX roBothE ρ = 0)
    (hRs : AbsVal.Sat pqBaseAbs w (.prod authRespAtomicTy authM5AtomicTy)
      (RShp.toAbsVal 0 0 N0 _ (prfRespOnOutW, prfM5StShpW nNext)) (rsE.eval ρ))
    (hAvl : AbsVal.Sat pqBaseAbs w roBothAvlTy (RShp.toAbsVal 0 0 N0 roBothAvlTy (roBothAvlShpW n0N)) (roBothE.eval ρ)) :
    CompOkAt m.AI.toIface w m.rawAns m.domQ (m.siteD w) (syncM5ShadowRespC F.K_cap rsE roBothE) ρ
      (fun p => AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal 0 0 N0 _ prfRespOnOutW) p.1 ∧
        AbsVal.Sat pqBaseAbs w authM5ShadowStTy (RShp.toAbsVal 0 0 N0 _ (prfM5ShadowStShpW nNext)) p.2)
      (1000000 + 25000000 * (2 * bits F.K_cap + 2)) :=
  compOkAt_syncResp_dom m hCtx hN (prfM5StShpW nNext) ρ hF (.snd (.fst .v0)) rsE roBothE
    hFrs hFavl hWrs hWavl trivial rfl hRs hRs.2 hAvl

private theorem gmem_syncM5ShadowRespC_hon (m : PrfMode) {w M N0 : ℕ} {F : AuthKindFuels}
    (hCtx : RegimeCtx w M N0 F) (hN : 4096 ≤ N0)
    {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ)
    (rsE : Expr pqAtomicOps Γ (.prod authRespAtomicTy authM5AtomicTy))
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy)
    (hFrs : exprFitsW w sEnc rsE ρ) (hFavl : exprFitsW w sEnc roBothE ρ)
    (hMst : AbsVal.Sat pqBaseAbs w authM5AtomicTy (RShp.toAbsVal M 0 N0 _ (prfM5StShpH nNext)) (rsE.eval ρ).2)
    (hAvl : AbsVal.Sat pqBaseAbs w roBothAvlTy (RShp.toAbsVal M 0 N0 roBothAvlTy (roBothAvlShpW n0N)) (roBothE.eval ρ))
    {p : (Ty.prod authRespAtomicTy authM5ShadowStTy).denote}
    (hp : GMem m.AI.toIface m.honAns (wireEval (syncM5ShadowRespC (I := m.AI.toIface) F.K_cap rsE roBothE) ρ) p) :
    p.1 = (rsE.eval ρ).1 ∧ p.2.1 = (rsE.eval ρ).2 ∧
    AbsVal.Sat pqBaseAbs w roBothAvlTy (RShp.toAbsVal M 0 N0 roBothAvlTy (roBothAvlShpW nNext)) p.2.2 :=
  gmem_syncResp_hon m hCtx hN ρ hF (.snd (.fst .v0)) rsE roBothE hFrs hFavl trivial hMst hAvl hp

private theorem compOkAt_roM5Any_dom (m : PrfMode) {w N0 : ℕ} {F : AuthKindFuels}
    (hCtx : RegimeCtx w 0 N0 F) (hN : 4096 ≤ N0)
    {inpTy : Ty pqAtomicSig} (inpShp : RShp inpTy)
    (body : Comp pqAtomicOps m.AI.toIface [.prod authM5ShadowStTy inpTy]
      (.prod authRespAtomicTy authM5ShadowStTy))
    (bodyMk : Comp pqAtomicOps pqPrfMkIface [.prod authM5ShadowStTy inpTy]
      (.prod authRespAtomicTy authM5ShadowStTy))
    (hToMk : m.toMk body = bodyMk)
    (hEval : checkWp2 respOffOutW (prfM5ShadowStShpW nNext) 600000 0 0 15000000
      (evalCompR pqPrfMkIface pqMkHooksDom true [cK, cK]
        (.cons (prfM5ShadowStShpW n0N, inpShp) .nil) bodyMk) = true)
    (hCaps : CapsOk F (compLoopCaps pqPrfMkIface bodyMk) [cK, cK])
    (hLits : compLitsLeBI pqPrfMkIface rfl 4096 bodyMk = true)
    {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ)
    (msE : Expr pqAtomicOps Γ authM5ShadowStTy) (inpE : Expr pqAtomicOps Γ inpTy)
    (hFms : exprFitsW w sEnc msE ρ) (hFinp : exprFitsW w sEnc inpE ρ)
    (hWms : exprWork (pqAuthEMF w).opX msE ρ = 0) (hWinp : exprWork (pqAuthEMF w).opX inpE ρ = 0)
    (hMs : AbsVal.Sat pqBaseAbs w authM5ShadowStTy
      (RShp.toAbsVal 0 0 N0 _ (prfM5ShadowStShpW n0N)) (msE.eval ρ))
    (hInp : AbsVal.Sat pqBaseAbs w inpTy (RShp.toAbsVal 0 0 N0 _ inpShp) (inpE.eval ρ)) :
    CompOkAt m.AI.toIface w m.rawAns m.domQ (m.siteD w)
      (.bind (.ret (.pair msE inpE)) (compRename (renHead (Γ := Γ)) body)) ρ
      (fun u => AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal 0 0 N0 _ respOffOutW) u.1 ∧
        AbsVal.Sat pqBaseAbs w authM5ShadowStTy
          (RShp.toAbsVal 0 0 N0 _ (prfM5ShadowStShpW nNext)) u.2)
      (600000 + 15000000 * (2 * bits F.K_cap + 2)) := by
  rw [← Nat.zero_add (600000 + 15000000 * (2 * bits F.K_cap + 2))]
  refine compOkAt_bind hF
    (compOkAt_ret (e := .pair msE inpE) (cap := 0) ⟨hFms, hFinp⟩
      (P := fun z => z = (msE.eval ρ, inpE.eval ρ)) rfl
      (by dsimp only [exprWork]; rw [m.siteD_opX, hWms, hWinp])) ?_
  intro z hfz hz; subst hz
  have hB := m.ofToMk_dom body
    (hToMk ▸ cert_mk_dom2 hCtx (Nat.zero_le _) hEval hCaps
      (tagsSmall_prf (by clear * - hN; omega) true).2.2.2.2.2.2.1
      (compNatLitsOk_of_leBI _ rfl hN _ hLits)
      (.cons (msE.eval ρ, inpE.eval ρ) .nil) ⟨hfz, trivial⟩ ⟨⟨hMs, hInp⟩, trivial⟩
      (cap := 600000 + 15000000 * (2 * bits F.K_cap + 2)) (by clear * -; omega))
  exact compOkAt_compRename_eq (renHead (u := .prod authM5ShadowStTy inpTy) (Γ := Γ))
    (ρ := .cons (msE.eval ρ, inpE.eval ρ) ρ) (ρ0 := .cons (msE.eval ρ, inpE.eval ρ) .nil) rfl hB

private theorem gmem_roM5Any_hon (m : PrfMode) {S : Setup} {w M N0 : ℕ} {F : AuthKindFuels}
    (hCtx : RegimeCtx w M N0 F) (hN : 4096 ≤ N0)
    {inpTy : Ty pqAtomicSig} (inpShp : RShp inpTy)
    (body : Comp pqAtomicOps m.AI.toIface [.prod authM5ShadowStTy inpTy]
      (.prod authRespAtomicTy authM5ShadowStTy))
    (bodyMk : Comp pqAtomicOps pqPrfMkIface [.prod authM5ShadowStTy inpTy]
      (.prod authRespAtomicTy authM5ShadowStTy))
    (hToMk : m.toMk body = bodyMk)
    (hEval : checkHon2 (respBaseOutH S) (prfM5ShadowStShpH nNext)
      (evalCompR pqPrfMkIface pqMkHooksHonest true [cK, cK]
        (.cons (prfM5ShadowStShpH n0N, inpShp) .nil) bodyMk) = true)
    (hCaps : CapsOk F (compLoopCaps pqPrfMkIface bodyMk) [cK, cK])
    (hLits : compLitsLeBI pqPrfMkIface rfl 4096 bodyMk = true)
    {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ)
    (msE : Expr pqAtomicOps Γ authM5ShadowStTy) (inpE : Expr pqAtomicOps Γ inpTy)
    (hFms : exprFitsW w sEnc msE ρ) (hFinp : exprFitsW w sEnc inpE ρ)
    (hMs : AbsVal.Sat pqBaseAbs w authM5ShadowStTy
      (RShp.toAbsVal M 0 N0 _ (prfM5ShadowStShpH n0N)) (msE.eval ρ))
    (hInp : AbsVal.Sat pqBaseAbs w inpTy (RShp.toAbsVal M 0 N0 _ inpShp) (inpE.eval ρ))
    {u : (Ty.prod authRespAtomicTy authM5ShadowStTy).denote}
    (hu : GMem m.AI.toIface m.honAns
      (wireEval (.bind (.ret (.pair msE inpE)) (compRename (renHead (Γ := Γ)) body)) ρ) u) :
    AbsVal.Sat pqBaseAbs w (authCodec S).R (RShp.toAbsVal M 0 N0 _ (respBaseOutH S)) u.1 ∧
      AbsVal.Sat pqBaseAbs w authM5ShadowStTy
        (RShp.toAbsVal M 0 N0 _ (prfM5ShadowStShpH nNext)) u.2 := by
  have hu' := gmem_wireEval_let hu
  dsimp only [Expr.eval] at hu'
  have hfz : ValFitsW w sEnc (.prod authM5ShadowStTy inpTy) (msE.eval ρ, inpE.eval ρ) :=
    ⟨exprFitsW_val w sEnc msE ρ hF hFms, exprFitsW_val w sEnc inpE ρ hF hFinp⟩
  obtain ⟨_, hB⟩ := cert_mk_hon2 hCtx hEval hCaps
    (tagsSmall_prf (by clear * - hN; omega) true).2.2.2.2.2.2.1
    (compNatLitsOk_of_leBI _ rfl hN _ hLits)
    (.cons (msE.eval ρ, inpE.eval ρ) .nil) ⟨hfz, trivial⟩ ⟨⟨hMs, hInp⟩, trivial⟩
  rw [wireEval_compRename_eq (renHead (u := .prod authM5ShadowStTy inpTy) (Γ := Γ))
    (ρ := .cons (msE.eval ρ, inpE.eval ρ) ρ) (ρ0 := .cons (msE.eval ρ, inpE.eval ρ) .nil) rfl] at hu'
  exact m.ofToMk_hon body (fun z hz => by rw [hToMk] at hz; exact gmem_of_compOkAt hB hz) hu'

private theorem compQFit_roM5Any_noQ {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    {Ap : AnsPred A.toIface} {Q : ∀ g : A.toIface.Tag, (A.toIface.dom g).denote → Prop}
    {inpTy : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (body : Comp pqAtomicOps A.toIface [.prod authM5ShadowStTy inpTy]
      (.prod authRespAtomicTy authM5ShadowStTy))
    (hNoQ : compQPred (fun _ => false) body = true)
    (msE : Expr pqAtomicOps Γ authM5ShadowStTy) (inpE : Expr pqAtomicOps Γ inpTy) (ρ : Env Γ) :
    compQFit Ap Q (.bind (.ret (.pair msE inpE)) (compRename (renHead (Γ := Γ)) body)) ρ :=
  ⟨trivial, fun z _ => compQFit_compRename_eq (renHead (Γ := Γ))
    (ρ := .cons z ρ) (ρ0 := .cons z .nil) rfl (compQFit_of_noQueriesB _ hNoQ (.cons z .nil))⟩

private theorem emptyRoBothAvl_ok {w M N0 : ℕ} {F : AuthKindFuels}
    (hCtx : RegimeCtx w M N0 F) (hM : M ≤ 116508) (hN : 4096 ≤ N0)
    {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ) :
    exprFitsW w sEnc (emptyRoBothAvlE (Γ := Γ)) ρ ∧
    AbsVal.Sat pqBaseAbs w roBothAvlTy (RShp.toAbsVal M 0 N0 roBothAvlTy (roBothAvlShpW n0N))
      (emptyRoBothAvlE.eval ρ) ∧
    exprWork (pqAuthEMF w).opX
      (emptyRoBothAvlE (Γ := Γ)) ρ ≤ 700000 := by
  have hEmp := cert_mk_dom1 hCtx hM eval_emptyRoBothAvl_dom trivial trivial
    (compNatLitsOk_of_leBI _ rfl hN _ lits_emptyRoBothAvl)
    .nil trivial trivial (fun _ h => h) (cap := 700000) (by clear * -; omega)
  exact ⟨hEmp.1, hEmp.2.1 _ (Computational.Proofs.WordRAM.Compile.BlobAIQ.mem_gsupp_pure_self _ _), hEmp.2.2.2⟩

/-! ### Shared Work-Budget, Query-Satisfaction, & Generic 12-Arm Dispatchers -/

private theorem prf_on_work_le (S : Setup) (b : QueryBudget) (n cOnNum : ℕ)
    (hcOn : let F := AuthKindFuels.ofBudget S b; 180000 + 825 * F.K_ro + 8500 * bits F.K_cap ≤ cOnNum)
    {c0 cOn cRo cCap : ℕ} (h0 : c0 ≤ 4500000000) (hOn : cOn ≤ 900000000)
    (hRo : cRo ≤ 250000) (hCap : cCap ≤ 25000000) :
    let F := AuthKindFuels.ofBudget S b
    let m0 := authKindCounts b 0
    c0 + cOn * F.K_on + cRo * F.K_ro + cCap * (2 * bits F.K_cap + 2) ≤
      min (4000000000 * (b.q_total + 1) + 5800000000 + 150 * (n + 1))
        (8800 * cOnNum + 4000000000 * (m0 + 1) + 5800000000 + 150 * (n + 1)) := by
  dsimp only at hcOn ⊢
  set F := AuthKindFuels.ofBudget S b
  have hKon : F.K_on = authKindCounts b 0 := AuthKindFuels.K_on_eq_M_on S b
  have hKon_q : F.K_on ≤ b.q_total := hKon ▸ Nat.min_le_right _ _
  have hKro_q : F.K_ro ≤ b.q_total := by dsimp [F, AuthKindFuels.ofBudget]; exact Nat.min_le_left _ _
  have hB : bits F.K_cap ≤ b.q_total + 3 := ofBudget_bits_K_cap_le S b
  have h1 : cOn * F.K_on ≤ 900000000 * F.K_on := Nat.mul_le_mul_right _ hOn
  have h2 : cRo * F.K_ro ≤ 250000 * F.K_ro := Nat.mul_le_mul_right _ hRo
  have h3 : cCap * (2 * bits F.K_cap + 2) ≤ 25000000 * (2 * bits F.K_cap + 2) := Nat.mul_le_mul_right _ hCap
  rw [hKon] at h1 hKon_q ⊢
  exact le_min (by omega) (by omega)

private theorem prf_off_work_le (S : Setup) (b : QueryBudget) (n cOffNum : ℕ)
    (hcOff : let F := AuthKindFuels.ofBudget S b; 4420 * bits F.K_cap + 1750 ≤ cOffNum)
    {c0 cCap : ℕ} (h0 : c0 ≤ 1000000) (hCap : cCap ≤ 16000000) :
    let F := AuthKindFuels.ofBudget S b
    c0 + cCap * (2 * bits F.K_cap + 2) ≤
      min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
        (10800 * cOffNum + 30 * (n + 1) + 400000000) := by
  dsimp only at hcOff ⊢
  set F := AuthKindFuels.ofBudget S b
  have hB : bits F.K_cap ≤ b.q_total + 3 := ofBudget_bits_K_cap_le S b
  have h3 : cCap * (2 * bits F.K_cap + 2) ≤ 16000000 * (2 * bits F.K_cap + 2) := Nat.mul_le_mul_right _ hCap
  exact le_min (by omega) (by omega)

private theorem prf_fin_work_le (S : Setup) (b : QueryBudget) :
    let F := AuthKindFuels.ofBudget S b
    let m0 := authKindCounts b 0
    1000 + 72000000 * F.K_on + 1000000 * (F.K_on * F.K_on) ≤
      1000000000 + 500000000 * (m0 * (m0 + 1)) := by
  dsimp only
  have hKon : (AuthKindFuels.ofBudget S b).K_on = authKindCounts b 0 := AuthKindFuels.K_on_eq_M_on S b
  rw [hKon]
  have hsq : authKindCounts b 0 * (authKindCounts b 0 + 1) =
      authKindCounts b 0 * authKindCounts b 0 + authKindCounts b 0 := by ring
  rw [hsq]; omega

private theorem aNone_rdec_le {S : Setup} {n : ℕ} (hMin : authWireMin ≤ n) (t : AuthQuery S) :
    (BitCodec.encode ((authCodec S).rdec t (.inl ()))).length ≤ n := by
  have := encode_nat_le12 (k := 0) (by decide)
  have h400 : 400000 ≤ n := le_trans (by decide : 400000 ≤ authWireMin) hMin
  change (BitCodec.encode (0 : ℕ)).length ≤ n; omega

private theorem aNone_rdec_le3000 {S : Setup} (t : AuthQuery S) :
    (BitCodec.encode ((authCodec S).rdec t (.inl ()))).length ≤ 3000 := by
  have := encode_nat_le12 (k := 0) (by decide)
  change (BitCodec.encode (0 : ℕ)).length ≤ 3000; omega

private theorem recvShW_noM : RShp.noM authRecvQAtomicTy recvShW = true := by krfl

private theorem auth_recvQ_sat_hon {S : Setup} {b : QueryBudget} {w n N0 : ℕ}
    (hs : UnboundedAuthSide S b w n) (hN32 : 2 ^ 32 ≤ N0)
    {k' : Fin S.N_id} {j : Fin S.N_recv} {msg : PreKeyMsg}
    {t : AuthQuery S} (ht : ((authGame S).encQ t).length ≤ n)
    {xv : authRecvQAtomicTy.denote}
    (hCase : (∃ o, t = .recvOPK k' j o msg ∧ xv = (k'.val, (j.val, (o.val, preKeyMsgV msg)))) ∨
      (∃ l, t = .recvNoOPK k' j l msg ∧ xv = (k'.val, (j.val, (l.val, preKeyMsgV msg))))) :
    AbsVal.Sat pqBaseAbs w authRecvQAtomicTy (RShp.toAbsVal (n / 18) 0 N0 _ recvShW) xv ∧
    msg.aeadCt.length ≤ n / 9 ∧
    (∀ M', msg.aeadCt.length ≤ M' → 165 ≤ msg.hdr.kemCt.length →
      AbsVal.Sat pqBaseAbs w authRecvQAtomicTy (RShp.toAbsVal M' 0 N0 _ recvShH) xv) ∧
    (msg.hdr.kemCt.length < 165 →
      AbsVal.Sat pqBaseAbs w authRecvQAtomicTy (RShp.toAbsVal (n / 18) 0 N0 _ recvShShortH) xv) ∧
    (165 ≤ msg.hdr.kemCt.length → ∀ (M' : ℕ) (rv : (authCodec S).R.denote), M' = max (n / 18) msg.aeadCt.length →
      AbsVal.Sat pqBaseAbs w (authCodec S).R (RShp.toAbsVal M' 0 N0 _ (respRecvOutH S)) rv →
      (BitCodec.encode ((authCodec S).rdec t rv)).length ≤ n) := by
  have hMin := hs.2.1
  rcases hCase with ⟨o, rfl, rfl⟩ | ⟨l, rfl, rfl⟩
  · exact ⟨by rw [RShp.toAbsVal_noM (M1 := n / 18) (M2 := 0) _ recvShW recvShW_noM]
              exact authQueryOnShp_sat (w := w) (nQ := 2 ^ 20) (idx := 0) hs.2.2.2.1 hN32
                (.recvOPK k' j o msg) rfl (ht.trans hs.2.2.1),
      (auth_recvQ_ct_le ht).1 k' j o msg rfl,
      fun M' hM' _ => authQueryRecvShpH_sat (w := w) (nQ := 2 ^ 20) (M := M') (idx := 0) (N0 := N0)
        hs.2.2.2.1 hN32 le_rfl (.recvOPK k' j o msg) (Or.inl ⟨k', j, o, msg, rfl, hM'⟩) (ht.trans hs.2.2.1),
      fun hlt => authQueryRecvShortKemShpH_sat (w := w) (nQ := 2 ^ 20) (M := n / 18) (idx := 0) (N0 := N0)
        hs.2.2.2.1 hN32 le_rfl (.recvOPK k' j o msg) (Or.inl ⟨k', j, o, msg, rfl, by omega⟩) (ht.trans hs.2.2.1),
      fun hkem M' rv hMeq hr => encode_rdec_le_of_respRecvOutH hMin ht hkem (Or.inl ⟨o, rfl⟩) (hMeq ▸ hr)⟩
  · exact ⟨by rw [RShp.toAbsVal_noM (M1 := n / 18) (M2 := 0) _ recvShW recvShW_noM]
              exact authQueryOnShp_sat (w := w) (nQ := 2 ^ 20) (idx := 0) hs.2.2.2.1 hN32
                (.recvNoOPK k' j l msg) rfl (ht.trans hs.2.2.1),
      (auth_recvQ_ct_le ht).2 k' j l msg rfl,
      fun M' hM' _ => authQueryRecvShpH_sat (w := w) (nQ := 2 ^ 20) (M := M') (idx := 0) (N0 := N0)
        hs.2.2.2.1 hN32 le_rfl (.recvNoOPK k' j l msg) (Or.inr ⟨k', j, l, msg, rfl, hM'⟩) (ht.trans hs.2.2.1),
      fun hlt => authQueryRecvShortKemShpH_sat (w := w) (nQ := 2 ^ 20) (M := n / 18) (idx := 0) (N0 := N0)
        hs.2.2.2.1 hN32 le_rfl (.recvNoOPK k' j l msg) (Or.inr ⟨k', j, l, msg, rfl, by omega⟩) (ht.trans hs.2.2.1),
      fun hkem M' rv hMeq hr => encode_rdec_le_of_respRecvOutH hMin ht hkem (Or.inr ⟨l, rfl⟩) (hMeq ▸ hr)⟩

private theorem auth_sendQ_sat_hon {S : Setup} {b : QueryBudget} {w n N0 : ℕ}
    (hs : UnboundedAuthSide S b w n) (hN32 : 2 ^ 32 ≤ N0)
    {u' : Fin S.N_id} {bu : _root_.SignalPqxdh.PreKeyBundleInput} {m0 m1 : Bytes}
    {t : AuthQuery S} (ht : ((authGame S).encQ t).length ≤ n)
    {xv : authSendQAtomicTy.denote}
    (hCase : (∃ i : Fin S.N_send_opk, t = .sendOPK u' i bu m0 m1 ∧ xv = (u'.val, (i.val, (bundleV bu, (m0, m1))))) ∨
      (∃ i : Fin S.N_send_no_opk, t = .sendNoOPK u' i bu m0 m1 ∧ xv = (u'.val, (i.val, (bundleV bu, (m0, m1))))))
    (hm : m0.length = m1.length) :
    AbsVal.Sat pqBaseAbs w authSendQAtomicTy (RShp.toAbsVal (n / 18) 0 N0 _ sendShH) xv := by
  rcases hCase with ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩
  · have hL := (auth_sendQ_len_le ht).1 u' i bu m0 m1 rfl hm
    exact authQuerySendShpH_sat (w := w) (nQ := 2 ^ 20) (M := n / 18) (idx := 0) (N0 := N0) hs.2.2.2.1 hN32 le_rfl
      (.sendOPK u' i bu m0 m1) (Or.inl ⟨u', i, bu, m0, m1, rfl, hL, hm ▸ hL⟩) (ht.trans hs.2.2.1)
  · have hL := (auth_sendQ_len_le ht).2 u' i bu m0 m1 rfl hm
    exact authQuerySendShpH_sat (w := w) (nQ := 2 ^ 20) (M := n / 18) (idx := 0) (N0 := N0) hs.2.2.2.1 hN32 le_rfl
      (.sendNoOPK u' i bu m0 m1) (Or.inr ⟨u', i, bu, m0, m1, rfl, hL, hm ▸ hL⟩) (ht.trans hs.2.2.1)

private theorem recvShLen32_sat {w N0 : ℕ} {xv : authRecvQAtomicTy.denote}
    (hxv : AbsVal.Sat pqBaseAbs w authRecvQAtomicTy (RShp.toAbsVal 0 0 N0 _ recvShW) xv)
    (h1 : xv.2.2.2.1.1.length = 32) (h2 : xv.2.2.2.1.2.1.length = 32) (h3 : xv.2.2.2.2.1.length = 32) :
    AbsVal.Sat pqBaseAbs w authRecvQAtomicTy (RShp.toAbsVal 0 0 N0 _ recvShLen32) xv :=
  ⟨hxv.1, hxv.2.1, hxv.2.2.1,
   ⟨sat_pbDom (by clear * - h1; omega : xv.2.2.2.1.1.length ≤ 32),
    sat_pbDom (by clear * - h2; omega : xv.2.2.2.1.2.1.length ≤ 32),
    hxv.2.2.2.1.2.2.1, hxv.2.2.2.1.2.2.2.1, hxv.2.2.2.1.2.2.2.2.1, hxv.2.2.2.1.2.2.2.2.2⟩,
   sat_pbDom (by clear * - h3; omega : xv.2.2.2.2.1.length ≤ 32), hxv.2.2.2.2.2.1, hxv.2.2.2.2.2.2⟩

private theorem fin_sat_n0N {N0 k : ℕ} (hk : k ≤ 2 ^ 32) (hN32 : 2 ^ 32 ≤ N0) (x : Fin k) :
    x.val ≤ n0N.eval 0 N0 := by
  have := x.isLt; dsimp [n0N, NatB.ofN, NatB.eval]; omega

private theorem registerKey_sat_bMaxM {S : Setup} {w M N0 : ℕ} (sk : Bytes)
    (h : ((authGame S).encQ (.registerKey sk)).length ≤ 2 ^ 20) :
    AbsVal.Sat pqBaseAbs w (PB 32) (RShp.toAbsVal M 0 N0 (PB 32) bMaxM) sk := by
  have hL : (BitCodec.encode (11 : ℕ) ++ BitCodec.encode sk).length ≤ 2 ^ 20 := h
  rw [List.length_append, encode_bytes_len] at hL
  exact sat_pbDom (by dsimp [bMaxM, LinB.const, LinB.eval]; omega : sk.length ≤ bMaxM.eval M)

private theorem sat_rshp_step_noM {w M₁ M₂ a b : ℕ} {t : Ty pqAtomicSig}
    {sN s0 : RShp t} (hShift : RShp.leShift 1560 t sN s0 = true) (hNoM : RShp.noM t s0 = true)
    {v : t.denote} (hv : AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M₁ 0 a t sN) v) (h : a + 1560 ≤ b) :
    AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M₂ 0 b t s0) v := by
  have h1 := sat_rshp_step hShift h hv
  rwa [RShp.toAbsVal_noM (M1 := M₁) (M2 := M₂) t s0 hNoM] at h1

private theorem prf_idealW_toNext : RShp.le shA (prfIdealShpW n0N) (prfIdealShpW nNext) = true := by krfl
private theorem prf_idealH_toNext : RShp.le shA (prfIdealShpH n0N) (prfIdealShpH nNext) = true := by krfl
private theorem roAvl_toNext : RShp.le roBothAvlTy (roBothAvlShpW n0N) (roBothAvlShpW nNext) = true := by krfl

private abbrev prfDispatchC (m : PrfMode) (S : Setup) (F : AuthKindFuels) (checkAuth : Bool) {σR : Ty pqAtomicSig}
    (baseArm : ∀ {arg : PT},
      BaseStep arg →
      Comp pqAtomicOps m.AI.toIface [embedTy arg, σR, authQueryAtomicTy] (.prod (authCodec S).R σR))
    (aSend : Bool → Comp pqAtomicOps m.AI.toIface [authSendQAtomicTy, .prod σR shA, authQueryAtomicTy]
      (.prod (authCodec S).R (.prod σR shA)))
    (aRecv : Bool → Comp pqAtomicOps m.AI.toIface [authRecvQAtomicTy, .prod σR shA, authQueryAtomicTy]
      (.prod (authCodec S).R (.prod σR shA)))
    (aRo : Comp pqAtomicOps m.AI.toIface [PB 192, .prod σR shA, authQueryAtomicTy]
      (.prod (authCodec S).R (.prod σR shA)))
    (aRoRoot : Comp pqAtomicOps m.AI.toIface [.prod (PB 32) (PB 32), .prod σR shA, authQueryAtomicTy]
      (.prod (authCodec S).R (.prod σR shA))) :
    Comp pqAtomicOps m.AI.toIface [.prod σR shA, (authCodec S).Q] (.prod (authCodec S).R (.prod σR shA)) :=
  dispatchAuthQ (.var (.succ .zero))
    (shadowArmC (sh := shA) (baseArm (fun mst x => m5InitPrin1KeyB checkAuth F.K_on mst x)))
    (shadowArmC (sh := shA) (baseArm (fun mst x => m5CorruptB checkAuth F.K_on mst x)))
    (shadowArmC (sh := shA) (baseArm (fun mst x => m5GenSpkB checkAuth F.K_on mst x)))
    (shadowArmC (sh := shA) (baseArm (fun mst x => m5GenOpkB checkAuth F.K_on mst x)))
    (aSend true) (aSend false) (aRecv true) (aRecv false) aRo aRoRoot
    (shadowArmC (sh := shA) (.ret (I := m.AI.toIface) (.pair aNoneAtomicE .v1)))
    (shadowArmC (sh := shA) (baseArm (fun mst x => m5RegisterB checkAuth mst x)))

private abbrev prfDomPost {S : Setup} {σ : Ty pqAtomicSig} (w : ℕ) (b : QueryBudget) (k : ℕ)
    (stW : NatB → RShp σ) (t : AuthQuery S) (v : (Ty.prod (authCodec S).R σ).denote) : Prop :=
  NoDhSecretsAuth v.1 ∧
    AbsVal.Sat pqBaseAbs w σ (RShp.toAbsVal 0 0 (prfN0 b (k + 1)) _ (stW n0N)) v.2 ∧
    (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ 20000000 ∧
    (authQueryKind t = 1 → (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ 3000)

private abbrev prfDomWork {S : Setup} (b : QueryBudget) (n cOnNum cOffNum : ℕ) (t : AuthQuery S) : ℕ :=
  let m0 := authKindCounts b 0
  if (authGame S).kind t = 0 then
    min (4000000000 * (b.q_total + 1) + 5800000000 + 150 * (n + 1))
      (8800 * cOnNum + 4000000000 * (m0 + 1) + 5800000000 + 150 * (n + 1))
  else
    min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
      (10800 * cOffNum + 30 * (n + 1) + 400000000)

private theorem prf_dispatch_dom (m : PrfMode) {S : Setup} {b : QueryBudget} {w n k cOnNum cOffNum : ℕ}
    (hs : UnboundedAuthSide S b w n) (_hk : k < b.q_total)
    (hcOn : let F := AuthKindFuels.ofBudget S b; 180000 + 825 * F.K_ro + 8500 * bits F.K_cap ≤ cOnNum)
    (hcOff : let F := AuthKindFuels.ofBudget S b; 4420 * bits F.K_cap + 1750 ≤ cOffNum)
    (checkAuth : Bool) {σR : Ty pqAtomicSig} (stW : NatB → RShp σR)
    (hStWToNext : RShp.le σR (stW n0N) (stW nNext) = true)
    (hStWStep : ∀ {M₁ M₂ a b' : ℕ} {s : (Ty.prod σR shA).denote},
      AbsVal.Sat pqBaseAbs w (.prod σR shA)
        (RShp.toAbsVal M₁ 0 a _ (stW nNext, prfIdealShpW nNext)) s →
      a + 1560 ≤ b' →
      AbsVal.Sat pqBaseAbs w (.prod σR shA)
        (RShp.toAbsVal M₂ 0 b' _ (stW n0N, prfIdealShpW n0N)) s)
    (baseArm : ∀ {arg : PT},
      BaseStep arg →
      Comp pqAtomicOps m.AI.toIface [embedTy arg, σR, authQueryAtomicTy] (.prod (authCodec S).R σR))
    (aSend : Bool → Comp pqAtomicOps m.AI.toIface [authSendQAtomicTy, .prod σR shA, authQueryAtomicTy]
      (.prod (authCodec S).R (.prod σR shA)))
    (aRecv : Bool → Comp pqAtomicOps m.AI.toIface [authRecvQAtomicTy, .prod σR shA, authQueryAtomicTy]
      (.prod (authCodec S).R (.prod σR shA)))
    (aRo : Comp pqAtomicOps m.AI.toIface [PB 192, .prod σR shA, authQueryAtomicTy]
      (.prod (authCodec S).R (.prod σR shA)))
    (aRoRoot : Comp pqAtomicOps m.AI.toIface [.prod (PB 32) (PB 32), .prod σR shA, authQueryAtomicTy]
      (.prod (authCodec S).R (.prod σR shA)))
    (sR : σR.denote) (sSh : shA.denote) (t : AuthQuery S) (hq : ((authGame S).encQ t).length ≤ n)
    (hS : AbsVal.Sat pqBaseAbs w (.prod σR shA)
      (RShp.toAbsVal 0 0 (prfN0 b k) _ (stW n0N, prfIdealShpW n0N)) (sR, sSh))
    (hFs : ValFitsW w sEnc (.prod σR shA) (sR, sSh))
    (hBase : ∀ {arg : PT} {ts : List FuelTag} {argS : RShp (embedTy arg)} {c0 : ℕ}
      (step : BaseStep arg),
      checkWp2 prfRespOnOutW (prfM5StShpW nNext) c0 0 0 0
        (evalCompR pqPrfMkIface pqMkHooksDom true ts (.cons (prfM5StShpW n0N, argS) .nil)
          (rawMkPrimLift1 (m5Step1 step))) = true →
      CapsOk (AuthKindFuels.ofBudget S b) (compLoopCaps pqPrfMkIface (rawMkPrimLift1 (m5Step1 step))) ts →
      TagsSmall (prfN0 b k) ts →
      compLitsLeBI pqPrfMkIface rfl 4096 (rawMkPrimLift1 (m5Step1 step)) = true →
      ∀ (av : (embedTy arg).denote),
        ValFitsW w sEnc (embedTy arg) av →
        AbsVal.Sat pqBaseAbs w (embedTy arg) (RShp.toAbsVal 0 0 (prfN0 b k) _ argS) av →
        CompOkAt m.AI.toIface w m.rawAns m.domQ (m.siteD w) (shadowArmC (sh := shA) (baseArm step))
          (.cons av (.cons (sR, sSh) (.cons ((authCodec S).qenc t) .nil)))
          (fun u => AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal 0 0 (prfN0 b k) _ prfRespOnOutW) u.1 ∧
            AbsVal.Sat pqBaseAbs w (.prod σR shA)
              (RShp.toAbsVal 0 0 (prfN0 b k) _ (stW nNext, prfIdealShpW nNext)) u.2) c0)
    (hSend : ∀ (opk : Bool) (xv : authSendQAtomicTy.denote),
      ValFitsW w sEnc authSendQAtomicTy xv →
      AbsVal.Sat pqBaseAbs w authSendQAtomicTy (RShp.toAbsVal 0 0 (prfN0 b k) _ sendShW) xv →
      CompOkAt m.AI.toIface w m.rawAns m.domQ (m.siteD w) (aSend opk)
        (.cons xv (.cons (sR, sSh) (.cons ((authCodec S).qenc t) .nil)))
        (fun u => AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal 0 0 (prfN0 b k) _ prfRespOnOutW) u.1 ∧
          AbsVal.Sat pqBaseAbs w (.prod σR shA)
            (RShp.toAbsVal 0 0 (prfN0 b k) _ (stW nNext, prfIdealShpW nNext)) u.2)
        (3911000000 + 140000000 * (AuthKindFuels.ofBudget S b).K_on +
          230000 * (AuthKindFuels.ofBudget S b).K_ro + 25000000 * (2 * bits (AuthKindFuels.ofBudget S b).K_cap + 2)))
    (hRecv : ∀ (opk : Bool) (xv : authRecvQAtomicTy.denote),
      ValFitsW w sEnc authRecvQAtomicTy xv →
      AbsVal.Sat pqBaseAbs w authRecvQAtomicTy (RShp.toAbsVal 0 0 (prfN0 b k) _ recvShW) xv →
      CompOkAt m.AI.toIface w m.rawAns m.domQ (m.siteD w) (aRecv opk)
        (.cons xv (.cons (sR, sSh) (.cons ((authCodec S).qenc t) .nil)))
        (fun u => AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal 0 0 (prfN0 b k) _ prfRespOnOutW) u.1 ∧
          AbsVal.Sat pqBaseAbs w (.prod σR shA)
            (RShp.toAbsVal 0 0 (prfN0 b k) _ (stW nNext, prfIdealShpW nNext)) u.2)
        (4451000000 + 900000000 * (AuthKindFuels.ofBudget S b).K_on +
          200000 * (AuthKindFuels.ofBudget S b).K_ro + 25000000 * (2 * bits (AuthKindFuels.ofBudget S b).K_cap + 2)))
    (hRo : ∀ (sec : Bytes), ValFitsW w sEnc (PB 192 : Ty pqAtomicSig) sec →
      AbsVal.Sat pqBaseAbs w (PB 192 : Ty pqAtomicSig) (RShp.toAbsVal 0 0 (prfN0 b k) _ bMaxM) sec →
      CompOkAt m.AI.toIface w m.rawAns m.domQ (m.siteD w) aRo
        (.cons sec (.cons (sR, sSh) (.cons ((authCodec S).qenc t) .nil)))
        (fun u => AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal 0 0 (prfN0 b k) _ respOffOutW) u.1 ∧
          AbsVal.Sat pqBaseAbs w (.prod σR shA)
            (RShp.toAbsVal 0 0 (prfN0 b k) _ (stW nNext, prfIdealShpW nNext)) u.2)
        (600000 + 16000000 * (2 * bits (AuthKindFuels.ofBudget S b).K_cap + 2)))
    (hRoRoot : ∀ (rk dh : Bytes), ValFitsW w sEnc (.prod (PB 32) (PB 32) : Ty pqAtomicSig) (rk, dh) →
      AbsVal.Sat pqBaseAbs w (.prod (PB 32) (PB 32) : Ty pqAtomicSig)
        (RShp.toAbsVal 0 0 (prfN0 b k) _ (bMaxM, bMaxM)) (rk, dh) →
      CompOkAt m.AI.toIface w m.rawAns m.domQ (m.siteD w) aRoRoot
        (.cons (rk, dh) (.cons (sR, sSh) (.cons ((authCodec S).qenc t) .nil)))
        (fun u => AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal 0 0 (prfN0 b k) _ respOffOutW) u.1 ∧
          AbsVal.Sat pqBaseAbs w (.prod σR shA)
            (RShp.toAbsVal 0 0 (prfN0 b k) _ (stW nNext, prfIdealShpW nNext)) u.2)
        (600000 + 16000000 * (2 * bits (AuthKindFuels.ofBudget S b).K_cap + 2))) :
    CompOkAt m.AI.toIface w m.rawAns m.domQ (m.siteD w)
      (prfDispatchC m S (AuthKindFuels.ofBudget S b) checkAuth baseArm aSend aRecv aRo aRoRoot)
      (.cons (sR, sSh) (.cons ((authCodec S).qenc t) .nil))
      (prfDomPost w b k (fun nL => (stW nL, prfIdealShpW nL)) t)
      (prfDomWork b n cOnNum cOffNum t) := by
  dsimp only [prfDispatchC, prfDomPost, prfDomWork]
  let F := AuthKindFuels.ofBudget S b; let N0 := prfN0 b k
  have hN32 : 2 ^ 32 ≤ N0 := prfN0_ge32 b k
  have hN4 : 4 ≤ N0 := (by decide : 4 ≤ 2 ^ 32).trans hN32
  have hStepN : N0 + 1560 ≤ prfN0 b (k + 1) := prfN0_step b k
  have hFq : ValFitsW w sEnc (authCodec S).Q ((authCodec S).qenc t) := auth_q_fit hs hq
  let Post : (Ty.prod (authCodec S).R (.prod σR shA)).denote → Prop := fun v =>
    NoDhSecretsAuth v.1 ∧
      AbsVal.Sat pqBaseAbs w (.prod σR shA) (RShp.toAbsVal 0 0 (prfN0 b (k + 1)) _ (stW n0N, prfIdealShpW n0N)) v.2 ∧
      (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ 20000000 ∧
      (authQueryKind t = 1 → (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ 3000)
  have hOnPost : ∀ v, (AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal 0 0 N0 _ prfRespOnOutW) v.1 ∧
      AbsVal.Sat pqBaseAbs w (.prod σR shA) (RShp.toAbsVal 0 0 N0 _ (stW nNext, prfIdealShpW nNext)) v.2) →
      (authGame S).kind t = 0 → Post v := fun v hv hk0 =>
    let hL := prfRespOnOutW_noDh_and_len t hv.1
    ⟨hL.1, hStWStep hv.2 hStepN, hL.2, fun hk1 => by have : (authGame S).kind t = authQueryKind t := rfl; omega⟩
  have hOffPost : ∀ v, (AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal 0 0 N0 _ respOffOutW) v.1 ∧
      AbsVal.Sat pqBaseAbs w (.prod σR shA) (RShp.toAbsVal 0 0 N0 _ (stW nNext, prfIdealShpW nNext)) v.2) →
      Post v := fun v hv =>
    let hL := respOffOutW_noDh_and_len t hv.1
    ⟨hL.1, hStWStep hv.2 hStepN, hL.2.trans (by decide), fun _ => hL.2.trans (by decide)⟩
  have hBaseW : ∀ {c0 : ℕ}, c0 ≤ 85000000 →
      c0 ≤ min (4000000000 * (b.q_total + 1) + 5800000000 + 150 * (n + 1))
        (8800 * cOnNum + 4000000000 * (authKindCounts b 0 + 1) + 5800000000 + 150 * (n + 1)) := fun {c0} hc0 =>
    (prf_on_work_le S b n cOnNum hcOn (c0 := c0) (cOn := 0) (cRo := 0) (cCap := 0)
      (hc0.trans (by decide)) (by decide) (by decide) (by decide)).trans' (by clear * -; omega)
  have hOnW := prf_on_work_le S b n cOnNum hcOn (c0 := 4451000000) (cOn := 900000000)
    (cRo := 200000) (cCap := 25000000) (by decide) (by decide) (by decide) (by decide)
  have hOffW := prf_off_work_le S b n cOffNum hcOff (c0 := 600000) (cCap := 16000000) (by decide) (by decide)
  have hqOnOf (hk0 : (authGame S).kind t = 0) :=
    authQueryOnShp_sat (w := w) (nQ := 2 ^ 20) (idx := 0) hs.2.2.2.1 hN32 t hk0 (hq.trans hs.2.2.1)
  have hOn {Γ} {c : Comp pqAtomicOps m.AI.toIface Γ (.prod (authCodec S).R (.prod σR shA))} {ρ w0}
      (hk0 : (authGame S).kind t = 0)
      (hc : CompOkAt m.AI.toIface w m.rawAns m.domQ (m.siteD w) c ρ
        (fun u => AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal 0 0 N0 _ prfRespOnOutW) u.1 ∧
          AbsVal.Sat pqBaseAbs w (.prod σR shA) (RShp.toAbsVal 0 0 N0 _ (stW nNext, prfIdealShpW nNext)) u.2) w0)
      (hw : w0 ≤ min (4000000000 * (b.q_total + 1) + 5800000000 + 150 * (n + 1))
          (8800 * cOnNum + 4000000000 * (authKindCounts b 0 + 1) + 5800000000 + 150 * (n + 1))) :
      CompOkAt m.AI.toIface w m.rawAns m.domQ (m.siteD w) c ρ Post
        (if (authGame S).kind t = 0 then
          min (4000000000 * (b.q_total + 1) + 5800000000 + 150 * (n + 1))
            (8800 * cOnNum + 4000000000 * (authKindCounts b 0 + 1) + 5800000000 + 150 * (n + 1))
        else min (4000000000 * (b.q_total + 1) + 150 * (n + 1)) (10800 * cOffNum + 30 * (n + 1) + 400000000)) := by
    simp only [hk0, ↓reduceIte]; exact compOkAt_mono hc (fun v hv => hOnPost v hv hk0) hw
  have hSendW := prf_on_work_le S b n cOnNum hcOn (c0 := 3911000000) (cOn := 140000000)
    (cRo := 230000) (cCap := 25000000) (by decide) (by decide) (by decide) (by decide)
  refine compOkAt_dispatchAuthQ (sTy := .prod σR shA) (out := .prod (authCodec S).R (.prod σR shA))
    _ _ _ _ _ _ _ _ _ _ _ _ (sR, sSh) t Post _
    (fun u ht => hOn (by rw [ht]; rfl) (hBase (fun mst x => m5InitPrin1KeyB checkAuth F.K_on mst x)
      (eval_prfInitPrin_dom checkAuth F.K_on) (capsOk_prfBase F checkAuth).1 (tagsSmall_prf hN4 true).2.2.2.2.2.2.2.1
      (lits_prfInitPrin checkAuth F.K_on) u.val (by rw [ht] at hFq; exact hFq) (fin_sat_n0N hs.2.2.2.1.1 hN32 u)) (hBaseW (by decide)))
    (fun u ht => hOn (by rw [ht]; rfl) (hBase (fun mst x => m5CorruptB checkAuth F.K_on mst x)
      (eval_prfCorrupt_dom checkAuth F.K_on) (capsOk_prfBase F checkAuth).2.1 (tagsSmall_prf hN4 true).2.2.2.2.2.2.2.2
      (lits_prfCorrupt checkAuth F.K_on) u.val (by rw [ht] at hFq; exact hFq) (fin_sat_n0N hs.2.2.2.1.1 hN32 u)) (hBaseW (by decide)))
    (fun u j ht => hOn (by rw [ht]; rfl) (hBase (fun mst x => m5GenSpkB checkAuth F.K_on mst x)
      (eval_prfGenSpk_dom checkAuth F.K_on) (capsOk_prfBase F checkAuth).2.2.1 (tagsSmall_prf hN4 true).2.2.2.2.2.2.2.2
      (lits_prfGenSpk checkAuth F.K_on) (u.val, j.val) (by rw [ht] at hFq; exact hFq)
      ⟨fin_sat_n0N hs.2.2.2.1.1 hN32 u, fin_sat_n0N hs.2.2.2.1.2.1 hN32 j⟩) (hBaseW (by decide)))
    (fun u j o ht => hOn (by rw [ht]; rfl) (hBase (fun mst x => m5GenOpkB checkAuth F.K_on mst x)
      (eval_prfGenOpk_dom checkAuth F.K_on) (capsOk_prfBase F checkAuth).2.2.2.1 (tagsSmall_prf hN4 true).2.2.2.2.2.2.2.1
      (lits_prfGenOpk checkAuth F.K_on) (u.val, (j.val, o.val)) (by rw [ht] at hFq; exact hFq)
      ⟨fin_sat_n0N hs.2.2.2.1.1 hN32 u, fin_sat_n0N hs.2.2.2.1.2.1 hN32 j, fin_sat_n0N hs.2.2.2.1.2.2.1 hN32 o⟩) (hBaseW (by decide)))
    (fun _ _ _ _ _ ht => let hk0 : (authGame S).kind t = 0 := by rw [ht]; rfl
      hOn hk0 (hSend true _ (by rw [ht] at hFq; exact hFq) (by have h := hqOnOf hk0; rw [ht] at h; exact h)) hSendW)
    (fun _ _ _ _ _ ht => let hk0 : (authGame S).kind t = 0 := by rw [ht]; rfl
      hOn hk0 (hSend false _ (by rw [ht] at hFq; exact hFq) (by have h := hqOnOf hk0; rw [ht] at h; exact h)) hSendW)
    (fun _ _ _ _ ht => let hk0 : (authGame S).kind t = 0 := by rw [ht]; rfl
      hOn hk0 (hRecv true _ (by rw [ht] at hFq; exact hFq) (by have h := hqOnOf hk0; rw [ht] at h; exact h)) hOnW)
    (fun _ _ _ _ ht => let hk0 : (authGame S).kind t = 0 := by rw [ht]; rfl
      hOn hk0 (hRecv false _ (by rw [ht] at hFq; exact hFq) (by have h := hqOnOf hk0; rw [ht] at h; exact h)) hOnW)
    (fun sec ht => by
      have hk1 : (authGame S).kind t ≠ 0 := by subst ht; exact Nat.one_ne_zero
      have hqOff := authQueryOffShpC_sat (w := w) (nQ := 2 ^ 20) (idx := 0) (N0 := N0) (M := 0) le_rfl t (by rw [ht]; rfl) (hq.trans hs.2.2.1)
      simp only [hk1, ↓reduceIte]
      exact compOkAt_mono (hRo sec (by rw [ht] at hFq; exact hFq) (by rw [ht] at hqOff; exact hqOff)) hOffPost hOffW)
    (fun rk dh ht => by
      have hk1 : (authGame S).kind t ≠ 0 := by subst ht; exact Nat.one_ne_zero
      have hqOff := authQueryOffShpC_sat (w := w) (nQ := 2 ^ 20) (idx := 0) (N0 := N0) (M := 0) le_rfl t (by rw [ht]; rfl) (hq.trans hs.2.2.1)
      simp only [hk1, ↓reduceIte]
      exact compOkAt_mono (hRoRoot rk dh (by rw [ht] at hFq; exact hFq) (by rw [ht] at hqOff; exact hqOff)) hOffPost hOffW)
    (fun ht => hOn (by rw [ht]; rfl) (compOkAt_mono
      (compOkAt_shadowArmC (a := .unit) (σR := σR) (sh := shA) (r := authRespAtomicTy)
        (.ret (I := m.AI.toIface) (.pair aNoneAtomicE .v1)) () sR sSh (.cons ((authCodec S).qenc t) .nil)
        ⟨trivial, hFs, hFq, trivial⟩
        (compOkAt_ret (t := .prod authRespAtomicTy σR) (cap := 0) ⟨trivial, trivial⟩
          (P := fun (u : (Ty.prod authRespAtomicTy σR).denote) =>
            AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal 0 0 N0 _ prfRespOnOutW) u.1 ∧
            AbsVal.Sat pqBaseAbs w σR (RShp.toAbsVal 0 0 N0 _ (stW nNext)) u.2)
          ⟨trivial, sat_rshp_toNext hStWToNext hS.1⟩ (by rfl)))
      (fun v hv => ⟨hv.1.1, ⟨hv.1.2, hv.2.symm ▸ sat_rshp_toNext prf_idealW_toNext hS.2⟩⟩) le_rfl) (Nat.zero_le _))
    (fun sk ht => hOn (by rw [ht]; rfl) (hBase (arg := B 32) (ts := []) (argS := bMaxM)
      (fun mst x => m5RegisterB checkAuth mst x) (eval_prfRegister_dom checkAuth) (capsOk_prfBase F checkAuth).2.2.2.2
      trivial (lits_prfRegister checkAuth) sk (by rw [ht] at hFq; exact hFq)
      (registerKey_sat_bMaxM sk (ht ▸ hq.trans hs.2.2.1))) (hBaseW (by decide)))

private theorem prf_dispatch_short (m : PrfMode) {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (checkAuth : Bool) {σR : Ty pqAtomicSig}
    (baseArm : ∀ {arg : PT},
      BaseStep arg →
      Comp pqAtomicOps m.AI.toIface [embedTy arg, σR, authQueryAtomicTy] (.prod (authCodec S).R σR))
    (aSend : Bool → Comp pqAtomicOps m.AI.toIface [authSendQAtomicTy, .prod σR shA, authQueryAtomicTy]
      (.prod (authCodec S).R (.prod σR shA)))
    (aRecv : Bool → Comp pqAtomicOps m.AI.toIface [authRecvQAtomicTy, .prod σR shA, authQueryAtomicTy]
      (.prod (authCodec S).R (.prod σR shA)))
    (aRo : Comp pqAtomicOps m.AI.toIface [PB 192, .prod σR shA, authQueryAtomicTy]
      (.prod (authCodec S).R (.prod σR shA)))
    (aRoRoot : Comp pqAtomicOps m.AI.toIface [.prod (PB 32) (PB 32), .prod σR shA, authQueryAtomicTy]
      (.prod (authCodec S).R (.prod σR shA)))
    (sR : σR.denote) (sSh : shA.denote) (t : AuthQuery S) (hq : ((authGame S).encQ t).length ≤ n)
    (hBase : ∀ {arg : PT} {ts : List FuelTag} {argS : RShp (embedTy arg)}
      (step : BaseStep arg),
      checkShort (evalCompR pqPrfMkIface pqMkHooksShort true ts (.cons (prfM5StShpW n0N, argS) .nil)
        (rawMkPrimLift1 (m5Step1 step))) = true →
      CapsOk (AuthKindFuels.ofBudget S b) (compLoopCaps pqPrfMkIface (rawMkPrimLift1 (m5Step1 step))) ts →
      TagsSmall (prfN0 b k) ts →
      compLitsLeBI pqPrfMkIface rfl 4096 (rawMkPrimLift1 (m5Step1 step)) = true →
      ∀ (av : (embedTy arg).denote),
        ValFitsW w sEnc (embedTy arg) av →
        AbsVal.Sat pqBaseAbs w (embedTy arg) (RShp.toAbsVal 0 0 (prfN0 b k) _ argS) av →
        compQFit m.shortAns m.shortQ (shadowArmC (sh := shA) (baseArm step))
          (.cons av (.cons (sR, sSh) (.cons ((authCodec S).qenc t) .nil))))
    (hSend : ∀ (opk : Bool) (xv : authSendQAtomicTy.denote),
      ValFitsW w sEnc authSendQAtomicTy xv →
      AbsVal.Sat pqBaseAbs w authSendQAtomicTy (RShp.toAbsVal 0 0 (prfN0 b k) _ sendShW) xv →
      compQFit m.shortAns m.shortQ (aSend opk) (.cons xv (.cons (sR, sSh) (.cons ((authCodec S).qenc t) .nil))))
    (hRecv : ∀ (opk : Bool) (xv : authRecvQAtomicTy.denote),
      ValFitsW w sEnc authRecvQAtomicTy xv →
      AbsVal.Sat pqBaseAbs w authRecvQAtomicTy (RShp.toAbsVal 0 0 (prfN0 b k) _ recvShW) xv →
      compQFit m.shortAns m.shortQ (aRecv opk) (.cons xv (.cons (sR, sSh) (.cons ((authCodec S).qenc t) .nil))))
    (hRo : ∀ sec, compQFit m.shortAns m.shortQ aRo (.cons sec (.cons (sR, sSh) (.cons ((authCodec S).qenc t) .nil))))
    (hRoRoot : ∀ rk dh, compQFit m.shortAns m.shortQ aRoRoot (.cons (rk, dh) (.cons (sR, sSh) (.cons ((authCodec S).qenc t) .nil)))) :
    compQFit m.shortAns m.shortQ
      (prfDispatchC m S (AuthKindFuels.ofBudget S b) checkAuth baseArm aSend aRecv aRo aRoRoot)
      (.cons (sR, sSh) (.cons ((authCodec S).qenc t) .nil)) := by
  let F := AuthKindFuels.ofBudget S b; let N0 := prfN0 b k
  have hN32 : 2 ^ 32 ≤ N0 := prfN0_ge32 b k
  have hN4 : 4 ≤ N0 := (by decide : 4 ≤ 2 ^ 32).trans hN32
  have hFq : ValFitsW w sEnc (authCodec S).Q ((authCodec S).qenc t) := auth_q_fit hs hq
  refine compQFit_dispatchAuthQ (sTy := .prod σR shA) (out := .prod (authCodec S).R (.prod σR shA))
    _ _ _ _ _ _ _ _ _ _ _ _ (sR, sSh) t
    (fun u ht => ?_) (fun u ht => ?_) (fun u j ht => ?_) (fun u j o ht => ?_)
    (fun u' i bu m0 m1 ht => ?_) (fun u' i bu m0 m1 ht => ?_)
    (fun k' j o msg ht => ?_) (fun k' j l msg ht => ?_)
    (fun sec _ => hRo sec) (fun rk dh _ => hRoRoot rk dh)
    (fun _ => compQFit_shadowArmC_gen (a := .unit) (σR := σR) (sh := shA) (r := (authCodec S).R)
      (.ret (I := m.AI.toIface) (.pair aNoneAtomicE .v1)) () sR sSh (.cons ((authCodec S).qenc t) .nil) trivial)
    (fun sk ht => ?_)
  · exact hBase (fun mst x => m5InitPrin1KeyB checkAuth F.K_on mst x) (eval_prfInitPrin_short checkAuth F.K_on)
      (capsOk_prfBase F checkAuth).1 (tagsSmall_prf hN4 true).2.2.2.2.2.2.2.1 (lits_prfInitPrin checkAuth F.K_on)
      u.val (by rw [ht] at hFq; exact hFq) (fin_sat_n0N hs.2.2.2.1.1 hN32 u)
  · exact hBase (fun mst x => m5CorruptB checkAuth F.K_on mst x) (eval_prfCorrupt_short checkAuth F.K_on)
      (capsOk_prfBase F checkAuth).2.1 (tagsSmall_prf hN4 true).2.2.2.2.2.2.2.2 (lits_prfCorrupt checkAuth F.K_on)
      u.val (by rw [ht] at hFq; exact hFq) (fin_sat_n0N hs.2.2.2.1.1 hN32 u)
  · exact hBase (fun mst x => m5GenSpkB checkAuth F.K_on mst x) (eval_prfGenSpk_short checkAuth F.K_on)
      (capsOk_prfBase F checkAuth).2.2.1 (tagsSmall_prf hN4 true).2.2.2.2.2.2.2.2 (lits_prfGenSpk checkAuth F.K_on)
      (u.val, j.val) (by rw [ht] at hFq; exact hFq) ⟨fin_sat_n0N hs.2.2.2.1.1 hN32 u, fin_sat_n0N hs.2.2.2.1.2.1 hN32 j⟩
  · exact hBase (fun mst x => m5GenOpkB checkAuth F.K_on mst x) (eval_prfGenOpk_short checkAuth F.K_on)
      (capsOk_prfBase F checkAuth).2.2.2.1 (tagsSmall_prf hN4 true).2.2.2.2.2.2.2.1 (lits_prfGenOpk checkAuth F.K_on)
      (u.val, (j.val, o.val)) (by rw [ht] at hFq; exact hFq)
      ⟨fin_sat_n0N hs.2.2.2.1.1 hN32 u, fin_sat_n0N hs.2.2.2.1.2.1 hN32 j, fin_sat_n0N hs.2.2.2.1.2.2.1 hN32 o⟩
  · have hqOn := authQueryOnShp_sat (w := w) (nQ := 2 ^ 20) (idx := 0) hs.2.2.2.1 hN32 t (by rw [ht]; rfl) (hq.trans hs.2.2.1)
    exact hSend true _ (by rw [ht] at hFq; exact hFq) (by rw [ht] at hqOn; exact hqOn)
  · have hqOn := authQueryOnShp_sat (w := w) (nQ := 2 ^ 20) (idx := 0) hs.2.2.2.1 hN32 t (by rw [ht]; rfl) (hq.trans hs.2.2.1)
    exact hSend false _ (by rw [ht] at hFq; exact hFq) (by rw [ht] at hqOn; exact hqOn)
  · have hqOn := authQueryOnShp_sat (w := w) (nQ := 2 ^ 20) (idx := 0) hs.2.2.2.1 hN32 t (by rw [ht]; rfl) (hq.trans hs.2.2.1)
    exact hRecv true _ (by rw [ht] at hFq; exact hFq) (by rw [ht] at hqOn; exact hqOn)
  · have hqOn := authQueryOnShp_sat (w := w) (nQ := 2 ^ 20) (idx := 0) hs.2.2.2.1 hN32 t (by rw [ht]; rfl) (hq.trans hs.2.2.1)
    exact hRecv false _ (by rw [ht] at hFq; exact hFq) (by rw [ht] at hqOn; exact hqOn)
  · exact hBase (arg := B 32) (ts := []) (argS := bMaxM)
      (fun mst x => m5RegisterB checkAuth mst x) (eval_prfRegister_short checkAuth) (capsOk_prfBase F checkAuth).2.2.2.2
      trivial (lits_prfRegister checkAuth) sk (by rw [ht] at hFq; exact hFq)
      (registerKey_sat_bMaxM sk (ht ▸ hq.trans hs.2.2.1))

private abbrev PrfHonPost {S : Setup} {σ : Ty pqAtomicSig} (w n : ℕ) (stH : NatB → RShp σ)
    (t : AuthQuery S) (v : (Ty.prod (authCodec S).R σ).denote) : Prop :=
  (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ n ∧
  ∃ N1, AbsVal.Sat pqBaseAbs w σ (RShp.toAbsVal (n / 18) 0 N1 _ (stH n0N)) v.2

private abbrev RecvHonPrem {S : Setup} (b : QueryBudget) (w n c : ℕ) (t : AuthQuery S)
    (msg : PreKeyMsg) (xv : authRecvQAtomicTy.denote) : Prop :=
  AbsVal.Sat pqBaseAbs w authRecvQAtomicTy (RShp.toAbsVal (n / 18) 0 (prfN0 b c) _ recvShW) xv ∧
  msg.aeadCt.length ≤ n / 9 ∧
  (∀ M', msg.aeadCt.length ≤ M' → 165 ≤ msg.hdr.kemCt.length →
    AbsVal.Sat pqBaseAbs w authRecvQAtomicTy (RShp.toAbsVal M' 0 (prfN0 b c) _ recvShH) xv) ∧
  (msg.hdr.kemCt.length < 165 →
    AbsVal.Sat pqBaseAbs w authRecvQAtomicTy (RShp.toAbsVal (n / 18) 0 (prfN0 b c) _ recvShShortH) xv) ∧
  (165 ≤ msg.hdr.kemCt.length → ∀ (M' : ℕ) (rv : (authCodec S).R.denote), M' = max (n / 18) msg.aeadCt.length →
    AbsVal.Sat pqBaseAbs w (authCodec S).R (RShp.toAbsVal M' 0 (prfN0 b c) _ (respRecvOutH S)) rv →
    (BitCodec.encode ((authCodec S).rdec t rv)).length ≤ n) ∧
  ValFitsW w sEnc authRecvQAtomicTy xv

private theorem prf_dispatch_hon (m : PrfMode) {S : Setup} {b : QueryBudget} {w n c : ℕ}
    (hs : UnboundedAuthSide S b w n) (checkAuth : Bool) {σR : Ty pqAtomicSig}
    (stH : NatB → RShp σR)
    (hStHToNext : RShp.le σR (stH n0N) (stH nNext) = true)
    (hStHStep : ∀ {M a b' : ℕ} {s : (Ty.prod σR shA).denote},
      AbsVal.Sat pqBaseAbs w (.prod σR shA) (RShp.toAbsVal M 0 a _ (stH nNext, prfIdealShpH nNext)) s →
      a + 1560 ≤ b' →
      AbsVal.Sat pqBaseAbs w (.prod σR shA) (RShp.toAbsVal M 0 b' _ (stH n0N, prfIdealShpH n0N)) s)
    (baseArm : ∀ {arg : PT},
      BaseStep arg →
      Comp pqAtomicOps m.AI.toIface [embedTy arg, σR, authQueryAtomicTy] (.prod (authCodec S).R σR))
    (aSend : Bool → Comp pqAtomicOps m.AI.toIface [authSendQAtomicTy, .prod σR shA, authQueryAtomicTy]
      (.prod (authCodec S).R (.prod σR shA)))
    (aRecv : Bool → Comp pqAtomicOps m.AI.toIface [authRecvQAtomicTy, .prod σR shA, authQueryAtomicTy]
      (.prod (authCodec S).R (.prod σR shA)))
    (aRo : Comp pqAtomicOps m.AI.toIface [PB 192, .prod σR shA, authQueryAtomicTy]
      (.prod (authCodec S).R (.prod σR shA)))
    (aRoRoot : Comp pqAtomicOps m.AI.toIface [.prod (PB 32) (PB 32), .prod σR shA, authQueryAtomicTy]
      (.prod (authCodec S).R (.prod σR shA)))
    (sR : σR.denote) (sSh : shA.denote) (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ n)
    (hS : AbsVal.Sat pqBaseAbs w (.prod σR shA) (RShp.toAbsVal (n / 18) 0 (prfN0 b c) _ (stH n0N, prfIdealShpH n0N)) (sR, sSh))
    (hBase : ∀ {arg : PT} {ts : List FuelTag} {argS : RShp (embedTy arg)}
      (step : BaseStep arg),
      checkHon2 (respBaseOutH S) (prfM5StShpH nNext)
        (evalCompR pqPrfMkIface pqMkHooksHonest true ts (.cons (prfM5StShpH n0N, argS) .nil)
          (rawMkPrimLift1 (m5Step1 step))) = true →
      CapsOk (AuthKindFuels.ofBudget S b) (compLoopCaps pqPrfMkIface (rawMkPrimLift1 (m5Step1 step))) ts →
      TagsSmall (prfN0 b c) ts →
      compLitsLeBI pqPrfMkIface rfl 4096 (rawMkPrimLift1 (m5Step1 step)) = true →
      ∀ (av : (embedTy arg).denote),
        ValFitsW w sEnc (embedTy arg) av →
        AbsVal.Sat pqBaseAbs w (embedTy arg) (RShp.toAbsVal (n / 18) 0 (prfN0 b c) _ argS) av →
        ∀ u, GMem m.AI.toIface m.honAns
          (wireEval (shadowArmC (sh := shA) (baseArm step)) (.cons av (.cons (sR, sSh) (.cons ((authCodec S).qenc t) .nil)))) u →
          AbsVal.Sat pqBaseAbs w (authCodec S).R (RShp.toAbsVal (n / 18) 0 (prfN0 b c) _ (respBaseOutH S)) u.1 ∧
          AbsVal.Sat pqBaseAbs w (.prod σR shA) (RShp.toAbsVal (n / 18) 0 (prfN0 b c) _ (stH nNext, prfIdealShpH nNext)) u.2)
    (hSend : ∀ (opk : Bool) (xv : authSendQAtomicTy.denote),
      (xv.2.2.2.1.length = xv.2.2.2.2.length →
        AbsVal.Sat pqBaseAbs w authSendQAtomicTy (RShp.toAbsVal (n / 18) 0 (prfN0 b c) _ sendShH) xv) →
      ValFitsW w sEnc authSendQAtomicTy xv →
      ∀ v, GMem m.AI.toIface m.honAns
        (wireEval (aSend opk) (.cons xv (.cons (sR, sSh) (.cons ((authCodec S).qenc t) .nil)))) v →
        PrfHonPost w n (fun nL => (stH nL, prfIdealShpH nL)) t v)
    (hRecv : ∀ (opk : Bool) (msg : PreKeyMsg) (xv : authRecvQAtomicTy.denote),
      RecvHonPrem b w n c t msg xv →
      ∀ v, GMem m.AI.toIface m.honAns
        (wireEval (aRecv opk) (.cons xv (.cons (sR, sSh) (.cons ((authCodec S).qenc t) .nil)))) v →
        PrfHonPost w n (fun nL => (stH nL, prfIdealShpH nL)) t v)
    (hRo : ∀ (sec : Bytes), t = .roQuery sec →
      AbsVal.Sat pqBaseAbs w (PB 192) (RShp.toAbsVal (n / 18) 0 (prfN0 b c) _ bMaxM) sec →
      ∀ v, GMem m.AI.toIface m.honAns
        (wireEval aRo (.cons sec (.cons (sR, sSh) (.cons ((authCodec S).qenc t) .nil)))) v →
        AbsVal.Sat pqBaseAbs w (authCodec S).R (RShp.toAbsVal (n / 18) 0 (prfN0 b c) _ (respBaseOutH S)) v.1 ∧
        AbsVal.Sat pqBaseAbs w (.prod σR shA) (RShp.toAbsVal (n / 18) 0 (prfN0 b c) _ (stH nNext, prfIdealShpH nNext)) v.2)
    (hRoRoot : ∀ (rk dh : Bytes), t = .roRootQuery rk dh →
      AbsVal.Sat pqBaseAbs w (.prod (PB 32) (PB 32)) (RShp.toAbsVal (n / 18) 0 (prfN0 b c) _ (bMaxM, bMaxM)) (rk, dh) →
      ∀ v, GMem m.AI.toIface m.honAns
        (wireEval aRoRoot (.cons (rk, dh) (.cons (sR, sSh) (.cons ((authCodec S).qenc t) .nil)))) v →
        AbsVal.Sat pqBaseAbs w (authCodec S).R (RShp.toAbsVal (n / 18) 0 (prfN0 b c) _ (respBaseOutH S)) v.1 ∧
        AbsVal.Sat pqBaseAbs w (.prod σR shA) (RShp.toAbsVal (n / 18) 0 (prfN0 b c) _ (stH nNext, prfIdealShpH nNext)) v.2) :
    ∀ v ∈ gsupp m.AI.toIface m.honAns (wireEval
      (prfDispatchC m S (AuthKindFuels.ofBudget S b) checkAuth baseArm aSend aRecv aRo aRoRoot)
      (.cons (sR, sSh) (.cons ((authCodec S).qenc t) .nil))),
      PrfHonPost w n (fun nL => (stH nL, prfIdealShpH nL)) t v := by
  let F := AuthKindFuels.ofBudget S b; let N0 := prfN0 b c
  have hN32 : 2 ^ 32 ≤ N0 := prfN0_ge32 b c
  have hN4 : 4 ≤ N0 := (by decide : 4 ≤ 2 ^ 32).trans hN32
  have hStepN : N0 + 1560 ≤ prfN0 b (c + 1) := prfN0_step b c
  have hFq : ValFitsW w sEnc (authCodec S).Q ((authCodec S).qenc t) := auth_q_fit hs ht
  have hBaseRet : ∀ {rv : (authCodec S).R.denote} {st' : (Ty.prod σR shA).denote},
      AbsVal.Sat pqBaseAbs w (authCodec S).R (RShp.toAbsVal (n / 18) 0 N0 _ (respBaseOutH S)) rv →
      AbsVal.Sat pqBaseAbs w (.prod σR shA) (RShp.toAbsVal (n / 18) 0 N0 _ (stH nNext, prfIdealShpH nNext)) st' →
      (BitCodec.encode ((authCodec S).rdec t rv)).length ≤ n ∧
      ∃ N1, AbsVal.Sat pqBaseAbs w (.prod σR shA) (RShp.toAbsVal (n / 18) 0 N1 _ (stH n0N, prfIdealShpH n0N)) st' :=
    fun {rv _} hr hs' => ⟨encode_rdec_le_of_respFitR hs.2.1 t ht rv (respBaseOutH_to_respFitR hr),
      ⟨prfN0 b (c + 1), hStHStep hs' hStepN⟩⟩
  refine gsupp_dispatchAuthQ (sTy := .prod σR shA) (out := .prod (authCodec S).R (.prod σR shA))
    _ _ _ _ _ _ _ _ _ _ _ _ (sR, sSh) t _
    (fun u hEq v hv => ?_) (fun u hEq v hv => ?_) (fun u j hEq v hv => ?_) (fun u j o hEq v hv => ?_)
    (fun u' i bu m0 m1 hEq v hv => ?_) (fun u' i bu m0 m1 hEq v hv => ?_)
    (fun k' j o msg hEq v hv => ?_) (fun k' j l msg hEq v hv => ?_)
    (fun sec hEq v hv => ?_) (fun rk dh hEq v hv => ?_) (fun hEq v hv => ?_) (fun sk hEq v hv => ?_)
  · obtain ⟨h1, h2⟩ := hBase (fun mst x => m5InitPrin1KeyB checkAuth F.K_on mst x) (eval_prfInitPrin_hon checkAuth F.K_on S)
      (capsOk_prfBase F checkAuth).1 (tagsSmall_prf hN4 true).2.2.2.2.2.2.2.1 (lits_prfInitPrin checkAuth F.K_on)
      u.val (by rw [hEq] at hFq; exact hFq) (fin_sat_n0N hs.2.2.2.1.1 hN32 u) v hv
    exact hBaseRet h1 h2
  · obtain ⟨h1, h2⟩ := hBase (fun mst x => m5CorruptB checkAuth F.K_on mst x) (eval_prfCorrupt_hon checkAuth F.K_on S)
      (capsOk_prfBase F checkAuth).2.1 (tagsSmall_prf hN4 true).2.2.2.2.2.2.2.2 (lits_prfCorrupt checkAuth F.K_on)
      u.val (by rw [hEq] at hFq; exact hFq) (fin_sat_n0N hs.2.2.2.1.1 hN32 u) v hv
    exact hBaseRet h1 h2
  · obtain ⟨h1, h2⟩ := hBase (fun mst x => m5GenSpkB checkAuth F.K_on mst x) (eval_prfGenSpk_hon checkAuth F.K_on S)
      (capsOk_prfBase F checkAuth).2.2.1 (tagsSmall_prf hN4 true).2.2.2.2.2.2.2.2 (lits_prfGenSpk checkAuth F.K_on)
      (u.val, j.val) (by rw [hEq] at hFq; exact hFq)
      ⟨fin_sat_n0N hs.2.2.2.1.1 hN32 u, fin_sat_n0N hs.2.2.2.1.2.1 hN32 j⟩ v hv
    exact hBaseRet h1 h2
  · obtain ⟨h1, h2⟩ := hBase (fun mst x => m5GenOpkB checkAuth F.K_on mst x) (eval_prfGenOpk_hon checkAuth F.K_on S)
      (capsOk_prfBase F checkAuth).2.2.2.1 (tagsSmall_prf hN4 true).2.2.2.2.2.2.2.1 (lits_prfGenOpk checkAuth F.K_on)
      (u.val, (j.val, o.val)) (by rw [hEq] at hFq; exact hFq)
      ⟨fin_sat_n0N hs.2.2.2.1.1 hN32 u, fin_sat_n0N hs.2.2.2.1.2.1 hN32 j, fin_sat_n0N hs.2.2.2.1.2.2.1 hN32 o⟩ v hv
    exact hBaseRet h1 h2
  · exact hSend true _ (fun hm => auth_sendQ_sat_hon hs hN32 ht (Or.inl ⟨i, hEq, rfl⟩) hm)
      (by rw [hEq] at hFq; exact hFq) v hv
  · exact hSend false _ (fun hm => auth_sendQ_sat_hon hs hN32 ht (Or.inr ⟨i, hEq, rfl⟩) hm)
      (by rw [hEq] at hFq; exact hFq) v hv
  · obtain ⟨h1, h2, h3, h4, h5⟩ := auth_recvQ_sat_hon hs hN32 ht (Or.inl ⟨o, hEq, rfl⟩)
    exact hRecv true msg _ ⟨h1, h2, h3, h4, h5, by rw [hEq] at hFq; exact hFq⟩ v hv
  · obtain ⟨h1, h2, h3, h4, h5⟩ := auth_recvQ_sat_hon hs hN32 ht (Or.inr ⟨l, hEq, rfl⟩)
    exact hRecv false msg _ ⟨h1, h2, h3, h4, h5, by rw [hEq] at hFq; exact hFq⟩ v hv
  · have hqOff := authQueryOffShpC_sat (w := w) (nQ := 2 ^ 20) (idx := 0) (N0 := N0) (M := n / 18) le_rfl
      (.roQuery sec) rfl (hEq ▸ ht.trans hs.2.2.1)
    obtain ⟨h1, h2⟩ := hRo sec hEq hqOff v hv
    exact hBaseRet h1 h2
  · have hqOff := authQueryOffShpC_sat (w := w) (nQ := 2 ^ 20) (idx := 0) (N0 := N0) (M := n / 18) le_rfl
      (.roRootQuery rk dh) rfl (hEq ▸ ht.trans hs.2.2.1)
    obtain ⟨h1, h2⟩ := hRoRoot rk dh hEq hqOff v hv
    exact hBaseRet h1 h2
  · obtain ⟨hp, hvSh⟩ := gmem_shadowArmC (a := .unit) (σR := σR) (sh := shA) (r := authRespAtomicTy)
      (.ret (I := m.AI.toIface) (.pair aNoneAtomicE .v1)) () sR sSh (.cons ((authCodec S).qenc t) .nil) hv
    have hpEq := gmem_wireEval_ret hp
    have hv1 : v.1 = .inl () := congrArg Prod.fst hpEq
    have hv21 : v.2.1 = sR := congrArg Prod.snd hpEq
    exact hBaseRet (hv1.symm ▸ trivial)
      ⟨hv21.symm ▸ sat_rshp_toNext hStHToNext hS.1,
       hvSh.symm ▸ sat_rshp_toNext prf_idealH_toNext hS.2⟩
  · obtain ⟨h1, h2⟩ := hBase (arg := B 32) (ts := []) (argS := bMaxM)
      (fun mst x => m5RegisterB checkAuth mst x) (eval_prfRegister_hon checkAuth S) (capsOk_prfBase F checkAuth).2.2.2.2
      trivial (lits_prfRegister checkAuth) sk (by rw [hEq] at hFq; exact hFq)
      (registerKey_sat_bMaxM sk (hEq ▸ ht.trans hs.2.2.1)) v hv
    exact hBaseRet h1 h2

private theorem prf_recv_hon_core (m : PrfMode) {S : Setup} {b : QueryBudget} {w n c : ℕ}
    (hs : UnboundedAuthSide S b w n) (hsum : c < b.q_total)
    {F : AuthKindFuels} (hFeq : F = AuthKindFuels.ofBudget S b)
    {stPT resPT : PT} {ts : List FuelTag}
    (stShp : RShp (embedTy stPT))
    (resShpSt resShpHon resShpShort : RShp (embedTy resPT))
    (getResp : (embedTy resPT).denote → (authCodec S).R.denote)
    (hGetHon : ∀ {M : ℕ} {y : (embedTy resPT).denote},
      AbsVal.Sat pqBaseAbs w (embedTy resPT) (RShp.toAbsVal M 0 (prfN0 b c) _ resShpHon) y →
      AbsVal.Sat pqBaseAbs w (authCodec S).R (RShp.toAbsVal M 0 (prfN0 b c) _ (respRecvOutH S)) (getResp y))
    (hGetShort : ∀ {M : ℕ} {y : (embedTy resPT).denote},
      AbsVal.Sat pqBaseAbs w (embedTy resPT) (RShp.toAbsVal M 0 (prfN0 b c) _ resShpShort) y →
      AbsVal.Sat pqBaseAbs w (authCodec S).R (RShp.toAbsVal M 0 (prfN0 b c) _ (respRecvShortKemOutH S)) (getResp y))
    (cRecv : Comp pqAtomicOps m.AI.toIface
      [embedTy (.prod (.prod stPT recvQTy) idealShadowTy)]
      (embedTy (.prod resPT idealShadowTy)))
    (hEvalSt : checkHon1 (t := embedTy _) (resShpSt, prfIdealShpH nNext)
      (evalCompR m.AI.toIface m.hooksHon true ts (env1 ((stShp, recvShW), prfIdealShpH n0N)) cRecv) = true)
    (hEvalHon : checkHon1 (t := embedTy _) (resShpHon, prfIdealShpH nNext)
      (evalCompR m.AI.toIface m.hooksHon true ts (env1 ((stShp, recvShH), prfIdealShpH n0N)) cRecv) = true)
    (hEvalShort : checkHon1 (t := embedTy _) (resShpShort, prfIdealShpH nNext)
      (evalCompR m.AI.toIface m.hooksHon true ts (env1 ((stShp, recvShShortH), prfIdealShpH n0N)) cRecv) = true)
    (hCaps : CapsBox m.AI.toIface F cRecv ts)
    (hSm : TagsSmall (prfN0 b c) ts)
    (hLits : compLitsLeBI m.AI.toIface rfl 4096 cRecv = true)
    (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ n)
    (msg : PreKeyMsg) (xv : authRecvQAtomicTy.denote)
    (sV : (embedTy stPT).denote) (sSh : shA.denote)
    (hF : EnvFitsW w sEnc (.cons (t := embedTy (.prod (.prod stPT recvQTy) idealShadowTy)) ((sV, xv), sSh) .nil))
    (hSV : AbsVal.Sat pqBaseAbs w (embedTy stPT) (RShp.toAbsVal (n / 18) 0 (prfN0 b c) _ stShp) sV)
    (hSh : AbsVal.Sat pqBaseAbs w shA (RShp.toAbsVal (n / 18) 0 (prfN0 b c) _ (prfIdealShpH n0N)) sSh)
    (hP : RecvHonPrem b w n c t msg xv)
    (hCapOut : RShp.capsOk (embedTy (.prod resPT idealShadowTy)) (resShpSt, prfIdealShpH nNext) = true)
    {tv : (embedTy (.prod resPT idealShadowTy)).denote}
    (htv : GMem m.AI.toIface m.honAns (wireEval cRecv (.cons ((sV, xv), sSh) .nil)) tv) :
    (BitCodec.encode ((authCodec S).rdec t (getResp tv.1))).length ≤ n ∧
    ValFitsW w sEnc (embedTy resPT) tv.1 ∧
    AbsVal.Sat pqBaseAbs w (embedTy resPT) (RShp.toAbsVal (n / 18) 0 (prfN0 b c) _ resShpSt) tv.1 ∧
    AbsVal.Sat pqBaseAbs w shA (RShp.toAbsVal (n / 18) 0 (prfN0 b c) _ (prfIdealShpH nNext)) tv.2 := by
  subst hFeq
  obtain ⟨hxvW, hct, hxvH, hxvS, hRespH, _⟩ := hP
  have hN : 4096 ≤ prfN0 b c := (by decide : 4096 ≤ 2 ^ 32).trans (prfN0_ge32 b c)
  have hLitsOk := compNatLitsOk_of_leBI _ rfl hN _ hLits
  have hCtx : RegimeCtx w (n / 18) (prfN0 b c) (AuthKindFuels.ofBudget S b) :=
    prf_ctx hs (prf_n_div18_le hs).2 (by clear * - hsum; omega)
  obtain ⟨_, hHSt⟩ := m.honCert1 hCtx hEvalSt hCaps.get hSm hLitsOk
    (.cons ((sV, xv), sSh) .nil) hF ⟨⟨⟨hSV, hxvW⟩, hSh⟩, trivial⟩
  have hSat := gmem_of_compOkAt hHSt htv
  have hFv : ValFitsW w sEnc _ tv := valFitsW_of_sat_rshp hCtx hCapOut hSat
  refine ⟨?_, hFv.1, hSat.1, hSat.2⟩
  by_cases hkem : 165 ≤ msg.hdr.kemCt.length
  · have hctLe : msg.aeadCt.length ≤ 2 ^ 17 := by have hn20 : n ≤ 2 ^ 20 := hs.2.2.1; omega
    let M' := max (n / 18) msg.aeadCt.length
    have hCtx' := prf_ctx hs (k := c) (max_le (prf_n_div18_le hs).2 hctLe) (by clear * - hsum; omega)
    obtain ⟨_, hHR⟩ := m.honCert1 hCtx' hEvalHon hCaps.get hSm hLitsOk (.cons ((sV, xv), sSh) .nil) hF
      ⟨⟨⟨sat_rshp_mono_M (Nat.le_max_left _ _) hSV, hxvH M' (Nat.le_max_right _ _) hkem⟩,
        sat_rshp_mono_M (Nat.le_max_left _ _) hSh⟩, trivial⟩
    exact hRespH hkem M' (getResp tv.1) rfl (hGetHon (gmem_of_compOkAt hHR htv).1)
  · obtain ⟨_, hHS⟩ := m.honCert1 hCtx hEvalShort hCaps.get hSm hLitsOk
      (.cons ((sV, xv), sSh) .nil) hF ⟨⟨⟨hSV, hxvS (by omega)⟩, hSh⟩, trivial⟩
    exact encode_rdec_le_of_respFitR hs.2.1 t ht (getResp tv.1)
      (respRecvShortKemOutH_to_respFitR (hGetShort (gmem_of_compOkAt hHS htv).1))

private theorem ck_pbPair32_fits {w : ℕ} (hw64 : 64 ≤ w) (x : Bytes × Bytes)
    (hx1 : x.1.length ≤ 2 ^ 20) (hx2 : x.2.length ≤ 2 ^ 20) :
    EnvFitsW w sEnc (.cons (t := (.prod (PB 32) (PB 32) : Ty pqAtomicSig)) x .nil) := by
  have h64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hF1 : ValFitsW w sEnc (t := (PB 32 : Ty pqAtomicSig)) x.1 := by
    have := encode_bytes_len x.1; change (BitCodec.encode x.1).length < 2 ^ w; omega
  have hF2 : ValFitsW w sEnc (t := (PB 32 : Ty pqAtomicSig)) x.2 := by
    have := encode_bytes_len x.2; change (BitCodec.encode x.2).length < 2 ^ w; omega
  exact ⟨⟨hF1, hF2⟩, trivial⟩

private theorem ck_pbPair32_take_sat {w M N0 : ℕ} (x : Bytes × Bytes) :
    AbsVal.Sat pqBaseAbs w (.prod (PB 32) (PB 32))
      (RShp.toAbsVal M 0 N0 _ (b32, b32)) (x.1.take 32, x.2.take 32) :=
  ⟨sat_pbDom (by rw [List.length_take]; exact (Nat.min_le_left _ _).trans (by dsimp [b32, bC, LinB.const, LinB.eval]; omega)),
   sat_pbDom (by rw [List.length_take]; exact (Nat.min_le_left _ _).trans (by dsimp [b32, bC, LinB.const, LinB.eval]; omega))⟩

private theorem ck_inLen_le {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) (x : Bytes × Bytes)
    (hx : ((ckWire (authGame S)).cIn.encode x).length ≤ authNIO n) :
    x.1.length ≤ 2 ^ 20 ∧ x.2.length ≤ 2 ^ 20 := by
  have henc : (ckWire (authGame S)).cIn.encode x = BitCodec.encode x.1 ++ BitCodec.encode x.2 := rfl
  rw [henc, List.length_append, encode_bytes_len, encode_bytes_len] at hx
  have hn20 : n ≤ 2 ^ 20 := hs.2.2.1; unfold authNIO at hx; omega

private theorem compOkAt_baseArm_dom (m : PrfMode) {S : Setup} {w N0 : ℕ} {F : AuthKindFuels}
    (hCtx : RegimeCtx w 0 N0 F) (hN : 4096 ≤ N0)
    {σR : Ty pqAtomicSig} (stWNext : RShp σR) {arg : PT} (step : BaseStep arg)
    {ts : List FuelTag} {argS : RShp (embedTy arg)} {c0 : ℕ}
    (getMstE : Expr pqAtomicOps [embedTy arg, σR, authQueryAtomicTy] authM5AtomicTy)
    (retE : Expr pqAtomicOps [.prod authRespAtomicTy authM5AtomicTy, embedTy arg, σR, authQueryAtomicTy]
      (.prod (authCodec S).R σR))
    (hE : checkWp2 prfRespOnOutW (prfM5StShpW nNext) c0 0 0 0
      (evalCompR pqPrfMkIface pqMkHooksDom true ts (.cons (prfM5StShpW n0N, argS) .nil) (rawMkPrimLift1 (m5Step1 step))) = true)
    (hCaps : CapsOk F (compLoopCaps pqPrfMkIface (rawMkPrimLift1 (m5Step1 step))) ts)
    (hSm : TagsSmall N0 ts) (hLits : compLitsLeBI pqPrfMkIface rfl 4096 (rawMkPrimLift1 (m5Step1 step)) = true)
    (av : (embedTy arg).denote) (sR : σR.denote) (sSh : shA.denote) (qv : (authCodec S).Q.denote)
    (hF : EnvFitsW w sEnc (.cons av (.cons (t := .prod σR shA) (sR, sSh) (.cons qv .nil))))
    (hAv : AbsVal.Sat pqBaseAbs w (embedTy arg) (RShp.toAbsVal 0 0 N0 _ argS) av)
    (hMstF : ValFitsW w sEnc authM5AtomicTy (getMstE.eval (.cons av (.cons sR (.cons qv .nil)))))
    (hMstS : AbsVal.Sat pqBaseAbs w authM5AtomicTy (RShp.toAbsVal 0 0 N0 _ (prfM5StShpW n0N))
      (getMstE.eval (.cons av (.cons sR (.cons qv .nil)))))
    (hShS : AbsVal.Sat pqBaseAbs w shA (RShp.toAbsVal 0 0 N0 _ (prfIdealShpW n0N)) sSh)
    (hGetF : exprFitsW w sEnc getMstE (.cons av (.cons sR (.cons qv .nil))))
    (hGetW : exprWork (pqAuthEMF w).opX getMstE (.cons av (.cons sR (.cons qv .nil))) = 0)
    (hRetF : ∀ p, exprFitsW w sEnc retE (.cons p (.cons av (.cons sR (.cons qv .nil)))))
    (hRetW : ∀ p, exprWork (pqAuthEMF w).opX retE (.cons p (.cons av (.cons sR (.cons qv .nil)))) = 0)
    (hRetS : ∀ p, AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal 0 0 N0 _ prfRespOnOutW) p.1 →
      AbsVal.Sat pqBaseAbs w authM5AtomicTy (RShp.toAbsVal 0 0 N0 _ (prfM5StShpW nNext)) p.2 →
      let u := retE.eval (.cons p (.cons av (.cons sR (.cons qv .nil))))
      AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal 0 0 N0 _ prfRespOnOutW) u.1 ∧
      AbsVal.Sat pqBaseAbs w σR (RShp.toAbsVal 0 0 N0 _ stWNext) u.2) :
    CompOkAt m.AI.toIface w m.rawAns m.domQ (m.siteD w)
      (shadowArmC (sh := shA) (.bind (m.liftPrim1 (m5Step1 step) (.pair getMstE .v0)) (.ret retE)))
      (.cons av (.cons (sR, sSh) (.cons qv .nil)))
      (fun u => AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal 0 0 N0 _ prfRespOnOutW) u.1 ∧
        AbsVal.Sat pqBaseAbs w (.prod σR shA) (RShp.toAbsVal 0 0 N0 _ (stWNext, prfIdealShpW nNext)) u.2) c0 := by
  let ρ0 : Env [embedTy arg, σR, authQueryAtomicTy] := .cons av (.cons sR (.cons qv .nil))
  have hF0 : EnvFitsW w sEnc ρ0 := ⟨hF.1, hF.2.1.1, hF.2.2⟩
  have hStep := cert_mk_dom2 hCtx (Nat.zero_le _) hE hCaps hSm (compNatLitsOk_of_leBI _ rfl hN _ hLits)
    (.cons (getMstE.eval ρ0, av) .nil) ⟨⟨hMstF, hF.1⟩, trivial⟩ ⟨⟨hMstS, hAv⟩, trivial⟩ (cap := c0) (by clear * -; omega)
  have hArm : CompOkAt m.AI.toIface w m.rawAns m.domQ (m.siteD w)
      (.bind (m.liftPrim1 (m5Step1 step) (.pair getMstE .v0)) (.ret retE)) ρ0
      (fun u => AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal 0 0 N0 _ prfRespOnOutW) u.1 ∧
        AbsVal.Sat pqBaseAbs w σR (RShp.toAbsVal 0 0 N0 _ stWNext) u.2) c0 :=
    compOkAt_mono
      (compOkAt_bind (w1 := c0) (w2 := 0) hF0
        (m.liftPrim1_dom (m5Step1 step) (.pair getMstE .v0) ρ0 hF0 ⟨hGetF, trivial⟩
          (by dsimp only [exprWork]; change exprWork (pqAuthEMF w).opX getMstE _ + 0 = 0; rw [hGetW]) hStep)
        fun p _ hp => compOkAt_ret (cap := 0) (hRetF p)
          (P := fun (u : (Ty.prod (authCodec S).R σR).denote) =>
            AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal 0 0 N0 _ prfRespOnOutW) u.1 ∧
            AbsVal.Sat pqBaseAbs w σR (RShp.toAbsVal 0 0 N0 _ stWNext) u.2)
          (hRetS p hp.1 hp.2) (by rw [m.siteD_opX]; exact (hRetW p).le))
      (fun _ h => h) (by clear * -; omega)
  exact compOkAt_mono (compOkAt_shadowArmC _ av sR sSh (.cons qv .nil) hF hArm)
    (fun u hu => ⟨hu.1.1, ⟨hu.1.2, hu.2.symm ▸ sat_rshp_toNext prf_idealW_toNext hShS⟩⟩) le_rfl

private theorem compQFit_baseArm_short (m : PrfMode) {S : Setup} {w N0 : ℕ} {F : AuthKindFuels}
    (hCtx : RegimeCtx w 0 N0 F) (hN : 4096 ≤ N0) {σR : Ty pqAtomicSig} {arg : PT} (step : BaseStep arg)
    {ts : List FuelTag} {argS : RShp (embedTy arg)}
    (getMstE : Expr pqAtomicOps [embedTy arg, σR, authQueryAtomicTy] authM5AtomicTy)
    (retE : Expr pqAtomicOps [.prod authRespAtomicTy authM5AtomicTy, embedTy arg, σR, authQueryAtomicTy]
      (.prod (authCodec S).R σR))
    (hE : checkShort (evalCompR pqPrfMkIface pqMkHooksShort true ts (.cons (prfM5StShpW n0N, argS) .nil)
      (rawMkPrimLift1 (m5Step1 step))) = true)
    (hCaps : CapsOk F (compLoopCaps pqPrfMkIface (rawMkPrimLift1 (m5Step1 step))) ts)
    (hSm : TagsSmall N0 ts) (hLits : compLitsLeBI pqPrfMkIface rfl 4096 (rawMkPrimLift1 (m5Step1 step)) = true)
    (av : (embedTy arg).denote) (sR : σR.denote) (sSh : shA.denote) (qv : (authCodec S).Q.denote)
    (hFav : ValFitsW w sEnc (embedTy arg) av) (hAv : AbsVal.Sat pqBaseAbs w (embedTy arg) (RShp.toAbsVal 0 0 N0 _ argS) av)
    (hMstF : ValFitsW w sEnc authM5AtomicTy (getMstE.eval (.cons av (.cons sR (.cons qv .nil)))))
    (hMstS : AbsVal.Sat pqBaseAbs w authM5AtomicTy (RShp.toAbsVal 0 0 N0 _ (prfM5StShpW n0N))
      (getMstE.eval (.cons av (.cons sR (.cons qv .nil))))) :
    compQFit m.shortAns m.shortQ
      (shadowArmC (sh := shA) (.bind (m.liftPrim1 (m5Step1 step) (.pair getMstE .v0)) (.ret retE)))
      (.cons av (.cons (sR, sSh) (.cons qv .nil))) :=
  compQFit_shadowArmC_gen _ av sR sSh (.cons qv .nil)
    ⟨m.liftPrim1_short (m5Step1 step) (.pair getMstE .v0) _
      (cert_mk_short1 hCtx (Nat.zero_le _) hE hCaps hSm (compNatLitsOk_of_leBI _ rfl hN _ hLits)
        (.cons (getMstE.eval (.cons av (.cons sR (.cons qv .nil))), av) .nil) ⟨⟨hMstF, hFav⟩, trivial⟩ ⟨⟨hMstS, hAv⟩, trivial⟩),
      fun _ _ => trivial⟩

private theorem gmem_baseArm_hon (m : PrfMode) {S : Setup} {w M N0 : ℕ} {F : AuthKindFuels}
    (hCtx : RegimeCtx w M N0 F) (hN : 4096 ≤ N0) {σR : Ty pqAtomicSig} (stHNext : RShp σR)
    {arg : PT} (step : BaseStep arg) {ts : List FuelTag} {argS : RShp (embedTy arg)}
    (getMstE : Expr pqAtomicOps [embedTy arg, σR, authQueryAtomicTy] authM5AtomicTy)
    (retE : Expr pqAtomicOps [.prod authRespAtomicTy authM5AtomicTy, embedTy arg, σR, authQueryAtomicTy]
      (.prod (authCodec S).R σR))
    (hE : checkHon2 (respBaseOutH S) (prfM5StShpH nNext)
      (evalCompR pqPrfMkIface pqMkHooksHonest true ts (.cons (prfM5StShpH n0N, argS) .nil)
        (rawMkPrimLift1 (m5Step1 step))) = true)
    (hCaps : CapsOk F (compLoopCaps pqPrfMkIface (rawMkPrimLift1 (m5Step1 step))) ts)
    (hSm : TagsSmall N0 ts) (hLits : compLitsLeBI pqPrfMkIface rfl 4096 (rawMkPrimLift1 (m5Step1 step)) = true)
    (av : (embedTy arg).denote) (sR : σR.denote) (sSh : shA.denote) (qv : (authCodec S).Q.denote)
    (hFav : ValFitsW w sEnc (embedTy arg) av) (hAv : AbsVal.Sat pqBaseAbs w (embedTy arg) (RShp.toAbsVal M 0 N0 _ argS) av)
    (hMstF : ValFitsW w sEnc authM5AtomicTy (getMstE.eval (.cons av (.cons sR (.cons qv .nil)))))
    (hMstS : AbsVal.Sat pqBaseAbs w authM5AtomicTy (RShp.toAbsVal M 0 N0 _ (prfM5StShpH n0N))
      (getMstE.eval (.cons av (.cons sR (.cons qv .nil)))))
    (hShS : AbsVal.Sat pqBaseAbs w shA (RShp.toAbsVal M 0 N0 _ (prfIdealShpH n0N)) sSh)
    (hRetS : ∀ r, AbsVal.Sat pqBaseAbs w (authCodec S).R (RShp.toAbsVal M 0 N0 _ (respBaseOutH S)) r.1 →
      AbsVal.Sat pqBaseAbs w authM5AtomicTy (RShp.toAbsVal M 0 N0 _ (prfM5StShpH nNext)) r.2 →
      let u := retE.eval (.cons r (.cons av (.cons sR (.cons qv .nil))))
      AbsVal.Sat pqBaseAbs w (authCodec S).R (RShp.toAbsVal M 0 N0 _ (respBaseOutH S)) u.1 ∧
      AbsVal.Sat pqBaseAbs w σR (RShp.toAbsVal M 0 N0 _ stHNext) u.2) :
    ∀ u, GMem m.AI.toIface m.honAns
        (wireEval (shadowArmC (sh := shA) (.bind (m.liftPrim1 (m5Step1 step) (.pair getMstE .v0)) (.ret retE)))
          (.cons av (.cons (sR, sSh) (.cons qv .nil)))) u →
      AbsVal.Sat pqBaseAbs w (authCodec S).R (RShp.toAbsVal M 0 N0 _ (respBaseOutH S)) u.1 ∧
        AbsVal.Sat pqBaseAbs w (.prod σR shA) (RShp.toAbsVal M 0 N0 _ (stHNext, prfIdealShpH nNext)) u.2 := by
  let ρ0 : Env [embedTy arg, σR, (authCodec S).Q] := .cons av (.cons sR (.cons qv .nil))
  obtain ⟨_, hMk⟩ := cert_mk_hon2 hCtx hE hCaps hSm (compNatLitsOk_of_leBI _ rfl hN _ hLits)
    (.cons (getMstE.eval ρ0, av) .nil) ⟨⟨hMstF, hFav⟩, trivial⟩ ⟨⟨hMstS, hAv⟩, trivial⟩
  intro u hu; rcases u with ⟨u1, u2, u3⟩
  obtain ⟨hp, huSh⟩ := gmem_shadowArmC _ av sR sSh (.cons qv .nil) hu
  obtain ⟨r, hr, hp⟩ := gmem_wireEval_bind hp
  have hpEq := gmem_wireEval_ret hp
  obtain ⟨hr1, hr2⟩ := m.liftPrim1_hon (m5Step1 step) (.pair getMstE .v0) ρ0 (fun _ hz => gmem_of_compOkAt hMk hz) hr
  have hU := hRetS r hr1 hr2
  have hu1 : u1 = (retE.eval (.cons r ρ0)).1 := congrArg Prod.fst hpEq
  have hu2 : u2 = (retE.eval (.cons r ρ0)).2 := congrArg Prod.snd hpEq
  exact ⟨hu1.symm ▸ hU.1, hu2.symm ▸ hU.2,
    huSh.symm ▸ sat_rshp_toNext prf_idealH_toNext hShS⟩

end SharedCombinators

/-! ## §4. Shared Send Combinators (`SendShared`) & Arms 5/7 (`ckSend`, `mkSend`) -/

section SendShared

private abbrev sendAtomMstE {X : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (sE : Expr pqAtomicOps Γ (sendStTy X)) : Expr pqAtomicOps Γ authM5AtomicTy :=
  .snd (.snd (.snd (.snd sE)))

private abbrev sendAtomSetMstE {X : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (sE : Expr pqAtomicOps Γ (sendStTy X)) (mstE : Expr pqAtomicOps Γ authM5AtomicTy) :
    Expr pqAtomicOps Γ (sendStTy X) :=
  .pair (.fst sE) (.pair (.fst (.snd sE))
    (.pair (.fst (.snd (.snd sE))) (.pair (.fst (.snd (.snd (.snd sE)))) mstE)))

private abbrev sendAtomRebuildShadowE {X : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (sE : Expr pqAtomicOps Γ (sendStTy X)) (msE : Expr pqAtomicOps Γ authM5ShadowStTy) :
    Expr pqAtomicOps Γ (sendShadowStTy X) :=
  .pair (sendAtomSetMstE sE (.fst msE)) (.snd msE)

private abbrev syncSendShadowRespC (m : PrfMode) {X : Ty pqAtomicSig} (cap : ℕ)
    {Γ : List (Ty pqAtomicSig)} (rsE : Expr pqAtomicOps Γ (.prod authRespAtomicTy (sendStTy X)))
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy) :
    Comp pqAtomicOps m.AI.toIface Γ (.prod authRespAtomicTy (sendShadowStTy X)) :=
  syncRespGenC m cap (sendAtomMstE (.snd (.fst .v0))) rsE roBothE

private abbrev sendBaseArmC (m : PrfMode) {X : Ty pqAtomicSig} (S : Setup) {arg : PT}
    (step : BaseStep arg) :
    Comp pqAtomicOps m.AI.toIface [embedTy arg, sendShadowStTy X, authQueryAtomicTy]
      (.prod (authCodec S).R (sendShadowStTy X)) :=
  .bind (m.liftPrim1 (m5Step1 step) (.pair (sendAtomMstE (.fst .v1)) .v0))
    (.ret (.pair (.fst .v0) (.pair (sendAtomSetMstE (.fst .v2) (.snd .v0)) (.snd .v2))))

private abbrev sendRoBodyArmC (m : PrfMode) {X inpTy : Ty pqAtomicSig} (S : Setup)
    (body : Comp pqAtomicOps m.AI.toIface [.prod authM5ShadowStTy inpTy]
      (.prod authRespAtomicTy authM5ShadowStTy)) :
    Comp pqAtomicOps m.AI.toIface [inpTy, sendShadowStTy X, authQueryAtomicTy]
      (.prod (authCodec S).R (sendShadowStTy X)) :=
  .bind (.bind (.ret (.pair (.pair (sendAtomMstE (.fst .v1)) (.snd .v1)) .v0))
      (compRename (renHead (Γ := [inpTy, sendShadowStTy X, authQueryAtomicTy])) body))
    (.ret (.pair (.fst .v0) (sendAtomRebuildShadowE (.fst .v2) (.snd .v0))))

private abbrev sendFinishC (m : PrfMode) {X : Ty pqAtomicSig} (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps m.AI.toIface [sendShadowStTy X, .bool] .bool :=
  m.liftPrim1 (finalizeAuthM5ClosedKC true S F.K_on)
    (.pair (sendAtomMstE (.fst .v0)) (.pair .v1 (.fst (.fst .v0))))

private theorem compOkAt_syncSendShadowResp_dom (m : PrfMode) {w N0 : ℕ} {F : AuthKindFuels}
    (hCtx : RegimeCtx w 0 N0 F) (hN : 4096 ≤ N0) {X : Ty pqAtomicSig} {xS : NatB → RShp X}
    {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ)
    (rsE : Expr pqAtomicOps Γ (.prod authRespAtomicTy (sendStTy X)))
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy)
    (hFrs : exprFitsW w sEnc rsE ρ) (hFavl : exprFitsW w sEnc roBothE ρ)
    (hWrs : exprWork (pqAuthEMF w).opX rsE ρ = 0) (hWavl : exprWork (pqAuthEMF w).opX roBothE ρ = 0)
    (hRs : AbsVal.Sat pqBaseAbs w (.prod authRespAtomicTy (sendStTy X))
      (RShp.toAbsVal 0 0 N0 _ (prfRespOnOutW, sendStShp X xS prfM5StShpW nNext)) (rsE.eval ρ))
    (hAvl : AbsVal.Sat pqBaseAbs w roBothAvlTy (RShp.toAbsVal 0 0 N0 roBothAvlTy (roBothAvlShpW n0N)) (roBothE.eval ρ)) :
    CompOkAt m.AI.toIface w m.rawAns m.domQ (m.siteD w) (syncSendShadowRespC m F.K_cap rsE roBothE) ρ
      (fun p => AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal 0 0 N0 _ prfRespOnOutW) p.1 ∧
        AbsVal.Sat pqBaseAbs w (sendShadowStTy X) (RShp.toAbsVal 0 0 N0 _ (sendShadowShp X xS prfM5StShpW nNext)) p.2)
      (1000000 + 25000000 * (2 * bits F.K_cap + 2)) :=
  compOkAt_syncResp_dom m hCtx hN (sendStShp X xS prfM5StShpW nNext) ρ hF (sendAtomMstE (.snd (.fst .v0)))
    rsE roBothE hFrs hFavl hWrs hWavl trivial rfl hRs hRs.2.2.2.2.2 hAvl

private theorem gmem_syncSendShadowResp_hon (m : PrfMode) {w M N0 : ℕ} {F : AuthKindFuels}
    (hCtx : RegimeCtx w M N0 F) (hN : 4096 ≤ N0) {X : Ty pqAtomicSig}
    {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ)
    (rsE : Expr pqAtomicOps Γ (.prod authRespAtomicTy (sendStTy X)))
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy)
    (hFrs : exprFitsW w sEnc rsE ρ) (hFavl : exprFitsW w sEnc roBothE ρ)
    (hMst : AbsVal.Sat pqBaseAbs w authM5AtomicTy (RShp.toAbsVal M 0 N0 _ (prfM5StShpH nNext)) (rsE.eval ρ).2.2.2.2.2)
    (hAvl : AbsVal.Sat pqBaseAbs w roBothAvlTy (RShp.toAbsVal M 0 N0 roBothAvlTy (roBothAvlShpW n0N)) (roBothE.eval ρ))
    {p : (Ty.prod authRespAtomicTy (sendShadowStTy X)).denote}
    (hp : GMem m.AI.toIface m.honAns (wireEval (syncSendShadowRespC m F.K_cap rsE roBothE) ρ) p) :
    p.1 = (rsE.eval ρ).1 ∧ p.2.1 = (rsE.eval ρ).2 ∧
    AbsVal.Sat pqBaseAbs w roBothAvlTy (RShp.toAbsVal M 0 N0 roBothAvlTy (roBothAvlShpW nNext)) p.2.2 :=
  gmem_syncResp_hon m hCtx hN ρ hF (sendAtomMstE (.snd (.fst .v0))) rsE roBothE hFrs hFavl trivial hMst hAvl hp

private theorem compOkAt_sendRoAny_dom (m : PrfMode) {S : Setup} {w N0 : ℕ} {F : AuthKindFuels}
    (hCtx : RegimeCtx w 0 N0 F) (hN : 4096 ≤ N0)
    {X : Ty pqAtomicSig} {xS : NatB → RShp X} (hxNext : RShp.le X (xS n0N) (xS nNext) = true)
    (inpTy : Ty pqAtomicSig) (inpShp : RShp inpTy)
    (body : Comp pqAtomicOps m.AI.toIface [.prod authM5ShadowStTy inpTy]
      (.prod authRespAtomicTy authM5ShadowStTy))
    (bodyMk : Comp pqAtomicOps pqPrfMkIface [.prod authM5ShadowStTy inpTy]
      (.prod authRespAtomicTy authM5ShadowStTy))
    (hToMk : m.toMk body = bodyMk)
    (hEval : checkWp2 respOffOutW (prfM5ShadowStShpW nNext) 600000 0 0 15000000
      (evalCompR pqPrfMkIface pqMkHooksDom true [cK, cK]
        (.cons (prfM5ShadowStShpW n0N, inpShp) .nil) bodyMk) = true)
    (hCaps : CapsOk F (compLoopCaps pqPrfMkIface bodyMk) [cK, cK])
    (hLits : compLitsLeBI pqPrfMkIface rfl 4096 bodyMk = true)
    (inp : inpTy.denote) (sS : (sendStTy X).denote) (sAvl : roBothAvlTy.denote)
    (sSh : shA.denote) (qv : (authCodec S).Q.denote)
    (hF : EnvFitsW w sEnc (.cons inp (.cons (t := sendShadowStHTy X) ((sS, sAvl), sSh) (.cons qv .nil))))
    (hInp : AbsVal.Sat pqBaseAbs w inpTy (RShp.toAbsVal 0 0 N0 _ inpShp) inp)
    (hS : AbsVal.Sat pqBaseAbs w (sendShadowStHTy X)
      (RShp.toAbsVal 0 0 N0 _ (sendShadowShp X xS prfM5StShpW n0N, prfIdealShpW n0N)) ((sS, sAvl), sSh)) :
    let roStep : Comp pqAtomicOps m.AI.toIface [inpTy, sendShadowStTy X, authQueryAtomicTy]
        (.prod authRespAtomicTy authM5ShadowStTy) :=
      .bind (.ret (.pair (.pair (sendAtomMstE (.fst .v1)) (.snd .v1)) .v0))
        (compRename (renHead (Γ := [inpTy, sendShadowStTy X, authQueryAtomicTy])) body)
    CompOkAt m.AI.toIface w m.rawAns m.domQ (m.siteD w)
      (shadowArmC (sh := shA) (.bind roStep (.ret (.pair (.fst .v0) (sendAtomRebuildShadowE (.fst .v2) (.snd .v0))))))
      (.cons inp (.cons ((sS, sAvl), sSh) (.cons qv .nil)))
      (fun u => AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal 0 0 N0 _ respOffOutW) u.1 ∧
        AbsVal.Sat pqBaseAbs w (sendShadowStHTy X)
          (RShp.toAbsVal 0 0 N0 _ (sendShadowShp X xS prfM5StShpW nNext, prfIdealShpW nNext)) u.2)
      (600000 + 16000000 * (2 * bits F.K_cap + 2)) := by
  let roStep : Comp pqAtomicOps m.AI.toIface [inpTy, sendShadowStTy X, authQueryAtomicTy]
      (.prod authRespAtomicTy authM5ShadowStTy) :=
    .bind (.ret (.pair (.pair (sendAtomMstE (.fst .v1)) (.snd .v1)) .v0))
      (compRename (renHead (Γ := [inpTy, sendShadowStTy X, authQueryAtomicTy])) body)
  let ρRo : Env [inpTy, sendShadowStTy X, (authCodec S).Q] := .cons inp (.cons (sS, sAvl) (.cons qv .nil))
  have hFRo : EnvFitsW w sEnc ρRo := ⟨hF.1, hF.2.1.1, hF.2.2⟩
  have hInner : CompOkAt m.AI.toIface w m.rawAns m.domQ (m.siteD w)
      (.bind roStep (.ret (.pair (.fst .v0) (sendAtomRebuildShadowE (.fst .v2) (.snd .v0))))) ρRo
      (fun u => AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal 0 0 N0 _ respOffOutW) u.1 ∧
        AbsVal.Sat pqBaseAbs w (sendShadowStTy X) (RShp.toAbsVal 0 0 N0 _ (sendShadowShp X xS prfM5StShpW nNext)) u.2)
      (600000 + 16000000 * (2 * bits F.K_cap + 2)) :=
    compOkAt_mono
      (compOkAt_bind hFRo
        (compOkAt_roM5Any_dom m hCtx hN inpShp body bodyMk hToMk hEval hCaps hLits ρRo hFRo
          (.pair (sendAtomMstE (.fst .v1)) (.snd .v1)) .v0 ⟨trivial, trivial⟩ trivial rfl rfl
          ⟨hS.1.1.2.2.2.2, hS.1.2⟩ hInp)
        fun p _ hp => compOkAt_ret (cap := 0) ⟨trivial, ⟨⟨trivial, trivial, trivial, trivial, trivial⟩, trivial⟩⟩
          ⟨hp.1, ⟨⟨trivial, sat_rshp_toNext (M := 0) nat_toNext hS.1.1.2.1,
            sat_rshp_toNext (M := 0) nat_toNext hS.1.1.2.2.1,
            sat_rshp_toNext (M := 0) hxNext hS.1.1.2.2.2.1, hp.2.1⟩, hp.2.2⟩⟩ (by rfl))
      (fun _ h => h) (by clear * -; omega)
  exact compOkAt_mono
    (compOkAt_shadowArmC (.bind roStep (.ret (.pair (.fst .v0) (sendAtomRebuildShadowE (.fst .v2) (.snd .v0)))))
      inp (sS, sAvl) sSh (.cons qv .nil) hF hInner)
    (fun v hv => ⟨hv.1.1, ⟨hv.1.2, hv.2.symm ▸ sat_rshp_toNext prf_idealW_toNext hS.2⟩⟩) le_rfl

private theorem gmem_sendRoAny_hon (m : PrfMode) {S : Setup} {w M N0 : ℕ} {F : AuthKindFuels}
    (hCtx : RegimeCtx w M N0 F) (hN : 4096 ≤ N0)
    {X : Ty pqAtomicSig} {xS : NatB → RShp X} (hxNext : RShp.le X (xS n0N) (xS nNext) = true)
    (inpTy : Ty pqAtomicSig) (inpShp : RShp inpTy)
    (body : Comp pqAtomicOps m.AI.toIface [.prod authM5ShadowStTy inpTy]
      (.prod authRespAtomicTy authM5ShadowStTy))
    (bodyMk : Comp pqAtomicOps pqPrfMkIface [.prod authM5ShadowStTy inpTy]
      (.prod authRespAtomicTy authM5ShadowStTy))
    (hToMk : m.toMk body = bodyMk)
    (hEval : checkHon2 (respBaseOutH S) (prfM5ShadowStShpH nNext)
      (evalCompR pqPrfMkIface pqMkHooksHonest true [cK, cK]
        (.cons (prfM5ShadowStShpH n0N, inpShp) .nil) bodyMk) = true)
    (hCaps : CapsOk F (compLoopCaps pqPrfMkIface bodyMk) [cK, cK])
    (hLits : compLitsLeBI pqPrfMkIface rfl 4096 bodyMk = true)
    (inp : inpTy.denote) (sS : (sendStTy X).denote) (sAvl : roBothAvlTy.denote)
    (sSh : shA.denote) (qv : (authCodec S).Q.denote)
    (hF : EnvFitsW w sEnc (.cons inp (.cons (t := sendShadowStHTy X) ((sS, sAvl), sSh) (.cons qv .nil))))
    (hInp : AbsVal.Sat pqBaseAbs w inpTy (RShp.toAbsVal M 0 N0 _ inpShp) inp)
    (hS : AbsVal.Sat pqBaseAbs w (sendShadowStHTy X)
      (RShp.toAbsVal M 0 N0 _ (sendShadowShp X xS prfM5StShpH n0N, prfIdealShpH n0N)) ((sS, sAvl), sSh))
    {v : (Ty.prod (authCodec S).R (sendShadowStHTy X)).denote}
    (hv : GMem m.AI.toIface m.honAns (wireEval
      (shadowArmC (sh := shA) (.bind
        (.bind (.ret (.pair (.pair (sendAtomMstE (.fst .v1)) (.snd .v1)) .v0))
          (compRename (renHead (Γ := [inpTy, sendShadowStTy X, authQueryAtomicTy])) body))
        (.ret (.pair (.fst .v0) (sendAtomRebuildShadowE (.fst .v2) (.snd .v0))))))
      (.cons inp (.cons ((sS, sAvl), sSh) (.cons qv .nil)))) v) :
    AbsVal.Sat pqBaseAbs w (authCodec S).R (RShp.toAbsVal M 0 N0 _ (respBaseOutH S)) v.1 ∧
    AbsVal.Sat pqBaseAbs w (sendShadowStHTy X)
      (RShp.toAbsVal M 0 N0 _ (sendShadowShp X xS prfM5StShpH nNext, prfIdealShpH nNext)) v.2 := by
  let roStep : Comp pqAtomicOps m.AI.toIface [inpTy, sendShadowStTy X, authQueryAtomicTy]
      (.prod authRespAtomicTy authM5ShadowStTy) :=
    .bind (.ret (.pair (.pair (sendAtomMstE (.fst .v1)) (.snd .v1)) .v0))
      (compRename (renHead (Γ := [inpTy, sendShadowStTy X, authQueryAtomicTy])) body)
  obtain ⟨hp, hvSh⟩ := gmem_shadowArmC
    (.bind roStep (.ret (.pair (.fst .v0) (sendAtomRebuildShadowE (.fst .v2) (.snd .v0)))))
    inp (sS, sAvl) sSh (.cons qv .nil) hv
  obtain ⟨q, hq', hp⟩ := gmem_wireEval_bind hp
  have hpEq := gmem_wireEval_ret hp
  let ρRo : Env [inpTy, sendShadowStTy X, (authCodec S).Q] := .cons inp (.cons (sS, sAvl) (.cons qv .nil))
  have hRo := gmem_roM5Any_hon m (S := S) hCtx hN inpShp body bodyMk hToMk hEval hCaps hLits
    ρRo ⟨hF.1, hF.2.1.1, hF.2.2⟩ (.pair (sendAtomMstE (.fst .v1)) (.snd .v1)) .v0
    ⟨trivial, trivial⟩ trivial ⟨hS.1.1.2.2.2.2, hS.1.2⟩ hInp hq'
  have hv1 : v.1 = q.1 := congrArg Prod.fst hpEq
  have hv21 : v.2.1 = ((sS.1, sS.2.1, sS.2.2.1, sS.2.2.2.1, q.2.1), q.2.2) := congrArg Prod.snd hpEq
  exact ⟨hv1.symm ▸ hRo.1, ⟨hv21.symm ▸ ⟨⟨trivial, sat_rshp_toNext (M := M) nat_toNext hS.1.1.2.1,
    sat_rshp_toNext (M := M) nat_toNext hS.1.1.2.2.1,
    sat_rshp_toNext (M := M) hxNext hS.1.1.2.2.2.1, hRo.2.1⟩, hRo.2.2⟩,
    hvSh.symm ▸ sat_rshp_toNext prf_idealH_toNext hS.2⟩⟩

private theorem prfInitWrap_send {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {w M N0 c1 : ℕ} {F : AuthKindFuels} (hCtx : RegimeCtx w M N0 F) (hM : M ≤ 116508) (hN : 4096 ≤ N0)
    {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {W : SiteD pqAtomicOps I}
    (hWopX : W.f = (pqAuthEMF w).opX)
    {inTy σ : Ty pqAtomicSig} (stS : RShp σ) (shS : RShp shA)
    (legInit : Comp pqAtomicOps I [inTy] (.prod .unit σ)) (x : inTy.denote) (hFx : ValFitsW w sEnc inTy x)
    (hLeg : CompOkAt I w A Q W legInit (.cons x .nil)
      (fun p => AbsVal.Sat pqBaseAbs w σ (RShp.toAbsVal M 0 N0 σ stS) p.2) c1) :
    CompOkAt I w A Q W
      (shadowInitC (.bind legInit (.ret (.pair (.fst .v0) (.pair (.snd .v0) emptyRoBothAvlE))))
        (.nil : Expr pqAtomicOps [.prod .unit (.prod σ roBothAvlTy), inTy] shA))
      (.cons x .nil)
      (fun p => AbsVal.Sat pqBaseAbs w (.prod (.prod σ roBothAvlTy) shA)
        (RShp.toAbsVal M 0 N0 _ ((stS, roBothAvlShpW n0N), shS)) p.2) (c1 + 700000) := by
  have hInit1 : CompOkAt I w A Q W
      (.bind legInit (.ret (.pair (.fst .v0) (.pair (.snd .v0) emptyRoBothAvlE)))) (.cons x .nil)
      (fun p => AbsVal.Sat pqBaseAbs w (.prod σ roBothAvlTy)
        (RShp.toAbsVal M 0 N0 _ (stS, roBothAvlShpW n0N)) p.2) (c1 + 700000) := by
    refine compOkAt_bind ⟨hFx, trivial⟩ hLeg fun p _ hp => ?_
    have hEmp := emptyRoBothAvl_ok hCtx hM hN (.cons p (.cons x .nil))
    exact compOkAt_ret (cap := 700000) ⟨trivial, trivial, hEmp.1⟩ ⟨hp, hEmp.2.1⟩
      (by dsimp only [exprWork, Expr.v0]; rw [hWopX]; simpa only [Nat.zero_add] using hEmp.2.2)
  exact compOkAt_mono
    (compOkAt_shadowInitC _ (.nil : Expr pqAtomicOps [.prod .unit (.prod σ roBothAvlTy), inTy] shA)
      (.cons x .nil) ⟨hFx, trivial⟩ hInit1 (fun _ _ => trivial) (fun _ => rfl))
    (fun _ ⟨hp1, hp2⟩ => ⟨hp1, by rw [hp2]; exact ⟨Nat.zero_le _, fun _ h => by cases h⟩⟩) le_rfl

private theorem prfInitWrap_slot {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {w M N0 c1 : ℕ} {F : AuthKindFuels} (hCtx : RegimeCtx w M N0 F) (hM : M ≤ 116508) (hN : 4096 ≤ N0)
    {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {W : SiteD pqAtomicOps I}
    (hWopX : W.f = (pqAuthEMF w).opX)
    {inTy : Ty pqAtomicSig} (mS : RShp authM5AtomicTy) (metaS : RShp m5SlotMetaAtomTy) (shS : RShp shA)
    (legInit : Comp pqAtomicOps I [inTy] (.prod authM5AtomicTy m5SlotMetaAtomTy))
    (x : inTy.denote) (hFx : ValFitsW w sEnc inTy x)
    (hLeg : CompOkAt I w A Q W legInit (.cons x .nil)
      (fun p => AbsVal.Sat pqBaseAbs w (.prod authM5AtomicTy m5SlotMetaAtomTy)
        (RShp.toAbsVal M 0 N0 _ (mS, metaS)) p) c1) :
    CompOkAt I w A Q W
      (shadowInitC (.bind legInit (.ret (.pair .unit (.pair (.pair (.fst .v0) emptyRoBothAvlE) (.snd .v0)))))
        (.nil : Expr pqAtomicOps [.prod .unit m5SlotShadowStTy, inTy] shA))
      (.cons x .nil)
      (fun p => AbsVal.Sat pqBaseAbs w m5SlotShadowStHTy
        (RShp.toAbsVal M 0 N0 _ (((mS, roBothAvlShpW n0N), metaS), shS)) p.2) (c1 + 700000) := by
  have hInit1 : CompOkAt I w A Q W
      (.bind legInit (.ret (.pair .unit (.pair (.pair (.fst .v0) emptyRoBothAvlE) (.snd .v0)))))
      (.cons x .nil)
      (fun p => AbsVal.Sat pqBaseAbs w m5SlotShadowStTy
        (RShp.toAbsVal M 0 N0 _ ((mS, roBothAvlShpW n0N), metaS)) p.2) (c1 + 700000) := by
    refine compOkAt_bind ⟨hFx, trivial⟩ hLeg fun p _ hp => ?_
    have hEmp := emptyRoBothAvl_ok hCtx hM hN (.cons p (.cons x .nil))
    exact compOkAt_ret (cap := 700000) ⟨trivial, ⟨⟨trivial, hEmp.1⟩, trivial⟩⟩ ⟨⟨hp.1, hEmp.2.1⟩, hp.2⟩
      (by dsimp only [exprWork, Expr.v0]; rw [hWopX]; simpa only [Nat.zero_add, Nat.add_zero] using hEmp.2.2)
  exact compOkAt_mono
    (compOkAt_shadowInitC _ (.nil : Expr pqAtomicOps [.prod .unit m5SlotShadowStTy, inTy] shA)
      (.cons x .nil) ⟨hFx, trivial⟩ hInit1 (fun _ _ => trivial) (fun _ => rfl))
    (fun _ ⟨hp1, hp2⟩ => ⟨hp1, by rw [hp2]; exact ⟨Nat.zero_le _, fun _ h => by cases h⟩⟩) le_rfl

private theorem sendShadowBind_dom (m : PrfMode) {S : Setup} {w N0 cPre cOut : ℕ} {F : AuthKindFuels}
    (hCtx : RegimeCtx w 0 N0 F) (hN : 4096 ≤ N0)
    {X qTy : Ty pqAtomicSig} {xS : NatB → RShp X}
    {pre : Comp pqAtomicOps m.AI.toIface [qTy, sendShadowStTy X, shA, (authCodec S).Q]
      (.prod (.prod authRespAtomicTy (sendStTy X)) shA)}
    {sync : Comp pqAtomicOps m.AI.toIface [.prod authRespAtomicTy (sendStTy X), qTy, sendShadowStTy X, (authCodec S).Q]
      (.prod authRespAtomicTy (sendShadowStTy X))}
    (hSync : sync = syncSendShadowRespC m F.K_cap .v0 (.snd .v2))
    (xv : qTy.denote) (sS : (sendStTy X).denote) (sAvl : roBothAvlTy.denote) (sSh : shA.denote)
    (qv : (authCodec S).Q.denote)
    (hFxv : ValFitsW w sEnc qTy xv) (hFs : ValFitsW w sEnc (sendShadowStHTy X) ((sS, sAvl), sSh))
    (hFq : ValFitsW w sEnc (authCodec S).Q qv)
    (hAvl : AbsVal.Sat pqBaseAbs w roBothAvlTy (RShp.toAbsVal 0 0 N0 _ (roBothAvlShpW n0N)) sAvl)
    (hPre : CompOkAt m.AI.toIface w m.rawAns m.domQ (m.siteD w) pre
      (.cons xv (.cons (sS, sAvl) (.cons sSh (.cons qv .nil))))
      (fun p => AbsVal.Sat pqBaseAbs w (.prod authRespAtomicTy (sendStTy X))
          (RShp.toAbsVal 0 0 N0 _ (prfRespOnOutW, sendStShp X xS prfM5StShpW nNext)) p.1 ∧
        AbsVal.Sat pqBaseAbs w shA (RShp.toAbsVal 0 0 N0 _ (prfIdealShpW nNext)) p.2) cPre)
    (hCap : cPre + (1000000 + 25000000 * (2 * bits F.K_cap + 2)) ≤ cOut) :
    CompOkAt m.AI.toIface w m.rawAns m.domQ (m.siteD w) (shadowBindC pre sync)
      (.cons xv (.cons ((sS, sAvl), sSh) (.cons qv .nil)))
      (fun v => AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal 0 0 N0 _ prfRespOnOutW) v.1 ∧
        AbsVal.Sat pqBaseAbs w (sendShadowStHTy X)
          (RShp.toAbsVal 0 0 N0 _ (sendShadowShp X xS prfM5StShpW nNext, prfIdealShpW nNext)) v.2) cOut :=
  compOkAt_mono (compOkAt_shadowBindC pre sync xv (sS, sAvl) sSh (.cons qv .nil)
    (P1 := fun tv sh' => AbsVal.Sat pqBaseAbs w (.prod authRespAtomicTy (sendStTy X))
        (RShp.toAbsVal 0 0 N0 _ (prfRespOnOutW, sendStShp X xS prfM5StShpW nNext)) tv ∧
      AbsVal.Sat pqBaseAbs w shA (RShp.toAbsVal 0 0 N0 _ (prfIdealShpW nNext)) sh')
    (P2 := fun r1 s1 sh1 => AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal 0 0 N0 _ prfRespOnOutW) r1 ∧
      AbsVal.Sat pqBaseAbs w (sendShadowStTy X) (RShp.toAbsVal 0 0 N0 _ (sendShadowShp X xS prfM5StShpW nNext)) s1 ∧
      AbsVal.Sat pqBaseAbs w shA (RShp.toAbsVal 0 0 N0 _ (prfIdealShpW nNext)) sh1)
    (w1 := cPre) (w2 := 1000000 + 25000000 * (2 * bits F.K_cap + 2)) ⟨hFxv, hFs, hFq, trivial⟩ hPre
    fun tv _ hftv _ htv => by
      rw [hSync]
      exact compOkAt_mono
        (compOkAt_syncSendShadowResp_dom m hCtx hN (xS := xS)
          (.cons tv (.cons xv (.cons (t := sendShadowStTy X) (sS, sAvl) (.cons qv .nil))))
          ⟨hftv, hFxv, hFs.1, hFq, trivial⟩ .v0 (.snd .v2) trivial trivial rfl rfl htv.1 hAvl)
        (fun p hp => ⟨hp.1, hp.2, htv.2⟩) le_rfl)
    (fun _ h => h) hCap

private theorem sendLegSend_hon (m : PrfMode) {S : Setup} {b : QueryBudget} {w n c : ℕ}
    (hs : UnboundedAuthSide S b w n) (hsum : c < b.q_total)
    {F : AuthKindFuels} (hFeq : F = AuthKindFuels.ofBudget S b)
    {X : Ty pqAtomicSig} {xS : NatB → RShp X} (hxNext : RShp.le X (xS n0N) (xS nNext) = true)
    (hShift : RShp.leShift 1560 (sendShadowStHTy X)
      (sendShadowShp X xS prfM5StShpH nNext, prfIdealShpH nNext)
      (sendShadowShp X xS prfM5StShpH n0N, prfIdealShpH n0N) = true)
    (hCapOut : RShp.capsOk (.prod (.prod authRespAtomicTy (sendStTy X)) shA)
      ((prfRespSendOutH S, sendStShp X xS prfM5StShpH nNext), prfIdealShpH nNext) = true)
    (cLeg : Comp pqAtomicOps m.AI.toIface [.prod (.prod (sendStTy X) authSendQAtomicTy) shA]
      (.prod (.prod authRespAtomicTy (sendStTy X)) shA))
    (hEval : checkHon1 ((prfRespSendOutH S, sendStShp X xS prfM5StShpH nNext), prfIdealShpH nNext)
      (evalCompR m.AI.toIface m.hooksHon true tsSend
        (.cons ((sendStShp X xS prfM5StShpH n0N, sendShH), prfIdealShpH n0N) .nil) cLeg) = true)
    (hCaps : CapsBox m.AI.toIface F cLeg tsSend)
    (hLits : compLitsLeBI m.AI.toIface rfl 4096 cLeg = true)
    (t : AuthQuery S) (xv : authSendQAtomicTy.denote) (sS : (sendStTy X).denote)
    (sAvl : roBothAvlTy.denote) (sSh : shA.denote)
    (hS : AbsVal.Sat pqBaseAbs w (sendShadowStHTy X)
      (RShp.toAbsVal (n / 18) 0 (prfN0 b c) _ (sendShadowShp X xS prfM5StShpH n0N, prfIdealShpH n0N)) ((sS, sAvl), sSh))
    (hFs : ValFitsW w sEnc (sendShadowStHTy X) ((sS, sAvl), sSh))
    (hFq : ValFitsW w sEnc (authCodec S).Q ((authCodec S).qenc t))
    (hFxv : ValFitsW w sEnc authSendQAtomicTy xv)
    (hxvH : xv.2.2.2.1.length = xv.2.2.2.2.length →
      AbsVal.Sat pqBaseAbs w authSendQAtomicTy (RShp.toAbsVal (n / 18) 0 (prfN0 b c) _ sendShH) xv)
    (hNeLen : xv.2.2.2.1.length ≠ xv.2.2.2.2.length →
      ∀ tv, GMem m.AI.toIface m.honAns (wireEval cLeg (.cons ((sS, xv), sSh) .nil)) tv →
        tv = ((.inl (), (sS.1, sS.2.1, sS.2.2.1 + 1, sS.2.2.2.1, sS.2.2.2.2)), sSh))
    {tv : (Ty.prod (Ty.prod authRespAtomicTy (sendStTy X)) shA).denote}
    {v : (Ty.prod (authCodec S).R (sendShadowStHTy X)).denote}
    (htv' : GMem m.AI.toIface m.honAns (wireEval cLeg (.cons ((sS, xv), sSh) .nil)) tv)
    (hp : GMem m.AI.toIface m.honAns (wireEval (syncSendShadowRespC m F.K_cap .v0 (.snd .v2))
      (.cons tv.1 (.cons xv (.cons (t := sendShadowStTy X) (sS, sAvl) (.cons ((authCodec S).qenc t) .nil))))) (v.1, v.2.1))
    (hvSh : v.2.2 = tv.2) :
    (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ n ∧
    ∃ N1, AbsVal.Sat pqBaseAbs w (sendShadowStHTy X)
      (RShp.toAbsVal (n / 18) 0 N1 _ (sendShadowShp X xS prfM5StShpH n0N, prfIdealShpH n0N)) v.2 := by
  subst hFeq
  let F := AuthKindFuels.ofBudget S b; let N0 := prfN0 b c
  have hCtx : RegimeCtx w (n / 18) N0 F := prf_ctx hs (prf_n_div18_le hs).2 (by clear * - hsum; omega)
  have hN : 4096 ≤ N0 := (by decide : 4096 ≤ 2 ^ 32).trans (prfN0_ge32 b c)
  have hStepN : N0 + 1560 ≤ prfN0 b (c + 1) := prfN0_step b c
  by_cases hm : xv.2.2.2.1.length = xv.2.2.2.2.length
  · obtain ⟨_, hLeg⟩ := m.honCert1 hCtx hEval hCaps.get (tagsSmall_prf (by clear * - hN; omega) true).2.1
      (compNatLitsOk_of_leBI _ rfl hN _ hLits) (.cons ((sS, xv), sSh) .nil)
      ⟨⟨⟨hFs.1.1, hFxv⟩, hFs.2⟩, trivial⟩ ⟨⟨⟨hS.1.1, hxvH hm⟩, hS.2⟩, trivial⟩
    have htvS := gmem_of_compOkAt hLeg htv'
    have hFtv1 : ValFitsW w sEnc (.prod authRespAtomicTy (sendStTy X)) tv.1 :=
      (valFitsW_of_sat_rshp hCtx hCapOut htvS).1
    obtain ⟨hv1, hv21, hSync⟩ := gmem_syncSendShadowResp_hon m hCtx hN
      (.cons tv.1 (.cons xv (.cons (t := sendShadowStTy X) (sS, sAvl) (.cons ((authCodec S).qenc t) .nil))))
      ⟨hFtv1, hFxv, hFs.1, hFq, trivial⟩ .v0 (.snd .v2) trivial trivial htvS.1.2.2.2.2.2 hS.1.2 hp
    have hv1' : v.1 = tv.1.1 := hv1
    have hv21' : v.2.1.1 = tv.1.2 := hv21
    exact ⟨hv1'.symm ▸ encode_rdec_le_of_prfRespSendOutH hs.2.1 t htvS.1.1,
      ⟨prfN0 b (c + 1), sat_rshp_step hShift hStepN ⟨⟨hv21'.symm ▸ htvS.1.2, hSync⟩, hvSh.symm ▸ htvS.2⟩⟩⟩
  · have htvEq := hNeLen hm tv htv'
    rw [htvEq] at hp hvSh
    let sNext : (sendStTy X).denote := (sS.1, sS.2.1, sS.2.2.1 + 1, sS.2.2.2.1, sS.2.2.2.2)
    let sc : ℕ := sS.2.2.1
    have hScLe : sc ≤ prfN0 b c := Nat.le_trans hS.1.1.2.2.1
      (Nat.le_of_eq (by change 0 + 0 * 0 + 1 * prfN0 b c = prfN0 b c; rw [Nat.zero_mul, Nat.zero_add, Nat.one_mul]))
    have hStNext : AbsVal.Sat pqBaseAbs w (sendStTy X) (RShp.toAbsVal (n / 18) 0 N0 _ (sendStShp X xS prfM5StShpH nNext))
        sNext :=
      ⟨trivial, sat_rshp_toNext (M := n / 18) nat_toNext hS.1.1.2.1,
       show sc + 1 ≤ 1560 + 0 * 0 + 1 * prfN0 b c by clear * - hScLe; omega,
       sat_rshp_toNext (M := n / 18) hxNext hS.1.1.2.2.2.1, sat_rshp_toNext prfM5StH_toNext hS.1.1.2.2.2.2⟩
    have hScFit : Fits w (sc + 1) := by
      have hg : 2 ^ 34 + 100000 * prfN0 b c < 2 ^ w := hCtx.hGlob
      unfold Fits; clear * - hScLe hg; omega
    have hFtv1 : ValFitsW w sEnc (.prod authRespAtomicTy (sendStTy X)) (.inl (), sNext) :=
      ⟨trivial, hFs.1.1.1, hFs.1.1.2.1, hScFit, hFs.1.1.2.2.2.1, hFs.1.1.2.2.2.2⟩
    let ρ1 : Env [.prod authRespAtomicTy (sendStTy X), authSendQAtomicTy, sendShadowStTy X, (authCodec S).Q] :=
      .cons (.inl (), sNext) (.cons xv (.cons (sS, sAvl) (.cons ((authCodec S).qenc t) .nil)))
    obtain ⟨hv1, hv21, hSync⟩ := gmem_syncSendShadowResp_hon m hCtx hN ρ1
      ⟨hFtv1, hFxv, hFs.1, hFq, trivial⟩ .v0 (.snd .v2) trivial trivial hStNext.2.2.2.2 hS.1.2 hp
    have hv1' : v.1 = .inl () := hv1
    have hv21' : v.2.1.1 = sNext := hv21
    exact ⟨hv1'.symm ▸ aNone_rdec_le hs.2.1 t,
      ⟨prfN0 b (c + 1), sat_rshp_step hShift hStepN
        ⟨⟨hv21'.symm ▸ hStNext, hSync⟩, hvSh.symm ▸ sat_rshp_toNext prf_idealH_toNext hS.2⟩⟩⟩

private theorem sendFinish_raw (m : PrfMode) {S : Setup} {b : QueryBudget} {w n c : ℕ}
    (hs : UnboundedAuthSide S b w n) (hc : c ≤ b.q_total)
    {X : Ty pqAtomicSig} {xS : NatB → RShp X}
    (sS : (sendStTy X).denote) (sAvl : roBothAvlTy.denote) (sSh : shA.denote) (bv : Bool)
    (hFs : ValFitsW w sEnc (sendShadowStHTy X) ((sS, sAvl), sSh))
    (hS : AbsVal.Sat pqBaseAbs w (sendShadowStHTy X)
      (RShp.toAbsVal 0 0 (prfN0 b c) _ (sendShadowShp X xS prfM5StShpW n0N, prfIdealShpW n0N)) ((sS, sAvl), sSh)) :
    let F := AuthKindFuels.ofBudget S b
    let m0 := authKindCounts b 0
    CompOkAt m.AI.toIface w m.rawAns m.domQ (m.siteD w) (shadowFstC (sh := shA) (sendFinishC m S F))
      (.cons ((sS, sAvl), sSh) (.cons bv .nil)) (fun _ => True) (1000000000 + 500000000 * (m0 * (m0 + 1))) ∧
    compQFit m.shortAns m.shortQ (shadowFstC (sh := shA) (sendFinishC m S F))
      (.cons ((sS, sAvl), sSh) (.cons bv .nil)) := by
  let F := AuthKindFuels.ofBudget S b; let N0 := prfN0 b c
  have hCtx : RegimeCtx w 0 N0 F := prf_ctx hs (Nat.zero_le _) (by clear * - hc; omega)
  have hN : 4096 ≤ N0 := (by decide : 4096 ≤ 2 ^ 32).trans (prfN0_ge32 b c)
  have hFinRaw := cert_mk_fin hCtx (Nat.zero_le _) (eval_finTrue_dom S F.K_on) (capsOk_finTrue S F)
    (tagsSmall_prf (by clear * - hN; omega) true).1 (compNatLitsOk_of_leBI _ rfl hN _ (lits_finTrue S F.K_on))
    (.cons (sS.2.2.2.2, bv, sS.1) .nil) ⟨⟨hFs.1.1.2.2.2.2, trivial, trivial⟩, trivial⟩
    ⟨⟨hS.1.1.2.2.2.2, trivial, trivial⟩, trivial⟩ (prf_fin_work_le S b)
  have hFinIn := m.liftPrim1_dom (finalizeAuthM5ClosedKC true S F.K_on)
    (.pair (sendAtomMstE (.fst .v0)) (.pair .v1 (.fst (.fst .v0))))
    (.cons (sS, sAvl) (.cons bv .nil)) ⟨hFs.1, trivial, trivial⟩ ⟨trivial, trivial, trivial⟩ rfl hFinRaw
  have hSh := compOkAt_shadowFstC (sendFinishC m S F) (sS, sAvl) sSh (.cons bv .nil) ⟨hFs, trivial, trivial⟩ hFinIn
  have hShortQ := cert_mk_short1 hCtx (Nat.zero_le _) (eval_finTrue_short S F.K_on) (capsOk_finTrue S F)
    (tagsSmall_prf (by clear * - hN; omega) true).1 (compNatLitsOk_of_leBI _ rfl hN _ (lits_finTrue S F.K_on))
    (.cons (sS.2.2.2.2, bv, sS.1) .nil) ⟨⟨hFs.1.1.2.2.2.2, trivial, trivial⟩, trivial⟩
    ⟨⟨hS.1.1.2.2.2.2, trivial, trivial⟩, trivial⟩
  exact ⟨hSh, compQFit_shadowFstC (sendFinishC m S F) (sS, sAvl) sSh (.cons (t := .bool) bv .nil)
    (m.liftPrim1_short (finalizeAuthM5ClosedKC true S F.K_on)
      (.pair (sendAtomMstE (.fst .v0)) (.pair .v1 (.fst (.fst .v0)))) (.cons (sS, sAvl) (.cons bv .nil)) hShortQ)⟩

private abbrev sendDispatchC (m : PrfMode) {X : Ty pqAtomicSig} (S : Setup) (F : AuthKindFuels)
    (aSend : Bool → Comp pqAtomicOps m.AI.toIface [authSendQAtomicTy, sendShadowStHTy X, (authCodec S).Q]
      (.prod (authCodec S).R (sendShadowStHTy X)))
    (aRecv : Bool → Comp pqAtomicOps m.AI.toIface [authRecvQAtomicTy, sendShadowStHTy X, (authCodec S).Q]
      (.prod (authCodec S).R (sendShadowStHTy X))) :
    Comp pqAtomicOps m.AI.toIface [sendShadowStHTy X, (authCodec S).Q]
      (.prod (authCodec S).R (sendShadowStHTy X)) :=
  prfDispatchC m S F true (sendBaseArmC m (X := X) S) aSend aRecv
    (shadowArmC (sh := shA) (sendRoBodyArmC m (X := X) S (roM5BodyC m.AI F.K_cap)))
    (shadowArmC (sh := shA) (sendRoBodyArmC m (X := X) S (roRootM5BodyC m.AI F.K_cap)))

private structure SendArmCfg where
  X : Ty pqAtomicSig
  xS : NatB → RShp X
  hxNext : RShp.le X (xS n0N) (xS nNext) = true
  hShWNext : RShp.le (sendShadowStTy X) (sendShadowShp X xS prfM5StShpW n0N) (sendShadowShp X xS prfM5StShpW nNext) = true
  hShHNext : RShp.le (sendShadowStTy X) (sendShadowShp X xS prfM5StShpH n0N) (sendShadowShp X xS prfM5StShpH nNext) = true
  hStWLe : RShp.leShift 1560 (sendShadowStHTy X)
    (sendShadowShp X xS prfM5StShpW nNext, prfIdealShpW nNext) (sendShadowShp X xS prfM5StShpW n0N, prfIdealShpW n0N) = true
  hStWNoM : RShp.noM (sendShadowStHTy X) (sendShadowShp X xS prfM5StShpW n0N, prfIdealShpW n0N) = true
  hStWCaps : RShp.capsOk (sendShadowStHTy X) (sendShadowShp X xS prfM5StShpW n0N, prfIdealShpW n0N) = true
  hStHLe : RShp.leShift 1560 (sendShadowStHTy X)
    (sendShadowShp X xS prfM5StShpH nNext, prfIdealShpH nNext) (sendShadowShp X xS prfM5StShpH n0N, prfIdealShpH n0N) = true
  hStHCaps : RShp.capsOk (sendShadowStHTy X) (sendShadowShp X xS prfM5StShpH n0N, prfIdealShpH n0N) = true
  hNatLe : rshpNatLeB (sendShadowStHTy X)
    (sendShadowShp X xS prfM5StShpW n0N, prfIdealShpW n0N) (sendShadowShp X xS prfM5StShpH n0N, prfIdealShpH n0N) = true

private abbrev SendArmCfg.stHW (cfg : SendArmCfg) (nL : NatB) : RShp (sendShadowStHTy cfg.X) :=
  (sendShadowShp cfg.X cfg.xS prfM5StShpW nL, prfIdealShpW nL)

private abbrev SendArmCfg.stHH (cfg : SendArmCfg) (nL : NatB) : RShp (sendShadowStHTy cfg.X) :=
  (sendShadowShp cfg.X cfg.xS prfM5StShpH nL, prfIdealShpH nL)

private abbrev sendStPT (XPT : PT) : PT :=
  .prod .bool (.prod .nat (.prod .nat (.prod XPT authM5StateTy)))

private theorem sendLeg_dom (m : PrfMode) {S : Setup} {w N0 : ℕ} {F : AuthKindFuels}
    (hCtx : RegimeCtx w 0 N0 F) (hN : 4096 ≤ N0)
    (XPT : PT) (xS : NatB → RShp (embedTy XPT)) {argPT : PT}
    {J : Iface pqSig m.T} (tl : TagLift J m.AI)
    {ts : List FuelTag} {c0 cOn cRo capOut : ℕ}
    (argS : RShp (embedTy argPT))
    (cLeg : Comp pqxdhOps J [.prod (.prod (sendStPT XPT) argPT) idealShadowTy]
      (.prod (.prod authRespTy (sendStPT XPT)) idealShadowTy))
    (hEval : checkWp1 ((prfRespOnOutW, sendStShp (embedTy XPT) xS prfM5StShpW nNext), prfIdealShpW nNext)
      c0 cOn cRo 0 (evalCompR m.AI.toIface m.hooksDom true ts
        (env1 ((sendStShp (embedTy XPT) xS prfM5StShpW n0N, argS), prfIdealShpW n0N)) (mapComp tl cLeg)) = true)
    (hCaps : CapsOk F (compLoopCaps m.AI.toIface (mapComp tl cLeg)) ts)
    (hSm : TagsSmall N0 ts) (hLits : compLitsLeBI m.AI.toIface rfl 4096 (mapComp tl cLeg) = true)
    (syncC : Comp pqAtomicOps m.AI.toIface
      [.prod authRespAtomicTy (sendStTy (embedTy XPT)), embedTy argPT, sendShadowStTy (embedTy XPT), authQueryAtomicTy]
      (.prod authRespAtomicTy (sendShadowStTy (embedTy XPT))))
    (hSyncEq : syncC = syncSendShadowRespC m F.K_cap .v0 (.snd .v2))
    (xv : (embedTy argPT).denote) (s : (sendShadowStHTy (embedTy XPT)).denote) (qv : (authCodec S).Q.denote)
    (hFxv : ValFitsW w sEnc (embedTy argPT) xv)
    (hFs : ValFitsW w sEnc (sendShadowStHTy (embedTy XPT)) s)
    (hFq : ValFitsW w sEnc (authCodec S).Q qv)
    (hxv : AbsVal.Sat pqBaseAbs w (embedTy argPT) (RShp.toAbsVal 0 0 N0 _ argS) xv)
    (hS : AbsVal.Sat pqBaseAbs w (sendShadowStHTy (embedTy XPT))
      (RShp.toAbsVal 0 0 N0 _ (sendShadowShp (embedTy XPT) xS prfM5StShpW n0N, prfIdealShpW n0N)) s)
    (hCap : c0 + cOn * F.K_on + cRo * F.K_ro + (1000000 + 25000000 * (2 * bits F.K_cap + 2)) ≤ capOut) :
    CompOkAt m.AI.toIface w m.rawAns m.domQ (m.siteD w)
      (shadowBindC (sh := shA) (liftM5Comp1 tl cLeg (.pair (.pair (.fst .v1) .v0) .v2)) syncC)
      (.cons xv (.cons s (.cons qv .nil)))
      (fun u => AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal 0 0 N0 _ prfRespOnOutW) u.1 ∧
        AbsVal.Sat pqBaseAbs w (sendShadowStHTy (embedTy XPT))
          (RShp.toAbsVal 0 0 N0 _ (sendShadowShp (embedTy XPT) xS prfM5StShpW nNext, prfIdealShpW nNext)) u.2) capOut := by
  rcases s with ⟨⟨sS, sAvl⟩, sSh⟩
  have hC := m.domCert1 hCtx (Nat.zero_le _) hEval hCaps hSm (compNatLitsOk_of_leBI _ rfl hN _ hLits)
    (.cons ((sS, xv), sSh) .nil) ⟨⟨⟨hFs.1.1, hFxv⟩, hFs.2⟩, trivial⟩ ⟨⟨⟨hS.1.1, hxv⟩, hS.2⟩, trivial⟩
    (P := fun p => AbsVal.Sat pqBaseAbs w (.prod authRespAtomicTy (embedTy (sendStPT XPT)))
        (RShp.toAbsVal 0 0 N0 _ (prfRespOnOutW, sendStShp (embedTy XPT) xS prfM5StShpW nNext)) p.1 ∧
      AbsVal.Sat pqBaseAbs w shA (RShp.toAbsVal 0 0 N0 _ (prfIdealShpW nNext)) p.2)
    (fun _ h => h) (cap := c0 + cOn * F.K_on + cRo * F.K_ro) (by clear * -; omega)
  exact sendShadowBind_dom m hCtx hN (X := embedTy XPT) (xS := xS) hSyncEq xv sS sAvl sSh qv hFxv hFs hFq hS.1.2
    (compOkAt_liftM5Comp1_raw tl cLeg (.pair (.pair (.fst .v1) .v0) .v2) _
      ⟨hFxv, hFs.1, hFs.2, hFq, trivial⟩ ⟨⟨trivial, trivial⟩, trivial⟩ rfl hC) hCap

private theorem send_handle_raw_dom (m : PrfMode) (cfg : SendArmCfg) {S : Setup} {b : QueryBudget} {w n k cOnNum cOffNum : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k < b.q_total)
    (hcOn : let F := AuthKindFuels.ofBudget S b; 180000 + 825 * F.K_ro + 8500 * bits F.K_cap ≤ cOnNum)
    (hcOff : let F := AuthKindFuels.ofBudget S b; 4420 * bits F.K_cap + 1750 ≤ cOffNum)
    (aSend : Bool → Comp pqAtomicOps m.AI.toIface [authSendQAtomicTy, sendShadowStHTy cfg.X, (authCodec S).Q]
      (.prod (authCodec S).R (sendShadowStHTy cfg.X)))
    (aRecv : Bool → Comp pqAtomicOps m.AI.toIface [authRecvQAtomicTy, sendShadowStHTy cfg.X, (authCodec S).Q]
      (.prod (authCodec S).R (sendShadowStHTy cfg.X)))
    (s : (sendShadowStHTy cfg.X).denote) (t : AuthQuery S) (hq : ((authGame S).encQ t).length ≤ n)
    (hS : AbsVal.Sat pqBaseAbs w (sendShadowStHTy cfg.X) (RShp.toAbsVal 0 0 (prfN0 b k) _ (cfg.stHW n0N)) s)
    (hSend : ∀ (opk : Bool) (xv : authSendQAtomicTy.denote),
      RegimeCtx w 0 (prfN0 b k) (AuthKindFuels.ofBudget S b) → 4096 ≤ prfN0 b k →
      ValFitsW w sEnc (sendShadowStHTy cfg.X) s → ValFitsW w sEnc (authCodec S).Q ((authCodec S).qenc t) →
      ValFitsW w sEnc authSendQAtomicTy xv →
      AbsVal.Sat pqBaseAbs w authSendQAtomicTy (RShp.toAbsVal 0 0 (prfN0 b k) _ sendShW) xv →
      CompOkAt m.AI.toIface w m.rawAns m.domQ (m.siteD w) (aSend opk)
        (.cons xv (.cons s (.cons ((authCodec S).qenc t) .nil)))
        (fun u => AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal 0 0 (prfN0 b k) _ prfRespOnOutW) u.1 ∧
          AbsVal.Sat pqBaseAbs w (sendShadowStHTy cfg.X) (RShp.toAbsVal 0 0 (prfN0 b k) _ (cfg.stHW nNext)) u.2)
        (3911000000 + 140000000 * (AuthKindFuels.ofBudget S b).K_on +
          230000 * (AuthKindFuels.ofBudget S b).K_ro + 25000000 * (2 * bits (AuthKindFuels.ofBudget S b).K_cap + 2)))
    (hRecv : ∀ (opk : Bool) (xv : authRecvQAtomicTy.denote),
      RegimeCtx w 0 (prfN0 b k) (AuthKindFuels.ofBudget S b) → 4096 ≤ prfN0 b k →
      ValFitsW w sEnc (sendShadowStHTy cfg.X) s → ValFitsW w sEnc (authCodec S).Q ((authCodec S).qenc t) →
      ValFitsW w sEnc authRecvQAtomicTy xv →
      AbsVal.Sat pqBaseAbs w authRecvQAtomicTy (RShp.toAbsVal 0 0 (prfN0 b k) _ recvShW) xv →
      CompOkAt m.AI.toIface w m.rawAns m.domQ (m.siteD w) (aRecv opk)
        (.cons xv (.cons s (.cons ((authCodec S).qenc t) .nil)))
        (fun u => AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal 0 0 (prfN0 b k) _ prfRespOnOutW) u.1 ∧
          AbsVal.Sat pqBaseAbs w (sendShadowStHTy cfg.X) (RShp.toAbsVal 0 0 (prfN0 b k) _ (cfg.stHW nNext)) u.2)
        (4451000000 + 900000000 * (AuthKindFuels.ofBudget S b).K_on +
          200000 * (AuthKindFuels.ofBudget S b).K_ro + 25000000 * (2 * bits (AuthKindFuels.ofBudget S b).K_cap + 2))) :
    CompOkAt m.AI.toIface w m.rawAns m.domQ (m.siteD w)
      (sendDispatchC m (X := cfg.X) S (AuthKindFuels.ofBudget S b) aSend aRecv)
      (.cons s (.cons ((authCodec S).qenc t) .nil)) (prfDomPost w b k cfg.stHW t) (prfDomWork b n cOnNum cOffNum t) := by
  rcases s with ⟨⟨sS, sAvl⟩, sSh⟩
  let F := AuthKindFuels.ofBudget S b; let N0 := prfN0 b k
  have hCtx : RegimeCtx w 0 N0 F := prf_ctx hs (Nat.zero_le _) (by clear * - hk; omega)
  have hN : 4096 ≤ N0 := (by decide : 4096 ≤ 2 ^ 32).trans (prfN0_ge32 b k)
  have hFs : ValFitsW w sEnc (sendShadowStHTy cfg.X) ((sS, sAvl), sSh) := valFitsW_of_sat_rshp hCtx cfg.hStWCaps hS
  have hFq : ValFitsW w sEnc (authCodec S).Q ((authCodec S).qenc t) := auth_q_fit hs hq
  exact prf_dispatch_dom m hs hk (cOnNum := cOnNum) (cOffNum := cOffNum) hcOn hcOff true
    (sendShadowShp cfg.X cfg.xS prfM5StShpW) cfg.hShWNext (sat_rshp_step_noM cfg.hStWLe cfg.hStWNoM)
    (sendBaseArmC m (X := cfg.X) S) aSend aRecv
    (shadowArmC (sh := shA) (sendRoBodyArmC m (X := cfg.X) S (roM5BodyC m.AI F.K_cap)))
    (shadowArmC (sh := shA) (sendRoBodyArmC m (X := cfg.X) S (roRootM5BodyC m.AI F.K_cap)))
    (sS, sAvl) sSh t hq hS hFs
    (fun step hE hCaps hSm hLits av hFav hAv =>
      compOkAt_baseArm_dom m hCtx hN (sendShadowShp cfg.X cfg.xS prfM5StShpW nNext) step
        (sendAtomMstE (.fst .v1)) (.pair (.fst .v0) (.pair (sendAtomSetMstE (.fst .v2) (.snd .v0)) (.snd .v2)))
        hE hCaps hSm hLits av (sS, sAvl) sSh ((authCodec S).qenc t) ⟨hFav, hFs, hFq, trivial⟩ hAv
        hFs.1.1.2.2.2.2 hS.1.1.2.2.2.2 hS.2 trivial rfl (fun _ => ⟨trivial, ⟨trivial, trivial, trivial, trivial, trivial⟩, trivial⟩)
        (fun _ => rfl) fun _ hp1 hp2 => ⟨hp1, ⟨⟨trivial, sat_rshp_toNext (M := 0) nat_toNext hS.1.1.2.1,
          sat_rshp_toNext (M := 0) nat_toNext hS.1.1.2.2.1, sat_rshp_toNext (M := 0) cfg.hxNext hS.1.1.2.2.2.1, hp2⟩,
          sat_rshp_toNext roAvl_toNext hS.1.2⟩⟩)
    (fun opk xv => hSend opk xv hCtx hN hFs hFq) (fun opk xv => hRecv opk xv hCtx hN hFs hFq)
    (fun sec hFsec hSec =>
      compOkAt_sendRoAny_dom m hCtx hN (X := cfg.X) (xS := cfg.xS) cfg.hxNext
        (PB 192) bMaxM (roM5BodyC m.AI F.K_cap) (roM5BodyC aiPrfMk F.K_cap) (m.toMk_roM5Body F.K_cap)
        (eval_prfRo_dom F.K_cap) (capsOk_prfCore F).2.1 (lits_prfRo F.K_cap)
        sec sS sAvl sSh ((authCodec S).qenc t) ⟨hFsec, hFs, hFq, trivial⟩ hSec hS)
    (fun rk dh hFinp hInp =>
      compOkAt_sendRoAny_dom m hCtx hN (X := cfg.X) (xS := cfg.xS) cfg.hxNext
        (.prod (PB 32) (PB 32)) (bMaxM, bMaxM) (roRootM5BodyC m.AI F.K_cap) (roRootM5BodyC aiPrfMk F.K_cap)
        (m.toMk_roRootM5Body F.K_cap) (eval_prfRoRoot_dom F.K_cap) (capsOk_prfCore F).2.2.1 (lits_prfRoRoot F.K_cap)
        (rk, dh) sS sAvl sSh ((authCodec S).qenc t) ⟨hFinp, hFs, hFq, trivial⟩ hInp hS)

private theorem send_handle_raw_short (m : PrfMode) (cfg : SendArmCfg) {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k < b.q_total)
    (aSend : Bool → Comp pqAtomicOps m.AI.toIface [authSendQAtomicTy, sendShadowStHTy cfg.X, (authCodec S).Q]
      (.prod (authCodec S).R (sendShadowStHTy cfg.X)))
    (aRecv : Bool → Comp pqAtomicOps m.AI.toIface [authRecvQAtomicTy, sendShadowStHTy cfg.X, (authCodec S).Q]
      (.prod (authCodec S).R (sendShadowStHTy cfg.X)))
    (s : (sendShadowStHTy cfg.X).denote) (t : AuthQuery S) (hq : ((authGame S).encQ t).length ≤ n)
    (hS : AbsVal.Sat pqBaseAbs w (sendShadowStHTy cfg.X) (RShp.toAbsVal 0 0 (prfN0 b k) _ (cfg.stHW n0N)) s)
    (hSend : ∀ (opk : Bool) (xv : authSendQAtomicTy.denote),
      RegimeCtx w 0 (prfN0 b k) (AuthKindFuels.ofBudget S b) → 4096 ≤ prfN0 b k →
      ValFitsW w sEnc (sendShadowStHTy cfg.X) s → ValFitsW w sEnc authSendQAtomicTy xv →
      AbsVal.Sat pqBaseAbs w authSendQAtomicTy (RShp.toAbsVal 0 0 (prfN0 b k) _ sendShW) xv →
      compQFit m.shortAns m.shortQ (aSend opk) (.cons xv (.cons s (.cons ((authCodec S).qenc t) .nil))))
    (hRecv : ∀ (opk : Bool) (xv : authRecvQAtomicTy.denote),
      RegimeCtx w 0 (prfN0 b k) (AuthKindFuels.ofBudget S b) → 4096 ≤ prfN0 b k →
      ValFitsW w sEnc (sendShadowStHTy cfg.X) s → ValFitsW w sEnc authRecvQAtomicTy xv →
      AbsVal.Sat pqBaseAbs w authRecvQAtomicTy (RShp.toAbsVal 0 0 (prfN0 b k) _ recvShW) xv →
      compQFit m.shortAns m.shortQ (aRecv opk) (.cons xv (.cons s (.cons ((authCodec S).qenc t) .nil)))) :
    compQFit m.shortAns m.shortQ
      (sendDispatchC m (X := cfg.X) S (AuthKindFuels.ofBudget S b) aSend aRecv)
      (.cons s (.cons ((authCodec S).qenc t) .nil)) := by
  rcases s with ⟨⟨sS, sAvl⟩, sSh⟩
  let F := AuthKindFuels.ofBudget S b; let N0 := prfN0 b k
  have hCtx : RegimeCtx w 0 N0 F := prf_ctx hs (Nat.zero_le _) (by clear * - hk; omega)
  have hN : 4096 ≤ N0 := (by decide : 4096 ≤ 2 ^ 32).trans (prfN0_ge32 b k)
  have hFs : ValFitsW w sEnc (sendShadowStHTy cfg.X) ((sS, sAvl), sSh) := valFitsW_of_sat_rshp hCtx cfg.hStWCaps hS
  have hFq : ValFitsW w sEnc (authCodec S).Q ((authCodec S).qenc t) := auth_q_fit hs hq
  exact prf_dispatch_short m hs true (k := k) (sendBaseArmC m (X := cfg.X) S) aSend aRecv
    (shadowArmC (sh := shA) (sendRoBodyArmC m (X := cfg.X) S (roM5BodyC m.AI F.K_cap)))
    (shadowArmC (sh := shA) (sendRoBodyArmC m (X := cfg.X) S (roRootM5BodyC m.AI F.K_cap)))
    (sS, sAvl) sSh t hq
    (fun step hE hCaps hSm hLits av hFav hAv =>
      compQFit_baseArm_short m hCtx hN step (sendAtomMstE (.fst .v1))
        (.pair (.fst .v0) (.pair (sendAtomSetMstE (.fst .v2) (.snd .v0)) (.snd .v2)))
        hE hCaps hSm hLits av (sS, sAvl) sSh ((authCodec S).qenc t) hFav hAv hFs.1.1.2.2.2.2 hS.1.1.2.2.2.2)
    (fun opk xv => hSend opk xv hCtx hN hFs) (fun opk xv => hRecv opk xv hCtx hN hFs)
    (fun sec => compQFit_shadowArmC_gen (sendRoBodyArmC m (X := cfg.X) S (roM5BodyC m.AI F.K_cap))
      sec (sS, sAvl) sSh (.cons ((authCodec S).qenc t) .nil)
      ⟨compQFit_roM5Any_noQ m.AI (roM5BodyC m.AI F.K_cap) (by krfl) _ _ _, fun _ _ => trivial⟩)
    (fun rk dh => compQFit_shadowArmC_gen (sendRoBodyArmC m (X := cfg.X) S (roRootM5BodyC m.AI F.K_cap))
      (rk, dh) (sS, sAvl) sSh (.cons ((authCodec S).qenc t) .nil)
      ⟨compQFit_roM5Any_noQ m.AI (roRootM5BodyC m.AI F.K_cap) (by krfl) _ _ _, fun _ _ => trivial⟩)

private theorem send_handle_raw_hon (m : PrfMode) (cfg : SendArmCfg) {S : Setup} {b : QueryBudget} {w n c : ℕ}
    (hs : UnboundedAuthSide S b w n) (hsum : c < b.q_total)
    (aSend : Bool → Comp pqAtomicOps m.AI.toIface [authSendQAtomicTy, sendShadowStHTy cfg.X, (authCodec S).Q]
      (.prod (authCodec S).R (sendShadowStHTy cfg.X)))
    (aRecv : Bool → Comp pqAtomicOps m.AI.toIface [authRecvQAtomicTy, sendShadowStHTy cfg.X, (authCodec S).Q]
      (.prod (authCodec S).R (sendShadowStHTy cfg.X)))
    (s : (sendShadowStHTy cfg.X).denote) (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ n)
    (hR : AbsVal.Sat pqBaseAbs w (sendShadowStHTy cfg.X) (RShp.toAbsVal 0 0 (prfN0 b c) _ (cfg.stHW n0N)) s)
    (hH : ∃ N1, AbsVal.Sat pqBaseAbs w (sendShadowStHTy cfg.X) (RShp.toAbsVal (n / 18) 0 N1 _ (cfg.stHH n0N)) s)
    (hSend : ∀ (opk : Bool) (xv : authSendQAtomicTy.denote),
      AbsVal.Sat pqBaseAbs w (sendShadowStHTy cfg.X) (RShp.toAbsVal (n / 18) 0 (prfN0 b c) _ (cfg.stHH n0N)) s →
      ValFitsW w sEnc (sendShadowStHTy cfg.X) s → ValFitsW w sEnc (authCodec S).Q ((authCodec S).qenc t) →
      (xv.2.2.2.1.length = xv.2.2.2.2.length →
        AbsVal.Sat pqBaseAbs w authSendQAtomicTy (RShp.toAbsVal (n / 18) 0 (prfN0 b c) _ sendShH) xv) →
      ValFitsW w sEnc authSendQAtomicTy xv →
      ∀ v, GMem m.AI.toIface m.honAns (wireEval (aSend opk) (.cons xv (.cons s (.cons ((authCodec S).qenc t) .nil)))) v →
        PrfHonPost w n cfg.stHH t v)
    (hRecv : ∀ (opk : Bool) (msg : PreKeyMsg) (xv : authRecvQAtomicTy.denote),
      RegimeCtx w (n / 18) (prfN0 b c) (AuthKindFuels.ofBudget S b) → 4096 ≤ prfN0 b c →
      AbsVal.Sat pqBaseAbs w (sendShadowStHTy cfg.X) (RShp.toAbsVal (n / 18) 0 (prfN0 b c) _ (cfg.stHH n0N)) s →
      ValFitsW w sEnc (sendShadowStHTy cfg.X) s → ValFitsW w sEnc (authCodec S).Q ((authCodec S).qenc t) →
      RecvHonPrem b w n c t msg xv →
      ∀ v, GMem m.AI.toIface m.honAns (wireEval (aRecv opk) (.cons xv (.cons s (.cons ((authCodec S).qenc t) .nil)))) v →
        PrfHonPost w n cfg.stHH t v) :
    ∀ v ∈ gsupp m.AI.toIface m.honAns (wireEval
      (sendDispatchC m (X := cfg.X) S (AuthKindFuels.ofBudget S b) aSend aRecv)
      (.cons s (.cons ((authCodec S).qenc t) .nil))), PrfHonPost w n cfg.stHH t v := by
  rcases s with ⟨⟨sS, sAvl⟩, sSh⟩; obtain ⟨N1, hSN1⟩ := hH
  let F := AuthKindFuels.ofBudget S b; let N0 := prfN0 b c
  have hS := sat_replace_N0_of_natLeB (sendShadowStHTy cfg.X) _ _ cfg.hNatLe _ hR hSN1
  have hCtx : RegimeCtx w (n / 18) N0 F := prf_ctx hs (prf_n_div18_le hs).2 (by clear * - hsum; omega)
  have hN : 4096 ≤ N0 := (by decide : 4096 ≤ 2 ^ 32).trans (prfN0_ge32 b c)
  have hFs := valFitsW_of_sat_rshp hCtx cfg.hStHCaps hS
  have hFq := auth_q_fit hs ht
  exact prf_dispatch_hon m hs true (c := c) (sendShadowShp cfg.X cfg.xS prfM5StShpH) cfg.hShHNext
    (fun h hs' => sat_rshp_step cfg.hStHLe hs' h) (sendBaseArmC m (X := cfg.X) S) aSend aRecv
    (shadowArmC (sh := shA) (sendRoBodyArmC m (X := cfg.X) S (roM5BodyC m.AI F.K_cap)))
    (shadowArmC (sh := shA) (sendRoBodyArmC m (X := cfg.X) S (roRootM5BodyC m.AI F.K_cap)))
    (sS, sAvl) sSh t ht hS
    (fun step hE hCaps hSm hLits av hFav hAv v hv =>
      gmem_baseArm_hon m hCtx hN (sendShadowShp cfg.X cfg.xS prfM5StShpH nNext) step (sendAtomMstE (.fst .v1))
        (.pair (.fst .v0) (.pair (sendAtomSetMstE (.fst .v2) (.snd .v0)) (.snd .v2)))
        hE hCaps hSm hLits av (sS, sAvl) sSh ((authCodec S).qenc t) hFav hAv hFs.1.1.2.2.2.2 hS.1.1.2.2.2.2 hS.2
        (fun _ hr1 hr2 => ⟨hr1, ⟨⟨trivial, sat_rshp_toNext (M := n / 18) nat_toNext hS.1.1.2.1,
          sat_rshp_toNext (M := n / 18) nat_toNext hS.1.1.2.2.1, sat_rshp_toNext (M := n / 18) cfg.hxNext hS.1.1.2.2.2.1, hr2⟩,
          sat_rshp_toNext roAvl_toNext hS.1.2⟩⟩) v hv)
    (fun opk xv => hSend opk xv hS hFs hFq)
    (fun opk msg xv => hRecv opk msg xv hCtx hN hS hFs hFq)
    (fun sec hEq hSec v hv =>
      gmem_sendRoAny_hon m hCtx hN (X := cfg.X) (xS := cfg.xS) cfg.hxNext
        (PB 192) bMaxM (roM5BodyC m.AI F.K_cap) (roM5BodyC aiPrfMk F.K_cap) (m.toMk_roM5Body F.K_cap)
        (eval_prfRo_hon F.K_cap S) (capsOk_prfCore F).2.1 (lits_prfRo F.K_cap)
        sec sS sAvl sSh ((authCodec S).qenc t) ⟨by rw [hEq] at hFq; exact hFq, hFs, hFq, trivial⟩ hSec hS hv)
    (fun rk dh hEq hInp v hv =>
      gmem_sendRoAny_hon m hCtx hN (X := cfg.X) (xS := cfg.xS) cfg.hxNext
        (.prod (PB 32) (PB 32)) (bMaxM, bMaxM) (roRootM5BodyC m.AI F.K_cap) (roRootM5BodyC aiPrfMk F.K_cap)
        (m.toMk_roRootM5Body F.K_cap) (eval_prfRoRoot_hon F.K_cap S) (capsOk_prfCore F).2.2.1 (lits_prfRoRoot F.K_cap)
        (rk, dh) sS sAvl sSh ((authCodec S).qenc t) ⟨by rw [hEq] at hFq; exact hFq, hFs, hFq, trivial⟩ hInp hS hv)

end SendShared

section ShapePackBuilders

set_option linter.style.haveILetI false in
private structure PrfPackCfg (F : M5PrfFlavor) where
  rawAns : AnsPred F.I
  domQ : ∀ g : F.I.Tag, (F.I.dom g).denote → Prop
  siteD : ℕ → SiteD pqAtomicOps F.I
  shortAns : AnsPred F.I
  shortQ : ∀ g : F.I.Tag, (F.I.dom g).denote → Prop
  honSiteD : ℕ → SiteD pqAtomicOps F.I
  inMap : F.X.denote → F.X.denote
  tagInRange : F.I.Tag → Bool
  initClamp : ∀ {σ : Ty pqAtomicSig}, Comp pqAtomicOps F.I [F.X] (.prod .unit σ) →
    Comp pqAtomicOps F.I [F.X] (.prod .unit σ)
  canonC : ∀ {Γ t}, Comp pqAtomicOps F.I Γ t → Comp pqAtomicOps F.I Γ t
  opsSplit : ∀ {S : Setup} {σ : Ty pqAtomicSig}
    (initC : Comp pqAtomicOps F.I [F.X] (.prod .unit σ))
    (handleC : Comp pqAtomicOps F.I [σ, (authCodec S).Q] (.prod (authCodec S).R σ))
    (finishC : Comp pqAtomicOps F.I [σ, .bool] .bool),
    redOpsB pqAuthMFOpB ({ σ := σ, init := initC, handle := handleC, finish := finishC } :
      CostedReduction pqAtomicOps F.I (authSpec S) (authCodec S) F.X .unit .bool .bool) = true →
    CompOps (fun o => pqAuthMFOpB o = true) (canonC (initClamp initC)) ∧
    CompOps (fun o => pqAuthMFOpB o = true) (canonC handleC) ∧
    CompOps (fun o => pqAuthMFOpB o = true) (canonC finishC)
  initTrans : ∀ {S : Setup} {σ : Ty pqAtomicSig} {b w n} {P : (Ty.prod .unit σ).denote → Prop}
    (hs : UnboundedAuthSide S b w n) (initC : Comp pqAtomicOps F.I [F.X] (.prod .unit σ))
    (_hOps : CompOps (fun o => pqAuthMFOpB o = true) (canonC (initClamp initC)))
    (_hInR : compQPred tagInRange (initClamp initC) = true)
    (x : F.X.denote) (_hx : (F.cIn.encode x).length ≤ authNIO n)
    (_hDom : CompOkAt F.I w rawAns domQ (siteD w) initC (.cons (inMap x) .nil) P (60000 + 700000)),
    let hw0 := pos64 hs.1.1; let cI := reSampC (F.sampFn w hw0) (canonC (initClamp initC))
    compFitsW w sEnc (F.Ans w hw0) cI (.cons x .nil) ∧
    (∀ v ∈ gsupp (reSampI F.I (F.sampFn w hw0)) (F.Ans w hw0) (wireEval cI (.cons x .nil)), P v) ∧
    exactX (F.Ans w hw0) (pqAuthEMF w) (F.EC w hs.1.1) cI (.cons x .nil) ≤ 1000000000
  compTrans : ∀ {S : Setup} {Γ t} {b w n} {P : t.denote → Prop} {cap : ℕ}
    (hs : UnboundedAuthSide S b w n) (c : Comp pqAtomicOps F.I Γ t)
    (_hOps : CompOps (fun o => pqAuthMFOpB o = true) (canonC c))
    (_hInR : compQPred tagInRange c = true) (ρ : Env Γ) (_hF : EnvFitsW w sEnc ρ)
    (_hDom : CompOkAt F.I w rawAns domQ (siteD w) c ρ P cap)
    (_hSh : compQFit shortAns shortQ c ρ),
    let hw0 := pos64 hs.1.1; letI := F.hDomC; letI := F.hPairC
    let ws := F.B_ws.reSamp (F.sampFn w hw0); letI := ws.domCodec; letI := ws.pairCodec
    let cR := reSampC (F.sampFn w hw0) (canonC c)
    compFitsW w sEnc (F.Ans w hw0) cR ρ ∧
    (∀ v ∈ gsupp (reSampI F.I (F.sampFn w hw0)) (F.Ans w hw0) (wireEval cR ρ), P v) ∧
    compQFit (F.Ans w hw0) F.Dom217 cR ρ ∧
    compQFit (fun g x y => ShortAnsAt (wireSpec (reSampI F.I (F.sampFn w hw0)))
        (F.ansBud ∘ ws.wireIso.toQ) ⟨g, x⟩ y ∧ F.Ans w hw0 g x y) F.ShortDom cR ρ ∧
    exactX (F.Ans w hw0) (pqAuthEMF w) (F.EC w hs.1.1) cR ρ ≤ cap
  honInitTrans : ∀ {S : Setup} {σ : Ty pqAtomicSig} {b w n} {P : σ.denote → Prop}
    (hs : UnboundedAuthSide S b w n) (initC : Comp pqAtomicOps F.I [F.X] (.prod .unit σ))
    (_hInR : compQPred tagInRange (initClamp initC) = true)
    (x : F.X.denote) (_hHon : F.InHon x)
    (_hDom : ∃ cap, CompOkAt F.I w F.HonAnsR (fun _ _ => True) (honSiteD w)
      initC (.cons (inMap x) .nil) (fun p => P p.2) cap),
    let hw0 := pos64 hs.1.1
    ∀ v ∈ gsupp (reSampI F.I (F.sampFn w hw0)) F.HonAnsR
      (wireEval (reSampC (F.sampFn w hw0) (canonC (initClamp initC))) (.cons x .nil)), P v.2
  honStepTrans : ∀ {S : Setup} {σ : Ty pqAtomicSig} {b w n} {P : (Ty.prod (authCodec S).R σ).denote → Prop}
    (hs : UnboundedAuthSide S b w n)
    (handleC : Comp pqAtomicOps F.I [σ, (authCodec S).Q] (.prod (authCodec S).R σ))
    (_hInR : compQPred tagInRange handleC = true) (ρ : Env [σ, (authCodec S).Q])
    (_hStep : ∀ v ∈ gsupp F.I F.HonAnsR (wireEval handleC ρ), P v),
    let hw0 := pos64 hs.1.1
    ∀ v ∈ gsupp (reSampI F.I (F.sampFn w hw0)) F.HonAnsR
      (wireEval (reSampC (F.sampFn w hw0) (canonC handleC)) ρ), P v

set_option linter.style.haveILetI false in
private noncomputable def ckPackCfg : PrfPackCfg ckFlavor where
  rawAns := pqPrimRawAns
  domQ := primMode.domQ
  siteD := pqPrimRawSiteDPlus
  shortAns := pqPrimShortRawAns
  shortQ := AuShortPTag
  honSiteD := pqPrimHonestSiteD
  inMap x := (x.1.take 32, x.2.take 32)
  tagInRange := authPTagInRangeB tightWidths
  initClamp c := clampPhase1 c
  canonC c := canonAuthPrimC tightWidths c
  opsSplit initC handleC finishC hOps := by
    dsimp only [ckFlavor] at hOps ⊢
    rw [← redOpsB_pqAuthMFOpB_clampIn1, ← redOpsB_canonAuthPrimR_pqAuthMFOpB tightWidths] at hOps
    simp only [redOpsB, Bool.and_eq_true] at hOps
    exact ⟨compOps_of_compOpsB _ _ hOps.1, compOps_of_compOpsB _ _ hOps.2.1, compOps_of_compOpsB _ _ hOps.2.2⟩
  initTrans hs initC hOps hInR x hx hDom := by
    have hlen := ck_inLen_le hs x hx
    have hT := compOkAt_reSamp_transport (pos64 hs.1.1) _ hOps
      (compOkAt_canonAuthPrimC_dom hs.1.1 hs.1.2 (Q := AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
        (fun _ _ => prf_domShort_canon) (clampPhase1 initC) hInR
        (ck_pbPair32_fits hs.1.1 x hlen.1 hlen.2)
        (compOkAt_clampPhase1_pbPair32 hs.1.1 hs.1.2 rfl initC x hlen.1 hlen.2 hDom))
    exact ⟨hT.1, hT.2.1, hT.2.2.2.trans (by omega)⟩
  compTrans hs c hOps hInR ρ hF hDom hSh := by
    have hT := compOkAt_reSamp_transport (pos64 hs.1.1) _ hOps
      (compOkAt_canonAuthPrimC_dom hs.1.1 hs.1.2 (Q := AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
        (fun _ _ => prf_domShort_canon) c hInR hF hDom)
    exact ⟨hT.1, hT.2.1, hT.2.2.1, compQFit_ckShort_to_wire (pos64 hs.1.1) _ _
      (compQFit_canonAuthPrimC_reSamp_auShort (pos64 hs.1.1) _ hInR hSh), hT.2.2.2⟩
  honInitTrans hs initC hInR x hHon hDom := by
    refine gsupp_canonAuthPrimC_reSamp_honest (pos64 hs.1.1) _ hInR ?_
    obtain ⟨_, hSh⟩ := hDom
    exact (compOkAt_clampPhase1_pbPair32 hs.1.1 hs.1.2 rfl initC x
      (hHon.1.trans (by decide)) (hHon.2.trans (by decide)) hSh).2.1
  honStepTrans hs _ hInR _ hStep := gsupp_canonAuthPrimC_reSamp_honest (pos64 hs.1.1) _ hInR hStep

set_option linter.style.haveILetI false in
private noncomputable def mkPackCfg : PrfPackCfg mkFlavor where
  rawAns := pqMkRawAns
  domQ := mkMode.domQ
  siteD := pqMkRawSiteDPlus
  shortAns := pqMkShortRawAns
  shortQ := AuMkShortDom
  honSiteD := pqMkHonestSiteD
  inMap u := u
  tagInRange := prfMkTagInRangeB tightWidths
  initClamp c := c
  canonC c := canonPrfMkC tightWidths c
  opsSplit initC handleC finishC hOps := by
    simp only [redOpsB, Bool.and_eq_true] at hOps
    exact ⟨compOps_of_compOpsB _ _
        ((canonPrfMkC_pqAuthMFOpB tightWidths initC).trans hOps.1),
      compOps_of_compOpsB _ _
        ((canonPrfMkC_pqAuthMFOpB tightWidths handleC).trans hOps.2.1),
      compOps_of_compOpsB _ _
        ((canonPrfMkC_pqAuthMFOpB tightWidths finishC).trans hOps.2.2)⟩
  initTrans hs initC hOps hInR u _ hDom := by
    have hT := compOkAt_reSampMk_transport (ge6_of_ge64 hs.1.1) _ hOps
      (compOkAt_canonPrfMkC_dom hs.1.1 hs.1.2 (Q := AuthMkDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
        (fun _ _ => prf_domShort_canon) (fun _ _ _ => trivial) initC hInR
        (ρ := .cons (t := .unit) u .nil) ⟨trivial, trivial⟩ hDom)
    exact ⟨hT.1, hT.2.1, hT.2.2.2.trans (by omega)⟩
  compTrans hs c hOps hInR ρ hF hDom hSh := by
    have hT := compOkAt_reSampMk_transport (ge6_of_ge64 hs.1.1) _ hOps
      (compOkAt_canonPrfMkC_dom hs.1.1 hs.1.2 (Q := AuthMkDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
        (fun _ _ => prf_domShort_canon) (fun _ _ _ => trivial) c hInR hF hDom)
    exact ⟨hT.1, hT.2.1, hT.2.2.1, compQFit_mkShort_to_wire (ge6_of_ge64 hs.1.1) _ _
      (compQFit_canonPrfMkC_reSamp_short (pos64 hs.1.1) _ hInR hSh), hT.2.2.2⟩
  honInitTrans hs _ hInR _ _ hDom := by
    refine gsupp_canonPrfMkC_reSamp_honest (pos64 hs.1.1) _ hInR ?_
    obtain ⟨_, hSh⟩ := hDom; exact hSh.2.1
  honStepTrans hs _ hInR _ hStep := gsupp_canonPrfMkC_reSamp_honest (pos64 hs.1.1) _ hInR hStep

set_option linter.style.haveILetI false in
private def mkPrfShapePack (F : M5PrfFlavor) (cfg : PrfPackCfg F) (S : Setup) {σ : Ty pqAtomicSig}
    (initC : QueryBudget → Comp pqAtomicOps F.I [F.X] (.prod .unit σ))
    (handleC : QueryBudget → Comp pqAtomicOps F.I [σ, (authCodec S).Q] (.prod (authCodec S).R σ))
    (finishC : QueryBudget → Comp pqAtomicOps F.I [σ, .bool] .bool)
    (sp : QueryBudget → ArmSplitNums)
    (stW stH : NatB → RShp σ) (hStWCaps : RShp.capsOk σ (stW n0N) = true)
    (hOps : ∀ b, redOpsB pqAuthMFOpB
      ({ σ := σ, init := initC b, handle := handleC b, finish := finishC b } :
        CostedReduction pqAtomicOps F.I (authSpec S) (authCodec S) F.X .unit .bool .bool) = true)
    (hInRange : ∀ b,
      compQPred cfg.tagInRange (cfg.initClamp (initC b)) = true ∧
      compQPred cfg.tagInRange (handleC b) = true ∧
      compQPred cfg.tagInRange (finishC b) = true)
    (hNoQInit : ∀ b w (hw : 0 < w),
      compQPred (fun _ => false) (reSampC (F.sampFn w hw) (cfg.canonC (cfg.initClamp (initC b)))) = true)
    (hInitDom : ∀ {b w n} (_hs : UnboundedAuthSide S b w n) (x : F.X.denote),
      CompOkAt F.I w cfg.rawAns cfg.domQ (cfg.siteD w) (initC b) (.cons (cfg.inMap x) .nil)
        (fun p => AbsVal.Sat pqBaseAbs w σ (RShp.toAbsVal 0 0 (prfN0 b 0) _ (stW n0N)) p.2) (60000 + 700000))
    (hHandleDom : ∀ {b w n k} (_hs : UnboundedAuthSide S b w n) (_hk : k < b.q_total)
      {s : σ.denote} (_hS : AbsVal.Sat pqBaseAbs w σ (RShp.toAbsVal 0 0 (prfN0 b k) _ (stW n0N)) s)
      (t : AuthQuery S) (_hq : ((authGame S).encQ t).length ≤ n),
      CompOkAt F.I w cfg.rawAns cfg.domQ (cfg.siteD w)
        (handleC b) (.cons s (.cons ((authCodec S).qenc t) .nil))
        (prfDomPost w b k stW t) (prfDomWork b n (sp b).cOn (sp b).cOff t))
    (hHandleShort : ∀ {b w n k} (_hs : UnboundedAuthSide S b w n) (_hk : k < b.q_total)
      {s : σ.denote} (_hS : AbsVal.Sat pqBaseAbs w σ (RShp.toAbsVal 0 0 (prfN0 b k) _ (stW n0N)) s)
      (t : AuthQuery S) (_hq : ((authGame S).encQ t).length ≤ n),
      compQFit cfg.shortAns cfg.shortQ (handleC b) (.cons s (.cons ((authCodec S).qenc t) .nil)))
    (hFinish : ∀ {b w n c} (_hs : UnboundedAuthSide S b w n) (_hc : c ≤ b.q_total)
      {s : σ.denote} (_hS : AbsVal.Sat pqBaseAbs w σ (RShp.toAbsVal 0 0 (prfN0 b c) _ (stW n0N)) s) (bv : Bool),
      let m0 := authKindCounts b 0
      CompOkAt F.I w cfg.rawAns cfg.domQ (cfg.siteD w) (finishC b) (.cons s (.cons bv .nil)) (fun _ => True)
        (1000000000 + 500000000 * (m0 * (m0 + 1))) ∧
      compQFit cfg.shortAns cfg.shortQ (finishC b) (.cons s (.cons bv .nil)))
    (hInitHon : ∀ {b w n} (_hs : UnboundedAuthSide S b w n) (x : F.X.denote),
      ∃ cap, CompOkAt F.I w F.HonAnsR (fun _ _ => True) (cfg.honSiteD w) (initC b) (.cons (cfg.inMap x) .nil)
        (fun p => AbsVal.Sat pqBaseAbs w σ (RShp.toAbsVal (n / 18) 0 (prfN0 b 0) _ (stH n0N)) p.2) cap)
    (hStepHon : ∀ {b w n c} (_hs : UnboundedAuthSide S b w n) (_hsum : c < b.q_total)
      {s : σ.denote} (_hR : AbsVal.Sat pqBaseAbs w σ (RShp.toAbsVal 0 0 (prfN0 b c) _ (stW n0N)) s)
      (_hH : ∃ N1, AbsVal.Sat pqBaseAbs w σ (RShp.toAbsVal (n / 18) 0 N1 _ (stH n0N)) s)
      (t : AuthQuery S) (_ht : ((authGame S).encQ t).length ≤ n),
      ∀ v ∈ gsupp F.I F.HonAnsR (wireEval (handleC b) (.cons s (.cons ((authCodec S).qenc t) .nil))),
        (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ n ∧
        ∃ N1, AbsVal.Sat pqBaseAbs w σ (RShp.toAbsVal (n / 18) 0 N1 _ (stH n0N)) v.2) :
    M5PrfShapePack F S
      (fun b w hw => reSampR (F.sampFn w hw)
        ⟨σ, cfg.canonC (cfg.initClamp (initC b)), cfg.canonC (handleC b), cfg.canonC (finishC b)⟩) sp :=
  { Reach := fun b {w} _ _ c s => AbsVal.Sat pqBaseAbs w σ (RShp.toAbsVal 0 0 (prfN0 b c) _ (stW n0N)) s
    HonSt := fun b {w} _ n s => ∃ N1, AbsVal.Sat pqBaseAbs w σ (RShp.toAbsVal (n / 18) 0 N1 _ (stH n0N)) s
    init_ok := fun {b _ _} hs x hx =>
      let hP := cfg.initTrans hs (initC b) (cfg.opsSplit _ _ _ (hOps b)).1 (hInRange b).1 x hx (hInitDom hs x)
      ⟨hP.1, fun A Q => compQFit_of_noQueriesB (A := A) (Q := Q) _ (hNoQInit b _ (pos64 hs.1.1)) _, hP.2.1⟩
    init_exactX := fun {b _ _} hs x hx =>
      (cfg.initTrans hs (initC b) (cfg.opsSplit _ _ _ (hOps b)).1 (hInRange b).1 x hx (hInitDom hs x)).2.2
    handle_ok := fun {b _ _ c} hs hsum {s} hR t ht =>
      let hFs := valFitsW_of_sat_rshp (prf_ctx hs (M := 0) (k := c) (Nat.zero_le _) (by omega)) hStWCaps hR
      let hD := cfg.compTrans hs (handleC b) (cfg.opsSplit _ _ _ (hOps b)).2.1
        (hInRange b).2.1 (.cons s (.cons ((authCodec S).qenc t) .nil)) ⟨hFs, auth_q_fit hs ht, trivial⟩
        (hHandleDom hs hsum hR t ht) (hHandleShort hs hsum hR t ht)
      ⟨hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1⟩
    handle_exactX := fun {b _ _ c} hs hsum {s} hR t ht =>
      let hFs := valFitsW_of_sat_rshp (prf_ctx hs (M := 0) (k := c) (Nat.zero_le _) (by omega)) hStWCaps hR
      (cfg.compTrans hs (handleC b) (cfg.opsSplit _ _ _ (hOps b)).2.1
        (hInRange b).2.1 (.cons s (.cons ((authCodec S).qenc t) .nil)) ⟨hFs, auth_q_fit hs ht, trivial⟩
        (hHandleDom hs hsum hR t ht) (hHandleShort hs hsum hR t ht)).2.2.2.2
    finish_ok := fun {b _ _ c} hs hc {s} hR bv =>
      let hFs := valFitsW_of_sat_rshp (prf_ctx hs (M := 0) (k := c) (Nat.zero_le _) (by omega)) hStWCaps hR
      let hFin := hFinish hs hc hR bv
      let hF := cfg.compTrans hs (finishC b) (cfg.opsSplit _ _ _ (hOps b)).2.2
        (hInRange b).2.2 (.cons s (.cons (t := .bool) bv .nil)) ⟨hFs, trivial, trivial⟩ hFin.1 hFin.2
      ⟨hF.1, hF.2.2.1, hF.2.2.2.1⟩
    finish_exactX := fun {b _ _ c} hs hc {s} hR bv =>
      let hFs := valFitsW_of_sat_rshp (prf_ctx hs (M := 0) (k := c) (Nat.zero_le _) (by omega)) hStWCaps hR
      let hFin := hFinish hs hc hR bv
      (cfg.compTrans hs (finishC b) (cfg.opsSplit _ _ _ (hOps b)).2.2
        (hInRange b).2.2 (.cons s (.cons (t := .bool) bv .nil)) ⟨hFs, trivial, trivial⟩ hFin.1 hFin.2).2.2.2.2
    stHon_init := fun {b _ _} hs x hHon =>
      gsupp_imp (cfg.honInitTrans hs (initC b) (hInRange b).1 x hHon (hInitHon hs x)) fun _ hp => ⟨prfN0 b 0, hp⟩
    stHon_step := fun {b _ _ _} hs hsum {_} hR hH t ht =>
      cfg.honStepTrans hs (handleC b) (hInRange b).2.1 _ (hStepHon hs hsum hR hH t ht) }

end ShapePackBuilders

section ArmCkSend

private theorem ckStHW_leShift : RShp.leShift 1560 ckSendShadowStHTy (ckStHW nNext) (ckStHW n0N) = true := by krfl
private theorem ckStHW_noM : RShp.noM ckSendShadowStHTy (ckStHW n0N) = true := by krfl
private theorem ckStHW_capsOk : RShp.capsOk ckSendShadowStHTy (ckStHW n0N) = true := by krfl
private theorem ckStHH_leShift : RShp.leShift 1560 ckSendShadowStHTy (ckStHH nNext) (ckStHH n0N) = true := by krfl
private theorem ckStHH_capsOk : RShp.capsOk ckSendShadowStHTy (ckStHH n0N) = true := by krfl
private theorem ckSt_natLeB : rshpNatLeB ckSendShadowStHTy (ckStHW n0N) (ckStHH n0N) = true := by krfl
private theorem ckShadowW_toNext : RShp.le ckSendShadowStTy (ckShadowStW n0N) (ckShadowStW nNext) = true := by krfl
private theorem ckShadowH_toNext : RShp.le ckSendShadowStTy (ckShadowStH n0N) (ckShadowStH nNext) = true := by krfl
private theorem ckExtra_toNext : RShp.le (.prod (PB 32) (PB 32)) (b32, b32) (b32, b32) = true := by krfl

private theorem syncCkSendShadowRespC_eq (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (rsE : Expr pqAtomicOps Γ (.prod authRespAtomicTy (embedTy ckSendStTy)))
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy) :
    syncCkSendShadowRespC cap rsE roBothE =
      syncSendShadowRespC primMode (X := .prod (PB 32) (PB 32)) cap rsE roBothE := rfl

private theorem shadowFstC_ckSendFinish (S : Setup) (F : AuthKindFuels) :
    shadowFstC (sh := shA) (ckSendKindFinishC S F) =
      shadowFstC (sh := shA) (sendFinishC primMode (X := .prod (PB 32) (PB 32)) S F) := rfl

private theorem ckSendRecv_short_ne32 (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    (mst : authM5AtomicTy.denote) (xv : authRecvQAtomicTy.denote) (sh : shA.denote)
    (hne : ¬(xv.2.2.2.1.1.length = 32 ∧ xv.2.2.2.1.2.1.length = 32 ∧ xv.2.2.2.2.1.length = 32)) :
    compQFit pqPrimShortRawAns AuShortPTag (rawPrimLift1 (ckSendLegRecvHC S K_on K_ro opk))
      (.cons ((mst, xv), sh) .nil) := by
  refine compQFit_of_embedPrim_mk_short _ ?_
  unfold rawPrimLift1; rw [← mapComp_tlPrfMk_liftPrimComp]
  change ShortMkOK (liftPrimComp (C := _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle)
      (ckSendLegRecvHC S K_on K_ro opk)) (.cons ((mst, xv), sh) .nil)
  unfold ckSendLegRecvHC
  exact shortPrim_letV_mk (shortPrim_letV_mk (shortPrim_letV_mk
    (shortPrim_bind_none (prepareAuthM5RecvHC_short_ne32 true S K_on opk _ _ _ _ hne) shortMkOK_ret)))

section IrredCkSendNeLen
attribute [local irreducible] prepareAuthM5SendHC

private theorem ckSendLegSendHC_hon_neLen (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    (sCk : (embedTy ckSendStTy).denote) (xv : authSendQAtomicTy.denote) (sSh : shA.denote)
    (hm : xv.2.2.2.1.length ≠ xv.2.2.2.2.length)
    {tv : (Ty.prod (Ty.prod authRespAtomicTy (embedTy ckSendStTy)) shA).denote}
    (htv' : GMem pqAuthPrimIface HonestPrimAnsR
      (wireEval (rawPrimLift1 (ckSendLegSendHC S K_on K_ro opk)) (.cons ((sCk, xv), sSh) .nil)) tv) :
    tv = ((.inl (), (sCk.1, sCk.2.1, sCk.2.2.1 + 1, sCk.2.2.2.1, sCk.2.2.2.2)), sSh) := by
  unfold ckSendLegSendHC at htv'
  iterate 11 replace htv' := gmem_wireEval_let htv'
  rcases gmem_wireEval_ite htv' with hA | hB
  · exact gmem_wireEval_ret hA
  · obtain ⟨p?, hp?, hk⟩ := gmem_wireEval_bind hB
    have hNone := prepareAuthM5SendHC_hon_neLen_of_mem true S K_on K_ro opk _ _ _ _ hp?.val hm
    subst hNone; exact gmem_wireEval_ret (gmem_wireEval_caseOpt_none hk rfl)

end IrredCkSendNeLen

private theorem ckSend_noQInit (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :
    compQPred (fun _ => false) (reSampC (ckFlavor.sampFn w hw) (ckPackCfg.canonC (ckPackCfg.initClamp (ckSendKindInitCH S b)))) = true := by
  krfl

private theorem ckSendKindHandleCH_eq (S : Setup) (F : AuthKindFuels) :
    ckSendKindHandleCH S F =
      sendDispatchC primMode (X := .prod (PB 32) (PB 32)) S F (ckSendArm_sendH S F) (ckSendArm_recvH S F) := rfl

private abbrev ckSendCfg : SendArmCfg :=
  ⟨.prod (PB 32) (PB 32), fun _ => (b32, b32), ckExtra_toNext, ckShadowW_toNext, ckShadowH_toNext,
    ckStHW_leShift, ckStHW_noM, ckStHW_capsOk, ckStHH_leShift, ckStHH_capsOk, ckSt_natLeB⟩

private theorem ckSend_handle_dom (S : Setup) {b w n k} (hs : UnboundedAuthSide S b w n) (hk : k < b.q_total)
    {s : ckSendShadowStHTy.denote}
    (hS : AbsVal.Sat pqBaseAbs w ckSendShadowStHTy (RShp.toAbsVal 0 0 (prfN0 b k) _ (ckStHW n0N)) s)
    (t : AuthQuery S) (hq : ((authGame S).encQ t).length ≤ n) :
    CompOkAt ckFlavor.I w ckPackCfg.rawAns ckPackCfg.domQ (ckPackCfg.siteD w)
      (ckSendKindHandleCH S (AuthKindFuels.ofBudget S b)) (.cons s (.cons ((authCodec S).qenc t) .nil))
      (prfDomPost w b k ckStHW t) (prfDomWork b n (m5CkSendSplitNums S b).cOn (m5CkSendSplitNums S b).cOff t) := by
  rw [ckSendKindHandleCH_eq]; dsimp only [ckPackCfg, ckFlavor]
  let F := AuthKindFuels.ofBudget S b
  exact send_handle_raw_dom primMode ckSendCfg hs hk (cOnNum := (m5CkSendSplitNums S b).cOn)
    (cOffNum := (m5CkSendSplitNums S b).cOff) (by rw [m5CkSendSplitNums_cOn]; omega)
    (by rw [m5CkSendSplitNums_cOff]) (ckSendArm_sendH S F) (ckSendArm_recvH S F) s t hq hS
    (fun opk xv hCtx hN hFs hFq hFxv hxv =>
      sendLeg_dom primMode hCtx hN (.prod (B 32) (B 32)) (fun _ => (b32, b32)) tlAuthPrim sendShW
        (ckSendLegSendHC S F.K_on F.K_ro opk) (eval_ckSendSend_dom S F.K_on F.K_ro opk)
        (capsOk_ckSendSend S F opk).1 (tagsSmall_prf (by clear * - hN; omega) opk).2.1
        (lits_ckSendSend S F.K_on F.K_ro opk) (syncCkSendShadowRespC F.K_cap .v0 (.snd .v2))
        (syncCkSendShadowRespC_eq F.K_cap .v0 (.snd .v2)) xv s ((authCodec S).qenc t) hFxv hFs hFq hxv hS
        (by clear * -; omega))
    (fun opk xv hCtx hN hFs hFq hFxv hxv => by
      rcases s with ⟨⟨sCk, sAvl⟩, sSh⟩
      have hRecvC := cert_prim_dom1 hCtx (Nat.zero_le _) (eval_ckSendRecv_dom S F.K_on F.K_ro opk)
        (capsOk_ckSendRecv S F opk).1 (tagsSmall_prf (by clear * - hN; omega) opk).2.2.1
        (compNatLitsOk_of_leBI _ rfl hN _ (lits_ckSendRecv S F.K_on F.K_ro opk))
        (.cons ((sCk.2.2.2.2, xv), sSh) .nil) ⟨⟨⟨hFs.1.1.2.2.2.2, hFxv⟩, hFs.2⟩, trivial⟩
        ⟨⟨⟨hS.1.1.2.2.2.2, hxv⟩, hS.2⟩, trivial⟩
        (P := fun p => AbsVal.Sat pqBaseAbs w (.prod authRespAtomicTy authM5AtomicTy)
            (RShp.toAbsVal 0 0 (prfN0 b k) _ (prfRespOnOutW, prfM5StShpW nNext)) p.1 ∧
          AbsVal.Sat pqBaseAbs w shA (RShp.toAbsVal 0 0 (prfN0 b k) _ (prfIdealShpW nNext)) p.2)
        (fun _ h => h) (cap := 2600000000 + 900000000 * F.K_on + 200000 * F.K_ro) (by dsimp only [F]; clear * -; omega)
      dsimp only [primMode]; unfold ckSendArm_recvH
      refine compOkAt_mono (compOkAt_shadowBindC
        (liftM5Comp1 tlAuthPrim (ckSendLegRecvHC S F.K_on F.K_ro opk) (.pair (.pair (ckAtomMstE (.fst .v1)) .v0) .v2))
        (.bind (syncM5ShadowRespC F.K_cap .v0 (.snd .v2))
          (.ret (.pair (.fst .v0) (ckAtomRebuildShadowE (.fst .v3) (.snd .v0)))))
        xv (sCk, sAvl) sSh (.cons ((authCodec S).qenc t) .nil)
        (P1 := fun tv sh' => AbsVal.Sat pqBaseAbs w (.prod authRespAtomicTy authM5AtomicTy)
            (RShp.toAbsVal 0 0 (prfN0 b k) _ (prfRespOnOutW, prfM5StShpW nNext)) tv ∧
          AbsVal.Sat pqBaseAbs w shA (RShp.toAbsVal 0 0 (prfN0 b k) _ (prfIdealShpW nNext)) sh')
        (P2 := fun r1 s1 sh1 => AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal 0 0 (prfN0 b k) _ prfRespOnOutW) r1 ∧
          AbsVal.Sat pqBaseAbs w ckSendShadowStTy (RShp.toAbsVal 0 0 (prfN0 b k) _ (ckShadowStW nNext)) s1 ∧
          AbsVal.Sat pqBaseAbs w shA (RShp.toAbsVal 0 0 (prfN0 b k) _ (prfIdealShpW nNext)) sh1)
        (w1 := 2600000000 + 900000000 * F.K_on + 200000 * F.K_ro)
        (w2 := 1000000 + 25000000 * (2 * bits F.K_cap + 2)) ⟨hFxv, hFs, hFq, trivial⟩
        (compOkAt_liftM5Comp1_raw tlAuthPrim (ckSendLegRecvHC S F.K_on F.K_ro opk)
          (.pair (.pair (ckAtomMstE (.fst .v1)) .v0) .v2)
          (.cons xv (.cons (sCk, sAvl) (.cons sSh (.cons ((authCodec S).qenc t) .nil))))
          ⟨hFxv, hFs.1, hFs.2, hFq, trivial⟩ ⟨⟨trivial, trivial⟩, trivial⟩ rfl hRecvC)
        fun tv sh' hftv _ htv => compOkAt_mono
          (compOkAt_bind (w1 := 1000000 + 25000000 * (2 * bits F.K_cap + 2)) (w2 := 0)
            ⟨hftv, hFxv, hFs.1, hFq, trivial⟩
            (compOkAt_syncM5ShadowRespC_dom primMode hCtx hN
              (.cons tv (.cons xv (.cons (t := ckSendShadowStTy) (sCk, sAvl) (.cons ((authCodec S).qenc t) .nil))))
              ⟨hftv, hFxv, hFs.1, hFq, trivial⟩ .v0 (.snd .v2) trivial trivial rfl rfl htv.1 hS.1.2)
            fun p _ hp => compOkAt_ret (cap := 0) ⟨trivial, ⟨⟨trivial, trivial, trivial, trivial, trivial⟩, trivial⟩⟩
              ⟨hp.1, ⟨⟨trivial, sat_rshp_toNext (M := 0) nat_toNext hS.1.1.2.1,
                sat_rshp_toNext (M := 0) nat_toNext hS.1.1.2.2.1, hS.1.1.2.2.2.1, hp.2.1⟩, hp.2.2⟩, htv.2⟩ (by rfl))
          (fun _ h => h) (by clear * -; omega))
        (fun _ h => h) (by dsimp only [F]; clear * -; omega))

private theorem ckSend_handle_short (S : Setup) {b w n k} (hs : UnboundedAuthSide S b w n) (hk : k < b.q_total)
    {s : ckSendShadowStHTy.denote}
    (hS : AbsVal.Sat pqBaseAbs w ckSendShadowStHTy (RShp.toAbsVal 0 0 (prfN0 b k) _ (ckStHW n0N)) s)
    (t : AuthQuery S) (hq : ((authGame S).encQ t).length ≤ n) :
    compQFit ckPackCfg.shortAns ckPackCfg.shortQ
      (ckSendKindHandleCH S (AuthKindFuels.ofBudget S b)) (.cons s (.cons ((authCodec S).qenc t) .nil)) := by
  rw [ckSendKindHandleCH_eq]; dsimp only [ckPackCfg]
  let F := AuthKindFuels.ofBudget S b
  exact send_handle_raw_short primMode ckSendCfg hs hk (ckSendArm_sendH S F) (ckSendArm_recvH S F) s t hq hS
    (fun opk xv hCtx hN hFs hFxv hxv => by
      rcases s with ⟨⟨sCk, sAvl⟩, sSh⟩
      have hQ := compQFit_of_embedPrim_mk_short (rawPrimLift1 (ckSendLegSendHC S F.K_on F.K_ro opk))
        (cert_mk_short1 hCtx (Nat.zero_le _) (eval_ckSendSend_short S F.K_on F.K_ro opk)
          (capsOk_ckSendSend S F opk).2 (tagsSmall_prf (by clear * - hN; omega) opk).2.1
          (compNatLitsOk_of_leBI _ rfl hN _ (by rw [rawMkPrimLift1, compLitsLeBI_embedPrim]; exact lits_ckSendSend S F.K_on F.K_ro opk))
          (.cons ((sCk, xv), sSh) .nil) ⟨⟨⟨hFs.1.1, hFxv⟩, hFs.2⟩, trivial⟩ ⟨⟨⟨hS.1.1, hxv⟩, hS.2⟩, trivial⟩)
      exact compQFit_shadowBindC_gen (liftM5Comp1 tlAuthPrim (ckSendLegSendHC S F.K_on F.K_ro opk) (.pair (.pair (.fst .v1) .v0) .v2))
        (syncCkSendShadowRespC F.K_cap .v0 (.snd .v2)) xv (sCk, sAvl) sSh (.cons ((authCodec S).qenc t) .nil)
        (compQFit_liftM5Comp1_gen tlAuthPrim (ckSendLegSendHC S F.K_on F.K_ro opk) _ _ hQ)
        fun _ => ⟨trivial, fun _ _ => ⟨compQFit_syncRoBoth_noQ F.K_cap _ _ _ _, fun _ _ => trivial⟩⟩)
    (fun opk xv hCtx hN hFs hFxv hxv => by
      rcases s with ⟨⟨sCk, sAvl⟩, sSh⟩
      have hQ : compQFit pqPrimShortRawAns AuShortPTag (rawPrimLift1 (ckSendLegRecvHC S F.K_on F.K_ro opk))
          (.cons ((sCk.2.2.2.2, xv), sSh) .nil) := by
        by_cases h32 : xv.2.2.2.1.1.length = 32 ∧ xv.2.2.2.1.2.1.length = 32 ∧ xv.2.2.2.2.1.length = 32
        · exact compQFit_of_embedPrim_mk_short (rawPrimLift1 (ckSendLegRecvHC S F.K_on F.K_ro opk))
            (cert_mk_short1 hCtx (Nat.zero_le _) (eval_ckSendRecv_short32 S F.K_on F.K_ro opk)
              (capsOk_ckSendRecv S F opk).2 (tagsSmall_prf (by clear * - hN; omega) opk).2.2.1
              (compNatLitsOk_of_leBI _ rfl hN _ (by rw [rawMkPrimLift1, compLitsLeBI_embedPrim]; exact lits_ckSendRecv S F.K_on F.K_ro opk))
              (.cons ((sCk.2.2.2.2, xv), sSh) .nil) ⟨⟨⟨hFs.1.1.2.2.2.2, hFxv⟩, hFs.2⟩, trivial⟩
              ⟨⟨⟨hS.1.1.2.2.2.2, recvShLen32_sat hxv h32.1 h32.2.1 h32.2.2⟩, hS.2⟩, trivial⟩)
        · exact ckSendRecv_short_ne32 S F.K_on F.K_ro opk sCk.2.2.2.2 xv sSh h32
      exact compQFit_shadowBindC_gen (liftM5Comp1 tlAuthPrim (ckSendLegRecvHC S F.K_on F.K_ro opk) (.pair (.pair (ckAtomMstE (.fst .v1)) .v0) .v2))
        (.bind (syncM5ShadowRespC F.K_cap .v0 (.snd .v2)) (.ret (.pair (.fst .v0) (ckAtomRebuildShadowE (.fst .v3) (.snd .v0)))))
        xv (sCk, sAvl) sSh (.cons ((authCodec S).qenc t) .nil)
        (compQFit_liftM5Comp1_gen tlAuthPrim (ckSendLegRecvHC S F.K_on F.K_ro opk) _ _ hQ)
        fun _ => ⟨⟨trivial, fun _ _ => ⟨compQFit_syncRoBoth_noQ F.K_cap _ _ _ _, fun _ _ => trivial⟩⟩, fun _ _ => trivial⟩)

private theorem ckSend_recvArm_hon (S : Setup) {b w n c} (hs : UnboundedAuthSide S b w n) (hsum : c < b.q_total)
    (opk : Bool) (msg : PreKeyMsg) (xv : authRecvQAtomicTy.denote) (s : ckSendShadowStHTy.denote)
    (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ n)
    (hCtx : RegimeCtx w (n / 18) (prfN0 b c) (AuthKindFuels.ofBudget S b)) (hN : 4096 ≤ prfN0 b c)
    (hS : AbsVal.Sat pqBaseAbs w ckSendShadowStHTy (RShp.toAbsVal (n / 18) 0 (prfN0 b c) _ (ckStHH n0N)) s)
    (hFs : ValFitsW w sEnc ckSendShadowStHTy s) (hFq : ValFitsW w sEnc (authCodec S).Q ((authCodec S).qenc t))
    (hP : RecvHonPrem b w n c t msg xv) {v : (Ty.prod (authCodec S).R ckSendShadowStHTy).denote}
    (hv : GMem pqAuthPrimIface HonestPrimAnsR
      (wireEval (ckSendArm_recvH S (AuthKindFuels.ofBudget S b) opk) (.cons xv (.cons s (.cons ((authCodec S).qenc t) .nil)))) v) :
    PrfHonPost w n ckStHH t v := by
  let F := AuthKindFuels.ofBudget S b
  rcases s with ⟨⟨sCk, sAvl⟩, sSh⟩; unfold ckSendArm_recvH at hv
  obtain ⟨tv, htv, hp, hvSh⟩ := gmem_shadowBindC
    (liftM5Comp1 tlAuthPrim (ckSendLegRecvHC S F.K_on F.K_ro opk) (.pair (.pair (ckAtomMstE (.fst .v1)) .v0) .v2))
    (.bind (syncM5ShadowRespC (I := pqAuthPrimIface) F.K_cap .v0 (.snd .v2))
      (.ret (.pair (.fst .v0) (ckAtomRebuildShadowE (.fst .v3) (.snd .v0)))))
    xv (sCk, sAvl) sSh (.cons ((authCodec S).qenc t) .nil) hv
  have htv' := gmem_liftM5Comp1 tlAuthPrim (ckSendLegRecvHC S F.K_on F.K_ro opk) _ _ htv
  have hCaps := CapsBox.mk (capsOk_ckSendRecv S F opk).1
  obtain ⟨hRlen, hFtv1, hResS, hSh'⟩ := prf_recv_hon_core primMode hs hsum (F := F) rfl
    (stPT := authM5StateTy) (resPT := RSM5) (prfM5StShpH n0N)
    (RShp.join authRespAtomicTy prfRespOnOutW (respRecvOutH S), prfM5StShpH nNext)
    (respRecvOutH S, prfM5StShpH nNext) (respRecvShortKemOutH S, prfM5StShpH nNext)
    Prod.fst (fun h => h.1) (fun h => h.1)
    (rawPrimLift1 (ckSendLegRecvHC S F.K_on F.K_ro opk))
    (eval_ckSendRecv_honSt S F.K_on F.K_ro opk) (eval_ckSendRecv_hon S F.K_on F.K_ro opk)
    (eval_ckSendRecv_shortKem S F.K_on F.K_ro opk) hCaps
    (tagsSmall_prf (by clear * - hN; omega) opk).2.2.1 (lits_ckSendRecv S F.K_on F.K_ro opk)
    t ht msg xv sCk.2.2.2.2 sSh ⟨⟨⟨hFs.1.1.2.2.2.2, hP.2.2.2.2.2⟩, hFs.2⟩, trivial⟩
    hS.1.1.2.2.2.2 hS.2 hP (by krfl) htv'
  obtain ⟨q, hq', hp⟩ := gmem_wireEval_bind hp
  have hpEq := gmem_wireEval_ret hp
  obtain ⟨hq1, hq2, hSync⟩ := gmem_syncM5ShadowRespC_hon primMode hCtx hN
    (.cons tv.1 (.cons xv (.cons (t := ckSendShadowStTy) (sCk, sAvl) (.cons ((authCodec S).qenc t) .nil))))
    ⟨hFtv1, hP.2.2.2.2.2, hFs.1, hFq, trivial⟩ .v0 (.snd .v2) trivial trivial hResS.2 hS.1.2 hq'
  have hv1 : v.1 = q.1 := congrArg Prod.fst hpEq
  have hv21 : v.2.1 = ((sCk.1, sCk.2.1, sCk.2.2.1, sCk.2.2.2.1, q.2.1), q.2.2) := congrArg Prod.snd hpEq
  exact ⟨hv1.symm ▸ hq1.symm ▸ hRlen, ⟨prfN0 b (c + 1), sat_rshp_step ckStHH_leShift (prfN0_step b c)
    ⟨hv21.symm ▸ ⟨⟨trivial, sat_rshp_toNext (M := n / 18) nat_toNext hS.1.1.2.1,
      sat_rshp_toNext (M := n / 18) nat_toNext hS.1.1.2.2.1, hS.1.1.2.2.2.1, hq2.symm ▸ hResS.2⟩, hSync⟩,
      hvSh.symm ▸ hSh'⟩⟩⟩

private theorem ckSend_handle_hon (S : Setup) {b w n c} (hs : UnboundedAuthSide S b w n) (hsum : c < b.q_total)
    {s : ckSendShadowStHTy.denote}
    (hR : AbsVal.Sat pqBaseAbs w ckSendShadowStHTy (RShp.toAbsVal 0 0 (prfN0 b c) _ (ckStHW n0N)) s)
    (hH : ∃ N1, AbsVal.Sat pqBaseAbs w ckSendShadowStHTy (RShp.toAbsVal (n / 18) 0 N1 _ (ckStHH n0N)) s)
    (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ n) :
    ∀ v ∈ gsupp ckFlavor.I ckFlavor.HonAnsR
      (wireEval (ckSendKindHandleCH S (AuthKindFuels.ofBudget S b)) (.cons s (.cons ((authCodec S).qenc t) .nil))),
      PrfHonPost w n ckStHH t v := by
  rw [ckSendKindHandleCH_eq]; dsimp only [ckFlavor]
  let F := AuthKindFuels.ofBudget S b
  exact send_handle_raw_hon primMode ckSendCfg hs hsum (ckSendArm_sendH S F) (ckSendArm_recvH S F) s t ht hR hH
    (fun opk xv hS hFs hFq hxvH hFxv v hv => by
      rcases s with ⟨⟨sCk, sAvl⟩, sSh⟩; unfold ckSendArm_sendH at hv
      obtain ⟨tv, htv, hp, hvSh⟩ := gmem_shadowBindC
        (liftM5Comp1 tlAuthPrim (ckSendLegSendHC S F.K_on F.K_ro opk) (.pair (.pair (.fst .v1) .v0) .v2))
        (syncCkSendShadowRespC F.K_cap .v0 (.snd .v2)) xv (sCk, sAvl) sSh (.cons ((authCodec S).qenc t) .nil) hv
      rw [syncCkSendShadowRespC_eq] at hp
      have htv' := gmem_liftM5Comp1 tlAuthPrim (ckSendLegSendHC S F.K_on F.K_ro opk) _ _ htv
      have hCaps := CapsBox.mk (capsOk_ckSendSend S F opk).1
      exact sendLegSend_hon primMode hs hsum (F := F) rfl (X := .prod (PB 32) (PB 32)) (xS := fun _ => (b32, b32)) ckExtra_toNext ckStHH_leShift (by krfl)
        (rawPrimLift1 (ckSendLegSendHC S F.K_on F.K_ro opk)) (eval_ckSendSend_hon S F.K_on F.K_ro opk)
        hCaps (lits_ckSendSend S F.K_on F.K_ro opk) t xv sCk sAvl sSh hS hFs hFq hFxv hxvH
        (fun hm _ htv'' => ckSendLegSendHC_hon_neLen S F.K_on F.K_ro opk sCk xv sSh hm htv'') htv' hp hvSh)
    (fun opk msg xv hCtx hN hS hFs hFq hP _ hv => ckSend_recvArm_hon S hs hsum opk msg xv s t ht hCtx hN hS hFs hFq hP hv)

/-- Dynamic shape, `exactX`, and honest-run bundle for Audit-M5 Arm 5 (`ckSend`). -/
noncomputable def m5CkSendShape (S : Setup) :
    M5PrfShapePack ckFlavor S (canonM5CkSendR S) (m5CkSendSplitNums S) :=
  mkPrfShapePack ckFlavor ckPackCfg S (ckSendKindInitCH S)
    (fun b => ckSendKindHandleCH S (AuthKindFuels.ofBudget S b))
    (fun b => ckSendKindFinishCH S (AuthKindFuels.ofBudget S b)) (m5CkSendSplitNums S)
    ckStHW ckStHH ckStHW_capsOk (ckSendH_pqAuthMFOpB S) (ckSend_inRange_all S) (ckSend_noQInit S)
    (fun {b w n} hs x => by
      have hCtx := prf_ctx hs (M := 0) (k := 0) (Nat.zero_le _) (Nat.zero_le _)
      have hN : 4096 ≤ prfN0 b 0 := (by decide : 4096 ≤ 2 ^ 32).trans (prfN0_ge32 b 0)
      have hx' := ck_pbPair32_take_sat (w := w) (M := 0) (N0 := prfN0 b 0) x
      have hFx' := valFitsW_of_sat_rshp hCtx (by krfl) hx'
      exact prfInitWrap_send hCtx (Nat.zero_le _) hN rfl (ckStShpW n0N) (prfIdealShpW n0N) _ _ hFx'
        (cert_prim_dom1 hCtx (Nat.zero_le _) (eval_ckSendInit_dom S b.q_total) trivial trivial
          (lits_ckSendInit S (by have := prfN0_ge_three_q b; omega))
          (.cons (t := .prod (PB 32) (PB 32)) (x.1.take 32, x.2.take 32) .nil) ⟨hFx', trivial⟩ ⟨hx', trivial⟩
          (fun _ h => h.2) (cap := 60000) (by omega)))
    (fun {_ _ _ _} hs hk {_} hS t hq => ckSend_handle_dom S hs hk hS t hq)
    (fun {_ _ _ _} hs hk {_} hS t hq => ckSend_handle_short S hs hk hS t hq)
    (fun {b w n c} hs hc {s} hS bv => by
      rcases s with ⟨⟨sCk, sAvl⟩, sSh⟩
      have hFs := valFitsW_of_sat_rshp (prf_ctx hs (M := 0) (k := c) (Nat.zero_le _) (by omega)) ckStHW_capsOk hS
      dsimp only [ckSendKindFinishCH]; rw [shadowFstC_ckSendFinish]
      exact sendFinish_raw primMode hs hc (X := .prod (PB 32) (PB 32)) (xS := fun _ => (b32, b32)) sCk sAvl sSh bv hFs hS)
    (fun {b w n} hs x => by
      have hCtx := prf_ctx hs (M := n / 18) (k := 0) (prf_n_div18_le hs).2 (Nat.zero_le _)
      have hN : 4096 ≤ prfN0 b 0 := (by decide : 4096 ≤ 2 ^ 32).trans (prfN0_ge32 b 0)
      have hx' := ck_pbPair32_take_sat (w := w) (M := n / 18) (N0 := prfN0 b 0) x
      have hFx' := valFitsW_of_sat_rshp hCtx (by krfl) hx'
      obtain ⟨c1, hLeg⟩ := cert_prim_hon1 hCtx (eval_ckSendInit_hon S b.q_total) trivial trivial
        (lits_ckSendInit S (by have := prfN0_ge_three_q b; omega))
        (.cons (t := .prod (PB 32) (PB 32)) (x.1.take 32, x.2.take 32) .nil) ⟨hFx', trivial⟩ ⟨hx', trivial⟩
      exact ⟨c1 + 700000, prfInitWrap_send hCtx (prf_n_div18_le hs).1 hN rfl (ckStShpH n0N) (prfIdealShpH n0N) _ _ hFx'
        (compOkAt_mono hLeg (fun _ h => h.2) le_rfl)⟩)
    (fun {_ _ _ _} hs hsum {_} hR hH t ht => ckSend_handle_hon S hs hsum hR hH t ht)

end ArmCkSend

section ArmMkSend

private theorem mkStHW_leShift : RShp.leShift 1560 mkSendShadowStHTy (mkStHW nNext) (mkStHW n0N) = true := by krfl
private theorem mkStHW_noM : RShp.noM mkSendShadowStHTy (mkStHW n0N) = true := by krfl
private theorem mkStHW_capsOk : RShp.capsOk mkSendShadowStHTy (mkStHW n0N) = true := by krfl
private theorem mkStHH_leShift : RShp.leShift 1560 mkSendShadowStHTy (mkStHH nNext) (mkStHH n0N) = true := by krfl
private theorem mkStHH_capsOk : RShp.capsOk mkSendShadowStHTy (mkStHH n0N) = true := by krfl
private theorem mkSt_natLeB : rshpNatLeB mkSendShadowStHTy (mkStHW n0N) (mkStHH n0N) = true := by krfl
private theorem mkShadowW_toNext : RShp.le mkSendShadowStTy (mkShadowStW n0N) (mkShadowStW nNext) = true := by krfl
private theorem mkShadowH_toNext : RShp.le mkSendShadowStTy (mkShadowStH n0N) (mkShadowStH nNext) = true := by krfl
private theorem mkSlots_toNext :
    RShp.le mkSlotX (n0N, (sidShp, n0N)) (nNext, (sidShp, nNext)) = true := by krfl

private theorem syncMkSendShadowRespC_eq (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (rsE : Expr pqAtomicOps Γ (.prod authRespAtomicTy (embedTy mkSendStTy)))
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy) :
    syncMkSendShadowRespC cap rsE roBothE =
      syncSendShadowRespC mkMode (X := mkSlotX) cap rsE roBothE := rfl

private theorem shadowFstC_mkSendFinish (S : Setup) (F : AuthKindFuels) :
    shadowFstC (sh := shA) (mkSendKindFinishC S F) =
      shadowFstC (sh := shA) (sendFinishC mkMode (X := mkSlotX) S F) := rfl

section IrredMkSendNeLen
attribute [local irreducible] prepareAuthM5SendHC

private theorem mkSendLegSendHC_hon_neLen (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    (sMk : (embedTy mkSendStTy).denote) (xv : authSendQAtomicTy.denote) (sSh : shA.denote)
    (hm : xv.2.2.2.1.length ≠ xv.2.2.2.2.length)
    {tv : (Ty.prod (Ty.prod authRespAtomicTy (embedTy mkSendStTy)) shA).denote}
    (htv' : GMem pqPrfMkIface HonestMkAnsR
      (wireEval (rawMkLift1 (mkSendLegSendHC S K_on K_ro opk)) (.cons ((sMk, xv), sSh) .nil)) tv) :
    tv = ((.inl (), (sMk.1, sMk.2.1, sMk.2.2.1 + 1, sMk.2.2.2.1, sMk.2.2.2.2)), sSh) := by
  unfold mkSendLegSendHC at htv'
  iterate 11 replace htv' := gmem_wireEval_let htv'
  rcases gmem_wireEval_ite htv' with hA | hB
  · exact gmem_wireEval_ret hA
  · obtain ⟨p?, hp?, hk⟩ := gmem_wireEval_bind hB
    have hNone := prepareAuthM5SendHC_honMk_neLen_of_mem true S K_on K_ro opk _ _ _ _ hp?.val hm
    subst hNone; exact gmem_wireEval_ret (gmem_wireEval_caseOpt_none hk rfl)

end IrredMkSendNeLen

private theorem mkSend_noQInit (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :
    compQPred (fun _ => false) (reSampC (mkFlavor.sampFn w hw) (mkPackCfg.canonC (mkPackCfg.initClamp (mkSendKindInitCH S b)))) = true := by
  krfl

private theorem mkSendKindHandleCH_eq (S : Setup) (F : AuthKindFuels) :
    mkSendKindHandleCH S F =
      sendDispatchC mkMode (X := mkSlotX) S F (mkSendArm_sendH S F) (mkSendArm_recvH S F) := rfl

private abbrev mkSendCfg : SendArmCfg :=
  ⟨mkSlotX, fun nL => (nL, (sidShp, nL)), mkSlots_toNext, mkShadowW_toNext, mkShadowH_toNext,
    mkStHW_leShift, mkStHW_noM, mkStHW_capsOk, mkStHH_leShift, mkStHH_capsOk, mkSt_natLeB⟩

private theorem mkSend_handle_dom (S : Setup) {b w n k} (hs : UnboundedAuthSide S b w n) (hk : k < b.q_total)
    {s : mkSendShadowStHTy.denote}
    (hS : AbsVal.Sat pqBaseAbs w mkSendShadowStHTy (RShp.toAbsVal 0 0 (prfN0 b k) _ (mkStHW n0N)) s)
    (t : AuthQuery S) (hq : ((authGame S).encQ t).length ≤ n) :
    CompOkAt mkFlavor.I w mkPackCfg.rawAns mkPackCfg.domQ (mkPackCfg.siteD w)
      (mkSendKindHandleCH S (AuthKindFuels.ofBudget S b)) (.cons s (.cons ((authCodec S).qenc t) .nil))
      (prfDomPost w b k mkStHW t) (prfDomWork b n (m5MkSendSplitNums S b).cOn (m5MkSendSplitNums S b).cOff t) := by
  rw [mkSendKindHandleCH_eq]; dsimp only [mkPackCfg, mkFlavor]
  let F := AuthKindFuels.ofBudget S b
  exact send_handle_raw_dom mkMode mkSendCfg hs hk (cOnNum := (m5MkSendSplitNums S b).cOn)
    (cOffNum := (m5MkSendSplitNums S b).cOff) (by rw [m5MkSendSplitNums_cOn]; omega)
    (by rw [m5MkSendSplitNums_cOff]) (mkSendArm_sendH S F) (mkSendArm_recvH S F) s t hq hS
    (fun opk xv hCtx hN hFs hFq hFxv hxv =>
      sendLeg_dom mkMode hCtx hN slotOfSidTy (fun nL => (nL, (sidShp, nL))) tlPrfMk sendShW
        (mkSendLegSendHC S F.K_on F.K_ro opk) (eval_mkSendSend_dom S F.K_on F.K_ro opk)
        (capsOk_mkSendSend S F opk) (tagsSmall_prf (by clear * - hN; omega) opk).2.1
        (lits_mkSendSend S F.K_on F.K_ro opk) (syncMkSendShadowRespC F.K_cap .v0 (.snd .v2))
        (syncMkSendShadowRespC_eq F.K_cap .v0 (.snd .v2)) xv s ((authCodec S).qenc t) hFxv hFs hFq hxv hS
        (by clear * -; omega))
    (fun opk xv hCtx hN hFs hFq hFxv hxv =>
      sendLeg_dom mkMode hCtx hN slotOfSidTy (fun nL => (nL, (sidShp, nL))) tlPrfMk recvShW
        (mkSendLegRecvHC S F.K_on F.K_ro opk) (eval_mkSendRecv_dom S F.K_on F.K_ro opk)
        (capsOk_mkSendRecv S F opk) (tagsSmall_prf (by clear * - hN; omega) opk).2.2.2.1
        (lits_mkSendRecv S F.K_on F.K_ro opk) (syncMkSendShadowRespC F.K_cap .v0 (.snd .v2))
        (syncMkSendShadowRespC_eq F.K_cap .v0 (.snd .v2)) xv s ((authCodec S).qenc t) hFxv hFs hFq hxv hS
        (by clear * -; omega))

private theorem mkSend_handle_short (S : Setup) {b w n k} (hs : UnboundedAuthSide S b w n) (hk : k < b.q_total)
    {s : mkSendShadowStHTy.denote}
    (hS : AbsVal.Sat pqBaseAbs w mkSendShadowStHTy (RShp.toAbsVal 0 0 (prfN0 b k) _ (mkStHW n0N)) s)
    (t : AuthQuery S) (hq : ((authGame S).encQ t).length ≤ n) :
    compQFit mkPackCfg.shortAns mkPackCfg.shortQ
      (mkSendKindHandleCH S (AuthKindFuels.ofBudget S b)) (.cons s (.cons ((authCodec S).qenc t) .nil)) := by
  rw [mkSendKindHandleCH_eq]; dsimp only [mkPackCfg]
  let F := AuthKindFuels.ofBudget S b
  have hSyncNoQ : ∀ {Γ : List (Ty pqAtomicSig)} (rsE : Expr pqAtomicOps Γ (.prod authRespAtomicTy (embedTy mkSendStTy)))
      (avlE : Expr pqAtomicOps Γ roBothAvlTy) (ρ : Env Γ),
      compQFit pqMkShortRawAns AuMkShortDom (syncMkSendShadowRespC F.K_cap rsE avlE) ρ :=
    fun _ _ _ => ⟨trivial, fun _ _ => ⟨compQFit_syncRoBoth_noQ F.K_cap _ _ _ _, fun _ _ => trivial⟩⟩
  exact send_handle_raw_short mkMode mkSendCfg hs hk (mkSendArm_sendH S F) (mkSendArm_recvH S F) s t hq hS
    (fun opk xv hCtx hN hFs hFxv hxv => by
      rcases s with ⟨⟨sMk, sAvl⟩, sSh⟩
      have hSendQ := cert_mk_short1 hCtx (Nat.zero_le _) (eval_mkSendSend_short S F.K_on F.K_ro opk)
        (capsOk_mkSendSend S F opk) (tagsSmall_prf (by clear * - hN; omega) opk).2.1
        (compNatLitsOk_of_leBI _ rfl hN _ (lits_mkSendSend S F.K_on F.K_ro opk))
        (.cons ((sMk, xv), sSh) .nil) ⟨⟨⟨hFs.1.1, hFxv⟩, hFs.2⟩, trivial⟩ ⟨⟨⟨hS.1.1, hxv⟩, hS.2⟩, trivial⟩
      exact compQFit_shadowBindC_gen (liftM5Comp1 tlPrfMk (mkSendLegSendHC S F.K_on F.K_ro opk) (.pair (.pair (.fst .v1) .v0) .v2))
        (syncMkSendShadowRespC F.K_cap .v0 (.snd .v2)) xv (sMk, sAvl) sSh (.cons ((authCodec S).qenc t) .nil)
        (compQFit_liftM5Comp1_gen tlPrfMk (mkSendLegSendHC S F.K_on F.K_ro opk) _ _ hSendQ) (fun _ => hSyncNoQ _ _ _))
    (fun opk xv hCtx hN hFs hFxv hxv => by
      rcases s with ⟨⟨sMk, sAvl⟩, sSh⟩
      have hRecvQ : compQFit pqMkShortRawAns AuMkShortDom (rawMkLift1 (mkSendLegRecvHC S F.K_on F.K_ro opk))
          (.cons ((sMk, xv), sSh) .nil) := by
        by_cases h32 : xv.2.2.2.1.1.length = 32 ∧ xv.2.2.2.1.2.1.length = 32 ∧ xv.2.2.2.2.1.length = 32
        · exact cert_mk_short1 hCtx (Nat.zero_le _) (eval_mkSendRecv_short32 S F.K_on F.K_ro opk)
            (capsOk_mkSendRecv S F opk) (tagsSmall_prf (by clear * - hN; omega) opk).2.2.2.1
            (compNatLitsOk_of_leBI _ rfl hN _ (lits_mkSendRecv S F.K_on F.K_ro opk))
            (.cons ((sMk, xv), sSh) .nil) ⟨⟨⟨hFs.1.1, hFxv⟩, hFs.2⟩, trivial⟩
            ⟨⟨⟨hS.1.1, recvShLen32_sat hxv h32.1 h32.2.1 h32.2.2⟩, hS.2⟩, trivial⟩
        · unfold mkSendLegRecvHC
          exact shortMkOK_letV (shortMkOK_letV (shortMkOK_letV (shortMkOK_letV
            (shortMkOK_letV (shortMkOK_letV (shortMkOK_letV (shortMkOK_letV
            (shortMkOK_bind_prim_none (prepareAuthM5RecvHC_short_ne32 true S F.K_on opk _ _ _ _ h32) shortMkOK_ret))))))))
      exact compQFit_shadowBindC_gen (liftM5Comp1 tlPrfMk (mkSendLegRecvHC S F.K_on F.K_ro opk) (.pair (.pair (.fst .v1) .v0) .v2))
        (syncMkSendShadowRespC F.K_cap .v0 (.snd .v2)) xv (sMk, sAvl) sSh (.cons ((authCodec S).qenc t) .nil)
        (compQFit_liftM5Comp1_gen tlPrfMk (mkSendLegRecvHC S F.K_on F.K_ro opk) _ _ hRecvQ) (fun _ => hSyncNoQ _ _ _))

private theorem mkSend_recvArm_hon (S : Setup) {b w n c} (hs : UnboundedAuthSide S b w n) (hsum : c < b.q_total)
    (opk : Bool) (msg : PreKeyMsg) (xv : authRecvQAtomicTy.denote) (s : mkSendShadowStHTy.denote)
    (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ n)
    (hCtx : RegimeCtx w (n / 18) (prfN0 b c) (AuthKindFuels.ofBudget S b)) (hN : 4096 ≤ prfN0 b c)
    (hS : AbsVal.Sat pqBaseAbs w mkSendShadowStHTy (RShp.toAbsVal (n / 18) 0 (prfN0 b c) _ (mkStHH n0N)) s)
    (hFs : ValFitsW w sEnc mkSendShadowStHTy s) (hFq : ValFitsW w sEnc (authCodec S).Q ((authCodec S).qenc t))
    (hP : RecvHonPrem b w n c t msg xv) {v : (Ty.prod (authCodec S).R mkSendShadowStHTy).denote}
    (hv : GMem pqPrfMkIface HonestMkAnsR
      (wireEval (mkSendArm_recvH S (AuthKindFuels.ofBudget S b) opk) (.cons xv (.cons s (.cons ((authCodec S).qenc t) .nil)))) v) :
    PrfHonPost w n mkStHH t v := by
  let F := AuthKindFuels.ofBudget S b
  rcases s with ⟨⟨sMk, sAvl⟩, sSh⟩; unfold mkSendArm_recvH at hv
  obtain ⟨tv, htv, hp, hvSh⟩ := gmem_shadowBindC
    (liftM5Comp1 tlPrfMk (mkSendLegRecvHC S F.K_on F.K_ro opk) (.pair (.pair (.fst .v1) .v0) .v2))
    (syncMkSendShadowRespC F.K_cap .v0 (.snd .v2)) xv (sMk, sAvl) sSh (.cons ((authCodec S).qenc t) .nil) hv
  rw [syncMkSendShadowRespC_eq] at hp
  have htv' := gmem_liftM5Comp1 tlPrfMk (mkSendLegRecvHC S F.K_on F.K_ro opk) _ _ htv
  have hCaps := CapsBox.mk (capsOk_mkSendRecv S F opk)
  obtain ⟨hRlen, hFtv1, hResS, hSh'⟩ := prf_recv_hon_core mkMode hs hsum (F := F) rfl
    (stPT := mkSendStTy) (resPT := .prod authRespTy mkSendStTy) (mkStShpH n0N)
    (RShp.join authRespAtomicTy prfRespOnOutW (respRecvOutH S), mkStShpH nNext)
    (respRecvOutH S, mkStShpH nNext) (respRecvShortKemOutH S, mkStShpH nNext)
    Prod.fst (fun h => h.1) (fun h => h.1)
    (rawMkLift1 (mkSendLegRecvHC S F.K_on F.K_ro opk))
    (eval_mkSendRecv_honSt S F.K_on F.K_ro opk) (eval_mkSendRecv_hon S F.K_on F.K_ro opk)
    (eval_mkSendRecv_shortKem S F.K_on F.K_ro opk) hCaps
    (tagsSmall_prf (by clear * - hN; omega) opk).2.2.2.1 (lits_mkSendRecv S F.K_on F.K_ro opk)
    t ht msg xv sMk sSh ⟨⟨⟨hFs.1.1, hP.2.2.2.2.2⟩, hFs.2⟩, trivial⟩
    hS.1.1 hS.2 hP (by krfl) htv'
  obtain ⟨hv1, hv21, hSync⟩ := gmem_syncSendShadowResp_hon mkMode hCtx hN
    (.cons tv.1 (.cons xv (.cons (t := mkSendShadowStTy) (sMk, sAvl) (.cons ((authCodec S).qenc t) .nil))))
    ⟨hFtv1, hP.2.2.2.2.2, hFs.1, hFq, trivial⟩ .v0 (.snd .v2) trivial trivial hResS.2.2.2.2.2 hS.1.2 hp
  exact ⟨hv1.symm ▸ hRlen, ⟨prfN0 b (c + 1), sat_rshp_step mkStHH_leShift (prfN0_step b c)
    ⟨⟨hv21.symm ▸ hResS.2, hSync⟩, hvSh.symm ▸ hSh'⟩⟩⟩

private theorem mkSend_handle_hon (S : Setup) {b w n c} (hs : UnboundedAuthSide S b w n) (hsum : c < b.q_total)
    {s : mkSendShadowStHTy.denote}
    (hR : AbsVal.Sat pqBaseAbs w mkSendShadowStHTy (RShp.toAbsVal 0 0 (prfN0 b c) _ (mkStHW n0N)) s)
    (hH : ∃ N1, AbsVal.Sat pqBaseAbs w mkSendShadowStHTy (RShp.toAbsVal (n / 18) 0 N1 _ (mkStHH n0N)) s)
    (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ n) :
    ∀ v ∈ gsupp mkFlavor.I mkFlavor.HonAnsR
      (wireEval (mkSendKindHandleCH S (AuthKindFuels.ofBudget S b)) (.cons s (.cons ((authCodec S).qenc t) .nil))),
      PrfHonPost w n mkStHH t v := by
  rw [mkSendKindHandleCH_eq]; dsimp only [mkFlavor]
  let F := AuthKindFuels.ofBudget S b
  exact send_handle_raw_hon mkMode mkSendCfg hs hsum (mkSendArm_sendH S F) (mkSendArm_recvH S F) s t ht hR hH
    (fun opk xv hS hFs hFq hxvH hFxv v hv => by
      rcases s with ⟨⟨sMk, sAvl⟩, sSh⟩; unfold mkSendArm_sendH at hv
      obtain ⟨tv, htv, hp, hvSh⟩ := gmem_shadowBindC
        (liftM5Comp1 tlPrfMk (mkSendLegSendHC S F.K_on F.K_ro opk) (.pair (.pair (.fst .v1) .v0) .v2))
        (syncMkSendShadowRespC F.K_cap .v0 (.snd .v2)) xv (sMk, sAvl) sSh (.cons ((authCodec S).qenc t) .nil) hv
      rw [syncMkSendShadowRespC_eq] at hp
      have htv' := gmem_liftM5Comp1 tlPrfMk (mkSendLegSendHC S F.K_on F.K_ro opk) _ _ htv
      have hCaps := CapsBox.mk (capsOk_mkSendSend S F opk)
      exact sendLegSend_hon mkMode hs hsum (F := F) rfl (X := mkSlotX) (xS := fun nL => (nL, (sidShp, nL))) mkSlots_toNext mkStHH_leShift (by krfl)
        (rawMkLift1 (mkSendLegSendHC S F.K_on F.K_ro opk)) (eval_mkSendSend_hon S F.K_on F.K_ro opk)
        hCaps (lits_mkSendSend S F.K_on F.K_ro opk) t xv sMk sAvl sSh hS hFs hFq hFxv hxvH
        (fun hm _ htv'' => mkSendLegSendHC_hon_neLen S F.K_on F.K_ro opk sMk xv sSh hm htv'') htv' hp hvSh)
    (fun opk msg xv hCtx hN hS hFs hFq hP _ hv => mkSend_recvArm_hon S hs hsum opk msg xv s t ht hCtx hN hS hFs hFq hP hv)

/-- Dynamic shape, `exactX`, and honest-run bundle for Audit-M5 Arm 7 (`mkSend`). -/
noncomputable def m5MkSendShape (S : Setup) :
    M5PrfShapePack mkFlavor S (canonM5MkSendR S) (m5MkSendSplitNums S) :=
  mkPrfShapePack mkFlavor mkPackCfg S (mkSendKindInitCH S)
    (fun b => mkSendKindHandleCH S (AuthKindFuels.ofBudget S b))
    (fun b => mkSendKindFinishCH S (AuthKindFuels.ofBudget S b)) (m5MkSendSplitNums S)
    mkStHW mkStHH mkStHW_capsOk (mkSendH_pqAuthMFOpB S) (mkSend_inRange_all S) (mkSend_noQInit S)
    (fun {b w n} hs u => by
      have hCtx := prf_ctx hs (M := 0) (k := 0) (Nat.zero_le _) (Nat.zero_le _)
      have hN : 4096 ≤ prfN0 b 0 := (by decide : 4096 ≤ 2 ^ 32).trans (prfN0_ge32 b 0)
      exact prfInitWrap_send hCtx (Nat.zero_le _) hN rfl (mkStShpW n0N) (prfIdealShpW n0N) _ u trivial
        (cert_mk_dom1 hCtx (Nat.zero_le _) (eval_mkSendInit_dom S b.q_total) trivial trivial
          (lits_mkSendInit S (by have := prfN0_ge_three_q b; omega))
          (.cons (t := .unit) u .nil) ⟨trivial, trivial⟩ ⟨trivial, trivial⟩ (fun _ h => h.2) (cap := 60000) (by omega)))
    (fun {_ _ _ _} hs hk {_} hS t hq => mkSend_handle_dom S hs hk hS t hq)
    (fun {_ _ _ _} hs hk {_} hS t hq => mkSend_handle_short S hs hk hS t hq)
    (fun {b w n c} hs hc {s} hS bv => by
      rcases s with ⟨⟨sMk, sAvl⟩, sSh⟩
      have hFs := valFitsW_of_sat_rshp (prf_ctx hs (M := 0) (k := c) (Nat.zero_le _) (by omega)) mkStHW_capsOk hS
      dsimp only [mkSendKindFinishCH]; rw [shadowFstC_mkSendFinish]
      exact sendFinish_raw mkMode hs hc (X := mkSlotX) (xS := fun nL => (nL, (sidShp, nL))) sMk sAvl sSh bv hFs hS)
    (fun {b w n} hs u => by
      have hCtx := prf_ctx hs (M := n / 18) (k := 0) (prf_n_div18_le hs).2 (Nat.zero_le _)
      have hN : 4096 ≤ prfN0 b 0 := (by decide : 4096 ≤ 2 ^ 32).trans (prfN0_ge32 b 0)
      obtain ⟨c1, hLeg⟩ := cert_mk_hon1 hCtx (eval_mkSendInit_hon S b.q_total) trivial trivial
        (lits_mkSendInit S (by have := prfN0_ge_three_q b; omega)) (.cons (t := .unit) u .nil) ⟨trivial, trivial⟩ ⟨trivial, trivial⟩
      exact ⟨c1 + 700000, prfInitWrap_send hCtx (prf_n_div18_le hs).1 hN rfl (mkStShpH n0N) (prfIdealShpH n0N) _ u trivial
        (compOkAt_mono hLeg (fun _ h => h.2) le_rfl)⟩)
    (fun {_ _ _ _} hs hsum {_} hR hH t ht => mkSend_handle_hon S hs hsum hR hH t ht)

end ArmMkSend


/-! ## §5. Shared Slot Combinators (`SlotShared`) & Arms 6/8 (`ckRecv`, `mkRecv`) -/

section SlotShared

private theorem slotStHW_leShift : RShp.leShift 1560 m5SlotShadowStHTy (slotStHW nNext) (slotStHW n0N) = true := by krfl
private theorem slotStHW_noM : RShp.noM m5SlotShadowStHTy (slotStHW n0N) = true := by krfl
private theorem slotStHW_capsOk : RShp.capsOk m5SlotShadowStHTy (slotStHW n0N) = true := by krfl
private theorem slotStHH_leShift : RShp.leShift 1560 m5SlotShadowStHTy (slotStHH nNext) (slotStHH n0N) = true := by krfl
private theorem slotStHH_capsOk : RShp.capsOk m5SlotShadowStHTy (slotStHH n0N) = true := by krfl
private theorem slotSt_natLeB : rshpNatLeB m5SlotShadowStHTy (slotStHW n0N) (slotStHH n0N) = true := by krfl
private theorem slotMetaW_toNext : RShp.le m5SlotMetaAtomTy (slotMetaShpW n0N) (slotMetaShpW nNext) = true := by krfl
private theorem slotMetaH_toNext : RShp.le m5SlotMetaAtomTy (slotMetaShpH n0N) (slotMetaShpH nNext) = true := by krfl
private theorem slotShadowW_toNext : RShp.le m5SlotShadowStTy (slotShadowStW n0N) (slotShadowStW nNext) = true := by krfl
private theorem slotShadowH_toNext : RShp.le m5SlotShadowStTy (slotShadowStH n0N) (slotShadowStH nNext) = true := by krfl
private theorem slotStHW_toNext : RShp.le m5SlotShadowStHTy (slotStHW n0N) (slotStHW nNext) = true := by krfl

private theorem compOkAt_slotHalted_ite {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {w : ℕ} {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : SiteD pqAtomicOps I} {S : Setup}
    {c : Comp pqAtomicOps I [m5SlotShadowStHTy, (authCodec S).Q] (.prod (authCodec S).R m5SlotShadowStHTy)}
    {s : m5SlotShadowStHTy.denote} {qv : (authCodec S).Q.denote}
    {P : (Ty.prod (authCodec S).R m5SlotShadowStHTy).denote → Prop} {cap : ℕ}
    (hWb : exprWork W.f
      (slotHaltedAtomE (.fst .v0)) (.cons s (.cons qv .nil)) = 0)
    (hWr : exprWork W.f
      (.pair aNoneAtomicE .v0) (.cons s (.cons qv .nil)) = 0)
    (hTrue : P (.inl (), s))
    (hFalse : CompOkAt I w A Q W c (.cons s (.cons qv .nil)) P cap) :
    CompOkAt I w A Q W (.ite (slotHaltedAtomE (.fst .v0)) (.ret (.pair aNoneAtomicE .v0)) c)
      (.cons s (.cons qv .nil)) P cap := by
  refine ⟨⟨trivial, ?_⟩, ?_, ?_, ?_⟩
  · dsimp only [compFitsW]; split_ifs
    · exact ⟨trivial, trivial⟩
    · exact hFalse.1
  · intro y hy; dsimp only [wireEval] at hy; split_ifs at hy
    · exact (mem_gsupp_pure hy).symm ▸ hTrue
    · exact hFalse.2.1 y hy
  · dsimp only [compQFit]; split_ifs; exact hFalse.2.2.1
  · dsimp only [dynX]; rw [hWb, Nat.zero_add]; split_ifs
    · rw [hWr]; exact Nat.zero_le _
    · exact hFalse.2.2.2

private theorem compQFit_slotHalted_ite {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {S : Setup}
    {c : Comp pqAtomicOps I [m5SlotShadowStHTy, (authCodec S).Q] (.prod (authCodec S).R m5SlotShadowStHTy)}
    {s : m5SlotShadowStHTy.denote} {qv : (authCodec S).Q.denote}
    (hFalse : compQFit A Q c (.cons s (.cons qv .nil))) :
    compQFit A Q (.ite (slotHaltedAtomE (.fst .v0)) (.ret (.pair aNoneAtomicE .v0)) c)
      (.cons s (.cons qv .nil)) := by
  dsimp only [compQFit]; split_ifs; exact hFalse

private theorem gsupp_slotHalted_ite {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {S : Setup}
    {c : Comp pqAtomicOps I [m5SlotShadowStHTy, (authCodec S).Q] (.prod (authCodec S).R m5SlotShadowStHTy)}
    {s : m5SlotShadowStHTy.denote} {qv : (authCodec S).Q.denote}
    {P : (Ty.prod (authCodec S).R m5SlotShadowStHTy).denote → Prop}
    (hTrue : P (.inl (), s))
    (hFalse : ∀ v ∈ gsupp I A (wireEval c (.cons s (.cons qv .nil))), P v) :
    ∀ v ∈ gsupp I A (wireEval (.ite (slotHaltedAtomE (.fst .v0)) (.ret (.pair aNoneAtomicE .v0)) c)
      (.cons s (.cons qv .nil))), P v := by
  intro v hv; dsimp only [wireEval] at hv; split_ifs at hv
  · exact (mem_gsupp_pure hv).symm ▸ hTrue
  · exact hFalse v hv

private theorem compOkAt_slotSyncMetaC_dom (m : PrfMode) {w N0 : ℕ} {F : AuthKindFuels}
    (hCtx : RegimeCtx w 0 N0 F) (hN : 4096 ≤ N0)
    {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ)
    (resE : Expr pqAtomicOps Γ (embedTy m5SlotResLegTy))
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy)
    (hFres : exprFitsW w sEnc resE ρ) (hFavl : exprFitsW w sEnc roBothE ρ)
    (hWres : exprWork (pqAuthEMF w).opX resE ρ = 0)
    (hWavl : exprWork (pqAuthEMF w).opX roBothE ρ = 0)
    (hRes : AbsVal.Sat pqBaseAbs w (embedTy m5SlotResLegTy)
      (RShp.toAbsVal 0 0 N0 _ ((prfRespOnOutW, prfM5StShpW nNext), slotMetaShpW nNext)) (resE.eval ρ))
    (hAvl : AbsVal.Sat pqBaseAbs w roBothAvlTy
      (RShp.toAbsVal 0 0 N0 roBothAvlTy (roBothAvlShpW n0N)) (roBothE.eval ρ)) :
    CompOkAt m.AI.toIface w m.rawAns m.domQ (m.siteD w) (slotSyncMetaC F.K_cap resE roBothE) ρ
      (fun p => AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal 0 0 N0 _ prfRespOnOutW) p.1 ∧
        AbsVal.Sat pqBaseAbs w m5SlotShadowStTy (RShp.toAbsVal 0 0 N0 _ (slotShadowStW nNext)) p.2)
      (1000000 + 25000000 * (2 * bits F.K_cap + 2)) := by
  unfold slotSyncMetaC
  refine compOkAt_mono
    (compOkAt_bind (w1 := 0) (w2 := (1000000 + 25000000 * (2 * bits F.K_cap + 2)) + 0) hF
      (compOkAt_ret (cap := 0) ⟨hFres, hFavl⟩ (P := fun p => p = (resE.eval ρ, roBothE.eval ρ)) rfl
        (by dsimp only [exprWork]
            rw [m.siteD_opX, hWres, hWavl]))
      fun p hfp hp => by
        subst hp
        let ρS : Env (.prod (embedTy m5SlotResLegTy) roBothAvlTy :: Γ) := .cons (resE.eval ρ, roBothE.eval ρ) ρ
        exact compOkAt_bind (w1 := 1000000 + 25000000 * (2 * bits F.K_cap + 2)) (w2 := 0) ⟨hfp, hF⟩
          (compOkAt_syncM5ShadowRespC_dom m hCtx hN ρS ⟨hfp, hF⟩ (.fst (.fst .v0)) (.snd .v0)
            trivial trivial rfl rfl hRes.1 hAvl)
          fun q _ hq => compOkAt_ret (cap := 0) ⟨trivial, ⟨trivial, trivial⟩⟩ ⟨hq.1, ⟨hq.2, hRes.2⟩⟩ (by rfl))
    (fun _ h => h) (by clear * -; omega)

private theorem compQFit_slotSyncMetaC_noQ {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {Γ : List (Ty pqAtomicSig)}
    (cap : ℕ) (resE : Expr pqAtomicOps Γ (embedTy m5SlotResLegTy))
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy) (ρ : Env Γ) :
    compQFit A Q (slotSyncMetaC (I := I) cap resE roBothE) ρ :=
  ⟨trivial, fun _ _ => ⟨⟨trivial, fun _ _ => ⟨compQFit_syncRoBoth_noQ cap _ _ _ _, fun _ _ => trivial⟩⟩,
    fun _ _ => trivial⟩⟩

private theorem gmem_slotSyncMetaC_hon (m : PrfMode) {w M N0 : ℕ} {F : AuthKindFuels}
    (hCtx : RegimeCtx w M N0 F) (hN : 4096 ≤ N0)
    {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ)
    (resE : Expr pqAtomicOps Γ (embedTy m5SlotResLegTy))
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy)
    (hFres : exprFitsW w sEnc resE ρ) (hFavl : exprFitsW w sEnc roBothE ρ)
    (hMst : AbsVal.Sat pqBaseAbs w authM5AtomicTy (RShp.toAbsVal M 0 N0 _ (prfM5StShpH nNext)) (resE.eval ρ).1.2)
    (hAvl : AbsVal.Sat pqBaseAbs w roBothAvlTy (RShp.toAbsVal M 0 N0 roBothAvlTy (roBothAvlShpW n0N)) (roBothE.eval ρ))
    {p : (Ty.prod authRespAtomicTy m5SlotShadowStTy).denote}
    (hp : GMem m.AI.toIface m.honAns (wireEval (slotSyncMetaC F.K_cap resE roBothE) ρ) p) :
    p.1 = (resE.eval ρ).1.1 ∧ p.2.1.1 = (resE.eval ρ).1.2 ∧ p.2.2 = (resE.eval ρ).2 ∧
    AbsVal.Sat pqBaseAbs w roBothAvlTy (RShp.toAbsVal M 0 N0 roBothAvlTy (roBothAvlShpW nNext)) p.2.1.2 := by
  unfold slotSyncMetaC at hp
  have hp := gmem_wireEval_let hp
  obtain ⟨q, hq, hp⟩ := gmem_wireEval_bind hp
  have hpEq := gmem_wireEval_ret hp
  have hF0 : ValFitsW w sEnc (.prod (embedTy m5SlotResLegTy) roBothAvlTy) (resE.eval ρ, roBothE.eval ρ) :=
    ⟨exprFitsW_val w sEnc resE ρ hF hFres,
     exprFitsW_val w sEnc roBothE ρ hF hFavl⟩
  let ρS : Env (.prod (embedTy m5SlotResLegTy) roBothAvlTy :: Γ) := .cons (resE.eval ρ, roBothE.eval ρ) ρ
  obtain ⟨hq1, hq21, hSync⟩ := gmem_syncM5ShadowRespC_hon m hCtx hN ρS ⟨hF0, hF⟩
    (.fst (.fst .v0)) (.snd .v0) trivial trivial hMst hAvl hq
  exact ⟨(congrArg Prod.fst hpEq).trans hq1, (congrArg (fun z => z.2.1.1) hpEq).trans hq21,
    congrArg (fun z => z.2.2) hpEq, congrArg (fun z => z.2.1.2) hpEq ▸ hSync⟩

private theorem compRename_slotRo {ι : Type} {T : OracleSpec ι}
    (A : AtomicIface T) (cap : ℕ) (S : Setup) :
    compRename (renHead2 (u1 := PB 192) (u2 := m5SlotShadowStTy) (Γ := [(authCodec S).Q]))
      (slotRoArmC A cap (Γ := [])) = slotRoArmC A cap (Γ := [(authCodec S).Q]) := by krfl

private theorem compRename_slotRoRoot {ι : Type} {T : OracleSpec ι}
    (A : AtomicIface T) (cap : ℕ) (S : Setup) :
    compRename (renHead2 (u1 := .prod (PB 32) (PB 32)) (u2 := m5SlotShadowStTy) (Γ := [(authCodec S).Q]))
      (slotRoRootArmC A cap (Γ := [])) = slotRoRootArmC A cap (Γ := [(authCodec S).Q]) := by krfl

private theorem slotRo_noQ {ι : Type} {T : OracleSpec ι}
    (A : AtomicIface T) (cap : ℕ) (S : Setup) :
    compQPred (fun _ => false) (slotRoArmC A cap (Γ := [(authCodec S).Q])) = true := by krfl

private theorem slotRoRoot_noQ {ι : Type} {T : OracleSpec ι}
    (A : AtomicIface T) (cap : ℕ) (S : Setup) :
    compQPred (fun _ => false) (slotRoRootArmC A cap (Γ := [(authCodec S).Q])) = true := by krfl

private theorem compOkAt_slotRoAny_dom (m : PrfMode) {S : Setup} {w N0 : ℕ} (cCap : ℕ) {F : AuthKindFuels}
    (hCtx : RegimeCtx w 0 N0 F) (hN : 4096 ≤ N0) (hcCap : cCap ≤ 16000000)
    (inpTy : Ty pqAtomicSig) (inpShp : RShp inpTy)
    (arm0 : Comp pqAtomicOps m.AI.toIface [inpTy, m5SlotShadowStTy] (.prod authRespAtomicTy m5SlotShadowStTy))
    (armMk : Comp pqAtomicOps pqPrfMkIface [inpTy, m5SlotShadowStTy] (.prod authRespAtomicTy m5SlotShadowStTy))
    (armQ : Comp pqAtomicOps m.AI.toIface [inpTy, m5SlotShadowStTy, (authCodec S).Q] (.prod authRespAtomicTy m5SlotShadowStTy))
    (hToMk : m.toMk arm0 = armMk)
    (hRen : compRename (renHead2 (u1 := inpTy) (u2 := m5SlotShadowStTy) (Γ := [(authCodec S).Q])) arm0 = armQ)
    (hEval : checkWp2 respOffOutW (slotShadowStW nNext) 600000 0 0 cCap
      (evalCompR pqPrfMkIface pqMkHooksDom true [cK, cK] (.cons inpShp (.cons (slotShadowStW n0N) .nil)) armMk) = true)
    (hCaps : CapsOk F (compLoopCaps pqPrfMkIface armMk) [cK, cK])
    (hLits : compLitsLeBI pqPrfMkIface rfl 4096 armMk = true)
    (inp : inpTy.denote) (sSlot : m5SlotShadowStTy.denote) (sSh : shA.denote) (qv : (authCodec S).Q.denote)
    (hF : EnvFitsW w sEnc (.cons inp (.cons (t := m5SlotShadowStHTy) (sSlot, sSh) (.cons qv .nil))))
    (hInp : AbsVal.Sat pqBaseAbs w inpTy (RShp.toAbsVal 0 0 N0 inpTy inpShp) inp)
    (hS : AbsVal.Sat pqBaseAbs w m5SlotShadowStHTy (RShp.toAbsVal 0 0 N0 _ (slotStHW n0N)) (sSlot, sSh)) :
    CompOkAt m.AI.toIface w m.rawAns m.domQ (m.siteD w) (shadowArmC (sh := shA) armQ)
      (.cons inp (.cons (sSlot, sSh) (.cons qv .nil)))
      (fun v => AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal 0 0 N0 _ respOffOutW) v.1 ∧
        AbsVal.Sat pqBaseAbs w m5SlotShadowStHTy (RShp.toAbsVal 0 0 N0 _ (slotStHW nNext)) v.2)
      (600000 + 16000000 * (2 * bits F.K_cap + 2)) := by
  have hBaseMk := cert_mk_dom2 hCtx (Nat.zero_le _) hEval hCaps
    (tagsSmall_prf (by clear * - hN; omega) true).2.2.2.2.2.2.1
    (compNatLitsOk_of_leBI _ rfl hN _ hLits)
    (.cons inp (.cons sSlot .nil)) ⟨hF.1, hF.2.1.1, trivial⟩ ⟨hInp, hS.1, trivial⟩
    (cap := 600000 + 16000000 * (2 * bits F.K_cap + 2))
    (by have := Nat.mul_le_mul_right (2 * bits F.K_cap + 2) hcCap; omega)
  have hBase := m.ofToMk_dom arm0 (hToMk ▸ hBaseMk)
  have hArm : CompOkAt m.AI.toIface w m.rawAns m.domQ (m.siteD w) armQ (.cons inp (.cons sSlot (.cons qv .nil)))
      (fun u => AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal 0 0 N0 _ respOffOutW) u.1 ∧
        AbsVal.Sat pqBaseAbs w m5SlotShadowStTy (RShp.toAbsVal 0 0 N0 _ (slotShadowStW nNext)) u.2)
      (600000 + 16000000 * (2 * bits F.K_cap + 2)) := by
    rw [← hRen]
    exact compOkAt_compRename_eq (ξ := renHead2)
      (pullEnv_of_get _ _ (.cons inp (.cons sSlot .nil)) fun _ x => by
        cases x with | zero => rfl | succ x => cases x with | zero => rfl | succ y => nomatch y) hBase
  exact compOkAt_mono (compOkAt_shadowArmC armQ inp sSlot sSh (.cons qv .nil) hF hArm)
    (fun v hv => ⟨hv.1.1, ⟨hv.1.2, hv.2.symm ▸ sat_rshp_toNext prf_idealW_toNext hS.2⟩⟩) le_rfl

private theorem gmem_slotRoAny_hon (m : PrfMode) {S : Setup} {w M N0 : ℕ} {F : AuthKindFuels}
    (hCtx : RegimeCtx w M N0 F) (hN : 4096 ≤ N0)
    (inpTy : Ty pqAtomicSig) (inpShp : RShp inpTy)
    (arm0 : Comp pqAtomicOps m.AI.toIface [inpTy, m5SlotShadowStTy] (.prod authRespAtomicTy m5SlotShadowStTy))
    (armMk : Comp pqAtomicOps pqPrfMkIface [inpTy, m5SlotShadowStTy] (.prod authRespAtomicTy m5SlotShadowStTy))
    (armQ : Comp pqAtomicOps m.AI.toIface [inpTy, m5SlotShadowStTy, (authCodec S).Q] (.prod authRespAtomicTy m5SlotShadowStTy))
    (hToMk : m.toMk arm0 = armMk)
    (hRen : compRename (renHead2 (u1 := inpTy) (u2 := m5SlotShadowStTy) (Γ := [(authCodec S).Q])) arm0 = armQ)
    (hEval : checkHon2 (respBaseOutH S) (slotShadowStH nNext)
      (evalCompR pqPrfMkIface pqMkHooksHonest true [cK, cK] (.cons inpShp (.cons (slotShadowStH n0N) .nil)) armMk) = true)
    (hCaps : CapsOk F (compLoopCaps pqPrfMkIface armMk) [cK, cK])
    (hLits : compLitsLeBI pqPrfMkIface rfl 4096 armMk = true)
    (inp : inpTy.denote) (sSlot : m5SlotShadowStTy.denote) (sSh : shA.denote) (qv : (authCodec S).Q.denote)
    (hF : EnvFitsW w sEnc (.cons inp (.cons (t := m5SlotShadowStHTy) (sSlot, sSh) (.cons qv .nil))))
    (hInp : AbsVal.Sat pqBaseAbs w inpTy (RShp.toAbsVal M 0 N0 inpTy inpShp) inp)
    (hS : AbsVal.Sat pqBaseAbs w m5SlotShadowStHTy (RShp.toAbsVal M 0 N0 _ (slotStHH n0N)) (sSlot, sSh))
    {v : (Ty.prod (authCodec S).R m5SlotShadowStHTy).denote}
    (hv : GMem m.AI.toIface m.honAns (wireEval (shadowArmC (sh := shA) armQ) (.cons inp (.cons (sSlot, sSh) (.cons qv .nil)))) v) :
    AbsVal.Sat pqBaseAbs w (authCodec S).R (RShp.toAbsVal M 0 N0 _ (respBaseOutH S)) v.1 ∧
    AbsVal.Sat pqBaseAbs w m5SlotShadowStHTy (RShp.toAbsVal M 0 N0 _ (slotStHH nNext)) v.2 := by
  obtain ⟨_, hBase⟩ := cert_mk_hon2 hCtx hEval hCaps
    (tagsSmall_prf (by clear * - hN; omega) true).2.2.2.2.2.2.1
    (compNatLitsOk_of_leBI _ rfl hN _ hLits)
    (.cons inp (.cons sSlot .nil)) ⟨hF.1, hF.2.1.1, trivial⟩ ⟨hInp, hS.1, trivial⟩
  obtain ⟨hp, hvSh⟩ := gmem_shadowArmC armQ inp sSlot sSh (.cons qv .nil) hv
  rw [← hRen, wireEval_compRename_eq (ξ := renHead2) (ρ0 := .cons inp (.cons sSlot .nil))
    (pullEnv_of_get _ _ _ fun _ x => by cases x with | zero => rfl | succ x => cases x with | zero => rfl | succ y => nomatch y)] at hp
  obtain ⟨h1, h2⟩ := m.ofToMk_hon arm0 (fun z hz => by rw [hToMk] at hz; exact gmem_of_compOkAt hBase hz) hp
  exact ⟨h1, ⟨h2, hvSh.symm ▸ sat_rshp_toNext prf_idealH_toNext hS.2⟩⟩

private abbrev slotBaseArmC (m : PrfMode) {arg : PT}
    (step : BaseStep arg)
    {Γ : List (Ty pqAtomicSig)} :
    Comp pqAtomicOps m.AI.toIface (embedTy arg :: m5SlotShadowStTy :: Γ)
      (.prod authRespAtomicTy m5SlotShadowStTy) :=
  .bind (m.liftPrim1 (m5Step1 step) (.pair (.fst (.fst .v1)) .v0))
    (.ret (.pair (.fst .v0) (.pair (.pair (.snd .v0) (.snd (.fst .v2))) (.snd .v2))))

private abbrev slotSendArmC (m : PrfMode) (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp pqAtomicOps m.AI.toIface [authSendQAtomicTy, m5SlotShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R m5SlotShadowStHTy) :=
  shadowBindC
    (m.liftPrim1 (m5SlotSendClosedHC S F.K_on F.K_ro opk)
      (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2))
    (slotSyncMetaC F.K_cap .v0 (.snd (.fst .v2)))

section IrredSlotSendNeLen
attribute [local irreducible] prepareAuthM5SendHC

private theorem slotSendHC_honMk_neLen (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    (sMst : authM5AtomicTy.denote) (sMeta : m5SlotMetaAtomTy.denote)
    (xv : authSendQAtomicTy.denote) (sSh : shA.denote)
    (hm : xv.2.2.2.1.length ≠ xv.2.2.2.2.length)
    {tv : (embedTy (.prod m5SlotResLegTy idealShadowTy)).denote}
    (htv : GMem pqPrfMkIface HonestMkAnsR
      (wireEval (rawMkPrimLift1 (m5SlotSendClosedHC S K_on K_ro opk)) (.cons (((sMst, sMeta), xv), sSh) .nil)) tv) :
    tv = (((.inl (), sMst), sMeta), sSh) := by
  have h1 : GMem pqAuthPrimIface HonestPrimAnsR
      (wireEval (rawPrimLift1 (m5SlotSendClosedHC S K_on K_ro opk)) (.cons (((sMst, sMeta), xv), sSh) .nil)) tv :=
    ⟨by rw [← gsupp_embedPrim_eq (A := HonestMkAnsR) (Ap := HonestPrimAnsR) (fun _ _ _ => Iff.rfl)]; exact htv.val⟩
  unfold m5SlotSendClosedHC m5SlotSendHC at h1
  have h1' := gmem_wireEval_let (gmem_wireEval_let (gmem_wireEval_let (gmem_wireEval_let (gmem_wireEval_let h1))))
  let ρ5 : Env [embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyBundleTy,
      shA, authSendQAtomicTy, m5SlotMetaAtomTy, authM5AtomicTy,
      embedTy (.prod (.prod (.prod authM5StateTy m5SlotMetaTy) _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sendQTy)
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy)] :=
    .cons xv.2.2.1 (.cons sSh (.cons xv (.cons sMeta (.cons sMst (.cons (((sMst, sMeta), xv), sSh) .nil)))))
  change GMem pqAuthPrimIface HonestPrimAnsR (wireEval _ ρ5) tv at h1'
  rcases gmem_wireEval_ite h1' with hA | hB
  · exact gmem_wireEval_ret hA
  · obtain ⟨p?, hp?, hk⟩ := gmem_wireEval_bind hB
    have hNone := @prepareAuthM5SendHC_hon_neLen_of_mem false S K_on K_ro opk _ _ _ _ _ _ _ _ _ _ hp?.val hm
    subst hNone; exact gmem_wireEval_ret (gmem_wireEval_caseOpt_none hk rfl)

end IrredSlotSendNeLen

private theorem slot_sendArm_dom (m : PrfMode) {S : Setup} {w N0 : ℕ} {F : AuthKindFuels}
    (hCtx : RegimeCtx w 0 N0 F) (hN : 4096 ≤ N0) (opk : Bool)
    (xv : authSendQAtomicTy.denote) (sMst : authM5AtomicTy.denote)
    (sAvl : roBothAvlTy.denote) (sMeta : m5SlotMetaAtomTy.denote) (sSh : shA.denote)
    (qv : (authCodec S).Q.denote)
    (hFxv : ValFitsW w sEnc authSendQAtomicTy xv)
    (hFs : ValFitsW w sEnc m5SlotShadowStHTy (((sMst, sAvl), sMeta), sSh))
    (hFq : ValFitsW w sEnc (authCodec S).Q qv)
    (hxv : AbsVal.Sat pqBaseAbs w authSendQAtomicTy (RShp.toAbsVal 0 0 N0 _ sendShW) xv)
    (hS : AbsVal.Sat pqBaseAbs w m5SlotShadowStHTy (RShp.toAbsVal 0 0 N0 _ (slotStHW n0N)) (((sMst, sAvl), sMeta), sSh)) :
    CompOkAt m.AI.toIface w m.rawAns m.domQ (m.siteD w) (slotSendArmC m S F opk)
      (.cons xv (.cons (((sMst, sAvl), sMeta), sSh) (.cons qv .nil)))
      (fun v => AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal 0 0 N0 _ prfRespOnOutW) v.1 ∧
        AbsVal.Sat pqBaseAbs w m5SlotShadowStHTy (RShp.toAbsVal 0 0 N0 _ (slotStHW nNext)) v.2)
      (3911000000 + 140000000 * F.K_on + 230000 * F.K_ro + 25000000 * (2 * bits F.K_cap + 2)) := by
  have hSendMk := cert_mk_dom1 hCtx (Nat.zero_le _) (eval_slotSend_dom S F.K_on F.K_ro opk)
    (capsOk_slotSend S F opk) (tagsSmall_prf (by clear * - hN; omega) opk).2.1
    (compNatLitsOk_of_leBI _ rfl hN _ (lits_slotSend S F.K_on F.K_ro opk))
    (.cons (((sMst, sMeta), xv), sSh) .nil) ⟨⟨⟨⟨hFs.1.1.1, hFs.1.2⟩, hFxv⟩, hFs.2⟩, trivial⟩
    ⟨⟨⟨⟨hS.1.1.1, hS.1.2⟩, hxv⟩, hS.2⟩, trivial⟩
    (P := fun p => AbsVal.Sat pqBaseAbs w (embedTy m5SlotResLegTy)
        (RShp.toAbsVal 0 0 N0 _ ((prfRespOnOutW, prfM5StShpW nNext), slotMetaShpW nNext)) p.1 ∧
      AbsVal.Sat pqBaseAbs w shA (RShp.toAbsVal 0 0 N0 _ (prfIdealShpW nNext)) p.2)
    (fun _ h => h) (cap := 3910000000 + 140000000 * F.K_on + 230000 * F.K_ro) (by clear * -; omega)
  refine compOkAt_mono (compOkAt_shadowBindC (σR := m5SlotShadowStTy)
    (m.liftPrim1 (m5SlotSendClosedHC S F.K_on F.K_ro opk) (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2))
    (slotSyncMetaC F.K_cap .v0 (.snd (.fst .v2)))
    xv ((sMst, sAvl), sMeta) sSh (.cons qv .nil)
    (P1 := fun tv sh' => AbsVal.Sat pqBaseAbs w (embedTy m5SlotResLegTy)
        (RShp.toAbsVal 0 0 N0 _ ((prfRespOnOutW, prfM5StShpW nNext), slotMetaShpW nNext)) tv ∧
      AbsVal.Sat pqBaseAbs w shA (RShp.toAbsVal 0 0 N0 _ (prfIdealShpW nNext)) sh')
    (P2 := fun r1 s1 sh1 => AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal 0 0 N0 _ prfRespOnOutW) r1 ∧
      AbsVal.Sat pqBaseAbs w m5SlotShadowStTy (RShp.toAbsVal 0 0 N0 _ (slotShadowStW nNext)) s1 ∧
      AbsVal.Sat pqBaseAbs w shA (RShp.toAbsVal 0 0 N0 _ (prfIdealShpW nNext)) sh1)
    (w1 := 3910000000 + 140000000 * F.K_on + 230000 * F.K_ro)
    (w2 := 1000000 + 25000000 * (2 * bits F.K_cap + 2)) ⟨hFxv, hFs, hFq, trivial⟩
    (m.liftPrim1_dom (m5SlotSendClosedHC S F.K_on F.K_ro opk)
      (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2)
      (.cons xv (.cons (t := m5SlotShadowStTy) ((sMst, sAvl), sMeta) (.cons sSh (.cons qv .nil))))
      ⟨hFxv, hFs.1, hFs.2, hFq, trivial⟩ ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩ rfl hSendMk)
    fun tv sh' hftv _ htv => compOkAt_mono
      (compOkAt_slotSyncMetaC_dom m hCtx hN (.cons tv (.cons xv (.cons (t := m5SlotShadowStTy) ((sMst, sAvl), sMeta) (.cons qv .nil))))
        ⟨hftv, hFxv, hFs.1, hFq, trivial⟩ .v0 (.snd (.fst .v2)) trivial trivial rfl rfl htv.1 hS.1.1.2)
      (fun p hp => ⟨hp.1, hp.2, htv.2⟩) le_rfl)
    (fun _ h => h) (by clear * -; omega)

private theorem slot_sendArm_short (m : PrfMode) {S : Setup} {w N0 : ℕ} {F : AuthKindFuels}
    (hCtx : RegimeCtx w 0 N0 F) (hN : 4096 ≤ N0) (opk : Bool)
    (xv : authSendQAtomicTy.denote) (sMst : authM5AtomicTy.denote)
    (sAvl : roBothAvlTy.denote) (sMeta : m5SlotMetaAtomTy.denote) (sSh : shA.denote)
    (qv : (authCodec S).Q.denote)
    (hFxv : ValFitsW w sEnc authSendQAtomicTy xv)
    (hFs : ValFitsW w sEnc m5SlotShadowStHTy (((sMst, sAvl), sMeta), sSh))
    (hxv : AbsVal.Sat pqBaseAbs w authSendQAtomicTy (RShp.toAbsVal 0 0 N0 _ sendShW) xv)
    (hS : AbsVal.Sat pqBaseAbs w m5SlotShadowStHTy (RShp.toAbsVal 0 0 N0 _ (slotStHW n0N)) (((sMst, sAvl), sMeta), sSh)) :
    compQFit m.shortAns m.shortQ (slotSendArmC m S F opk)
      (.cons xv (.cons (((sMst, sAvl), sMeta), sSh) (.cons qv .nil))) := by
  have hQ := cert_mk_short1 hCtx (Nat.zero_le _) (eval_slotSend_short S F.K_on F.K_ro opk)
    (capsOk_slotSend S F opk) (tagsSmall_prf (by clear * - hN; omega) opk).2.1
    (compNatLitsOk_of_leBI _ rfl hN _ (lits_slotSend S F.K_on F.K_ro opk))
    (.cons (((sMst, sMeta), xv), sSh) .nil) ⟨⟨⟨⟨hFs.1.1.1, hFs.1.2⟩, hFxv⟩, hFs.2⟩, trivial⟩
    ⟨⟨⟨⟨hS.1.1.1, hS.1.2⟩, hxv⟩, hS.2⟩, trivial⟩
  exact compQFit_shadowBindC_gen
    (m.liftPrim1 (m5SlotSendClosedHC S F.K_on F.K_ro opk) (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2))
    (slotSyncMetaC F.K_cap .v0 (.snd (.fst .v2))) xv ((sMst, sAvl), sMeta) sSh (.cons qv .nil)
    (m.liftPrim1_short (m5SlotSendClosedHC S F.K_on F.K_ro opk) _ _ hQ)
    fun _ => compQFit_slotSyncMetaC_noQ F.K_cap _ _ _

private theorem slot_sendArm_hon (m : PrfMode) {S : Setup} {b : QueryBudget} {w n c N0 : ℕ} {F : AuthKindFuels}
    (hs : UnboundedAuthSide S b w n)
    (hCtx : RegimeCtx w (n / 18) N0 F) (hN : 4096 ≤ N0) (hStepN : N0 + 1560 ≤ prfN0 b (c + 1))
    (opk : Bool) (t : AuthQuery S) (xv : authSendQAtomicTy.denote)
    (sMst : authM5AtomicTy.denote) (sAvl : roBothAvlTy.denote)
    (sMeta : m5SlotMetaAtomTy.denote) (sSh : shA.denote)
    (hS : AbsVal.Sat pqBaseAbs w m5SlotShadowStHTy (RShp.toAbsVal (n / 18) 0 N0 _ (slotStHH n0N)) (((sMst, sAvl), sMeta), sSh))
    (hFs : ValFitsW w sEnc m5SlotShadowStHTy (((sMst, sAvl), sMeta), sSh))
    (hFq : ValFitsW w sEnc (authCodec S).Q ((authCodec S).qenc t))
    (hxvH : xv.2.2.2.1.length = xv.2.2.2.2.length →
      AbsVal.Sat pqBaseAbs w authSendQAtomicTy (RShp.toAbsVal (n / 18) 0 N0 _ sendShH) xv)
    (hFxv : ValFitsW w sEnc authSendQAtomicTy xv) :
    ∀ v, GMem m.AI.toIface m.honAns
        (wireEval (slotSendArmC m S F opk)
          (.cons xv (.cons (((sMst, sAvl), sMeta), sSh) (.cons ((authCodec S).qenc t) .nil)))) v →
      (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ n ∧
      ∃ N1, AbsVal.Sat pqBaseAbs w m5SlotShadowStHTy (RShp.toAbsVal (n / 18) 0 N1 _ (slotStHH n0N)) v.2 := by
  intro v hv
  obtain ⟨tv, htv, hp, hvSh⟩ := gmem_shadowBindC (σR := m5SlotShadowStTy)
    (m.liftPrim1 (m5SlotSendClosedHC S F.K_on F.K_ro opk) (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2))
    (slotSyncMetaC F.K_cap .v0 (.snd (.fst .v2)))
    xv ((sMst, sAvl), sMeta) sSh (.cons ((authCodec S).qenc t) .nil) hv
  let ρPre : Env [authSendQAtomicTy, m5SlotShadowStTy, shA, (authCodec S).Q] :=
    .cons xv (.cons ((sMst, sAvl), sMeta) (.cons sSh (.cons ((authCodec S).qenc t) .nil)))
  by_cases hm : xv.2.2.2.1.length = xv.2.2.2.2.length
  · obtain ⟨_, hLeg⟩ := cert_mk_hon1 (c := rawMkPrimLift1 (m5SlotSendClosedHC S F.K_on F.K_ro opk))
      (ts := tsSend) hCtx (eval_slotSend_hon S F.K_on F.K_ro opk)
      (capsOk_slotSend S F opk) (tagsSmall_prf (by clear * - hN; omega) opk).2.1
      (compNatLitsOk_of_leBI _ rfl hN _ (lits_slotSend S F.K_on F.K_ro opk))
      (.cons (((sMst, sMeta), xv), sSh) .nil) ⟨⟨⟨⟨hFs.1.1.1, hFs.1.2⟩, hFxv⟩, hFs.2⟩, trivial⟩
      ⟨⟨⟨⟨hS.1.1.1, hS.1.2⟩, hxvH hm⟩, hS.2⟩, trivial⟩
    have htvS := m.liftPrim1_hon (m5SlotSendClosedHC S F.K_on F.K_ro opk)
      (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2) ρPre (fun _ hz => gmem_of_compOkAt hLeg hz) htv
    have hFtv1 : ValFitsW w sEnc (embedTy m5SlotResLegTy) tv.1 := (valFitsW_of_sat_rshp hCtx (by krfl) htvS).1
    obtain ⟨hv1, hv211, hv22, hSync⟩ := gmem_slotSyncMetaC_hon m hCtx hN
      (.cons tv.1 (.cons xv (.cons (t := m5SlotShadowStTy) ((sMst, sAvl), sMeta) (.cons ((authCodec S).qenc t) .nil))))
      ⟨hFtv1, hFxv, hFs.1, hFq, trivial⟩ .v0 (.snd (.fst .v2)) trivial trivial htvS.1.1.2 hS.1.1.2 hp
    exact ⟨hv1.symm ▸ encode_rdec_le_of_prfRespSendOutH hs.2.1 t htvS.1.1.1,
      ⟨prfN0 b (c + 1), sat_rshp_step slotStHH_leShift hStepN ⟨⟨⟨hv211.symm ▸ htvS.1.1.2, hSync⟩, hv22.symm ▸ htvS.1.2⟩,
        hvSh.symm ▸ htvS.2⟩⟩⟩
  · have htvEq := m.liftPrim1_hon (m5SlotSendClosedHC S F.K_on F.K_ro opk)
      (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2) ρPre
      (fun _ hz => slotSendHC_honMk_neLen S F.K_on F.K_ro opk sMst sMeta xv sSh hm hz) htv
    subst htvEq
    obtain ⟨hv1, hv211, hv22, hSync⟩ := gmem_slotSyncMetaC_hon m hCtx hN
      (.cons (t := embedTy m5SlotResLegTy) ((.inl (), sMst), sMeta)
        (.cons xv (.cons (t := m5SlotShadowStTy) ((sMst, sAvl), sMeta) (.cons ((authCodec S).qenc t) .nil))))
      ⟨⟨⟨trivial, hFs.1.1.1⟩, hFs.1.2⟩, hFxv, hFs.1, hFq, trivial⟩
      .v0 (.snd (.fst .v2)) trivial trivial (sat_rshp_toNext prfM5StH_toNext hS.1.1.1) hS.1.1.2 hp
    exact ⟨hv1.symm ▸ aNone_rdec_le hs.2.1 t,
      ⟨prfN0 b (c + 1), sat_rshp_step slotStHH_leShift hStepN ⟨⟨⟨hv211.symm ▸ sat_rshp_toNext prfM5StH_toNext hS.1.1.1, hSync⟩,
        hv22.symm ▸ sat_rshp_toNext slotMetaH_toNext hS.1.2⟩,
        hvSh.symm ▸ sat_rshp_toNext prf_idealH_toNext hS.2⟩⟩⟩

private abbrev slotDispatchC (m : PrfMode) (S : Setup) (F : AuthKindFuels)
    (aRecv : Bool → Comp pqAtomicOps m.AI.toIface [authRecvQAtomicTy, m5SlotShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R m5SlotShadowStHTy)) :
    Comp pqAtomicOps m.AI.toIface [m5SlotShadowStHTy, (authCodec S).Q] (.prod (authCodec S).R m5SlotShadowStHTy) :=
  .ite (slotHaltedAtomE (.fst .v0)) (.ret (.pair aNoneAtomicE .v0))
    (prfDispatchC m S F false (fun step => slotBaseArmC m step) (slotSendArmC m S F) aRecv
      (shadowArmC (sh := shA) (slotRoArmC m.AI F.K_cap))
      (shadowArmC (sh := shA) (slotRoRootArmC m.AI F.K_cap)))

private theorem slot_handle_raw_dom (m : PrfMode) {S : Setup} {b : QueryBudget} {w n k cOnNum cOffNum : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k < b.q_total)
    (hcOn : let F := AuthKindFuels.ofBudget S b; 180000 + 825 * F.K_ro + 8500 * bits F.K_cap ≤ cOnNum)
    (hcOff : let F := AuthKindFuels.ofBudget S b; 4420 * bits F.K_cap + 1750 ≤ cOffNum)
    (aRecv : Bool → Comp pqAtomicOps m.AI.toIface [authRecvQAtomicTy, m5SlotShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R m5SlotShadowStHTy))
    (s : m5SlotShadowStHTy.denote) (t : AuthQuery S) (hq : ((authGame S).encQ t).length ≤ n)
    (hS : AbsVal.Sat pqBaseAbs w m5SlotShadowStHTy (RShp.toAbsVal 0 0 (prfN0 b k) _ (slotStHW n0N)) s)
    (hRecv : ∀ (opk : Bool) (xv : authRecvQAtomicTy.denote),
      RegimeCtx w 0 (prfN0 b k) (AuthKindFuels.ofBudget S b) → 4096 ≤ prfN0 b k →
      ValFitsW w sEnc m5SlotShadowStHTy s → ValFitsW w sEnc (authCodec S).Q ((authCodec S).qenc t) →
      ValFitsW w sEnc authRecvQAtomicTy xv →
      AbsVal.Sat pqBaseAbs w authRecvQAtomicTy (RShp.toAbsVal 0 0 (prfN0 b k) _ recvShW) xv →
      CompOkAt m.AI.toIface w m.rawAns m.domQ (m.siteD w) (aRecv opk)
        (.cons xv (.cons s (.cons ((authCodec S).qenc t) .nil)))
        (fun u => AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal 0 0 (prfN0 b k) _ prfRespOnOutW) u.1 ∧
          AbsVal.Sat pqBaseAbs w m5SlotShadowStHTy (RShp.toAbsVal 0 0 (prfN0 b k) _ (slotStHW nNext)) u.2)
        (4451000000 + 900000000 * (AuthKindFuels.ofBudget S b).K_on +
          200000 * (AuthKindFuels.ofBudget S b).K_ro + 25000000 * (2 * bits (AuthKindFuels.ofBudget S b).K_cap + 2))) :
    CompOkAt m.AI.toIface w m.rawAns m.domQ (m.siteD w)
      (slotDispatchC m S (AuthKindFuels.ofBudget S b) aRecv)
      (.cons s (.cons ((authCodec S).qenc t) .nil)) (prfDomPost w b k slotStHW t) (prfDomWork b n cOnNum cOffNum t) := by
  rcases s with ⟨⟨⟨sMst, sAvl⟩, sMeta⟩, sSh⟩
  let F := AuthKindFuels.ofBudget S b; let N0 := prfN0 b k
  have hCtx : RegimeCtx w 0 N0 F := prf_ctx hs (Nat.zero_le _) (by clear * - hk; omega)
  have hN : 4096 ≤ N0 := (by decide : 4096 ≤ 2 ^ 32).trans (prfN0_ge32 b k)
  have hFs := valFitsW_of_sat_rshp hCtx slotStHW_capsOk hS
  have hFq : ValFitsW w sEnc (authCodec S).Q ((authCodec S).qenc t) := auth_q_fit hs hq
  refine compOkAt_slotHalted_ite (by rw [m.siteD_opX]; rfl) (by rw [m.siteD_opX]; rfl)
    ⟨trivial, sat_rshp_step_noM slotStHW_leShift slotStHW_noM (sat_rshp_toNext slotStHW_toNext hS) (prfN0_step b k),
     (aNone_rdec_le3000 t).trans (by decide), fun _ => aNone_rdec_le3000 t⟩ ?_
  exact prf_dispatch_dom m hs hk (cOnNum := cOnNum) (cOffNum := cOffNum) hcOn hcOff false slotShadowStW slotShadowW_toNext
    (sat_rshp_step_noM slotStHW_leShift slotStHW_noM) (fun step => slotBaseArmC m step) (slotSendArmC m S F) aRecv
    (shadowArmC (sh := shA) (slotRoArmC m.AI F.K_cap)) (shadowArmC (sh := shA) (slotRoRootArmC m.AI F.K_cap))
    ((sMst, sAvl), sMeta) sSh t hq hS hFs
    (fun step hE hCaps hSm hLits av hFav hAv =>
      compOkAt_baseArm_dom m hCtx hN (slotShadowStW nNext) step (.fst (.fst .v1))
        (.pair (.fst .v0) (.pair (.pair (.snd .v0) (.snd (.fst .v2))) (.snd .v2)))
        hE hCaps hSm hLits av ((sMst, sAvl), sMeta) sSh ((authCodec S).qenc t) ⟨hFav, hFs, hFq, trivial⟩ hAv
        hFs.1.1.1 hS.1.1.1 hS.2 trivial rfl (fun _ => ⟨trivial, ⟨⟨trivial, trivial⟩, trivial⟩⟩) (fun _ => rfl)
        fun _ hp1 hp2 => ⟨hp1, ⟨⟨hp2, sat_rshp_toNext roAvl_toNext hS.1.1.2⟩, sat_rshp_toNext slotMetaW_toNext hS.1.2⟩⟩)
    (fun opk xv hFxv hxv => slot_sendArm_dom m hCtx hN opk xv sMst sAvl sMeta sSh ((authCodec S).qenc t) hFxv hFs hFq hxv hS)
    (fun opk xv => hRecv opk xv hCtx hN hFs hFq)
    (fun sec hFsec hSec => compOkAt_slotRoAny_dom m 15000000 hCtx hN (by decide) (PB 192) bMaxM
      (slotRoArmC m.AI F.K_cap (Γ := [])) (slotRoArmC aiPrfMk F.K_cap (Γ := [])) (slotRoArmC m.AI F.K_cap (Γ := [(authCodec S).Q]))
      (m.toMk_slotRo F.K_cap) (compRename_slotRo m.AI F.K_cap S) (eval_slotRo_dom F.K_cap) (capsOk_prfCore F).2.2.2.1
      (lits_slotRo F.K_cap) sec ((sMst, sAvl), sMeta) sSh ((authCodec S).qenc t) ⟨hFsec, hFs, hFq, trivial⟩ hSec hS)
    (fun rk dh hFinp hInp => compOkAt_slotRoAny_dom m 16000000 hCtx hN le_rfl (.prod (PB 32) (PB 32)) (bMaxM, bMaxM)
      (slotRoRootArmC m.AI F.K_cap (Γ := [])) (slotRoRootArmC aiPrfMk F.K_cap (Γ := [])) (slotRoRootArmC m.AI F.K_cap (Γ := [(authCodec S).Q]))
      (m.toMk_slotRoRoot F.K_cap) (compRename_slotRoRoot m.AI F.K_cap S) (eval_slotRoRoot_dom F.K_cap) (capsOk_prfCore F).2.2.2.2
      (lits_slotRoRoot F.K_cap) (rk, dh) ((sMst, sAvl), sMeta) sSh ((authCodec S).qenc t) ⟨hFinp, hFs, hFq, trivial⟩ hInp hS)

private theorem slot_handle_raw_short (m : PrfMode) {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k < b.q_total)
    (aRecv : Bool → Comp pqAtomicOps m.AI.toIface [authRecvQAtomicTy, m5SlotShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R m5SlotShadowStHTy))
    (s : m5SlotShadowStHTy.denote) (t : AuthQuery S) (hq : ((authGame S).encQ t).length ≤ n)
    (hS : AbsVal.Sat pqBaseAbs w m5SlotShadowStHTy (RShp.toAbsVal 0 0 (prfN0 b k) _ (slotStHW n0N)) s)
    (hRecv : ∀ (opk : Bool) (xv : authRecvQAtomicTy.denote),
      RegimeCtx w 0 (prfN0 b k) (AuthKindFuels.ofBudget S b) → 4096 ≤ prfN0 b k →
      ValFitsW w sEnc m5SlotShadowStHTy s → ValFitsW w sEnc authRecvQAtomicTy xv →
      AbsVal.Sat pqBaseAbs w authRecvQAtomicTy (RShp.toAbsVal 0 0 (prfN0 b k) _ recvShW) xv →
      compQFit m.shortAns m.shortQ (aRecv opk) (.cons xv (.cons s (.cons ((authCodec S).qenc t) .nil)))) :
    compQFit m.shortAns m.shortQ (slotDispatchC m S (AuthKindFuels.ofBudget S b) aRecv)
      (.cons s (.cons ((authCodec S).qenc t) .nil)) := by
  rcases s with ⟨⟨⟨sMst, sAvl⟩, sMeta⟩, sSh⟩
  let F := AuthKindFuels.ofBudget S b; let N0 := prfN0 b k
  have hCtx : RegimeCtx w 0 N0 F := prf_ctx hs (Nat.zero_le _) (by clear * - hk; omega)
  have hN : 4096 ≤ N0 := (by decide : 4096 ≤ 2 ^ 32).trans (prfN0_ge32 b k)
  have hFs := valFitsW_of_sat_rshp hCtx slotStHW_capsOk hS
  have hFq : ValFitsW w sEnc (authCodec S).Q ((authCodec S).qenc t) := auth_q_fit hs hq
  refine compQFit_slotHalted_ite ?_
  exact prf_dispatch_short m hs false (k := k) (fun step => slotBaseArmC m step) (slotSendArmC m S F) aRecv
    (shadowArmC (sh := shA) (slotRoArmC m.AI F.K_cap)) (shadowArmC (sh := shA) (slotRoRootArmC m.AI F.K_cap))
    ((sMst, sAvl), sMeta) sSh t hq
    (fun step hE hCaps hSm hLits av hFav hAv =>
      compQFit_baseArm_short m hCtx hN step (.fst (.fst .v1))
        (.pair (.fst .v0) (.pair (.pair (.snd .v0) (.snd (.fst .v2))) (.snd .v2)))
        hE hCaps hSm hLits av ((sMst, sAvl), sMeta) sSh ((authCodec S).qenc t) hFav hAv hFs.1.1.1 hS.1.1.1)
    (fun opk xv hFxv hxv => slot_sendArm_short m hCtx hN opk xv sMst sAvl sMeta sSh ((authCodec S).qenc t) hFxv hFs hxv hS)
    (fun opk xv => hRecv opk xv hCtx hN hFs)
    (fun sec => compQFit_shadowArmC_gen (slotRoArmC m.AI F.K_cap) sec ((sMst, sAvl), sMeta) sSh
      (.cons ((authCodec S).qenc t) .nil) (compQFit_of_noQueriesB _ (slotRo_noQ m.AI F.K_cap S) _))
    (fun rk dh => compQFit_shadowArmC_gen (slotRoRootArmC m.AI F.K_cap) (rk, dh) ((sMst, sAvl), sMeta) sSh
      (.cons ((authCodec S).qenc t) .nil) (compQFit_of_noQueriesB _ (slotRoRoot_noQ m.AI F.K_cap S) _))

private theorem slot_handle_raw_hon (m : PrfMode) {S : Setup} {b : QueryBudget} {w n c : ℕ}
    (hs : UnboundedAuthSide S b w n) (hsum : c < b.q_total)
    (aRecv : Bool → Comp pqAtomicOps m.AI.toIface [authRecvQAtomicTy, m5SlotShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R m5SlotShadowStHTy))
    (s : m5SlotShadowStHTy.denote) (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ n)
    (hR : AbsVal.Sat pqBaseAbs w m5SlotShadowStHTy (RShp.toAbsVal 0 0 (prfN0 b c) _ (slotStHW n0N)) s)
    (hH : ∃ N1, AbsVal.Sat pqBaseAbs w m5SlotShadowStHTy (RShp.toAbsVal (n / 18) 0 N1 _ (slotStHH n0N)) s)
    (hRecv : ∀ (opk : Bool) (msg : PreKeyMsg) (xv : authRecvQAtomicTy.denote),
      AbsVal.Sat pqBaseAbs w m5SlotShadowStHTy (RShp.toAbsVal (n / 18) 0 (prfN0 b c) _ (slotStHH n0N)) s →
      ValFitsW w sEnc m5SlotShadowStHTy s → ValFitsW w sEnc (authCodec S).Q ((authCodec S).qenc t) →
      RecvHonPrem b w n c t msg xv →
      ∀ v, GMem m.AI.toIface m.honAns (wireEval (aRecv opk) (.cons xv (.cons s (.cons ((authCodec S).qenc t) .nil)))) v →
        PrfHonPost w n slotStHH t v) :
    ∀ v ∈ gsupp m.AI.toIface m.honAns (wireEval (slotDispatchC m S (AuthKindFuels.ofBudget S b) aRecv)
      (.cons s (.cons ((authCodec S).qenc t) .nil))), PrfHonPost w n slotStHH t v := by
  rcases s with ⟨⟨⟨sMst, sAvl⟩, sMeta⟩, sSh⟩; obtain ⟨N1, hSN1⟩ := hH
  let F := AuthKindFuels.ofBudget S b; let N0 := prfN0 b c
  have hS := sat_replace_N0_of_natLeB m5SlotShadowStHTy (slotStHW n0N) (slotStHH n0N) slotSt_natLeB _ hR hSN1
  have hCtx : RegimeCtx w (n / 18) N0 F := prf_ctx hs (prf_n_div18_le hs).2 (by clear * - hsum; omega)
  have hN : 4096 ≤ N0 := (by decide : 4096 ≤ 2 ^ 32).trans (prfN0_ge32 b c)
  have hFs := valFitsW_of_sat_rshp hCtx slotStHH_capsOk hS
  have hFq : ValFitsW w sEnc (authCodec S).Q ((authCodec S).qenc t) := auth_q_fit hs ht
  refine gsupp_slotHalted_ite ⟨aNone_rdec_le hs.2.1 t, ⟨N0, hS⟩⟩ ?_
  exact prf_dispatch_hon m hs false (c := c) slotShadowStH slotShadowH_toNext (fun h hs' => sat_rshp_step slotStHH_leShift hs' h)
    (fun step => slotBaseArmC m step) (slotSendArmC m S F) aRecv
    (shadowArmC (sh := shA) (slotRoArmC m.AI F.K_cap)) (shadowArmC (sh := shA) (slotRoRootArmC m.AI F.K_cap))
    ((sMst, sAvl), sMeta) sSh t ht hS
    (fun step hE hCaps hSm hLits av hFav hAv =>
      gmem_baseArm_hon m hCtx hN (slotShadowStH nNext) step (.fst (.fst .v1))
        (.pair (.fst .v0) (.pair (.pair (.snd .v0) (.snd (.fst .v2))) (.snd .v2)))
        hE hCaps hSm hLits av ((sMst, sAvl), sMeta) sSh ((authCodec S).qenc t) hFav hAv hFs.1.1.1 hS.1.1.1 hS.2
        fun _ hr1 hr2 => ⟨hr1, ⟨⟨hr2, sat_rshp_toNext roAvl_toNext hS.1.1.2⟩, sat_rshp_toNext slotMetaH_toNext hS.1.2⟩⟩)
    (fun opk xv hxvH hFxv =>
      slot_sendArm_hon m hs hCtx hN (prfN0_step b c) opk t xv sMst sAvl sMeta sSh hS hFs hFq hxvH hFxv)
    (fun opk msg xv => hRecv opk msg xv hS hFs hFq)
    (fun sec hEq hSec v hv => gmem_slotRoAny_hon m hCtx hN (PB 192) bMaxM
      (slotRoArmC m.AI F.K_cap (Γ := [])) (slotRoArmC aiPrfMk F.K_cap (Γ := [])) (slotRoArmC m.AI F.K_cap (Γ := [(authCodec S).Q]))
      (m.toMk_slotRo F.K_cap) (compRename_slotRo m.AI F.K_cap S) (eval_slotRo_hon F.K_cap S) (capsOk_prfCore F).2.2.2.1
      (lits_slotRo F.K_cap) sec ((sMst, sAvl), sMeta) sSh ((authCodec S).qenc t)
      ⟨by rw [hEq] at hFq; exact hFq, hFs, hFq, trivial⟩ hSec hS hv)
    (fun rk dh hEq hInp v hv => gmem_slotRoAny_hon m hCtx hN (.prod (PB 32) (PB 32)) (bMaxM, bMaxM)
      (slotRoRootArmC m.AI F.K_cap (Γ := [])) (slotRoRootArmC aiPrfMk F.K_cap (Γ := [])) (slotRoRootArmC m.AI F.K_cap (Γ := [(authCodec S).Q]))
      (m.toMk_slotRoRoot F.K_cap) (compRename_slotRoRoot m.AI F.K_cap S) (eval_slotRoRoot_hon F.K_cap S) (capsOk_prfCore F).2.2.2.2
      (lits_slotRoRoot F.K_cap) (rk, dh) ((sMst, sAvl), sMeta) sSh ((authCodec S).qenc t)
      ⟨by rw [hEq] at hFq; exact hFq, hFs, hFq, trivial⟩ hInp hS hv)

private theorem slotRecv_dom (m : PrfMode) {S : Setup} {w N0 c0 : ℕ} {F : AuthKindFuels}
    (hCtx : RegimeCtx w 0 N0 F) (hN : 4096 ≤ N0) (hc0 : c0 ≤ 4450000000) (opk : Bool)
    {J : Iface pqSig m.T} (tl : TagLift J m.AI)
    (cLeg : Comp pqxdhOps J [.prod (.prod (.prod authM5StateTy m5SlotMetaTy) recvQTy) idealShadowTy]
      (.prod m5SlotResLegTy idealShadowTy))
    (hEval : checkWp1 (((prfRespOnOutW, prfM5StShpW nNext), slotMetaShpW nNext), prfIdealShpW nNext)
      c0 900000000 200000 0 (evalCompR m.AI.toIface m.hooksDom true (tsSlotRecv opk)
        (env1 (((prfM5StShpW n0N, slotMetaShpW n0N), recvShW), prfIdealShpW n0N)) (mapComp tl cLeg)) = true)
    (hCaps : CapsBox m.AI.toIface F (mapComp tl cLeg) (tsSlotRecv opk))
    (hLits : compLitsLeBI m.AI.toIface rfl 4096 (mapComp tl cLeg) = true)
    (xv : authRecvQAtomicTy.denote) (s : m5SlotShadowStHTy.denote) (qv : (authCodec S).Q.denote)
    (hFxv : ValFitsW w sEnc authRecvQAtomicTy xv)
    (hFs : ValFitsW w sEnc m5SlotShadowStHTy s) (hFq : ValFitsW w sEnc (authCodec S).Q qv)
    (hxv : AbsVal.Sat pqBaseAbs w authRecvQAtomicTy (RShp.toAbsVal 0 0 N0 _ recvShW) xv)
    (hS : AbsVal.Sat pqBaseAbs w m5SlotShadowStHTy (RShp.toAbsVal 0 0 N0 _ (slotStHW n0N)) s) :
    CompOkAt m.AI.toIface w m.rawAns m.domQ (m.siteD w)
      (shadowBindC (liftM5Comp1 tl cLeg (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2))
        (slotSyncMetaC F.K_cap .v0 (.snd (.fst .v2))))
      (.cons xv (.cons s (.cons qv .nil)))
      (fun u => AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal 0 0 N0 _ prfRespOnOutW) u.1 ∧
        AbsVal.Sat pqBaseAbs w m5SlotShadowStHTy (RShp.toAbsVal 0 0 N0 _ (slotStHW nNext)) u.2)
      (4451000000 + 900000000 * F.K_on + 200000 * F.K_ro + 25000000 * (2 * bits F.K_cap + 2)) := by
  rcases s with ⟨⟨⟨sMst, sAvl⟩, sMeta⟩, sSh⟩
  have hRecvC := m.domCert1 hCtx (Nat.zero_le _) hEval hCaps.get (tagsSmall_prf (by clear * - hN; omega) opk).2.2.2.2.1
    (compNatLitsOk_of_leBI _ rfl hN _ hLits) (.cons (((sMst, sMeta), xv), sSh) .nil)
    ⟨⟨⟨⟨hFs.1.1.1, hFs.1.2⟩, hFxv⟩, hFs.2⟩, trivial⟩ ⟨⟨⟨⟨hS.1.1.1, hS.1.2⟩, hxv⟩, hS.2⟩, trivial⟩
    (P := fun p => AbsVal.Sat pqBaseAbs w (embedTy m5SlotResLegTy)
        (RShp.toAbsVal 0 0 N0 _ ((prfRespOnOutW, prfM5StShpW nNext), slotMetaShpW nNext)) p.1 ∧
      AbsVal.Sat pqBaseAbs w shA (RShp.toAbsVal 0 0 N0 _ (prfIdealShpW nNext)) p.2)
    (fun _ h => h) (cap := c0 + 900000000 * F.K_on + 200000 * F.K_ro) (by clear * -; omega)
  refine compOkAt_mono (compOkAt_shadowBindC
    (liftM5Comp1 tl cLeg (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2))
    (slotSyncMetaC F.K_cap .v0 (.snd (.fst .v2))) xv ((sMst, sAvl), sMeta) sSh (.cons qv .nil)
    (P1 := fun tv sh' => AbsVal.Sat pqBaseAbs w (embedTy m5SlotResLegTy)
        (RShp.toAbsVal 0 0 N0 _ ((prfRespOnOutW, prfM5StShpW nNext), slotMetaShpW nNext)) tv ∧
      AbsVal.Sat pqBaseAbs w shA (RShp.toAbsVal 0 0 N0 _ (prfIdealShpW nNext)) sh')
    (P2 := fun r1 s1 sh1 => AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal 0 0 N0 _ prfRespOnOutW) r1 ∧
      AbsVal.Sat pqBaseAbs w m5SlotShadowStTy (RShp.toAbsVal 0 0 N0 _ (slotShadowStW nNext)) s1 ∧
      AbsVal.Sat pqBaseAbs w shA (RShp.toAbsVal 0 0 N0 _ (prfIdealShpW nNext)) sh1)
    (w1 := c0 + 900000000 * F.K_on + 200000 * F.K_ro) (w2 := 1000000 + 25000000 * (2 * bits F.K_cap + 2))
    ⟨hFxv, hFs, hFq, trivial⟩
    (compOkAt_liftM5Comp1_raw tl cLeg (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2)
      (.cons xv (.cons ((sMst, sAvl), sMeta) (.cons sSh (.cons qv .nil))))
      ⟨hFxv, hFs.1, hFs.2, hFq, trivial⟩ ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩ rfl hRecvC)
    fun tv _ hftv _ htv => compOkAt_mono
      (compOkAt_slotSyncMetaC_dom m hCtx hN
        (.cons tv (.cons xv (.cons (t := m5SlotShadowStTy) ((sMst, sAvl), sMeta) (.cons qv .nil))))
        ⟨hftv, hFxv, hFs.1, hFq, trivial⟩ .v0 (.snd (.fst .v2)) trivial trivial rfl rfl htv.1 hS.1.1.2)
      (fun p hp => ⟨hp.1, hp.2, htv.2⟩) le_rfl)
    (fun _ h => h) (by clear * - hc0; omega)

private theorem slotFinish_raw (m : PrfMode) {S : Setup} {b : QueryBudget} {w n c : ℕ}
    (hs : UnboundedAuthSide S b w n) (hc : c ≤ b.q_total)
    {s : m5SlotShadowStHTy.denote}
    (hR : AbsVal.Sat pqBaseAbs w m5SlotShadowStHTy (RShp.toAbsVal 0 0 (prfN0 b c) _ (slotStHW n0N)) s) (bv : Bool) :
    let m0 := authKindCounts b 0
    CompOkAt m.AI.toIface w m.rawAns m.domQ (m.siteD w)
      (shadowFstC (sh := shA) (.ret (I := m.AI.toIface) (slotForgedAtomE .v0))) (.cons s (.cons (t := .bool) bv .nil))
      (fun _ => True) (1000000000 + 500000000 * (m0 * (m0 + 1))) ∧
    compQFit m.shortAns m.shortQ (shadowFstC (sh := shA) (.ret (I := m.AI.toIface) (slotForgedAtomE .v0)))
      (.cons s (.cons (t := .bool) bv .nil)) := by
  rcases s with ⟨sSlot, sSh⟩
  have hFs := valFitsW_of_sat_rshp (prf_ctx hs (M := 0) (k := c) (Nat.zero_le _) (by omega)) slotStHW_capsOk hR
  exact ⟨compOkAt_mono
    (compOkAt_shadowFstC (.ret (I := m.AI.toIface) (slotForgedAtomE .v0)) sSlot sSh (.cons (t := .bool) bv .nil)
      ⟨hFs, trivial, trivial⟩ (compOkAt_ret (t := .bool) (cap := 0) trivial trivial (by dsimp only [exprWork]; rw [m.siteD_opX]; rfl)))
    (fun _ h => h) (Nat.zero_le _), compQFit_of_noQueriesB _ (by krfl) _⟩

private theorem slotRecv_hon (m : PrfMode) {S : Setup} {b : QueryBudget} {w n c : ℕ}
    (hs : UnboundedAuthSide S b w n) (hsum : c < b.q_total)
    {F : AuthKindFuels} (hFeq : F = AuthKindFuels.ofBudget S b) (opk : Bool)
    {J : Iface pqSig m.T}
    (tl : TagLift J m.AI)
    (cLeg : Comp pqxdhOps J [.prod (.prod (.prod authM5StateTy m5SlotMetaTy) recvQTy) idealShadowTy]
      (.prod m5SlotResLegTy idealShadowTy))
    (hEvalSt : checkHon1 (t := embedTy _)
      (((RShp.join authRespAtomicTy prfRespOnOutW (respRecvOutH S), prfM5StShpH nNext), slotMetaShpH nNext), prfIdealShpH nNext)
      (evalCompR m.AI.toIface m.hooksHon true (tsSlotRecv opk)
        (env1 (((prfM5StShpH n0N, slotMetaShpH n0N), recvShW), prfIdealShpH n0N)) (mapComp tl cLeg)) = true)
    (hEvalHon : checkHon1 (t := embedTy _) (((respRecvOutH S, prfM5StShpH nNext), slotMetaShpH nNext), prfIdealShpH nNext)
      (evalCompR m.AI.toIface m.hooksHon true (tsSlotRecv opk)
        (env1 (((prfM5StShpH n0N, slotMetaShpH n0N), recvShH), prfIdealShpH n0N)) (mapComp tl cLeg)) = true)
    (hEvalShort : checkHon1 (t := embedTy _) (((respRecvShortKemOutH S, prfM5StShpH nNext), slotMetaShpH nNext), prfIdealShpH nNext)
      (evalCompR m.AI.toIface m.hooksHon true (tsSlotRecv opk)
        (env1 (((prfM5StShpH n0N, slotMetaShpH n0N), recvShShortH), prfIdealShpH n0N)) (mapComp tl cLeg)) = true)
    (hCaps : CapsBox m.AI.toIface F (mapComp tl cLeg) (tsSlotRecv opk))
    (hLits : compLitsLeBI m.AI.toIface rfl 4096 (mapComp tl cLeg) = true)
    (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ n)
    (msg : PreKeyMsg) (xv : authRecvQAtomicTy.denote) (s : m5SlotShadowStHTy.denote)
    (hS : AbsVal.Sat pqBaseAbs w m5SlotShadowStHTy (RShp.toAbsVal (n / 18) 0 (prfN0 b c) _ (slotStHH n0N)) s)
    (hFs : ValFitsW w sEnc m5SlotShadowStHTy s) (hFq : ValFitsW w sEnc (authCodec S).Q ((authCodec S).qenc t))
    (hP : RecvHonPrem b w n c t msg xv)
    {v : (Ty.prod (authCodec S).R m5SlotShadowStHTy).denote}
    (hv : GMem m.AI.toIface m.honAns (wireEval
      (shadowBindC (liftM5Comp1 tl cLeg (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2))
        (slotSyncMetaC F.K_cap .v0 (.snd (.fst .v2))))
      (.cons xv (.cons s (.cons ((authCodec S).qenc t) .nil)))) v) :
    PrfHonPost w n slotStHH t v := by
  subst hFeq
  rcases s with ⟨⟨⟨sMst, sAvl⟩, sMeta⟩, sSh⟩
  let F := AuthKindFuels.ofBudget S b; let N0 := prfN0 b c
  have hCtx : RegimeCtx w (n / 18) N0 F := prf_ctx hs (prf_n_div18_le hs).2 (by clear * - hsum; omega)
  have hN : 4096 ≤ N0 := (by decide : 4096 ≤ 2 ^ 32).trans (prfN0_ge32 b c)
  obtain ⟨tv, htv, hp, hvSh⟩ := gmem_shadowBindC
    (liftM5Comp1 tl cLeg (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2))
    (slotSyncMetaC F.K_cap .v0 (.snd (.fst .v2))) xv ((sMst, sAvl), sMeta) sSh (.cons ((authCodec S).qenc t) .nil) hv
  have htv' := gmem_liftM5Comp1 tl cLeg _ _ htv
  obtain ⟨hRlen, hFtv1, hResS, hSh'⟩ := prf_recv_hon_core m hs hsum (F := F) rfl
    (stPT := .prod authM5StateTy m5SlotMetaTy) (resPT := m5SlotResLegTy)
    (prfM5StShpH n0N, slotMetaShpH n0N)
    ((RShp.join authRespAtomicTy prfRespOnOutW (respRecvOutH S), prfM5StShpH nNext), slotMetaShpH nNext)
    ((respRecvOutH S, prfM5StShpH nNext), slotMetaShpH nNext)
    ((respRecvShortKemOutH S, prfM5StShpH nNext), slotMetaShpH nNext)
    (fun p => p.1.1) (fun h => h.1.1) (fun h => h.1.1) (mapComp tl cLeg) hEvalSt hEvalHon hEvalShort hCaps
    (tagsSmall_prf (by clear * - hN; omega) opk).2.2.2.2.1 hLits
    t ht msg xv (sMst, sMeta) sSh ⟨⟨⟨⟨hFs.1.1.1, hFs.1.2⟩, hP.2.2.2.2.2⟩, hFs.2⟩, trivial⟩
    ⟨hS.1.1.1, hS.1.2⟩ hS.2 hP (by krfl) htv'
  obtain ⟨hv1, hv211, hv22, hSync⟩ := gmem_slotSyncMetaC_hon m hCtx hN
    (.cons tv.1 (.cons xv (.cons (t := m5SlotShadowStTy) ((sMst, sAvl), sMeta) (.cons ((authCodec S).qenc t) .nil))))
    ⟨hFtv1, hP.2.2.2.2.2, hFs.1, hFq, trivial⟩ .v0 (.snd (.fst .v2)) trivial trivial hResS.1.2 hS.1.1.2 hp
  exact ⟨hv1.symm ▸ hRlen, ⟨prfN0 b (c + 1), sat_rshp_step slotStHH_leShift (prfN0_step b c)
    ⟨⟨⟨hv211.symm ▸ hResS.1.2, hSync⟩, hv22.symm ▸ hResS.2⟩, hvSh.symm ▸ hSh'⟩⟩⟩

private theorem slotRecv_short (m : PrfMode) {S : Setup} {w N0 : ℕ} {F : AuthKindFuels}
    (hCtx : RegimeCtx w 0 N0 F) (hN : 4096 ≤ N0) (opk : Bool)
    {J : Iface pqSig m.T} (tl : TagLift J m.AI)
    (cLeg : Comp pqxdhOps J
      [.prod (.prod (.prod authM5StateTy m5SlotMetaTy) recvQTy) idealShadowTy] (.prod m5SlotResLegTy idealShadowTy))
    (hEval32 : checkShort (evalCompR pqPrfMkIface pqMkHooksShort true (tsSlotRecv opk)
      (env1 (((prfM5StShpW n0N, slotMetaShpW n0N), recvShLen32), prfIdealShpW n0N))
      (m.toMk (mapComp tl cLeg))) = true)
    (hCaps : CapsOk F (compLoopCaps pqPrfMkIface (m.toMk (mapComp tl cLeg))) (tsSlotRecv opk))
    (hLits : compLitsLeBI pqPrfMkIface rfl 4096 (m.toMk (mapComp tl cLeg)) = true)
    (xv : authRecvQAtomicTy.denote) (s : m5SlotShadowStHTy.denote) (qv : (authCodec S).Q.denote)
    (hFxv : ValFitsW w sEnc authRecvQAtomicTy xv) (hFs : ValFitsW w sEnc m5SlotShadowStHTy s)
    (hxv : AbsVal.Sat pqBaseAbs w authRecvQAtomicTy (RShp.toAbsVal 0 0 N0 _ recvShW) xv)
    (hS : AbsVal.Sat pqBaseAbs w m5SlotShadowStHTy (RShp.toAbsVal 0 0 N0 _ (slotStHW n0N)) s)
    (hNe32 : ¬(xv.2.2.2.1.1.length = 32 ∧ xv.2.2.2.1.2.1.length = 32 ∧ xv.2.2.2.2.1.length = 32) →
      compQFit m.shortAns m.shortQ (mapComp tl cLeg) (.cons (((s.1.1.1, s.1.2), xv), s.2) .nil)) :
    compQFit m.shortAns m.shortQ
      (shadowBindC (sh := shA) (liftM5Comp1 tl cLeg (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2))
        (slotSyncMetaC F.K_cap .v0 (.snd (.fst .v2))))
      (.cons xv (.cons s (.cons qv .nil))) := by
  rcases s with ⟨⟨⟨sMst, sAvl⟩, sMeta⟩, sSh⟩
  have hQ : compQFit m.shortAns m.shortQ (mapComp tl cLeg) (.cons (((sMst, sMeta), xv), sSh) .nil) := by
    by_cases h32 : xv.2.2.2.1.1.length = 32 ∧ xv.2.2.2.1.2.1.length = 32 ∧ xv.2.2.2.2.1.length = 32
    · exact m.ofToMk_short (mapComp tl cLeg)
        (cert_mk_short1 hCtx (Nat.zero_le _) hEval32 hCaps (tagsSmall_prf (by clear * - hN; omega) opk).2.2.2.2.1
          (compNatLitsOk_of_leBI _ rfl hN _ hLits)
          (.cons (((sMst, sMeta), xv), sSh) .nil) ⟨⟨⟨⟨hFs.1.1.1, hFs.1.2⟩, hFxv⟩, hFs.2⟩, trivial⟩
          ⟨⟨⟨⟨hS.1.1.1, hS.1.2⟩, recvShLen32_sat hxv h32.1 h32.2.1 h32.2.2⟩, hS.2⟩, trivial⟩)
    · exact hNe32 h32
  exact compQFit_shadowBindC_gen (liftM5Comp1 tl cLeg _)
    (slotSyncMetaC F.K_cap .v0 (.snd (.fst .v2))) xv ((sMst, sAvl), sMeta) sSh (.cons qv .nil)
    (compQFit_liftM5Comp1_gen tl cLeg _ _ hQ)
    fun _ => compQFit_slotSyncMetaC_noQ F.K_cap _ _ _

end SlotShared

section ArmCkRecv

private theorem slotRecvP_short_ne32 (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    (mst : authM5AtomicTy.denote) (sMeta : m5SlotMetaAtomTy.denote)
    (xv : authRecvQAtomicTy.denote) (sh : shA.denote)
    (hne : ¬(xv.2.2.2.1.1.length = 32 ∧ xv.2.2.2.1.2.1.length = 32 ∧ xv.2.2.2.2.1.length = 32)) :
    compQFit pqPrimShortRawAns AuShortPTag (rawPrimLift1 (m5SlotRecvPrimClosedHC S K_on K_ro opk))
      (.cons (((mst, sMeta), xv), sh) .nil) := by
  refine compQFit_of_embedPrim_mk_short _ ?_
  unfold rawPrimLift1; rw [← mapComp_tlPrfMk_liftPrimComp]
  change ShortMkOK (liftPrimComp (C := _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle)
      (m5SlotRecvPrimClosedHC S K_on K_ro opk)) (.cons (((mst, sMeta), xv), sh) .nil)
  unfold m5SlotRecvPrimClosedHC m5SlotRecvPrimHC
  exact shortPrim_letV_mk (shortPrim_letV_mk (shortPrim_letV_mk (shortPrim_letV_mk
    (shortPrim_bind_none (prepareAuthM5RecvHC_short_ne32 false S K_on opk _ _ _ _ hne) shortMkOK_ret))))

private theorem ckRecv_noQInit (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :
    compQPred (fun _ => false) (reSampC (ckFlavor.sampFn w hw) (ckPackCfg.canonC (ckPackCfg.initClamp (prfCkRecvKindInitCH S b)))) = true := by
  krfl

private theorem prfCkRecvKindHandleCH_eq (S : Setup) (F : AuthKindFuels) :
    prfCkRecvKindHandleCH S F = slotDispatchC primMode S F (ckRecvArm_recvH S F) := rfl

private theorem ckRecv_handle_dom (S : Setup) {b w n k} (hs : UnboundedAuthSide S b w n) (hk : k < b.q_total)
    {s : m5SlotShadowStHTy.denote}
    (hS : AbsVal.Sat pqBaseAbs w m5SlotShadowStHTy (RShp.toAbsVal 0 0 (prfN0 b k) _ (slotStHW n0N)) s)
    (t : AuthQuery S) (hq : ((authGame S).encQ t).length ≤ n) :
    CompOkAt ckFlavor.I w ckPackCfg.rawAns ckPackCfg.domQ (ckPackCfg.siteD w)
      (prfCkRecvKindHandleCH S (AuthKindFuels.ofBudget S b)) (.cons s (.cons ((authCodec S).qenc t) .nil))
      (prfDomPost w b k slotStHW t) (prfDomWork b n (m5CkRecvSplitNums S b).cOn (m5CkRecvSplitNums S b).cOff t) := by
  rw [prfCkRecvKindHandleCH_eq]; dsimp only [ckPackCfg, ckFlavor]
  let F := AuthKindFuels.ofBudget S b
  exact slot_handle_raw_dom primMode hs hk (cOnNum := (m5CkRecvSplitNums S b).cOn)
    (cOffNum := (m5CkRecvSplitNums S b).cOff) (by rw [m5CkRecvSplitNums_cOn]; omega)
    (by rw [m5CkRecvSplitNums_cOff]) (ckRecvArm_recvH S F) s t hq hS
    (fun opk xv hCtx hN hFs hFq hFxv hxv => by
      have hCaps := CapsBox.mk (capsOk_slotRecvP S F opk).1
      exact slotRecv_dom primMode hCtx hN le_rfl opk tlAuthPrim
        (m5SlotRecvPrimClosedHC S F.K_on F.K_ro opk) (eval_slotRecvP_dom S F.K_on F.K_ro opk)
        hCaps (lits_slotRecvP S F.K_on F.K_ro opk) xv s ((authCodec S).qenc t) hFxv hFs hFq hxv hS)

private theorem ckRecv_handle_short (S : Setup) {b w n k} (hs : UnboundedAuthSide S b w n) (hk : k < b.q_total)
    {s : m5SlotShadowStHTy.denote}
    (hS : AbsVal.Sat pqBaseAbs w m5SlotShadowStHTy (RShp.toAbsVal 0 0 (prfN0 b k) _ (slotStHW n0N)) s)
    (t : AuthQuery S) (hq : ((authGame S).encQ t).length ≤ n) :
    compQFit ckPackCfg.shortAns ckPackCfg.shortQ (prfCkRecvKindHandleCH S (AuthKindFuels.ofBudget S b))
      (.cons s (.cons ((authCodec S).qenc t) .nil)) := by
  rw [prfCkRecvKindHandleCH_eq]; dsimp only [ckPackCfg]
  let F := AuthKindFuels.ofBudget S b
  exact slot_handle_raw_short primMode hs hk (ckRecvArm_recvH S F) s t hq hS
    (fun opk xv hCtx hN hFs hFxv hxv => slotRecv_short primMode hCtx hN opk tlAuthPrim (m5SlotRecvPrimClosedHC S F.K_on F.K_ro opk)
      (eval_slotRecvP_short32 S F.K_on F.K_ro opk) (capsOk_slotRecvP S F opk).2
      (by change compLitsLeBI pqPrfMkIface rfl 4096 (rawMkPrimLift1 _) = true
          rw [rawMkPrimLift1, compLitsLeBI_embedPrim]; exact lits_slotRecvP S F.K_on F.K_ro opk)
      xv s ((authCodec S).qenc t) hFxv hFs hxv hS (slotRecvP_short_ne32 S F.K_on F.K_ro opk s.1.1.1 s.1.2 xv s.2))

private theorem ckRecv_handle_hon (S : Setup) {b w n c} (hs : UnboundedAuthSide S b w n) (hsum : c < b.q_total)
    {s : m5SlotShadowStHTy.denote}
    (hR : AbsVal.Sat pqBaseAbs w m5SlotShadowStHTy (RShp.toAbsVal 0 0 (prfN0 b c) _ (slotStHW n0N)) s)
    (hH : ∃ N1, AbsVal.Sat pqBaseAbs w m5SlotShadowStHTy (RShp.toAbsVal (n / 18) 0 N1 _ (slotStHH n0N)) s)
    (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ n) :
    ∀ v ∈ gsupp ckFlavor.I ckFlavor.HonAnsR
      (wireEval (prfCkRecvKindHandleCH S (AuthKindFuels.ofBudget S b)) (.cons s (.cons ((authCodec S).qenc t) .nil))),
      PrfHonPost w n slotStHH t v := by
  rw [prfCkRecvKindHandleCH_eq]; dsimp only [ckFlavor]
  let F := AuthKindFuels.ofBudget S b
  exact slot_handle_raw_hon primMode hs hsum (ckRecvArm_recvH S F) s t ht hR hH
    (fun opk msg xv hS hFs hFq hP _ hv => by
      have hCaps := CapsBox.mk (capsOk_slotRecvP S F opk).1
      exact slotRecv_hon primMode hs hsum (F := F) rfl opk tlAuthPrim
        (m5SlotRecvPrimClosedHC S F.K_on F.K_ro opk) (eval_slotRecvP_honSt S F.K_on F.K_ro opk)
        (eval_slotRecvP_hon S F.K_on F.K_ro opk) (eval_slotRecvP_shortKem S F.K_on F.K_ro opk)
        hCaps (lits_slotRecvP S F.K_on F.K_ro opk) t ht msg xv s hS hFs hFq hP hv)

/-- Dynamic shape, `exactX`, and honest-run bundle for Audit-M5 Arm 6 (`ckRecv`). -/
noncomputable def m5CkRecvShape (S : Setup) :
    M5PrfShapePack ckFlavor S (canonM5CkRecvR S) (m5CkRecvSplitNums S) :=
  mkPrfShapePack ckFlavor ckPackCfg S (prfCkRecvKindInitCH S)
    (fun b => prfCkRecvKindHandleCH S (AuthKindFuels.ofBudget S b))
    (fun _ => prfCkRecvKindFinishCH) (m5CkRecvSplitNums S)
    slotStHW slotStHH slotStHW_capsOk (ckRecvH_pqAuthMFOpB S) (ckRecv_inRange_all S) (ckRecv_noQInit S)
    (fun {b w n} hs x => by
      have hCtx := prf_ctx hs (M := 0) (k := 0) (Nat.zero_le _) (Nat.zero_le _)
      have hN : 4096 ≤ prfN0 b 0 := (by decide : 4096 ≤ 2 ^ 32).trans (prfN0_ge32 b 0)
      have hx' := ck_pbPair32_take_sat (w := w) (M := 0) (N0 := prfN0 b 0) x
      have hFx' := valFitsW_of_sat_rshp hCtx (by krfl) hx'
      exact prfInitWrap_slot hCtx (Nat.zero_le _) hN rfl (prfM5StShpW n0N) (slotMetaShpW n0N) (prfIdealShpW n0N) _ _ hFx'
        (cert_prim_dom1 hCtx (Nat.zero_le _) (eval_ckRecvInit_dom S b) trivial trivial
          (lits_ckRecvInit S b (by have := prfN0_ge_three_q b; omega))
          (.cons (t := .prod (PB 32) (PB 32)) (x.1.take 32, x.2.take 32) .nil) ⟨hFx', trivial⟩ ⟨hx', trivial⟩
          (fun _ h => h) (cap := 60000) (by omega)))
    (fun {_ _ _ _} hs hk {_} hS t hq => ckRecv_handle_dom S hs hk hS t hq)
    (fun {_ _ _ _} hs hk {_} hS t hq => ckRecv_handle_short S hs hk hS t hq)
    (fun {_ _ _ _} hs hc {_} hR bv => slotFinish_raw primMode hs hc hR bv)
    (fun {b w n} hs x => by
      have hCtx := prf_ctx hs (M := n / 18) (k := 0) (prf_n_div18_le hs).2 (Nat.zero_le _)
      have hN : 4096 ≤ prfN0 b 0 := (by decide : 4096 ≤ 2 ^ 32).trans (prfN0_ge32 b 0)
      have hx' := ck_pbPair32_take_sat (w := w) (M := n / 18) (N0 := prfN0 b 0) x
      have hFx' := valFitsW_of_sat_rshp hCtx (by krfl) hx'
      obtain ⟨c1, hLeg⟩ := cert_prim_hon1 hCtx (eval_ckRecvInit_hon S b) trivial trivial
        (lits_ckRecvInit S b (by have := prfN0_ge_three_q b; omega))
        (.cons (t := .prod (PB 32) (PB 32)) (x.1.take 32, x.2.take 32) .nil) ⟨hFx', trivial⟩ ⟨hx', trivial⟩
      exact ⟨c1 + 700000, prfInitWrap_slot hCtx (prf_n_div18_le hs).1 hN rfl (prfM5StShpH n0N) (slotMetaShpH n0N)
        (prfIdealShpH n0N) _ _ hFx' hLeg⟩)
    (fun {_ _ _ _} hs hsum {_} hR hH t ht => ckRecv_handle_hon S hs hsum hR hH t ht)

end ArmCkRecv

section ArmMkRecv

private theorem slotRecvC_short_ne32 (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    (mst : authM5AtomicTy.denote) (sMeta : m5SlotMetaAtomTy.denote)
    (xv : authRecvQAtomicTy.denote) (sh : shA.denote)
    (hne : ¬(xv.2.2.2.1.1.length = 32 ∧ xv.2.2.2.1.2.1.length = 32 ∧ xv.2.2.2.2.1.length = 32)) :
    compQFit pqMkShortRawAns AuMkShortDom (rawMkLift1 (m5SlotRecvChalClosedHC S K_on K_ro opk))
      (.cons (((mst, sMeta), xv), sh) .nil) := by
  change ShortMkOK (m5SlotRecvChalClosedHC S K_on K_ro opk) (.cons (((mst, sMeta), xv), sh) .nil)
  unfold m5SlotRecvChalClosedHC m5SlotRecvChalHC
  exact shortMkOK_letV (shortMkOK_letV (shortMkOK_letV (shortMkOK_letV
    (shortMkOK_bind_prim_none (prepareAuthM5RecvHC_short_ne32 false S K_on opk _ _ _ _ hne) shortMkOK_ret))))

private theorem mkRecv_noQInit (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :
    compQPred (fun _ => false) (reSampC (mkFlavor.sampFn w hw) (mkPackCfg.canonC (mkPackCfg.initClamp (prfMkRecvKindInitCH S b)))) = true := by
  krfl

private theorem prfMkRecvKindHandleCH_eq (S : Setup) (F : AuthKindFuels) :
    prfMkRecvKindHandleCH S F = slotDispatchC mkMode S F (mkRecvArm_recvH S F) := rfl

private theorem mkRecv_handle_dom (S : Setup) {b w n k} (hs : UnboundedAuthSide S b w n) (hk : k < b.q_total)
    {s : m5SlotShadowStHTy.denote}
    (hS : AbsVal.Sat pqBaseAbs w m5SlotShadowStHTy (RShp.toAbsVal 0 0 (prfN0 b k) _ (slotStHW n0N)) s)
    (t : AuthQuery S) (hq : ((authGame S).encQ t).length ≤ n) :
    CompOkAt mkFlavor.I w mkPackCfg.rawAns mkPackCfg.domQ (mkPackCfg.siteD w)
      (prfMkRecvKindHandleCH S (AuthKindFuels.ofBudget S b)) (.cons s (.cons ((authCodec S).qenc t) .nil))
      (prfDomPost w b k slotStHW t) (prfDomWork b n (m5MkRecvSplitNums S b).cOn (m5MkRecvSplitNums S b).cOff t) := by
  rw [prfMkRecvKindHandleCH_eq]; dsimp only [mkPackCfg, mkFlavor]
  let F := AuthKindFuels.ofBudget S b
  exact slot_handle_raw_dom mkMode hs hk (cOnNum := (m5MkRecvSplitNums S b).cOn)
    (cOffNum := (m5MkRecvSplitNums S b).cOff) (by rw [m5MkRecvSplitNums_cOn]; omega)
    (by rw [m5MkRecvSplitNums_cOff]) (mkRecvArm_recvH S F) s t hq hS
    (fun opk xv hCtx hN hFs hFq hFxv hxv => by
      have hCaps := CapsBox.mk (capsOk_slotRecvC S F opk)
      exact slotRecv_dom mkMode hCtx hN (by decide) opk tlPrfMk
        (m5SlotRecvChalClosedHC S F.K_on F.K_ro opk) (eval_slotRecvC_dom S F.K_on F.K_ro opk)
        hCaps (lits_slotRecvC S F.K_on F.K_ro opk) xv s ((authCodec S).qenc t) hFxv hFs hFq hxv hS)

private theorem mkRecv_handle_short (S : Setup) {b w n k} (hs : UnboundedAuthSide S b w n) (hk : k < b.q_total)
    {s : m5SlotShadowStHTy.denote}
    (hS : AbsVal.Sat pqBaseAbs w m5SlotShadowStHTy (RShp.toAbsVal 0 0 (prfN0 b k) _ (slotStHW n0N)) s)
    (t : AuthQuery S) (hq : ((authGame S).encQ t).length ≤ n) :
    compQFit mkPackCfg.shortAns mkPackCfg.shortQ (prfMkRecvKindHandleCH S (AuthKindFuels.ofBudget S b))
      (.cons s (.cons ((authCodec S).qenc t) .nil)) := by
  rw [prfMkRecvKindHandleCH_eq]; dsimp only [mkPackCfg]
  let F := AuthKindFuels.ofBudget S b
  exact slot_handle_raw_short mkMode hs hk (mkRecvArm_recvH S F) s t hq hS
    (fun opk xv hCtx hN hFs hFxv hxv => slotRecv_short mkMode hCtx hN opk tlPrfMk (m5SlotRecvChalClosedHC S F.K_on F.K_ro opk)
      (eval_slotRecvC_short32 S F.K_on F.K_ro opk) (capsOk_slotRecvC S F opk) (lits_slotRecvC S F.K_on F.K_ro opk)
      xv s ((authCodec S).qenc t) hFxv hFs hxv hS (slotRecvC_short_ne32 S F.K_on F.K_ro opk s.1.1.1 s.1.2 xv s.2))

private theorem mkRecv_handle_hon (S : Setup) {b w n c} (hs : UnboundedAuthSide S b w n) (hsum : c < b.q_total)
    {s : m5SlotShadowStHTy.denote}
    (hR : AbsVal.Sat pqBaseAbs w m5SlotShadowStHTy (RShp.toAbsVal 0 0 (prfN0 b c) _ (slotStHW n0N)) s)
    (hH : ∃ N1, AbsVal.Sat pqBaseAbs w m5SlotShadowStHTy (RShp.toAbsVal (n / 18) 0 N1 _ (slotStHH n0N)) s)
    (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ n) :
    ∀ v ∈ gsupp mkFlavor.I mkFlavor.HonAnsR
      (wireEval (prfMkRecvKindHandleCH S (AuthKindFuels.ofBudget S b)) (.cons s (.cons ((authCodec S).qenc t) .nil))),
      PrfHonPost w n slotStHH t v := by
  rw [prfMkRecvKindHandleCH_eq]; dsimp only [mkFlavor]
  let F := AuthKindFuels.ofBudget S b
  exact slot_handle_raw_hon mkMode hs hsum (mkRecvArm_recvH S F) s t ht hR hH
    (fun opk msg xv hS hFs hFq hP _ hv => by
      have hCaps := CapsBox.mk (capsOk_slotRecvC S F opk)
      exact slotRecv_hon mkMode hs hsum (F := F) rfl opk tlPrfMk
        (m5SlotRecvChalClosedHC S F.K_on F.K_ro opk) (eval_slotRecvC_honSt S F.K_on F.K_ro opk)
        (eval_slotRecvC_hon S F.K_on F.K_ro opk) (eval_slotRecvC_shortKem S F.K_on F.K_ro opk)
        hCaps (lits_slotRecvC S F.K_on F.K_ro opk) t ht msg xv s hS hFs hFq hP hv)

/-- Dynamic shape, `exactX`, and honest-run bundle for Audit-M5 Arm 8 (`mkRecv`). -/
noncomputable def m5MkRecvShape (S : Setup) :
    M5PrfShapePack mkFlavor S (canonM5MkRecvR S) (m5MkRecvSplitNums S) :=
  mkPrfShapePack mkFlavor mkPackCfg S (prfMkRecvKindInitCH S)
    (fun b => prfMkRecvKindHandleCH S (AuthKindFuels.ofBudget S b))
    (fun _ => prfMkRecvKindFinishCH) (m5MkRecvSplitNums S)
    slotStHW slotStHH slotStHW_capsOk (mkRecvH_pqAuthMFOpB S) (mkRecv_inRange_all S) (mkRecv_noQInit S)
    (fun {b w n} hs u => by
      have hCtx := prf_ctx hs (M := 0) (k := 0) (Nat.zero_le _) (Nat.zero_le _)
      have hN : 4096 ≤ prfN0 b 0 := (by decide : 4096 ≤ 2 ^ 32).trans (prfN0_ge32 b 0)
      exact prfInitWrap_slot hCtx (Nat.zero_le _) hN rfl (prfM5StShpW n0N) (slotMetaShpW n0N) (prfIdealShpW n0N) _ u trivial
        (cert_mk_dom1 hCtx (Nat.zero_le _) (eval_mkRecvInit_dom S b) trivial trivial
          (lits_mkRecvInit S b (by have := prfN0_ge_three_q b; omega)) (.cons (t := .unit) u .nil)
          ⟨trivial, trivial⟩ ⟨trivial, trivial⟩ (fun _ h => h) (cap := 60000) (by omega)))
    (fun {_ _ _ _} hs hk {_} hS t hq => mkRecv_handle_dom S hs hk hS t hq)
    (fun {_ _ _ _} hs hk {_} hS t hq => mkRecv_handle_short S hs hk hS t hq)
    (fun {_ _ _ _} hs hc {_} hR bv => slotFinish_raw mkMode hs hc hR bv)
    (fun {b w n} hs u => by
      have hCtx := prf_ctx hs (M := n / 18) (k := 0) (prf_n_div18_le hs).2 (Nat.zero_le _)
      have hN : 4096 ≤ prfN0 b 0 := (by decide : 4096 ≤ 2 ^ 32).trans (prfN0_ge32 b 0)
      obtain ⟨c1, hLeg⟩ := cert_mk_hon1 hCtx (eval_mkRecvInit_hon S b) trivial trivial
        (lits_mkRecvInit S b (by have := prfN0_ge_three_q b; omega)) (.cons (t := .unit) u .nil) ⟨trivial, trivial⟩ ⟨trivial, trivial⟩
      exact ⟨c1 + 700000, prfInitWrap_slot hCtx (prf_n_div18_le hs).1 hN rfl (prfM5StShpH n0N) (slotMetaShpH n0N)
        (prfIdealShpH n0N) _ u trivial hLeg⟩)
    (fun {_ _ _ _} hs hsum {_} hR hH t ht => mkRecv_handle_hon S hs hsum hR hH t ht)

end ArmMkRecv

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfShapeBase

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5GapDhRecv -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecv -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.StepSim
import Computational.Proofs.SignalPqxdh.AtomicLift
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeyGapDhEvalEq
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeyGapDhGrow
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeyGapDhStepEval
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthCoreSim
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthCoreSimSend
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthGapDhFinish
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthGapDhGrow
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthGapDhStepBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthGapDhStepPows
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthGapDhStepRecv
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthGapDhStepSend
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfSharedEval
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhEvalEq
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSimA
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSimBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoCacheRefine
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs
import Computational.Proofs.SpecLemmas.SignalPqxdh.Game
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.Constructions.SampleableType.Measure
import VCVio.OracleComp.EvalDist.Measure

/-!
# Simulation and `GapDhWithSign` Equivalence for `a1g2RecvKindProg`

**Checked by Lean.** Proves pointwise `OracleComp` equivalence between `a1g2RecvKindProg S b`
and the per-target shallow simulator `fgAuthM5RecvGapDhRunAt` (`a1g2RecvKindProg_eval_eq_sampleAt`),
deriving:
- `a1g2RecvKindProg_evalDist_eq` and `a1g2RecvKindProg_gapDhWithSign_eq` against
  `fgAuth1KeyGapDhRecvAdv`, and
- `a1g2RecvKindProg_sig_bounded` (semantic signing query bound `2 * min S.N_spk_tot S.N_recv`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvSim

open scoped ENNReal BigOperators
open OracleSpec OracleComp
open _root_.SignalPqxdh (Setup QueryBudget BoundedAdv AuthAdversary QueryBounded Primitives Bytes
  AuthQuery AuthResponse AuthState SessionId PreKeyBundleInput PreKeyMsg HandshakeHdr
  PrincipalEntry SpkBundleEntry OpkEntry SentOPKEvent SentNoOPKEvent RecvdOPKEvent RecvdNoOPKEvent
  AuthInitiatorEntry DRKey MessageKeys authSpec authMaxMsgLen authMaxWireLen
  GapDhWithSign GapDhWithSignAdv gapDhWithSignExp primBaseImpl primImpl isSigChalQuery
  firstMsgAD encodeEC encodeKEM checkAndMarkKyberBaseKeySeen sampleScalar32 sampleCoins32
  sampleDRKey96 sampleMessageKeys80)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface pqGapDhIface pqSigAndDdhIface
  gapDhDdhOracle sigAndDdhOracle B PSamp)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface authCodec preKeyMsgV)
open _root_.SignalPqxdh.Security (IdealAuthSession sameSaltKey FgRootEntry AuthRespRecord
  FgAuthSimState liftGdhToSign unifGdhSign unifGdh fgRootPatch sampleIndexRange2
  isTargetPrinCorrupted respAuthDh1CandGdh respAuthCandGdh lookupSenderIkPk
  lookupAuthSpkSkFromPows)
open _root_.SignalPqxdh.Security.FgGapDh (FgPoS FgPatchEntry GdhSimSpec primGdhQ ddhGdhQ
  computeTwoSideOrPairPos computeOptPos mkSecretPos fgPatch spkPowsGdh sampleIndexRange
  findMGdh findMapMGdh)
open _root_.SignalPqxdh.Security.FgGapDh1Key (GdhSignSimSpec runWithGdhSignStep)
open _root_.SignalPqxdh.Security.AuthSubHops1to3 (checkBundleProvenanceExactPrim
  checkBundleSpkHonIdealPrim matchIdealAuthHandshakePrim)
open _root_.Proofs.SignalPqxdh.Security.FgGapDh1Key (gapDhWithSignFullImpl)
open _root_.Proofs.SignalPqxdh.Security (FgAuth1KeySimState fgAuth1KeyStep fgAuth1KeyStepHalt
  liftAuthSimStep1Key FgAuthM5RecvSimState
  fgAuthM5RecvSendGdh fgAuthM5RecvFinishNonIdealGdh fgAuthM5RecvFinishGdh fgAuthM5RecvOPKGdh
  fgAuthM5RecvNoOPKGdh fgAuthM5RecvStep fgAuthM5RecvStepHalt initSendRecDh1CandWithPowsGdh
  extractCdhFromAuthM5Recv fgAuthM5RecvGapDhRunAt fgAuth1KeyGapDhRecvAdv
  isQueryBoundP_fgAuth1KeyGapDhRecvAdv_sig)
open _root_.ReductionDsl (Ty Var Expr Comp Env CostedReduction pqAtomicSig pqAtomicOps PB
  bundleV drKeyT handlerImpl)
open _root_.Computational.Proofs.ReductionDsl.StepSim (ForgetSim isGamePred bumpPred
  isQueryBoundP_min)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (embedTy embedVal projVal embedEnv
  embedVal_projVal projVal_embedVal exprRename exprRename_eval compRename compRename_eval
  mapExpr mapExpr_eval mapComp mapComp_eval comp_queries_zero_of_zero
  tlAuthSigDdh liftAuthHandle_eval authQenc_eq)
open _root_.SignalPqxdh.Security.ReductionDsl (authStateTy authRespTy authQueryTy drKeyTy
  preKeyBundleTy handshakeHdrTy fgPosTy fgPatchEntryTy
  drKeyToVal valToDrKey valToDrKey_drKeyToVal msgKeysToVal valToMsgKeys
  preKeyBundleToVal handshakeHdrToVal preKeyMsgToVal sessionIdToVal authRespToVal valToAuthResp
  principalEntryToVal spkBundleEntryToVal opkEntryToVal sentOPKEventToVal sentNoOPKEventToVal
  recvdOPKEventToVal recvdNoOPKEventToVal authSessionEntryToVal authStateToVal
  fgPosToVal valToFgPos valToFgPos_fgPosToVal fgPatchEntryToVal valToFgPatchEntry
  eval_sampleDrKey96C eval_sampleBytes32C eval_queryPrimC eval_sampleIndexC eval_sampleBoolC)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp liftGdhComp_eval
  liftGdhToSign_bind liftGdhToSign_pure liftGdhToSign_map mem_support_liftGdhToSign)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (idealAuthSessionTy idealAuthSessionToVal
  iasMk iasEphAPk iasSpqrSalt? iasDrKey iasRk1 iasCk1_1 sameSaltKeyE widenB
  matchIdealAuthHandshakeC matchIdealAuthHandshakeC_eval sameSaltKeyE_eval widenB_eval
  kyberCheckE_eval firstMsgADE_eval)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (
  Ext v letV bindV caseOptV findMV mapMV anyMV foldMV eAny eFind eMap eCaseOpt eCaseSum
  Env.get_vz Env.get_vs Ext.step_wk Ext.refl_wk eval_natEq
  natEq nat2Eq nat3Eq sidEq optU32Eq isSomeE sendGuardE kyberCheckE firstMsgADE encEC encKEM
  slice32 bytesEmpty zero32 optFst optSnd
  stPrin stSpks stOpks stSess stUsedS stUsedO stUsedN stKyb stSecb stUpd
  peSecIKA0 peIkAPk peCorrupted sbSpkSk sbSpkPk sbPqspkSk sbPqspkPk oeOpkSk oeOpkPk oeConsumed oeUpd
  buIkB buSpkId buSpkB buSpkSig buOpkB buPqspkId buPqspkB buPqspkSig
  hdMk hdIkAPk hdEkAPk hdSpkId hdOpkId hdPqspkId hdKemCt pmHdr pmEphAPk pmPqMsg pmAeadCt seMk
  aNone aSendFresh aSendUnfresh aRecvHonest aRecvUnfresh
  findHonestC resolveSigPkC findHonestC_eval resolveSigPkC_eval
  fgSimTy rootEntryTy respRecTy a1gRole2Ty a1gParams2Ty a1g2StTy
  fsBase fsL fsRootL fsLog fsResp fsPows fsUpd emptySimE emptyAuthStE fsMk stMk pa2U pa2V pa2Role
  q4 mkSecretPosC twoSideC twoSideOptC koskBundleOkPowsC koskSenderOkPowsC lookupSpkSkC
  logScan2C findMap2C respCand2C sampleSpkPair2C sampleSpkPair2Prob sampleSpkPair2Prob_mem_support
  rootEntryToVal valToRootEntry fgSimToVal pa2RoleVal pa2Val paSpkOpt a1gClampedSigB a1g2StToVal
  AuthBaseListsBounded AgInv AgBnd AgInv2 fgAuth1KeyStepHalt_agInv2 a1g2HandleDsl_eval
  mkSecretPosC_eval twoSideC_eval twoSideOptC_eval patchC patchC_eval rootPatchC rootPatchC_eval
  koskBundleOkPowsC_eval koskSenderOkPowsC_eval lookupSpkSkC_eval
  agFindHonest_eq agResolveSigPk_eq agFindMPrim_eq agAnyMPrim_eq agFindML_eq_findMGdh
  agFoldML_findMap_take agRespCand_eq agSpkPows_eq agMemSupport_mapML_length
  encEC_eval encKEM_eval
  agS_base agS_pows agS_fgL agS_rootL agS_usedS agS_prin agS_spks agS_secb
  agS_embedPrim_eq agS_optRT agValToAuthResp_authRespToVal)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs
  (dfltDrKeyE dfltPbytesPair32E)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoCacheRefine
  (ShadowRelB192 ShadowRelPair32 RoCacheRelB192)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK
  (AuthKindFuels wk1 wk2 liftExpr2 authQueryAtomicTy authSendQAtomicTy authRecvQAtomicTy
   authRespAtomicTy aNoneAtomicE dispatchAuthQ)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase
  (authSimPred authSimBounds instDecidablePredAuthSimPred authSimPred_partition AuthCounterInv
   AuthBaseValOnlineBounded AuthBaseAtomOnlineBounded dispatchAuthQEval dispatchAuthQ_eval_qenc)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK
  (seqFgEntryTy seqRootEntryTy sessAuxLegTy fgAuthShadowAuxTy a1g2ShadowStTy
   auxFgSess auxFgCtr auxFgRoAvl auxFgRootSess auxFgRootCtr auxFgRootRoAvl auxRawAvl
   auxFgSessE auxFgCtrE auxFgRoAvlE auxFgRootSessE auxFgRootCtrE auxFgRootRoAvlE auxRawAvlE
   fgAuxMkE auxSessSliceE auxPutSessSliceE emptyFgAuthShadowAuxE
   liftCs1 liftGdh1 saFgSess saFgCtr saRootSess saRootCtr
   patchWithShadowC rootPatchWithShadowC a1gHaltGuard2E
   a1gArm_initPrin a1gArm_corrupt a1gArm_genSPK a1gArm_genOPK
   a1gArm_roQuery a1gArm_roRootQuery a1gArm_revealDh a1gArm_registerKey
   a1g2KindHandle a1g2KindProg)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSimBase
  (forgetGdh gdhOldAtomicProg FgTableShadow RootTableShadow FgSimShadowInv GdhAuthInv
   patchWithShadowC_sim rootPatchWithShadowC_sim)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSimA
  (a1g2KindProg_forgetSim)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecv
  (m5RecvExtraTy a1g2RecvShadowStTy iasAdG iasAeadCtG iasMsgPlainG iasMsgPlainWireG
   sampleMsgKeys80GdhC liftA1gArmRen a1gRecvLiftA1gArm
   checkBundleProvExactGdhC checkBundleSpkHonIdealGdhC
   sampleRoleRecv2C fgInitRecv2Dsl a1g2RecvInitDsl
   fgM5RecvSendShadowC fgM5RecvSendShadowLegC fgM5RecvShadowC fgM5RecvShadowB
   initSendRecDh1CandK fgExtractM5RecvK
   a1gRecvArm_send a1gRecvArm_recv
   a1g2RecvKindInit a1g2RecvKindHandle a1g2RecvKindFinish a1g2RecvKindProg)

set_option allowUnsafeReducibility true in
attribute [local implicit_reducible]
  _root_.SignalPqxdh.LegacyCosted.sigAndDdhOracle
  _root_.SignalPqxdh.Costed.sigAndDdhOracle
  _root_.SignalPqxdh.LegacyCosted.gapDhDdhOracle

local instance instMeasurableSpaceListUInt8Recv : MeasurableSpace (List UInt8) := ⊤
local instance instMeasurableSpaceBytesRecv : MeasurableSpace Bytes := ⊤
local instance instDiscreteMeasurableSpaceListUInt8Recv :
    DiscreteMeasurableSpace (List UInt8) := ⟨fun _ => trivial⟩
local instance instDiscreteMeasurableSpaceBytesRecv :
    DiscreteMeasurableSpace Bytes := ⟨fun _ => trivial⟩

/-! ## Generic coupling and encoding injectivity helpers -/

private theorem mem_support_map_iff' {ι : Type} {Sp : OracleSpec ι} {α β : Type}
    (f : α → β) (mx : OracleComp Sp α) {y : β} :
    y ∈ support (f <$> mx) ↔ ∃ x ∈ support mx, f x = y := by
  rw [map_eq_bind_pure_comp, mem_support_bind_iff]
  simp [Function.comp, eq_comm]

private theorem bind_congr_of_map_eq_inj {ι : Type} {spec : OracleSpec ι} {α β γ δ : Type}
    {ma : OracleComp spec α} {mb : OracleComp spec β}
    {f : α → γ} {g : β → γ}
    (hMap : f <$> ma = g <$> mb)
    (hInj : ∀ b1 ∈ support mb, ∀ b2 ∈ support mb, g b1 = g b2 → b1 = b2)
    {kA : α → OracleComp spec δ} {kB : β → OracleComp spec δ}
    (hK : ∀ a ∈ support ma, ∀ b ∈ support mb, f a = g b → kA a = kB b) :
    ma >>= kA = mb >>= kB := by
  classical
  let kMid : γ → OracleComp spec δ := fun c =>
    if h : ∃ b ∈ support mb, g b = c then kB (Classical.choose h) else ma >>= kA
  have hL : ma >>= kA = (f <$> ma) >>= kMid := by
    rw [bind_map_left]
    refine bind_congr_of_forall_mem_support ma fun a ha => ?_
    have hMem : f a ∈ support (g <$> mb) := hMap ▸ (mem_support_map_iff' f ma).mpr ⟨a, ha, rfl⟩
    obtain ⟨b, hb, hgb⟩ := (mem_support_map_iff' g mb).mp hMem
    have hex : ∃ b ∈ support mb, g b = f a := ⟨b, hb, hgb⟩
    change kA a = if h : ∃ b ∈ support mb, g b = f a then kB (Classical.choose h) else ma >>= kA
    simp only [hex, ↓reduceDIte]
    exact hK a ha (Classical.choose hex) (Classical.choose_spec hex).1
      (Classical.choose_spec hex).2.symm
  have hR : mb >>= kB = (g <$> mb) >>= kMid := by
    rw [bind_map_left]
    refine bind_congr_of_forall_mem_support mb fun b hb => ?_
    have hex : ∃ b' ∈ support mb, g b' = g b := ⟨b, hb, rfl⟩
    change kB b = if h : ∃ b' ∈ support mb, g b' = g b then kB (Classical.choose h) else ma >>= kA
    simp only [hex, ↓reduceDIte]
    exact congrArg kB (hInj b hb (Classical.choose hex) (Classical.choose_spec hex).1
      (Classical.choose_spec hex).2.symm)
  rw [hL, hMap, ← hR]

private theorem list_map_inj {α β : Type} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (List.map f) := by
  intro l1 l2 h
  induction l1 generalizing l2 with
  | nil => cases l2 with | nil => rfl | cons _ _ => simp at h
  | cons a t1 ih =>
    cases l2 with
    | nil => simp at h
    | cons b t2 =>
      simp only [List.map_cons, List.cons.injEq] at h
      exact congrArg₂ List.cons (hf h.1) (ih h.2)

private theorem prod_map_inj {α₁ α₂ β₁ β₂ : Type} {f : α₁ → β₁} {g : α₂ → β₂}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (Prod.map f g) := by
  intro ⟨a1, a2⟩ ⟨b1, b2⟩ h
  simp only [Prod.map, Prod.mk.injEq] at h
  exact Prod.ext (hf h.1) (hg h.2)

private theorem drKeyToVal_inj : Function.Injective drKeyToVal := by
  intro ⟨_, _, _⟩ ⟨_, _, _⟩ h
  simp only [drKeyToVal] at h
  rcases h with ⟨rfl, rfl, rfl⟩; rfl

private theorem fgPosToVal_inj : Function.Injective fgPosToVal := by
  intro a b h
  cases a <;> cases b <;>
    simp only [fgPosToVal, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at h
  · rcases h with ⟨rfl, rfl⟩; rfl
  · rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl

private theorem fgPatchEntryToVal_inj : Function.Injective fgPatchEntryToVal := by
  intro ⟨a1, a2, a3, a4, a5, a6⟩ ⟨b1, b2, b3, b4, b5, b6⟩ h
  simp only [fgPatchEntryToVal, Prod.mk.injEq] at h
  rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
  have e1 := fgPosToVal_inj h1
  have e2 := fgPosToVal_inj h2
  have e3 := fgPosToVal_inj h3
  have e4 : a4 = b4 := by
    cases a4 <;> cases b4 <;> simp at h4
    · rfl
    · exact congrArg some (fgPosToVal_inj h4)
  have e6 := drKeyToVal_inj h6
  subst e1 e2 e3 e4 h5 e6; rfl

private theorem rootEntryToVal_inj : Function.Injective rootEntryToVal := by
  intro ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩ h
  simp only [rootEntryToVal, Prod.mk.injEq] at h
  have h2 := fgPosToVal_inj h.2.1
  rcases h with ⟨rfl, _, rfl, rfl⟩
  subst h2; rfl

private theorem sessionIdToVal_inj {S : Setup} :
    Function.Injective (sessionIdToVal (S := S)) := by
  intro a b h
  cases a <;> cases b <;>
    simp only [sessionIdToVal, _root_.SignalPqxdh.LegacyCosted.sidV,
      Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at h
  · exact congrArg₂ SessionId.sendOPK (Fin.ext h.1) (Fin.ext h.2)
  · exact congrArg₂ SessionId.sendNoOPK (Fin.ext h.1) (Fin.ext h.2)
  · rcases h with ⟨h1, h2, h3⟩
    exact congrArg (fun x => SessionId.recvOPK x _ _) (Fin.ext h1) ▸
      congrArg (fun y => SessionId.recvOPK _ y _) (Fin.ext h2) ▸
      congrArg (SessionId.recvOPK _ _) (Fin.ext h3)
  · rcases h with ⟨h1, h2, h3⟩
    exact congrArg (fun x => SessionId.recvNoOPK x _ _) (Fin.ext h1) ▸
      congrArg (fun y => SessionId.recvNoOPK _ y _) (Fin.ext h2) ▸
      congrArg (SessionId.recvNoOPK _ _) (Fin.ext h3)

private theorem principalEntryToVal_inj : Function.Injective principalEntryToVal := by
  intro ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ h
  simp only [principalEntryToVal, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩; rfl

private theorem spkBundleEntryToVal_inj : Function.Injective spkBundleEntryToVal := by
  intro ⟨_, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _⟩ h
  simp only [spkBundleEntryToVal, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl

private theorem opkEntryToVal_inj : Function.Injective opkEntryToVal := by
  intro ⟨_, _, _⟩ ⟨_, _, _⟩ h
  simp only [opkEntryToVal, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩; rfl

private theorem authSessionEntryToVal_inj {S : Setup} :
    Function.Injective (authSessionEntryToVal (S := S)) := by
  intro ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ h
  simp only [authSessionEntryToVal, Prod.mk.injEq] at h
  have := sessionIdToVal_inj h.1
  rcases h with ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  subst this; rfl

private theorem sentOPKEventToVal_inj : Function.Injective sentOPKEventToVal := by
  intro ⟨_, _, _, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _, _, _⟩ h
  simp only [sentOPKEventToVal, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl

private theorem sentNoOPKEventToVal_inj : Function.Injective sentNoOPKEventToVal := by
  intro ⟨_, _, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _, _⟩ h
  simp only [sentNoOPKEventToVal, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl

private theorem recvdOPKEventToVal_inj : Function.Injective recvdOPKEventToVal := by
  intro ⟨_, _, _, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _, _, _⟩ h
  simp only [recvdOPKEventToVal, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl

private theorem recvdNoOPKEventToVal_inj : Function.Injective recvdNoOPKEventToVal := by
  intro ⟨_, _, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _, _⟩ h
  simp only [recvdNoOPKEventToVal, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl

private theorem respRecToVal_inj :
    Function.Injective _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.respRecToVal := by
  intro ⟨_, _, _⟩ ⟨_, _, _⟩ h
  simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.respRecToVal, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩; rfl

private theorem authStateToVal_inj {S : Setup} :
    Function.Injective (authStateToVal (S := S)) := by
  intro a b h
  cases a; cases b
  simp only [authStateToVal, Prod.mk.injEq] at h
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩
  have hf3 : Function.Injective (fun p : ℕ × ℕ × ℕ => (p.1, p.2.1, p.2.2)) := by
    intro ⟨_, _, _⟩ ⟨_, _, _⟩ he
    simp only [Prod.mk.injEq] at he; rcases he with ⟨rfl, rfl, rfl⟩; rfl
  have hf4 : Function.Injective
      (fun p : ℕ × _root_.SignalPqxdh.KeyId × _root_.SignalPqxdh.KeyId × Bytes =>
        (p.1, p.2.1, p.2.2.1, p.2.2.2)) := by
    intro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ he
    simp only [Prod.mk.injEq] at he; rcases he with ⟨rfl, rfl, rfl, rfl⟩; rfl
  have e3 := list_map_inj (prod_map_inj Function.injective_id principalEntryToVal_inj) h3
  have e4 := list_map_inj (prod_map_inj Function.injective_id spkBundleEntryToVal_inj) h4
  have e5 := list_map_inj (prod_map_inj hf3 opkEntryToVal_inj) h5
  have e6 := list_map_inj authSessionEntryToVal_inj h6
  have e7 := list_map_inj sessionIdToVal_inj h7
  have e8 := list_map_inj hf3 h8
  have e9 := list_map_inj hf3 h9
  have e10 := list_map_inj hf4 h10
  have e11 := list_map_inj sentOPKEventToVal_inj h11
  have e12 := list_map_inj sentNoOPKEventToVal_inj h12
  have e13 := list_map_inj recvdOPKEventToVal_inj h13
  have e14 := list_map_inj recvdNoOPKEventToVal_inj h14
  have e15 := list_map_inj (prod_map_inj Function.injective_id drKeyToVal_inj) h15
  subst h1 h2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 h16 h17
  rfl

private theorem fgSimToVal_inj {S : Setup} :
    Function.Injective (fgSimToVal (S := S)) := by
  intro a b h
  cases a; cases b
  simp only [fgSimToVal, Prod.mk.injEq] at h
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7⟩
  have e1 := authStateToVal_inj h1
  have e2 := list_map_inj fgPatchEntryToVal_inj h2
  have e3 := list_map_inj rootEntryToVal_inj h3
  have e4 := list_map_inj (prod_map_inj Function.injective_id drKeyToVal_inj) h4
  have e6 := list_map_inj respRecToVal_inj h6
  subst e1 e2 e3 e4 h5 e6 h7
  rfl

private theorem a1g2StToVal_inj_of_agInv2 {S : Setup} {K k : ℕ} {pa : a1gParams2Ty.denote}
    {s1 s2 : FgAuth1KeySimState S}
    (h1 : AgInv2 K k s1) (h2 : AgInv2 K k s2)
    (heq : a1g2StToVal S K pa s1 = a1g2StToVal S K pa s2) :
    s1 = s2 := by
  cases s1 with | mk sim1 sig1 =>
  cases s2 with | mk sim2 sig2 =>
  simp only [a1g2StToVal, a1gClampedSigB, Prod.mk.injEq] at heq
  have hSim : sim1 = sim2 := fgSimToVal_inj heq.1.2
  have hSig : sig1 = sig2 := by
    have ha : sig1 ≤ min S.N_spk_tot S.N_recv := h1.2.2.1
    have hb : k + (min S.N_spk_tot S.N_recv - sig1) ≤ K := h1.2.2.2
    have hc : sig2 ≤ min S.N_spk_tot S.N_recv := h2.2.2.1
    have hd : k + (min S.N_spk_tot S.N_recv - sig2) ≤ K := h2.2.2.2
    have hSigEq : min K (min S.N_spk_tot S.N_recv) - (min S.N_spk_tot S.N_recv - sig1) =
        min K (min S.N_spk_tot S.N_recv) - (min S.N_spk_tot S.N_recv - sig2) := heq.2
    omega
  subst hSim hSig
  rfl

private theorem authRespToVal_inj : Function.Injective authRespToVal := by
  intro a b h
  have h' := congrArg valToAuthResp h
  rwa [agValToAuthResp_authRespToVal, agValToAuthResp_authRespToVal] at h'

private theorem embedVal_inj {t : Ty pqSig} : Function.Injective (embedVal t) :=
  fun a b h => by simpa [projVal_embedVal] using congrArg (projVal t) h

private theorem rdec_embed_authResp (S : Setup) (t : AuthQuery S) (r : AuthResponse) :
    (authCodec S).rdec t (embedVal authRespTy (authRespToVal r)) = r := by
  cases r with
  | bundleResp b =>
    cases b with | mk _ _ _ _ opkB? _ _ _ =>
      cases opkB? <;>
        simp [authCodec, _root_.SignalPqxdh.Costed.authRdec, _root_.ReductionDsl.bundleOfV,
          embedVal, authRespToVal]
  | sendFreshResp m =>
    cases m with | mk h _ _ _ =>
      cases h with | mk _ _ _ opkId? _ _ =>
        cases opkId? <;>
          simp [authCodec, _root_.SignalPqxdh.Costed.authRdec,
            _root_.SignalPqxdh.Costed.preKeyMsgOfV, _root_.ReductionDsl.hdrOfV,
            embedVal, authRespToVal]
  | sendUnfreshResp dk rk ck m =>
    cases dk; cases m with | mk h _ _ _ =>
      cases h with | mk _ _ _ opkId? _ _ =>
        cases opkId? <;>
          simp [authCodec, _root_.SignalPqxdh.Costed.authRdec,
            _root_.SignalPqxdh.Costed.preKeyMsgOfV, _root_.ReductionDsl.hdrOfV,
            _root_.ReductionDsl.drKeyOfV, embedVal, authRespToVal]
  | dhSecretsResp l1 l2 l3 l4 =>
    simp [authCodec, _root_.SignalPqxdh.Costed.authRdec, embedVal, authRespToVal]
  | noneResp | initPrinResp _ _ | pkResp _ | corrResp _ _
  | recvHonestResp | recvUnfreshResp _ _ _ _ | drKeyResp _ | rootKdfResp _ _ => rfl

private theorem liftGdh1_eval {a out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqGapDhIface [a] out)
    (argE : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) :
    (liftGdh1 c argE).eval ρ =
      embedVal out <$> liftGdhToSign (c.eval (.cons (projVal a (argE.eval ρ)) .nil)) := by
  simp only [liftGdh1, liftCs1, Comp.eval, pure_bind]
  refine (compRename_eval (mapComp tlAuthSigDdh (liftGdhComp c)) wk1
    (embedEnv (.cons (projVal a (argE.eval ρ)) .nil)) (.cons (argE.eval ρ) ρ)
    (fun vr => by
      cases vr with
      | zero => exact (embedVal_projVal a (argE.eval ρ)).symm
      | succ v' => nomatch v')).trans ?_
  rw [mapComp_eval tlAuthSigDdh (liftGdhComp c) (comp_queries_zero_of_zero (fun _ => rfl) _),
    liftGdhComp_eval]

private theorem liftExpr2_eval {a b c : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqxdhOps [a, b] c)
    (arg0 : Expr pqAtomicOps Γ (embedTy a))
    (arg1 : Expr pqAtomicOps Γ (embedTy b)) (ρ : Env Γ) :
    (liftExpr2 e arg0 arg1).eval ρ =
      embedVal c (e.eval (.cons (projVal a (arg0.eval ρ))
        (.cons (projVal b (arg1.eval ρ)) .nil))) := by
  simp only [liftExpr2, Expr.eval]
  have harg0 : (exprRename Var.succ arg0).eval (.cons (arg1.eval ρ) ρ) = arg0.eval ρ :=
    exprRename_eval arg0 Var.succ ρ (.cons (arg1.eval ρ) ρ) (fun _ => rfl)
  rw [harg0]
  rw [exprRename_eval (mapExpr e) wk2 (.cons (arg0.eval ρ) (.cons (arg1.eval ρ) .nil))
    (.cons (arg0.eval ρ) (.cons (arg1.eval ρ) ρ))
    (fun v => by
      cases v with
      | zero => rfl
      | succ w => cases w with | zero => rfl | succ u => cases u)]
  have hx0 : arg0.eval ρ = embedVal a (projVal a (arg0.eval ρ)) :=
    (embedVal_projVal a (arg0.eval ρ)).symm
  have hx1 : arg1.eval ρ = embedVal b (projVal b (arg1.eval ρ)) :=
    (embedVal_projVal b (arg1.eval ρ)).symm
  conv_lhs => rw [hx0, hx1]
  exact mapExpr_eval e (.cons (projVal a (arg0.eval ρ)) (.cons (projVal b (arg1.eval ρ)) .nil))

private theorem a1gHaltGuard2E_eval_corrupted {S : Setup} {b : QueryBudget}
    {U V : Bytes} {uIdx bIdx : ℕ} {c : Fin 4 → ℕ} {Γ : List (Ty pqAtomicSig)}
    (paE : Expr pqAtomicOps Γ (embedTy a1gParams2Ty))
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy))
    (ρ : Env Γ) {st : FgAuthSimState S} {aux : fgAuthShadowAuxTy.denote}
    (hPa : projVal a1gParams2Ty (paE.eval ρ) = pa2Val S U V true uIdx bIdx)
    (hSim : projVal fgSimTy (simE.eval ρ) = fgSimToVal st)
    (hInv : FgSimShadowInv S b c (simE.eval ρ) aux) :
    (a1gHaltGuard2E (AuthKindFuels.ofBudget S b).K_on paE simE).eval ρ =
      isTargetPrinCorrupted uIdx st := by
  simp only [a1gHaltGuard2E, liftExpr2_eval, hPa, hSim]
  have hid : (embedVal .bool : Bool → Bool) = id := rfl
  rw [hid, id]
  have hBaseVal : AuthBaseValOnlineBounded (c 0) (authStateToVal st.base) := by
    have h1 : AuthBaseValOnlineBounded (c 0) (projVal authStateTy (simE.eval ρ).1) := by
      rw [← AuthBaseAtomOnlineBounded.iff_embedVal, embedVal_projVal]
      exact hInv.base_online
    have h2 : projVal authStateTy (simE.eval ρ).1 = authStateToVal st.base := congrArg Prod.fst hSim
    rwa [h2] at h1
  have hPrinLen : st.base.principals.length ≤ (AuthKindFuels.ofBudget S b).K_on := by
    have h0 := hBaseVal.principals_le
    simp only [authStateToVal, List.length_map] at h0
    have hOn := hInv.counter_inv.on_le
    dsimp only [AuthKindFuels.ofBudget]; omega
  simp only [eCaseSum, eCaseOpt, eFind, Expr.findBounded, pa2Role, pa2Val, pa2RoleVal,
    stPrin, fsBase, fgSimToVal, authStateToVal, natEq, peCorrupted, v, Var.vz, Var.vs,
    Ext.wk, Expr.eval, Env.get, ↓reduceIte]
  rw [List.take_of_length_le (by simpa using hPrinLen), List.find?_map]
  unfold isTargetPrinCorrupted
  have hp : ((fun x : ℕ × (Bytes × Bytes × Bytes × Bytes × Bool) => decide (x.1 = uIdx)) ∘
      Prod.map id principalEntryToVal) = (fun x : ℕ × PrincipalEntry => match x with | (idx, _) => idx == uIdx) := by
    funext ⟨idx, e⟩; simp [Prod.map]
  rw [hp]
  cases st.base.principals.find? (fun x => match x with | (idx, _) => idx == uIdx) with
  | none => rfl
  | some p => rfl

/-! ## State invariant `RecvSimInv` -/

/-- Relational simulation invariant between atomic state `stAtom : a1g2RecvShadowStTy.denote`
and shallow `.g4_fn` simulator state `stSh : FgAuthM5RecvSimState S`. -/
private structure RecvSimInv (S : Setup) (b : QueryBudget) (U V : Bytes) (uIdx bIdx : ℕ)
    (c : Fin 4 → ℕ) (stAtom : a1g2RecvShadowStTy.denote) (stSh : FgAuthM5RecvSimState S) : Prop where
  pa_eq        : projVal a1gParams2Ty stAtom.1.1.1.1 = pa2Val S U V true uIdx bIdx
  sim_eq       : projVal fgSimTy stAtom.1.1.1.2 = fgSimToVal stSh.sim
  sigB_eq      : stAtom.1.1.2 = a1gClampedSigB S b.q_total ⟨stSh.sim, stSh.sigBudget⟩
  extra_eq     : projVal m5RecvExtraTy stAtom.2 =
    (stSh.idealSessions.map idealAuthSessionToVal, stSh.sendRecs)
  shadow_inv   : FgSimShadowInv S b c stAtom.1.1.1.2 stAtom.1.2
  ag_inv       : AgInv2 b.q_total (b.q_total - c 3) ⟨stSh.sim, stSh.sigBudget⟩
  ideal_len    : stSh.idealSessions.length ≤ c 0
  sendRecs_len : stSh.sendRecs.length ≤ c 0

private theorem a1g2St_eq_of_recvSimInv {S : Setup} {b : QueryBudget} {U V : Bytes} {uIdx bIdx : ℕ}
    {c : Fin 4 → ℕ} {stAtom : a1g2RecvShadowStTy.denote} {stSh : FgAuthM5RecvSimState S}
    (h : RecvSimInv S b U V uIdx bIdx c stAtom stSh) :
    stAtom.1.1 = embedVal a1g2StTy
      (a1g2StToVal S b.q_total (pa2Val S U V true uIdx bIdx) ⟨stSh.sim, stSh.sigBudget⟩) := by
  have h1 : stAtom.1.1.1.1 = embedVal a1gParams2Ty (pa2Val S U V true uIdx bIdx) := by
    rw [← h.pa_eq, embedVal_projVal]
  have h2 : stAtom.1.1.1.2 = embedVal fgSimTy (fgSimToVal stSh.sim) := by
    rw [← h.sim_eq, embedVal_projVal]
  exact Prod.ext (Prod.ext h1 h2) h.sigB_eq

private theorem RecvSimInv.base_online_val {S : Setup} {b : QueryBudget} {U V : Bytes}
    {uIdx bIdx : ℕ} {c : Fin 4 → ℕ} {stAtom : a1g2RecvShadowStTy.denote}
    {stSh : FgAuthM5RecvSimState S} (h : RecvSimInv S b U V uIdx bIdx c stAtom stSh) :
    AuthBaseValOnlineBounded (c 0) (authStateToVal stSh.sim.base) := by
  have h1 : AuthBaseValOnlineBounded (c 0) (projVal authStateTy stAtom.1.1.1.2.1) := by
    rw [← AuthBaseAtomOnlineBounded.iff_embedVal, embedVal_projVal]
    exact h.shadow_inv.base_online
  have h2 : projVal authStateTy stAtom.1.1.1.2.1 = authStateToVal stSh.sim.base :=
    congrArg Prod.fst h.sim_eq
  rwa [h2] at h1

private theorem RecvSimInv.pows_len {S : Setup} {b : QueryBudget} {U V : Bytes}
    {uIdx bIdx : ℕ} {c : Fin 4 → ℕ} {stAtom : a1g2RecvShadowStTy.denote}
    {stSh : FgAuthM5RecvSimState S} (h : RecvSimInv S b U V uIdx bIdx c stAtom stSh) :
    stSh.sim.advKeyPows.length ≤ c 0 := by
  have h1 := h.shadow_inv.pows_len
  have h2 : (projVal fgSimTy stAtom.1.1.1.2).2.2.2.2.2.2 = stSh.sim.advKeyPows :=
    congrArg (fun x => x.2.2.2.2.2.2) h.sim_eq
  have h3 : stAtom.1.1.1.2.2.2.2.2.2.2.length = stSh.sim.advKeyPows.length := by
    simpa [projVal] using congrArg List.length h2
  omega

private theorem RecvSimInv.resp_len {S : Setup} {b : QueryBudget} {U V : Bytes}
    {uIdx bIdx : ℕ} {c : Fin 4 → ℕ} {stAtom : a1g2RecvShadowStTy.denote}
    {stSh : FgAuthM5RecvSimState S} (h : RecvSimInv S b U V uIdx bIdx c stAtom stSh) :
    stSh.sim.respRecs.length ≤ c 0 := by
  have h1 := h.shadow_inv.resp_len
  have h2 : (projVal fgSimTy stAtom.1.1.1.2).2.2.2.2.2.1 =
      stSh.sim.respRecs.map _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.respRecToVal :=
    congrArg (fun x => x.2.2.2.2.2.1) h.sim_eq
  have h3 : stAtom.1.1.1.2.2.2.2.2.2.1.length = stSh.sim.respRecs.length := by
    simpa [projVal] using congrArg List.length h2
  omega

private theorem RecvSimInv.log_len {S : Setup} {b : QueryBudget} {U V : Bytes}
    {uIdx bIdx : ℕ} {c : Fin 4 → ℕ} {stAtom : a1g2RecvShadowStTy.denote}
    {stSh : FgAuthM5RecvSimState S} (h : RecvSimInv S b U V uIdx bIdx c stAtom stSh) :
    stSh.sim.advRoLog.length ≤ c 1 := by
  have h1 := h.shadow_inv.log_len
  have h2 : (projVal fgSimTy stAtom.1.1.1.2).2.2.2.2.1 = stSh.sim.advRoLog :=
    congrArg (fun x => x.2.2.2.2.1) h.sim_eq
  have h3 : stAtom.1.1.1.2.2.2.2.2.1.length = stSh.sim.advRoLog.length := by
    simpa [projVal] using congrArg List.length h2
  omega

private theorem RecvSimInv.bump_unchanged {S : Setup} {b : QueryBudget} {U V : Bytes}
    {uIdx bIdx : ℕ} {c : Fin 4 → ℕ} {stAtom : a1g2RecvShadowStTy.denote}
    {stSh : FgAuthM5RecvSimState S} (t : AuthQuery S)
    (hroom : ∀ j, authSimPred S j t → c j + 1 ≤ authSimBounds b j)
    (h : RecvSimInv S b U V uIdx bIdx c stAtom stSh) :
    RecvSimInv S b U V uIdx bIdx (bumpPred (authSimPred S) c t) stAtom stSh := by
  have h3 : c 3 + 1 ≤ b.q_total := hroom 3 trivial
  have hBump3 : bumpPred (authSimPred S) c t 3 = c 3 + 1 := by simp [bumpPred, authSimPred]
  have hBump0 : c 0 ≤ bumpPred (authSimPred S) c t 0 := by simp only [bumpPred]; split_ifs <;> omega
  have hSub : b.q_total - c 3 = (b.q_total - (c 3 + 1)) + 1 := by omega
  have hAg : AgInv2 b.q_total (b.q_total - bumpPred (authSimPred S) c t 3)
      ⟨stSh.sim, stSh.sigBudget⟩ := by
    rw [hBump3]
    exact AgInv2.mono b.q_total (b.q_total - (c 3 + 1)) _ (hSub ▸ h.ag_inv)
  exact
    { pa_eq        := h.pa_eq
      sim_eq       := h.sim_eq
      sigB_eq      := h.sigB_eq
      extra_eq     := h.extra_eq
      shadow_inv   := h.shadow_inv.bump_unchanged t hroom
      ag_inv       := hAg
      ideal_len    := Nat.le_trans h.ideal_len hBump0
      sendRecs_len := Nat.le_trans h.sendRecs_len hBump0 }

/-! ## All 8 shared non-send/recv arms via `a1g2KindProg_forgetSim` -/

private theorem a1gRecvLiftA1gArm_eval {qTy : Ty pqAtomicSig}
    (arm : Comp pqAtomicOps pqAuthSigAndDdhIface [qTy, a1g2ShadowStTy, authQueryAtomicTy]
      (.prod authRespAtomicTy a1g2ShadowStTy))
    (x : qTy.denote) (s1 : a1g2ShadowStTy.denote) (ex : (embedTy m5RecvExtraTy).denote)
    (q : authQueryAtomicTy.denote) :
    (a1gRecvLiftA1gArm arm).eval (.cons x (.cons (s1, ex) (.cons q .nil))) =
      Prod.map id (fun s1' => (s1', ex)) <$> arm.eval (.cons x (.cons s1 (.cons q .nil))) := by
  simp only [a1gRecvLiftA1gArm, Comp.eval, Expr.eval, Expr.v0, Expr.v1, Env.get, pure_bind]
  rw [compRename_eval arm (liftA1gArmRen (a := qTy) (b := a1g2ShadowStTy)
        (c := a1g2RecvShadowStTy) (d := authQueryAtomicTy))
      (.cons x (.cons s1 (.cons q .nil)))
      (.cons s1 (.cons x (.cons (s1, ex) (.cons q .nil))))
      (fun w => by
        cases w with
        | zero => rfl
        | succ w => cases w with
          | zero => rfl
          | succ w => cases w with | zero => rfl | succ z => nomatch z)]
  simp only [map_eq_bind_pure_comp, Function.comp_def, Prod.map, id_eq]

private theorem isNonSess_eq {S : Setup} (t : AuthQuery S)
    (hNSO : ∀ u i bu m0 m1, t ≠ .sendOPK u i bu m0 m1)
    (hNSN : ∀ u i bu m0 m1, t ≠ .sendNoOPK u i bu m0 m1)
    (hNR : ∀ k j o msg, t ≠ .recvOPK k j o msg)
    (hNRN : ∀ k j l msg, t ≠ .recvNoOPK k j l msg)
    (s1 : a1g2ShadowStTy.denote) (ex : (embedTy m5RecvExtraTy).denote) (b : QueryBudget) :
    (a1g2RecvKindProg S b).handle.eval (.cons (s1, ex) (.cons ((authCodec S).qenc t) .nil)) =
      Prod.map id (fun s1' => (s1', ex)) <$>
        (a1g2KindProg S b).handle.eval (.cons s1 (.cons ((authCodec S).qenc t) .nil)) := by
  have hD1 := dispatchAuthQ_eval_qenc .v1
    (.cons (s1, ex) (.cons ((authCodec S).qenc t) .nil)) t rfl
    (a1gRecvLiftA1gArm (a1gArm_initPrin (AuthKindFuels.ofBudget S b)))
    (a1gRecvLiftA1gArm (a1gArm_corrupt (AuthKindFuels.ofBudget S b)))
    (a1gRecvLiftA1gArm (a1gArm_genSPK (AuthKindFuels.ofBudget S b)))
    (a1gRecvLiftA1gArm (a1gArm_genOPK (AuthKindFuels.ofBudget S b)))
    (a1gRecvArm_send S (AuthKindFuels.ofBudget S b) true)
    (a1gRecvArm_send S (AuthKindFuels.ofBudget S b) false)
    (a1gRecvArm_recv S (AuthKindFuels.ofBudget S b) true)
    (a1gRecvArm_recv S (AuthKindFuels.ofBudget S b) false)
    (a1gRecvLiftA1gArm (a1gArm_roQuery (AuthKindFuels.ofBudget S b)))
    (a1gRecvLiftA1gArm (a1gArm_roRootQuery (AuthKindFuels.ofBudget S b)))
    (a1gRecvLiftA1gArm (a1gArm_revealDh (AuthKindFuels.ofBudget S b)))
    (a1gRecvLiftA1gArm (a1gArm_registerKey (AuthKindFuels.ofBudget S b)))
  have hD2 := dispatchAuthQ_eval_qenc .v1
    (.cons s1 (.cons ((authCodec S).qenc t) .nil)) t rfl
    (a1gArm_initPrin (AuthKindFuels.ofBudget S b))
    (a1gArm_corrupt (AuthKindFuels.ofBudget S b))
    (a1gArm_genSPK (AuthKindFuels.ofBudget S b))
    (a1gArm_genOPK (AuthKindFuels.ofBudget S b))
    (AuthGapDhK.a1gArm_send S (AuthKindFuels.ofBudget S b) true)
    (AuthGapDhK.a1gArm_send S (AuthKindFuels.ofBudget S b) false)
    (AuthGapDhK.a1gArm_recv S (AuthKindFuels.ofBudget S b) true)
    (AuthGapDhK.a1gArm_recv S (AuthKindFuels.ofBudget S b) false)
    (a1gArm_roQuery (AuthKindFuels.ofBudget S b))
    (a1gArm_roRootQuery (AuthKindFuels.ofBudget S b))
    (a1gArm_revealDh (AuthKindFuels.ofBudget S b))
    (a1gArm_registerKey (AuthKindFuels.ofBudget S b))
  change (a1g2RecvKindHandle S b).eval (.cons (s1, ex) (.cons ((authCodec S).qenc t) .nil)) =
    Prod.map id (fun s1' => (s1', ex)) <$>
      (a1g2KindHandle S b).eval (.cons s1 (.cons ((authCodec S).qenc t) .nil))
  exact hD1.trans (by
    dsimp only [a1g2KindHandle]
    rw [hD2]
    cases t with
    | sendOPK u i bu m0 m1 => exact absurd rfl (hNSO u i bu m0 m1)
    | sendNoOPK u i bu m0 m1 => exact absurd rfl (hNSN u i bu m0 m1)
    | recvOPK k j o msg => exact absurd rfl (hNR k j o msg)
    | recvNoOPK k j l msg => exact absurd rfl (hNRN k j l msg)
    | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _
    | roQuery _ | roRootQuery _ _ | revealDhSecrets | registerKey _ =>
      exact a1gRecvLiftA1gArm_eval _ _ s1 ex _)

private theorem fgAuthM5RecvStepHalt_nonSess_eq {S : Setup} (uIdx bIdx maxLen : ℕ) (U V : Bytes)
    (t : AuthQuery S) (stSh : FgAuthM5RecvSimState S)
    (hNSO : ∀ u i bu m0 m1, t ≠ .sendOPK u i bu m0 m1)
    (hNSN : ∀ u i bu m0 m1, t ≠ .sendNoOPK u i bu m0 m1)
    (hNR : ∀ k j o msg, t ≠ .recvOPK k j o msg)
    (hNRN : ∀ k j l msg, t ≠ .recvNoOPK k j l msg) :
    fgAuthM5RecvStepHalt uIdx bIdx S maxLen U V t stSh =
      Prod.map id (fun st1 : FgAuth1KeySimState S =>
        ({ stSh with sim := st1.sim, sigBudget := st1.sigBudget } : FgAuthM5RecvSimState S)) <$>
        fgAuth1KeyStepHalt true uIdx bIdx S maxLen U V t ⟨stSh.sim, stSh.sigBudget⟩ := by
  unfold fgAuthM5RecvStepHalt fgAuth1KeyStepHalt
  by_cases hC : isTargetPrinCorrupted uIdx stSh.sim = true
  · simp only [hC, Bool.true_and, ↓reduceIte, map_pure, Prod.map, id_eq]
  · simp only [hC, Bool.false_eq_true, Bool.true_and, ↓reduceIte]
    unfold fgAuthM5RecvStep fgAuth1KeyStep
    cases t with
    | sendOPK u i bu m0 m1 => exact absurd rfl (hNSO u i bu m0 m1)
    | sendNoOPK u i bu m0 m1 => exact absurd rfl (hNSN u i bu m0 m1)
    | recvOPK k j o msg => exact absurd rfl (hNR k j o msg)
    | recvNoOPK k j l msg => exact absurd rfl (hNRN k j l msg)
    | initPrin u =>
      simp only [map_eq_bind_pure_comp, Function.comp_def, Prod.map, id_eq]
    | genSPK u j =>
      simp only [map_eq_bind_pure_comp, Function.comp_def, Prod.map, id_eq]
    | corruptIK _ | genOPK _ _ _ | roQuery _ | roRootQuery _ _ | revealDhSecrets | registerKey _ =>
      unfold liftAuthSimStep1Key
      simp only [map_bind, map_pure, Prod.map, id_eq]

private theorem recvHandle_nonSess_sim {S : Setup} {b : QueryBudget} {U V : Bytes}
    {uIdx bIdx : ℕ} {c : Fin 4 → ℕ} {stAtom : a1g2RecvShadowStTy.denote}
    {stSh : FgAuthM5RecvSimState S} (t : AuthQuery S)
    (hNSO : ∀ u i bu m0 m1, t ≠ .sendOPK u i bu m0 m1)
    (hNSN : ∀ u i bu m0 m1, t ≠ .sendNoOPK u i bu m0 m1)
    (hNR : ∀ k j o msg, t ≠ .recvOPK k j o msg)
    (hNRN : ∀ k j l msg, t ≠ .recvNoOPK k j l msg)
    (hc : ∀ j, c j ≤ authSimBounds b j)
    (hroom : ∀ j, authSimPred S j t → c j + 1 ≤ authSimBounds b j)
    (hInv : RecvSimInv S b U V uIdx bIdx c stAtom stSh)
    {β : Type}
    (kA : authRespAtomicTy.denote × a1g2RecvShadowStTy.denote → OracleComp GdhSignSimSpec β)
    (kS : AuthResponse × FgAuthM5RecvSimState S → OracleComp GdhSignSimSpec β)
    (hK : ∀ pA pS, (authCodec S).rdec t pA.1 = pS.1 →
      RecvSimInv S b U V uIdx bIdx (bumpPred (authSimPred S) c t) pA.2 pS.2 →
      kA pA = kS pS) :
    ((a1g2RecvKindProg S b).handle.eval (.cons stAtom (.cons ((authCodec S).qenc t) .nil)) >>= kA) =
      (fgAuthM5RecvStepHalt uIdx bIdx S b.q_total U V t stSh >>= kS) := by
  rcases stAtom with ⟨s1, ex⟩
  have hStepAtom := isNonSess_eq t hNSO hNSN hNR hNRN s1 ex b
  have hStepSh := fgAuthM5RecvStepHalt_nonSess_eq uIdx bIdx b.q_total U V t stSh hNSO hNSN hNR hNRN
  obtain ⟨hForget, hSupGdh⟩ := (a1g2KindProg_forgetSim S b (U, V)).hHandle c s1 t hc hroom hInv.shadow_inv
  have h3 : c 3 + 1 ≤ b.q_total := hroom 3 trivial
  have hBump3 : bumpPred (authSimPred S) c t 3 = c 3 + 1 := by simp [bumpPred, authSimPred]
  have hBump0 : c 0 ≤ bumpPred (authSimPred S) c t 0 := by simp only [bumpPred]; split_ifs <;> omega
  have hSub : b.q_total - c 3 = (b.q_total - (c 3 + 1)) + 1 := by omega
  have hAgStep : AgInv2 b.q_total ((b.q_total - (c 3 + 1)) + 1) ⟨stSh.sim, stSh.sigBudget⟩ :=
    hSub ▸ hInv.ag_inv
  have hOldEval :
      (gdhOldAtomicProg S b).handle.eval (.cons (forgetGdh s1) (.cons ((authCodec S).qenc t) .nil)) =
        (fun r => (embedVal authRespTy (authRespToVal r.1),
          embedVal a1g2StTy (a1g2StToVal S b.q_total (pa2Val S U V true uIdx bIdx) r.2))) <$>
        fgAuth1KeyStepHalt true uIdx bIdx S b.q_total U V t ⟨stSh.sim, stSh.sigBudget⟩ := by
    have hs1Eq : forgetGdh s1 = embedVal a1g2StTy
        (a1g2StToVal S b.q_total (pa2Val S U V true uIdx bIdx) ⟨stSh.sim, stSh.sigBudget⟩) :=
      a1g2St_eq_of_recvSimInv hInv
    rw [hs1Eq]
    dsimp only [gdhOldAtomicProg, AtomicLift.liftAuth1Stage,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.fgAuth1KeyGapDhProg]
    refine (liftAuthHandle_eval tlAuthSigDdh S (fun _ => rfl)
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.a1g2HandleDsl S b.q_total) _ t).trans ?_
    have hq : (_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc t =
        _root_.SignalPqxdh.Security.ReductionDsl.authQueryToVal t := by
      cases t <;> rfl
    rw [hq, a1g2HandleDsl_eval S b.q_total ⟨stSh.sim, stSh.sigBudget⟩ U V true uIdx bIdx hAgStep t,
      Functor.map_map]
    rfl
  rw [hStepAtom, hStepSh]
  erw [bind_map_left, bind_map_left]
  refine bind_congr_of_map_eq_inj
    (f := Prod.map id forgetGdh)
    (g := fun r => (embedVal authRespTy (authRespToVal r.1),
      embedVal a1g2StTy (a1g2StToVal S b.q_total (pa2Val S U V true uIdx bIdx) r.2)))
    (hForget.trans hOldEval) ?_ ?_
  · intro r1 hr1 r2 hr2 hEq
    simp only [Prod.mk.injEq] at hEq
    have hR := authRespToVal_inj (embedVal_inj hEq.1)
    have hAg1 := fgAuth1KeyStepHalt_agInv2 true uIdx bIdx b.q_total (b.q_total - (c 3 + 1)) U V t
      ⟨stSh.sim, stSh.sigBudget⟩ hAgStep r1 hr1
    have hAg2 := fgAuth1KeyStepHalt_agInv2 true uIdx bIdx b.q_total (b.q_total - (c 3 + 1)) U V t
      ⟨stSh.sim, stSh.sigBudget⟩ hAgStep r2 hr2
    have hS := a1g2StToVal_inj_of_agInv2 hAg1 hAg2 (embedVal_inj hEq.2)
    exact Prod.ext hR hS
  · intro pA hpA rS hrS hEq
    simp only [Prod.map, id_eq, Prod.mk.injEq] at hEq
    have hShadow' := hSupGdh pA hpA
    have hAg' := fgAuth1KeyStepHalt_agInv2 true uIdx bIdx b.q_total (b.q_total - (c 3 + 1)) U V t
      ⟨stSh.sim, stSh.sigBudget⟩ hAgStep rS hrS
    have hProjSt : projVal a1g2StTy pA.2.1 =
        a1g2StToVal S b.q_total (pa2Val S U V true uIdx bIdx) rS.2 := by
      have := congrArg (projVal a1g2StTy) hEq.2
      rwa [projVal_embedVal] at this
    refine hK (pA.1, (pA.2, ex))
      (rS.1, { stSh with sim := rS.2.sim, sigBudget := rS.2.sigBudget }) ?_ ?_
    · rw [hEq.1, rdec_embed_authResp]
    · exact
        { pa_eq        := congrArg (fun x => x.1.1) hProjSt
          sim_eq       := congrArg (fun x => x.1.2) hProjSt
          sigB_eq      := congrArg Prod.snd hProjSt
          extra_eq     := hInv.extra_eq
          shadow_inv   := hShadow'
          ag_inv       := by rw [hBump3]; exact hAg'
          ideal_len    := Nat.le_trans hInv.ideal_len hBump0
          sendRecs_len := Nat.le_trans hInv.sendRecs_len hBump0 }

/-! ## Shared helper evaluations for `send` and `recv` -/

private theorem take_min_left_eq {α : Type} {K N : ℕ} (L : List α) (h : L.length ≤ K) :
    L.take (min K N) = L.take N := by
  have h1 : (L.take K).take N = L.take N := by rw [List.take_of_length_le h]
  rwa [List.take_take, Nat.min_comm] at h1

private theorem embedPrim_bind_gdh {α β : Type}
    (m : OracleComp _root_.SignalPqxdh.PrimBaseSpec α)
    (k : α → OracleComp _root_.SignalPqxdh.PrimBaseSpec β) :
    _root_.SignalPqxdh.Security.embedPrim (spec := gapDhDdhOracle.spec) (m >>= k) =
      _root_.SignalPqxdh.Security.embedPrim (spec := gapDhDdhOracle.spec) m >>= fun a =>
        _root_.SignalPqxdh.Security.embedPrim (spec := gapDhDdhOracle.spec) (k a) := by
  induction m using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q r ih =>
    change liftM (OracleSpec.query (spec := _root_.SignalPqxdh.PrimBaseSpec + gapDhDdhOracle.spec) (Sum.inl q)) >>= (fun u =>
        _root_.SignalPqxdh.Security.embedPrim (spec := gapDhDdhOracle.spec) (r u >>= k)) =
      (liftM (OracleSpec.query (spec := _root_.SignalPqxdh.PrimBaseSpec + gapDhDdhOracle.spec) (Sum.inl q)) >>= fun u =>
        _root_.SignalPqxdh.Security.embedPrim (spec := gapDhDdhOracle.spec) (r u)) >>= fun a =>
          _root_.SignalPqxdh.Security.embedPrim (spec := gapDhDdhOracle.spec) (k a)
    rw [bind_assoc]
    exact bind_congr fun u => ih u

private theorem embedPrim_pure_gdh {α : Type} (a : α) :
    _root_.SignalPqxdh.Security.embedPrim (spec := gapDhDdhOracle.spec) (pure a) = pure a := rfl

private theorem x25519_congr {a1 a2 b1 b2 : Bytes} (ha : a1 = a2) (hb : b1 = b2) :
    (liftM (OracleSpec.query (spec := GdhSimSpec) (Sum.inl (Sum.inr (.x25519 a1 b1)))) :
      OracleComp GdhSimSpec Bytes) =
    _root_.SignalPqxdh.Security.FgGapDh.primGdhQ (.x25519 a2 b2) := by
  subst ha; subst hb; rfl

private theorem optU32Eq_eval {Γ : List (Ty pqSig)}
    (a b : Expr pqxdhOps Γ (.opt .u32)) (env : Env Γ) :
    (optU32Eq a b).eval env = (a.eval env == b.eval env) := by
  simp only [optU32Eq, _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.eLet2,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.eLet, eCaseOpt,
    Expr.eval, Expr.eval_u32Beq, Env.get_vz, Env.get_vs, v, Ext.step_wk, Ext.refl_wk]
  cases a.eval env <;> cases b.eval env <;> rfl

private theorem sidEq_eval_rev (S : Setup) {Γ : List (Ty pqSig)}
    (a b : Expr pqxdhOps Γ _root_.SignalPqxdh.Security.ReductionDsl.sessionIdTy) (env : Env Γ)
    (sa sb : SessionId S) (ha : a.eval env = sessionIdToVal sa) (hb : b.eval env = sessionIdToVal sb) :
    (sidEq a b).eval env = (sb == sa) := by
  simp only [sidEq, _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.eLet2,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.eLet, eCaseSum,
    nat2Eq, nat3Eq, eval_natEq, Expr.eval, Env.get_vz, Env.get_vs, v, Ext.step_wk, Ext.refl_wk,
    ha, hb]
  cases sa <;> cases sb <;>
    simp [sessionIdToVal, _root_.SignalPqxdh.LegacyCosted.sidV] <;>
    (rw [Bool.eq_iff_iff]; simp [Fin.ext_iff]; tauto)

private theorem sidAny_eval (S : Setup) {Γ : List (Ty pqSig)}
    (L : List (SessionId S)) (sid : SessionId S) (env : Env Γ) :
    (L.map sessionIdToVal).any
      (fun x => (sidEq (.var .vz) (.var (.vs .vz))).eval (.cons x (.cons (sessionIdToVal sid) env))) =
    L.contains sid := by
  rw [List.any_map, List.contains_eq_any_beq]
  congr 1; funext x
  exact sidEq_eval_rev S (.var .vz) (.var (.vs .vz))
    (.cons (sessionIdToVal x) (.cons (sessionIdToVal sid) env)) x sid rfl rfl

private theorem kyberCheckE_eval_hs {Γ : List (Ty pqSig)} (K : ℕ)
    (used : Expr pqxdhOps Γ (.list (.prod .nat (.prod .u32 (.prod .u32 (B 32))))))
    (entry : Expr pqxdhOps Γ (.prod .nat (.prod .u32 (.prod .u32 (B 32)))))
    (env : Env Γ) (hU : (used.eval env).length ≤ K) :
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.kyberCheckE K used entry).eval env =
      checkAndMarkKyberBaseKeySeen (used.eval env) (entry.eval env).1 (entry.eval env).2.1
        (entry.eval env).2.2.1 (entry.eval env).2.2.2 := by
  simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.kyberCheckE,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.eLet2,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.eLet, eAny, Expr.anyBounded,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.kyberEq, eval_natEq,
    Expr.eval_u32Beq, Expr.eval_bytesBeq, Expr.eval, Env.get_vz, Env.get_vs,
    v, Ext.step_wk, Ext.refl_wk, List.take_of_length_le hU, checkAndMarkKyberBaseKeySeen]
  have hCont :
      (used.eval env).any (fun x => (entry.eval env).1 == x.1 &&
        ((entry.eval env).2.1 == x.2.1 && ((entry.eval env).2.2.1 == x.2.2.1 && (entry.eval env).2.2.2 == x.2.2.2))) =
      (used.eval env).contains ((entry.eval env).1, (entry.eval env).2.1, (entry.eval env).2.2.1, (entry.eval env).2.2.2) := by
    rw [List.contains_eq_any_beq]; congr 1
  rw [hCont]

private theorem embedPrim_map_gdh {α β : Type} (f : α → β)
    (m : OracleComp _root_.SignalPqxdh.PrimBaseSpec α) :
    _root_.SignalPqxdh.Security.embedPrim (spec := gapDhDdhOracle.spec) (f <$> m) =
      f <$> _root_.SignalPqxdh.Security.embedPrim (spec := gapDhDdhOracle.spec) m := by
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp, embedPrim_bind_gdh]; rfl

private theorem comp_eval_bind_eq {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    (c1 : Comp pqxdhOps pqGapDhIface Γ a) (c2 : Comp pqxdhOps pqGapDhIface (a :: Γ) b) (env : Env Γ) :
    (Comp.bind c1 c2).eval env = c1.eval env >>= fun x => c2.eval (.cons x env) := rfl

private theorem comp_eval_caseOpt_eq {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    (e : Expr pqxdhOps Γ (.opt a)) (cNone : Comp pqxdhOps pqGapDhIface Γ b)
    (cSome : Comp pqxdhOps pqGapDhIface (a :: Γ) b) (env : Env Γ) :
    (Comp.caseOpt e cNone cSome).eval env =
      match e.eval env with | none => cNone.eval env | some x => cSome.eval (.cons x env) := by
  cases h : e.eval env <;> simp [Comp.eval, h]

private theorem findHonestC_kon_eval (S : Setup) (b : QueryBudget)
    {Γ₁ Δ : List (Ty pqSig)} (st : Var Γ₁ authStateTy) [h₁ : Ext Γ₁ Δ]
    (ik : Expr pqxdhOps Δ (B 32)) (env : Env Δ) (s : AuthState S)
    (hst : Env.get env (h₁.wk st) = authStateToVal s)
    (hPrin : s.principals.length ≤ (AuthKindFuels.ofBudget S b).K_on) :
    (findHonestC S (AuthKindFuels.ofBudget S b).K_on st ik).eval env =
      Option.map (Prod.map id principalEntryToVal) <$>
        _root_.SignalPqxdh.Security.FgGapDh.findHonestPrincipalPrim S s.principals (ik.eval env) := by
  rw [agFindHonest_eq]
  exact findHonestC_eval S env s st hst ik hPrin

private theorem resolveSigPkC_kon_eval (S : Setup) (b : QueryBudget)
    {Γ₁ Δ : List (Ty pqSig)} (st : Var Γ₁ authStateTy) [h₁ : Ext Γ₁ Δ]
    (ik : Expr pqxdhOps Δ (B 32)) (env : Env Δ) (s : AuthState S)
    (hst : Env.get env (h₁.wk st) = authStateToVal s)
    (hPrin : s.principals.length ≤ (AuthKindFuels.ofBudget S b).K_on) :
    (resolveSigPkC S (AuthKindFuels.ofBudget S b).K_on st ik).eval env =
      _root_.SignalPqxdh.Security.FgGapDh.resolveSigPkPrim S s.principals (ik.eval env) := by
  rw [agResolveSigPk_eq]
  exact resolveSigPkC_eval S env s st hst ik hPrin

private theorem koskBundleOkPowsC_kon_eval (S : Setup) (b : QueryBudget)
    {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) (pows : Var Γ₂ (.list (.prod (B 32) (B 32))))
    (bu : Var Γ₃ preKeyBundleTy) [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ]
    (env : Env Δ) (s : AuthState S) (P : List (Bytes × Bytes)) (bv : PreKeyBundleInput)
    (hst : Env.get env (h₁.wk st) = authStateToVal s)
    (hp : Env.get env (h₂.wk pows) = P) (hbu : Env.get env (h₃.wk bu) = preKeyBundleToVal bv)
    (hPrin : s.principals.length ≤ (AuthKindFuels.ofBudget S b).K_on)
    (hSpk : s.spkBundles.length ≤ (AuthKindFuels.ofBudget S b).K_on)
    (hOpk : s.opkEntries.length ≤ (AuthKindFuels.ofBudget S b).K_on)
    (hP : P.length ≤ (AuthKindFuels.ofBudget S b).K_on) :
    (koskBundleOkPowsC S (AuthKindFuels.ofBudget S b).K_on st pows bu).eval env =
      _root_.SignalPqxdh.Security.FgGapDh.koskBundleOkPrim S s.principals s.spkBundles s.opkEntries P bv := by
  let K := (AuthKindFuels.ofBudget S b).K_on
  change (koskBundleOkPowsC S K st pows bu).eval env = _
  simp only [koskBundleOkPowsC, bindV, caseOptV, v, Comp.eval]
  rw [findHonestC_eval S _ s st hst _ hPrin]
  simp only [_root_.SignalPqxdh.Security.FgGapDh.koskBundleOkPrim, agFindHonest_eq,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.agIsGameSpk_eq,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.agIsGameOpk_eq,
    bind_map_left, pure_bind]
  have hIk : (buIkB (Expr.var (h₃.wk bu))).eval env = bv.ikB := by simp [Expr.eval, hbu]
  rw [hIk]
  refine bind_congr fun r => ?_
  rw [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.isAdvPowsC_eval K _ P pows (by simpa using hp) hP]
  simp only [bind_assoc, pure_bind]
  have hIk2 : (buIkB (Expr.var (Ext.wk bu))).eval
      (.cons (Option.map (Prod.map id principalEntryToVal) r) env :
        Env (.opt (.prod .nat _root_.SignalPqxdh.Security.ReductionDsl.principalEntryTy) :: Δ)) = bv.ikB := by
    simp [Expr.eval, Ext.step_wk, hbu]
  rw [hIk2]
  refine bind_congr fun w1 => ?_
  rw [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.isGameSpkC_eval S _ s st (by simpa using hst) _ hSpk]
  have hSpkPk : (buSpkB (Expr.var (Ext.wk bu))).eval
      (.cons (_root_.SignalPqxdh.Security.FgGapDh.isAdvRegisteredPows P w1)
        (.cons (Option.map (Prod.map id principalEntryToVal) r) env) :
        Env (.bool :: .opt (.prod .nat _root_.SignalPqxdh.Security.ReductionDsl.principalEntryTy) :: Δ)) = bv.spkB := by
    simp [Expr.eval, Ext.step_wk, hbu]
  rw [hSpkPk]
  refine bind_congr fun spkG => ?_
  rw [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.isAdvPowsC_eval K _ P pows (by simpa using hp) hP]
  simp only [bind_assoc, pure_bind]
  have hSpkPk2 : (buSpkB (Expr.var (Ext.wk bu))).eval
      (.cons spkG (.cons (_root_.SignalPqxdh.Security.FgGapDh.isAdvRegisteredPows P w1)
        (.cons (Option.map (Prod.map id principalEntryToVal) r) env)) :
        Env (.bool :: .bool :: .opt (.prod .nat _root_.SignalPqxdh.Security.ReductionDsl.principalEntryTy) :: Δ)) = bv.spkB := by
    simp [Expr.eval, Ext.step_wk, hbu]
  rw [hSpkPk2]
  refine bind_congr fun w2 => ?_
  simp only [Expr.eval, Ext.step_wk, Env.get_vs, hbu, preKeyBundleToVal,
    _root_.SignalPqxdh.LegacyCosted.bundleV]
  rcases hb : bv.opkB? with _ | ⟨oid, opk⟩
  · simp only [Expr.eval, isSomeE, Ext.refl_wk, Env.get_vs, Env.get_vz]
    cases r <;> cases spkG <;> rfl
  · simp only
    rw [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.isGameOpkC_eval S _ s st (by simpa using hst) _ hOpk]
    have hOpkPk : (@Expr.snd pqSig pqxdhOps _ _ _ (.var .vz)).eval
        (.cons (oid, opk) (.cons (_root_.SignalPqxdh.Security.FgGapDh.isAdvRegisteredPows P w2)
          (.cons spkG (.cons (_root_.SignalPqxdh.Security.FgGapDh.isAdvRegisteredPows P w1)
            (.cons (Option.map (Prod.map id principalEntryToVal) r) env)))) :
          Env (.prod _root_.SignalPqxdh.LegacyCosted.U32 (B 32) :: .bool :: .bool :: .bool ::
            .opt (.prod .nat _root_.SignalPqxdh.Security.ReductionDsl.principalEntryTy) :: Δ)) = opk := by
      simp [Expr.eval]
    erw [hOpkPk]
    refine bind_congr fun opkG => ?_
    rw [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.isAdvPowsC_eval K _ P pows (by simpa using hp) hP]
    simp only [bind_assoc, pure_bind]
    have hOpkPk2 : (@Expr.snd pqSig pqxdhOps _ _ _ (.var (.vs .vz))).eval
        (.cons opkG (.cons (oid, opk) (.cons (_root_.SignalPqxdh.Security.FgGapDh.isAdvRegisteredPows P w2)
          (.cons spkG (.cons (_root_.SignalPqxdh.Security.FgGapDh.isAdvRegisteredPows P w1)
            (.cons (Option.map (Prod.map id principalEntryToVal) r) env))))) :
          Env (.bool :: .prod _root_.SignalPqxdh.LegacyCosted.U32 (B 32) :: .bool :: .bool :: .bool ::
            .opt (.prod .nat _root_.SignalPqxdh.Security.ReductionDsl.principalEntryTy) :: Δ)) = opk := by
      simp [Expr.eval]
    erw [hOpkPk2]
    refine bind_congr fun w3 => ?_
    simp only [Expr.eval, isSomeE, Ext.refl_wk, Env.get_vs, Env.get_vz]
    cases r <;> cases spkG <;> cases opkG <;> rfl

private theorem koskSenderOkPowsC_kon_eval (S : Setup) (b : QueryBudget)
    {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) (pows : Var Γ₂ (.list (.prod (B 32) (B 32))))
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ]
    (env : Env Δ) (s : AuthState S) (P : List (Bytes × Bytes)) (ik : Expr pqxdhOps Δ (B 32))
    (hst : Env.get env (h₁.wk st) = authStateToVal s)
    (hp : Env.get env (h₂.wk pows) = P)
    (hPrin : s.principals.length ≤ (AuthKindFuels.ofBudget S b).K_on)
    (hP : P.length ≤ (AuthKindFuels.ofBudget S b).K_on) :
    (koskSenderOkPowsC S (AuthKindFuels.ofBudget S b).K_on st pows ik).eval env =
      _root_.SignalPqxdh.Security.FgGapDh.koskSenderOkPrim S s.principals P (ik.eval env) := by
  let K := (AuthKindFuels.ofBudget S b).K_on
  change (koskSenderOkPowsC S K st pows ik).eval env = _
  simp only [koskSenderOkPowsC, letV, bindV, v, Comp.eval_letC, Comp.eval, Expr.eval, Env.get_vz,
    Ext.step_wk, Ext.refl_wk]
  rw [findHonestC_eval S _ s st (by simpa using hst) _ hPrin]
  simp only [_root_.SignalPqxdh.Security.FgGapDh.koskSenderOkPrim, agFindHonest_eq, bind_map_left]
  refine bind_congr fun r => ?_
  rw [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.isAdvPowsC_eval K _ P pows (by simpa using hp) hP]
  simp only [Expr.eval, bind_assoc, pure_bind, isSomeE]
  cases r <;> rfl

private theorem lookupSpkSkC_kon_eval (S : Setup) (b : QueryBudget)
    {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) (pows : Var Γ₂ (.list (.prod (B 32) (B 32))))
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ]
    (env : Env Δ) (s : AuthState S) (P : List (Bytes × Bytes)) (pk : Expr pqxdhOps Δ (B 32))
    (hst : Env.get env (h₁.wk st) = authStateToVal s)
    (hp : Env.get env (h₂.wk pows) = P)
    (hSpk : s.spkBundles.length ≤ (AuthKindFuels.ofBudget S b).K_on)
    (hP : P.length ≤ (AuthKindFuels.ofBudget S b).K_on) :
    (lookupSpkSkC S (AuthKindFuels.ofBudget S b).K_on st pows pk).eval env =
      _root_.SignalPqxdh.Security.FgGapDh.lookupSpkSkPrim S s.spkBundles P (pk.eval env) :=
  lookupSpkSkC_eval S (AuthKindFuels.ofBudget S b).K_on env s st P pows hst hp hP pk hSpk

private theorem checkBundleProvExactGdhC_eval (S : Setup) (b : QueryBudget)
    {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) (bu : Var Γ₂ preKeyBundleTy)
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] (env : Env Δ)
    (s : AuthState S) (bv : PreKeyBundleInput)
    (hst : Env.get env (h₁.wk st) = authStateToVal s)
    (hbu : Env.get env (h₂.wk bu) = preKeyBundleToVal bv)
    (hPrin : s.principals.length ≤ (AuthKindFuels.ofBudget S b).K_on)
    (hSpk : s.spkBundles.length ≤ (AuthKindFuels.ofBudget S b).K_on)
    (hOpk : s.opkEntries.length ≤ (AuthKindFuels.ofBudget S b).K_on) :
    (checkBundleProvExactGdhC S (AuthKindFuels.ofBudget S b) st bu).eval env =
      (fun r => (r.1, (r.2.1, r.2.2))) <$>
        _root_.SignalPqxdh.Security.FgGapDh.embedPrim (spec := gapDhDdhOracle.spec)
          (checkBundleProvenanceExactPrim S s.principals s.spkBundles s.opkEntries bv) := by
  let F := AuthKindFuels.ofBudget S b
  have hSpk' : s.spkBundles.length ≤ F.K_on := hSpk
  have hOpk' : s.opkEntries.length ≤ F.K_on := hOpk
  have hMdhEq : F.M_dh = min F.K_on S.N_dh := (AuthKindFuels.min_K_on_N_dh S b).symm
  change (checkBundleProvExactGdhC S F st bu).eval env = _
  simp only [checkBundleProvExactGdhC, bindV, letV, caseOptV, eAny, anyMV,
    Comp.eval_letC, Comp.eval, Comp.eval_liftChal, checkBundleProvenanceExactPrim]
  rw [agS_embedPrim_eq, findHonestC_kon_eval S b st (buIkB (v bu)) env s hst hPrin]
  have hIk : (buIkB (v bu)).eval env = bv.ikB := by simp [v, Expr.eval, hbu]
  rw [hIk, agFindHonest_eq, embedPrim_map_gdh, embedPrim_bind_gdh, map_bind, bind_map_left]
  refine bind_congr fun f => ?_
  cases f with
  | none =>
    change pure (false, (false, false)) =
      (fun r => (r.1, (r.2.1, r.2.2))) <$> pure (false, false, false)
    rfl
  | some p =>
    rcases p with ⟨k, pE⟩
    have hSpkTake : (s.spkBundles.map (Prod.map id spkBundleEntryToVal)).take F.K_on =
        s.spkBundles.map (Prod.map id spkBundleEntryToVal) :=
      List.take_of_length_le (by simpa using hSpk')
    have hOpkTake : (s.opkEntries.map (Prod.map (fun (u, j, o) => (u, (j, o))) opkEntryToVal)).take F.M_dh =
        (s.opkEntries.take S.N_dh).map (Prod.map (fun (u, j, o) => (u, (j, o))) opkEntryToVal) := by
      rw [hMdhEq, take_min_left_eq _ (by simpa using hOpk'), List.map_take]
    simp only [Option.map_some, v, Expr.eval, Env.get_vs, Env.get_vz, Ext.step_wk, Ext.refl_wk,
      hst, hbu, sbSpkPk, sbPqspkPk, buSpkB, buPqspkB,
      oeOpkPk, authStateToVal, preKeyBundleToVal, _root_.SignalPqxdh.LegacyCosted.bundleV,
      hSpkTake, hOpkTake, List.any_map, Function.comp_def, Prod.map, id_eq,
      eval_natEq, Expr.eval_bytesBeq]
    cases bv.opkB? with
    | none =>
      simp only [pure_bind]
      rfl
    | some opk =>
      rcases opk with ⟨opkId, opkPk⟩
      simp only [embedPrim_bind_gdh, map_eq_bind_pure_comp, Function.comp_def, bind_assoc]
      congr 1
      generalize s.opkEntries.take S.N_dh = L
      induction L with
      | nil => rfl
      | cons x xs ih =>
        rcases x with ⟨⟨u, j, o⟩, e⟩
        simp only [List.map_cons, _root_.ReductionDsl.anyML, _root_.SignalPqxdh.Security.anyMPrim,
          embedPrim_bind_gdh, eval_queryPrimC, Expr.eval, opkEntryToVal, Prod.map,
          _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.PTag.dec_pow8,
          _root_.SignalPqxdh.LegacyCosted.PTag.enc, id_map, Env.get_vz, Env.get_vs,
          bind_assoc, pure_bind]
        refine bind_congr fun p1 => bind_congr fun p2 => ?_
        cases (u == k && p1 == p2) with
        | true => rfl
        | false => exact ih

private theorem checkBundleSpkHonIdealGdhC_eval (S : Setup) (b : QueryBudget)
    {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) (bu : Var Γ₂ preKeyBundleTy)
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] (env : Env Δ)
    (s : AuthState S) (bv : PreKeyBundleInput)
    (hst : Env.get env (h₁.wk st) = authStateToVal s)
    (hbu : Env.get env (h₂.wk bu) = preKeyBundleToVal bv)
    (hPrin : s.principals.length ≤ (AuthKindFuels.ofBudget S b).K_on)
    (hSpk : s.spkBundles.length ≤ (AuthKindFuels.ofBudget S b).K_on) :
    (checkBundleSpkHonIdealGdhC S (AuthKindFuels.ofBudget S b) st bu).eval env =
      _root_.SignalPqxdh.Security.FgGapDh.embedPrim (spec := gapDhDdhOracle.spec)
        (checkBundleSpkHonIdealPrim S s.principals s.spkBundles bv) := by
  let F := AuthKindFuels.ofBudget S b
  have hSpk' : s.spkBundles.length ≤ F.K_on := hSpk
  have hMdhEq : F.M_dh = min F.K_on S.N_dh := (AuthKindFuels.min_K_on_N_dh S b).symm
  change (checkBundleSpkHonIdealGdhC S F st bu).eval env = _
  simp only [checkBundleSpkHonIdealGdhC, bindV, letV, caseOptV, anyMV,
    Comp.eval_letC, Comp.eval, Comp.eval_liftChal, checkBundleSpkHonIdealPrim]
  rw [agS_embedPrim_eq, findHonestC_kon_eval S b st (buIkB (v bu)) env s hst hPrin]
  have hIk : (buIkB (v bu)).eval env = bv.ikB := by simp [v, Expr.eval, hbu]
  rw [hIk, agFindHonest_eq, embedPrim_map_gdh, embedPrim_bind_gdh, bind_map_left]
  refine bind_congr fun f => ?_
  cases f with
  | none => rfl
  | some p =>
    rcases p with ⟨k, pE⟩
    have hSpkTake : (s.spkBundles.map (Prod.map id spkBundleEntryToVal)).take F.M_dh =
        (s.spkBundles.take S.N_dh).map (Prod.map id spkBundleEntryToVal) := by
      rw [hMdhEq, take_min_left_eq _ (by simpa using hSpk'), List.map_take]
    simp only [Option.map_some, v, Expr.eval, Env.get_vs, Env.get_vz,
      Ext.step_wk, Ext.refl_wk, hst, authStateToVal, hSpkTake, Prod.map, id_eq]
    have hBuSpk : (env.get (h₂.wk bu)).2.2.1 = bv.spkB := by rw [hbu]; rfl
    generalize s.spkBundles.take S.N_dh = L
    induction L with
    | nil => rfl
    | cons x xs ih =>
      rcases x with ⟨⟨u, j⟩, b_e⟩
      rw [List.map_cons]
      dsimp only [_root_.ReductionDsl.anyML, _root_.SignalPqxdh.Security.anyMPrim]
      simp only [eval_queryPrimC, Expr.eval, sbSpkPk, buSpkB, principalEntryToVal,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.PTag.dec_pow8,
        _root_.SignalPqxdh.LegacyCosted.PTag.enc, id_map, Env.get_vz, Env.get_vs, eval_natEq,
        Expr.eval_bytesBeq, Prod.map, id_eq, hBuSpk, embedPrim_bind_gdh,
        bind_assoc, pure_bind] at ih ⊢
      refine bind_congr (m := OracleComp GdhSimSpec) fun p1 => ?_
      have hPow2 :
          (liftM (OracleSpec.query (spec := _root_.SignalPqxdh.PrimBaseSpec + gapDhDdhOracle.spec)
            (Sum.inl (Sum.inr (.pow8 (env.get (h₂.wk bu)).2.2.1)))) :
            OracleComp (_root_.SignalPqxdh.PrimBaseSpec + gapDhDdhOracle.spec) Bytes) =
          liftM (OracleSpec.query (spec := _root_.SignalPqxdh.PrimBaseSpec + gapDhDdhOracle.spec)
            (Sum.inl (Sum.inr (.pow8 bv.spkB)))) := by
        rw [hBuSpk]
      rw [hPow2] at ih ⊢
      refine bind_congr (m := OracleComp GdhSimSpec) fun p2 => ?_
      rcases Bool.eq_false_or_eq_true (pE.corrupted && p1 == p2) with h1 | h1 <;>
        rcases Bool.eq_false_or_eq_true (u == k) with h2 | h2 <;>
        rcases Bool.eq_false_or_eq_true (b_e.spkPk == bv.spkB) with h3 | h3 <;>
        simp only [spkBundleEntryToVal, h1, h2, h3, Bool.true_or, Bool.false_or, Bool.and_true,
          Bool.and_false, ↓reduceIte, Bool.false_eq_true,
          embedPrim_pure_gdh]
      all_goals exact ih

private theorem eval_sampleMsgKeys80GdhC {Δ : List (Ty pqSig)} (env : Env Δ) :
    (sampleMsgKeys80GdhC (Γ := Δ)).eval env = msgKeysToVal <$> unifGdh sampleMessageKeys80 := by
  simp only [sampleMsgKeys80GdhC, Comp.eval, pqGapDhIface, _root_.SignalPqxdh.LegacyCosted.pqChalIface,
    _root_.SignalPqxdh.LegacyCosted.pqSamplers, unifGdh, _root_.SignalPqxdh.Security.FgGapDh.embedUnif]
  rfl

private theorem comp_eval_iteC_of_eq {ι : Type} {T : OracleSpec ι}
    {I : _root_.ReductionDsl.Iface pqSig T}
    {Γ : List (Ty pqSig)} {t : Ty pqSig} (b : Expr pqxdhOps Γ .bool) (c d : Comp pqxdhOps I Γ t)
    (ρ : Env Γ) {v : Bool} (hv : b.eval ρ = v) :
    (Comp.iteC b c d).eval ρ = if v = true then c.eval ρ else d.eval ρ := by
  simp only [Comp.eval, hv]

private theorem lift_ite_bind_congr_bool {α₁ α₂ β : Type} {c1 c2 : Bool}
    {t1 e1 : OracleComp GdhSimSpec α₁} {t2 e2 : OracleComp GdhSimSpec α₂}
    {k1 : α₁ → OracleComp GdhSignSimSpec β} {k2 : α₂ → OracleComp GdhSignSimSpec β}
    (hc : c1 = c2)
    (ht : c1 = true → (liftGdhToSign t1 >>= k1) = (liftGdhToSign t2 >>= k2))
    (he : c1 = false → (liftGdhToSign e1 >>= k1) = (liftGdhToSign e2 >>= k2)) :
    (liftGdhToSign (if c1 = true then t1 else e1) >>= k1) =
    (liftGdhToSign (if c2 = true then t2 else e2) >>= k2) := by
  subst hc; cases c1
  · simp [he rfl]
  · simp [ht rfl]

private theorem lift_bind_congr_eq {α β : Type}
    {m₁ m₂ : OracleComp GdhSimSpec α} {k₁ k₂ : α → OracleComp GdhSignSimSpec β}
    (hm : m₁ = m₂) (hk : ∀ x, k₁ x = k₂ x) :
    (liftGdhToSign m₁ >>= k₁) = (liftGdhToSign m₂ >>= k₂) := by
  rw [hm]; exact bind_congr hk

private theorem eval_sampleBytes32C_gdh {Δ : List (Ty pqSig)} (env : Env Δ) :
    (Comp.sampleBytes32C (C := gapDhDdhOracle) (Γ := Δ)).eval env = unifGdh sampleScalar32 := by
  rw [eval_sampleBytes32C]; rfl

private theorem eval_sampleDrKey96C_gdh {Δ : List (Ty pqSig)} (env : Env Δ) :
    (Comp.sampleDrKey96C (C := gapDhDdhOracle) (Γ := Δ)).eval env =
      drKeyToVal <$> unifGdh sampleDRKey96 := by
  rw [eval_sampleDrKey96C]
  simp only [unifGdh, _root_.SignalPqxdh.Security.FgGapDh.embedUnif,
    _root_.SignalPqxdh.Security.embedUnif, _root_.SignalPqxdh.Security.embedPrim, liftComp_map]
  rfl

private theorem patchWithShadowC_couple_sign {S : Setup} {b : QueryBudget} {nOn nRo : ℕ}
    {Γ₁ Δ₁ : List (Ty pqSig)}
    (k₁ : Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.patchKeyTy) [hExt₁ : Ext Γ₁ Δ₁]
    (fgLE₁ : Expr pqxdhOps Δ₁ (.list fgPatchEntryTy))
    (fgSessE₁ : Expr pqxdhOps Δ₁ (.list seqFgEntryTy))
    (fgCtrE₁ : Expr pqxdhOps Δ₁ .nat)
    (env₁ : Env Δ₁)
    (fgRoAvl : _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.fgRoAvlTy.denote)
    (p1 p2 p3 : FgPoS) (p4? : Option FgPoS) (ss : Bytes) (fgL : List FgPatchEntry)
    (hk : Env.get env₁ (hExt₁.wk k₁) =
      (fgPosToVal p1, (fgPosToVal p2, (fgPosToVal p3, (p4?.map fgPosToVal, ss)))))
    (hL : fgLE₁.eval env₁ = fgL.map fgPatchEntryToVal)
    (hCap : (nOn + 1) + nRo ≤ (AuthKindFuels.ofBudget S b).K_ro)
    (hShadow : FgTableShadow S b nOn nRo
      (embedVal (.list fgPatchEntryTy) (fgLE₁.eval env₁)) fgRoAvl
      (embedVal (.list seqFgEntryTy) (fgSessE₁.eval env₁)) (fgCtrE₁.eval env₁))
    {β : Type}
    (kA : (drKeyTy.denote × (List fgPatchEntryTy.denote × (List seqFgEntryTy.denote × ℕ))) →
      OracleComp GdhSignSimSpec β)
    (kS : DRKey × List FgPatchEntry → OracleComp GdhSignSimSpec β)
    (hK : ∀ rA rS,
      rA.1 = drKeyToVal rS.1 →
      rA.2.1 = rS.2.map fgPatchEntryToVal →
      FgTableShadow S b (nOn + 1) nRo
        (embedVal (.list fgPatchEntryTy) rA.2.1) fgRoAvl
        (embedVal (.list seqFgEntryTy) rA.2.2.1) rA.2.2.2 →
      rS.2.length ≤ fgL.length + 1 →
      kA rA = kS rS) :
    (liftGdhToSign ((patchWithShadowC (AuthKindFuels.ofBudget S b).K_ro k₁ fgLE₁ fgSessE₁ fgCtrE₁).eval env₁) >>= kA) =
      (liftGdhToSign (fgPatch b.q_total p1 p2 p3 p4? ss fgL) >>= kS) := by
  let env₂ : Env [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.patchKeyTy, .list fgPatchEntryTy] :=
    .cons (fgPosToVal p1, (fgPosToVal p2, (fgPosToVal p3, (p4?.map fgPosToVal, ss))))
      (.cons (fgL.map fgPatchEntryToVal) .nil)
  obtain ⟨hMap1, hSup1⟩ := patchWithShadowC_sim (S := S) (b := b) (nOn := nOn) (nRo := nRo)
    k₁ (.vz : Var [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.patchKeyTy, .list fgPatchEntryTy] _)
    fgLE₁ fgSessE₁ fgCtrE₁ (.var (.vs .vz)) env₁ env₂ fgRoAvl hk hL hCap hShadow
  have hMap2 : (patchC b.q_total
      (.vz : Var [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.patchKeyTy, .list fgPatchEntryTy] _)
      (.var (.vs .vz))).eval env₂ =
      Prod.map drKeyToVal (List.map fgPatchEntryToVal) <$> fgPatch b.q_total p1 p2 p3 p4? ss fgL := by
    rw [patchC_eval]
    have hLMap : (fgL.map fgPatchEntryToVal).map valToFgPatchEntry = fgL := by
      rw [List.map_map]; refine List.map_id'' (fun e => ?_) fgL
      cases e with | mk p1 p2 p3 p4 ss dk =>
        simp only [Function.comp_def, fgPatchEntryToVal, valToFgPatchEntry,
          valToFgPos_fgPosToVal, valToDrKey_drKeyToVal]
        cases p4 with
        | none => rfl
        | some v4 => cases v4 <;> rfl
    have hp4 : (p4?.map fgPosToVal).map valToFgPos = p4? := by
      cases p4? with | none => rfl | some v4 => cases v4 <;> rfl
    simp only [env₂, Ext.wk, Env.get, Expr.eval, valToFgPos_fgPosToVal, hp4, hLMap]
    rfl
  have hMapSign :
      (fun r => (r.1, r.2.1)) <$>
        liftGdhToSign ((patchWithShadowC (AuthKindFuels.ofBudget S b).K_ro k₁ fgLE₁ fgSessE₁ fgCtrE₁).eval env₁) =
      Prod.map drKeyToVal (List.map fgPatchEntryToVal) <$>
        liftGdhToSign (fgPatch b.q_total p1 p2 p3 p4? ss fgL) := by
    rw [← liftGdhToSign_map, ← liftGdhToSign_map, hMap1, hMap2]
  have hSupLen : ∀ rS ∈ support (fgPatch b.q_total p1 p2 p3 p4? ss fgL), rS.2.length ≤ fgL.length + 1 := by
    intro rS hrS
    unfold fgPatch at hrS
    simp only [MonadAttach.mem_support_bind] at hrS
    rcases hrS with ⟨o, _, hrS⟩
    cases o with
    | none =>
      simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hrS
      rcases hrS with ⟨_, _, rfl⟩; simp
    | some _ =>
      simp only [support_pure, Set.mem_singleton_iff] at hrS
      subst hrS; exact Nat.le_succ _
  refine bind_congr_of_map_eq_inj hMapSign
    (fun _ _ _ _ h => prod_map_inj drKeyToVal_inj (list_map_inj fgPatchEntryToVal_inj) h)
    (fun rA hrA rS hrS hEq => by
      simp only [Prod.map, Prod.mk.injEq] at hEq
      exact hK rA rS hEq.1 hEq.2 (hSup1 rA (mem_support_liftGdhToSign hrA))
        (hSupLen rS (mem_support_liftGdhToSign hrS)))

private theorem rootPatchWithShadowC_couple_sign {S : Setup} {b : QueryBudget} {nOn nRoot : ℕ}
    {Δ₁ : List (Ty pqSig)}
    (rkE₁ : Expr pqxdhOps Δ₁ (B 32)) (posE₁ : Expr pqxdhOps Δ₁ fgPosTy)
    (rootLE₁ : Expr pqxdhOps Δ₁ (.list rootEntryTy))
    (rootSessE₁ : Expr pqxdhOps Δ₁ (.list seqRootEntryTy))
    (rootCtrE₁ : Expr pqxdhOps Δ₁ .nat)
    (env₁ : Env Δ₁)
    (rootRoAvl : _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.fgRootRoAvlTy.denote)
    (rk : Bytes) (pos : FgPoS) (rootL : List FgRootEntry)
    (hrk : rkE₁.eval env₁ = rk) (hpos : posE₁.eval env₁ = fgPosToVal pos)
    (hL : rootLE₁.eval env₁ = rootL.map rootEntryToVal)
    (hCap : (nOn + 1) + nRoot ≤ (AuthKindFuels.ofBudget S b).K_ro)
    (hShadow : RootTableShadow S b nOn nRoot
      (embedVal (.list rootEntryTy) (rootLE₁.eval env₁)) rootRoAvl
      (embedVal (.list seqRootEntryTy) (rootSessE₁.eval env₁)) (rootCtrE₁.eval env₁))
    {β : Type}
    (kA : ((Bytes × Bytes) × (List rootEntryTy.denote × (List seqRootEntryTy.denote × ℕ))) →
      OracleComp GdhSignSimSpec β)
    (kS : (Bytes × Bytes) × List FgRootEntry → OracleComp GdhSignSimSpec β)
    (hK : ∀ rA rS,
      rA.1 = rS.1 →
      rA.2.1 = rS.2.map rootEntryToVal →
      RootTableShadow S b (nOn + 1) nRoot
        (embedVal (.list rootEntryTy) rA.2.1) rootRoAvl
        (embedVal (.list seqRootEntryTy) rA.2.2.1) rA.2.2.2 →
      rS.2.length ≤ rootL.length + 1 →
      kA rA = kS rS) :
    (liftGdhToSign ((rootPatchWithShadowC (AuthKindFuels.ofBudget S b).K_ro
        rkE₁ posE₁ rootLE₁ rootSessE₁ rootCtrE₁).eval env₁) >>= kA) =
      (liftGdhToSign (fgRootPatch b.q_total rk pos rootL) >>= kS) := by
  let env₂ : Env [B 32, fgPosTy, .list rootEntryTy] :=
    .cons rk (.cons (fgPosToVal pos) (.cons (rootL.map rootEntryToVal) .nil))
  obtain ⟨hMap1, hSup1⟩ := rootPatchWithShadowC_sim (S := S) (b := b) (nOn := nOn) (nRoot := nRoot)
    rkE₁ posE₁ rootLE₁ rootSessE₁ rootCtrE₁
    (.var .vz) (.var (.vs .vz)) (.var (.vs (.vs .vz))) env₁ env₂ rootRoAvl hrk hpos hL hCap hShadow
  have hMap2 : (rootPatchC b.q_total (.var .vz) (.var (.vs .vz)) (.var (.vs (.vs .vz)))).eval env₂ =
      Prod.map id (List.map rootEntryToVal) <$> fgRootPatch b.q_total rk pos rootL := by
    rw [rootPatchC_eval]
    have hLMap : (rootL.map rootEntryToVal).map valToRootEntry = rootL := by
      rw [List.map_map]; refine List.map_id'' (fun e => ?_) rootL
      cases e with | mk rk pos rk1 ck => cases pos <;> rfl
    simp only [env₂, Expr.eval, Env.get, valToFgPos_fgPosToVal, hLMap]
    rfl
  have hMapSign :
      (fun r => (r.1, r.2.1)) <$>
        liftGdhToSign ((rootPatchWithShadowC (AuthKindFuels.ofBudget S b).K_ro
          rkE₁ posE₁ rootLE₁ rootSessE₁ rootCtrE₁).eval env₁) =
      Prod.map id (List.map rootEntryToVal) <$>
        liftGdhToSign (fgRootPatch b.q_total rk pos rootL) := by
    rw [← liftGdhToSign_map, ← liftGdhToSign_map, hMap1, hMap2]
  have hSupLen : ∀ rS ∈ support (fgRootPatch b.q_total rk pos rootL), rS.2.length ≤ rootL.length + 1 := by
    intro rS hrS
    unfold fgRootPatch at hrS
    simp only [MonadAttach.mem_support_bind] at hrS
    rcases hrS with ⟨o, _, hrS⟩
    cases o with
    | none =>
      simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hrS
      rcases hrS with ⟨_, _, _, _, rfl⟩; simp
    | some _ =>
      simp only [support_pure, Set.mem_singleton_iff] at hrS
      subst hrS; exact Nat.le_succ _
  refine bind_congr_of_map_eq_inj hMapSign
    (fun _ _ _ _ h => prod_map_inj Function.injective_id (list_map_inj rootEntryToVal_inj) h)
    (fun rA hrA rS hrS hEq => by
      simp only [Prod.map, id_eq, Prod.mk.injEq] at hEq
      exact hK rA rS hEq.1 hEq.2 (hSup1 rA (mem_support_liftGdhToSign hrA))
        (hSupLen rS (mem_support_liftGdhToSign hrS)))

private theorem shadow_bump_on_base {S : Setup} {b : QueryBudget} {c : Fin 4 → ℕ}
    {sim sim' : (embedTy fgSimTy).denote} {aux aux' : fgAuthShadowAuxTy.denote}
    (t : AuthQuery S) (hon : authSimPred S 0 t)
    (hroom : ∀ j, authSimPred S j t → c j + 1 ≤ authSimBounds b j)
    (hInv : FgSimShadowInv S b c sim aux)
    (hBase' : AuthBaseAtomOnlineBounded (c 0 + 1) sim'.1)
    (hPows : sim'.2.2.2.2.2.2.length ≤ c 0 + 1)
    (hResp : sim'.2.2.2.2.2.1.length ≤ c 0 + 1)
    (hLog : sim'.2.2.2.2.1 = sim.2.2.2.2.1)
    (hRaw : sim'.2.2.2.1 = sim.2.2.2.1)
    (hRawAvl : auxRawAvl aux' = auxRawAvl aux)
    (hFg : FgTableShadow S b (c 0 + 1) (c 1) sim'.2.1 (auxFgRoAvl aux') (auxFgSess aux') (auxFgCtr aux'))
    (hRt : RootTableShadow S b (c 0 + 1) (c 2) sim'.2.2.1 (auxFgRootRoAvl aux') (auxFgRootSess aux') (auxFgRootCtr aux')) :
    FgSimShadowInv S b (bumpPred (authSimPred S) c t) sim' aux' := by
  have h0 : bumpPred (authSimPred S) c t 0 = c 0 + 1 := by simp [bumpPred, hon]
  have h1 : bumpPred (authSimPred S) c t 1 = c 1 := by
    have hp := authSimPred_partition t
    simp only [hon, ↓reduceIte] at hp
    have hnot : ¬ authSimPred S 1 t := by intro h; simp only [h, ↓reduceIte] at hp; split_ifs at hp <;> omega
    simp [bumpPred, hnot]
  have h2 : bumpPred (authSimPred S) c t 2 = c 2 := by
    have hp := authSimPred_partition t
    simp only [hon, ↓reduceIte] at hp
    have hnot : ¬ authSimPred S 2 t := by intro h; simp only [h, ↓reduceIte] at hp; split_ifs at hp <;> omega
    simp [bumpPred, hnot]
  refine
    { counter_inv := hInv.counter_inv.bump t hroom
      base_online := by rw [h0]; exact hBase'
      pows_len    := by rw [h0]; exact hPows
      resp_len    := by rw [h0]; exact hResp
      log_len     := by rw [h1, hLog]; exact hInv.log_len
      fg_shadow   := by rw [h0, h1]; exact hFg
      root_shadow := by rw [h0, h2]; exact hRt
      raw_rel     := by rw [hRaw, hRawAvl]; exact hInv.raw_rel
      raw_len     := by rw [h1, hRaw]; exact hInv.raw_len }

private theorem fgTableShadow_mono_on {S : Setup} {b : QueryBudget} {nOn nRo : ℕ}
    {fgL : (embedTy (.list fgPatchEntryTy)).denote}
    {fgRoAvl : _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.fgRoAvlTy.denote}
    {fgSess : (embedTy (.list seqFgEntryTy)).denote} {fgCtr : ℕ}
    (h : FgTableShadow S b nOn nRo fgL fgRoAvl fgSess fgCtr) :
    FgTableShadow S b (nOn + 1) nRo fgL fgRoAvl fgSess fgCtr := by
  obtain ⟨fgTagged, hRel, h1, h2, h3, h4⟩ := h
  exact ⟨fgTagged, hRel.mono_cap (by omega), by omega, h2, by omega, h4⟩

private theorem rootTableShadow_mono_on {S : Setup} {b : QueryBudget} {nOn nRoot : ℕ}
    {rootL : (embedTy (.list rootEntryTy)).denote}
    {rootRoAvl : _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.fgRootRoAvlTy.denote}
    {rootSess : (embedTy (.list seqRootEntryTy)).denote} {rootCtr : ℕ}
    (h : RootTableShadow S b nOn nRoot rootL rootRoAvl rootSess rootCtr) :
    RootTableShadow S b (nOn + 1) nRoot rootL rootRoAvl rootSess rootCtr := by
  obtain ⟨rtTagged, hRel, h1, h2, h3, h4⟩ := h
  exact ⟨rtTagged, hRel.mono_cap (by omega), by omega, h2, by omega, h4⟩

private theorem agrow_mk {S : Setup} {st st' : FgAuthSimState S}
    (h1 : st'.base.principals.length ≤ st.base.principals.length + 1 := by exact Nat.le_succ _)
    (h2 : st'.base.spkBundles.length ≤ st.base.spkBundles.length + 1 := by exact Nat.le_succ _)
    (h3 : st'.base.opkEntries.length ≤ st.base.opkEntries.length + 1 := by exact Nat.le_succ _)
    (h4 : st'.base.sessions.length ≤ st.base.sessions.length + 1 := by exact Nat.le_succ _)
    (h5 : st'.base.usedSendSessions.length ≤ st.base.usedSendSessions.length + 1 := by exact Nat.le_succ _)
    (h6 : st'.base.usedRecvOPK.length ≤ st.base.usedRecvOPK.length + 1 := by exact Nat.le_succ _)
    (h7 : st'.base.usedRecvNoOPK.length ≤ st.base.usedRecvNoOPK.length + 1 := by exact Nat.le_succ _)
    (h8 : st'.base.seenKyberBaseKeys.length ≤ st.base.seenKyberBaseKeys.length + 1 := by exact Nat.le_succ _)
    (h9 : st'.base.roCache.length ≤ st.base.roCache.length + 1 := by exact Nat.le_succ _)
    (h10 : st'.base.rootRoCache.length ≤ st.base.rootRoCache.length + 1 := by exact Nat.le_succ _)
    (h11 : st'.base.advKeys.length ≤ st.base.advKeys.length + 1 := by exact Nat.le_succ _)
    (h12 : st'.rawRoCache.length ≤ st.rawRoCache.length + 1 := by exact Nat.le_succ _)
    (h13 : st'.advKeyPows.length ≤ st.advKeyPows.length + 1 := by exact Nat.le_succ _) :
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.AGrow st st' :=
  ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

private theorem agInv2_upd_sim {S : Setup} {K k : ℕ} {st : FgAuthM5RecvSimState S}
    (h : AgInv2 K (k + 1) ⟨st.sim, st.sigBudget⟩)
    (sim' : FgAuthSimState S)
    (hGrow : _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.AGrow st.sim sim')
    (hResp : sim'.respRecs.length ≤ st.sim.respRecs.length + 1) :
    AgInv2 K k ⟨sim', st.sigBudget⟩ :=
  ⟨AgInv.of_grow K k st.sim sim' h.1 hGrow, by have := h.2.1; dsimp only at *; omega, h.2.2.1,
    by have := h.2.2.2; dsimp only at *; omega⟩

private theorem RecvSimInv.fgShadow_embed {S : Setup} {b : QueryBudget} {U V : Bytes}
    {uIdx bIdx : ℕ} {c : Fin 4 → ℕ} {stAtom : a1g2RecvShadowStTy.denote}
    {stSh : FgAuthM5RecvSimState S} (hInv : RecvSimInv S b U V uIdx bIdx c stAtom stSh) :
    FgTableShadow S b (c 0) (c 1)
      (embedVal (.list fgPatchEntryTy) (stSh.sim.fgL.map fgPatchEntryToVal))
      (auxFgRoAvl stAtom.1.2)
      (embedVal (.list seqFgEntryTy) (projVal (.list seqFgEntryTy) (auxFgSess stAtom.1.2)))
      (auxFgCtr stAtom.1.2) := by
  have hEqL : embedVal (.list fgPatchEntryTy) (stSh.sim.fgL.map fgPatchEntryToVal) =
      stAtom.1.1.1.2.2.1 := by
    have := congrArg (fun x => x.2.1) hInv.sim_eq
    change projVal (.list fgPatchEntryTy) stAtom.1.1.1.2.2.1 = stSh.sim.fgL.map fgPatchEntryToVal at this
    rw [← this, embedVal_projVal]
  rw [hEqL, embedVal_projVal]; exact hInv.shadow_inv.fg_shadow

private theorem RecvSimInv.rootShadow_embed {S : Setup} {b : QueryBudget} {U V : Bytes}
    {uIdx bIdx : ℕ} {c : Fin 4 → ℕ} {stAtom : a1g2RecvShadowStTy.denote}
    {stSh : FgAuthM5RecvSimState S} (hInv : RecvSimInv S b U V uIdx bIdx c stAtom stSh) :
    RootTableShadow S b (c 0) (c 2)
      (embedVal (.list rootEntryTy) (stSh.sim.fgRootL.map rootEntryToVal))
      (auxFgRootRoAvl stAtom.1.2)
      (embedVal (.list seqRootEntryTy) (projVal (.list seqRootEntryTy) (auxFgRootSess stAtom.1.2)))
      (auxFgRootCtr stAtom.1.2) := by
  have hEqL : embedVal (.list rootEntryTy) (stSh.sim.fgRootL.map rootEntryToVal) =
      stAtom.1.1.1.2.2.2.1 := by
    have := congrArg (fun x => x.2.2.1) hInv.sim_eq
    change projVal (.list rootEntryTy) stAtom.1.1.1.2.2.2.1 = stSh.sim.fgRootL.map rootEntryToVal at this
    rw [← this, embedVal_projVal]
  rw [hEqL, embedVal_projVal]; exact hInv.shadow_inv.root_shadow

private theorem RecvSimInv.fgShadow_mono {S : Setup} {b : QueryBudget} {U V : Bytes}
    {uIdx bIdx : ℕ} {c : Fin 4 → ℕ} {stAtom : a1g2RecvShadowStTy.denote}
    {stSh : FgAuthM5RecvSimState S} (hInv : RecvSimInv S b U V uIdx bIdx c stAtom stSh) :
    FgTableShadow S b (c 0 + 1) (c 1)
      (embedVal (.list fgPatchEntryTy) (stSh.sim.fgL.map fgPatchEntryToVal))
      (auxFgRoAvl stAtom.1.2) (auxFgSess stAtom.1.2) (auxFgCtr stAtom.1.2) := by
  have h := fgTableShadow_mono_on hInv.fgShadow_embed
  rwa [embedVal_projVal] at h

private theorem RecvSimInv.rootShadow_mono {S : Setup} {b : QueryBudget} {U V : Bytes}
    {uIdx bIdx : ℕ} {c : Fin 4 → ℕ} {stAtom : a1g2RecvShadowStTy.denote}
    {stSh : FgAuthM5RecvSimState S} (hInv : RecvSimInv S b U V uIdx bIdx c stAtom stSh) :
    RootTableShadow S b (c 0 + 1) (c 2)
      (embedVal (.list rootEntryTy) (stSh.sim.fgRootL.map rootEntryToVal))
      (auxFgRootRoAvl stAtom.1.2) (auxFgRootSess stAtom.1.2) (auxFgRootCtr stAtom.1.2) := by
  have h := rootTableShadow_mono_on hInv.rootShadow_embed
  rwa [embedVal_projVal] at h

private theorem RecvSimInv.base_online_succ {S : Setup} {b : QueryBudget} {U V : Bytes}
    {uIdx bIdx : ℕ} {c : Fin 4 → ℕ} {stAtom : a1g2RecvShadowStTy.denote}
    {stSh : FgAuthM5RecvSimState S} (hInv : RecvSimInv S b U V uIdx bIdx c stAtom stSh) :
    AuthBaseAtomOnlineBounded (c 0 + 1)
      (embedVal authStateTy (authStateToVal stSh.sim.base)) := by
  have h1 : embedVal authStateTy (authStateToVal stSh.sim.base) = stAtom.1.1.1.2.1 := by
    have := congrArg Prod.fst hInv.sim_eq
    change projVal authStateTy stAtom.1.1.1.2.1 = authStateToVal stSh.sim.base at this
    rw [← this, embedVal_projVal]
  rw [h1]; exact hInv.shadow_inv.base_online.mono (Nat.le_succ (c 0))

private theorem recvSimInv_online_upd {S : Setup} {b : QueryBudget} {U V : Bytes}
    {uIdx bIdx : ℕ} {c : Fin 4 → ℕ} {stAtom stAtom' : a1g2RecvShadowStTy.denote}
    {stSh stSh' : FgAuthM5RecvSimState S} (t : AuthQuery S) (hon : authSimPred S 0 t)
    (hroom : ∀ j, authSimPred S j t → c j + 1 ≤ authSimBounds b j)
    (hInv : RecvSimInv S b U V uIdx bIdx c stAtom stSh)
    (hPa : stAtom'.1.1.1.1 = stAtom.1.1.1.1)
    (hSim : stAtom'.1.1.1.2 = embedVal fgSimTy (fgSimToVal stSh'.sim))
    (hSigB : stAtom'.1.1.2 = stAtom.1.1.2)
    (hSigBSh : stSh'.sigBudget = stSh.sigBudget)
    (hEx : projVal m5RecvExtraTy stAtom'.2 =
      (stSh'.idealSessions.map idealAuthSessionToVal, stSh'.sendRecs))
    (hRaw : stSh'.sim.rawRoCache = stSh.sim.rawRoCache)
    (hLog : stSh'.sim.advRoLog = stSh.sim.advRoLog)
    (hPows : stSh'.sim.advKeyPows = stSh.sim.advKeyPows)
    (hBaseAtom' : AuthBaseAtomOnlineBounded (c 0 + 1)
      (embedVal authStateTy (authStateToVal stSh'.sim.base)))
    (hRespLen' : stSh'.sim.respRecs.length ≤ stSh.sim.respRecs.length + 1)
    (hGrow : _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.AGrow stSh.sim stSh'.sim)
    (hRawAvl : auxRawAvl stAtom'.1.2 = auxRawAvl stAtom.1.2)
    (hFgSh' : FgTableShadow S b (c 0 + 1) (c 1)
      (embedVal (.list fgPatchEntryTy) (stSh'.sim.fgL.map fgPatchEntryToVal))
      (auxFgRoAvl stAtom'.1.2) (auxFgSess stAtom'.1.2) (auxFgCtr stAtom'.1.2))
    (hRtSh' : RootTableShadow S b (c 0 + 1) (c 2)
      (embedVal (.list rootEntryTy) (stSh'.sim.fgRootL.map rootEntryToVal))
      (auxFgRootRoAvl stAtom'.1.2) (auxFgRootSess stAtom'.1.2) (auxFgRootCtr stAtom'.1.2))
    (hIdealLen' : stSh'.idealSessions.length ≤ c 0 + 1)
    (hSendRecsLen' : stSh'.sendRecs.length ≤ c 0 + 1) :
    RecvSimInv S b U V uIdx bIdx (bumpPred (authSimPred S) c t) stAtom' stSh' := by
  have h3 : c 3 + 1 ≤ b.q_total := hroom 3 trivial
  have hBump3 : bumpPred (authSimPred S) c t 3 = c 3 + 1 := by simp [bumpPred, authSimPred]
  have hBump0 : bumpPred (authSimPred S) c t 0 = c 0 + 1 := by simp [bumpPred, hon]
  have hSub : b.q_total - c 3 = (b.q_total - (c 3 + 1)) + 1 := by omega
  have hSimEq : embedVal fgSimTy (fgSimToVal stSh.sim) = stAtom.1.1.1.2 := by
    rw [← hInv.sim_eq, embedVal_projVal]
  have hRespAtomLen' : (embedVal fgSimTy (fgSimToVal stSh'.sim)).2.2.2.2.2.1.length ≤ c 0 + 1 := by
    have h1 : (embedVal fgSimTy (fgSimToVal stSh'.sim)).2.2.2.2.2.1.length = stSh'.sim.respRecs.length := by
      simp [embedVal, fgSimToVal]
    have h2 := hInv.resp_len; omega
  have hPowsEq : (embedVal fgSimTy (fgSimToVal stSh'.sim)).2.2.2.2.2.2 = stAtom.1.1.1.2.2.2.2.2.2.2 := by
    rw [← hSimEq]
    change embedVal (.list (.prod (B 32) (B 32))) stSh'.sim.advKeyPows =
      embedVal (.list (.prod (B 32) (B 32))) stSh.sim.advKeyPows
    rw [hPows]
  have hLogEq : (embedVal fgSimTy (fgSimToVal stSh'.sim)).2.2.2.2.1 = stAtom.1.1.1.2.2.2.2.2.1 := by
    rw [← hSimEq]
    change embedVal (.list (B 192)) stSh'.sim.advRoLog = embedVal (.list (B 192)) stSh.sim.advRoLog
    rw [hLog]
  have hRawEq : (embedVal fgSimTy (fgSimToVal stSh'.sim)).2.2.2.1 = stAtom.1.1.1.2.2.2.2.1 := by
    rw [← hSimEq]
    change embedVal (.list (.prod (B 192) drKeyTy)) (stSh'.sim.rawRoCache.map (Prod.map id drKeyToVal)) =
      embedVal (.list (.prod (B 192) drKeyTy)) (stSh.sim.rawRoCache.map (Prod.map id drKeyToVal))
    rw [hRaw]
  refine
    { pa_eq := by rw [hPa]; exact hInv.pa_eq
      sim_eq := by rw [hSim]; exact projVal_embedVal fgSimTy _
      sigB_eq := by rw [hSigB, hInv.sigB_eq, ← hSigBSh]; rfl
      extra_eq := hEx
      shadow_inv := ?_
      ag_inv := by
        rw [hBump3]
        have hAg := agInv2_upd_sim (hSub ▸ hInv.ag_inv) stSh'.sim hGrow hRespLen'
        rwa [hSigBSh]
      ideal_len := by rw [hBump0]; exact hIdealLen'
      sendRecs_len := by rw [hBump0]; exact hSendRecsLen' }
  rw [hSim]
  exact shadow_bump_on_base t hon hroom hInv.shadow_inv hBaseAtom'
    (by rw [hPowsEq]; exact Nat.le_succ_of_le hInv.shadow_inv.pows_len)
    hRespAtomLen' hLogEq hRawEq hRawAvl hFgSh' hRtSh'

/-! ## `send` arm simulation (`sendOPK` and `sendNoOPK`) -/

set_option maxHeartbeats 1200000 in
private theorem recvHandle_send_leg_sim {S : Setup} {b : QueryBudget} {U V : Bytes}
    {uIdx bIdx : ℕ} {c : Fin 4 → ℕ} {stAtom : a1g2RecvShadowStTy.denote}
    {stSh : FgAuthM5RecvSimState S} (opk : Bool) (t : AuthQuery S) (sid : SessionId S)
    (u : Fin S.N_id) (iVal : ℕ) (bu : PreKeyBundleInput) (m0 m1 : Bytes)
    (hon : authSimPred S 0 t)
    (hSid : (if opk then (Sum.inl (u.val, iVal) : _root_.SignalPqxdh.LegacyCosted.sidT.denote)
             else Sum.inr (Sum.inl (u.val, iVal))) = sessionIdToVal sid)
    (hroom : ∀ j, authSimPred S j t → c j + 1 ≤ authSimBounds b j)
    (hInv : RecvSimInv S b U V uIdx bIdx c stAtom stSh)
    {β : Type}
    (kA : authRespAtomicTy.denote × a1g2RecvShadowStTy.denote → OracleComp GdhSignSimSpec β)
    (kS : AuthResponse × FgAuthM5RecvSimState S → OracleComp GdhSignSimSpec β)
    (hK : ∀ pA pS, (authCodec S).rdec t pA.1 = pS.1 →
      RecvSimInv S b U V uIdx bIdx (bumpPred (authSimPred S) c t) pA.2 pS.2 →
      kA pA = kS pS) :
    let F := AuthKindFuels.ofBudget S b
    let wrapA (r : (Ty.prod authRespTy (.prod fgSimTy (.prod sessAuxLegTy m5RecvExtraTy))).denote) :
        authRespAtomicTy.denote × a1g2RecvShadowStTy.denote :=
      let rv := embedVal (.prod authRespTy (.prod fgSimTy (.prod sessAuxLegTy m5RecvExtraTy))) r
      (rv.1, (((stAtom.1.1.1.1, rv.2.1), stAtom.1.1.2),
        (rv.2.2.1.1, rv.2.2.1.2.1, auxFgRoAvl stAtom.1.2,
         rv.2.2.1.2.2.1, rv.2.2.1.2.2.2, auxFgRootRoAvl stAtom.1.2, auxRawAvl stAtom.1.2)), rv.2.2.2)
    liftGdhToSign ((fgM5RecvSendShadowLegC S F opk).eval
      (.cons (fgSimToVal stSh.sim,
        ((projVal (.list seqFgEntryTy) (auxFgSess stAtom.1.2),
          (auxFgCtr stAtom.1.2,
            (projVal (.list seqRootEntryTy) (auxFgRootSess stAtom.1.2), auxFgRootCtr stAtom.1.2))),
          ((stSh.idealSessions.map idealAuthSessionToVal, stSh.sendRecs),
            (u.val, (iVal, (preKeyBundleToVal bu, (m0, m1))))))) .nil)) >>= (fun r => kA (wrapA r)) =
      (if (if opk then bu.opkB?.isNone else bu.opkB?.isSome) then pure (.noneResp, stSh)
       else liftGdhToSign (fgAuthM5RecvSendGdh S b.q_total sid u bu m0 m1 stSh)) >>= kS := by
  intro F wrapA
  have hOnBnd := hInv.shadow_inv.counter_inv.online_step_bounds hon hroom
  have hWrapFst : ∀ r, (wrapA r).1 = embedVal authRespTy r.1 := fun _ => rfl
  have hWrapEx : ∀ r, projVal m5RecvExtraTy (wrapA r).2.2 = r.2.2.2 := fun r => by
    dsimp only [wrapA]; exact projVal_embedVal m5RecvExtraTy r.2.2.2
  have hRetNone :
      kA (wrapA (authRespToVal .noneResp,
        (fgSimToVal stSh.sim,
          ((projVal (.list seqFgEntryTy) (auxFgSess stAtom.1.2),
            (auxFgCtr stAtom.1.2,
              (projVal (.list seqRootEntryTy) (auxFgRootSess stAtom.1.2), auxFgRootCtr stAtom.1.2))),
           (stSh.idealSessions.map idealAuthSessionToVal, stSh.sendRecs))))) =
      kS (.noneResp, stSh) := by
    refine hK _ _ (rdec_embed_authResp S t .noneResp) ?_
    have hEqAtom : (wrapA (authRespToVal .noneResp,
        (fgSimToVal stSh.sim,
          ((projVal (.list seqFgEntryTy) (auxFgSess stAtom.1.2),
            (auxFgCtr stAtom.1.2,
              (projVal (.list seqRootEntryTy) (auxFgRootSess stAtom.1.2), auxFgRootCtr stAtom.1.2))),
           (stSh.idealSessions.map idealAuthSessionToVal, stSh.sendRecs))))).2 = stAtom := by
      rcases stAtom with ⟨⟨⟨⟨pa, sim⟩, sigB⟩, ⟨fgS, fgC, fgAvl, rtS, rtC, rtAvl, rawAvl⟩⟩, ex⟩
      have h1 : embedVal fgSimTy (fgSimToVal stSh.sim) = sim := by rw [← hInv.sim_eq, embedVal_projVal]
      have h2 : embedVal m5RecvExtraTy (stSh.idealSessions.map idealAuthSessionToVal, stSh.sendRecs) = ex := by
        rw [← hInv.extra_eq, embedVal_projVal]
      have h3 : embedVal (.list seqFgEntryTy) (projVal (.list seqFgEntryTy) fgS) = fgS :=
        embedVal_projVal _ fgS
      have h4 : embedVal (.list seqRootEntryTy) (projVal (.list seqRootEntryTy) rtS) = rtS :=
        embedVal_projVal _ rtS
      change ((((pa, embedVal fgSimTy (fgSimToVal stSh.sim)), sigB),
        (embedVal (.list seqFgEntryTy) (projVal (.list seqFgEntryTy) fgS), fgC, fgAvl,
          embedVal (.list seqRootEntryTy) (projVal (.list seqRootEntryTy) rtS), rtC, rtAvl, rawAvl)),
        embedVal m5RecvExtraTy (stSh.idealSessions.map idealAuthSessionToVal, stSh.sendRecs)) = _
      rw [h1, h2, h3, h4]
    rw [hEqAtom]
    exact hInv.bump_unchanged t hroom
  have hC0 : c 0 + 1 ≤ F.K_on := by simpa [F, AuthKindFuels.ofBudget, authSimBounds] using hroom 0 hon
  have hBaseOn := hInv.base_online_val
  have hPrinLen : stSh.sim.base.principals.length ≤ F.K_on := by
    have := hBaseOn.principals_le; simp only [authStateToVal, List.length_map] at this; omega
  have hSpkLen : stSh.sim.base.spkBundles.length ≤ F.K_on := by
    have := hBaseOn.spkBundles_le; simp only [authStateToVal, List.length_map] at this; omega
  have hOpkLen : stSh.sim.base.opkEntries.length ≤ F.K_on := by
    have := hBaseOn.opkEntries_le; simp only [authStateToVal, List.length_map] at this; omega
  have hUsedSLen : stSh.sim.base.usedSendSessions.length ≤ F.K_on := by
    have := hBaseOn.usedSendSessions_le; simp only [authStateToVal, List.length_map] at this; omega
  have hPowsLen : stSh.sim.advKeyPows.length ≤ F.K_on := by have := hInv.pows_len; omega
  have hSidEval : ∀ {Γu Γi Δ' : List (Ty pqSig)} (uV : Var Γu .nat) (iV : Var Γi .nat)
      [Ext Γu Δ'] [Ext Γi Δ'] (ρ' : Env Δ'),
      (v uV).eval ρ' = u.val → (v iV).eval ρ' = iVal →
      ((if opk then (.inl (.pair (v uV) (v iV)) : Expr pqxdhOps Δ' _root_.SignalPqxdh.LegacyCosted.sidT)
        else .inr (.inl (.pair (v uV) (v iV)))).eval ρ') = sessionIdToVal sid := by
    intro Γu Γi Δ' uV iV _ _ ρ' hu hi
    cases opk <;> simp only [↓reduceIte, Bool.false_eq_true, Expr.eval, hu, hi] at hSid ⊢ <;> exact hSid
  have hGuardEval : ∀ {Γx Δ' : List (Ty pqSig)}
      (xV : Var Γx _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sendQTy)
      [Ext Γx Δ'] (ρ' : Env Δ'),
      (v xV).eval ρ' = (u.val, (iVal, (preKeyBundleToVal bu, (m0, m1)))) →
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sendGuardE opk (v xV)).eval ρ' =
        (if opk then bu.opkB?.isNone else bu.opkB?.isSome) := by
    intro Γx Δ' xV _ ρ' hx
    cases opk <;> cases hB : bu.opkB? <;>
      simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sendGuardE, Expr.boolNot,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.isSomeE, Expr.eval, buOpkB, hx,
        preKeyBundleToVal, _root_.SignalPqxdh.LegacyCosted.bundleV, hB,
        Option.isNone, Option.isSome, ↓reduceIte, Bool.false_eq_true, Bool.not_false, Bool.not_true]
  simp only [fgM5RecvSendShadowLegC, fgM5RecvSendShadowC, letV, Comp.eval_letC]
  rw [comp_eval_iteC_of_eq (v := if opk then bu.opkB?.isNone else bu.opkB?.isSome) _ _ _ _ (hGuardEval _ _ rfl)]
  by_cases hG : (if opk then bu.opkB?.isNone else bu.opkB?.isSome) = true
  · simp only [hG, ↓reduceIte, Comp.eval, Expr.eval, Env.get_vz, Env.get_vs, liftGdhToSign_pure, pure_bind]
    exact hRetNone
  simp only [hG, Bool.false_eq_true, ↓reduceIte]
  rw [hSidEval _ _ _ rfl rfl]
  unfold fgAuthM5RecvSendGdh
  dsimp only
  rw [show ∀ (c : Expr pqxdhOps _ .bool) (t1 e1 : Comp pqxdhOps pqGapDhIface _ _) (ρ'),
      (Comp.iteC c t1 e1).eval ρ' = if c.eval ρ' = true then t1.eval ρ' else e1.eval ρ'
    from fun _ _ _ _ => rfl]
  simp only [Expr.eval, eval_natEq, Expr.eval_bytesLen, v, Ext.step_wk, Ext.refl_wk,
    Env.get_vz, Env.get_vs]
  by_cases hLen : (m0.length != m1.length) = true
  · have hEqF : (!(m0.length == m1.length)) = true := by simpa [bne] using hLen
    simp only [hLen, hEqF, ↓reduceIte, Comp.eval, Expr.eval, Env.get_vz, Env.get_vs,
      liftGdhToSign_pure, pure_bind]
    exact hRetNone
  · have hEqT : (!(m0.length == m1.length)) = false := by
      have := Bool.eq_false_iff.mpr hLen; simpa [bne] using this
    simp only [hLen, hEqT, Bool.false_eq_true, ↓reduceIte]
    rw [show ∀ (c : Expr pqxdhOps _ .bool) (t1 e1 : Comp pqxdhOps pqGapDhIface _ _) (ρ'),
        (Comp.iteC c t1 e1).eval ρ' = if c.eval ρ' = true then t1.eval ρ' else e1.eval ρ'
      from fun _ _ _ _ => rfl]
    have hUsedTake : (stSh.sim.base.usedSendSessions.map sessionIdToVal).take F.K_on =
        stSh.sim.base.usedSendSessions.map sessionIdToVal :=
      List.take_of_length_le (by simpa using hUsedSLen)
    simp only [eAny, Expr.anyBounded, Expr.eval, stUsedS, fsBase, fgSimToVal, authStateToVal,
      Env.get_vz, Env.get_vs, hUsedTake]
    erw [sidAny_eval S stSh.sim.base.usedSendSessions sid]
    by_cases hUsed : stSh.sim.base.usedSendSessions.contains sid = true
    · simp only [hUsed, ↓reduceIte, Comp.eval, aNone, Expr.eval, Env.get_vz, Env.get_vs,
        liftGdhToSign_pure, pure_bind]
      exact hRetNone
    · simp only [hUsed, Bool.false_eq_true, ↓reduceIte]
      have hPrinTake : (stSh.sim.base.principals.map (Prod.map id principalEntryToVal)).take F.K_on =
          stSh.sim.base.principals.map (Prod.map id principalEntryToVal) :=
        List.take_of_length_le (by simpa using hPrinLen)
      have hFindU : (stSh.sim.base.principals.map (Prod.map id principalEntryToVal)).find?
          (fun e => e.1 == u.val) =
          (stSh.sim.base.principals.find? (fun (idx, _) => idx == u.val)).map
            (Prod.map id principalEntryToVal) := by
        rw [List.find?_map]; congr 1
      simp only [caseOptV, eFind, Expr.findBounded, Comp.caseOptC, Comp.eval, Expr.eval,
        eval_natEq, Env.get_vz, Env.get_vs, stPrin,
        hPrinTake, hFindU]
      cases hU : stSh.sim.base.principals.find? (fun (idx, _) => idx == u.val) with
      | none =>
        simp only [Option.map_none, liftGdhToSign_pure, pure_bind]
        exact hRetNone
      | some pu =>
        rcases pu with ⟨uKey, uEntry⟩
        simp only [Option.map_some, Comp.eval, bindV, Comp.eval_liftChal]
        rw [findHonestC_kon_eval S b _ _ _ stSh.sim.base rfl hPrinLen]
        simp only [buIkB, Expr.eval, Env.get_vz, Env.get_vs, embedPrim_map_gdh,
          bind_map_left, liftGdhToSign_bind, bind_assoc]
        refine bind_congr fun peerPrincipal? => ?_
        let isFreshPeer : Bool := match peerPrincipal? with
          | some (_, pEntry) => !pEntry.corrupted | none => false
        simp only [Comp.eval_letC]
        have hFreshVal : ∀ {Γ' : List (Ty pqSig)} (ρ' : Env Γ'),
            (eCaseOpt (Expr.var (.vz : Var (.opt (.prod .nat _root_.SignalPqxdh.Security.ReductionDsl.principalEntryTy) :: Γ') _))
              (Expr.litBool false)
              (fun p => (peCorrupted (Expr.var p).snd).boolNot)).eval
              (.cons (Option.map (Prod.map id principalEntryToVal) peerPrincipal?) ρ') =
            isFreshPeer := by
          intro _ _; rcases peerPrincipal? with _ | ⟨_, pE⟩ <;> rfl
        rw [hFreshVal]
        rw [comp_eval_iteC_of_eq (v := !isFreshPeer && (m0 != m1)) _ _ _ _
          (by simp [Expr.eval, Expr.eval_bytesBeq, bne])]
        refine lift_ite_bind_congr_bool
          (by cases peerPrincipal? <;> rfl)
          (fun _ => by
            simp only [Comp.eval, Expr.eval, liftGdhToSign_pure, pure_bind]; exact hRetNone)
          (fun _ => ?_)
        · simp only [comp_eval_bind_eq, Comp.eval_liftChal]
          rw [koskBundleOkPowsC_kon_eval S b _ _ _ _ stSh.sim.base stSh.sim.advKeyPows bu
            rfl rfl rfl hPrinLen hSpkLen hOpkLen hPowsLen]
          simp only [liftGdhToSign_bind, bind_assoc]
          refine bind_congr fun koskOk => ?_
          rw [comp_eval_iteC_of_eq (v := !koskOk) _ _ _ _ rfl]
          by_cases hKosk : (!koskOk) = true
          · simp only [hKosk, ↓reduceIte, Comp.eval, Expr.eval, liftGdhToSign_pure, pure_bind]
            exact hRetNone
          · simp only [hKosk, Bool.false_eq_true, ↓reduceIte, comp_eval_bind_eq,
              Comp.eval_liftChal, eval_sampleBytes32C_gdh, liftGdhToSign_bind, bind_assoc]
            refine bind_congr fun ekASk => bind_congr fun kemCoins =>
              bind_congr fun ephASk => bind_congr fun spqrCoins => ?_
            rw [resolveSigPkC_kon_eval S b _ _ _ stSh.sim.base rfl hPrinLen]
            refine bind_congr fun sigPkB => ?_
            simp only [eval_queryPrimC, encEC_eval, encKEM_eval,
              Expr.eval, Env.get_vz, Env.get_vs]
            refine bind_congr fun v1 => bind_congr fun v2 => ?_
            rw [comp_eval_iteC_of_eq (v := !(v1 && v2)) _ _ _ _
              (by cases v1 <;> cases v2 <;> rfl)]
            by_cases hV : (!(v1 && v2)) = true
            · simp only [hV, ↓reduceIte, Comp.eval, Expr.eval, liftGdhToSign_pure, pure_bind]
              exact hRetNone
            · simp only [hV, Bool.false_eq_true, ↓reduceIte, comp_eval_bind_eq,
                eval_queryPrimC, Expr.eval, Env.get_vz, Env.get_vs,
                liftGdhToSign_bind, bind_assoc]
              refine bind_congr fun enc? => ?_
              rw [comp_eval_caseOpt_eq]
              simp only [Expr.eval, Env.get_vz]
              cases enc? with
              | none =>
                simp only [Comp.eval, Expr.eval, liftGdhToSign_pure, pure_bind]; exact hRetNone
              | some sc =>
                rcases sc with ⟨ss, kemCt⟩
                simp only [comp_eval_bind_eq, eval_queryPrimC, Expr.eval,
                  Env.get_vz, Env.get_vs, liftGdhToSign_bind, bind_assoc]
                refine bind_congr fun ekAPk => bind_congr fun ephAPk => ?_
                rw [checkBundleProvExactGdhC_eval S b _ _ _ stSh.sim.base bu rfl rfl
                  hPrinLen hSpkLen hOpkLen]
                simp only [liftGdhToSign_map, bind_map_left]
                refine bind_congr fun prov => ?_
                rcases prov with ⟨spkHon, opkHon, pqspkHon⟩
                rw [checkBundleSpkHonIdealGdhC_eval S b _ _ _ stSh.sim.base bu rfl rfl
                  hPrinLen hSpkLen]
                refine bind_congr fun spkHonIdeal => ?_
                simp only [Comp.eval_letC]
                rw [comp_eval_iteC_of_eq
                  (v := isFreshPeer || (peerPrincipal?.isSome && spkHonIdeal && pqspkHon)) _ _ _ _
                  (by rcases peerPrincipal? with _ | ⟨_, ⟨_, _, _, _, corr⟩⟩
                      · rfl
                      · cases corr <;> cases spkHonIdeal <;> cases pqspkHon <;> rfl)]
                let msgPlain := if isFreshPeer then (if stSh.sim.base.secb then m1 else m0) else m0
                let se : AuthInitiatorEntry S := {
                  sid := sid, peerIkPk := bu.ikB, peerSpkPk := bu.spkB
                  peerOpkPk? := bu.opkB?.map Prod.snd, peerPqspkPk := bu.pqspkB
                  spkHonest := spkHon, opkHonest := false, pqspkHonest := pqspkHon
                  ekASk := ekASk, ephASk := ephASk, fresh := isFreshPeer
                  challenged := isFreshPeer && (m0 != m1) }
                let base' : AuthState S := { stSh.sim.base with
                  sessions := se :: stSh.sim.base.sessions
                  usedSendSessions := sid :: stSh.sim.base.usedSendSessions }
                have hBaseAtom' : AuthBaseAtomOnlineBounded (c 0 + 1)
                    (embedVal authStateTy (authStateToVal base')) := by
                  rw [AuthBaseAtomOnlineBounded.iff_embedVal]
                  exact
                    { principals_le := Nat.le_succ_of_le hBaseOn.principals_le
                      spkBundles_le := Nat.le_succ_of_le hBaseOn.spkBundles_le
                      opkEntries_le := Nat.le_succ_of_le hBaseOn.opkEntries_le
                      sessions_le := Nat.succ_le_succ hBaseOn.sessions_le
                      usedSendSessions_le := Nat.succ_le_succ hBaseOn.usedSendSessions_le
                      usedRecvOPK_le := Nat.le_succ_of_le hBaseOn.usedRecvOPK_le
                      usedRecvNoOPK_le := Nat.le_succ_of_le hBaseOn.usedRecvNoOPK_le
                      seenKyberBaseKeys_le := Nat.le_succ_of_le hBaseOn.seenKyberBaseKeys_le
                      sentOPKEvents_le := Nat.le_succ_of_le hBaseOn.sentOPKEvents_le
                      sentNoOPKEvents_le := Nat.le_succ_of_le hBaseOn.sentNoOPKEvents_le
                      recvdOPKEvents_le := Nat.le_succ_of_le hBaseOn.recvdOPKEvents_le
                      recvdNoOPKEvents_le := Nat.le_succ_of_le hBaseOn.recvdNoOPKEvents_le
                      advKeys_le := Nat.le_succ_of_le hBaseOn.advKeys_le }
                have hGrowBase : _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.AGrow
                    stSh.sim { stSh.sim with base := base' } :=
                  agrow_mk (h4 := by simp [base']) (h5 := by simp [base'])
                refine lift_ite_bind_congr_bool
                  (by rcases peerPrincipal? with _ | ⟨_, ⟨_, _, _, _, corr⟩⟩
                      · rfl
                      · cases corr <;> cases spkHonIdeal <;> cases pqspkHon <;> rfl)
                  (fun _ => ?_) (fun _ => ?_)
                · -- Ideal send branch
                  simp only [Comp.eval_letC, Comp.eval, eval_sampleDrKey96C_gdh,
                    eval_sampleBytes32C_gdh,
                    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.firstMsgADE_evalHs,
                    bind_map_left, liftGdhToSign_bind, bind_assoc]
                  refine bind_congr fun drKey => bind_congr fun rk1 => bind_congr fun ck1_0 =>
                    bind_congr fun mkSeed => bind_congr fun ck1_1 => ?_
                  simp only [eval_queryPrimC, Expr.eval, Env.get_vz, Env.get_vs]
                  refine bind_congr fun sp? => ?_
                  cases sp? with
                  | none =>
                    simp only [liftGdhToSign_pure, pure_bind]
                    exact hRetNone
                  | some sp =>
                    rcases sp with ⟨_pqrStA, spqrSalt?, pqRatchetMsg⟩
                    dsimp only
                    rw [eval_sampleMsgKeys80GdhC]
                    simp only [_root_.SignalPqxdh.LegacyCosted.PTag.dec,
                      bind_map_left, liftGdhToSign_bind, bind_assoc]
                    refine bind_congr fun mk => bind_congr fun aeadCt => ?_
                    simp only [liftGdhToSign_pure, pure_bind]
                    let ad := firstMsgAD uEntry.ikAPk bu.ikB ephAPk pqRatchetMsg
                    let hdr : HandshakeHdr := {
                      ikAPk := uEntry.ikAPk, ekAPk := ekAPk, spkId := bu.spkId
                      opkId? := bu.opkB?.map Prod.fst, pqspkId := bu.pqspkId, kemCt := kemCt }
                    let wm : PreKeyMsg := {
                      hdr := hdr, ephAPk := ephAPk, pqRatchetMsg := pqRatchetMsg, aeadCt := aeadCt }
                    let idealE : IdealAuthSession S := {
                      sid := sid, ikAPk := uEntry.ikAPk, peerIkPk := bu.ikB, peerSpkPk := bu.spkB
                      peerOpkPk? := bu.opkB?.map Prod.snd, ekAPk := ekAPk, peerPqspkPk := bu.pqspkB
                      kemCt := kemCt, ephAPk := ephAPk, spqrSalt? := spqrSalt?,
                      pqRatchetMsg := pqRatchetMsg, ad := ad, aeadCt := aeadCt, msgPlain := msgPlain,
                      drKey := drKey, rk1 := rk1, ck1_0 := ck1_0, mkSeed := mkSeed, ck1_1 := ck1_1,
                      deriveMessageKeys := mk }
                    let sim' : FgAuthSimState S := { stSh.sim with base := base' }
                    let stSh' : FgAuthM5RecvSimState S :=
                      { stSh with sim := sim', idealSessions := idealE :: stSh.idealSessions }
                    let respSh : AuthResponse :=
                      if peerPrincipal?.isSome then .sendFreshResp wm
                      else .sendUnfreshResp drKey rk1 ck1_1 wm
                    refine Eq.trans ?_ (show kS (respSh, stSh') = _ from by
                      rcases peerPrincipal? with _ | ⟨_, ⟨_, _, _, _, corr⟩⟩
                      · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
                          liftGdhToSign_pure, pure_bind]; rfl
                      · cases corr <;>
                          (simp only [Option.isSome_some, ↓reduceIte,
                            liftGdhToSign_pure, pure_bind]; rfl))
                    have hStateInv : ∀ (r1 : authRespTy.denote) (sVal : fgSimTy.denote)
                        (exVal : m5RecvExtraTy.denote),
                        sVal = fgSimToVal sim' →
                        exVal = (idealAuthSessionToVal idealE ::
                          stSh.idealSessions.map idealAuthSessionToVal, stSh.sendRecs) →
                        RecvSimInv S b U V uIdx bIdx (bumpPred (authSimPred S) c t)
                          (wrapA (r1, (sVal,
                            ((projVal (.list seqFgEntryTy) (auxFgSess stAtom.1.2),
                              (auxFgCtr stAtom.1.2,
                                (projVal (.list seqRootEntryTy) (auxFgRootSess stAtom.1.2),
                                  auxFgRootCtr stAtom.1.2))),
                             exVal)))).2 stSh' := by
                      intro r1 sVal exVal hS hE; subst hS hE
                      have hAuxEq : (wrapA (r1, (fgSimToVal sim',
                          ((projVal (.list seqFgEntryTy) (auxFgSess stAtom.1.2),
                            (auxFgCtr stAtom.1.2,
                              (projVal (.list seqRootEntryTy) (auxFgRootSess stAtom.1.2),
                                auxFgRootCtr stAtom.1.2))),
                           (idealAuthSessionToVal idealE ::
                             stSh.idealSessions.map idealAuthSessionToVal, stSh.sendRecs))))).2.1.2 =
                          stAtom.1.2 := by
                        rcases stAtom with ⟨⟨_, ⟨fgS, fgC, fgAvl, rtS, rtC, rtAvl, rawAvl⟩⟩, _⟩
                        change (embedVal (.list seqFgEntryTy) (projVal (.list seqFgEntryTy) fgS),
                          fgC, fgAvl,
                          embedVal (.list seqRootEntryTy) (projVal (.list seqRootEntryTy) rtS),
                          rtC, rtAvl, rawAvl) = _
                        rw [embedVal_projVal, embedVal_projVal]
                      exact recvSimInv_online_upd t hon hroom hInv rfl rfl rfl rfl
                        (by rw [hWrapEx]; rfl) rfl rfl rfl
                        hBaseAtom' (Nat.le_succ _) hGrowBase (by rw [hAuxEq])
                        (by rw [hAuxEq]; exact hInv.fgShadow_mono)
                        (by rw [hAuxEq]; exact hInv.rootShadow_mono)
                        (Nat.succ_le_succ hInv.ideal_len) (Nat.le_succ_of_le hInv.sendRecs_len)
                    refine hK _ (respSh, stSh') ?_
                      (hStateInv _ _ _
                        (by
                          rcases bu with ⟨_, _, _, _, _ | ⟨_, _⟩, _, _, _⟩ <;>
                            rcases peerPrincipal? with _ | ⟨_, ⟨_, _, _, _, corr⟩⟩ <;>
                            (try cases corr) <;> rfl)
                        (by rcases bu with ⟨_, _, _, _, _ | ⟨_, _⟩, _, _, _⟩ <;> rfl))
                    · rw [hWrapFst]
                      refine Eq.trans
                        (congrArg (fun x => (authCodec S).rdec t (embedVal authRespTy x)) ?_)
                        (rdec_embed_authResp S t respSh)
                      rcases bu with ⟨_, _, _, _, _ | ⟨_, _⟩, _, _, _⟩ <;>
                        cases peerPrincipal? <;> rfl
                · -- Non-ideal send branch
                  simp only [Comp.eval_letC, Comp.eval, Comp.eval_liftChal,
                    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.firstMsgADE_evalHs]
                  rw [lookupSpkSkC_kon_eval S b _ _ _ stSh.sim.base stSh.sim.advKeyPows _
                    rfl rfl hSpkLen hPowsLen]
                  simp only [liftGdhToSign_bind, bind_assoc]
                  refine bind_congr fun spkSk => ?_
                  rw [twoSideC_eval]
                  simp only [q4, Expr.litBytes, Expr.eval, Env.get_vz, Env.get_vs,
                    buSpkB, liftGdhToSign_map, bind_map_left]
                  refine bind_congr fun p1 => ?_
                  rw [twoSideC_eval]
                  simp only [Expr.eval, Env.get_vz, Env.get_vs, liftGdhToSign_map, bind_map_left]
                  refine bind_congr fun p2 => ?_
                  rw [twoSideC_eval]
                  simp only [Expr.eval, Env.get_vz, Env.get_vs, liftGdhToSign_map, bind_map_left]
                  refine bind_congr fun p3 => ?_
                  rw [twoSideOptC_eval]
                  simp only [liftGdhToSign_map, bind_map_left]
                  refine lift_bind_congr_eq
                    (by rcases bu with ⟨_, _, _, _, _ | ⟨_, _⟩, _, _, _⟩ <;> rfl) fun p4? => ?_
                  refine patchWithShadowC_couple_sign (S := S) (b := b) (nOn := c 0) (nRo := c 1)
                    _ _ _ _ _ (auxFgRoAvl stAtom.1.2) p1 p2 p3 p4? ss stSh.sim.fgL
                    rfl rfl hOnBnd.2.1
                    (by simpa [fsL, saFgSess, saFgCtr, fgSimToVal, Expr.eval, Env.get_vz, Env.get_vs]
                      using hInv.fgShadow_embed)
                    _ _ fun drA drS hDkEq hFgLEq hFgSh' hFgLen => ?_
                  simp only [eval_queryPrimC, Expr.eval, Env.get_vz, Env.get_vs]
                  refine bind_congr fun dhR => ?_
                  rw [mkSecretPosC_eval]
                  simp only [liftGdhToSign_map, bind_map_left]
                  refine bind_congr fun posR => ?_
                  refine rootPatchWithShadowC_couple_sign (S := S) (b := b) (nOn := c 0) (nRoot := c 2)
                    _ _ _ _ _ _ (auxFgRootRoAvl stAtom.1.2) drS.1.rootKey posR stSh.sim.fgRootL
                    (by simp [Expr.eval, hDkEq]) rfl rfl hOnBnd.2.2.1
                    (by simpa [fsRootL, saRootSess, saRootCtr, fgSimToVal, Expr.eval,
                      Env.get_vz, Env.get_vs] using hInv.rootShadow_embed)
                    _ _ fun rkA rkS hRkEq hRtLEq hRtSh' hRtLen => ?_
                  have hAuxP : ∀ (r1 : authRespTy.denote) (sV : fgSimTy.denote),
                      (wrapA (r1, (sV, ((drA.2.2.1, (drA.2.2.2, rkA.2.2)),
                        (stSh.idealSessions.map idealAuthSessionToVal,
                          (u.val, bu.spkB) :: stSh.sendRecs))))).2.1.2 =
                        (embedVal (.list seqFgEntryTy) drA.2.2.1, drA.2.2.2, auxFgRoAvl stAtom.1.2,
                          embedVal (.list seqRootEntryTy) rkA.2.2.1, rkA.2.2.2, auxFgRootRoAvl stAtom.1.2,
                          auxRawAvl stAtom.1.2) := fun _ _ => by
                    rcases stAtom with ⟨⟨_, ⟨fgS, fgC, fgAvl, rtS, rtC, rtAvl, rawAvl⟩⟩, _⟩; rfl
                  rw [hRkEq, hDkEq]
                  refine bind_congr fun mkSeed => bind_congr fun ck1_1 => bind_congr fun sp? => ?_
                  cases sp? with
                  | none =>
                    simp only [liftGdhToSign_pure, pure_bind]
                    let simP : FgAuthSimState S :=
                      { stSh.sim with fgL := drS.2, fgRootL := rkS.2 }
                    let stShP : FgAuthM5RecvSimState S :=
                      { stSh with sim := simP, sendRecs := (u.val, bu.spkB) :: stSh.sendRecs }
                    have hStateInvP : ∀ (r1 : authRespTy.denote) (sVal : fgSimTy.denote),
                        sVal = fgSimToVal simP →
                        RecvSimInv S b U V uIdx bIdx (bumpPred (authSimPred S) c t)
                          (wrapA (r1, (sVal, ((drA.2.2.1, (drA.2.2.2, rkA.2.2)),
                            (stSh.idealSessions.map idealAuthSessionToVal,
                              (u.val, bu.spkB) :: stSh.sendRecs))))).2 stShP := by
                      intro r1 sVal hS; subst hS
                      exact recvSimInv_online_upd t hon hroom hInv rfl rfl rfl rfl
                        (by rw [hWrapEx]) rfl rfl rfl
                        hInv.base_online_succ (Nat.le_succ _) agrow_mk
                        (by rw [hAuxP])
                        (by rw [hAuxP]; simpa only [stShP, simP, auxFgRoAvl, auxFgSess, auxFgCtr, ← hFgLEq] using hFgSh')
                        (by rw [hAuxP]; simpa only [stShP, simP, auxFgRootRoAvl, auxFgRootSess, auxFgRootCtr, ← hRtLEq] using hRtSh')
                        (Nat.le_succ_of_le hInv.ideal_len) (Nat.succ_le_succ hInv.sendRecs_len)
                    refine hK _ (.noneResp, stShP)
                      (by rw [hWrapFst]; exact rdec_embed_authResp S t .noneResp)
                      (hStateInvP _ _ (by simp only [fgSimToVal, simP, hFgLEq, hRtLEq]; rfl))
                  | some sp =>
                    rcases sp with ⟨_pqrStA, spqrSalt?, pqRatchetMsg⟩
                    dsimp only
                    simp only [_root_.SignalPqxdh.LegacyCosted.PTag.dec, liftGdhToSign_bind, bind_assoc]
                    refine bind_congr fun mk => bind_congr fun aeadCt => ?_
                    simp only [liftGdhToSign_pure, pure_bind]
                    let ad := firstMsgAD uEntry.ikAPk bu.ikB ephAPk pqRatchetMsg
                    let hdr : HandshakeHdr := {
                      ikAPk := uEntry.ikAPk, ekAPk := ekAPk, spkId := bu.spkId
                      opkId? := bu.opkB?.map Prod.fst, pqspkId := bu.pqspkId, kemCt := kemCt }
                    let wm : PreKeyMsg := {
                      hdr := hdr, ephAPk := ephAPk, pqRatchetMsg := pqRatchetMsg, aeadCt := aeadCt }
                    let sim' : FgAuthSimState S :=
                      { stSh.sim with base := base', fgL := drS.2, fgRootL := rkS.2 }
                    let stSh' : FgAuthM5RecvSimState S :=
                      { stSh with sim := sim', sendRecs := (u.val, bu.spkB) :: stSh.sendRecs }
                    let respSh : AuthResponse :=
                      if peerPrincipal?.isSome then .sendFreshResp wm
                      else .sendUnfreshResp drS.1 rkS.1.1 ck1_1 wm
                    refine Eq.trans ?_ (show kS (respSh, stSh') = _ from by
                      rcases peerPrincipal? with _ | ⟨_, ⟨_, _, _, _, corr⟩⟩
                      · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
                          liftGdhToSign_pure, pure_bind]; rfl
                      · cases corr <;>
                          (simp only [Option.isSome_some, ↓reduceIte,
                            liftGdhToSign_pure, pure_bind]; rfl))
                    refine hK _ (respSh, stSh') ?_ ?_
                    · rw [hWrapFst]
                      refine Eq.trans
                        (congrArg (fun x => (authCodec S).rdec t (embedVal authRespTy x)) ?_)
                        (rdec_embed_authResp S t respSh)
                      rcases bu with ⟨_, _, _, _, _ | ⟨_, _⟩, _, _, _⟩ <;> cases peerPrincipal?
                      · change Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl
                          (drA.1, rkA.1.1, ck1_1, preKeyMsgToVal wm))))))) = _
                        rw [hDkEq, hRkEq]; rfl
                      · rfl
                      · change Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl
                          (drA.1, rkA.1.1, ck1_1, preKeyMsgToVal wm))))))) = _
                        rw [hDkEq, hRkEq]; rfl
                      · rfl
                    · have hStateInv' : ∀ (r1 : authRespTy.denote) (sVal : fgSimTy.denote),
                          sVal = fgSimToVal sim' →
                          RecvSimInv S b U V uIdx bIdx (bumpPred (authSimPred S) c t)
                            (wrapA (r1, (sVal, ((drA.2.2.1, (drA.2.2.2, rkA.2.2)),
                              (stSh.idealSessions.map idealAuthSessionToVal,
                                (u.val, bu.spkB) :: stSh.sendRecs))))).2 stSh' := by
                        intro r1 sVal hS; subst hS
                        exact recvSimInv_online_upd t hon hroom hInv rfl rfl rfl rfl
                          (by rw [hWrapEx]) rfl rfl rfl
                          hBaseAtom' (Nat.le_succ _) hGrowBase
                          (by rw [hAuxP])
                          (by rw [hAuxP]; simpa only [stSh', sim', auxFgRoAvl, auxFgSess, auxFgCtr, ← hFgLEq] using hFgSh')
                          (by rw [hAuxP]; simpa only [stSh', sim', auxFgRootRoAvl, auxFgRootSess, auxFgRootCtr, ← hRtLEq] using hRtSh')
                          (Nat.le_succ_of_le hInv.ideal_len) (Nat.succ_le_succ hInv.sendRecs_len)
                      refine hStateInv' _ _ (Prod.ext ?_ (Prod.ext hFgLEq (Prod.ext hRtLEq rfl)))
                      rcases bu with ⟨_, _, _, _, _ | ⟨_, _⟩, _, _, _⟩ <;>
                        rcases peerPrincipal? with _ | ⟨_, ⟨_, _, _, _, corr⟩⟩ <;>
                        (try cases corr) <;> rfl

attribute [local irreducible] AuthGapDhKRecv.fgM5RecvSendShadowLegC in
private theorem recvHandle_send_sim {S : Setup} {b : QueryBudget} {U V : Bytes}
    {uIdx bIdx : ℕ} {c : Fin 4 → ℕ} {stAtom : a1g2RecvShadowStTy.denote}
    {stSh : FgAuthM5RecvSimState S} (opk : Bool)
    (u : Fin S.N_id) (i : if opk then Fin S.N_send_opk else Fin S.N_send_no_opk)
    (bu : PreKeyBundleInput) (m0 m1 : Bytes)
    (hroom : ∀ j, authSimPred S j (match opk, i with
      | true, i => .sendOPK u i bu m0 m1 | false, i => .sendNoOPK u i bu m0 m1) →
      c j + 1 ≤ authSimBounds b j)
    (hInv : RecvSimInv S b U V uIdx bIdx c stAtom stSh)
    {β : Type}
    (kA : authRespAtomicTy.denote × a1g2RecvShadowStTy.denote → OracleComp GdhSignSimSpec β)
    (kS : AuthResponse × FgAuthM5RecvSimState S → OracleComp GdhSignSimSpec β)
    (hK : ∀ pA pS, (authCodec S).rdec (match opk, i with
        | true, i => .sendOPK u i bu m0 m1 | false, i => .sendNoOPK u i bu m0 m1) pA.1 = pS.1 →
      RecvSimInv S b U V uIdx bIdx
        (bumpPred (authSimPred S) c (match opk, i with
          | true, i => .sendOPK u i bu m0 m1 | false, i => .sendNoOPK u i bu m0 m1))
        pA.2 pS.2 →
      kA pA = kS pS) :
    ((a1g2RecvKindProg S b).handle.eval
        (.cons stAtom (.cons ((authCodec S).qenc
          (match opk, i with | true, i => .sendOPK u i bu m0 m1 | false, i => .sendNoOPK u i bu m0 m1)) .nil)) >>= kA) =
      (fgAuthM5RecvStepHalt uIdx bIdx S b.q_total U V
        (match opk, i with | true, i => .sendOPK u i bu m0 m1 | false, i => .sendNoOPK u i bu m0 m1)
        stSh >>= kS) := by
  let F := AuthKindFuels.ofBudget S b
  cases opk
  all_goals
    dsimp only at i hroom hK ⊢
    let t : AuthQuery S := by first | exact AuthQuery.sendOPK u i bu m0 m1 | exact AuthQuery.sendNoOPK u i bu m0 m1
    let sid : SessionId S := by first | exact SessionId.sendOPK u i | exact SessionId.sendNoOPK u i
    have hDisp := dispatchAuthQ_eval_qenc .v1
      (.cons stAtom (.cons ((authCodec S).qenc t) .nil)) t rfl
      (a1gRecvLiftA1gArm (a1gArm_initPrin F)) (a1gRecvLiftA1gArm (a1gArm_corrupt F))
      (a1gRecvLiftA1gArm (a1gArm_genSPK F)) (a1gRecvLiftA1gArm (a1gArm_genOPK F))
      (a1gRecvArm_send S F true) (a1gRecvArm_send S F false)
      (a1gRecvArm_recv S F true) (a1gRecvArm_recv S F false)
      (a1gRecvLiftA1gArm (a1gArm_roQuery F)) (a1gRecvLiftA1gArm (a1gArm_roRootQuery F))
      (a1gRecvLiftA1gArm (a1gArm_revealDh F)) (a1gRecvLiftA1gArm (a1gArm_registerKey F))
    change (a1g2RecvKindHandle S b).eval (.cons stAtom (.cons ((authCodec S).qenc t) .nil)) >>= kA =
      fgAuthM5RecvStepHalt uIdx bIdx S b.q_total U V t stSh >>= kS
    unfold a1g2RecvKindHandle
    rw [hDisp]
    dsimp only [t, dispatchAuthQEval, authCodec, _root_.SignalPqxdh.Costed.authQenc, a1gRecvArm_send]
    let xVal : authSendQAtomicTy.denote :=
      (u.val, (i.val, (bundleV (ℓ := 0) (Pt := Empty) bu, (m0, m1))))
    let ρ : Env [authSendQAtomicTy, a1g2RecvShadowStTy, authQueryAtomicTy] :=
      .cons xVal (.cons stAtom (.cons ((authCodec S).qenc t) .nil))
    have hGuard : (a1gHaltGuard2E F.K_on (.fst (.fst (.fst (.fst .v1)))) (.snd (.fst (.fst (.fst .v1))))).eval ρ =
        isTargetPrinCorrupted uIdx stSh.sim :=
      a1gHaltGuard2E_eval_corrupted _ _ ρ hInv.pa_eq hInv.sim_eq hInv.shadow_inv
    simp only [Comp.eval]
    erw [hGuard]
    unfold fgAuthM5RecvStepHalt
    by_cases hCorr : isTargetPrinCorrupted uIdx stSh.sim = true
    · simp only [hCorr, ↓reduceIte, Expr.eval, aNoneAtomicE, Expr.v1, Env.get, pure_bind]
      exact hK (Sum.inl (), stAtom) (.noneResp, stSh) rfl (hInv.bump_unchanged t hroom)
    · simp only [hCorr, Bool.false_eq_true, ↓reduceIte, bind_assoc]
      rw [liftGdh1_eval]
      simp only [bind_map_left]
      have hProjArg :
          projVal (.prod fgSimTy (.prod sessAuxLegTy (.prod m5RecvExtraTy
            _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sendQTy)))
            ((Expr.pair (.snd (.fst (.fst (.fst .v1))))
              (.pair (auxSessSliceE (.snd (.fst .v1))) (.pair (.snd .v1) .v0))).eval ρ) =
          (fgSimToVal stSh.sim,
            ((projVal (.list seqFgEntryTy) (auxFgSess stAtom.1.2),
              (auxFgCtr stAtom.1.2,
                (projVal (.list seqRootEntryTy) (auxFgRootSess stAtom.1.2), auxFgRootCtr stAtom.1.2))),
              ((stSh.idealSessions.map idealAuthSessionToVal, stSh.sendRecs),
                (u.val, (i.val, (preKeyBundleToVal bu, (m0, m1))))))) := by
        have hBuEq : projVal preKeyBundleTy (bundleV (ℓ := 0) (Pt := Empty) bu) = preKeyBundleToVal bu := by
          rcases bu with ⟨_, _, _, _, _ | ⟨_, _⟩, _, _, _⟩ <;> rfl
        exact Prod.ext hInv.sim_eq (Prod.ext rfl (Prod.ext hInv.extra_eq
          (Prod.ext rfl (Prod.ext rfl (Prod.ext hBuEq rfl)))))
      erw [hProjArg]
      dsimp only [fgAuthM5RecvStep]
      refine (bind_congr fun a => ?_).trans
        (recvHandle_send_leg_sim (S := S) (b := b) _ t sid u i.val bu m0 m1 trivial rfl hroom hInv kA kS hK)
      simp only [pure_bind]
      exact congrArg kA (by
        rcases stAtom with ⟨⟨_, ⟨_, _, _, _, _, _, _⟩⟩, _⟩; rfl)

/-! ## `recv` arm simulation (`recvOPK` and `recvNoOPK`) -/

private theorem findM_matchIdeal_eval {S : Setup} (K : ℕ)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List (Ty pqSig)}
    (ikB : Var Γ₁ (B 32)) (spkB : Var Γ₂ (B 32)) (opkB? : Var Γ₃ (.opt (B 32)))
    (pqspkB : Var Γ₄ (B 1568)) (hdr : Var Γ₅ handshakeHdrTy)
    (extra : Var Δ m5RecvExtraTy)
    [h₁ : _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ]
    [h₂ : _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ]
    [h₃ : _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₃ Δ]
    [h₄ : _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₄ Δ]
    [h₅ : _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₅ Δ]
    (env : Env Δ) (ikBv spkBv : Bytes) (opkBv? : Option Bytes) (pqspkBv : Bytes)
    (hdrv : HandshakeHdr) (ideals : List (IdealAuthSession S)) (sRecs : List (ℕ × Bytes))
    (h1 : Env.get env (h₁.wk ikB) = ikBv) (h2 : Env.get env (h₂.wk spkB) = spkBv)
    (h3 : Env.get env (h₃.wk opkB?) = opkBv?) (h4 : Env.get env (h₄.wk pqspkB) = pqspkBv)
    (h5 : Env.get env (h₅.wk hdr) = handshakeHdrToVal hdrv)
    (h6 : Env.get env extra = (ideals.map idealAuthSessionToVal, sRecs))
    (hLen : ideals.length ≤ K) :
    (findMV (min K S.N_send_tot) (.fst (.var extra)) fun s =>
        Comp.liftChal (C := gapDhDdhOracle)
          (matchIdealAuthHandshakeC ikB spkB opkB? pqspkB hdr s)).eval env =
      Option.map idealAuthSessionToVal <$>
        _root_.SignalPqxdh.Security.FgGapDh.embedPrim (spec := gapDhDdhOracle.spec)
          (_root_.SignalPqxdh.Security.FgGapDh.findMPrim
            (matchIdealAuthHandshakePrim ikBv spkBv opkBv? pqspkBv hdrv)
            (ideals.take S.N_send_tot)) := by
  have hTake : (ideals.map idealAuthSessionToVal).take (min K S.N_send_tot) =
      (ideals.take S.N_send_tot).map idealAuthSessionToVal := by
    rw [take_min_left_eq _ (by simpa using hLen), List.map_take]
  simp only [findMV, Comp.findBoundedM, Comp.eval, Expr.eval, h6, hTake]
  have hMap : ∀ (L : List (IdealAuthSession S)),
      _root_.ReductionDsl.findML
        (fun s => _root_.SignalPqxdh.Security.embedPrim (spec := gapDhDdhOracle.spec)
            ((matchIdealAuthHandshakeC ikB spkB opkB? pqspkB hdr
              (.vz : Var (idealAuthSessionTy :: Δ) idealAuthSessionTy)).eval (.cons s env)))
        (L.map idealAuthSessionToVal) =
      Option.map idealAuthSessionToVal <$>
        _root_.SignalPqxdh.Security.embedPrim (spec := gapDhDdhOracle.spec)
          (_root_.SignalPqxdh.Security.FgGapDh.findMPrim
            (matchIdealAuthHandshakePrim ikBv spkBv opkBv? pqspkBv hdrv) L) := by
    intro L
    induction L with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, _root_.ReductionDsl.findML,
        _root_.SignalPqxdh.Security.FgGapDh.findMPrim, embedPrim_bind_gdh, map_bind]
      have hMatch := matchIdealAuthHandshakeC_eval S ikB spkB opkB? pqspkB hdr
        (.vz : Var (idealAuthSessionTy :: Δ) idealAuthSessionTy)
        (.cons (idealAuthSessionToVal x) env) ikBv spkBv opkBv? pqspkBv hdrv x
        h1 h2 h3 h4 h5 rfl
      rw [hMatch]
      refine bind_congr fun matched => ?_
      cases matched with
      | true => rfl
      | false => exact ih
  rw [agS_embedPrim_eq]
  simp only [Comp.eval_liftChal]
  exact hMap (ideals.take S.N_send_tot)

private def pos4Comp (ekAPk : Bytes) :
    Option OpkEntry → OracleComp GdhSimSpec (Option _root_.SignalPqxdh.Security.FgGapDh.FgPoS)
  | none => pure none
  | some oEntry => some <$> computeTwoSideOrPairPos [] oEntry.opkSk ekAPk oEntry.opkPk

private def fgAuthM5RecvUnifGdh (S : Setup) (maxLen : ℕ) (opk : Bool)
    (k : Fin S.N_id) (j : Fin S.N_recv) (oVal : ℕ) (msg : PreKeyMsg)
    (st : FgAuthM5RecvSimState S) :
    OracleComp GdhSimSpec (AuthResponse × FgAuthM5RecvSimState S) := do
  let base := st.sim.base
  if !(msg.hdr.spkId == UInt32.ofNat j.val &&
       msg.hdr.pqspkId == UInt32.ofNat j.val &&
       msg.hdr.opkId? == (if opk then some (UInt32.ofNat oVal) else none) &&
       msg.hdr.ikAPk.length == 32 &&
       msg.hdr.ekAPk.length == 32 &&
       msg.ephAPk.length == 32) then
    return (.noneResp, st)
  if (if opk then base.usedRecvOPK else base.usedRecvNoOPK).contains (k.val, j.val, oVal) then
    return (.noneResp, st)
  let senderOk ← _root_.SignalPqxdh.Security.FgGapDh.embedPrim
    (_root_.SignalPqxdh.Security.FgGapDh.koskSenderOkPrim S base.principals st.sim.advKeyPows msg.hdr.ikAPk)
  if !senderOk then return (.noneResp, st)
  let some (_, kEntry) := base.principals.find? (fun (idx, _) => idx == k.val)
    | return (.noneResp, st)
  let some (_, bEntry) := base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val))
    | return (.noneResp, st)
  let oChk : Option (Option OpkEntry) :=
    if opk then
      match base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, oVal)) with
      | none => none
      | some (_, oEntry) => if oEntry.consumed then none else some (some oEntry)
    else some none
  let some oEntry? := oChk | return (.noneResp, st)
  let (replayOk, usedTriples') :=
    checkAndMarkKyberBaseKeySeen base.seenKyberBaseKeys k.val msg.hdr.pqspkId msg.hdr.spkId
      msg.hdr.ekAPk
  let canon ← primGdhQ (.isCanonical msg.hdr.ekAPk)
  let canonEph ← primGdhQ (.isCanonical msg.ephAPk)
  if !replayOk || !canon || !canonEph then return (.noneResp, st)
  let some ss ← primGdhQ (.kemDecaps bEntry.pqspkSk msg.hdr.kemCt)
    | return (.noneResp, st)
  let pos4? ← pos4Comp msg.hdr.ekAPk oEntry?
  let updBase : AuthState S → AuthState S := fun b =>
    if opk then
      let opks' := base.opkEntries.map (fun (idx, e) =>
        if idx == (k.val, j.val, oVal) then (idx, { e with consumed := true }) else (idx, e))
      { b with
        opkEntries := opks', usedRecvOPK := (k.val, j.val, oVal) :: b.usedRecvOPK
        seenKyberBaseKeys := usedTriples' }
    else
      { b with
        usedRecvNoOPK := (k.val, j.val, oVal) :: b.usedRecvNoOPK
        seenKyberBaseKeys := usedTriples' }
  fgAuthM5RecvFinishGdh S maxLen msg kEntry bEntry (oEntry?.map (·.opkPk)) ss pos4? updBase st

private theorem fgAuthM5RecvUnifGdh_true (S : Setup) (maxLen : ℕ)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (msg : PreKeyMsg)
    (st : FgAuthM5RecvSimState S) :
    fgAuthM5RecvUnifGdh S maxLen true k j o.val msg st =
      fgAuthM5RecvOPKGdh S maxLen k j o msg st := by
  unfold fgAuthM5RecvUnifGdh fgAuthM5RecvOPKGdh
  simp only [↓reduceIte]
  split_ifs <;> try rfl
  refine bind_congr fun senderOk => ?_
  split_ifs <;> try rfl
  cases st.sim.base.principals.find? (fun (idx, _) => idx == k.val) with
  | none => rfl
  | some kp =>
    cases st.sim.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
    | none => rfl
    | some bp =>
      cases st.sim.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
      | none => rfl
      | some op =>
        dsimp only
        split_ifs <;> try rfl
        refine bind_congr fun _ => bind_congr fun _ => ?_
        split_ifs <;> try rfl
        refine bind_congr fun ss? => ?_
        cases ss? with
        | none => rfl
        | some ss => simp only [pos4Comp, bind_map_left, Option.map_some]

private theorem fgAuthM5RecvUnifGdh_false (S : Setup) (maxLen : ℕ)
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (msg : PreKeyMsg)
    (st : FgAuthM5RecvSimState S) :
    fgAuthM5RecvUnifGdh S maxLen false k j l.val msg st =
      fgAuthM5RecvNoOPKGdh S maxLen k j l msg st := by
  unfold fgAuthM5RecvUnifGdh fgAuthM5RecvNoOPKGdh
  simp only [Bool.false_eq_true, ↓reduceIte]
  split_ifs <;> rfl

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2400000 in
private theorem recvHandle_recv_leg_sim {S : Setup} {b : QueryBudget} {U V : Bytes}
    {uIdx bIdx : ℕ} {c : Fin 4 → ℕ} {stAtom : a1g2RecvShadowStTy.denote}
    {stSh : FgAuthM5RecvSimState S} (opk : Bool) (t : AuthQuery S)
    (k : Fin S.N_id) (j : Fin S.N_recv) (oVal : ℕ) (msg : PreKeyMsg)
    (hon : authSimPred S 0 t)
    (hroom : ∀ idx, authSimPred S idx t → c idx + 1 ≤ authSimBounds b idx)
    (hInv : RecvSimInv S b U V uIdx bIdx c stAtom stSh)
    {β : Type}
    (kA : authRespAtomicTy.denote × a1g2RecvShadowStTy.denote → OracleComp GdhSignSimSpec β)
    (kS : AuthResponse × FgAuthM5RecvSimState S → OracleComp GdhSignSimSpec β)
    (hK : ∀ pA pS, (authCodec S).rdec t pA.1 = pS.1 →
      RecvSimInv S b U V uIdx bIdx (bumpPred (authSimPred S) c t) pA.2 pS.2 →
      kA pA = kS pS) :
    let F := AuthKindFuels.ofBudget S b
    let wrapA : (Ty.prod authRespTy (.prod fgSimTy sessAuxLegTy)).denote →
        authRespAtomicTy.denote × a1g2RecvShadowStTy.denote := fun r =>
      let rv := embedVal (.prod authRespTy (.prod fgSimTy sessAuxLegTy)) r
      (rv.1, (((stAtom.1.1.1.1, rv.2.1), stAtom.1.1.2),
        (rv.2.2.1, rv.2.2.2.1, auxFgRoAvl stAtom.1.2,
         rv.2.2.2.2.1, rv.2.2.2.2.2, auxFgRootRoAvl stAtom.1.2, auxRawAvl stAtom.1.2)),
       stAtom.2)
    let rRec : AuthRespRecord := { bKey := (k.val, j.val), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk }
    let respRecs' : List AuthRespRecord :=
      if msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32 then rRec :: stSh.sim.respRecs
      else stSh.sim.respRecs
    let stShR : FgAuthM5RecvSimState S := { stSh with sim := { stSh.sim with respRecs := respRecs' } }
    (liftGdhToSign ((fgM5RecvShadowB S F opk).eval (.cons (fgSimToVal stSh.sim,
      ((projVal (.list seqFgEntryTy) (auxFgSess stAtom.1.2),
        (auxFgCtr stAtom.1.2,
          (projVal (.list seqRootEntryTy) (auxFgRootSess stAtom.1.2), auxFgRootCtr stAtom.1.2))),
       ((stSh.idealSessions.map idealAuthSessionToVal, stSh.sendRecs),
        (k.val, (j.val, (oVal, preKeyMsgToVal msg)))))) .nil)) >>= fun r => kA (wrapA r)) =
      (liftGdhToSign (fgAuthM5RecvUnifGdh S b.q_total opk k j oVal msg stShR) >>= kS) := by
  intro F wrapA rRec respRecs' stShR
  let simR : FgAuthSimState S := { stSh.sim with respRecs := respRecs' }
  let hdrOk : Bool :=
    msg.hdr.spkId == UInt32.ofNat j.val && msg.hdr.pqspkId == UInt32.ofNat j.val &&
    msg.hdr.opkId? == (if opk then some (UInt32.ofNat oVal) else none) &&
    msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32 && msg.ephAPk.length == 32
  let usedList : List (ℕ × ℕ × ℕ) :=
    if opk then stSh.sim.base.usedRecvOPK else stSh.sim.base.usedRecvNoOPK
  have hOnBnd := hInv.shadow_inv.counter_inv.online_step_bounds hon hroom
  have hRespLen' : respRecs'.length ≤ stSh.sim.respRecs.length + 1 := by
    dsimp only [respRecs']; split_ifs <;> simp
  have hWrapFst : ∀ (r1 : authRespTy.denote) (x : (Ty.prod fgSimTy sessAuxLegTy).denote),
      (wrapA (r1, x)).1 = embedVal authRespTy r1 := fun _ _ => rfl
  have hAuxPres : ∀ (r1 : authRespTy.denote) (sV : fgSimTy.denote),
      (wrapA (r1, (sV,
        (projVal (.list seqFgEntryTy) (auxFgSess stAtom.1.2),
          (auxFgCtr stAtom.1.2,
            (projVal (.list seqRootEntryTy) (auxFgRootSess stAtom.1.2),
              auxFgRootCtr stAtom.1.2)))))).2.1.2 = stAtom.1.2 := by
    intro r1 sV
    rcases stAtom with ⟨⟨_, ⟨fgS, fgC, fgAvl, rtS, rtC, rtAvl, rawAvl⟩⟩, _⟩
    have hF : embedVal (.list seqFgEntryTy) (projVal (.list seqFgEntryTy) fgS) = fgS := embedVal_projVal _ fgS
    have hR : embedVal (.list seqRootEntryTy) (projVal (.list seqRootEntryTy) rtS) = rtS := embedVal_projVal _ rtS
    dsimp only [wrapA, auxFgSess, auxFgCtr, auxFgRoAvl, auxFgRootSess, auxFgRootCtr, auxFgRootRoAvl, auxRawAvl]
    change (embedVal (.list seqFgEntryTy) (projVal (.list seqFgEntryTy) fgS), fgC, fgAvl,
      embedVal (.list seqRootEntryTy) (projVal (.list seqRootEntryTy) rtS), rtC, rtAvl, rawAvl) = _
    rw [hF, hR]
  have hC0 : c 0 + 1 ≤ F.K_on := by simpa [F, AuthKindFuels.ofBudget, authSimBounds] using hroom 0 hon
  have hBaseOn := hInv.base_online_val
  have hPrinLen : stSh.sim.base.principals.length ≤ F.K_on := by
    have := hBaseOn.principals_le; simp only [authStateToVal, List.length_map] at this; omega
  have hSpkLen : stSh.sim.base.spkBundles.length ≤ F.K_on := by
    have := hBaseOn.spkBundles_le; simp only [authStateToVal, List.length_map] at this; omega
  have hOpkLen : stSh.sim.base.opkEntries.length ≤ F.K_on := by
    have := hBaseOn.opkEntries_le; simp only [authStateToVal, List.length_map] at this; omega
  have hUsedOLen : stSh.sim.base.usedRecvOPK.length ≤ F.K_on := by
    have := hBaseOn.usedRecvOPK_le; simp only [authStateToVal, List.length_map] at this; omega
  have hUsedNLen : stSh.sim.base.usedRecvNoOPK.length ≤ F.K_on := by
    have := hBaseOn.usedRecvNoOPK_le; simp only [authStateToVal, List.length_map] at this; omega
  have hKybLen : stSh.sim.base.seenKyberBaseKeys.length ≤ F.K_on := by
    have := hBaseOn.seenKyberBaseKeys_le; simp only [authStateToVal, List.length_map] at this; omega
  have hPowsLen : stSh.sim.advKeyPows.length ≤ F.K_on := by have := hInv.pows_len; omega
  have hIdealLen : stSh.idealSessions.length ≤ F.K_on := by have := hInv.ideal_len; omega
  have hRetNoneR :
      kA (wrapA (authRespToVal .noneResp,
        (fgSimToVal simR,
          (projVal (.list seqFgEntryTy) (auxFgSess stAtom.1.2),
            (auxFgCtr stAtom.1.2,
              (projVal (.list seqRootEntryTy) (auxFgRootSess stAtom.1.2),
                auxFgRootCtr stAtom.1.2)))))) =
      kS (.noneResp, stShR) :=
    hK _ _ (rdec_embed_authResp S t .noneResp)
      (recvSimInv_online_upd t hon hroom hInv rfl rfl rfl rfl hInv.extra_eq rfl rfl rfl
        hInv.base_online_succ hRespLen' agrow_mk (by rw [hAuxPres])
        (by rw [hAuxPres]; exact hInv.fgShadow_mono)
        (by rw [hAuxPres]; exact hInv.rootShadow_mono)
        (Nat.le_succ_of_le hInv.ideal_len) (Nat.le_succ_of_le hInv.sendRecs_len))
  have hSimREq :
      (authStateToVal stSh.sim.base,
        (stSh.sim.fgL.map fgPatchEntryToVal,
          (stSh.sim.fgRootL.map rootEntryToVal,
            (stSh.sim.rawRoCache.map (Prod.map id drKeyToVal),
              (stSh.sim.advRoLog,
                ((if (msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32) = true
                  then ((k.val, j.val), (msg.hdr.ikAPk, msg.hdr.ekAPk)) ::
                    stSh.sim.respRecs.map _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.respRecToVal
                  else stSh.sim.respRecs.map _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.respRecToVal),
                 stSh.sim.advKeyPows)))))) =
      fgSimToVal simR := by
    dsimp only [simR, respRecs']
    split_ifs <;> rfl
  have hOptOpkEval : ∀ {Δ' : List (Ty pqSig)}
      (xV : Var Δ' _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.recvQTy) (ρ' : Env Δ'),
      ρ'.get xV = (k.val, (j.val, (oVal, preKeyMsgToVal msg))) →
      (if opk then (Expr.someE (Expr.u32OfNat (.fst (.snd (.snd (.var xV))))) : Expr pqxdhOps Δ' (.opt _root_.SignalPqxdh.LegacyCosted.U32))
       else .noneE).eval ρ' =
        (if opk then some (UInt32.ofNat oVal) else none) := by
    intro Δ' xV ρ' hx
    cases opk <;> simp only [↓reduceIte, Bool.false_eq_true, Expr.eval, Expr.eval_u32OfNat, hx]
  have hUsedListEval : ∀ {Δ' : List (Ty pqSig)} (stV : Var Δ' authStateTy) (ρ' : Env Δ'),
      ρ'.get stV = authStateToVal stSh.sim.base →
      (if opk then stUsedO (.var stV) else stUsedN (.var stV)).eval ρ' =
        usedList.map fun x => (x.1, (x.2.1, x.2.2)) := by
    intro Δ' stV ρ' hst
    cases opk <;> simp only [↓reduceIte, Bool.false_eq_true, usedList, stUsedO, stUsedN, Expr.eval, hst, authStateToVal]
  simp only [fgM5RecvShadowB, fgM5RecvShadowC, letV, Comp.eval_letC, Expr.eval,
    Env.get_vz, Env.get_vs, pmHdr, hdIkAPk, hdEkAPk, fsResp, fsUpd, fgSimToVal]
  unfold fgAuthM5RecvUnifGdh
  dsimp only
  rw [show ∀ (c : Expr pqxdhOps _ .bool) (t1 e1 : Comp pqxdhOps pqGapDhIface _ _) (ρ'),
      (Comp.iteC c t1 e1).eval ρ' = if c.eval ρ' = true then t1.eval ρ' else e1.eval ρ'
    from fun _ _ _ _ => rfl]
  simp only [Expr.eval, optU32Eq_eval, Expr.eval_u32Beq, Expr.eval_u32OfNat, Expr.eval_bytesLen,
    eval_natEq, hdSpkId, hdPqspkId, hdOpkId, pmEphAPk,
    preKeyMsgToVal, _root_.SignalPqxdh.LegacyCosted.preKeyMsgV,
    _root_.SignalPqxdh.LegacyCosted.hdrV,
    v, Ext.step_wk, Ext.refl_wk, Env.get_vz, Env.get_vs,
    ↓reduceIte, Bool.false_eq_true, Bool.and_assoc]
  rw [hOptOpkEval _ _ rfl]
  rw [hSimREq]
  by_cases hH : (!hdrOk) = true
  · have hH' : (!hdrOk) = true := hH
    simp only [hdrOk, Bool.and_assoc] at hH'
    simp only [hH', ↓reduceIte, Comp.eval, aNone, Expr.eval, Env.get_vz, Env.get_vs,
      liftGdhToSign_pure, pure_bind]
    exact hRetNoneR
  · have hHFalse : (!hdrOk) = false := Bool.eq_false_iff.mpr hH
    have hHFalse' : (!hdrOk) = false := hHFalse
    simp only [hdrOk, Bool.and_assoc] at hHFalse'
    simp only [hHFalse', Bool.false_eq_true, ↓reduceIte]
    rw [show ∀ (c : Expr pqxdhOps _ .bool) (t1 e1 : Comp pqxdhOps pqGapDhIface _ _) (ρ'),
        (Comp.iteC c t1 e1).eval ρ' = if c.eval ρ' = true then t1.eval ρ' else e1.eval ρ'
      from fun _ _ _ _ => rfl]
    let usedCheck : Bool := usedList.contains (k.val, j.val, oVal)
    have hUsedLen : usedList.length ≤ F.K_on := by
      cases opk <;> dsimp only [usedList] <;> simp only [↓reduceIte, Bool.false_eq_true]
      · exact hUsedNLen
      · exact hUsedOLen
    have hUsedEq :
        (List.any (List.take F.K_on (usedList.map fun x => (x.1, x.2.1, x.2.2)))
          (fun (e : ℕ × ℕ × ℕ) => (e.1 == k.val) && ((e.2.1 == j.val) && (e.2.2 == oVal)))) =
        usedCheck := by
      dsimp only [usedCheck]
      have hMapId : (usedList.map fun x => (x.1, x.2.1, x.2.2)) = usedList := List.map_id' _
      rw [hMapId, List.take_of_length_le hUsedLen, List.contains_eq_any_beq]
      congr 1; funext ⟨a, b', c'⟩
      rw [Bool.eq_iff_iff]; simp; tauto
    simp only [eAny, Expr.anyBounded, nat3Eq, nat2Eq, eval_natEq, Expr.eval, Env.get_vz, Env.get_vs]
    rw [hUsedListEval _ _ rfl]
    rw [hUsedEq]
    by_cases hUsed : usedCheck = true
    · have hUsed' : (if opk then stShR.sim.base.usedRecvOPK else stShR.sim.base.usedRecvNoOPK).contains
          (k.val, j.val, oVal) = true := hUsed
      simp only [hUsed', hUsed, ↓reduceIte, Comp.eval, aNone, Expr.eval, Env.get_vz, Env.get_vs,
        liftGdhToSign_pure, pure_bind]
      exact hRetNoneR
    · have hUsed' : usedCheck = false := Bool.eq_false_iff.mpr hUsed
      have hUsed'' : (if opk then stShR.sim.base.usedRecvOPK else stShR.sim.base.usedRecvNoOPK).contains
          (k.val, j.val, oVal) = false := hUsed'
      simp only [hUsed'', hUsed', Bool.false_eq_true, ↓reduceIte, fsBase, authStateToVal,
        Expr.eval, Env.get_vz, Env.get_vs]
      simp only [bindV, Comp.eval, Comp.eval_liftChal]
      rw [koskSenderOkPowsC_kon_eval S b _ _ _ stSh.sim.base stSh.sim.advKeyPows _
        rfl rfl hPrinLen hPowsLen]
      simp only [liftGdhToSign_bind, bind_assoc]
      refine bind_congr fun senderOk => ?_
      by_cases hSOk : (!senderOk) = true
      · simp only [hSOk, ↓reduceIte, aNone, Expr.eval, Env.get_vz, Env.get_vs,
          liftGdhToSign_pure, pure_bind]
        exact hRetNoneR
      · simp only [hSOk, Bool.false_eq_true, ↓reduceIte, Expr.eval, Expr.boolNot, Env.get_vz]
        have hPrinTake : (stSh.sim.base.principals.map (Prod.map id principalEntryToVal)).take F.K_on =
            stSh.sim.base.principals.map (Prod.map id principalEntryToVal) :=
          List.take_of_length_le (by simpa using hPrinLen)
        have hFindK : (stSh.sim.base.principals.map (Prod.map id principalEntryToVal)).find?
            (fun e => e.1 == k.val) =
            (stSh.sim.base.principals.find? (fun (idx, _) => idx == k.val)).map
              (Prod.map id principalEntryToVal) := by
          rw [List.find?_map]; congr 1
        simp only [caseOptV, eFind, Expr.findBounded, Comp.caseOptC, Comp.eval, Expr.eval,
          eval_natEq, stPrin, Env.get_vz, Env.get_vs, hPrinTake, hFindK]
        cases hKFind : stSh.sim.base.principals.find? (fun (idx, _) => idx == k.val) with
        | none =>
          simp only [Option.map_none, aNone, Expr.eval, liftGdhToSign_pure, pure_bind]
          exact hRetNoneR
        | some kp =>
          rcases kp with ⟨kKey, kEntry⟩
          have hSpkTake : (stSh.sim.base.spkBundles.map (Prod.map id spkBundleEntryToVal)).take F.K_on =
              stSh.sim.base.spkBundles.map (Prod.map id spkBundleEntryToVal) :=
            List.take_of_length_le (by simpa using hSpkLen)
          have hFindB : (stSh.sim.base.spkBundles.map (Prod.map id spkBundleEntryToVal)).find?
              (fun e => (e.1.1 == k.val) && (e.1.2 == j.val)) =
              (stSh.sim.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val))).map
                (Prod.map id spkBundleEntryToVal) := by
            rw [List.find?_map]; congr 1
          simp only [Option.map_some, stSpks, hSpkTake, hFindB]
          cases hBFind : stSh.sim.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
          | none =>
            simp only [Option.map_none, aNone, Expr.eval, liftGdhToSign_pure, pure_bind]
            exact hRetNoneR
          | some bp =>
            rcases bp with ⟨bKey, bEntry⟩
            have hOpkTake : (stSh.sim.base.opkEntries.map
                (Prod.map (fun (u, j', o') => (u, (j', o'))) opkEntryToVal)).take F.K_on =
                stSh.sim.base.opkEntries.map
                  (Prod.map (fun (u, j', o') => (u, (j', o'))) opkEntryToVal) :=
              List.take_of_length_le (by simpa using hOpkLen)
            have hFindO : (stSh.sim.base.opkEntries.map
                (Prod.map (fun (u, j', o') => (u, (j', o'))) opkEntryToVal)).find?
                (fun e => (e.1.1 == k.val) && ((e.1.2.1 == j.val) && (e.1.2.2 == oVal))) =
                (stSh.sim.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, oVal))).map
                  (Prod.map (fun (u, j', o') => (u, (j', o'))) opkEntryToVal) := by
              rw [List.find?_map]; congr 1
            let oChkS : Option (Option OpkEntry) :=
              if opk then
                match stShR.sim.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, oVal)) with
                | none => none
                | some (_, oEntry) => if oEntry.consumed then none else some (some oEntry)
              else some none
            have hOChkEval : ∀ {Δ' : List (Ty pqSig)}
                (stV : Var Δ' authStateTy) (kjoV : Var Δ' (.prod .nat (.prod .nat .nat)))
                (ρ' : Env Δ'),
                ρ'.get stV = authStateToVal stSh.sim.base →
                ρ'.get kjoV = (k.val, (j.val, oVal)) →
                (if opk then
                  Comp.caseOpt
                    (Expr.findB F.K_on (stOpks (.var stV))
                      ((natEq (Expr.var Var.vz).fst.fst (Expr.var kjoV.vs).fst).boolAnd
                        ((natEq (Expr.var Var.vz).fst.snd.fst (Expr.var kjoV.vs).snd.fst).boolAnd
                          (natEq (Expr.var Var.vz).fst.snd.snd (Expr.var kjoV.vs).snd.snd))))
                    (.ret .noneE)
                    (.ret (.ite (oeConsumed (.snd (.var .vz))) .noneE
                      (.someE (.someE (.pair (oeOpkSk (.snd (.var .vz))) (oeOpkPk (.snd (.var .vz))))))))
                 else (.ret (.someE .noneE) : Comp pqxdhOps pqGapDhIface Δ' (.opt (.opt (.prod (B 32) (B 32)))))).eval ρ' =
                  pure (oChkS.map (Option.map fun e => (e.opkSk, e.opkPk))) := by
              intro Δ' stV kjoV ρ' hst hkjo
              cases opk with
              | false => simp only [Bool.false_eq_true, ↓reduceIte, oChkS, Comp.eval, Expr.eval, Option.map_some, Option.map_none]
              | true =>
                simp only [↓reduceIte, oChkS, Comp.eval, Expr.eval, eval_natEq, stOpks,
                  Env.get_vz, Env.get_vs, hst, hkjo, authStateToVal, hOpkTake, hFindO]
                cases stSh.sim.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, oVal)) with
                | none => rfl
                | some op =>
                  rcases op with ⟨_, oEntry⟩
                  dsimp only [Option.map_some, Prod.map, opkEntryToVal, oeConsumed, oeOpkSk, oeOpkPk]
                  cases oEntry.consumed <;> rfl
            simp only [Option.map_some]
            rw [hOChkEval _ _ _ rfl rfl]
            simp only [liftGdhToSign_pure, pure_bind]
            cases hOChk : oChkS with
            | none =>
              have hOChk' := hOChk; dsimp only [oChkS] at hOChk'
              simp only [hOChk', Option.map_none, aNone, Expr.eval, liftGdhToSign_pure, pure_bind]
              exact hRetNoneR
            | some oEntry? =>
              have hOChk' := hOChk; dsimp only [oChkS] at hOChk'
              simp only [hOChk', Option.map_some, Comp.eval_letC]
              let kc := checkAndMarkKyberBaseKeySeen stSh.sim.base.seenKyberBaseKeys k.val
                msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk
              have hKybId : (stSh.sim.base.seenKyberBaseKeys.map fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2)) =
                  stSh.sim.base.seenKyberBaseKeys := List.map_id' _
              have hKybId2 : List.map (fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2)) kc.2 = kc.2 := List.map_id' _
              have hKybLen' : kc.2.length ≤ stSh.sim.base.seenKyberBaseKeys.length + 1 := by
                dsimp only [kc, checkAndMarkKyberBaseKeySeen]; split_ifs <;> simp
              have hBoolOr3 : ∀ (a b' c' : Bool),
                  (if (if a = true then true else b') = true then true else c') = (a || b' || c') := by
                intro a b' c'; cases a <;> cases b' <;> cases c' <;> rfl
              let opks' := stSh.sim.base.opkEntries.map (fun (idx, e) =>
                if idx == (k.val, j.val, oVal) then (idx, { e with consumed := true }) else (idx, e))
              let base' : AuthState S :=
                if opk then { stSh.sim.base with
                  opkEntries := opks', usedRecvOPK := (k.val, j.val, oVal) :: stSh.sim.base.usedRecvOPK
                  seenKyberBaseKeys := kc.2 }
                else { stSh.sim.base with
                  usedRecvNoOPK := (k.val, j.val, oVal) :: stSh.sim.base.usedRecvNoOPK
                  seenKyberBaseKeys := kc.2 }
              have hOpksMap :
                  List.map (fun e => if ((e.1.1 == k.val) && ((e.1.2.1 == j.val) && (e.1.2.2 == oVal))) = true
                    then (e.1, (e.2.1, (e.2.2.1, true))) else e)
                    ((stSh.sim.base.opkEntries.map
                      (Prod.map (fun (u, j', o') => (u, (j', o'))) opkEntryToVal)).take F.K_on) =
                  opks'.map (Prod.map (fun (u, j', o') => (u, (j', o'))) opkEntryToVal) := by
                rw [hOpkTake, List.map_map, List.map_map]
                congr 1; funext ⟨⟨u, j', o'⟩, e⟩
                dsimp only [Function.comp_def, Prod.map, opkEntryToVal]
                have hCond : ((u == k.val) && ((j' == j.val) && (o' == oVal))) =
                    ((u, j', o') == (k.val, j.val, oVal)) := by rw [Bool.eq_iff_iff]; simp
                simp only [hCond]; split_ifs <;> rfl
              have hGrowBase : _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.AGrow
                  stSh.sim { stSh.sim with base := base' } := by
                cases opk <;> dsimp only [base'] <;> simp only [↓reduceIte, Bool.false_eq_true]
                · exact agrow_mk (h7 := by simp) (h8 := hKybLen')
                · exact agrow_mk (h3 := by simp [opks']) (h6 := by simp) (h8 := hKybLen')
              have hBaseAtom' : AuthBaseAtomOnlineBounded (c 0 + 1)
                  (embedVal authStateTy (authStateToVal base')) := by
                rw [AuthBaseAtomOnlineBounded.iff_embedVal]
                cases opk <;> dsimp only [base'] <;> simp only [↓reduceIte, Bool.false_eq_true]
                · exact
                    { principals_le := Nat.le_succ_of_le hBaseOn.principals_le
                      spkBundles_le := Nat.le_succ_of_le hBaseOn.spkBundles_le
                      opkEntries_le := Nat.le_succ_of_le hBaseOn.opkEntries_le
                      sessions_le := Nat.le_succ_of_le hBaseOn.sessions_le
                      usedSendSessions_le := Nat.le_succ_of_le hBaseOn.usedSendSessions_le
                      usedRecvOPK_le := Nat.le_succ_of_le hBaseOn.usedRecvOPK_le
                      usedRecvNoOPK_le := Nat.succ_le_succ hBaseOn.usedRecvNoOPK_le
                      seenKyberBaseKeys_le := by have := hBaseOn.seenKyberBaseKeys_le; simp only [authStateToVal, List.length_map] at this ⊢; omega
                      sentOPKEvents_le := Nat.le_succ_of_le hBaseOn.sentOPKEvents_le
                      sentNoOPKEvents_le := Nat.le_succ_of_le hBaseOn.sentNoOPKEvents_le
                      recvdOPKEvents_le := Nat.le_succ_of_le hBaseOn.recvdOPKEvents_le
                      recvdNoOPKEvents_le := Nat.le_succ_of_le hBaseOn.recvdNoOPKEvents_le
                      advKeys_le := Nat.le_succ_of_le hBaseOn.advKeys_le }
                · exact
                    { principals_le := Nat.le_succ_of_le hBaseOn.principals_le
                      spkBundles_le := Nat.le_succ_of_le hBaseOn.spkBundles_le
                      opkEntries_le := by simpa [authStateToVal, opks'] using Nat.le_succ_of_le hBaseOn.opkEntries_le
                      sessions_le := Nat.le_succ_of_le hBaseOn.sessions_le
                      usedSendSessions_le := Nat.le_succ_of_le hBaseOn.usedSendSessions_le
                      usedRecvOPK_le := Nat.succ_le_succ hBaseOn.usedRecvOPK_le
                      usedRecvNoOPK_le := Nat.le_succ_of_le hBaseOn.usedRecvNoOPK_le
                      seenKyberBaseKeys_le := by have := hBaseOn.seenKyberBaseKeys_le; simp only [authStateToVal, List.length_map] at this ⊢; omega
                      sentOPKEvents_le := Nat.le_succ_of_le hBaseOn.sentOPKEvents_le
                      sentNoOPKEvents_le := Nat.le_succ_of_le hBaseOn.sentNoOPKEvents_le
                      recvdOPKEvents_le := Nat.le_succ_of_le hBaseOn.recvdOPKEvents_le
                      recvdNoOPKEvents_le := Nat.le_succ_of_le hBaseOn.recvdNoOPKEvents_le
                      advKeys_le := Nat.le_succ_of_le hBaseOn.advKeys_le }
              have hSt'Eval : ∀ {Δ' : List (Ty pqSig)}
                  (stV : Var Δ' authStateTy) (kjoV : Var Δ' (.prod .nat (.prod .nat .nat)))
                  (kcV : Var Δ' (.prod .bool (.list (.prod .nat (.prod _root_.SignalPqxdh.LegacyCosted.U32 (.prod _root_.SignalPqxdh.LegacyCosted.U32 (B 32)))))))
                  (ρ' : Env Δ'),
                  ρ'.get stV = authStateToVal stSh.sim.base →
                  ρ'.get kjoV = (k.val, (j.val, oVal)) →
                  ρ'.get kcV = (kc.1, kc.2) →
                  (if opk then
                    stUpd (.var stV)
                      (prin := (Expr.var stV).snd.snd.fst) (spks := (Expr.var stV).snd.snd.snd.fst)
                      (opks := eMap F.K_on (stOpks (.var stV)) fun e =>
                        .ite ((natEq (Expr.var e).fst.fst (Expr.var kjoV.vs).fst).and
                          ((natEq (Expr.var e).fst.snd.fst (Expr.var kjoV.vs).snd.fst).and
                            (natEq (Expr.var e).fst.snd.snd (Expr.var kjoV.vs).snd.snd)))
                          (.pair (.fst (.var e)) (oeUpd (.snd (.var e)) (consumed := .litBool true))) (.var e))
                      (usedO := .listCons (.var kjoV) (stUsedO (.var stV))) (kyb := .snd (.var kcV))
                   else
                    stUpd (.var stV)
                      (prin := (Expr.var stV).snd.snd.fst) (spks := (Expr.var stV).snd.snd.snd.fst)
                      (usedN := .listCons (.var kjoV) (stUsedN (.var stV))) (kyb := .snd (.var kcV))).eval ρ' =
                    authStateToVal base' := by
                intro Δ' stV kjoV kcV ρ' hst hkjo hkc
                cases opk <;> dsimp only [base'] <;>
                  simp only [↓reduceIte, Bool.false_eq_true, eMap, Expr.mapBounded, oeUpd,
                    eval_natEq, stUpd, stOpks, stUsedO, stUsedN, Expr.eval,
                    Env.get_vz, Env.get_vs, hst, hkjo, hkc, authStateToVal, hOpksMap, List.map_cons, hKybId2]
              rw [kyberCheckE_eval_hs]
              swap
              · simpa [Expr.eval, Env.get_vz, Env.get_vs, stKyb, fsBase, fgSimToVal, authStateToVal] using hKybLen
              simp only [Comp.eval, eval_queryPrimC, Expr.eval, Env.get_vz, Env.get_vs,
                fgSimToVal, authStateToVal, liftGdhToSign_bind, bind_assoc]
              refine bind_congr fun canon => bind_congr fun canonEph => ?_
              simp only [hKybId, hBoolOr3]
              by_cases hBadC : (!kc.1 || !canon || !canonEph) = true
              · have hBadC' : (!(checkAndMarkKyberBaseKeySeen stShR.sim.base.seenKyberBaseKeys k.val
                    msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).1 || !canon || !canonEph) = true := hBadC
                have hBadC'' := hBadC; dsimp only [kc] at hBadC''
                simp only [hBadC', hBadC'', ↓reduceIte, aNone, Expr.eval, liftGdhToSign_pure, pure_bind]
                exact hRetNoneR
              · have hBadC' : (!(checkAndMarkKyberBaseKeySeen stShR.sim.base.seenKyberBaseKeys k.val
                    msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).1 || !canon || !canonEph) = false :=
                  Bool.eq_false_iff.mpr hBadC
                have hBadC'' : (!kc.1 || !canon || !canonEph) = false := Bool.eq_false_iff.mpr hBadC
                dsimp only [kc] at hBadC''
                simp only [hBadC', hBadC'', Bool.false_eq_true, ↓reduceIte, spkBundleEntryToVal, Prod.map,
                  liftGdhToSign_bind, bind_assoc]
                refine bind_congr fun ss? => ?_
                cases ss? with
                | none =>
                  simp only [aNone, Expr.eval, liftGdhToSign_pure, pure_bind]
                  exact hRetNoneR
                | some ss =>
                  dsimp only
                  rw [twoSideOptC_eval]
                  simp only [liftGdhToSign_bind, liftGdhToSign_map, bind_assoc, bind_map_left]
                  refine lift_bind_congr_eq (by
                    cases oEntry? with
                    | none => rfl
                    | some oEntry =>
                      simp only [pos4Comp, eCaseOpt, q4, Expr.litBytes, Expr.eval, Env.get_vz, Env.get_vs,
                        Option.map_some]
                      rfl) fun pos4? => ?_
                  unfold fgAuthM5RecvFinishGdh
                  simp only [Comp.eval_letC, comp_eval_bind_eq, Expr.eval, Env.get_vz, Env.get_vs,
                    peIkAPk, sbSpkPk, _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sbPqspkPk,
                    optSnd, eCaseOpt, principalEntryToVal, liftGdhToSign_bind, bind_assoc]
                  rw [findM_matchIdeal_eval (S := S) F.K_on _ _ _ _ _ _ _ (ikBv := kEntry.ikAPk)
                    (spkBv := bEntry.spkPk) (opkBv? := oEntry?.map (·.opkPk))
                    (pqspkBv := bEntry.pqspkPk) (hdrv := msg.hdr)
                    (ideals := stSh.idealSessions) (sRecs := stSh.sendRecs) rfl rfl
                    (by cases oEntry? <;> rfl) rfl rfl rfl hIdealLen]
                  simp only [liftGdhToSign_map, bind_map_left]
                  refine bind_congr fun matched? => ?_
                  simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.firstMsgADE_evalHs,
                    pmPqMsg, comp_eval_caseOpt_eq, Expr.eval, Env.get_vz, Env.get_vs]
                  cases matched? with
                  | some s =>
                    simp only [Option.map_some, comp_eval_bind_eq, eval_queryPrimC,
                      Expr.eval, Env.get_vz, Env.get_vs, iasEphAPk, idealAuthSessionToVal,
                      liftGdhToSign_bind, bind_assoc]
                    refine bind_congr fun pEph1 => bind_congr fun pEph2 => ?_
                    by_cases hEph : (pEph1 != pEph2) = true
                    · have hEph' : (!(pEph1 == pEph2)) = true := by simpa [bne] using hEph
                      simp only [hEph, hEph', ↓reduceIte, Comp.eval, aNone, Expr.eval,
                        Expr.eval_bytesBeq, Env.get_vz, Env.get_vs, liftGdhToSign_pure, pure_bind]
                      exact hRetNoneR
                    · have hEph' : (!(pEph1 == pEph2)) = false := by
                        have := Bool.eq_false_iff.mpr hEph; simpa [bne] using this
                      simp only [hEph, hEph', Bool.false_eq_true, ↓reduceIte, Comp.eval, Expr.eval,
                        Expr.eval_bytesBeq, eval_queryPrimC, Env.get_vz, Env.get_vs, iasDrKey,
                        liftGdhToSign_bind, bind_assoc]
                      refine bind_congr fun spqr? => ?_
                      cases spqr? with
                      | none =>
                        simp only [aNone, Expr.eval, liftGdhToSign_pure, pure_bind]
                        exact hRetNoneR
                      | some spqr =>
                        rcases spqr with ⟨_pqrStB, spqrSalt?⟩
                        simp only [Expr.eval, Expr.boolAnd, sameSaltKeyE_eval, iasAdG, iasAeadCtG, iasSpqrSalt?,
                          Env.get_vz, Env.get_vs]
                        by_cases hOkM : (sameSaltKey spqrSalt? s.spqrSalt? &&
                            firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg == s.ad &&
                            msg.aeadCt == s.aeadCt) = true
                        · simp only [hOkM, ↓reduceIte, Comp.eval_liftChal]
                          rw [findHonestC_kon_eval S b _ _ _ stSh.sim.base
                            (by simp only [Ext.step_wk, Ext.refl_wk, Env.get_vz, Env.get_vs, authStateToVal, hKybId]) hPrinLen]
                          simp only [embedPrim_map_gdh, bind_map_left, liftGdhToSign_bind, bind_assoc]
                          refine bind_congr fun senderP? => ?_
                          simp only [Comp.eval_letC, Comp.eval, Expr.eval, Env.get_vz, Env.get_vs,
                            liftGdhToSign_pure, pure_bind]
                          let sim' : FgAuthSimState S := { simR with base := base' }
                          let stSh' : FgAuthM5RecvSimState S := { stShR with sim := sim' }
                          have hStateInv : ∀ (r1 : authRespTy.denote) (sVal : fgSimTy.denote),
                              sVal = fgSimToVal sim' →
                              RecvSimInv S b U V uIdx bIdx (bumpPred (authSimPred S) c t)
                                (wrapA (r1, (sVal, (projVal (.list seqFgEntryTy) (auxFgSess stAtom.1.2),
                                  (auxFgCtr stAtom.1.2, (projVal (.list seqRootEntryTy) (auxFgRootSess stAtom.1.2),
                                    auxFgRootCtr stAtom.1.2)))))).2 stSh' := fun r1 sVal hEq => by
                            subst hEq
                            exact recvSimInv_online_upd t hon hroom hInv rfl rfl rfl rfl hInv.extra_eq rfl rfl rfl
                              hBaseAtom' hRespLen' hGrowBase (by rw [hAuxPres])
                              (by rw [hAuxPres]; exact hInv.fgShadow_mono)
                              (by rw [hAuxPres]; exact hInv.rootShadow_mono)
                              (Nat.le_succ_of_le hInv.ideal_len) (Nat.le_succ_of_le hInv.sendRecs_len)
                          cases senderP? with
                          | none =>
                            simp only [Option.map_none, liftGdhToSign_pure, pure_bind]
                            refine hK _ (.recvUnfreshResp s.drKey s.rk1 s.ck1_1 s.msgPlain, stSh') ?_
                              (hStateInv _ _ ?_)
                            · rw [hWrapFst]
                              convert rdec_embed_authResp S t (.recvUnfreshResp s.drKey s.rk1 s.ck1_1 s.msgPlain) using 2
                              simp [authRespToVal, Expr.eval, aRecvUnfresh, iasRk1, iasCk1_1, iasMsgPlainWireG,
                                  iasMsgPlainG]
                              rfl
                            · rw [hSt'Eval _ _ _ _ (by simp only [Env.get_vz, Env.get_vs, authStateToVal, hKybId]) rfl rfl]; rfl
                          | some sp =>
                            simp only [Option.map_some, liftGdhToSign_pure, pure_bind]
                            refine hK _ (.recvHonestResp, stSh') ?_ (hStateInv _ _ ?_)
                            · rw [hWrapFst]
                              convert rdec_embed_authResp S t .recvHonestResp using 2
                              simp [authRespToVal, Expr.eval, aRecvHonest]
                            · rw [hSt'Eval _ _ _ _ (by simp only [Env.get_vz, Env.get_vs, authStateToVal, hKybId]) rfl rfl]; rfl
                        · simp only [hOkM, Bool.false_eq_true, ↓reduceIte, aNone, Expr.eval, liftGdhToSign_pure,
                              pure_bind]
                          exact hRetNoneR
                  | none =>
                    simp only [Option.map_none, comp_eval_bind_eq]
                    rw [twoSideC_eval]
                    simp only [q4, Expr.litBytes, Expr.eval, Env.get_vz, Env.get_vs, sbSpkSk, peSecIKA0,
                      bind_map_left, liftGdhToSign_bind, bind_assoc]
                    refine bind_congr fun p1 => ?_
                    rw [twoSideC_eval]
                    simp only [Expr.eval, Env.get_vz, Env.get_vs, liftGdhToSign_map, bind_map_left]
                    refine bind_congr fun p2 => ?_
                    rw [twoSideC_eval]
                    simp only [Expr.eval, Env.get_vz, Env.get_vs, liftGdhToSign_map, bind_map_left]
                    refine bind_congr fun p3 => ?_
                    simp only [Comp.eval_letC, comp_eval_bind_eq, Expr.eval, Env.get_vz, Env.get_vs,
                      liftGdhToSign_bind, bind_assoc]
                    refine patchWithShadowC_couple_sign (S := S) (b := b) (nOn := c 0) (nRo := c 1)
                      _ _ _ _ _ (auxFgRoAvl stAtom.1.2) p1 p2 p3 pos4? ss stSh.sim.fgL rfl rfl hOnBnd.2.1
                      (by simpa [fsL, saFgSess, saFgCtr, fgSimToVal, simR, Expr.eval, Env.get_vz, Env.get_vs]
                        using hInv.fgShadow_embed)
                      _ _ fun drA drS hDkEq hFgLEq hFgSh' hFgLen => ?_
                    rw [twoSideC_eval]
                    simp only [Expr.eval, Env.get_vz, Env.get_vs, liftGdhToSign_map, bind_map_left]
                    refine bind_congr fun posR => ?_
                    refine rootPatchWithShadowC_couple_sign (S := S) (b := b) (nOn := c 0) (nRoot := c 2)
                      _ _ _ _ _ _ (auxFgRootRoAvl stAtom.1.2) drS.1.rootKey posR stSh.sim.fgRootL
                      (by simp [Expr.eval, hDkEq]) rfl rfl hOnBnd.2.2.1
                      (by simpa [fsRootL, saRootSess, saRootCtr, fgSimToVal, simR, Expr.eval, Env.get_vz, Env.get_vs]
                        using hInv.rootShadow_embed)
                      _ _ fun rkA rkS hRkEq hRtLEq hRtSh' hRtLen => ?_
                    let simP : FgAuthSimState S := { simR with fgL := drS.2, fgRootL := rkS.2 }
                    let stShP : FgAuthM5RecvSimState S := { stShR with sim := simP }
                    have hAuxP : ∀ (r1 : authRespTy.denote) (sV : fgSimTy.denote),
                        (wrapA (r1, (sV, (drA.2.2.1, (drA.2.2.2, rkA.2.2))))).2.1.2 =
                          (embedVal (.list seqFgEntryTy) drA.2.2.1, drA.2.2.2, auxFgRoAvl stAtom.1.2,
                            embedVal (.list seqRootEntryTy) rkA.2.2.1, rkA.2.2.2, auxFgRootRoAvl stAtom.1.2,
                            auxRawAvl stAtom.1.2) := fun _ _ => by
                      rcases stAtom with ⟨⟨_, ⟨fgS, fgC, fgAvl, rtS, rtC, rtAvl, rawAvl⟩⟩, _⟩; rfl
                    have hRetNoneP : kA (wrapA (authRespToVal .noneResp,
                        (fgSimToVal simP, (drA.2.2.1, (drA.2.2.2, rkA.2.2))))) = kS (.noneResp, stShP) :=
                      hK _ _ (rdec_embed_authResp S t .noneResp)
                        (recvSimInv_online_upd t hon hroom hInv rfl rfl rfl rfl hInv.extra_eq rfl rfl rfl
                          hInv.base_online_succ hRespLen' agrow_mk (by rw [hAuxP])
                          (by rw [hAuxP]; simpa only [stShP, simP, auxFgRoAvl, auxFgSess, auxFgCtr, ← hFgLEq] using hFgSh')
                          (by rw [hAuxP]; simpa only [stShP, simP, auxFgRootRoAvl, auxFgRootSess, auxFgRootCtr, ← hRtLEq] using hRtSh')
                          (Nat.le_succ_of_le hInv.ideal_len) (Nat.le_succ_of_le hInv.sendRecs_len))
                    simp only [Comp.eval_liftChal]
                    rw [findHonestC_kon_eval S b _ _ _ stSh.sim.base
                      (by simp only [Ext.step_wk, Ext.refl_wk, Env.get_vz, Env.get_vs, authStateToVal, hKybId]) hPrinLen]
                    simp only [embedPrim_map_gdh, liftGdhToSign_map, bind_map_left]
                    refine bind_congr fun senderP? => ?_
                    rw [comp_eval_iteC_of_eq (v := senderP?.any (fun p => !p.2.corrupted)) _ _ _ _
                      (by rcases senderP? with _ | ⟨_, sE⟩ <;> rfl)]
                    refine lift_ite_bind_congr_bool (by rcases senderP? with _ | ⟨_, sE⟩ <;> rfl)
                      (fun _ => by
                        simp only [Comp.eval, aNone, Expr.eval, Env.get_vz, Env.get_vs, liftGdhToSign_pure, pure_bind]
                        convert hRetNoneP using 2
                        simp only [authRespToVal, _root_.SignalPqxdh.LegacyCosted.authRenc,
                          fgSimToVal, simP, simR, authStateToVal, hFgLEq, hRtLEq])
                      (fun _ => ?_)
                    · unfold fgAuthM5RecvFinishNonIdealGdh
                      simp only [comp_eval_bind_eq, eval_queryPrimC, Expr.eval, Env.get_vz, Env.get_vs,
                        liftGdhToSign_bind, bind_assoc]
                      rw [hRkEq, hDkEq]
                      refine bind_congr fun mkSeed => bind_congr fun ck1_1 => bind_congr fun spqr? => ?_
                      cases spqr? with
                      | none =>
                        simp only [Comp.eval, aNone, Expr.eval, Env.get_vz, Env.get_vs, liftGdhToSign_pure, pure_bind]
                        convert hRetNoneP using 2
                        simp only [authRespToVal, _root_.SignalPqxdh.LegacyCosted.authRenc,
                          fgSimToVal, simP, simR, authStateToVal, hFgLEq, hRtLEq]
                      | some spqr =>
                        rcases spqr with ⟨_pqrStB, spqrSalt?⟩
                        simp only [Comp.eval, eval_queryPrimC, Expr.eval, Env.get_vz, Env.get_vs,
                          _root_.SignalPqxdh.LegacyCosted.PTag.dec, liftGdhToSign_bind, bind_map_left, bind_assoc]
                        refine bind_congr fun mk => bind_congr fun pt? => ?_
                        cases pt? with
                        | none =>
                          simp only [aNone, Expr.eval, liftGdhToSign_pure, pure_bind]
                          convert hRetNoneP using 2
                          simp only [authRespToVal, _root_.SignalPqxdh.LegacyCosted.authRenc,
                            fgSimToVal, simP, simR, authStateToVal, hFgLEq, hRtLEq]
                        | some pt =>
                          simp only [Comp.eval_letC, Comp.eval, Expr.eval, Expr.boolAnd, Env.get_vz, Env.get_vs,
                            liftGdhToSign_pure, pure_bind]
                          let sim' : FgAuthSimState S := { simP with base := base' }
                          let stSh' : FgAuthM5RecvSimState S := { stShP with sim := sim' }
                          have hStateInv : ∀ (r1 : authRespTy.denote) (sVal : fgSimTy.denote),
                              sVal = fgSimToVal sim' →
                              RecvSimInv S b U V uIdx bIdx (bumpPred (authSimPred S) c t)
                                (wrapA (r1, (sVal, (drA.2.2.1, (drA.2.2.2, rkA.2.2))))).2 stSh' :=
                                  fun r1 sVal hEq => by
                            subst hEq
                            exact recvSimInv_online_upd t hon hroom hInv rfl rfl rfl rfl hInv.extra_eq rfl rfl rfl
                              hBaseAtom' hRespLen' hGrowBase (by rw [hAuxP])
                              (by rw [hAuxP]; simpa only [stSh', sim', simP, auxFgRoAvl, auxFgSess, auxFgCtr, ← hFgLEq] using hFgSh')
                              (by rw [hAuxP]; simpa only [stSh', sim', simP, auxFgRootRoAvl, auxFgRootSess, auxFgRootCtr, ← hRtLEq] using hRtSh')
                              (Nat.le_succ_of_le hInv.ideal_len) (Nat.le_succ_of_le hInv.sendRecs_len)
                          cases senderP? with
                          | none =>
                            simp only [Option.map_none, liftGdhToSign_pure, pure_bind]
                            refine hK _ (.recvUnfreshResp drS.1 rkS.1.1 ck1_1 pt, stSh') ?_
                              (hStateInv _ _ ?_)
                            · rw [hWrapFst]
                              convert rdec_embed_authResp S t (.recvUnfreshResp drS.1 rkS.1.1 ck1_1 pt) using 2
                              simp [hDkEq, hRkEq, drKeyToVal, authRespToVal, Expr.eval, aRecvUnfresh]
                            · rw [hSt'Eval _ _ _ _ (by simp only [Env.get_vz, Env.get_vs, authStateToVal, hKybId]) rfl rfl]
                              simp only [fgSimToVal, sim', simP, simR, hFgLEq, hRtLEq]
                          | some sp =>
                            simp only [Option.map_some, liftGdhToSign_pure, pure_bind]
                            refine hK _ (.recvHonestResp, stSh') ?_ (hStateInv _ _ ?_)
                            · rw [hWrapFst]
                              convert rdec_embed_authResp S t .recvHonestResp using 2
                              simp [authRespToVal, Expr.eval, aRecvHonest]
                            · rw [hSt'Eval _ _ _ _ (by simp only [Env.get_vz, Env.get_vs, authStateToVal, hKybId]) rfl rfl]
                              simp only [fgSimToVal, sim', simP, simR, hFgLEq, hRtLEq]

private theorem recvHandle_recv_sim {S : Setup} {b : QueryBudget} {U V : Bytes}
    {uIdx bIdx : ℕ} {c : Fin 4 → ℕ} {stAtom : a1g2RecvShadowStTy.denote}
    {stSh : FgAuthM5RecvSimState S} (opk : Bool)
    (k : Fin S.N_id) (j : Fin S.N_recv)
    (o : if opk then Fin S.N_opk else Fin S.N_no_opk) (msg : PreKeyMsg)
    (hroom : ∀ idx, authSimPred S idx (match opk, o with
      | true, o => .recvOPK k j o msg | false, l => .recvNoOPK k j l msg) →
      c idx + 1 ≤ authSimBounds b idx)
    (hInv : RecvSimInv S b U V uIdx bIdx c stAtom stSh)
    {β : Type}
    (kA : authRespAtomicTy.denote × a1g2RecvShadowStTy.denote → OracleComp GdhSignSimSpec β)
    (kS : AuthResponse × FgAuthM5RecvSimState S → OracleComp GdhSignSimSpec β)
    (hK : ∀ pA pS, (authCodec S).rdec (match opk, o with
        | true, o => .recvOPK k j o msg | false, l => .recvNoOPK k j l msg) pA.1 = pS.1 →
      RecvSimInv S b U V uIdx bIdx
        (bumpPred (authSimPred S) c (match opk, o with
          | true, o => .recvOPK k j o msg | false, l => .recvNoOPK k j l msg))
        pA.2 pS.2 →
      kA pA = kS pS) :
    ((a1g2RecvKindProg S b).handle.eval
        (.cons stAtom (.cons ((authCodec S).qenc
          (match opk, o with | true, o => .recvOPK k j o msg | false, l => .recvNoOPK k j l msg)) .nil)) >>= kA) =
      (fgAuthM5RecvStepHalt uIdx bIdx S b.q_total U V
        (match opk, o with | true, o => .recvOPK k j o msg | false, l => .recvNoOPK k j l msg)
        stSh >>= kS) := by
  let F := AuthKindFuels.ofBudget S b
  cases opk
  all_goals
    dsimp only at o hroom hK ⊢
    let t : AuthQuery S := by first | exact AuthQuery.recvOPK k j o msg | exact AuthQuery.recvNoOPK k j o msg
    have hDisp := dispatchAuthQ_eval_qenc .v1
      (.cons stAtom (.cons ((authCodec S).qenc t) .nil)) t rfl
      (a1gRecvLiftA1gArm (a1gArm_initPrin F)) (a1gRecvLiftA1gArm (a1gArm_corrupt F))
      (a1gRecvLiftA1gArm (a1gArm_genSPK F)) (a1gRecvLiftA1gArm (a1gArm_genOPK F))
      (a1gRecvArm_send S F true) (a1gRecvArm_send S F false)
      (a1gRecvArm_recv S F true) (a1gRecvArm_recv S F false)
      (a1gRecvLiftA1gArm (a1gArm_roQuery F)) (a1gRecvLiftA1gArm (a1gArm_roRootQuery F))
      (a1gRecvLiftA1gArm (a1gArm_revealDh F)) (a1gRecvLiftA1gArm (a1gArm_registerKey F))
    change (a1g2RecvKindHandle S b).eval (.cons stAtom (.cons ((authCodec S).qenc t) .nil)) >>= kA =
      fgAuthM5RecvStepHalt uIdx bIdx S b.q_total U V t stSh >>= kS
    unfold a1g2RecvKindHandle
    rw [hDisp]
    dsimp only [t, dispatchAuthQEval, authCodec, _root_.SignalPqxdh.Costed.authQenc, a1gRecvArm_recv]
    let xVal : authRecvQAtomicTy.denote := (k.val, (j.val, (o.val, preKeyMsgV msg)))
    let ρ : Env [authRecvQAtomicTy, a1g2RecvShadowStTy, authQueryAtomicTy] :=
      .cons xVal (.cons stAtom (.cons ((authCodec S).qenc t) .nil))
    have hGuard : (a1gHaltGuard2E F.K_on (.fst (.fst (.fst (.fst .v1)))) (.snd (.fst (.fst (.fst .v1))))).eval ρ =
        isTargetPrinCorrupted uIdx stSh.sim :=
      a1gHaltGuard2E_eval_corrupted _ _ ρ hInv.pa_eq hInv.sim_eq hInv.shadow_inv
    simp only [Comp.eval]
    erw [hGuard]
    unfold fgAuthM5RecvStepHalt
    by_cases hCorr : isTargetPrinCorrupted uIdx stSh.sim = true
    · simp only [hCorr, ↓reduceIte, Expr.eval, aNoneAtomicE, Expr.v1, Env.get, pure_bind]
      exact hK (Sum.inl (), stAtom) (.noneResp, stSh) rfl (hInv.bump_unchanged t hroom)
    · simp only [hCorr, Bool.false_eq_true, ↓reduceIte, bind_assoc]
      rw [liftGdh1_eval]
      simp only [bind_map_left]
      have hProjArg :
          projVal (.prod fgSimTy (.prod sessAuxLegTy (.prod m5RecvExtraTy
            _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.recvQTy)))
            ((Expr.pair (.snd (.fst (.fst (.fst .v1))))
              (.pair (auxSessSliceE (.snd (.fst .v1))) (.pair (.snd .v1) .v0))).eval ρ) =
          (fgSimToVal stSh.sim,
            ((projVal (.list seqFgEntryTy) (auxFgSess stAtom.1.2),
              (auxFgCtr stAtom.1.2,
                (projVal (.list seqRootEntryTy) (auxFgRootSess stAtom.1.2), auxFgRootCtr stAtom.1.2))),
              ((stSh.idealSessions.map idealAuthSessionToVal, stSh.sendRecs),
                (k.val, (j.val, (o.val, preKeyMsgToVal msg)))))) := by
        have hMsgEq : projVal _root_.SignalPqxdh.Security.ReductionDsl.preKeyMsgTy (preKeyMsgV msg) =
            preKeyMsgToVal msg := by
          rcases msg with ⟨⟨_, _, _, _ | _, _, _⟩, _, _, _⟩ <;> rfl
        exact Prod.ext hInv.sim_eq (Prod.ext rfl (Prod.ext hInv.extra_eq
          (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl hMsgEq)))))
      erw [hProjArg]
      dsimp only [fgAuthM5RecvStep]
      first | rw [← fgAuthM5RecvUnifGdh_true] | rw [← fgAuthM5RecvUnifGdh_false]
      refine (bind_congr fun a => ?_).trans
        (recvHandle_recv_leg_sim (S := S) (b := b) _ t k j o.val msg trivial hroom hInv kA kS hK)
      simp only [pure_bind]
      exact congrArg kA (by
        rcases stAtom with ⟨⟨_, ⟨_, _, _, _, _, _, _⟩⟩, _⟩; rfl)
/-! ## Unified handler step and extractor evaluation -/

private theorem recvHandle_step_sim {S : Setup} {b : QueryBudget} {U V : Bytes}
    {uIdx bIdx : ℕ} {c : Fin 4 → ℕ} {stAtom : a1g2RecvShadowStTy.denote}
    {stSh : FgAuthM5RecvSimState S} (t : AuthQuery S)
    (hc : ∀ j, c j ≤ authSimBounds b j)
    (hroom : ∀ j, authSimPred S j t → c j + 1 ≤ authSimBounds b j)
    (hInv : RecvSimInv S b U V uIdx bIdx c stAtom stSh)
    {β : Type}
    (kA : authRespAtomicTy.denote × a1g2RecvShadowStTy.denote → OracleComp GdhSignSimSpec β)
    (kS : AuthResponse × FgAuthM5RecvSimState S → OracleComp GdhSignSimSpec β)
    (hK : ∀ pA pS, (authCodec S).rdec t pA.1 = pS.1 →
      RecvSimInv S b U V uIdx bIdx (bumpPred (authSimPred S) c t) pA.2 pS.2 →
      kA pA = kS pS) :
    ((a1g2RecvKindProg S b).handle.eval (.cons stAtom (.cons ((authCodec S).qenc t) .nil)) >>= kA) =
      (fgAuthM5RecvStepHalt uIdx bIdx S b.q_total U V t stSh >>= kS) := by
  cases t with
  | sendOPK u i bu m0 m1 =>
    exact recvHandle_send_sim true u i bu m0 m1 hroom hInv kA kS hK
  | sendNoOPK u i bu m0 m1 =>
    exact recvHandle_send_sim false u i bu m0 m1 hroom hInv kA kS hK
  | recvOPK k j o msg =>
    exact recvHandle_recv_sim true k j o msg hroom hInv kA kS hK
  | recvNoOPK k j l msg =>
    exact recvHandle_recv_sim false k j l msg hroom hInv kA kS hK
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _
  | roQuery _ | roRootQuery _ _ | revealDhSecrets | registerKey _ =>
    exact recvHandle_nonSess_sim _ (fun _ _ _ _ _ => by simp) (fun _ _ _ _ _ => by simp)
      (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp) hc hroom hInv kA kS hK

private theorem a1g2RecvKindFinish_eval_eq {S : Setup} {b : QueryBudget} {U V : Bytes}
    {uIdx bIdx : ℕ} {c : Fin 4 → ℕ} {stAtom : a1g2RecvShadowStTy.denote}
    {stSh : FgAuthM5RecvSimState S} (a : Bool)
    (hInv : RecvSimInv S b U V uIdx bIdx c stAtom stSh) :
    (a1g2RecvKindProg S b).finish.eval (.cons stAtom (.cons a .nil)) =
      liftGdhToSign (extractCdhFromAuthM5Recv S b.q_total U V stSh) := by
  let F := AuthKindFuels.ofBudget S b
  have hKonEq : F.K_on = F.M_on := AuthKindFuels.K_on_eq_M_on S b
  have hOnLe : c 0 ≤ F.K_on := by
    have := hInv.shadow_inv.counter_inv.on_le; dsimp only [F, AuthKindFuels.ofBudget]; omega
  have hRoLe : c 1 ≤ F.M_off := by
    have := hInv.shadow_inv.counter_inv.ro_le; dsimp only [F, AuthKindFuels.ofBudget]; omega
  have hKonQt : F.K_on ≤ b.q_total := AuthKindFuels.K_on_le_q_total S b
  have hOffQt : F.M_off ≤ b.q_total := Nat.min_le_right _ _
  have hBaseOn := hInv.base_online_val
  have hPrinLen : stSh.sim.base.principals.length ≤ F.K_on := by
    have := hBaseOn.principals_le; simp only [authStateToVal, List.length_map] at this; omega
  have hSpkLen : stSh.sim.base.spkBundles.length ≤ F.K_on := by
    have := hBaseOn.spkBundles_le; simp only [authStateToVal, List.length_map] at this; omega
  have hPowsLen : stSh.sim.advKeyPows.length ≤ F.K_on := by have := hInv.pows_len; omega
  have hLogLen : stSh.sim.advRoLog.length ≤ F.M_off := by have := hInv.log_len; omega
  have hSendRecsLen : stSh.sendRecs.length ≤ F.K_on := by have := hInv.sendRecs_len; omega
  have hRespLen : stSh.sim.respRecs.length ≤ F.K_on := by have := hInv.resp_len; omega
  change (a1g2RecvKindFinish S b).eval (.cons stAtom (.cons a .nil)) = _
  unfold a1g2RecvKindFinish
  rw [liftGdh1_eval]
  have hid : (embedVal (B 32) : Bytes → Bytes) = id := rfl
  rw [hid, id_map]
  refine congrArg liftGdhToSign ?_
  have hArg : projVal (.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.gs2Ty (.list (.prod .nat (B 32))))
      ((Expr.pair (O := pqAtomicOps) (.fst (.fst (.fst .v0))) (.snd (.snd .v0))).eval
        (.cons stAtom (.cons a .nil) : Env [a1g2RecvShadowStTy, .bool])) =
      ((pa2Val S U V true uIdx bIdx, fgSimToVal stSh.sim), stSh.sendRecs) := by
    have hSRecs : projVal (.list (.prod .nat (B 32))) stAtom.2.2 = stSh.sendRecs :=
      congrArg Prod.snd hInv.extra_eq
    change ((projVal a1gParams2Ty stAtom.1.1.1.1, projVal fgSimTy stAtom.1.1.1.2),
      projVal (.list (.prod .nat (B 32))) stAtom.2.2) = _
    exact Prod.ext (Prod.ext hInv.pa_eq hInv.sim_eq) hSRecs
  rw [hArg]
  change (fgExtractM5RecvK S F).eval _ = _
  simp only [fgExtractM5RecvK, extractCdhFromAuthM5Recv, letV, bindV, caseOptV, eFind,
    Expr.findBounded, Comp.eval_letC, Comp.eval, eval_queryPrimC, v, Expr.eval,
    Expr.eval_bytesBeq, Ext.step_wk, Ext.refl_wk, Env.get_vz, Env.get_vs,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.PTag.dec_pow8,
    _root_.SignalPqxdh.LegacyCosted.PTag.enc, id_map, pa2U, pa2V, pa2Val, fsPows, fgSimToVal]
  refine bind_congr fun powU => ?_
  have hPowsTake1 : stSh.sim.advKeyPows.take F.K_on = stSh.sim.advKeyPows :=
    List.take_of_length_le hPowsLen
  have hPowsTake2 : stSh.sim.advKeyPows.take b.q_total = stSh.sim.advKeyPows :=
    List.take_of_length_le (hPowsLen.trans hKonQt)
  rw [hPowsTake1, hPowsTake2]
  cases hHit : stSh.sim.advKeyPows.find? (fun e => e.2 == powU) with
  | some hit =>
    simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.PTag.dec_x25519,
      _root_.SignalPqxdh.LegacyCosted.PTag.enc, id_map]
    rfl
  | none =>
    -- Clause 2: `logScan2C F.M_off`
    have hLogTake1 : stSh.sim.advRoLog.take F.M_off = stSh.sim.advRoLog :=
      List.take_of_length_le hLogLen
    have hLogTake2 : stSh.sim.advRoLog.take b.q_total = stSh.sim.advRoLog :=
      List.take_of_length_le (hLogLen.trans hOffQt)
    simp only [logScan2C, findMV, eMap, Expr.mapBounded, Comp.findBoundedM, Comp.eval, Expr.eval,
      Ext.step_wk, Ext.refl_wk, Env.get_vz, Env.get_vs, v, fsLog,
      hLogTake1, hLogTake2, List.take_of_length_le (by simpa using hLogLen : (List.map _ _).length ≤ F.M_off),
      agFindML_eq_findMGdh, slice32, _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.eval_queryDdh,
      Expr.eval_bytesTakeK, Expr.eval_bytesDrop, pa2U, pa2V]
    refine bind_congr fun f1 => ?_
    cases f1 with
    | some z => rfl
    | none =>
      -- Clause 3: `spkPows` + `sendRecs`
      have hMdhEq : F.M_dh = min F.K_on S.N_dh := (AuthKindFuels.min_K_on_N_dh S b).symm
      have hSpkTake : (stSh.sim.base.spkBundles.map (Prod.map id spkBundleEntryToVal)).take F.M_dh =
          (stSh.sim.base.spkBundles.take S.N_dh).map (Prod.map id spkBundleEntryToVal) := by
        rw [hMdhEq, take_min_left_eq _ (by simpa using hSpkLen), List.map_take]
      simp only [mapMV, Comp.mapBoundedM, Comp.eval, Expr.eval, Env.get_vz, Env.get_vs,
        stSpks, fsBase, authStateToVal, hSpkTake]
      refine Eq.trans (congrFun (congrArg (· >>= ·) ?_) _)
        (bind_congr_of_forall_mem_support _ fun spkPows hSpkPowsMem => ?_)
      · rw [agSpkPows_eq]
        simp only [eval_queryPrimC, Expr.eval, sbSpkPk,
          _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.PTag.dec_pow8,
          _root_.SignalPqxdh.LegacyCosted.PTag.enc, id_map, Env.get_vz]
        rfl
      have hSpkPowsLen : spkPows.length ≤ F.M_dh := by
        rw [agSpkPows_eq] at hSpkPowsMem
        have hL := agMemSupport_mapML_length _ _ spkPows hSpkPowsMem
        rw [List.length_map, List.length_take] at hL
        rw [hMdhEq]; omega
      have hSendRecsTake : stSh.sendRecs.take F.M_dh = stSh.sendRecs.take S.N_dh := by
        rw [hMdhEq, take_min_left_eq _ hSendRecsLen]
      have hPrinTake : (stSh.sim.base.principals.map (Prod.map id principalEntryToVal)).take F.K_on =
          stSh.sim.base.principals.map (Prod.map id principalEntryToVal) :=
        List.take_of_length_le (by simpa using hPrinLen)
      simp only [findMap2C, foldMV, Comp.foldBoundedM, Comp.eval, Expr.eval, Ext.step_wk, Ext.refl_wk,
        Env.get_vz, Env.get_vs, v, hSendRecsTake]
      refine Eq.trans (congrFun (congrArg (· >>= ·) ?_) _) (bind_congr fun f2 => ?_)
      · have hId : stSh.sendRecs.take S.N_dh = (stSh.sendRecs.take S.N_dh).map id := by simp
        conv_lhs => rw [hId]
        apply _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.agFoldML_findMap_map id
          (initSendRecDh1CandWithPowsGdh stSh.sim.base.principals spkPows stSh.sim.advKeyPows) U V
        · intro rec
          simp only [caseOptV, bindV, letV, eCaseOpt, eFind, initSendRecDh1CandK,
            initSendRecDh1CandWithPowsGdh, Expr.findBounded, Comp.eval_letC, Comp.eval,
            eval_queryPrimC, Expr.eval, Env.get_vz, Env.get_vs, Ext.step_wk, Ext.refl_wk, v,
            stPrin, fsBase, fsPows, peIkAPk,
            List.take_of_length_le hSpkPowsLen, hPowsTake1, hPrinTake,
            lookupAuthSpkSkFromPows, lookupSenderIkPk, bytesEmpty, Expr.eval_litBytes,
            pa2U, pa2V,
            _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.PTag.dec_pow8,
            _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.PTag.dec_x25519,
            _root_.SignalPqxdh.LegacyCosted.PTag.enc, id_map, eval_natEq, Expr.eval_bytesBeq,
            _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.eval_queryDdh,
            bind_assoc]
          refine bind_congr fun w => ?_
          refine Eq.trans (congrFun (congrArg (· >>= ·) (x25519_congr ?_ ?_)) _) rfl
          · have hFindSpk : spkPows.find? (fun e => !(e.1 == []) && (e.2 == w)) =
                spkPows.find? (fun (sk, wB) => !sk.isEmpty && wB == w) := by
              congr 1; funext ⟨sk, wB⟩; cases sk <;> simp
            rw [hFindSpk]
            cases spkPows.find? (fun (sk, wB) => !sk.isEmpty && wB == w) <;>
              cases stSh.sim.advKeyPows.find? (fun (_, wPk) => wPk == w) <;> rfl
          · rw [List.find?_map]
            simp only [Function.comp_def, Prod.map, id_eq]
            cases stSh.sim.base.principals.find? (fun (idx, _) => idx == rec.1) <;> rfl
        · intro _ _; rfl
      cases f2 with
      | some z => rfl
      | none =>
        -- Clause 4: `respRecs`
        have hMsessEq : F.M_sess = min F.K_on S.N_sess_tot := by
          change min F.M_on S.N_sess_tot = min F.K_on S.N_sess_tot; rw [hKonEq]
        have hRespTake : (stSh.sim.respRecs.map _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.respRecToVal).take F.M_sess =
            (stSh.sim.respRecs.take S.N_sess_tot).map _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.respRecToVal := by
          rw [hMsessEq, take_min_left_eq _ (by simpa using hRespLen), List.map_take]
        simp only [hRespTake]
        refine Eq.trans (congrFun (congrArg (· >>= ·) ?_) _) (bind_congr fun f3 => ?_)
        · apply _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.agFoldML_findMap_map
            _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.respRecToVal
            (respAuthDh1CandGdh S stSh.sim.base.spkBundles) U V
          · intro r
            have hSpkTake' : (stSh.sim.base.spkBundles.map (Prod.map id spkBundleEntryToVal)).take
                (min F.K_on S.N_dh) =
                (stSh.sim.base.spkBundles.take S.N_dh).map (Prod.map id spkBundleEntryToVal) := by
              rw [take_min_left_eq _ (by simpa using hSpkLen), List.map_take]
            have hFindS : ((stSh.sim.base.spkBundles.take S.N_dh).map (Prod.map id spkBundleEntryToVal)).find?
                (fun e => (e.1.1 == r.bKey.1) && (e.1.2 == r.bKey.2)) =
                ((stSh.sim.base.spkBundles.take S.N_dh).find? (fun x => x.1.1 == r.bKey.1 && x.1.2 == r.bKey.2)).map
                  (Prod.map id spkBundleEntryToVal) := by
              rw [List.find?_map]; congr 1
            simp only [caseOptV, bindV, respCand2C, eCaseOpt, eFind, Expr.findBounded, eval_queryPrimC,
              Comp.eval, Expr.eval, Env.get_vz, Env.get_vs, Ext.step_wk, Ext.refl_wk, v,
              stSpks, fsBase, sbSpkSk, nat2Eq, Expr.eval_litBytes,
              _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.respRecToVal,
              respAuthDh1CandGdh, agRespCand_eq, pa2U, pa2V,
              _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.PTag.dec_x25519,
              _root_.SignalPqxdh.LegacyCosted.PTag.enc, id_map,
              _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.eval_queryDdh]
            refine Eq.trans (congrFun (congrArg (· >>= ·) (x25519_congr ?_ rfl)) _) rfl
            simp only [eval_natEq, Expr.eval, Env.get_vz, Env.get_vs, hSpkTake', hFindS]
            cases (stSh.sim.base.spkBundles.take S.N_dh).find? (fun x => x.1.1 == r.bKey.1 && x.1.2 == r.bKey.2) <;>
              rfl
          · intro _ _; rfl
        cases f3 <;> rfl

/-! ## Whole-run induction and initializer decomposition -/

private theorem run_eq_of_recvSimInv (S : Setup) (b : QueryBudget) (U V : Bytes) (uIdx bIdx : ℕ)
    {α : Type} (oa : OracleComp (unifSpec + authSpec S) α)
    (c : Fin 4 → ℕ)
    (hc : ∀ j, c j ≤ authSimBounds b j)
    (hB : ∀ j, oa.IsQueryBoundP (isGamePred (G := authSpec S) (authSimPred S j))
      (authSimBounds b j - c j))
    (stAtom : a1g2RecvShadowStTy.denote) (stSh : FgAuthM5RecvSimState S)
    (hInv : RecvSimInv S b U V uIdx bIdx c stAtom stSh)
    (fAtom : α × a1g2RecvShadowStTy.denote → OracleComp GdhSignSimSpec Bytes)
    (fSh : α × FgAuthM5RecvSimState S → OracleComp GdhSignSimSpec Bytes)
    (hFin : ∀ (a : α) (c' : Fin 4 → ℕ) (sA : a1g2RecvShadowStTy.denote) (sS : FgAuthM5RecvSimState S),
      RecvSimInv S b U V uIdx bIdx c' sA sS → fAtom (a, sA) = fSh (a, sS)) :
    ((simulateQ (handlerImpl (C := authCodec S) (a1g2RecvKindProg S b).handle) oa).run stAtom >>= fAtom) =
      (runWithGdhSignStep (fgAuthM5RecvStepHalt uIdx bIdx S b.q_total U V) oa stSh >>= fSh) := by
  induction oa using OracleComp.inductionOn generalizing c stAtom stSh with
  | pure a =>
    change (pure (a, stAtom) >>= fAtom) = (pure (a, stSh) >>= fSh)
    simp only [pure_bind]
    exact hFin a c stAtom stSh hInv
  | query_bind q k ih =>
    rcases q with uq | t
    · rw [simulateQ_query_bind]
      erw [StateT.run_bind]
      change (((liftM (OracleSpec.query (spec := _root_.SignalPqxdh.PrimBaseSpec + _root_.SignalPqxdh.Costed.sigAndDdhOracle.spec) (Sum.inl (Sum.inl uq))) >>= fun u => pure (u, stAtom)) >>= fun x =>
          (simulateQ (handlerImpl (C := authCodec S) (a1g2RecvKindProg S b).handle) (k x.1)).run x.2) >>= fAtom) =
        ((liftM (OracleSpec.query (spec := GdhSignSimSpec) (Sum.inl (Sum.inl uq))) >>= fun u =>
          runWithGdhSignStep (fgAuthM5RecvStepHalt uIdx bIdx S b.q_total U V) (k u) stSh) >>= fSh)
      erw [bind_assoc, bind_assoc, bind_assoc]
      simp only [pure_bind]
      refine congrArg (liftM (OracleSpec.query (spec := _root_.SignalPqxdh.PrimBaseSpec + _root_.SignalPqxdh.Costed.sigAndDdhOracle.spec) (Sum.inl (Sum.inl uq))) >>= ·) (funext fun u => ?_)
      have hBu : ∀ j, (k u).IsQueryBoundP (isGamePred (G := authSpec S) (authSimPred S j))
          (authSimBounds b j - c j) := fun j => by
        have hj := hB j
        rw [isQueryBoundP_query_bind_iff] at hj
        simpa [isGamePred] using hj.2 u
      exact ih u c hc hBu stAtom stSh hInv
    · have hroom : ∀ j, authSimPred S j t → c j + 1 ≤ authSimBounds b j := by
        intro j hjt
        have hj := hB j
        rw [isQueryBoundP_query_bind_iff] at hj
        have hPos : 0 < authSimBounds b j - c j :=
          hj.1.resolve_left (not_not.mpr hjt)
        omega
      have hc' : ∀ j, bumpPred (authSimPred S) c t j ≤ authSimBounds b j := by
        intro j; simp only [bumpPred]
        split_ifs with hp
        · exact hroom j hp
        · exact hc j
      rw [simulateQ_query_bind]
      erw [StateT.run_bind]
      change (((do let p ← (a1g2RecvKindProg S b).handle.eval (.cons stAtom (.cons ((authCodec S).qenc t) .nil))
                   pure ((authCodec S).rdec t p.1, p.2)) >>= fun x =>
          (simulateQ (handlerImpl (C := authCodec S) (a1g2RecvKindProg S b).handle) (k x.1)).run x.2) >>= fAtom) =
        ((fgAuthM5RecvStepHalt uIdx bIdx S b.q_total U V t stSh >>= fun p =>
          runWithGdhSignStep (fgAuthM5RecvStepHalt uIdx bIdx S b.q_total U V) (k p.1) p.2) >>= fSh)
      simp only [bind_assoc, pure_bind]
      erw [bind_assoc]
      refine recvHandle_step_sim t hc hroom hInv _ _ fun pA pS hR hInv' => ?_
      rw [hR]
      have hBk : ∀ j, (k pS.1).IsQueryBoundP (isGamePred (G := authSpec S) (authSimPred S j))
          (authSimBounds b j - bumpPred (authSimPred S) c t j) := fun j => by
        have hj := hB j
        rw [isQueryBoundP_query_bind_iff] at hj
        have hCont := hj.2 pS.1
        refine hCont.mono ?_
        simp only [isGamePred, bumpPred]
        by_cases hp : authSimPred S j t <;> simp only [hp, ↓reduceIte] <;> omega
      exact ih pS.1 (bumpPred (authSimPred S) c t) hc' hBk pA.2 pS.2 hInv'

private def sampleRoleRecv2Prob (S : Setup) : ProbComp a1gRole2Ty.denote :=
  if S.N_id = 0 then pure (.inl 0)
  else do
    let uT ← sampleIndexRange S.N_id
    pure (.inl uT)

private def roleRecvIdx : a1gRole2Ty.denote → ℕ
  | .inl u => u
  | .inr _ => 0

private def spkFlatIdx (S : Setup) : Option (ℕ × ℕ) → ℕ
  | some (uS, jS) => uS * S.N_recv + jS
  | none => 0

private theorem sampleRoleRecv2C_eval (S : Setup) {Δ : List (Ty pqSig)} (env : Env Δ) :
    (sampleRoleRecv2C S).eval env = unifGdh (sampleRoleRecv2Prob S) := by
  unfold sampleRoleRecv2C sampleRoleRecv2Prob
  by_cases hId : S.N_id = 0
  · simp [hId, Comp.eval, Expr.eval, unifGdh, _root_.SignalPqxdh.Security.FgGapDh.embedUnif]
  · simp only [hId, ↓reduceIte, bindV, v, eval_sampleIndexC, Comp.eval, Expr.eval,
      Ext.refl_wk, Env.get_vz, unifGdh, _root_.SignalPqxdh.Security.FgGapDh.embedUnif,
      _root_.SignalPqxdh.Security.embedUnif, agS_embedPrim_eq, liftComp_bind, liftComp_pure]
    rw [embedPrim_bind_gdh]
    rfl

private theorem sampleSpkPair2C_eval_local (S : Setup) {Δ : List (Ty pqSig)} (env : Env Δ) :
    (sampleSpkPair2C S).eval env = unifGdh (sampleSpkPair2Prob S) := by
  unfold sampleSpkPair2C sampleSpkPair2Prob
  by_cases h0 : S.N_spk_tot = 0
  · simp [h0, Comp.eval, Expr.eval, unifGdh, _root_.SignalPqxdh.Security.FgGapDh.embedUnif]
  · simp only [h0, ↓reduceIte, bindV, v, eval_sampleIndexC, Comp.eval, Expr.eval,
      Ext.step_wk, Ext.refl_wk, Env.get_vs, Env.get_vz, unifGdh,
      _root_.SignalPqxdh.Security.FgGapDh.embedUnif, _root_.SignalPqxdh.Security.embedUnif,
      agS_embedPrim_eq, liftComp_bind, liftComp_pure]
    rw [embedPrim_bind_gdh]
    refine bind_congr fun x => ?_
    rw [embedPrim_bind_gdh]
    rfl

private theorem a1g2RecvKindInit_eval (S : Setup) (b : QueryBudget) (U V : Bytes) :
    (a1g2RecvKindProg S b).init.eval (.cons (U, V) .nil) =
      (unifGdhSign (sampleRoleRecv2Prob S) >>= fun role =>
        unifGdhSign (sampleSpkPair2Prob S) >>= fun spk =>
          unifGdhSign ($ᵗ Bool) >>= fun secb =>
            pure ((),
              (((embedVal a1g2StTy (a1g2StToVal S b.q_total (U, (V, (role, spk)))
                  (FgAuth1KeySimState.empty S secb)),
                emptyFgAuthShadowAuxE.eval .nil),
               ([], []))))) := by
  change (a1g2RecvKindInit S b).eval (.cons (U, V) .nil) = _
  unfold a1g2RecvKindInit
  simp only [Comp.eval]
  have hMap : (mapComp tlAuthSigDdh (a1g2RecvInitDsl S b.q_total)).eval (.cons (U, V) .nil) =
      embedVal (.prod .unit a1g2StTy) <$> (a1g2RecvInitDsl S b.q_total).eval (.cons (U, V) .nil) := by
    change (mapComp tlAuthSigDdh (a1g2RecvInitDsl S b.q_total)).eval (embedEnv (.cons (U, V) .nil)) = _
    exact mapComp_eval tlAuthSigDdh _ (comp_queries_zero_of_zero (fun _ => rfl) _) _
  refine (congrArg (· >>= _) hMap).trans ?_
  erw [bind_map_left]
  simp only [a1g2RecvInitDsl, fgInitRecv2Dsl, bindV, v, emptySimE, emptyAuthStE, fsMk, stMk,
    Comp.eval, liftGdhComp_eval, sampleRoleRecv2C_eval, sampleSpkPair2C_eval_local,
    eval_sampleBoolC, unifGdhSign, liftGdhToSign_bind, liftGdhToSign_pure,
    bind_assoc, pure_bind, Expr.eval, Ext.step_wk, Ext.refl_wk, Env.get_vs, Env.get_vz,
    a1g2StToVal, a1gClampedSigB, FgAuth1KeySimState.empty, Nat.sub_self, Nat.sub_zero]
  refine bind_congr fun role => bind_congr fun spk => bind_congr fun secb => ?_
  rfl

private theorem isQueryBoundP_of_imp_local {ι₀ : Type} {spec : OracleSpec ι₀} {α : Type}
    {oa : OracleComp spec α} {p p₀ : ι₀ → Prop}
    [DecidablePred p] [DecidablePred p₀]
    (himp : ∀ q, p q → p₀ q) {m : ℕ}
    (h₀ : oa.IsQueryBoundP p₀ m) :
    oa.IsQueryBoundP p m := by
  induction oa using OracleComp.inductionOn generalizing m with
  | pure x => exact isQueryBoundP_pure p x m
  | query_bind t mx ih =>
    rw [isQueryBoundP_query_bind_iff] at h₀ ⊢
    refine ⟨?_, fun u => ?_⟩
    · by_cases hp : p t
      · exact Or.inr (h₀.1.resolve_left (not_not.mpr (himp t hp)))
      · exact Or.inl hp
    · refine (ih u (h₀.2 u)).mono ?_
      by_cases hp : p t
      · have hp₀ : p₀ t := himp t hp
        simp only [hp, hp₀, ite_true]; exact Nat.le_refl _
      · simp only [hp, ite_false]; split <;> omega

private theorem boundedAdv_authSimBounds (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (j : Fin 4) :
    A.1.run.IsQueryBoundP (isGamePred (G := authSpec S) (authSimPred S j)) (authSimBounds b j) := by
  obtain ⟨hRo, _, _, hRoRoot, hTot, hOn⟩ := A.2
  have hTotSub : ∀ (p : AuthQuery S → Prop) [DecidablePred p],
      A.1.run.IsQueryBoundP (isGamePred (G := authSpec S) p) b.q_total := fun p _ =>
    isQueryBoundP_of_imp_local (fun q hq => by cases q with | inl _ => exact hq.elim | inr _ => rfl) hTot
  match j with
  | ⟨0, _⟩ =>
    exact isQueryBoundP_min
      (isQueryBoundP_of_imp_local (fun q hq => by cases q with | inl _ => exact hq.elim | inr _ => exact hq) hOn)
      (hTotSub _)
  | ⟨1, _⟩ =>
    exact isQueryBoundP_min
      (isQueryBoundP_of_imp_local (fun q hq => by cases q with | inl _ => exact hq.elim | inr _ => exact hq) hRo)
      (hTotSub _)
  | ⟨2, _⟩ =>
    exact isQueryBoundP_min
      (isQueryBoundP_of_imp_local (fun q hq => by cases q with | inl _ => exact hq.elim | inr _ => exact hq) hRoRoot)
      (hTotSub _)
  | ⟨3, _⟩ => exact hTotSub _

private theorem mem_support_unifGdhSign_local {α : Type} {mx : ProbComp α} {x : α}
    (hx : x ∈ support (unifGdhSign mx)) : x ∈ support mx := by
  induction mx using OracleComp.inductionOn with
  | pure a =>
    change x ∈ support (pure a : OracleComp GdhSignSimSpec α) at hx
    simpa using hx
  | query_bind n r ih =>
    change x ∈ support
      (liftM (OracleSpec.query (spec := GdhSignSimSpec) (Sum.inl (Sum.inl n))) >>=
        fun u => unifGdhSign (r u)) at hx
    rw [MonadAttach.mem_support_bind] at hx ⊢
    rcases hx with ⟨u, _, hru⟩
    exact ⟨u, mem_support_query _ _, ih u hru⟩

private theorem recvSimInv_empty (S : Setup) (b : QueryBudget) (U V : Bytes)
    (uIdx bIdx : ℕ) (secb : Bool) :
    RecvSimInv S b U V uIdx bIdx 0
      (((embedVal a1g2StTy (a1g2StToVal S b.q_total (pa2Val S U V true uIdx bIdx)
            (FgAuth1KeySimState.empty S secb)),
          emptyFgAuthShadowAuxE.eval .nil),
         ([], [])))
      (FgAuthM5RecvSimState.empty S secb) := by
  have hBaseAtom : AuthBaseAtomOnlineBounded 0
      (embedVal authStateTy (authStateToVal (FgAuthSimState.empty S secb).base)) := by
    rw [AuthBaseAtomOnlineBounded.iff_embedVal]
    exact ⟨by simp [FgAuthSimState.empty, AuthState.empty],
       by simp [FgAuthSimState.empty, AuthState.empty],
       by simp [FgAuthSimState.empty, AuthState.empty],
       by simp [FgAuthSimState.empty, AuthState.empty],
       by simp [FgAuthSimState.empty, AuthState.empty],
       by simp [FgAuthSimState.empty, AuthState.empty],
       by simp [FgAuthSimState.empty, AuthState.empty],
       by simp [FgAuthSimState.empty, AuthState.empty],
       by simp [FgAuthSimState.empty, AuthState.empty],
       by simp [FgAuthSimState.empty, AuthState.empty],
       by simp [FgAuthSimState.empty, AuthState.empty],
       by simp [FgAuthSimState.empty, AuthState.empty],
       by simp [FgAuthSimState.empty, AuthState.empty]⟩
  have hFgShadow : FgTableShadow S b 0 0 []
      (auxFgRoAvl (emptyFgAuthShadowAuxE.eval .nil)) [] 0 :=
    ⟨[], ShadowRelB192.empty (drKeyT (ℓ := 0) (Pt := Empty)) (0 + 0)
      (AuthKindFuels.ofBudget S b).K_cap (fun (e : (embedTy fgPatchEntryTy).denote) => e.2.2.2.2.2)
      (.pair dfltDrKeyE (.nat 0)) .nil,
      Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, fun _ h => by cases h⟩
  have hRtShadow : RootTableShadow S b 0 0 []
      (auxFgRootRoAvl (emptyFgAuthShadowAuxE.eval .nil)) [] 0 :=
    ⟨[], ShadowRelPair32.empty (.prod (PB 32) (PB 32)) (0 + 0)
      (AuthKindFuels.ofBudget S b).K_cap (fun (e : (embedTy rootEntryTy).denote) => e.2.2)
      (.pair dfltPbytesPair32E (.nat 0)) .nil,
      Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, fun _ h => by cases h⟩
  have hRawRel : RoCacheRelB192 (drKeyT (ℓ := 0) (Pt := Empty)) b.q_total
      (AuthKindFuels.ofBudget S b).K_cap [] (auxRawAvl (emptyFgAuthShadowAuxE.eval .nil)) :=
    RoCacheRelB192.empty (drKeyT (ℓ := 0) (Pt := Empty)) b.q_total
      (AuthKindFuels.ofBudget S b).K_cap dfltDrKeyE .nil
  refine
    { pa_eq := by
        change projVal a1gParams2Ty (embedVal a1gParams2Ty (pa2Val S U V true uIdx bIdx)) = _
        exact projVal_embedVal a1gParams2Ty _
      sim_eq := by
        change projVal fgSimTy (embedVal fgSimTy (fgSimToVal (FgAuthSimState.empty S secb))) = _
        exact projVal_embedVal fgSimTy _
      sigB_eq := rfl
      extra_eq := rfl
      shadow_inv :=
        { counter_inv := AuthCounterInv.zero b
          base_online := hBaseAtom
          pows_len := Nat.zero_le _
          resp_len := Nat.zero_le _
          log_len := Nat.zero_le _
          fg_shadow := hFgShadow
          root_shadow := hRtShadow
          raw_rel := hRawRel
          raw_len := Nat.zero_le _ }
      ag_inv := by
        change AgInv2 b.q_total b.q_total (FgAuth1KeySimState.empty S secb)
        exact AgInv2.empty S b.q_total secb
      ideal_len := Nat.zero_le _
      sendRecs_len := Nat.zero_le _ }

private theorem pa_eq_of_support_recv (S : Setup) (U V : Bytes)
    {role : a1gRole2Ty.denote} {spk : Option (ℕ × ℕ)}
    (hRole : role ∈ support (sampleRoleRecv2Prob S))
    (hSpk : spk ∈ support (sampleSpkPair2Prob S)) :
    (U, (V, (role, spk))) = pa2Val S U V true (roleRecvIdx role) (spkFlatIdx S spk) := by
  have hR : role = .inl (roleRecvIdx role) := by
    unfold sampleRoleRecv2Prob at hRole
    by_cases h0 : S.N_id = 0
    · simp only [h0, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hRole
      subst hRole; rfl
    · simp only [h0, ↓reduceIte, MonadAttach.mem_support_bind, support_pure,
        Set.mem_singleton_iff] at hRole
      rcases hRole with ⟨uT, _, rfl⟩; rfl
  have hS : spk = paSpkOpt S (spkFlatIdx S spk) := by
    unfold sampleSpkPair2Prob at hSpk
    by_cases h0 : S.N_spk_tot = 0
    · simp only [h0, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hSpk
      subst hSpk; simp [spkFlatIdx, paSpkOpt, h0]
    · have hPos : 0 < S.N_id * S.N_recv := Nat.pos_of_ne_zero h0
      have hM : 0 < S.N_id := Nat.pos_of_mul_pos_right hPos
      have hN : 0 < S.N_recv := Nat.pos_of_mul_pos_left hPos
      simp only [h0, ↓reduceIte, MonadAttach.mem_support_bind, support_pure,
        Set.mem_singleton_iff] at hSpk
      rcases hSpk with ⟨uS, huS, jS, hjS, rfl⟩
      have huLt : uS < S.N_id := by
        simp only [_root_.SignalPqxdh.Security.RoKem.sampleIndexRange, hM, ↓reduceDIte,
          MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at huS
        rcases huS with ⟨i, _, rfl⟩; exact i.isLt
      have hjLt : jS < S.N_recv := by
        simp only [_root_.SignalPqxdh.Security.RoKem.sampleIndexRange, hN, ↓reduceDIte,
          MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hjS
        rcases hjS with ⟨i, _, rfl⟩; exact i.isLt
      have hFlatLt : uS * S.N_recv + jS < S.N_spk_tot := by
        change uS * S.N_recv + jS < S.N_id * S.N_recv; nlinarith
      have hDiv : (uS * S.N_recv + jS) / S.N_recv = uS := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt hjLt, Nat.zero_add]
      have hMod : (uS * S.N_recv + jS) % S.N_recv = jS := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hjLt]
      simp [spkFlatIdx, paSpkOpt, hFlatLt, hDiv, hMod]
  simp only [pa2Val, pa2RoleVal, ↓reduceIte]
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext hR hS))

/-- Pointwise `OracleComp` equivalence between `(a1g2RecvKindProg S b).eval (fun _ => A.1.run) (U, V)`
and sampling `(role, spk)` followed by `fgAuthM5RecvGapDhRunAt`. -/
private theorem a1g2RecvKindProg_eval_eq_sampleAt (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (U V : Bytes) :
    (a1g2RecvKindProg S b).eval (fun _ => A.1.run) (U, V) =
      (unifGdhSign (sampleRoleRecv2Prob S) >>= fun role =>
        unifGdhSign (sampleSpkPair2Prob S) >>= fun spk =>
          fgAuthM5RecvGapDhRunAt (roleRecvIdx role) (spkFlatIdx S spk) S b A U V) := by
  unfold CostedReduction.eval CostedReduction.impl
  rw [a1g2RecvKindInit_eval S b U V]
  erw [bind_assoc]
  refine bind_congr_of_forall_mem_support _ fun role hRole => ?_
  erw [bind_assoc]
  refine bind_congr_of_forall_mem_support _ fun spk hSpk => ?_
  erw [bind_assoc]
  unfold fgAuthM5RecvGapDhRunAt
  refine bind_congr fun secb => ?_
  erw [pure_bind]
  have hPa := pa_eq_of_support_recv S U V
    (mem_support_unifGdhSign_local hRole) (mem_support_unifGdhSign_local hSpk)
  rw [hPa]
  exact run_eq_of_recvSimInv S b U V (roleRecvIdx role) (spkFlatIdx S spk) A.1.run 0
    (fun _ => Nat.zero_le _)
    (fun j => by simpa using boundedAdv_authSimBounds S b A j)
    _ (FgAuthM5RecvSimState.empty S secb)
    (recvSimInv_empty S b U V (roleRecvIdx role) (spkFlatIdx S spk) secb)
    (fun p => (a1g2RecvKindProg S b).finish.eval (.cons p.2 (.cons p.1 .nil)))
    (fun p => liftGdhToSign (extractCdhFromAuthM5Recv S b.q_total U V p.2))
    (fun a _ _ _ hInv => a1g2RecvKindFinish_eval_eq a hInv)

/-! ## Distributional equality, `GapDhWithSign` equality, and `q_sig` bound -/

private theorem simulateQ_unifGdhSign_local {α : Type}
    (primImpl0 : QueryImpl _root_.SignalPqxdh.primSpec ProbComp)
    (chalImpl : QueryImpl _root_.SignalPqxdh.sigAndDdhSpec ProbComp)
    (mx : ProbComp α) :
    simulateQ ((QueryImpl.ofLift unifSpec ProbComp + primImpl0) + chalImpl)
      (unifGdhSign mx) = mx := by
  induction mx using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind n r ih =>
    change simulateQ ((QueryImpl.ofLift unifSpec ProbComp + primImpl0) + chalImpl)
      (liftM (OracleSpec.query (spec := GdhSignSimSpec) (Sum.inl (Sum.inl n))) >>= fun u =>
        unifGdhSign (r u)) = _
    rw [simulateQ_bind]
    simp only [simulateQ_query, QueryImpl.add_apply, QueryImpl.ofLift_apply]
    refine bind_congr fun u => ih u

private theorem evalDist_sampleIndexRange_bind_bytes_local {N : ℕ} (hN : 0 < N)
    (g : ℕ → ProbComp Bytes) (z : Bytes) :
    𝒟[sampleIndexRange N >>= g] {z} =
      ∑ i ∈ Finset.range N, 𝒟[g i] {z} * (N : ℝ≥0∞)⁻¹ := by
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  simp only [sampleIndexRange, hN, ↓reduceDIte, bind_assoc, pure_bind]
  rw [evalDist_bind_of_discrete,
    MeasureTheory.Measure.bind_apply (MeasurableSet.singleton z)
      (Measurable.of_discrete).aemeasurable,
    MeasureTheory.lintegral_fintype]
  simp_rw [SampleableType.evalDist_uniformSample_singleton, Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range (fun k => 𝒟[g k] {z} * (N : ℝ≥0∞)⁻¹) N

private theorem sum_range_mul_div_mod_local (M N : ℕ) (f : ℕ → ℕ → ℝ≥0∞) :
    ∑ k ∈ Finset.range (M * N), f (k / N) (k % N) =
      ∑ u ∈ Finset.range M, ∑ j ∈ Finset.range N, f u j := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]
    congr 1
    by_cases hN : N = 0
    · subst hN; simp
    · have hPos : 0 < N := Nat.pos_of_ne_zero hN
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjLt : j < N := Finset.mem_range.mp hj
      have h1 : (m * N + j) / N = m := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hPos, Nat.div_eq_of_lt hjLt, Nat.zero_add]
      have h2 : (m * N + j) % N = j := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hjLt]
      rw [h1, h2]

private theorem evalDist_sampleSpkPair2Prob_bind_local (S : Setup)
    (g : ℕ → ProbComp Bytes) (z : Bytes) :
    𝒟[sampleSpkPair2Prob S >>= fun spk => g (spkFlatIdx S spk)] {z} =
      𝒟[sampleIndexRange S.N_spk_tot >>= g] {z} := by
  unfold sampleSpkPair2Prob
  by_cases h0 : S.N_spk_tot = 0
  · simp [h0, sampleIndexRange, spkFlatIdx]
  · simp only [h0, ↓reduceIte, bind_assoc, pure_bind]
    have hPos : 0 < S.N_id * S.N_recv := Nat.pos_of_ne_zero h0
    have hM : 0 < S.N_id := Nat.pos_of_mul_pos_right hPos
    have hN : 0 < S.N_recv := Nat.pos_of_mul_pos_left hPos
    change 𝒟[sampleIndexRange S.N_id >>= fun u => sampleIndexRange S.N_recv >>= fun j =>
        g (spkFlatIdx S (some (u, j)))] {z} =
      𝒟[sampleIndexRange (S.N_id * S.N_recv) >>= g] {z}
    rw [evalDist_sampleIndexRange_bind_bytes_local hPos,
      evalDist_sampleIndexRange_bind_bytes_local hM]
    have hRew : ∑ sIdx ∈ Finset.range (S.N_id * S.N_recv),
        𝒟[g sIdx] {z} * ((S.N_id * S.N_recv : ℕ) : ℝ≥0∞)⁻¹ =
        ∑ sIdx ∈ Finset.range (S.N_id * S.N_recv),
        𝒟[g (sIdx / S.N_recv * S.N_recv + sIdx % S.N_recv)] {z} *
          ((S.N_id * S.N_recv : ℕ) : ℝ≥0∞)⁻¹ := by
      refine Finset.sum_congr rfl fun sIdx _ => ?_
      rw [Nat.mul_comm (sIdx / S.N_recv), Nat.div_add_mod]
    rw [hRew, sum_range_mul_div_mod_local S.N_id S.N_recv
      (fun u j => 𝒟[g (u * S.N_recv + j)] {z} * ((S.N_id * S.N_recv : ℕ) : ℝ≥0∞)⁻¹)]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [evalDist_sampleIndexRange_bind_bytes_local hN, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.cast_mul, ENNReal.mul_inv (.inl (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)))
      (.inl (ENNReal.natCast_ne_top S.N_id)), mul_assoc, mul_comm (S.N_id : ℝ≥0∞)⁻¹]
    rfl

private theorem evalDist_sampleRoleRecv2Prob_bind (S : Setup)
    (g : ℕ → ProbComp Bytes) (z : Bytes) :
    𝒟[sampleRoleRecv2Prob S >>= fun role => g (roleRecvIdx role)] {z} =
      𝒟[sampleIndexRange S.N_id >>= g] {z} := by
  unfold sampleRoleRecv2Prob
  by_cases h0 : S.N_id = 0
  · simp [h0, sampleIndexRange, roleRecvIdx]
  · simp only [h0, ↓reduceIte, bind_assoc, pure_bind, roleRecvIdx]

/-- Evaluating `a1g2RecvKindProg S b` induces the same output distribution as
`fgAuth1KeyGapDhRecvAdv S b A`. -/
private theorem a1g2RecvKindProg_evalDist_eq (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (U V : Bytes)
    (primImpl0 : QueryImpl _root_.SignalPqxdh.primSpec ProbComp)
    (chalImpl : QueryImpl _root_.SignalPqxdh.sigAndDdhSpec ProbComp) :
    𝒟[simulateQ ((QueryImpl.ofLift unifSpec ProbComp + primImpl0) + chalImpl)
        ((a1g2RecvKindProg S b).eval (fun _ => A.1.run) (U, V))] =
      𝒟[simulateQ ((QueryImpl.ofLift unifSpec ProbComp + primImpl0) + chalImpl)
        ((fgAuth1KeyGapDhRecvAdv S b A).run U V)] := by
  let impl := (QueryImpl.ofLift unifSpec ProbComp + primImpl0) + chalImpl
  rw [a1g2RecvKindProg_eval_eq_sampleAt S b A U V]
  dsimp only [fgAuth1KeyGapDhRecvAdv]
  rw [simulateQ_bind, simulateQ_unifGdhSign_local, simulateQ_bind, simulateQ_unifGdhSign_local]
  have hL : (sampleRoleRecv2Prob S >>= fun role =>
        simulateQ impl (unifGdhSign (sampleSpkPair2Prob S) >>= fun spk =>
          fgAuthM5RecvGapDhRunAt (roleRecvIdx role) (spkFlatIdx S spk) S b A U V)) =
      (sampleRoleRecv2Prob S >>= fun role =>
        sampleSpkPair2Prob S >>= fun spk =>
          simulateQ impl (fgAuthM5RecvGapDhRunAt (roleRecvIdx role) (spkFlatIdx S spk) S b A U V)) := by
    refine bind_congr fun role => ?_
    rw [simulateQ_bind, simulateQ_unifGdhSign_local]
  have hR : (sampleIndexRange2 S.N_id S.N_spk_tot >>= fun p =>
        simulateQ impl (fgAuthM5RecvGapDhRunAt p.1 p.2 S b A U V)) =
      (sampleIndexRange S.N_id >>= fun uIdx =>
        sampleIndexRange S.N_spk_tot >>= fun bIdx =>
          simulateQ impl (fgAuthM5RecvGapDhRunAt uIdx bIdx S b A U V)) := by
    simp only [sampleIndexRange2, bind_assoc, pure_bind]
  rw [hL, hR]
  refine MeasureTheory.Measure.ext_of_singleton fun w => ?_
  rw [evalDist_sampleRoleRecv2Prob_bind S
    (fun uIdx => sampleSpkPair2Prob S >>= fun spk =>
      simulateQ impl (fgAuthM5RecvGapDhRunAt uIdx (spkFlatIdx S spk) S b A U V)) w]
  by_cases hId : S.N_id = 0
  · simp only [hId, sampleIndexRange, lt_self_iff_false, ↓reduceDIte, pure_bind]
    exact evalDist_sampleSpkPair2Prob_bind_local S
      (fun bIdx => simulateQ impl (fgAuthM5RecvGapDhRunAt 0 bIdx S b A U V)) w
  · have hPos : 0 < S.N_id := Nat.pos_of_ne_zero hId
    rw [evalDist_sampleIndexRange_bind_bytes_local hPos,
      evalDist_sampleIndexRange_bind_bytes_local hPos]
    refine Finset.sum_congr rfl fun uIdx _ => ?_
    exact congrArg (· * _) (evalDist_sampleSpkPair2Prob_bind_local S
      (fun bIdx => simulateQ impl (fgAuthM5RecvGapDhRunAt uIdx bIdx S b A U V)) w)

private theorem primBaseImpl_eq_local (P : Primitives) :
    primBaseImpl P = QueryImpl.ofLift unifSpec ProbComp + primImpl P := by
  ext i; cases i <;> rfl

set_option linter.style.haveILetI false in
/-- `a1g2RecvKindProg S b` has the exact same `GapDhWithSign` advantage as
`fgAuth1KeyGapDhRecvAdv S b A`. -/
theorem a1g2RecvKindProg_gapDhWithSign_eq (P : Primitives)
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool) (pow8 : Bytes → Bytes)
    (S : Setup) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b)
    (q_ddh q_sig q_prim : ℕ) :
    GapDhWithSign P isValidDhTriple pow8
        ({ run := fun U V => (a1g2RecvKindProg S b).eval (fun _ => A.1.run) (U, V)
           q_ddh := q_ddh, q_sig := q_sig, q_prim := q_prim } : GapDhWithSignAdv) =
      GapDhWithSign P isValidDhTriple pow8 (fgAuth1KeyGapDhRecvAdv S b A) := by
  letI : DiscreteMeasurableSpace (List UInt8) := ⟨fun _ => trivial⟩
  letI : DiscreteMeasurableSpace Bytes := ⟨fun _ => trivial⟩
  letI : DiscreteMeasurableSpace (B 32).denote := ⟨fun _ => trivial⟩
  simp only [GapDhWithSign]
  refine congrArg (fun (μ : MeasureTheory.Measure Bool) => μ {true}) ?_
  unfold gapDhWithSignExp
  rw [evalDist_bind_of_discrete, evalDist_bind_of_discrete]
  refine congrArg (𝒟[sampleScalar32].bind ·) (funext fun u => ?_)
  rw [evalDist_bind_of_discrete, evalDist_bind_of_discrete]
  refine congrArg (𝒟[sampleScalar32].bind ·) (funext fun v => ?_)
  dsimp only
  rw [evalDist_bind_of_discrete, evalDist_bind_of_discrete, primBaseImpl_eq_local]
  exact congrArg (fun μ : MeasureTheory.Measure Bytes => μ.bind _)
    (a1g2RecvKindProg_evalDist_eq S b A (P.x25519Base u) (P.x25519Base v) (primImpl P) _)

private theorem isQueryBoundP_unifGdhSign_zero {α : Type} (mx : ProbComp α)
    (P : GdhSignSimSpec.Domain → Prop) [DecidablePred P]
    (hUnif : ∀ n : ℕ, ¬ P (Sum.inl (Sum.inl n))) :
    IsQueryBoundP (unifGdhSign mx) P 0 := by
  induction mx using OracleComp.inductionOn with
  | pure a => exact isQueryBoundP_pure P a 0
  | query_bind n r ih =>
    change IsQueryBoundP
      (liftM (OracleSpec.query (spec := GdhSignSimSpec) (Sum.inl (Sum.inl n))) >>=
        fun u => unifGdhSign (r u)) P 0
    rw [isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl (hUnif n), fun u => (ih u).mono (Nat.zero_le _)⟩

private theorem isQueryBoundP_of_bind_support {ι : Type} {spec : OracleSpec ι} {α β : Type}
    {mx : OracleComp spec α} {f : α → OracleComp spec β}
    {P : spec.Domain → Prop} [DecidablePred P] {N : ℕ}
    (h : IsQueryBoundP (mx >>= f) P N) :
    ∀ x ∈ support mx, IsQueryBoundP (f x) P N := by
  induction mx using OracleComp.inductionOn generalizing N with
  | pure a =>
    intro x hx
    simp only [support_pure, Set.mem_singleton_iff] at hx
    subst hx; simpa using h
  | query_bind t r ih =>
    intro x hx
    rw [bind_assoc, isQueryBoundP_query_bind_iff] at h
    rw [MonadAttach.mem_support_bind] at hx
    rcases hx with ⟨u, _, hru⟩
    exact (ih u (h.2 u) x hru).mono (by split_ifs <;> omega)

private theorem pair_mem_support_sampleIndexRange2 (S : Setup)
    {role : a1gRole2Ty.denote} {spk : Option (ℕ × ℕ)}
    (hRole : role ∈ support (sampleRoleRecv2Prob S))
    (hSpk : spk ∈ support (sampleSpkPair2Prob S)) :
    (roleRecvIdx role, spkFlatIdx S spk) ∈ support (sampleIndexRange2 S.N_id S.N_spk_tot) := by
  have hu : roleRecvIdx role ∈ support (sampleIndexRange S.N_id) := by
    unfold sampleRoleRecv2Prob at hRole
    by_cases h0 : S.N_id = 0
    · simp only [h0, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hRole
      subst hRole; simp [sampleIndexRange, h0, roleRecvIdx]
    · simp only [h0, ↓reduceIte, MonadAttach.mem_support_bind, support_pure,
        Set.mem_singleton_iff] at hRole
      rcases hRole with ⟨uT, huT, rfl⟩; exact huT
  have hb : spkFlatIdx S spk ∈ support (sampleIndexRange S.N_spk_tot) := by
    unfold sampleSpkPair2Prob at hSpk
    by_cases h0 : S.N_spk_tot = 0
    · simp only [h0, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hSpk
      subst hSpk; simp [sampleIndexRange, h0, spkFlatIdx]
    · have hPos : 0 < S.N_id * S.N_recv := Nat.pos_of_ne_zero h0
      have hM : 0 < S.N_id := Nat.pos_of_mul_pos_right hPos
      have hN : 0 < S.N_recv := Nat.pos_of_mul_pos_left hPos
      simp only [h0, ↓reduceIte, MonadAttach.mem_support_bind, support_pure,
        Set.mem_singleton_iff] at hSpk
      rcases hSpk with ⟨uS, huS, jS, hjS, rfl⟩
      have huLt : uS < S.N_id := by
        simp only [_root_.SignalPqxdh.Security.RoKem.sampleIndexRange, hM, ↓reduceDIte,
          MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at huS
        rcases huS with ⟨i, _, rfl⟩; exact i.isLt
      have hjLt : jS < S.N_recv := by
        simp only [_root_.SignalPqxdh.Security.RoKem.sampleIndexRange, hN, ↓reduceDIte,
          MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hjS
        rcases hjS with ⟨i, _, rfl⟩; exact i.isLt
      have hLt : uS * S.N_recv + jS < S.N_spk_tot := by
        change uS * S.N_recv + jS < S.N_id * S.N_recv; nlinarith
      simp only [spkFlatIdx, sampleIndexRange, show 0 < S.N_spk_tot from hPos, ↓reduceDIte,
        MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff]
      exact ⟨⟨uS * S.N_recv + jS, hLt⟩, by simp, rfl⟩
  simp only [sampleIndexRange2, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff]
  exact ⟨roleRecvIdx role, hu, spkFlatIdx S spk, hb, rfl⟩

/-- Semantic signing query bound `2 * min S.N_spk_tot S.N_recv` for `a1g2RecvKindProg S b`. -/
theorem a1g2RecvKindProg_sig_bounded (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (U V : Bytes) :
    IsQueryBoundP ((a1g2RecvKindProg S b).eval (fun _ => A.1.run) (U, V))
      (fun q => isSigChalQuery q = true) (2 * min S.N_spk_tot S.N_recv) := by
  have hAdv := isQueryBoundP_fgAuth1KeyGapDhRecvAdv_sig S b A U V
  rw [a1g2RecvKindProg_eval_eq_sampleAt S b A U V]
  refine (isQueryBoundP_bind (isQueryBoundP_unifGdhSign_zero _ _ (fun _ => by simp [isSigChalQuery]))
    fun role hRole => ?_).mono (Nat.zero_add _).le
  refine (isQueryBoundP_bind (isQueryBoundP_unifGdhSign_zero _ _ (fun _ => by simp [isSigChalQuery]))
    fun spk hSpk => ?_).mono (Nat.zero_add _).le
  have hMemProb := pair_mem_support_sampleIndexRange2 S
    (mem_support_unifGdhSign_local hRole) (mem_support_unifGdhSign_local hSpk)
  have hMemSign : (roleRecvIdx role, spkFlatIdx S spk) ∈
      support (unifGdhSign (sampleIndexRange2 S.N_id S.N_spk_tot)) := by
    have hLift : ∀ {α : Type} (mx : ProbComp α) (x : α), x ∈ support mx → x ∈ support (unifGdhSign mx) := by
      intro α mx
      induction mx using OracleComp.inductionOn with
      | pure a =>
        intro x hx
        change x ∈ support (pure a : OracleComp GdhSignSimSpec α)
        simpa using hx
      | query_bind n r ih =>
        intro x hx
        rw [MonadAttach.mem_support_bind] at hx
        rcases hx with ⟨u, _, hru⟩
        change x ∈ support
          (liftM (OracleSpec.query (spec := GdhSignSimSpec) (Sum.inl (Sum.inl n))) >>=
            fun u => unifGdhSign (r u))
        rw [MonadAttach.mem_support_bind]
        exact ⟨u, by simp, ih u x hru⟩
    exact hLift _ _ hMemProb
  exact isQueryBoundP_of_bind_support hAdv (roleRecvIdx role, spkFlatIdx S spk) hMemSign

/-- Transfer a uniform per-target query bound on `fgAuthM5RecvGapDhRunAt` directly to
`(a1g2RecvKindProg S b).eval (fun _ => A.1.run) (U, V)`. -/
theorem a1g2RecvKindProg_queryBound_of_forall_sampleAt (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (U V : Bytes)
    (P : GdhSignSimSpec.Domain → Prop) [DecidablePred P] (N : ℕ)
    (hUnif : ∀ n : ℕ, ¬ P (Sum.inl (Sum.inl n)))
    (hAt : ∀ uIdx bIdx, IsQueryBoundP (fgAuthM5RecvGapDhRunAt uIdx bIdx S b A U V) P N) :
    IsQueryBoundP ((a1g2RecvKindProg S b).eval (fun _ => A.1.run) (U, V)) P N := by
  rw [a1g2RecvKindProg_eval_eq_sampleAt S b A U V]
  refine (isQueryBoundP_bind (isQueryBoundP_unifGdhSign_zero _ _ hUnif)
    fun role _ => ?_).mono (Nat.zero_add _).le
  refine (isQueryBoundP_bind (isQueryBoundP_unifGdhSign_zero _ _ hUnif)
    fun spk _ => ?_).mono (Nat.zero_add _).le
  exact hAt (roleRecvIdx role) (spkFlatIdx S spk)

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvSim

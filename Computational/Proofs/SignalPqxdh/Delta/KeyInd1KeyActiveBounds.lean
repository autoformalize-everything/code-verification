/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LegacySpec.Pqxdh.Security.HeadlineDelta
import Computational.Proofs.SpecLemmas.Pqxdh.Security.HeadlineDelta
import Computational.Proofs.SignalPqxdh.CostedTablesCompat
public import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionsKeyInd1KeySigKem
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndSigKemBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndSigEval
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeySigEval
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeySigWire
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeySigBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndGapDhEval
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhProofs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhEvalEq
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhWire
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhSessionSplit
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndGapDhProofsAccept
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndGapDhProofsInit
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthCoreSim
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndGapDhEvalEq
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndSigKemProofs

/-!
# Active Creation-Order Reduction Bounds for One-Key PQXDH `KeyInd`

Proves semantic query compliance (`pqxdhKeyInd1KeyActiveCostedSims_simBounds`), unsupported-query
vanishing, and atomic evaluation equivalences for `pqxdhKeyInd1KeyActiveCostedSims`.
-/

set_option autoImplicit false

open OracleSpec OracleComp
open Computational.Proofs.GameHop.ReductionDsl.SupportWP (potC_bind potOK_simulateQ_handlerImpl)
open Computational.Proofs.SignalPqxdh.AtomicLift (embedMid embedMid_projMid embedVal
  kemShCrAdv_bounded_of_state_retract keyIndUnsupportedPrimW liftKeyInd1Stage_eval
  liftKeyInd2Stage_eval1 liftKeyInd2Stage_eval2 projMid tlGapDhKeyInd tlPrimKeyInd tlSigDdhKeyInd)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (S1ARS activeSigBudget
  callGdhActiveHandle extract1KeyActiveC fgActiveTotalIndexCount fgKeyInd1KeyGapDhActiveAtomicProg
  fgKeyInd1KeyGapDhActiveDslProg gdh1KeyActiveFinish gdh1KeyActiveHandle gdh1KeyActiveStateTy
  genOpkActiveGdhB genSpk1KeyActiveGdhB genSpkGdhActiveB initParams1KeyActiveC
  initPrin1KeyActiveGdhB initiateActiveGdhB initiateGdhActiveInnerB optNatMatchesE
  pqxdhKeyInd1KeyActiveCostedSims saInner saTP shcr1KeyActivePostC shcr1KeyActivePreC
  shcrActiveGenSpkB shcrActivePostTailC shcrKeyInd1KeyActiveDslProg sig1KeyActiveHandleC
  sig1KeyActiveInitPrinB sig1KeyActiveInitiateCheckC sig1KeyActivePreDispatchC sig1KeyActiveStTy
  sigKeyInd1KeyActiveAtomicProg sigKeyInd1KeyActiveDslProg)
open ReductionDsl (Comp Comp.rename_eval CostedReduction Env Env.ofRename Expr Mid PotOK
  TwoStageCostedReduction Ty Var handlerImpl isGameQuery isQueryBoundP_of_imp isQueryBoundP_or_add onGame)
open SignalPqxdh (BoundedAdv Bytes KemShCrAdv KeyIndAdversary KeyIndQuery PrimBaseSpec QueryBudget
  Setup activeIdCount activeOpkCount activeSendCount activeSendOpkCount activeSpkCount
  isDdhChalQuery isKeyIndRecvQuery isKeyIndRoQuery isKeyIndSendQuery isPrimQuery isPrimQuery₀
  isSigChalQuery keyIndSpec sigAndDdhSpec)
open SignalPqxdh.LegacyCosted (B bundleT gapDhDdhOracle keyIndCodec keyIndQenc pqChalIface
  pqGapDhIface pqPrimIface pqSamplers pqSigAndDdhIface pqxdhOps samplerZeroQueryWeight sidT
  sigAndDdhOracle)
open SignalPqxdh.Security (KeyIndCostedReductionFamily KeyIndReductionQueryBounds gdhPrimQueryBudget
  gdhQueryBudget primQueryBudget)
open SignalPqxdh.Security.ReductionDsl.KeyInd (Env.get_succ' Env.get_zero' Ext Ext.refl_wk'
  Ext.step_wk' PT S1RS acceptKeysC acceptNoOpkB acceptNoOpkGdhB acceptOpkB acceptOpkGdh2B anyMV
  bernoulliRatioGdhC bindV caseOptV caseSumV checkProvC checkSigsC checkSigsC_queries chooseArm2C
  chooseInitRandC chooseRespRandC computeOptPosInitC computePosC corruptB corruptB_queries ddhEqC
  ddhEqOptC ddhQ eCaseOpt emptySimE entryMatchesC extract1KeyC extractMode0C fgPatchC
  fgPatchEntryTy fgPosTy findHonestC findMV findMapStepC finishAcceptGdhC foldMV gPrim gdhFinish
  gdhHandle gdhHandle2 gdhState2Ty gdhStateTy genOpkB genOpkB_queries genOpkGdh2B genSpkB
  genSpkGdh2B hUSigChal1Key hkdfOrRoC honestPeerC hwSigChal1Key initDh1CandC initFinishC
  initPrin1KeyB initPrinGdh2B initQTy initiateGdh2B isAdvRegC isGameOpkC isGameSpkC isSigChal1KeyQ
  isSomeE keyIndLoopBound keyIndQueryTy keyIndRespEntryTy keyIndRespTy keyIndSessionEntryTy
  keyIndStateTy koskBundleOkC koskBundleOkPowsC koskSenderOkC koskSenderOkPowsC letV letV_eval
  liftBase liftGdhToSigDdh litB logFindC lookupSpkSkC mapMV mkPairPosC mkSecretPosC natEq onBase
  onBase_queries pa2Mk paOpkMode paU paUp paV params2ToFlat params2Ty paramsTy partnerC pauseCheckC
  pauseTy potC_s1_bind0 potC_s1_caseOpt potC_s1_caseSum potC_s1_ite potC_s1_ret preCheckC
  preCheckC_queries preKeyBundleTy primW primWS qHkdfDerive96 qIsCanonical qKemDecaps qKemEncaps
  qKemKeyGen qPow8 qSigDdhSign qSigDdhSign_primUB qSigPkGen qSigSign qSigVerify qX25519
  qX25519Base rNone recordRespC registerB registerB_queries registerGdhB renamePair resolveSigPkC
  respDh1CandC revealB revealB_queries revealDhB revealDhB_queries revealSpkB revealSpkB_queries
  roB roB_queries roParsedC roRawFallbackC s1Budget s1Fg s1Forgery s1Mk s1Pk s1Prim
  s1Prim_ddhQueries s1Prim_primUB s1Upd sBool sBytes32 sDrKey96 sIndex sRandom64 shcrAcceptB
  shcrAcceptB_false_queries shcrAcceptB_true_queries shcrExtractC shcrInitiateC
  shcrInitiateC_queries shcrKeyIndProg shcrKeyIndProg_finish_primQueries
  shcrKeyIndProg_resume_primQueries_le shcrResumeC shcrStTy sig1KeyStTy sig1KeyTargetGenSpkB
  sig1KeyTargetGenSpkB_potOK sigPot1Key simTy smBase smFgL smMk smUpd spkPowsC testB testB_queries
  tryPauseC v wrapBase2 wrapSim2)
open SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (comp_primBound gdh1KeyStateTy gdhHandleNS
  gdhHandleNS_primQueries_le gdhHandle_eval_NS isSessionQ keyIndAdv_gameBound
  keyIndAdv_sessionBound_on liftGdhComp liftGdhComp_eval liftGdhComp_queries_ddh
  liftGdhComp_queries_prim liftGdhComp_queries_sig liftGdhToSign_bind liftGdhToSign_pure
  mem_support_liftGdhToSign pullEnv_twoVarRen qKemKeyGen_queries qX25519Base_queries renameComp
  renameComp_eval renameComp_queries sigChalQ_dsl sigChalQ_dsl_queries_prim
  split_prim_eq_gdhPrimQueryBudget twoVarRen wDdh1Key wPrim1Key wSig1Key wsZero1Key)
open SignalPqxdh.Security.ReductionDsl.KeyIndGapDh (DdhStep InBoundsParams2 SessPost anyMV_queries
  bindV_queries bindV_queriesUB caseOptV_queries caseOptV_queriesUB caseSumV_queries
  caseSumV_queriesUB checkProvC_primUB chooseInitRandC_chal chooseInitRandC_primUB
  chooseRespRandC_primUB computeOptPosInitC_chal computeOptPosInitC_primUB computePosC_chal
  computePosC_primUB ddhStep_bindV ddhStep_bindV_zero ddhStep_caseOptV ddhStep_ite ddhStep_letV
  ddhStep_mono ddhStep_ret fgDdhPhi fgDdhPhi_le_sess_inc fgDdhPhi_mono fgDdhPhi_ro_step
  fgDdhPhi_sess_step fgDdhPhi_zero_done fgPatchC_any_step fgPatchC_chal fgPatchC_primUB fgRDone
  fgSDone findHonestC_primUB findMV_queries foldMV_queries gPrim_queriesUB_wPrimGdh
  gPrim_queries_wDdhGdh gPrim_queries_wPrimGdh gdhFinish_chalQueries gdhFinish_primQueries_le
  gdhHandle2_chalQueries gdhHandle2_eval_map_eq gdhHandle2_primQueries_le gdhHandle2_primUB
  gdhHandle_ddhStep_other gdhHandle_ddhStep_ro gdhHandle_ddhStep_sess honestPeerC_primUB isRoQ
  isSessQ koskBundleOkPowsC_primUB koskSenderOkPowsC_primUB letV_queries letV_queriesUB
  lookupSpkSkC_primUB mapMV_queries mkSecretPosC_primUB qKemEncaps_queriesUB qKemKeyGen_queriesUB
  qSigSign_queriesUB qSigVerify_queriesUB qX25519Base_queriesUB resolveSigPkC_primUB
  sBytes32_queries sBytes32_queriesUB sRandom64_queries sRandom64_queriesUB sessPost_refl wDdhGdh
  wPrimGdh wsZero)

namespace Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveBounds

public section

private abbrev lcSigW := SignalPqxdh.LegacyCosted.chalIfaceSigQueryWeight
private abbrev lcDdhW := SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight
private abbrev lcPrimW := SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight (C := sigAndDdhOracle)
private abbrev lcZeroWS := SignalPqxdh.LegacyCosted.samplerZeroQueryWeight
private def zPrimWS : pqPrimIface.smp.Samp → ℕ := fun _ => 0
private def zGapDhW : pqGapDhIface.Tag → ℕ := tlGapDhKeyInd.unsupportedW
private def zGapDhWS : pqGapDhIface.smp.Samp → ℕ := fun _ => 0
private def zSigDdhW : pqSigAndDdhIface.Tag → ℕ := tlSigDdhKeyInd.unsupportedW
private def zSigDdhWS : pqSigAndDdhIface.smp.Samp → ℕ := fun _ => 0

section Unsupported

set_option allowUnsafeReducibility true in
attribute [local implicit_reducible] pqChalIface pqPrimIface pqGapDhIface pqSigAndDdhIface
  gapDhDdhOracle sigAndDdhOracle pqSamplers
attribute [local simp] letV_queries bindV_queries caseOptV_queries caseSumV_queries findMV_queries
  anyMV_queries mapMV_queries foldMV_queries

@[local simp] private theorem zGapDhW_inl (t : SignalPqxdh.LegacyCosted.PTag) :
    zGapDhW (.inl t) = keyIndUnsupportedPrimW t := rfl
@[local simp] private theorem zGapDhW_ddh : zGapDhW (.inr ()) = 0 := rfl
@[local simp] private theorem zSigDdhW_inl (t : SignalPqxdh.LegacyCosted.PTag) :
    zSigDdhW (.inl t) = keyIndUnsupportedPrimW t := rfl
@[local simp] private theorem zSigDdhW_sig (m : ℕ+) : zSigDdhW (.inr (.inl m)) = 0 := rfl
@[local simp] private theorem zSigDdhW_ddh : zSigDdhW (.inr (.inr ())) = 0 := rfl

@[local simp] private theorem gPrim_unsup {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    (gPrim c).queries zGapDhW zGapDhWS = c.queries keyIndUnsupportedPrimW zPrimWS := by
  unfold gPrim
  induction c with | query _ _ => rfl | sample _ _ => rfl | _ => simp_all [liftBase, Comp.queries]

@[local simp] private theorem s1Prim_unsup {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    (s1Prim c).queries zSigDdhW zSigDdhWS = c.queries keyIndUnsupportedPrimW zPrimWS := by
  unfold s1Prim
  induction c with | query _ _ => rfl | sample _ _ => rfl | _ => simp_all [liftBase, Comp.queries]

@[local simp] private theorem liftGdhToSigDdh_unsup {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps pqGapDhIface Γ t) :
    (liftGdhToSigDdh c).queries zSigDdhW zSigDdhWS = c.queries zGapDhW zGapDhWS := by
  induction c with
  | query g _ => rcases g with _ | ⟨⟩ <;> rfl
  | sample _ _ => rfl
  | _ => simp_all [liftGdhToSigDdh, Comp.queries]

@[local simp] private theorem liftGdhComp_unsup {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps pqGapDhIface Γ t) :
    (liftGdhComp c).queries zSigDdhW zSigDdhWS = c.queries zGapDhW zGapDhWS := by
  induction c with
  | query g _ => rcases g with _ | ⟨⟩ <;> rfl
  | sample _ _ => rfl
  | _ => simp_all [liftGdhComp, Comp.queries]

private theorem initParams1KeyActiveC_queries_zero (S : Setup) (b : QueryBudget)
    {Γ₁ Δ : List PT} [Ext Γ₁ Δ] (uv : Var Γ₁ (.prod (B 32) (B 32)))
    (w : pqGapDhIface.Tag → ℕ) :
    (initParams1KeyActiveC S b (Δ := Δ) uv).queries w (fun _ => 0) = 0 := by
  have hBern : ∀ {Δ' : List PT} (A B : Nat),
      (bernoulliRatioGdhC (Δ := Δ') A B).queries w (fun _ => 0) = 0 := fun A B => by
    unfold bernoulliRatioGdhC; split_ifs <;> simp [gPrim, liftBase, sIndex, Comp.queries]
  have hArm : ∀ {Δ' : List PT} [Ext Γ₁ Δ'] {τ : PT} (w1 w2 : Nat)
      (c1 c2 : ∀ {Δ'' : List PT} [Ext Γ₁ Δ''], Comp pqxdhOps pqGapDhIface Δ'' τ),
      (∀ {Δ''} [Ext Γ₁ Δ''], (c1 (Δ'' := Δ'')).queries w (fun _ => 0) = 0) →
      (∀ {Δ''} [Ext Γ₁ Δ''], (c2 (Δ'' := Δ'')).queries w (fun _ => 0) = 0) →
      (chooseArm2C (Γ₁ := Γ₁) (Δ := Δ') w1 w2 c1 c2).queries w (fun _ => 0) = 0 :=
    fun w1 w2 c1 c2 hc1 hc2 => by
      unfold chooseArm2C; split_ifs
      · exact hc2
      · exact hc1
      · simp [hBern, hc1, hc2, Comp.queries]
  unfold initParams1KeyActiveC; dsimp only
  by_cases h0 : fgActiveTotalIndexCount S b.q_on = 0
  · simp only [h0, ↓reduceIte]; rfl
  · simp only [h0, ↓reduceIte]
    refine hArm _ _ _ _
      (fun {_} [_] => hArm _ _ _ _
        (fun {_} [_] => by by_cases hA : activeIdCount S b.q_on * activeSpkCount S b.q_on = 0 <;>
          simp [hA, gPrim, liftBase, sIndex, Comp.queries])
        (fun {_} [_] => by by_cases hC : activeSendCount S b.q_on * activeSpkCount S b.q_on = 0 <;>
          simp [hC, gPrim, liftBase, sIndex, Comp.queries]))
      (fun {_} [_] => hArm _ _ _ _
        (fun {_} [_] => by by_cases hB : activeSendCount S b.q_on * activeIdCount S b.q_on = 0 <;>
          simp [hB, gPrim, liftBase, sIndex, Comp.queries])
        (fun {_} [_] => by by_cases hD : activeSendOpkCount S b.q_on * activeOpkCount S b.q_on = 0 <;>
          simp [hD, gPrim, liftBase, sIndex, Comp.queries]))

local macro "unsup_simp" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp (config := { maxSteps := 400000 }) [-sup_of_le_left, -sup_of_le_right, $ls,*,
    findHonestC, isAdvRegC, isGameSpkC, isGameOpkC, resolveSigPkC, honestPeerC, checkProvC,
    partnerC, ddhQ, qSigDdhSign, sigChalQ_dsl, sBool, sBytes32, sRandom64, sDrKey96, sIndex,
    qX25519, qX25519Base, qPow8, qIsCanonical, qSigPkGen, qSigSign, qSigVerify, qKemKeyGen,
    qKemEncaps, qKemDecaps, qHkdfDerive96, keyIndUnsupportedPrimW, zPrimWS, zGapDhWS, zSigDdhWS,
    letV, bindV, caseOptV, caseSumV, Comp.queries])

set_option linter.unusedSimpArgs false in
@[local simp] private theorem fgPatchC_unsup (K : Nat)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (p1 : Var Γ₁ fgPosTy) (p2 : Var Γ₂ fgPosTy) (p3 : Var Γ₃ fgPosTy)
    (p4? : Var Γ₄ (.opt fgPosTy)) (ss : Var Γ₅ (B 32))
    (fgL : Expr pqxdhOps Δ (.list fgPatchEntryTy)) :
    (fgPatchC K p1 p2 p3 p4? ss fgL).queries zGapDhW zGapDhWS = 0 := by
  unsup_simp [fgPatchC, entryMatchesC, ddhEqC, ddhEqOptC]

set_option linter.unusedSimpArgs false in
@[local simp] private theorem gdhHandle2_unsupported (S : Setup) (K : Nat) :
    (gdhHandle2 S K).queries zGapDhW zGapDhWS = 0 := by
  unsup_simp [gdhHandle2, wrapSim2, wrapBase2, initPrinGdh2B, corruptB, genSpkGdh2B, genOpkGdh2B,
    initiateGdh2B, acceptOpkGdh2B, acceptNoOpkGdhB, finishAcceptGdhC, testB, roParsedC,
    roRawFallbackC, revealB, registerGdhB, revealSpkB, koskBundleOkPowsC, koskSenderOkPowsC,
    lookupSpkSkC, computePosC, computeOptPosInitC, mkSecretPosC, mkPairPosC, chooseInitRandC,
    chooseRespRandC]

set_option linter.unusedSimpArgs false in
theorem sigActive_unsupported (S : Setup) (b : QueryBudget) :
    (sigKeyInd1KeyActiveDslProg S b).init.queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0 ∧
    (sigKeyInd1KeyActiveDslProg S b).handle.queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0 ∧
    (sigKeyInd1KeyActiveDslProg S b).finish.queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0 := by
  refine ⟨?_, ?_, rfl⟩
  · change (sigKeyInd1KeyActiveDslProg S b).init.queries zSigDdhW zSigDdhWS = 0
    unsup_simp [sigKeyInd1KeyActiveDslProg]
  · change (sig1KeyActiveHandleC S b.q_total).queries zSigDdhW zSigDdhWS = 0
    unsup_simp [sig1KeyActiveHandleC, sig1KeyActivePreDispatchC, sig1KeyActiveInitPrinB,
      sig1KeyTargetGenSpkB, sig1KeyActiveInitiateCheckC, extract1KeyActiveC,
      ReductionDsl.Comp.rename_queries]

set_option linter.unusedSimpArgs false in
theorem shcrActive_unsupported (S : Setup) (b : QueryBudget) :
    (shcrKeyInd1KeyActiveDslProg S b).init.queries tlPrimKeyInd.unsupportedW (fun _ => 0) = 0 ∧
    (shcrKeyInd1KeyActiveDslProg S b).handlePre.queries tlPrimKeyInd.unsupportedW (fun _ => 0) = 0 ∧
    (shcrKeyInd1KeyActiveDslProg S b).chDone.queries tlPrimKeyInd.unsupportedW (fun _ => 0) = 0 ∧
    (shcrKeyInd1KeyActiveDslProg S b).resume.queries tlPrimKeyInd.unsupportedW (fun _ => 0) = 0 ∧
    (shcrKeyInd1KeyActiveDslProg S b).handlePost.queries tlPrimKeyInd.unsupportedW (fun _ => 0) = 0 ∧
    (shcrKeyInd1KeyActiveDslProg S b).finish.queries tlPrimKeyInd.unsupportedW (fun _ => 0) = 0 := by
  have hPost : ∀ {Γ₁ Γ₂ Δ : List PT} (s : Var Γ₁ shcrStTy) (q : Var Γ₂ keyIndQueryTy)
      [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      (shcr1KeyActivePostC (Δ := Δ) S (keyIndLoopBound b) s q).queries
        keyIndUnsupportedPrimW zPrimWS = 0 := fun _ _ _ _ => by
    unsup_simp [shcr1KeyActivePostC, shcrActivePostTailC, shcrActiveGenSpkB, shcrInitiateC,
      shcrAcceptB, initPrin1KeyB, corruptB, genSpkB, genOpkB, acceptOpkB, acceptNoOpkB, testB,
      revealB, roB, revealDhB, registerB, revealSpkB, onBase, koskBundleOkC, koskSenderOkC,
      recordRespC, hkdfOrRoC, acceptKeysC, initFinishC, preCheckC, checkSigsC]
  refine ⟨?_, ?_, rfl, ?_,
    hPost (Γ₁ := [shcrStTy, keyIndQueryTy]) (Γ₂ := [keyIndQueryTy])
      (Δ := [shcrStTy, keyIndQueryTy]) .zero .zero, ?_⟩
  · change (shcrKeyInd1KeyActiveDslProg S b).init.queries keyIndUnsupportedPrimW zPrimWS = 0
    dsimp only [shcrKeyInd1KeyActiveDslProg]; split_ifs <;> unsup_simp [sBool]
  · change (shcr1KeyActivePreC S (keyIndLoopBound b) (Γ₁ := [shcrStTy, keyIndQueryTy])
      (Γ₂ := [keyIndQueryTy]) (Δ := [shcrStTy, keyIndQueryTy]) .zero .zero).queries
      keyIndUnsupportedPrimW zPrimWS = 0
    unsup_simp [shcr1KeyActivePreC, pauseCheckC, tryPauseC, hPost, preCheckC, checkSigsC,
      koskBundleOkC, koskSenderOkC]
  · change (shcrKeyInd1KeyActiveDslProg S b).resume.queries keyIndUnsupportedPrimW zPrimWS = 0
    unsup_simp [shcrKeyInd1KeyActiveDslProg, shcrKeyIndProg, shcrResumeC, initFinishC,
      hkdfOrRoC, koskBundleOkC, koskSenderOkC, recordRespC]
  · change (shcrKeyInd1KeyActiveDslProg S b).finish.queries keyIndUnsupportedPrimW zPrimWS = 0
    unsup_simp [shcrKeyInd1KeyActiveDslProg, shcrKeyIndProg, shcrExtractC]

set_option linter.unusedSimpArgs false in
theorem gdhActive_unsupported (S : Setup) (b : QueryBudget) :
    (fgKeyInd1KeyGapDhActiveDslProg S b).init.queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0 ∧
    (fgKeyInd1KeyGapDhActiveDslProg S b).handle.queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0 ∧
    (fgKeyInd1KeyGapDhActiveDslProg S b).finish.queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · change (fgKeyInd1KeyGapDhActiveDslProg S b).init.queries zSigDdhW zSigDdhWS = 0
    have hP : (initParams1KeyActiveC S b
        (Γ₁ := .prod (B 32) (B 32) :: [.prod (B 32) (B 32)])
        (Δ := .prod (B 32) (B 32) :: [.prod (B 32) (B 32)]) .zero).queries
        zGapDhW zGapDhWS = 0 := initParams1KeyActiveC_queries_zero S b .zero _
    unsup_simp [fgKeyInd1KeyGapDhActiveDslProg, hP]
  · change (gdh1KeyActiveHandle S b.q_total).queries zSigDdhW zSigDdhWS = 0
    unsup_simp [gdh1KeyActiveHandle, initPrin1KeyActiveGdhB, callGdhActiveHandle,
      renameComp_queries, genSpk1KeyActiveGdhB, genSpkGdhActiveB, genOpkActiveGdhB,
      initiateActiveGdhB, initiateGdhActiveInnerB, koskBundleOkPowsC, lookupSpkSkC,
      computePosC, computeOptPosInitC, mkSecretPosC, mkPairPosC, chooseInitRandC]
  · change (gdh1KeyActiveFinish S b.q_total).queries zSigDdhW zSigDdhWS = 0
    unsup_simp [gdh1KeyActiveFinish, gdhFinish, renameComp_queries, extractMode0C, logFindC,
      spkPowsC, findMapStepC, initDh1CandC, respDh1CandC]

end Unsupported

section DslQueries
set_option allowUnsafeReducibility true
attribute [local implicit_reducible] pqChalIface pqPrimIface pqGapDhIface pqSigAndDdhIface
  gapDhDdhOracle sigAndDdhOracle pqSamplers

private theorem sigKeyInd1KeyActiveDslProg_ddhQueries_quad_eq (S : Setup) (b : QueryBudget) :
    (sigKeyInd1KeyActiveDslProg S b).totalQueries lcDdhW lcZeroWS b.q_total = 4 * b.q_total ^ 2 := by
  have hPre : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
      (st : Var Γ₁ sig1KeyActiveStTy) (q : Var Γ₂ keyIndQueryTy),
      (sig1KeyActivePreDispatchC S b.q_total (Δ := Δ) st q).queries lcDdhW lcZeroWS = 0 := fun _ _ => by
    simp [sig1KeyActivePreDispatchC, sig1KeyActiveInitPrinB, sig1KeyTargetGenSpkB,
      sig1KeyActiveInitiateCheckC, extract1KeyActiveC, letV, Comp.queries]
  have hH : (sig1KeyActiveHandleC S b.q_total).queries lcDdhW lcZeroWS = 4 * b.q_total := by
    simp [sig1KeyActiveHandleC, hPre,
      SignalPqxdh.Security.ReductionDsl.KeyInd.liftGdhToSigDdh_ddhQueries,
      ReductionDsl.Comp.rename_queries, gdhHandle2_chalQueries, letV, Comp.queries]
  dsimp only [CostedReduction.totalQueries, sigKeyInd1KeyActiveDslProg, keyIndCodec]
  rw [hH]; simp only [bindV_queries, s1Prim_ddhQueries, Comp.queries]; ring

private theorem sig1KeyActiveHandleC_primQueries_le (S : Setup) (K : Nat) :
    (sig1KeyActiveHandleC S K).queries lcPrimW lcZeroWS ≤ 160 + 76 * S.N_dh + 16 * S.N_sess_tot := by
  have hExt : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
      (st : Var Γ₁ sig1KeyActiveStTy) (bu : Var Γ₂ preKeyBundleTy),
      (extract1KeyActiveC S K (Δ := Δ) st bu).queriesUB lcPrimW lcZeroWS =
        2 * min K S.N_dh + 2 := fun _ _ => by
    simp only [extract1KeyActiveC, bindV_queriesUB, s1Prim_primUB, letV_queriesUB,
      honestPeerC_primUB, qSigVerify_queriesUB, Comp.queriesUB]
  have hPre : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
      (st : Var Γ₁ sig1KeyActiveStTy) (q : Var Γ₂ keyIndQueryTy),
      (sig1KeyActivePreDispatchC S K (Δ := Δ) st q).queriesUB lcPrimW lcZeroWS =
        4 * min K S.N_dh + 7 := fun _ _ => by
    simp only [sig1KeyActivePreDispatchC, sig1KeyActiveInitPrinB, sig1KeyTargetGenSpkB,
      sig1KeyActiveInitiateCheckC, letV_queriesUB, bindV_queriesUB, caseOptV_queriesUB,
      caseSumV_queriesUB, s1Prim_primUB, hExt, qSigDdhSign_primUB, sBytes32_queriesUB,
      sRandom64_queriesUB, qX25519Base_queriesUB, qKemKeyGen_queriesUB, Comp.queriesUB]; ring
  have h := Comp.queries_le_queriesUB lcPrimW lcZeroWS (sig1KeyActiveHandleC S K)
  have hUB : (sig1KeyActiveHandleC S K).queriesUB lcPrimW lcZeroWS =
      160 + 76 * min K S.N_dh + 16 * min K S.N_sess_tot := by
    simp only [sig1KeyActiveHandleC, letV_queriesUB, bindV_queriesUB, caseSumV_queriesUB, hPre,
      SignalPqxdh.Security.ReductionDsl.KeyInd.liftGdhToSigDdh_primUB,
      ReductionDsl.Comp.rename_queriesUB, gdhHandle2_primUB, Comp.queriesUB]; ring
  have := Nat.min_le_right K S.N_dh; have := Nat.min_le_right K S.N_sess_tot
  rw [hUB] at h; omega

private theorem shcrKeyInd1KeyActiveDslProg_totalPrimQueries_le (S : Setup) (b : QueryBudget) :
    (shcrKeyInd1KeyActiveDslProg S b).totalQueries primW primWS b.q_total ≤ primQueryBudget S b := by
  have md := Nat.min_le_right (keyIndLoopBound b) S.N_dh
  have ms := Nat.min_le_right (keyIndLoopBound b) S.N_sess_tot
  have hPost : ∀ {Γ₁ Γ₂ Δ : List PT} (s : Var Γ₁ shcrStTy) (q : Var Γ₂ keyIndQueryTy)
      [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      (shcr1KeyActivePostC (Δ := Δ) S (keyIndLoopBound b) s q).queries primW primWS ≤
        18 + S.N_dh * 18 + S.N_sess_tot * 8 := by
    intro Γ₁ Γ₂ Δ s q _ _
    have hI : ∀ {Γ₁' Γ₂' Δ' : List PT} [Ext Γ₁' Δ'] [Ext Γ₂' Δ']
        (st : Var Γ₁' keyIndStateTy) (u : Var Γ₂' .nat),
        (initPrin1KeyB (Δ := Δ') (keyIndLoopBound b) st u).queries primW primWS = 1 :=
      fun _ _ => by simp [initPrin1KeyB, bindV, Comp.queries]
    have hG : ∀ {Δ' : List PT} [Ext Γ₁ Δ'] (x : Var Δ' (.prod .nat .nat)),
        (shcrActiveGenSpkB (Δ := Δ') S (keyIndLoopBound b) s x).queries primW primWS = 4 :=
      fun _ => by simp [shcrActiveGenSpkB, genSpkB, caseOptV, bindV, Comp.queries]
    simp only [shcr1KeyActivePostC, shcrActivePostTailC, caseSumV, onBase_queries, hI,
      corruptB_queries, hG, genOpkB_queries, shcrInitiateC_queries, shcrAcceptB_true_queries,
      shcrAcceptB_false_queries, testB_queries, roB_queries, revealDhB_queries, revealB_queries,
      registerB_queries, revealSpkB_queries, Comp.queries]; omega
  have h1 : (shcrKeyInd1KeyActiveDslProg S b).handlePre.queries primW primWS ≤
      16 * (4 * S.N_dh + S.N_sess_tot + 4) := by
    change (shcr1KeyActivePreC S (keyIndLoopBound b) (Γ₁ := [shcrStTy, keyIndQueryTy])
      (Γ₂ := [keyIndQueryTy]) (Δ := [shcrStTy, keyIndQueryTy]) .zero .zero).queries primW primWS ≤ _
    simp only [shcr1KeyActivePreC, pauseCheckC, tryPauseC, preCheckC_queries, checkSigsC_queries,
      bindV, letV, caseOptV, caseSumV, Comp.queries]
    have := hPost (Γ₁ := [shcrStTy, keyIndQueryTy]) (Γ₂ := [keyIndQueryTy])
      (Δ := (.opt pauseTy) :: [shcrStTy, keyIndQueryTy]) .zero .zero
    omega
  have h2 : (shcrKeyInd1KeyActiveDslProg S b).handlePost.queries primW primWS ≤
      16 * (4 * S.N_dh + S.N_sess_tot + 4) :=
    (hPost (Γ₁ := [shcrStTy, keyIndQueryTy]) (Γ₂ := [keyIndQueryTy])
      (Δ := [shcrStTy, keyIndQueryTy]) .zero .zero).trans (by omega)
  have h3 : (shcrKeyInd1KeyActiveDslProg S b).resume.queries primW primWS ≤
      16 * (4 * S.N_dh + S.N_sess_tot + 4) :=
    (shcrKeyIndProg_resume_primQueries_le S b.q_total (keyIndLoopBound b)).trans (by omega)
  have hFin : (shcrKeyInd1KeyActiveDslProg S b).finish.queries primW primWS = b.q_total :=
    shcrKeyIndProg_finish_primQueries S b.q_total (keyIndLoopBound b)
  have hInit : (shcrKeyInd1KeyActiveDslProg S b).init.queries primW primWS = 0 := by
    dsimp only [shcrKeyInd1KeyActiveDslProg]; split_ifs <;> simp [bindV, Comp.queries]
  have hCh : (shcrKeyInd1KeyActiveDslProg S b).chDone.queries primW primWS = 0 := rfl
  simp only [TwoStageCostedReduction.totalQueries, primQueryBudget, hFin, hInit, hCh, Nat.zero_max]
  have := Nat.mul_le_mul_left b.q_total (max_le h1 h2); nlinarith

private theorem genSpk1KeyActiveGdhB_queries_prim_le (K : Nat) {Γ₁ Γ₂ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] (stA : Var Γ₁ gdh1KeyActiveStateTy) (x : Var Γ₂ (.prod .nat .nat)) :
    (genSpk1KeyActiveGdhB K (Δ := Δ) stA x).queries wPrim1Key wsZero1Key ≤ 4 := by
  simp only [genSpk1KeyActiveGdhB, Comp.queries, letV_queries, bindV_queries, caseOptV_queries,
    liftGdhComp_queries_prim, gPrim_queries_wPrimGdh, sigChalQ_dsl_queries_prim, sBytes32_queries,
    sRandom64_queries, qX25519Base_queries, qKemKeyGen_queries]
  have hSub : (genSpkGdhActiveB K (Γ₁ := paramsTy :: gdh1KeyStateTy :: Δ)
      (Γ₂ := simTy :: paramsTy :: gdh1KeyStateTy :: Δ)
      (Γ₃ := keyIndStateTy :: simTy :: paramsTy :: gdh1KeyStateTy :: Δ) (Γ₄ := Γ₂)
      (Δ := .nat :: keyIndStateTy :: simTy :: paramsTy :: gdh1KeyStateTy :: Δ)
      .zero .zero .zero x).queries wPrimGdh wsZero ≤ 4 := by
    refine le_trans (Comp.queries_le_queriesUB wPrimGdh wsZero _) ?_
    simp only [genSpkGdhActiveB, letV_queriesUB, bindV_queriesUB, caseOptV_queriesUB,
      gPrim_queriesUB_wPrimGdh, sBytes32_queriesUB, sRandom64_queriesUB, qX25519Base_queriesUB,
      qKemKeyGen_queriesUB, qSigSign_queriesUB, Comp.queriesUB]; omega
  omega

private theorem initiateActiveGdhB_queries_prim_le (S : Setup) (K : Nat) (hasOpk : Bool)
    {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (stA : Var Γ₁ gdh1KeyActiveStateTy) (x : Var Γ₂ initQTy) :
    (initiateActiveGdhB S K hasOpk (Δ := Δ) stA x).queries wPrim1Key wsZero1Key ≤
      153 + 72 * S.N_dh + 16 * S.N_sess_tot := by
  simp only [initiateActiveGdhB, letV_queries, bindV_queries, liftGdhComp_queries_prim,
    Comp.queries, add_zero]
  refine le_trans (Comp.queries_le_queriesUB wPrimGdh wsZero _) ?_
  have := Nat.min_le_right K S.N_dh; have := Nat.min_le_right K S.N_sess_tot
  cases hasOpk <;> (
    simp only [initiateGdhActiveInnerB, letV_queriesUB, bindV_queriesUB, caseOptV_queriesUB,
      gPrim_queriesUB_wPrimGdh, koskBundleOkPowsC_primUB, resolveSigPkC_primUB,
      lookupSpkSkC_primUB, honestPeerC_primUB, checkProvC_primUB, findHonestC_primUB,
      chooseInitRandC_primUB, computePosC_primUB, computeOptPosInitC_primUB, fgPatchC_primUB,
      sBytes32_queriesUB, qX25519Base_queriesUB, qSigVerify_queriesUB, qKemEncaps_queriesUB,
      Comp.queriesUB, ↓reduceIte, Bool.false_eq_true]; linarith)

private theorem caseSumV_queries_le {Γ : List PT} {τ₁ τ₂ τ : PT}
    (w : pqSigAndDdhIface.Tag → ℕ) (ws : pqSigAndDdhIface.smp.Samp → ℕ)
    (x : Var Γ (.sum τ₁ τ₂))
    (kl : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps pqSigAndDdhIface (τ₁ :: Γ) τ)
    (kr : Var (τ₂ :: Γ) τ₂ → Comp pqxdhOps pqSigAndDdhIface (τ₂ :: Γ) τ) {c : ℕ}
    (hl : (kl .zero).queries w ws ≤ c) (hr : (kr .zero).queries w ws ≤ c) :
    (caseSumV (v x) kl kr).queries w ws ≤ c := by
  rw [caseSumV_queries]; exact Nat.max_le.mpr ⟨hl, hr⟩

private theorem fgKeyInd1KeyGapDhActiveDslProg_ddhQueries_le (S : Setup) (b : QueryBudget) :
    (fgKeyInd1KeyGapDhActiveDslProg S b).totalQueries lcDdhW lcZeroWS b.q_total ≤
      4 * b.q_total ^ 2 + b.q_total + S.N_dh + S.N_sess_tot := by
  change (fgKeyInd1KeyGapDhActiveDslProg S b).totalQueries wDdh1Key wsZero1Key b.q_total ≤ _
  have hI : (fgKeyInd1KeyGapDhActiveDslProg S b).init.queries wDdh1Key wsZero1Key = 0 := by
    have hP : (initParams1KeyActiveC S b
        (Γ₁ := .prod (B 32) (B 32) :: [.prod (B 32) (B 32)])
        (Δ := .prod (B 32) (B 32) :: [.prod (B 32) (B 32)]) .zero).queries wDdhGdh wsZero = 0 :=
      initParams1KeyActiveC_queries_zero S b .zero _
    simp [fgKeyInd1KeyGapDhActiveDslProg, liftGdhComp_queries_ddh, hP, letV, bindV, Comp.queries]
  have hInitDdh : ∀ (hasOpk : Bool) {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
      (stA : Var Γ₁ gdh1KeyActiveStateTy) (x : Var Γ₂ initQTy),
      (initiateActiveGdhB S b.q_total hasOpk (Δ := Δ) stA x).queries wDdh1Key wsZero1Key ≤
        4 * b.q_total := fun _ _ _ => by
    simp only [initiateActiveGdhB, initiateGdhActiveInnerB, letV_queries, bindV_queries,
      caseOptV_queries, liftGdhComp_queries_ddh, gPrim_queries_wDdhGdh, computePosC_chal,
      computeOptPosInitC_chal, fgPatchC_chal, chooseInitRandC_chal, Comp.queries]; omega
  have hH : (gdh1KeyActiveHandle S b.q_total).queries wDdh1Key wsZero1Key ≤ 4 * b.q_total := by
    unfold gdh1KeyActiveHandle
    refine caseSumV_queries_le _ _ _ _ _ (by simp [initPrin1KeyActiveGdhB, Comp.queries]) <|
      caseSumV_queries_le _ _ _ _ _
        (by simp [callGdhActiveHandle, gdhHandle2_chalQueries, Comp.queries]) <|
      caseSumV_queries_le _ _ _ _ _
        (by simp [genSpk1KeyActiveGdhB, genSpkGdhActiveB, letV, bindV, caseOptV, Comp.queries]) <|
      caseSumV_queries_le _ _ _ _ _ (by simp [genOpkActiveGdhB, Comp.queries]) <|
      caseSumV_queries_le _ _ _ _ _ (hInitDdh true _ _) <|
      caseSumV_queries_le _ _ _ _ _ (hInitDdh false _ _)
        (by simp [callGdhActiveHandle, gdhHandle2_chalQueries, Comp.queries])
  have hF : (gdh1KeyActiveFinish S b.q_total).queries wDdh1Key wsZero1Key ≤
      b.q_total + S.N_dh + S.N_sess_tot := by
    have := Nat.min_le_right b.q_total S.N_dh; have := Nat.min_le_right b.q_total S.N_sess_tot
    simp only [gdh1KeyActiveFinish, letV_queries, renameComp_queries, liftGdhComp_queries_ddh,
      gdhFinish_chalQueries]; omega
  dsimp only [CostedReduction.totalQueries]; rw [hI]
  change 0 + b.q_total * (gdh1KeyActiveHandle S b.q_total).queries wDdh1Key wsZero1Key +
    (gdh1KeyActiveFinish S b.q_total).queries wDdh1Key wsZero1Key ≤ _
  have := Nat.mul_le_mul_left b.q_total hH
  have : b.q_total * (4 * b.q_total) = 4 * b.q_total ^ 2 := by ring
  omega

private theorem gdh1KeyActiveHandle_queries_prim_le (S : Setup) (K : Nat) :
    (gdh1KeyActiveHandle S K).queries wPrim1Key wsZero1Key ≤ 153 + 72 * S.N_dh + 16 * S.N_sess_tot := by
  have hGdh := gdhHandle2_primQueries_le S K
  unfold gdh1KeyActiveHandle
  refine caseSumV_queries_le _ _ _ _ _
      (by simp only [initPrin1KeyActiveGdhB, letV_queries, bindV_queries, liftGdhComp_queries_prim,
            gPrim_queries_wPrimGdh, sBytes32_queries, qX25519Base_queries, Comp.queries]; omega) <|
    caseSumV_queries_le _ _ _ _ _
      (by simp only [callGdhActiveHandle, letV_queries, bindV_queries, renameComp_queries,
            liftGdhComp_queries_prim, Comp.queries]; omega) <|
    caseSumV_queries_le _ _ _ _ _ ((genSpk1KeyActiveGdhB_queries_prim_le _ _ _).trans (by omega)) <|
    caseSumV_queries_le _ _ _ _ _
      (by simp only [genOpkActiveGdhB, letV_queries, bindV_queries, liftGdhComp_queries_prim,
            gPrim_queries_wPrimGdh, sBytes32_queries, qX25519Base_queries, Comp.queries]; omega) <|
    caseSumV_queries_le _ _ _ _ _ (initiateActiveGdhB_queries_prim_le S K true _ _) <|
    caseSumV_queries_le _ _ _ _ _ (initiateActiveGdhB_queries_prim_le S K false _ _)
      (by simp only [callGdhActiveHandle, letV_queries, bindV_queries, renameComp_queries,
            liftGdhComp_queries_prim, Comp.queries]; omega)

end DslQueries

section PotHelpers
set_option allowUnsafeReducibility true
attribute [local implicit_reducible] pqChalIface pqPrimIface gapDhDdhOracle sigAndDdhOracle pqSamplers
attribute [local simp] Expr.eval Env.get Ext.step_wk Ext.refl_wk

private theorem letV_s1_eval {Γ : List PT} {τ₁ τ₂ : PT} (e : Expr pqxdhOps Γ τ₁)
    (k : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps pqSigAndDdhIface (τ₁ :: Γ) τ₂) (env : Env Γ) :
    (letV e k).eval env = (k .zero).eval (.cons (e.eval env) env) := by simp [letV, Comp.eval]

private theorem potC_gdh_bind1 (m : ℕ+) {Γ : List PT} {τ₂ : PT} {Pot : τ₂.denote → ℕ}
    (arg : Expr pqxdhOps Γ (B m)) (k : Comp pqxdhOps pqSigAndDdhIface (B 64 :: Γ) τ₂) (env : Env Γ)
    {r n : ℕ} (hk : ∀ x, PotOK isSigChal1KeyQ Pot (k.eval (.cons x env)) r) (hmn : 1 + r ≤ n) :
    PotOK isSigChal1KeyQ Pot ((Comp.bind (sigChalQ_dsl m arg) k).eval env) n :=
  potC_bind lcSigW lcZeroWS hwSigChal1Key hUSigChal1Key _ k env hk
    (by have : (sigChalQ_dsl m arg).queries lcSigW lcZeroWS = 1 := rfl; omega)

private theorem sigActive_pot_eval {S : Setup} {ch out : PT}
    (R : CostedReduction pqxdhOps pqSigAndDdhIface (keyIndSpec S) (keyIndCodec S) ch .unit .bool out)
    (Pot : R.σ.denote → ℕ) (B0 : ℕ) (c : ch.denote)
    (A : Unit → OracleComp (unifSpec + keyIndSpec S) Bool)
    (hInit : PotOK isSigChal1KeyQ (fun p => Pot p.2) (R.init.eval (.cons c .nil)) B0)
    (hHandle : ∀ (q : keyIndQueryTy.denote) (st : R.σ.denote),
      PotOK isSigChal1KeyQ (fun r => Pot r.2) (R.handle.eval (.cons st (.cons q .nil))) (Pot st))
    (hFin : ∀ (st : R.σ.denote) (bOut : Bool),
      PotOK isSigChal1KeyQ (fun _ => 0) (R.finish.eval (.cons st (.cons bOut .nil))) (Pot st)) :
    (R.eval A c).IsQueryBoundP (fun q => isSigChalQuery q = true) B0 := by
  unfold CostedReduction.eval CostedReduction.impl
  exact PotOK.toQueryBound (P := isSigChal1KeyQ) (B := fun _ => 0)
    (PotOK.bindPot hInit fun as =>
      PotOK.bindPot (B₁ := fun x : Bool × R.σ.denote => Pot x.2)
        (potOK_simulateQ_handlerImpl Pot hUSigChal1Key R.handle hHandle (A as.1) as.2)
        fun bs => hFin bs.2 bs.1) (fun _ => rfl)

private def sigActivePot (st : sig1KeyActiveStTy.denote) : ℕ := sigPot1Key st.2
private def preActivePot (m : ℕ) : (S1ARS.denote ⊕ Unit) → ℕ
  | .inl r => sigActivePot r.2 | .inr () => m

private theorem sig1KeyActivePreDispatchC_potOK (S : Setup) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] (st : Var Γ₁ sig1KeyActiveStTy) (q : Var Γ₂ keyIndQueryTy)
    (env : Env Δ) {n : ℕ}
    (hn : sigActivePot ((v st : Expr pqxdhOps Δ sig1KeyActiveStTy).eval env) ≤ n) :
    PotOK isSigChal1KeyQ (preActivePot n) ((sig1KeyActivePreDispatchC S K st q).eval env) n := by
  let B := preActivePot n; let T := Ty.sum S1ARS .unit
  have hRet : ∀ {Δ'} (e : Expr pqxdhOps Δ' T) (env' : Env Δ'), B (e.eval env') ≤ n →
      PotOK isSigChal1KeyQ B ((Comp.ret e : Comp pqxdhOps pqSigAndDdhIface Δ' T).eval env') n :=
    fun _ _ h => @potC_s1_ret _ T B _ _ n h
  have hInr : ∀ {Δ'} (env' : Env Δ'),
      PotOK isSigChal1KeyQ B ((Comp.ret (.inr .unit) : Comp pqxdhOps pqSigAndDdhIface Δ' T).eval env') n :=
    fun _ => hRet _ _ (by simp [B, preActivePot])
  have hInit : ∀ {Δ'} [Ext Γ₁ Δ'] (u : Var Δ' .nat) (env' : Env Δ'),
      sigActivePot ((v st : Expr pqxdhOps Δ' sig1KeyActiveStTy).eval env') ≤ n →
      PotOK isSigChal1KeyQ (fun r : S1ARS.denote => sigActivePot r.2)
        ((sig1KeyActiveInitPrinB K st u).eval env') n := fun u env' hn' => by
    unfold sig1KeyActiveInitPrinB; rw [letV_s1_eval]; unfold bindV
    exact @potC_s1_ite _ S1ARS _ _ _ _ _ n
      (fun _ => @potC_s1_ret _ S1ARS _ _ _ n (by simpa [sigActivePot, sigPot1Key, v] using hn'))
      (fun _ => @potC_s1_bind0 _ _ S1ARS _ _ _ _ n (by simp) fun _ =>
        @potC_s1_bind0 _ _ S1ARS _ _ _ _ n (by simp) fun _ => @potC_s1_ret _ S1ARS _ _ _ n
          (by simpa [sigActivePot, sigPot1Key, saInner, s1Upd, s1Mk, s1Budget, v] using hn'))
  have hCheck : ∀ {Δ'} [Ext Γ₁ Δ'] (x : Var Δ' initQTy) (env' : Env Δ'),
      sigActivePot ((v st : Expr pqxdhOps Δ' sig1KeyActiveStTy).eval env') ≤ n →
      PotOK isSigChal1KeyQ B ((sig1KeyActiveInitiateCheckC S K st x).eval env') n := fun x env' hn' => by
    unfold sig1KeyActiveInitiateCheckC; rw [letV_s1_eval]; unfold bindV
    refine @potC_s1_bind0 _ _ T B _ _ _ n (by simp [extract1KeyActiveC, letV, bindV, Comp.queries]) fun _ =>
      @potC_s1_ite _ T B _ _ _ _ n
        (fun _ => hRet _ _ (by simpa [B, preActivePot, sigActivePot, sigPot1Key, saInner, s1Upd, s1Mk, s1Budget, v] using hn'))
        (fun _ => hRet _ _ (by simp [B, preActivePot]))
  unfold sig1KeyActivePreDispatchC caseSumV bindV
  refine @potC_s1_ite _ T B _ _ _ env n (fun _ => hRet _ _ (by simpa [B, preActivePot, sigActivePot, sigPot1Key, v] using hn)) fun _ =>
    @potC_s1_caseSum _ _ _ T B _ _ _ env n
      (fun u _ => PotOK.bindPot (hInit .zero (.cons u env) (by simpa [sigActivePot, v] using hn))
        fun _ => @potC_s1_ret _ T B _ _ _ (by simp [B, preActivePot, v])) fun _ _ =>
    @potC_s1_caseSum _ _ _ T B _ _ _ _ n (fun _ _ => hInr _) fun _ _ =>
    @potC_s1_caseSum _ _ _ T B _ _ _ _ n
      (fun _ _ => @potC_s1_ite _ T B _ _ _ _ n
        (fun _ => by
          rw [letV_s1_eval]
          exact PotOK.bindPot (B₁ := fun r : S1RS.denote => sigPot1Key r.2)
            (sig1KeyTargetGenSpkB_potOK K .zero .zero _ (by simpa [sigActivePot, sigPot1Key, saInner, v] using hn))
            fun _ => @potC_s1_ret _ T B _ _ _ (by simp [B, preActivePot, sigActivePot, v]))
        (fun _ => hInr _)) fun _ _ =>
    @potC_s1_caseSum _ _ _ T B _ _ _ _ n (fun _ _ => hInr _) fun _ _ =>
    @potC_s1_caseSum _ _ _ T B _ _ _ _ n (fun _ _ => hCheck .zero _ (by simpa [sigActivePot, v] using hn)) fun _ _ =>
    @potC_s1_caseSum _ _ _ T B _ _ _ _ n (fun _ _ => hCheck .zero _ (by simpa [sigActivePot, v] using hn)) (fun _ _ => hInr _)

private theorem sigKeyInd1KeyActiveDslProg_sigBounded (S : Setup) (b : QueryBudget)
    (A : Unit → OracleComp (unifSpec + keyIndSpec S) Bool) (pk : Bytes) :
    ((sigKeyInd1KeyActiveDslProg S b).eval A pk).IsQueryBoundP
      (fun q => isSigChalQuery q = true) (2 * min S.N_spk_tot S.N_recv) := by
  have hLift0 : ∀ {Γ : List PT} {t : PT} (c : Comp pqxdhOps pqGapDhIface Γ t),
      (liftGdhToSigDdh c).queries lcSigW lcZeroWS = 0 := fun c => by
    induction c with | query g _ => rcases g with _ | ⟨⟩ <;> rfl | sample _ _ => rfl | _ => simp_all [liftGdhToSigDdh, Comp.queries]
  have hHandle (q : keyIndQueryTy.denote) (st : sig1KeyActiveStTy.denote) :
      PotOK isSigChal1KeyQ (fun r : S1ARS.denote => sigActivePot r.2)
        ((sig1KeyActiveHandleC S b.q_total).eval (.cons st (.cons q .nil))) (sigActivePot st) := by
    unfold sig1KeyActiveHandleC caseSumV
    change PotOK isSigChal1KeyQ _ ((Comp.bind (sig1KeyActivePreDispatchC S b.q_total .zero (.succ .zero)) _).eval _) _
    refine PotOK.bindPot (sig1KeyActivePreDispatchC_potOK S b.q_total .zero (.succ .zero) (.cons st (.cons q .nil)) le_rfl) fun pre => ?_
    refine @potC_s1_caseSum _ _ _ S1ARS (fun r => sigActivePot r.2) _ _ _ _
      (preActivePot (sigActivePot st) pre) (fun _ hres => ?_) (fun u hu => ?_)
    · simp only [Expr.eval, v, Ext.refl_wk] at hres; subst hres
      exact @potC_s1_ret _ S1ARS (fun r => sigActivePot r.2) _ _ _ (by simp [preActivePot, v])
    · simp only [Expr.eval, v, Ext.refl_wk] at hu; subst hu; cases u; iterate 2 rw [letV_s1_eval]
      exact @potC_s1_bind0 _ _ S1ARS (fun r => sigActivePot r.2) _ _ _ (sigActivePot st) (hLift0 _) fun _ =>
        @potC_s1_ret _ S1ARS (fun r => sigActivePot r.2) _ _ (sigActivePot st) (by simp [sigActivePot, sigPot1Key, v])
  refine sigActive_pot_eval (sigKeyInd1KeyActiveDslProg S b) sigActivePot _ pk A
    ?_ hHandle (fun st _ => @potC_s1_ret _ _ _ _ _ _ (Nat.zero_le _))
  dsimp only [sigKeyInd1KeyActiveDslProg]; unfold bindV
  exact @potC_s1_bind0 _ _ (.prod .unit sig1KeyActiveStTy) _ _ _ _ _ (by simp) fun _ =>
    @potC_s1_bind0 _ _ (.prod .unit sig1KeyActiveStTy) _ _ _ _ _ (by simp) fun _ =>
    @potC_s1_ret _ (.prod .unit sig1KeyActiveStTy) _ _ _ _ (by simp [sigActivePot, sigPot1Key, activeSigBudget])

private abbrev G1ARS : PT := .prod keyIndRespTy gdh1KeyActiveStateTy
private def gdhActivePot (stA : gdh1KeyActiveStateTy.denote) : ℕ := 2 * stA.1.2

section
attribute [local irreducible] gdhHandle2
private theorem gdh1KeyActiveHandle_potOK (S : Setup) (K : ℕ)
    (stA : gdh1KeyActiveStateTy.denote) (q : keyIndQueryTy.denote) :
    PotOK isSigChal1KeyQ (fun r : G1ARS.denote => gdhActivePot r.2)
      ((gdh1KeyActiveHandle S K).eval (.cons stA (.cons q .nil))) (gdhActivePot stA) := by
  let P := fun r : G1ARS.denote => gdhActivePot r.2
  have hCall : ∀ {Δ} (sV : Var Δ gdh1KeyActiveStateTy) (qV : Var Δ keyIndQueryTy) (env : Env Δ),
      gdhActivePot ((v sV : Expr pqxdhOps Δ gdh1KeyActiveStateTy).eval env) ≤ gdhActivePot stA →
      PotOK isSigChal1KeyQ P ((callGdhActiveHandle S K sV qV).eval env) (gdhActivePot stA) := fun sV qV env hn => by
    unfold callGdhActiveHandle; (repeat rw [letV_s1_eval]); unfold bindV
    exact @potC_s1_bind0 _ _ G1ARS P _ _ _ _
        (by change (renameComp _ (liftGdhComp (gdhHandle2 S K))).queries wSig1Key wsZero1Key = 0
            rw [renameComp_queries, liftGdhComp_queries_sig])
      fun _ => @potC_s1_ret _ G1ARS P _ _ _ (by simpa [P, gdhActivePot, v] using hn)
  have hInitP : ∀ {Γ₁ Γ₂ Δ} [Ext Γ₁ Δ] [Ext Γ₂ Δ] (sV : Var Γ₁ gdh1KeyActiveStateTy) (u : Var Γ₂ .nat) (env : Env Δ),
      gdhActivePot ((v sV : Expr pqxdhOps Δ gdh1KeyActiveStateTy).eval env) ≤ gdhActivePot stA →
      PotOK isSigChal1KeyQ P ((initPrin1KeyActiveGdhB K sV u).eval env) (gdhActivePot stA) := fun sV u env hn => by
    unfold initPrin1KeyActiveGdhB; iterate 4 rw [letV_s1_eval]
    refine @potC_s1_ite _ G1ARS P _ _ _ _ _
      (fun _ => @potC_s1_ret _ G1ARS P _ _ _ (by simpa [P, gdhActivePot, v] using hn)) fun _ => ?_
    rw [letV_s1_eval]; unfold bindV
    refine @potC_s1_bind0 _ _ G1ARS P _ _ _ _ (liftGdhComp_queries_sig _) fun _ =>
      @potC_s1_bind0 _ _ G1ARS P _ _ _ _ (liftGdhComp_queries_sig _) fun _ => ?_
    iterate 2 rw [letV_s1_eval]
    exact @potC_s1_ret _ G1ARS P _ _ _ (by simpa [P, gdhActivePot, v] using hn)
  have hGenSpk : ∀ {Γ₁ Γ₂ Δ} [Ext Γ₁ Δ] [Ext Γ₂ Δ] (sV : Var Γ₁ gdh1KeyActiveStateTy) (x : Var Γ₂ (.prod .nat .nat)) (env : Env Δ),
      gdhActivePot ((v sV : Expr pqxdhOps Δ gdh1KeyActiveStateTy).eval env) ≤ gdhActivePot stA →
      PotOK isSigChal1KeyQ P ((genSpk1KeyActiveGdhB K sV x).eval env) (gdhActivePot stA) := fun sV x env hn => by
    unfold genSpk1KeyActiveGdhB; iterate 5 rw [letV_s1_eval]
    refine @potC_s1_ite _ G1ARS P _ _ _ _ _
      (fun _ => @potC_s1_ite _ G1ARS P _ _ _ _ _
        (fun _ => @potC_s1_ret _ G1ARS P _ _ _ (by simpa [P, gdhActivePot, v] using hn)) fun _ => by
          unfold caseOptV
          refine @potC_s1_caseOpt _ _ _ P _ _ _ _ _
            (fun _ => @potC_s1_ret _ G1ARS P _ _ _ (by simpa [P, gdhActivePot, v] using hn))
            fun _ _ => @potC_s1_ite _ G1ARS P _ _ _ _ _
              (fun _ => @potC_s1_ret _ G1ARS P _ _ _ (by simpa [P, gdhActivePot, v] using hn)) fun hb => ?_
          let bud : ℕ := (env.get (Ext.wk sV)).1.2
          simp only [Expr.eval, natEq, v, Env.get, Ext.step_wk, Ext.refl_wk, decide_eq_false_iff_not] at hb
          have hb' : bud ≠ 0 := hb
          have hn' : 2 * bud ≤ gdhActivePot stA := by simpa [bud, gdhActivePot, v] using hn
          rw [letV_s1_eval]; unfold bindV
          refine @potC_s1_bind0 _ _ G1ARS P _ _ _ _ (liftGdhComp_queries_sig _) fun _ =>
            @potC_s1_bind0 _ _ G1ARS P _ _ _ _ (liftGdhComp_queries_sig _) fun _ => ?_
          iterate 2 rw [letV_s1_eval]
          exact @potC_gdh_bind1 33 _ _ _ _ _ _ (gdhActivePot stA - 1) (gdhActivePot stA) (fun _ =>
            @potC_s1_bind0 _ _ G1ARS P _ _ _ _ (liftGdhComp_queries_sig _) fun _ =>
            @potC_s1_bind0 _ _ G1ARS P _ _ _ _ (liftGdhComp_queries_sig _) fun _ =>
            @potC_gdh_bind1 1569 _ _ _ _ _ _ (gdhActivePot stA - 2) (gdhActivePot stA - 1)
              (fun _ => @potC_s1_ret _ G1ARS P _ _ _ (by change 2 * (bud - 1) ≤ gdhActivePot stA - 2; omega)) (by omega)) (by omega))
      (fun _ => by
        unfold bindV
        exact @potC_s1_bind0 _ _ G1ARS P _ _ _ _ (liftGdhComp_queries_sig _) fun _ =>
          @potC_s1_ret _ G1ARS P _ _ _ (by simpa [P, gdhActivePot, v] using hn))
  have hGenOpk : ∀ {Γ₁ Γ₂ Δ} [Ext Γ₁ Δ] [Ext Γ₂ Δ] (sV : Var Γ₁ gdh1KeyActiveStateTy)
      (x : Var Γ₂ (.prod .nat (.prod .nat .nat))) (env : Env Δ),
      gdhActivePot ((v sV : Expr pqxdhOps Δ gdh1KeyActiveStateTy).eval env) ≤ gdhActivePot stA →
      PotOK isSigChal1KeyQ P ((genOpkActiveGdhB K sV x).eval env) (gdhActivePot stA) := fun sV x env hn => by
    unfold genOpkActiveGdhB; iterate 4 rw [letV_s1_eval]
    refine @potC_s1_ite _ G1ARS P _ _ _ _ _
      (fun _ => @potC_s1_ret _ G1ARS P _ _ _ (by simpa [P, gdhActivePot, v] using hn)) fun _ => ?_
    rw [letV_s1_eval]; unfold bindV
    refine @potC_s1_bind0 _ _ G1ARS P _ _ _ _ (liftGdhComp_queries_sig _) fun _ =>
      @potC_s1_bind0 _ _ G1ARS P _ _ _ _ (liftGdhComp_queries_sig _) fun _ => ?_
    iterate 2 rw [letV_s1_eval]
    exact @potC_s1_ret _ G1ARS P _ _ _ (by simpa [P, gdhActivePot, v] using hn)
  have hInitA (hasOpk : Bool) {Γ₁ Γ₂ Δ} [Ext Γ₁ Δ] [Ext Γ₂ Δ] (sV : Var Γ₁ gdh1KeyActiveStateTy)
      (x : Var Γ₂ initQTy) (env : Env Δ)
      (hn : gdhActivePot ((v sV : Expr pqxdhOps Δ gdh1KeyActiveStateTy).eval env) ≤ gdhActivePot stA) :
      PotOK isSigChal1KeyQ P ((initiateActiveGdhB S K hasOpk sV x).eval env) (gdhActivePot stA) := by
    unfold initiateActiveGdhB; (repeat rw [letV_s1_eval]); unfold bindV
    exact @potC_s1_bind0 _ _ G1ARS P _ _ _ _ (liftGdhComp_queries_sig _) fun _ =>
      @potC_s1_ret _ G1ARS P _ _ _ (by simpa [P, gdhActivePot, v] using hn)
  unfold gdh1KeyActiveHandle caseSumV
  exact @potC_s1_caseSum _ _ _ G1ARS P _ _ _ (.cons stA (.cons q .nil)) _ (fun _ _ => hInitP .zero .zero _ (by simp [gdhActivePot, v]))
    fun _ _ => @potC_s1_caseSum _ _ _ G1ARS P _ _ _ _ _ (fun _ _ => hCall (.succ (.succ .zero)) (.succ (.succ (.succ .zero))) _ (by simp [gdhActivePot, v]))
    fun _ _ => @potC_s1_caseSum _ _ _ G1ARS P _ _ _ _ _ (fun _ _ => hGenSpk .zero .zero _ (by simp [gdhActivePot, v]))
    fun _ _ => @potC_s1_caseSum _ _ _ G1ARS P _ _ _ _ _ (fun _ _ => hGenOpk .zero .zero _ (by simp [gdhActivePot, v]))
    fun _ _ => @potC_s1_caseSum _ _ _ G1ARS P _ _ _ _ _ (fun _ _ => hInitA true .zero .zero _ (by simp [gdhActivePot, v]))
    fun _ _ => @potC_s1_caseSum _ _ _ G1ARS P _ _ _ _ _ (fun _ _ => hInitA false .zero .zero _ (by simp [gdhActivePot, v]))
    fun _ _ => hCall (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))
      (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))) _ (by simp [gdhActivePot, v])
end

private theorem fgKeyInd1KeyGapDhActiveDslProg_sigBounded (S : Setup) (b : QueryBudget)
    (A : Unit → OracleComp (unifSpec + keyIndSpec S) Bool) (U V : Bytes) :
    ((fgKeyInd1KeyGapDhActiveDslProg S b).eval A (U, V)).IsQueryBoundP
      (fun q => isSigChalQuery q = true) (2 * min S.N_spk_tot S.N_recv) := by
  refine sigActive_pot_eval (fgKeyInd1KeyGapDhActiveDslProg S b) gdhActivePot _ (U, V) A
    ?_ (fun q st => gdh1KeyActiveHandle_potOK S b.q_total st q) (fun stA bOut => ?_)
  · dsimp only [fgKeyInd1KeyGapDhActiveDslProg]; rw [letV_s1_eval]; unfold bindV
    exact @potC_s1_bind0 _ _ (.prod .unit gdh1KeyActiveStateTy) _ _ _ _ _ (liftGdhComp_queries_sig _) fun _ =>
      @potC_s1_bind0 _ _ (.prod .unit gdh1KeyActiveStateTy) _ _ _ _ _ (liftGdhComp_queries_sig _) fun _ =>
      @potC_s1_ret _ (.prod .unit gdh1KeyActiveStateTy) _ _ _ _ (by simp [gdhActivePot, activeSigBudget])
  · dsimp only [fgKeyInd1KeyGapDhActiveDslProg]; unfold gdh1KeyActiveFinish; rw [letV_s1_eval]
    have h0 : (renameComp (twoVarRen .zero (.succ (.succ .zero))) (liftGdhComp (gdhFinish S b.q_total)) :
        Comp pqxdhOps pqSigAndDdhIface [gdhStateTy, gdh1KeyActiveStateTy, .bool] (B 32)).queries lcSigW lcZeroWS = 0 := by
      change (renameComp _ (liftGdhComp (gdhFinish S b.q_total))).queries wSig1Key wsZero1Key = 0; simp
    rw [show ∀ {Γ} (c : Comp pqxdhOps pqSigAndDdhIface Γ (B 32)) (env : Env Γ),
        c.eval env = (Comp.bind c (.ret (.var .zero))).eval env from fun _ _ => by simp [Comp.eval]]
    exact @potC_s1_bind0 _ _ (B 32) (fun _ => 0) _ _ _ _ h0 fun _ => @potC_s1_ret _ (B 32) (fun _ => 0) _ _ _ (Nat.zero_le _)

end PotHelpers

section ActiveBilinearDdh
open _root_.SignalPqxdh.Security.Sig1Key (embedGdhSigDdh)
open _root_.SignalPqxdh.Security.FgGapDh (GdhSimSpec)
open _root_.SignalPqxdh.Security.FgGapDh1Key (GdhSignSimSpec liftGdhToSign)

set_option allowUnsafeReducibility true
attribute [local implicit_reducible] Ty.denote pqChalIface pqPrimIface pqSigAndDdhIface
  pqGapDhIface sigAndDdhOracle sigAndDdhSpec SignalPqxdh.sigOracleSpec
  SignalPqxdh.gapDhOracleSpec gapDhDdhOracle pqSamplers Env.get Ext.wk

private abbrev ActSigDdhSpec := PrimBaseSpec + sigAndDdhOracle.spec

private def ActSigDdhStep {α : Type} (m : ℕ) (Q : α → Prop) (oa : OracleComp ActSigDdhSpec α) : Prop :=
  oa.IsQueryBoundP (fun q => isDdhChalQuery q = true) m ∧ ∀ x ∈ support oa, Q x

private theorem isQueryBoundP_of_map {ι : Type} {spec : OracleSpec ι} {α β : Type}
    (f : α → β) (oa : OracleComp spec α) (p : spec.Domain → Prop) [DecidablePred p] :
    ∀ {n : ℕ}, (f <$> oa).IsQueryBoundP p n → oa.IsQueryBoundP p n := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro n _; exact isQueryBoundP_pure p a n
  | query_bind q r ih =>
    intro n h
    rw [map_eq_bind_pure_comp, bind_assoc, isQueryBoundP_query_bind_iff] at h
    rw [isQueryBoundP_query_bind_iff]
    exact ⟨h.1, fun u => ih u (by rw [map_eq_bind_pure_comp]; exact h.2 u)⟩

private theorem inBoundsParams2_none (S : Setup) (U V Up : Bytes) (df om : Bool) (md : Nat) :
    InBoundsParams2 S (U, (V, (Up, (none, (df, (none, (none, (om, (none, md))))))))) :=
  Or.inr ⟨by simp, by simp, by simp, by simp⟩

private theorem ddhStep_gdhHandle2 (S : Setup) (K : Nat) (pa2 : params2Ty.denote)
    (hB : InBoundsParams2 S pa2) (sm : simTy.denote) (gq : KeyIndQuery S)
    {m : ℕ} {Q : List fgPatchEntryTy.denote → Prop}
    (h : DdhStep m (fun p => Q p.2.2.2.1)
      ((gdhHandle S K).eval (.cons (params2ToFlat S pa2, sm) (.cons ((keyIndCodec S).qenc gq) .nil)))) :
    DdhStep m (fun p => Q p.2.2.2.1)
      ((gdhHandle2 S K).eval (.cons (pa2, sm) (.cons ((keyIndCodec S).qenc gq) .nil))) := by
  have hEq := (gdhHandle2_eval_map_eq S K pa2 hB sm gq).1
  refine ⟨isQueryBoundP_of_map _ _ _ (by rw [hEq]; exact h.1), fun p hp => ?_⟩
  have hp' : (p.1, (params2ToFlat S p.2.1, p.2.2)) ∈
      support ((gdhHandle S K).eval
        (.cons (params2ToFlat S pa2, sm) (.cons ((keyIndCodec S).qenc gq) .nil))) := by
    rw [← hEq, support_map]; exact ⟨p, hp, rfl⟩
  exact h.2 _ hp'

private theorem act_hwDdh : ∀ (g : pqSigAndDdhIface.Tag) (x : (pqSigAndDdhIface.dom g).denote),
    isDdhChalQuery (pqSigAndDdhIface.enc g x) = true →
    1 ≤ SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight g := by
  intro g x hx
  rcases g with t | m | u
  · simp [pqSigAndDdhIface, pqChalIface, isDdhChalQuery] at hx
  · simp [pqSigAndDdhIface, pqChalIface, sigAndDdhOracle, isDdhChalQuery] at hx
  · rcases u with ⟨⟩; exact le_rfl

private theorem act_hUDdh : ∀ n : ℕ,
    (pqSigAndDdhIface.fwdU n).IsQueryBoundP (fun q => isDdhChalQuery q = true) 0 := fun n => by
  change IsQueryBoundP (liftM (OracleSpec.query (spec := ActSigDdhSpec) (.inl (.inl n)))) _ 0
  rw [isQueryBoundP_query_iff]; simp [isDdhChalQuery]

private theorem act_embedGdhSigDdh_step {α : Type} {m : ℕ} {Q : α → Prop}
    {oa : OracleComp (PrimBaseSpec + gapDhDdhOracle.spec) α} (h : DdhStep m Q oa) :
    ActSigDdhStep m Q (embedGdhSigDdh oa) := by
  have hQ : ∀ {β} (c : OracleComp (PrimBaseSpec + gapDhDdhOracle.spec) β) {n},
      c.IsQueryBoundP (fun q => q.isRight = true) n →
      (embedGdhSigDdh c).IsQueryBoundP (fun q => isDdhChalQuery q = true) n := by
    intro β c
    induction c using OracleComp.inductionOn with
    | pure _ => intro _ _; simp
    | query_bind q r ih =>
      intro n hq; rw [isQueryBoundP_query_bind_iff] at hq
      rcases q with pq | dq
      · change IsQueryBoundP (liftM (OracleSpec.query
          (spec := _root_.SignalPqxdh.Security.Sig1Key.SigDdhSimSpec) (.inl pq)) >>=
          fun u => embedGdhSigDdh (r u)) _ n
        rw [isQueryBoundP_query_bind_iff]
        exact ⟨Or.inl (by simp [isDdhChalQuery]), fun u => by
          simp only [isDdhChalQuery, Bool.false_eq_true, ↓reduceIte]
          exact ih u (by simpa using hq.2 u)⟩
      · change IsQueryBoundP (liftM (OracleSpec.query
          (spec := _root_.SignalPqxdh.Security.Sig1Key.SigDdhSimSpec) (.inr (.inr dq))) >>=
          fun u => embedGdhSigDdh (r u)) _ n
        rw [isQueryBoundP_query_bind_iff]
        exact ⟨Or.inr (hq.1.resolve_left (by simp)), fun u => by
          simp only [isDdhChalQuery, ↓reduceIte]
          exact ih u (by simpa using hq.2 u)⟩
  exact ⟨hQ oa h.1, fun x hx => h.2 x (mem_support_liftGdhToSign hx)⟩

private theorem act_simulateQ_ddhPhi {S : Setup} {σ : PT} {α : Type}
    (fgLOf : σ.denote → List fgPatchEntryTy.denote)
    (h : Comp pqxdhOps pqSigAndDdhIface [σ, (keyIndCodec S).Q] (.prod (keyIndCodec S).R σ))
    (hStepRo : ∀ st gq, isRoQ gq = true →
      ActSigDdhStep (4 * fgSDone (fgLOf st))
        (fun p => fgRDone (fgLOf p.2) ≤ fgRDone (fgLOf st) + 1 ∧ fgSDone (fgLOf p.2) = fgSDone (fgLOf st))
        (h.eval (.cons st (.cons ((keyIndCodec S).qenc gq) .nil))))
    (hStepSess : ∀ st gq, isSessQ gq = true →
      ActSigDdhStep (4 * (fgRDone (fgLOf st) + fgSDone (fgLOf st)))
        (fun p => SessPost (fgLOf st) (fgLOf p.2))
        (h.eval (.cons st (.cons ((keyIndCodec S).qenc gq) .nil))))
    (hStepOther : ∀ st gq, isRoQ gq = false → isSessQ gq = false →
      ActSigDdhStep 0 (fun p => fgLOf p.2 = fgLOf st)
        (h.eval (.cons st (.cons ((keyIndCodec S).qenc gq) .nil))))
    (oa : OracleComp (unifSpec + keyIndSpec S) α) :
    ∀ (r_rem s_rem : ℕ) (st : σ.denote),
      oa.IsQueryBoundP (_root_.ReductionDsl.onGame (G := keyIndSpec S) (fun t => isRoQ t = true)) r_rem →
      oa.IsQueryBoundP (_root_.ReductionDsl.onGame (G := keyIndSpec S) (fun t => isSessQ t = true)) s_rem →
      ((simulateQ (handlerImpl (C := keyIndCodec S) h) oa).run st).IsQueryBoundP
        (fun q => isDdhChalQuery q = true)
        (fgDdhPhi (fgRDone (fgLOf st)) (fgSDone (fgLOf st)) r_rem s_rem) := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _ _ _ _; simp [simulateQ_pure]
  | query_bind t mx ih =>
    intro r_rem s_rem st hRo hSess
    rw [isQueryBoundP_query_bind_iff] at hRo hSess
    rw [simulateQ_query_bind, StateT.run_bind]
    have hRunOf : ∀ {m : ℕ} {Q : ((keyIndCodec S).R.denote × σ.denote) → Prop} (gq : KeyIndQuery S),
        ActSigDdhStep m Q (h.eval (.cons st (.cons ((keyIndCodec S).qenc gq) .nil))) →
        (((handlerImpl (C := keyIndCodec S) h) (.inr gq)).run st).IsQueryBoundP
          (fun q => isDdhChalQuery q = true) m := fun gq hs => by
      simpa [handlerImpl] using isQueryBoundP_bind (n := _) (m := 0) hs.1
        (fun p _ => isQueryBoundP_pure _ ((keyIndCodec S).rdec gq p.1, p.2) 0)
    rcases t with uq | gq
    · have hStep0 : (((handlerImpl (C := keyIndCodec S) h) (.inl uq)).run st).IsQueryBoundP
          (fun q => isDdhChalQuery q = true) 0 := by
        simpa [handlerImpl] using isQueryBoundP_bind (n := 0) (m := 0) (act_hUDdh uq)
          (fun u _ => isQueryBoundP_pure _ (u, st) 0)
      refine (isQueryBoundP_bind (n := 0)
        (m := fgDdhPhi (fgRDone (fgLOf st)) (fgSDone (fgLOf st)) r_rem s_rem)
        hStep0 fun x hx => ?_).mono (by omega)
      simp only [handlerImpl, StateT.run_lift, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff] at hx
      obtain ⟨_, _, rfl⟩ := hx
      exact ih _ r_rem s_rem st (by simpa [_root_.ReductionDsl.onGame] using hRo.2 _)
        (by simpa [_root_.ReductionDsl.onGame] using hSess.2 _)
    · cases hR : isRoQ gq
      · cases hS : isSessQ gq
        · have hs := hStepOther st gq hR hS
          refine (isQueryBoundP_bind (n := 0)
            (m := fgDdhPhi (fgRDone (fgLOf st)) (fgSDone (fgLOf st)) r_rem s_rem)
            (hRunOf gq hs) fun x hx => ?_).mono (by omega)
          simp only [handlerImpl, StateT.run_mk, mem_support_bind_iff, support_pure,
            Set.mem_singleton_iff] at hx
          obtain ⟨p, hp, rfl⟩ := hx
          have hCont := ih ((keyIndCodec S).rdec gq p.1) r_rem s_rem p.2
            (by simpa [_root_.ReductionDsl.onGame, hR] using hRo.2 _)
            (by simpa [_root_.ReductionDsl.onGame, hS] using hSess.2 _)
          rwa [hs.2 p hp] at hCont
        · have hPos : 0 < s_rem := hSess.1.resolve_left (by simp [_root_.ReductionDsl.onGame, hS])
          obtain ⟨s', rfl⟩ : ∃ s', s_rem = s' + 1 := ⟨s_rem - 1, by omega⟩
          have hs := hStepSess st gq hS
          refine (isQueryBoundP_bind (n := _)
            (m := fgDdhPhi (fgRDone (fgLOf st)) (fgSDone (fgLOf st) + 1) r_rem s')
            (hRunOf gq hs) fun x hx => ?_).mono (by rw [fgDdhPhi_sess_step])
          simp only [handlerImpl, StateT.run_mk, mem_support_bind_iff, support_pure,
            Set.mem_singleton_iff] at hx
          obtain ⟨p, hp, rfl⟩ := hx
          exact (ih ((keyIndCodec S).rdec gq p.1) r_rem s' p.2
            (by simpa [_root_.ReductionDsl.onGame, hR] using hRo.2 _)
            (by simpa [_root_.ReductionDsl.onGame, hS] using hSess.2 _)).mono
            (fgDdhPhi_le_sess_inc (hs.2 p hp) r_rem s')
      · have hS : isSessQ gq = false := by cases gq <;> simp_all [isRoQ, isSessQ]
        have hPos : 0 < r_rem := hRo.1.resolve_left (by simp [_root_.ReductionDsl.onGame, hR])
        obtain ⟨r', rfl⟩ : ∃ r', r_rem = r' + 1 := ⟨r_rem - 1, by omega⟩
        have hs := hStepRo st gq hR
        refine (isQueryBoundP_bind (n := _)
          (m := fgDdhPhi (fgRDone (fgLOf st) + 1) (fgSDone (fgLOf st)) r' s_rem)
          (hRunOf gq hs) fun x hx => ?_).mono (by rw [fgDdhPhi_ro_step])
        simp only [handlerImpl, StateT.run_mk, mem_support_bind_iff, support_pure,
          Set.mem_singleton_iff] at hx
        obtain ⟨p, hp, rfl⟩ := hx
        obtain ⟨hr_le, hs_eq⟩ := hs.2 p hp
        have hCont := ih ((keyIndCodec S).rdec gq p.1) r' s_rem p.2
          (by simpa [_root_.ReductionDsl.onGame, hR] using hRo.2 _)
          (by simpa [_root_.ReductionDsl.onGame, hS] using hSess.2 _)
        rw [hs_eq] at hCont
        exact hCont.mono (fgDdhPhi_mono hr_le le_rfl le_rfl)

private theorem act_red_ddhBounded_bilinear {S : Setup} {ch out : PT}
    (R : CostedReduction pqxdhOps pqSigAndDdhIface (keyIndSpec S) (keyIndCodec S) ch .unit .bool out)
    (fgLOf : R.σ.denote → List fgPatchEntryTy.denote) (tail : ℕ)
    (hInitQ : R.init.queries lcDdhW lcZeroWS = 0)
    (hInitEmpty : ∀ c, ∀ as ∈ support (R.init.eval (.cons c .nil)), fgLOf as.2 = [])
    (hStepRo : ∀ st gq, isRoQ gq = true →
      ActSigDdhStep (4 * fgSDone (fgLOf st))
        (fun p => fgRDone (fgLOf p.2) ≤ fgRDone (fgLOf st) + 1 ∧ fgSDone (fgLOf p.2) = fgSDone (fgLOf st))
        (R.handle.eval (.cons st (.cons ((keyIndCodec S).qenc gq) .nil))))
    (hStepSess : ∀ st gq, isSessQ gq = true →
      ActSigDdhStep (4 * (fgRDone (fgLOf st) + fgSDone (fgLOf st)))
        (fun p => SessPost (fgLOf st) (fgLOf p.2))
        (R.handle.eval (.cons st (.cons ((keyIndCodec S).qenc gq) .nil))))
    (hStepOther : ∀ st gq, isRoQ gq = false → isSessQ gq = false →
      ActSigDdhStep 0 (fun p => fgLOf p.2 = fgLOf st)
        (R.handle.eval (.cons st (.cons ((keyIndCodec S).qenc gq) .nil))))
    (hFinQ : R.finish.queries lcDdhW lcZeroWS ≤ tail)
    (r_max s_max : Nat) (A : Unit → OracleComp (unifSpec + keyIndSpec S) Bool)
    (hRo : ∀ a, (A a).IsQueryBoundP (_root_.ReductionDsl.onGame (G := keyIndSpec S) (fun t => isRoQ t = true)) r_max)
    (hSess : ∀ a, (A a).IsQueryBoundP (_root_.ReductionDsl.onGame (G := keyIndSpec S) (fun t => isSessQ t = true)) s_max)
    (c : ch.denote) :
    (R.eval A c).IsQueryBoundP (fun q => isDdhChalQuery q = true)
      (4 * r_max * s_max + 2 * s_max * (s_max - 1) + tail) := by
  unfold CostedReduction.eval CostedReduction.impl
  have hInit := (Comp.queryBound_eval (I := pqSigAndDdhIface) (fun q => isDdhChalQuery q = true)
    lcDdhW lcZeroWS act_hwDdh act_hUDdh R.init (.cons c .nil)).mono (le_of_eq hInitQ)
  refine (isQueryBoundP_bind (n := 0)
    (m := 4 * r_max * s_max + 2 * s_max * (s_max - 1) + tail) hInit fun as has => ?_).mono (by omega)
  have hSim := act_simulateQ_ddhPhi fgLOf R.handle hStepRo hStepSess hStepOther
    (A as.1) r_max s_max as.2 (hRo as.1) (hSess as.1)
  rw [hInitEmpty c as has, show fgRDone [] = 0 from rfl, show fgSDone [] = 0 from rfl,
    fgDdhPhi_zero_done] at hSim
  refine isQueryBoundP_bind hSim fun bs _ =>
    (Comp.queryBound_eval (I := pqSigAndDdhIface) (fun q => isDdhChalQuery q = true)
      lcDdhW lcZeroWS act_hwDdh act_hUDdh R.finish (.cons bs.2 (.cons bs.1 .nil))).mono hFinQ

private theorem sig1KeyActivePreDispatchC_sigDdhStep (S : Setup) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] (st : Var Γ₁ sig1KeyActiveStTy) (q : Var Γ₂ keyIndQueryTy)
    (env : Env Δ) :
    ActSigDdhStep 0
      (fun pre => ∀ res, pre = .inl res →
        res.2.2.1.2.1 = ((v st : Expr pqxdhOps Δ sig1KeyActiveStTy).eval env).2.1.2.1)
      ((sig1KeyActivePreDispatchC S K st q).eval env) := by
  have hQ0 : (sig1KeyActivePreDispatchC S K (Δ := Δ) st q).queries lcDdhW lcZeroWS = 0 := by
    simp [sig1KeyActivePreDispatchC, sig1KeyActiveInitPrinB, sig1KeyTargetGenSpkB,
      sig1KeyActiveInitiateCheckC, extract1KeyActiveC, honestPeerC, s1Prim, liftBase, qSigDdhSign,
      qSigVerify, qX25519Base, qKemKeyGen, sBytes32, sRandom64, letV, bindV, caseSumV, caseOptV,
      Comp.queries, lcDdhW, SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight, lcZeroWS]
  have hSum : ∀ {Γ : List PT} {τ₁ τ₂ τ : PT} (s : Expr pqxdhOps Γ (.sum τ₁ τ₂))
      (kl : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps pqSigAndDdhIface (τ₁ :: Γ) τ)
      (kr : Var (τ₂ :: Γ) τ₂ → Comp pqxdhOps pqSigAndDdhIface (τ₂ :: Γ) τ) (e : Env Γ),
      (caseSumV s kl kr).eval e =
        match s.eval e with | .inl x => (kl .zero).eval (.cons x e) | .inr y => (kr .zero).eval (.cons y e) :=
    fun s _ _ e => by simp only [caseSumV, Comp.eval]; cases s.eval e <;> rfl
  have hInitCheck : ∀ {Δ' : List PT} [Ext Γ₁ Δ'] (x : Var Δ' initQTy) (e : Env Δ') (pre)
      (_ : pre ∈ support ((sig1KeyActiveInitiateCheckC S K st x).eval e)) (res),
      pre = .inl res → res.2.2.1.2.1 = ((v st : Expr pqxdhOps Δ' sig1KeyActiveStTy).eval e).2.1.2.1 :=
    fun x e pre hpre res hEq => by
      unfold sig1KeyActiveInitiateCheckC at hpre; rw [letV_eval] at hpre
      simp only [bindV, Comp.eval, mem_support_bind_iff] at hpre
      obtain ⟨_, _, hpre⟩ := hpre; subst hEq
      split at hpre <;>
        (simp only [support_pure, Set.mem_singleton_iff] at hpre; cases hpre;
         try simp [v, Expr.eval, Env.get_succ', Ext.step_wk'])
  refine ⟨by
    have hq := Comp.queryBound_eval (fun q => isDdhChalQuery q = true) lcDdhW lcZeroWS act_hwDdh
      act_hUDdh (sig1KeyActivePreDispatchC S K st q) env
    rwa [hQ0] at hq, ?_⟩
  unfold sig1KeyActivePreDispatchC; simp only [Comp.eval]
  split
  · intro pre hpre res hEq; simp only [support_pure, Set.mem_singleton_iff] at hpre
    subst hpre; cases hEq; rfl
  · rw [hSum]
    rcases ((v q : Expr pqxdhOps Δ keyIndQueryTy).eval env) with u | _ | x | _ | x | x | _ <;>
      intro pre hpre res hEq
    · simp only [bindV, Comp.eval, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hpre
      obtain ⟨r, hr, rfl⟩ := hpre; cases hEq
      unfold sig1KeyActiveInitPrinB at hr; rw [letV_eval] at hr; simp only [Comp.eval] at hr
      split at hr
      · simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr
        simp [v, Expr.eval, Env.get_succ', Ext.step_wk']
      · simp only [bindV, Comp.eval, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
        obtain ⟨_, _, _, _, rfl⟩ := hr
        simp [saInner, smUpd, smMk, smFgL, s1Fg, v, Expr.eval, Env.get_zero', Env.get_succ', Ext.step_wk']
    · simp only [hSum, v, Expr.eval, Ext.refl_wk', Env.get_zero', Comp.eval, support_pure, Set.mem_singleton_iff] at hpre
      subst hpre; cases hEq
    · simp only [hSum, v, Expr.eval, Ext.refl_wk', Env.get_zero', Comp.eval] at hpre
      split at hpre
      · rw [letV_eval] at hpre
        simp only [bindV, Comp.eval, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hpre
        obtain ⟨r, hr, rfl⟩ := hpre; cases hEq
        unfold sig1KeyTargetGenSpkB at hr; simp only [Comp.eval] at hr
        split at hr
        · simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr
          simp [v, Expr.eval, Env.get_zero', Env.get_succ', Ext.refl_wk', Ext.step_wk']
        · simp only [caseOptV, Comp.eval] at hr; split at hr
          · simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr
            simp [v, Expr.eval, Env.get_zero', Env.get_succ', Ext.refl_wk', Ext.step_wk']
          · split at hr
            · simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr
              simp [v, Expr.eval, Env.get_zero', Env.get_succ', Ext.refl_wk', Ext.step_wk']
            · simp only [bindV, Comp.eval, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
              obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hr
              simp [smUpd, smMk, smFgL, s1Fg, v, Expr.eval, Env.get_zero', Env.get_succ', Ext.refl_wk', Ext.step_wk']
      · simp only [support_pure, Set.mem_singleton_iff] at hpre; subst hpre; cases hEq
    · simp only [hSum, v, Expr.eval, Ext.refl_wk', Env.get_zero', Comp.eval, support_pure, Set.mem_singleton_iff] at hpre
      subst hpre; cases hEq
    · simp only [hSum, v, Expr.eval, Ext.refl_wk', Env.get_zero'] at hpre
      simpa [v, Expr.eval, Env.get_succ', Ext.step_wk'] using hInitCheck .zero _ pre hpre res hEq
    · simp only [hSum, v, Expr.eval, Ext.refl_wk', Env.get_zero'] at hpre
      simpa [v, Expr.eval, Env.get_succ', Ext.step_wk'] using hInitCheck .zero _ pre hpre res hEq
    · simp only [hSum, v, Expr.eval, Ext.refl_wk', Env.get_zero', Comp.eval, support_pure, Set.mem_singleton_iff] at hpre
      subst hpre; cases hEq

private theorem sig1KeyActiveHandleC_sigDdhStep (S : Setup) (K : ℕ)
    (st : sig1KeyActiveStTy.denote) (gq : KeyIndQuery S)
    {m : ℕ} {Q : List fgPatchEntryTy.denote → Prop} (hRefl : Q st.2.1.2.1)
    (hGdh : ∀ pa : params2Ty.denote, InBoundsParams2 S pa →
      DdhStep m (fun p => Q p.2.2.2.1)
        ((gdhHandle2 S K).eval (.cons (pa, st.2.1) (.cons ((keyIndCodec S).qenc gq) .nil)))) :
    ActSigDdhStep m (fun r : S1ARS.denote => Q r.2.2.1.2.1)
      ((sig1KeyActiveHandleC S K).eval (.cons st (.cons ((keyIndCodec S).qenc gq) .nil))) := by
  unfold sig1KeyActiveHandleC; simp only [bindV, caseSumV, Comp.eval]
  have hPre := sig1KeyActivePreDispatchC_sigDdhStep S K
    (Γ₁ := [sig1KeyActiveStTy, keyIndQueryTy]) (Γ₂ := [sig1KeyActiveStTy, keyIndQueryTy])
    (Δ := [sig1KeyActiveStTy, keyIndQueryTy]) .zero (.succ .zero)
    (.cons st (.cons ((keyIndCodec S).qenc gq) .nil))
  let pa0 : params2Ty.denote :=
    (([] : Bytes), (st.2.2.2.1, (([] : Bytes), (none, (false, (none, (none, (false, (none, (1 : Nat))))))))))
  have hStepGdh := act_embedGdhSigDdh_step (hGdh pa0 (inBoundsParams2_none S [] st.2.2.2.1 [] false false 1))
  refine ⟨?_, fun y hy => ?_⟩
  · refine (isQueryBoundP_bind (n := 0) (m := m) hPre.1 fun pre _ => ?_).mono (by omega)
    rcases pre with res | u
    · simp only [v, Expr.eval, Ext.refl_wk', Env.get_zero']
      exact (isQueryBoundP_pure _ _ 0).mono (Nat.zero_le m)
    · simp only [v, Expr.eval, Ext.refl_wk', Env.get_zero', letV_eval, Comp.eval,
        SignalPqxdh.Security.ReductionDsl.KeyInd.liftGdhToSigDdh_eval, Comp.rename_eval]
      exact (isQueryBoundP_bind (n := m) (m := 0) hStepGdh.1 (fun _ _ => isQueryBoundP_pure _ _ 0)).mono (by omega)
  · simp only [mem_support_bind_iff] at hy; obtain ⟨pre, hpre, hy⟩ := hy
    rcases pre with res | u
    · simp only [v, Expr.eval, Ext.refl_wk', Env.get_zero', support_pure, Set.mem_singleton_iff] at hy
      subst hy; simpa [v, Expr.eval] using (hPre.2 (.inl y) hpre y rfl).symm ▸ hRefl
    · simp only [v, Expr.eval, Ext.refl_wk', Env.get_zero', letV_eval, Comp.eval,
        SignalPqxdh.Security.ReductionDsl.KeyInd.liftGdhToSigDdh_eval, Comp.rename_eval,
        mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hy
      obtain ⟨r, hr, rfl⟩ := hy
      simpa [saTP, saInner, s1Fg, v, Expr.eval, Env.get_zero', Env.get_succ', Ext.step_wk', Ext.refl_wk'] using
        hStepGdh.2 r hr

private theorem callGdhActiveHandle_ddhStep (S : Setup) (K : Nat) {Δ : List PT}
    (stA : Var Δ gdh1KeyActiveStateTy) (q : Var Δ keyIndQueryTy) (env : Env Δ)
    {m : ℕ} {Q : List fgPatchEntryTy.denote → Prop}
    (h : ∀ pa2 : params2Ty.denote, InBoundsParams2 S pa2 →
      DdhStep m (fun p => Q p.2.2.2.1)
        ((gdhHandle2 S K).eval (.cons (pa2, (env.get stA).1.1.2) (.cons (env.get q) .nil)))) :
    ActSigDdhStep m (fun p => Q p.2.1.1.2.2.1) ((callGdhActiveHandle S K stA q).eval env) := by
  unfold callGdhActiveHandle
  simp only [letV_eval, bindV, Comp.eval, v, Expr.eval, Ext.step_wk', Ext.refl_wk', Env.get_zero',
    Env.get_succ', renameComp_eval, pullEnv_twoVarRen, liftGdhComp_eval, pa2Mk, paU, paV, paUp, paOpkMode]
  let pa := (env.get stA).1.1.1
  let pa2 : params2Ty.denote :=
    (pa.1, (pa.2.1, (pa.2.2.1, (none, (false, (none, (none, (pa.2.2.2.2.2.2.2.2.1, (none, (1 : Nat))))))))))
  have hs := act_embedGdhSigDdh_step (h pa2 (inBoundsParams2_none S pa.1 pa.2.1 pa.2.2.1 false _ 1))
  refine ⟨(isQueryBoundP_bind (n := m) (m := 0) hs.1 fun _ _ => isQueryBoundP_pure _ _ 0).mono (by omega), fun p hp => ?_⟩
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
  obtain ⟨res, hres, rfl⟩ := hp; exact hs.2 res hres

private theorem gdh1KeyActiveHandle_ddhStep_of_inr5 (S : Setup) (K : Nat)
    (stA : gdh1KeyActiveStateTy.denote) (gq : KeyIndQuery S)
    {rest : _} (hq : (keyIndCodec S).qenc gq = .inr (.inr (.inr (.inr (.inr (.inr rest))))))
    {m : ℕ} {Q : List fgPatchEntryTy.denote → Prop}
    (h : ∀ pa2 : params2Ty.denote, InBoundsParams2 S pa2 →
      DdhStep m (fun p => Q p.2.2.2.1)
        ((gdhHandle2 S K).eval (.cons (pa2, stA.1.1.2) (.cons ((keyIndCodec S).qenc gq) .nil)))) :
    ActSigDdhStep m (fun p => Q p.2.1.1.2.2.1)
      ((gdh1KeyActiveHandle S K).eval (.cons stA (.cons ((keyIndCodec S).qenc gq) .nil))) := by
  conv => arg 3; unfold gdh1KeyActiveHandle
  simp only [caseSumV, Comp.eval, v, Expr.eval, Ext.refl_wk', Env.get_zero', Env.get_succ', hq]
  exact callGdhActiveHandle_ddhStep S K _ _ _ fun pa2 hB => by rw [← hq]; exact h pa2 hB

private theorem initiateGdhActiveInnerB_ddhStep (S : Setup) (K : Nat)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (pa : Var Γ₁ paramsTy) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (sendOpkCnt : Var Γ₅ .nat) (hasOpk : Bool) (x : Var Γ₄ initQTy) (env : Env Δ) :
    DdhStep (4 * (fgRDone ((v sm).eval env).2.1 + fgSDone ((v sm).eval env).2.1))
      (fun p => SessPost ((v sm).eval env).2.1 p.2.1.2.1)
      ((initiateGdhActiveInnerB S K pa sm bSt sendOpkCnt hasOpk x).eval env) := by
  have hRet0 : ∀ {Δ' : List PT} [Ext Γ₂ Δ'] [Ext Γ₅ Δ'] (env' : Env Δ'),
      ((v sm).eval env').2.1 = ((v sm).eval env).2.1 →
      DdhStep (4 * (fgRDone ((v sm).eval env).2.1 + fgSDone ((v sm).eval env).2.1))
        (fun p => SessPost ((v sm).eval env).2.1 p.2.1.2.1)
        ((Comp.ret (.pair rNone (.pair (v sm) (v sendOpkCnt))) : Comp pqxdhOps pqGapDhIface Δ' _).eval env') :=
    fun env' hEq => ddhStep_mono (m₁ := 0) (Nat.zero_le _) (fun _ h => h)
      (ddhStep_ret _ _ (by simpa [Expr.eval, hEq] using sessPost_refl ((v sm).eval env).2.1))
  have hLetAny : ∀ {Γ : List PT} {τ₁ τ₂ : PT} {m : ℕ} {Q : τ₂.denote → Prop}
      (e : Expr pqxdhOps Γ τ₁) (k : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps pqGapDhIface (τ₁ :: Γ) τ₂)
      (e' : Env Γ), (∀ y, DdhStep m Q ((k .zero).eval (.cons y e'))) →
      DdhStep m Q ((letV e k).eval e') := fun e k e' hk => ddhStep_letV e k e' (hk _)
  unfold initiateGdhActiveInnerB
  repeat first
    | (with_reducible refine hLetAny _ _ _ fun _ => ?_)
    | (with_reducible refine ddhStep_ite _ _ _ _ ?_ (fun _ => ?_)
       · exact fun _ => hRet0 _ (by simp [v, Expr.eval, Ext.step_wk', Env.get_succ']))
    | (with_reducible refine ddhStep_caseOptV _ _ _ _ ?_ (fun _ _ => ?_)
       · exact fun _ => hRet0 _ (by simp [v, Expr.eval, Ext.step_wk', Env.get_succ']))
    | (with_reducible refine ddhStep_bindV_zero _ _ _ (gPrim_queries_wDdhGdh _) fun _ => ?_)
    | (with_reducible refine ddhStep_bindV_zero _ _ _ (computePosC_chal _ _ _ _) fun _ => ?_)
    | (with_reducible refine ddhStep_bindV_zero _ _ _ (computeOptPosInitC_chal _ _ _) fun _ => ?_)
  refine ddhStep_mono (by simp only [smFgL, v, Expr.eval, Ext.step_wk', Env.get_succ']; omega)
    (fun _ h => h)
    (ddhStep_bindV (m₂ := 0) _ _ _ (fgPatchC_any_step K _ _ _ _ _ _ _) fun patchR hPatch => ?_)
  repeat first
    | (with_reducible refine ddhStep_letV _ _ _ ?_)
    | (with_reducible refine ddhStep_bindV_zero _ _ _ (gPrim_queries_wDdhGdh _) fun _ => ?_)
    | (with_reducible refine ddhStep_bindV_zero _ _ _ (chooseInitRandC_chal _ _ _ _) fun _ => ?_)
  refine ddhStep_ret _ _ ?_; simp only [eCaseOpt, Expr.eval]
  split <;> simpa only [SessPost, smFgL, smUpd, smMk, v, Expr.eval, Ext.step_wk', Ext.refl_wk',
    Env.get_zero', Env.get_succ'] using hPatch

private theorem gdh1KeyActiveHandle_ddhStep_sess (S : Setup) (K : Nat)
    (stA : gdh1KeyActiveStateTy.denote) (gq : KeyIndQuery S) (hS : isSessQ gq = true) :
    ActSigDdhStep (4 * (fgRDone stA.1.1.2.2.1 + fgSDone stA.1.1.2.2.1))
      (fun p => SessPost stA.1.1.2.2.1 p.2.1.1.2.2.1)
      ((gdh1KeyActiveHandle S K).eval (.cons stA (.cons ((keyIndCodec S).qenc gq) .nil))) := by
  have hInitAct (hasOpk : Bool) {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
      (sV : Var Γ₁ gdh1KeyActiveStateTy) (x : Var Γ₂ initQTy) (env : Env Δ) :
      ActSigDdhStep (4 * (fgRDone (env.get (Ext.wk sV)).1.1.2.2.1 +
          fgSDone (env.get (Ext.wk sV)).1.1.2.2.1))
        (fun p => SessPost (env.get (Ext.wk sV)).1.1.2.2.1 p.2.1.1.2.2.1)
        ((initiateActiveGdhB S K hasOpk sV x).eval env) := by
    unfold initiateActiveGdhB
    simp only [letV_eval, bindV, Comp.eval, liftGdhComp_eval, v, Expr.eval, Ext.step_wk',
      Ext.refl_wk', Env.get_zero', Env.get_succ']
    have hs := act_embedGdhSigDdh_step (initiateGdhActiveInnerB_ddhStep S K
      (Γ₁ := paramsTy :: gdh1KeyStateTy :: Δ) (Γ₂ := simTy :: paramsTy :: gdh1KeyStateTy :: Δ)
      (Γ₃ := keyIndStateTy :: simTy :: paramsTy :: gdh1KeyStateTy :: Δ) (Γ₄ := Γ₂)
      (Γ₅ := .nat :: keyIndStateTy :: simTy :: paramsTy :: gdh1KeyStateTy :: Δ)
      (Δ := .nat :: keyIndStateTy :: simTy :: paramsTy :: gdh1KeyStateTy :: Δ)
      .zero .zero .zero .zero hasOpk x
      (.cons (env.get (Ext.wk sV)).2.2 (.cons (env.get (Ext.wk sV)).1.1.2.1
        (.cons (env.get (Ext.wk sV)).1.1.2 (.cons (env.get (Ext.wk sV)).1.1.1
          (.cons (env.get (Ext.wk sV)).1 env))))))
    simp only [v, Expr.eval, Ext.step_wk', Ext.refl_wk', Env.get_zero', Env.get_succ'] at hs
    refine ⟨(isQueryBoundP_bind (n := _) (m := 0) hs.1
      fun _ _ => isQueryBoundP_pure _ _ 0).mono (by omega), fun p hp => ?_⟩
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
    obtain ⟨res, hres, rfl⟩ := hp; exact hs.2 res hres
  cases gq with
  | initiateOPK _ _ _ | initiateNoOPK _ _ _ =>
    unfold gdh1KeyActiveHandle
    simp only [keyIndCodec, keyIndQenc, caseSumV, Comp.eval, v, Expr.eval, Ext.refl_wk', Env.get_zero', Env.get_succ']
    exact hInitAct _ .zero .zero _
  | acceptOPK u j o h | acceptNoOPK u j o h =>
    exact gdh1KeyActiveHandle_ddhStep_of_inr5 (Q := SessPost stA.1.1.2.2.1) S K stA _ rfl fun pa2 hB =>
      ddhStep_gdhHandle2 (Q := SessPost stA.1.1.2.2.1) S K pa2 hB stA.1.1.2 _
        (gdhHandle_ddhStep_sess S K (params2ToFlat S pa2, stA.1.1.2) _ hS)
  | _ => simp [isSessQ] at hS

private theorem gdh1KeyActiveHandle_ddhStep_other (S : Setup) (K : Nat)
    (stA : gdh1KeyActiveStateTy.denote) (gq : KeyIndQuery S)
    (hR : isRoQ gq = false) (hS : isSessQ gq = false) :
    ActSigDdhStep 0 (fun p => p.2.1.1.2.2.1 = stA.1.1.2.2.1)
      ((gdh1KeyActiveHandle S K).eval (.cons stA (.cons ((keyIndCodec S).qenc gq) .nil))) := by
  have hOtherGdh : ∀ (q' : KeyIndQuery S), isRoQ q' = false → isSessQ q' = false →
      ∀ pa2 : params2Ty.denote, InBoundsParams2 S pa2 →
      DdhStep 0 (fun p => p.2.2.2.1 = stA.1.1.2.2.1)
        ((gdhHandle2 S K).eval (.cons (pa2, stA.1.1.2) (.cons ((keyIndCodec S).qenc q') .nil))) :=
    fun q' hR' hS' pa2 hB => ddhStep_gdhHandle2 (Q := fun L => L = stA.1.1.2.2.1) S K pa2 hB
      stA.1.1.2 q' (gdhHandle_ddhStep_other S K (params2ToFlat S pa2, stA.1.1.2) q' hR' hS')
  cases hgq : gq with
  | initPrin u =>
    unfold gdh1KeyActiveHandle
    simp only [keyIndCodec, keyIndQenc, caseSumV, Comp.eval, v, Expr.eval, Ext.refl_wk', Env.get_zero', Env.get_succ']
    refine ⟨(Comp.queryBound_eval _ lcDdhW lcZeroWS act_hwDdh act_hUDdh (initPrin1KeyActiveGdhB K .zero .zero) _).mono
      (by simp [initPrin1KeyActiveGdhB, liftGdhComp, gPrim, liftBase, sBytes32, qX25519Base,
        letV, bindV, Comp.queries, lcDdhW, SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight, lcZeroWS]), fun p hp => ?_⟩
    unfold initPrin1KeyActiveGdhB at hp; simp only [letV_eval, bindV, Comp.eval] at hp
    split at hp
    · simp only [support_pure, Set.mem_singleton_iff] at hp; subst hp
      simp [v, Expr.eval, Ext.step_wk', Ext.refl_wk', Env.get_succ']
    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
      obtain ⟨_, _, _, _, rfl⟩ := hp
      simp [smUpd, smMk, smFgL, v, Expr.eval, Ext.step_wk', Ext.refl_wk', Env.get_zero', Env.get_succ']
  | corruptIK u =>
    have hq : (keyIndCodec S).qenc (.corruptIK u) = .inr (.inl u.val) := rfl
    conv => arg 3; unfold gdh1KeyActiveHandle
    simp only [caseSumV, Comp.eval, v, Expr.eval, Ext.refl_wk', Env.get_zero', Env.get_succ', hq]
    exact callGdhActiveHandle_ddhStep (Q := fun L => L = stA.1.1.2.2.1) S K _ _ _
      fun pa2 hB => by rw [← hq]; exact hOtherGdh (.corruptIK u) (hgq ▸ hR) (hgq ▸ hS) pa2 hB
  | genSPK u j =>
    unfold gdh1KeyActiveHandle
    simp only [keyIndCodec, keyIndQenc, caseSumV, Comp.eval, v, Expr.eval, Ext.refl_wk', Env.get_zero', Env.get_succ']
    refine ⟨(Comp.queryBound_eval _ lcDdhW lcZeroWS act_hwDdh act_hUDdh (genSpk1KeyActiveGdhB K .zero .zero) _).mono
      (by simp [genSpk1KeyActiveGdhB, genSpkGdhActiveB, sigChalQ_dsl, liftGdhComp, gPrim,
        liftBase, sBytes32, sRandom64, qX25519Base, qKemKeyGen, qSigSign, letV, bindV, caseOptV,
        Comp.queries, lcDdhW, SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight, lcZeroWS]), fun p hp => ?_⟩
    unfold genSpk1KeyActiveGdhB at hp; simp only [letV_eval, Comp.eval] at hp
    split at hp
    · split at hp
      · simp only [support_pure, Set.mem_singleton_iff] at hp; subst hp
        simp [v, Expr.eval, Ext.step_wk', Ext.refl_wk', Env.get_succ']
      · simp only [caseOptV, Comp.eval] at hp; split at hp
        · simp only [support_pure, Set.mem_singleton_iff] at hp; subst hp
          simp [v, Expr.eval, Ext.step_wk', Ext.refl_wk', Env.get_succ']
        · split at hp
          · simp only [support_pure, Set.mem_singleton_iff] at hp; subst hp
            simp [v, Expr.eval, Ext.step_wk', Ext.refl_wk', Env.get_succ']
          · simp only [letV_eval, bindV, Comp.eval, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hp
            simp [smUpd, smMk, smFgL, v, Expr.eval, Ext.step_wk', Ext.refl_wk', Env.get_zero', Env.get_succ']
    · simp only [bindV, Comp.eval, liftGdhComp_eval, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
      obtain ⟨res, hres, rfl⟩ := hp; have hres' := mem_support_liftGdhToSign hres
      unfold genSpkGdhActiveB at hres'; simp only [Comp.eval] at hres'
      split at hres'
      · simp only [support_pure, Set.mem_singleton_iff] at hres'; subst hres'
        simp [v, Expr.eval, Ext.step_wk', Ext.refl_wk', Env.get_succ']
      · simp only [caseOptV, Comp.eval] at hres'; split at hres'
        · simp only [support_pure, Set.mem_singleton_iff] at hres'; subst hres'
          simp [v, Expr.eval, Ext.step_wk', Ext.refl_wk', Env.get_succ']
        · simp only [letV_eval, bindV, Comp.eval, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hres'
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hres'
          simp [smUpd, smMk, smFgL, v, Expr.eval, Ext.step_wk', Ext.refl_wk', Env.get_zero', Env.get_succ']
  | genOPK u j o =>
    unfold gdh1KeyActiveHandle
    simp only [keyIndCodec, keyIndQenc, caseSumV, Comp.eval, v, Expr.eval, Ext.refl_wk', Env.get_zero', Env.get_succ']
    refine ⟨(Comp.queryBound_eval _ lcDdhW lcZeroWS act_hwDdh act_hUDdh (genOpkActiveGdhB K .zero .zero) _).mono
      (by simp [genOpkActiveGdhB, liftGdhComp, gPrim, liftBase, sBytes32, qX25519Base, letV,
        bindV, Comp.queries, lcDdhW, SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight, lcZeroWS]), fun p hp => ?_⟩
    unfold genOpkActiveGdhB at hp; simp only [letV_eval, Comp.eval] at hp
    split at hp
    · simp only [support_pure, Set.mem_singleton_iff] at hp; subst hp
      simp [v, Expr.eval, Ext.step_wk', Ext.refl_wk', Env.get_succ']
    · simp only [letV_eval, bindV, Comp.eval, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
      obtain ⟨_, _, _, _, rfl⟩ := hp
      simp [smUpd, smMk, smFgL, v, Expr.eval, Ext.step_wk', Ext.refl_wk', Env.get_zero', Env.get_succ']
  | initiateOPK _ _ _ | initiateNoOPK _ _ _ | acceptOPK _ _ _ _ | acceptNoOPK _ _ _ _ => simp [hgq, isSessQ] at hS
  | roQuery _ => simp [hgq, isRoQ] at hR
  | testSession _ | revealSessionKey _ | revealDhSecrets | registerKey _ | revealSpkSk _ _ =>
    exact gdh1KeyActiveHandle_ddhStep_of_inr5 (Q := fun L => L = stA.1.1.2.2.1) S K stA _ rfl
      (hOtherGdh _ (hgq ▸ hR) (hgq ▸ hS))

private theorem act_bindV_sup {Γ : List PT} {τ₁ τ₂ : PT} (c1 : Comp pqxdhOps pqSigAndDdhIface Γ τ₁)
    (k : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps pqSigAndDdhIface (τ₁ :: Γ) τ₂) (env : Env Γ) {y : τ₂.denote}
    (hy : y ∈ support ((bindV c1 k).eval env)) : ∃ x, y ∈ support ((k .zero).eval (.cons x env)) := by
  dsimp only [bindV, Comp.eval] at hy; rw [mem_support_bind_iff] at hy
  obtain ⟨x, _, hy⟩ := hy; exact ⟨x, hy⟩

private theorem act_ddhBounded_gdhQueryBudget_of_bilinear (S : Setup) (b : QueryBudget) {ch out : PT}
    (R : CostedReduction pqxdhOps pqSigAndDdhIface (keyIndSpec S) (keyIndCodec S) ch .unit .bool out)
    (c : ch.denote) (tail : Nat)
    (hQuad : R.totalQueries lcDdhW lcZeroWS b.q_total ≤ 4 * b.q_total ^ 2 + b.q_total + S.N_dh + S.N_sess_tot)
    (hTail : tail ≤ b.q_total + S.N_dh + S.N_sess_tot)
    (hBil : ∀ (r_max s_max : Nat) (A : Unit → OracleComp (unifSpec + keyIndSpec S) Bool),
      (∀ a, (A a).IsQueryBoundP (onGame (G := keyIndSpec S) (fun t => isRoQ t = true)) r_max) →
      (∀ a, (A a).IsQueryBoundP (onGame (G := keyIndSpec S) (fun t => isSessQ t = true)) s_max) →
      (R.eval A c).IsQueryBoundP (fun q => isDdhChalQuery q = true) (4 * r_max * s_max + 2 * s_max * (s_max - 1) + tail))
    (A : BoundedAdv (KeyIndAdversary S) b) :
    (R.eval (fun _ => A.1.run) c).IsQueryBoundP (fun q => isDdhChalQuery q = true) (gdhQueryBudget S b) := by
  obtain ⟨hRoRaw, hSend, hRecv, hTotRaw, hOnRaw⟩ := A.2
  have hTot : A.1.run.IsQueryBoundP (isGameQuery (G := keyIndSpec S)) b.q_total := by
    convert hTotRaw using 1; funext q; cases q
    · exact propext ⟨False.elim, Bool.noConfusion⟩
    · exact propext ⟨fun _ => rfl, fun _ => trivial⟩
  have hMin : ∀ {p : (unifSpec + keyIndSpec S).Domain → Prop} [DecidablePred p] (x y : ℕ),
      A.1.run.IsQueryBoundP p x → A.1.run.IsQueryBoundP p y → A.1.run.IsQueryBoundP p (min x y) := fun x y hx hy => by
    by_cases h : x ≤ y
    · simpa [Nat.min_eq_left h] using hx
    · simpa [Nat.min_eq_right (Nat.le_of_not_le h)] using hy
  let M_ro := min b.q_ro b.q_total
  let M_sess := min (min b.q_on b.q_total) S.N_sess_tot
  by_cases hLe : 4 * b.q_total ^ 2 ≤ 4 * M_ro * M_sess + 2 * M_sess * (M_sess - 1)
  · refine ((R.queryBound_eval (fun qr => isDdhChalQuery qr = true) lcDdhW lcZeroWS act_hwDdh
      act_hUDdh (fun _ => A.1.run) b.q_total (fun _ => hTot) c).mono hQuad).mono ?_
    unfold gdhQueryBudget; dsimp only; rw [Nat.min_eq_left hLe]
  · have hRoM : A.1.run.IsQueryBoundP (onGame (G := keyIndSpec S) (fun t => isRoQ t = true)) M_ro :=
      hMin _ _ (isQueryBoundP_of_imp (fun t ht => by
          rcases t with _ | gq; exact ht.elim; cases gq <;> simp_all [onGame, isRoQ, isKeyIndRoQuery]) hRoRaw)
        (isQueryBoundP_of_imp (fun t ht => by cases t with | inl _ => exact ht.elim | inr _ => trivial) hTot)
    have hSessM : A.1.run.IsQueryBoundP (onGame (G := keyIndSpec S) (fun t => isSessQ t = true)) M_sess :=
      hMin _ _ (hMin _ _ (isQueryBoundP_of_imp (fun t ht => by
          rcases t with _ | gq; exact ht.elim; cases gq <;> simp [onGame, isSessQ, SignalPqxdh.isKeyIndOnlineQuery] at ht ⊢) hOnRaw)
        (isQueryBoundP_of_imp (fun t ht => by cases t with | inl _ => exact ht.elim | inr _ => trivial) hTot))
        (isQueryBoundP_or_add (p₁ := isKeyIndSendQuery) (p₂ := isKeyIndRecvQuery) (fun t ht => by
          rcases t with _ | gq; exact ht.elim; cases gq <;> simp_all [onGame, isSessQ, isKeyIndSendQuery, isKeyIndRecvQuery]) hSend hRecv)
    refine (hBil M_ro M_sess (fun _ => A.1.run) (fun _ => hRoM) (fun _ => hSessM)).mono ?_
    unfold gdhQueryBudget; dsimp only; rw [Nat.min_eq_right (Nat.le_of_not_le hLe)]; omega

private theorem sigKeyInd1KeyActiveDslProg_ddhBounded_gdhQueryBudget (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) (pk : Bytes) :
    ((sigKeyInd1KeyActiveDslProg S b).eval (fun _ => A.1.run) pk).IsQueryBoundP
      (fun q => isDdhChalQuery q = true) (gdhQueryBudget S b) := by
  refine act_ddhBounded_gdhQueryBudget_of_bilinear S b (sigKeyInd1KeyActiveDslProg S b) pk 0
    (by rw [sigKeyInd1KeyActiveDslProg_ddhQueries_quad_eq]; omega) (Nat.zero_le _) (fun r s adv hR hS => ?_) A
  refine act_red_ddhBounded_bilinear (sigKeyInd1KeyActiveDslProg S b)
    (fun x : sig1KeyActiveStTy.denote => x.2.1.2.1) 0
    (by simp [sigKeyInd1KeyActiveDslProg, bindV, s1Prim, liftBase, sIndex, sBool, Comp.queries, lcZeroWS])
    (fun c as has => by
      dsimp only [sigKeyInd1KeyActiveDslProg] at as has
      obtain ⟨_, has1⟩ := act_bindV_sup _ _ _ has; obtain ⟨_, has2⟩ := act_bindV_sup _ _ _ has1
      dsimp only [Comp.eval] at has2; rw [support_pure, Set.mem_singleton_iff] at has2
      subst has2; simp [emptySimE, smMk, Expr.eval])
    (fun st gq hRo => sig1KeyActiveHandleC_sigDdhStep
      (Q := fun L => fgRDone L ≤ fgRDone st.2.1.2.1 + 1 ∧ fgSDone L = fgSDone st.2.1.2.1)
      S b.q_total st gq ⟨Nat.le_succ _, rfl⟩ fun pa hB =>
        ddhStep_gdhHandle2 (Q := fun L => fgRDone L ≤ fgRDone st.2.1.2.1 + 1 ∧ fgSDone L = fgSDone st.2.1.2.1)
          S b.q_total pa hB st.2.1 gq (gdhHandle_ddhStep_ro S b.q_total (params2ToFlat S pa, st.2.1) gq hRo))
    (fun st gq hSe => sig1KeyActiveHandleC_sigDdhStep (Q := SessPost st.2.1.2.1)
      S b.q_total st gq (sessPost_refl _) fun pa hB =>
        ddhStep_gdhHandle2 (Q := SessPost st.2.1.2.1)
          S b.q_total pa hB st.2.1 gq (gdhHandle_ddhStep_sess S b.q_total (params2ToFlat S pa, st.2.1) gq hSe))
    (fun st gq hRo hSe => sig1KeyActiveHandleC_sigDdhStep (Q := fun L => L = st.2.1.2.1)
      S b.q_total st gq rfl fun pa hB =>
        ddhStep_gdhHandle2 (Q := fun L => L = st.2.1.2.1)
          S b.q_total pa hB st.2.1 gq (gdhHandle_ddhStep_other S b.q_total (params2ToFlat S pa, st.2.1) gq hRo hSe))
    (by simp [sigKeyInd1KeyActiveDslProg, Comp.queries]) r s adv hR hS pk

private theorem fgKeyInd1KeyGapDhActiveDslProg_ddhBounded_gdhQueryBudget (S : Setup)
    (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b) (U V : Bytes) :
    ((fgKeyInd1KeyGapDhActiveDslProg S b).eval (fun _ => A.1.run) (U, V)).IsQueryBoundP
      (fun q => isDdhChalQuery q = true) (gdhQueryBudget S b) := by
  refine act_ddhBounded_gdhQueryBudget_of_bilinear S b (fgKeyInd1KeyGapDhActiveDslProg S b) (U, V)
    (b.q_total + min b.q_total S.N_dh + min b.q_total S.N_sess_tot)
    (fgKeyInd1KeyGapDhActiveDslProg_ddhQueries_le S b)
    (by have := Nat.min_le_right b.q_total S.N_dh; have := Nat.min_le_right b.q_total S.N_sess_tot; omega)
    (fun r s adv hR hS => ?_) A
  refine act_red_ddhBounded_bilinear (fgKeyInd1KeyGapDhActiveDslProg S b)
    (fun x : gdh1KeyActiveStateTy.denote => x.1.1.2.2.1)
    (b.q_total + min b.q_total S.N_dh + min b.q_total S.N_sess_tot)
    (by
      change (fgKeyInd1KeyGapDhActiveDslProg S b).init.queries wDdh1Key wsZero1Key = 0
      have hP : (initParams1KeyActiveC S b (Γ₁ := .prod (B 32) (B 32) :: [.prod (B 32) (B 32)])
          (Δ := .prod (B 32) (B 32) :: [.prod (B 32) (B 32)]) .zero).queries wDdhGdh wsZero = 0 :=
        initParams1KeyActiveC_queries_zero S b .zero _
      simp [fgKeyInd1KeyGapDhActiveDslProg, liftGdhComp_queries_ddh, hP, letV, bindV, gPrim, liftBase, sBool, Comp.queries, wsZero])
    (fun c as has => by
      dsimp only [fgKeyInd1KeyGapDhActiveDslProg] at as has; rw [letV_eval] at has
      obtain ⟨_, has1⟩ := act_bindV_sup _ _ _ has; obtain ⟨_, has2⟩ := act_bindV_sup _ _ _ has1
      dsimp only [Comp.eval] at has2; rw [support_pure, Set.mem_singleton_iff] at has2
      subst has2; simp only [emptySimE, smMk, v, Expr.eval])
    (fun stA gq hRo => by
      cases gq with
      | roQuery sec =>
        exact gdh1KeyActiveHandle_ddhStep_of_inr5
          (Q := fun L => fgRDone L ≤ fgRDone stA.1.1.2.2.1 + 1 ∧ fgSDone L = fgSDone stA.1.1.2.2.1)
          S b.q_total stA (.roQuery sec) rfl fun pa2 hB =>
            ddhStep_gdhHandle2
              (Q := fun L => fgRDone L ≤ fgRDone stA.1.1.2.2.1 + 1 ∧ fgSDone L = fgSDone stA.1.1.2.2.1)
              S b.q_total pa2 hB stA.1.1.2 (.roQuery sec)
              (gdhHandle_ddhStep_ro S b.q_total (params2ToFlat S pa2, stA.1.1.2) (.roQuery sec) hRo)
      | _ => simp [isRoQ] at hRo)
    (gdh1KeyActiveHandle_ddhStep_sess S b.q_total)
    (gdh1KeyActiveHandle_ddhStep_other S b.q_total)
    (by
      change (gdh1KeyActiveFinish S b.q_total).queries wDdh1Key wsZero1Key ≤ _
      simp only [gdh1KeyActiveFinish, letV_queries, renameComp_queries, liftGdhComp_queries_ddh, gdhFinish_chalQueries]; omega)
    r s adv hR hS (U, V)

end ActiveBilinearDdh

section SessionSplit
open _root_.SignalPqxdh.Security.FgGapDh1Key (liftGdhToSign)

private theorem gdhHandle2_liftPrimBound_NS (S : Setup) (K : Nat) (pa2 : params2Ty.denote)
    (hB : InBoundsParams2 S pa2) (sm : simTy.denote) (t : KeyIndQuery S) (ht : isSessionQ t = false) :
    (liftGdhToSign ((gdhHandle2 S K).eval (.cons (pa2, sm) (.cons (keyIndQenc t) .nil)))).IsQueryBoundP
      (fun q => isPrimQuery q = true) 32 := by
  let f : keyIndRespTy.denote × gdhState2Ty.denote → keyIndRespTy.denote × gdhStateTy.denote :=
    fun r => (r.1, (params2ToFlat S r.2.1, r.2.2))
  refine isQueryBoundP_of_map f _ _ ?_
  change (f <$> liftGdhToSign ((gdhHandle2 S K).eval (.cons (pa2, sm) (.cons ((keyIndCodec S).qenc t) .nil)))).IsQueryBoundP _ _
  rw [show f <$> liftGdhToSign ((gdhHandle2 S K).eval (.cons (pa2, sm) (.cons ((keyIndCodec S).qenc t) .nil))) =
      liftGdhToSign (f <$> (gdhHandle2 S K).eval (.cons (pa2, sm) (.cons ((keyIndCodec S).qenc t) .nil))) by
        simp only [map_eq_bind_pure_comp, liftGdhToSign_bind]; rfl,
    (gdhHandle2_eval_map_eq S K pa2 hB sm t).1]
  dsimp only [keyIndCodec]
  rw [gdhHandle_eval_NS S K t ht, ← liftGdhComp_eval]
  exact comp_primBound (liftGdhComp (gdhHandleNS S K)) _
    (by rw [liftGdhComp_queries_prim]; exact gdhHandleNS_primQueries_le S K)

private theorem act_primBounded_split (S : Setup) {ch out : PT}
    (R : CostedReduction pqxdhOps pqSigAndDdhIface (keyIndSpec S) (keyIndCodec S) ch .unit .bool out)
    (q m : Nat) (A : Unit → OracleComp (unifSpec + keyIndSpec S) Bool)
    (hA : ∀ a, (A a).IsQueryBoundP (isGameQuery (G := keyIndSpec S)) q)
    (hAH : ∀ a, (A a).IsQueryBoundP (onGame (G := keyIndSpec S) (fun t => isSessionQ t = true)) m) (c : ch.denote)
    (hInit : R.init.queries lcPrimW lcZeroWS = 0)
    (hFin : R.finish.queries lcPrimW lcZeroWS ≤ 16 * (5 * S.N_dh + S.N_sess_tot + 12))
    (hHeavy : ∀ (t : KeyIndQuery S) (s : R.σ.denote),
      (R.handle.eval (.cons s (.cons ((keyIndCodec S).qenc t) .nil))).IsQueryBoundP
        (fun q => isPrimQuery q = true) (16 * (5 * S.N_dh + S.N_sess_tot + 12)))
    (hLight : ∀ (t : KeyIndQuery S) (s : R.σ.denote), isSessionQ t = false →
      (R.handle.eval (.cons s (.cons ((keyIndCodec S).qenc t) .nil))).IsQueryBoundP (fun q => isPrimQuery q = true) 32) :
    (R.eval A c).IsQueryBoundP (fun q => isPrimQuery q = true)
      (32 * (q - min q m) + 16 * (min q m + 1) * (5 * S.N_dh + S.N_sess_tot + 12)) := by
  refine (R.queryBound_eval₂ (fun q => isPrimQuery q = true) lcPrimW lcZeroWS ?_ ?_
    (fun t => isSessionQ t = true) (kL := 32) (kH := 16 * (5 * S.N_dh + S.N_sess_tot + 12))
    (by omega) (fun t s _ => hHeavy t s) (fun t s ht => hLight t s (by simpa using ht)) A q m hA hAH c).mono ?_
  · intro g x hx; rcases g with t | _ | _
    · simp [lcPrimW, SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight]
    all_goals simp [pqSigAndDdhIface, pqChalIface, sigAndDdhOracle, isPrimQuery] at hx
  · intro n
    change IsQueryBoundP (liftM (OracleSpec.query (spec := PrimBaseSpec + sigAndDdhSpec) (.inl (.inl n))) :
      OracleComp (PrimBaseSpec + sigAndDdhSpec) _) _ 0
    rw [isQueryBoundP_query_iff]; simp [isPrimQuery]
  · rw [hInit]; set k := min q m; set X := 5 * S.N_dh + S.N_sess_tot + 12
    have hk : k ≤ q := min_le_left _ _
    obtain ⟨r, hr⟩ : ∃ r, q = k + r := ⟨q - k, by omega⟩
    obtain ⟨d, hd⟩ : ∃ d, 16 * X = 32 + d := ⟨16 * X - 32, by omega⟩
    rw [show 16 * X - 32 = d by omega, show q - k = r by omega, show 16 * (k + 1) * X = (k + 1) * (32 + d) by rw [← hd]; ring, hr]
    nlinarith

section
set_option allowUnsafeReducibility true
attribute [local implicit_reducible] pqChalIface pqPrimIface pqGapDhIface pqSigAndDdhIface
  gapDhDdhOracle sigAndDdhOracle pqSamplers Env.get Ext.wk
attribute [local irreducible] gdhHandle2

private theorem sigKeyInd1KeyActiveDslProg_primBounded_gdhPrimQueryBudget (S : Setup)
    (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b) (pk : Bytes) :
    ((sigKeyInd1KeyActiveDslProg S b).eval (fun _ => A.1.run) pk).IsQueryBoundP
      (fun q => isPrimQuery q = true) (gdhPrimQueryBudget S b) := by
  refine (act_primBounded_split S (sigKeyInd1KeyActiveDslProg S b) b.q_total
    (min b.q_on S.N_sess_tot) (fun _ => A.1.run) (keyIndAdv_gameBound S b A)
    (fun _ => keyIndAdv_sessionBound_on S b A) pk
    (by simp [sigKeyInd1KeyActiveDslProg, sIndex, sBool, Comp.queries]) (Nat.zero_le _)
    (fun _ _ => comp_primBound _ _
      ((sig1KeyActiveHandleC_primQueries_le S b.q_total).trans (by omega)))
    (fun t s ht => ?_)).mono (le_of_eq (split_prim_eq_gdhPrimQueryBudget S b))
  dsimp only [sigKeyInd1KeyActiveDslProg] at s
  change ((sig1KeyActiveHandleC S b.q_total).eval (.cons s (.cons (keyIndQenc t) .nil))).IsQueryBoundP _ _
  let pa0 : params2Ty.denote :=
    (([] : Bytes), (s.2.2.2.1, (([] : Bytes), (none, (false, (none, (none, (false, (none, (1 : Nat))))))))))
  let gSt : gdhState2Ty.denote := (pa0, s.2.1)
  have hTail : ∀ (t' : KeyIndQuery S) (ht' : isSessionQ t' = false)
      (f : keyIndRespTy.denote × gdhState2Ty.denote → S1ARS.denote),
      (_root_.SignalPqxdh.Security.FgGapDh1Key.liftGdhToSign
        ((gdhHandle2 S b.q_total).eval (Env.ofRename (Γ := [gdhState2Ty, keyIndQueryTy])
          (Δ := [gdhState2Ty, sig1KeyStTy, .unit, .sum S1ARS .unit, sig1KeyActiveStTy, keyIndQueryTy])
          (renamePair .zero (.succ (.succ (.succ (.succ (.succ .zero))))))
          (.cons gSt (.cons s.2 (.cons () (.cons (.inr ()) (.cons s (.cons (keyIndQenc t') .nil)))))))) >>=
        fun r => pure (f r)).IsQueryBoundP (fun q => isPrimQuery q = true) 32 := fun t' ht' _ =>
    (isQueryBoundP_bind (n := 32) (m := 0)
      (gdhHandle2_liftPrimBound_NS S b.q_total pa0 (inBoundsParams2_none S [] s.2.2.2.1 [] false false 1) s.2.1 t' ht')
      (fun _ _ => isQueryBoundP_pure _ _ 0)).mono (by omega)
  have hInr : ∀ (t' : KeyIndQuery S), isSessionQ t' = false →
      (sig1KeyActivePreDispatchC S b.q_total
        (Γ₁ := [sig1KeyActiveStTy, keyIndQueryTy]) (Γ₂ := [sig1KeyActiveStTy, keyIndQueryTy])
        (Δ := [sig1KeyActiveStTy, keyIndQueryTy]) .zero (.succ .zero)).eval
          (.cons s (.cons (keyIndQenc t') .nil)) = pure (.inr ()) →
      ((sig1KeyActiveHandleC S b.q_total).eval (.cons s (.cons (keyIndQenc t') .nil))).IsQueryBoundP
        (fun q => isPrimQuery q = true) 32 := fun t' ht' hPreEq => by
    unfold sig1KeyActiveHandleC
    simp only [bindV, Comp.eval, hPreEq, pure_bind, caseSumV, v, Expr.eval, letV_eval,
      Env.get_zero', Env.get_succ', Ext.refl_wk', Ext.step_wk', saInner, pa2Mk, litB, s1Pk, s1Fg,
      SignalPqxdh.Security.ReductionDsl.KeyInd.liftGdhToSigDdh_eval, Comp.rename_eval]
    exact hTail t' ht' _
  rcases hF : s.2.2.2.2.2 with _ | forg
  swap
  · unfold sig1KeyActiveHandleC
    simp only [bindV, Comp.eval, sig1KeyActivePreDispatchC, isSomeE, s1Forgery, saInner, v,
      Expr.eval, Ext.refl_wk', Env.get_zero', hF, ↓reduceIte, pure_bind, caseSumV]
    exact (isQueryBoundP_pure _ _ 0).mono (Nat.zero_le _)
  · cases t with
    | initPrin u =>
      have hQ : (sig1KeyActiveInitPrinB b.q_total
          (Γ₁ := [sig1KeyActiveStTy, keyIndQueryTy]) (Γ₂ := [.nat, sig1KeyActiveStTy, keyIndQueryTy])
          (Δ := [.nat, sig1KeyActiveStTy, keyIndQueryTy]) .zero .zero).queries lcPrimW lcZeroWS ≤ 32 :=
        (Comp.queries_le_queriesUB _ _ _).trans (by
          simp only [sig1KeyActiveInitPrinB, letV_queriesUB, bindV_queriesUB, s1Prim_primUB,
            sBytes32_queriesUB, qX25519Base_queriesUB, Comp.queriesUB]; omega)
      unfold sig1KeyActiveHandleC
      simp only [bindV, Comp.eval, sig1KeyActivePreDispatchC, isSomeE, s1Forgery, saInner, v,
        Expr.eval, Ext.refl_wk', Ext.step_wk', Env.get_zero', Env.get_succ', hF, Bool.false_eq_true,
        ↓reduceIte, keyIndQenc, caseSumV, bind_assoc, pure_bind]
      exact (isQueryBoundP_bind (n := 32) (m := 0) (comp_primBound _ _ hQ)
        (fun _ _ => isQueryBoundP_pure _ _ 0)).mono (by omega)
    | genSPK u j =>
      unfold sig1KeyActiveHandleC
      simp only [bindV, Comp.eval, sig1KeyActivePreDispatchC, isSomeE, s1Forgery, saInner, v,
        Expr.eval, Ext.refl_wk', Ext.step_wk', Env.get_zero', Env.get_succ', hF,
        Bool.false_eq_true, ↓reduceIte, keyIndQenc, caseSumV]
      split
      · have hQ : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] (si : Var Γ₁ sig1KeyStTy) (x : Var Γ₂ (.prod .nat .nat)),
            (sig1KeyTargetGenSpkB b.q_total (Δ := Δ) si x).queries lcPrimW lcZeroWS ≤ 32 := fun _ _ =>
          (Comp.queries_le_queriesUB _ _ _).trans (by
            simp only [sig1KeyTargetGenSpkB, bindV_queriesUB, caseOptV_queriesUB, s1Prim_primUB,
              qSigDdhSign_primUB, sBytes32_queriesUB, sRandom64_queriesUB, qX25519Base_queriesUB,
              qKemKeyGen_queriesUB, Comp.queriesUB]; omega)
        simp only [letV_eval, Comp.eval, bind_assoc, pure_bind]
        exact (isQueryBoundP_bind (n := 32) (m := 0) (comp_primBound _ _ (hQ _ _))
          (fun _ _ => isQueryBoundP_pure _ _ 0)).mono (by omega)
      · simp only [pure_bind, Expr.eval, letV_eval, Comp.eval, Env.get_zero', Env.get_succ', pa2Mk,
          litB, s1Pk, s1Fg, SignalPqxdh.Security.ReductionDsl.KeyInd.liftGdhToSigDdh_eval, Comp.rename_eval]
        exact hTail (.genSPK u j) ht _
    | initiateOPK _ _ _ | initiateNoOPK _ _ _ | acceptOPK _ _ _ _ | acceptNoOPK _ _ _ _ => simp [isSessionQ] at ht
    | corruptIK _ | genOPK _ _ _ | testSession _ | roQuery _ | revealDhSecrets
    | revealSessionKey _ | registerKey _ | revealSpkSk _ _ =>
      exact hInr _ ht (by
        simp only [sig1KeyActivePreDispatchC, isSomeE, s1Forgery, saInner, v, Expr.eval,
          Ext.refl_wk', Ext.step_wk', Env.get_zero', Env.get_succ', hF, Bool.false_eq_true,
          ↓reduceIte, keyIndQenc, caseSumV, Comp.eval])

private theorem fgKeyInd1KeyGapDhActiveDslProg_primBounded_gdhPrimQueryBudget (S : Setup)
    (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b) (U V : Bytes) :
    ((fgKeyInd1KeyGapDhActiveDslProg S b).eval (fun _ => A.1.run) (U, V)).IsQueryBoundP
      (fun q => isPrimQuery q = true) (gdhPrimQueryBudget S b) := by
  have hCallNS : ∀ {Δ : List PT} (stA : Var Δ gdh1KeyActiveStateTy) (qV : Var Δ keyIndQueryTy)
      (env : Env Δ) (t : KeyIndQuery S), env.get qV = keyIndQenc t → isSessionQ t = false →
      ((callGdhActiveHandle S b.q_total stA qV).eval env).IsQueryBoundP
        (fun q => isPrimQuery q = true) 32 := fun stA qV env t hq hns => by
    unfold callGdhActiveHandle
    simp only [letV_eval, bindV, Comp.eval, v, Expr.eval, Ext.step_wk', Ext.refl_wk', Env.get_zero',
      Env.get_succ', renameComp_eval, pullEnv_twoVarRen, liftGdhComp_eval, pa2Mk, paU, paV, paUp, paOpkMode, hq]
    let pa := (env.get stA).1.1.1
    let pa2 : params2Ty.denote :=
      (pa.1, (pa.2.1, (pa.2.2.1, (none, (false, (none, (none, (pa.2.2.2.2.2.2.2.2.1, (none, (1 : Nat))))))))))
    exact (isQueryBoundP_bind (n := 32) (m := 0)
      (gdhHandle2_liftPrimBound_NS S b.q_total pa2 (inBoundsParams2_none S pa.1 pa.2.1 pa.2.2.1 false _ 1) _ t hns)
      (fun _ _ => isQueryBoundP_pure _ _ 0)).mono (by omega)
  refine (act_primBounded_split S (fgKeyInd1KeyGapDhActiveDslProg S b) b.q_total
    (min b.q_on S.N_sess_tot) (fun _ => A.1.run) (keyIndAdv_gameBound S b A)
    (fun _ => keyIndAdv_sessionBound_on S b A) (U, V) ?_ ?_
    (fun _ _ => comp_primBound _ _ ((gdh1KeyActiveHandle_queries_prim_le S b.q_total).trans (by omega)))
    (fun t s ht => ?_)).mono (le_of_eq (split_prim_eq_gdhPrimQueryBudget S b))
  · change (fgKeyInd1KeyGapDhActiveDslProg S b).init.queries wPrim1Key wsZero1Key = 0
    have hP : (initParams1KeyActiveC S b (Γ₁ := .prod (B 32) (B 32) :: [.prod (B 32) (B 32)])
        (Δ := .prod (B 32) (B 32) :: [.prod (B 32) (B 32)]) .zero).queries wPrimGdh wsZero = 0 :=
      initParams1KeyActiveC_queries_zero S b .zero _
    simp [fgKeyInd1KeyGapDhActiveDslProg, liftGdhComp_queries_prim, hP, letV, bindV, Comp.queries]
  · change (gdh1KeyActiveFinish S b.q_total).queries wPrim1Key wsZero1Key ≤ _
    simp only [gdh1KeyActiveFinish, letV_queries, renameComp_queries, liftGdhComp_queries_prim]
    exact (gdhFinish_primQueries_le S b.q_total).trans (by omega)
  · change ((gdh1KeyActiveHandle S b.q_total).eval (.cons s (.cons (keyIndQenc t) .nil))).IsQueryBoundP _ _
    cases htk : t with
    | initiateOPK _ _ _ | initiateNoOPK _ _ _ | acceptOPK _ _ _ _ | acceptNoOPK _ _ _ _ => simp [htk, isSessionQ] at ht
    | initPrin _ | genSPK _ _ | genOPK _ _ _ | corruptIK _ | testSession _ | roQuery _ | revealDhSecrets
    | revealSessionKey _ | registerKey _ | revealSpkSk _ _ =>
      simp only [gdh1KeyActiveHandle, keyIndQenc, caseSumV, Comp.eval, v, Expr.eval, Env.get, Ext.refl_wk]
      first
        | exact comp_primBound _ _ ((genSpk1KeyActiveGdhB_queries_prim_le _ _ _).trans (by omega))
        | exact comp_primBound _ _ (by
            simp only [initPrin1KeyActiveGdhB, genOpkActiveGdhB, letV_queries, bindV_queries,
              liftGdhComp_queries_prim, gPrim_queries_wPrimGdh, sBytes32_queries, qX25519Base_queries, Comp.queries]; omega)
        | exact hCallNS _ _ _ t (by rw [htk]; rfl) ht

end

end SessionSplit

private def shcrKeyInd1KeyActiveDslAdv (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) : KemShCrAdv where
  State := Mid (keyIndSpec S) Bool (shcrKeyInd1KeyActiveDslProg S b).π.denote
    (shcrKeyInd1KeyActiveDslProg S b).σ.denote Bytes
  choosePk pk sk :=
    (shcrKeyInd1KeyActiveDslProg S b).eval1 (fun _ => A.1.run) (pk, sk) b.q_total false
  findCollision st ss ct :=
    (shcrKeyInd1KeyActiveDslProg S b).eval2 st (ss, ct) b.q_total false
  q_prim := primQueryBudget S b

private theorem shcrKeyInd1KeyActiveDslAdv_bounded (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) : (shcrKeyInd1KeyActiveDslAdv S b A).Bounded := by
  let R := shcrKeyInd1KeyActiveDslProg S b
  have hQ := shcrKeyInd1KeyActiveDslProg_totalPrimQueries_le S b
  have hP0 : ∀ n : ℕ,
      IsQueryBoundP (liftM (OracleSpec.query (spec := PrimBaseSpec) (.inl n)) :
        OracleComp PrimBaseSpec _) (fun q => isPrimQuery₀ q = true) 0 :=
    fun n => by rw [isQueryBoundP_query_iff]; simp [isPrimQuery₀]
  refine ⟨fun pk sk =>
      (R.eval1_queryBound (fun q => isPrimQuery₀ q = true) primW primWS (fun _ _ _ => le_rfl)
        hP0 (fun _ => A.1.run) (pk, sk) b.q_total false).mono ?_,
    fun st ss ct =>
      (R.eval2_queryBound (fun q => isPrimQuery₀ q = true) primW primWS (fun _ _ _ => le_rfl)
        hP0 st (ss, ct) b.q_total false).mono ?_⟩
  · unfold TwoStageCostedReduction.totalQueries at hQ
    have := Nat.mul_le_mul_left b.q_total
      (Nat.le_max_left (R.handlePre.queries primW primWS) (R.handlePost.queries primW primWS))
    have := Nat.le_max_left (R.chDone.queries primW primWS) (R.resume.queries primW primWS)
    dsimp only [shcrKeyInd1KeyActiveDslAdv, R] at *; omega
  · unfold TwoStageCostedReduction.totalQueries at hQ
    have := Nat.mul_le_mul_left b.q_total
      (Nat.le_max_right (R.handlePre.queries primW primWS) (R.handlePost.queries primW primWS))
    have := Nat.le_max_right (R.chDone.queries primW primWS) (R.resume.queries primW primWS)
    dsimp only [shcrKeyInd1KeyActiveDslAdv, R] at *; omega

theorem sigActiveAtomic_eval_eq (S : Setup) (b : QueryBudget)
    (adv : Unit → OracleComp (unifSpec + keyIndSpec S) Bool) (pk : Bytes) :
    (sigKeyInd1KeyActiveAtomicProg S b).eval adv pk = (sigKeyInd1KeyActiveDslProg S b).eval adv pk := by
  have ⟨hI, hH, hF⟩ := sigActive_unsupported S b
  have h := liftKeyInd1Stage_eval tlSigDdhKeyInd S (sigKeyInd1KeyActiveDslProg S b) hI hH hF adv pk
  have hId : embedVal (.prod (B 1569) (B 64)) = id := by funext ⟨_, _⟩; rfl
  rwa [hId, id_map] at h

theorem gdhActiveAtomic_eval_eq (S : Setup) (b : QueryBudget)
    (adv : Unit → OracleComp (unifSpec + keyIndSpec S) Bool) (U V : Bytes) :
    (fgKeyInd1KeyGapDhActiveAtomicProg S b).eval adv (U, V) =
      (fgKeyInd1KeyGapDhActiveDslProg S b).eval adv (U, V) := by
  have ⟨hI, hH, hF⟩ := gdhActive_unsupported S b
  have h := liftKeyInd1Stage_eval tlSigDdhKeyInd S (fgKeyInd1KeyGapDhActiveDslProg S b) hI hH hF adv (U, V)
  have hId : embedVal (B 32) = id := rfl
  rwa [hId, id_map] at h

/-- Semantic query bounds for `(pqxdhKeyInd1KeyActiveCostedSims S).eval`. -/
theorem pqxdhKeyInd1KeyActiveCostedSims_simBounds (S : Setup) :
    KeyIndReductionQueryBounds S (pqxdhKeyInd1KeyActiveCostedSims S).eval where
  sig_bounded := fun b A =>
    ⟨fun pk => by
       dsimp only [KeyIndCostedReductionFamily.eval, pqxdhKeyInd1KeyActiveCostedSims]
       rw [sigActiveAtomic_eval_eq]; exact sigKeyInd1KeyActiveDslProg_sigBounded S b _ pk,
     fun pk => by
       dsimp only [KeyIndCostedReductionFamily.eval, pqxdhKeyInd1KeyActiveCostedSims]
       rw [sigActiveAtomic_eval_eq]
       exact sigKeyInd1KeyActiveDslProg_ddhBounded_gdhQueryBudget S b A pk,
     fun pk => by
       dsimp only [KeyIndCostedReductionFamily.eval, pqxdhKeyInd1KeyActiveCostedSims]
       rw [sigActiveAtomic_eval_eq]
       exact sigKeyInd1KeyActiveDslProg_primBounded_gdhPrimQueryBudget S b A pk⟩
  shcr_bounded := fun b A => by
    let P := shcrKeyInd1KeyActiveDslProg S b
    have ⟨hI, hPre, hCh, hRes, hPost, hFin⟩ := shcrActive_unsupported S b
    refine kemShCrAdv_bounded_of_state_retract (A := shcrKeyInd1KeyActiveDslAdv S b A) rfl
      (embedMid (π := P.π) (σ := P.σ) (ch := B 1568))
      (projMid (π := P.π) (σ := P.σ) (ch := B 1568))
      (fun pk sk => liftKeyInd2Stage_eval1 tlPrimKeyInd S P hI hPre hCh
        (fun _ => A.1.run) (pk, sk) b.q_total false)
      (fun st' ss ct => by
        have hId : embedVal (B 1568) = id := rfl
        have hRet := embedMid_projMid (π := P.π) (σ := P.σ) (ch := B 1568) st'
        have h := liftKeyInd2Stage_eval2 tlPrimKeyInd S P hRes hPost hFin
          (projMid (π := P.π) (σ := P.σ) (ch := B 1568) st') (ss, ct) b.q_total false
        rwa [hRet, hId, id_map] at h)
      (shcrKeyInd1KeyActiveDslAdv_bounded S b A)
  gdh_bounded := fun b A =>
    ⟨fun U V => by
       dsimp only [KeyIndCostedReductionFamily.eval, pqxdhKeyInd1KeyActiveCostedSims]
       rw [gdhActiveAtomic_eval_eq]
       exact fgKeyInd1KeyGapDhActiveDslProg_ddhBounded_gdhQueryBudget S b A U V,
     fun U V => by
       dsimp only [KeyIndCostedReductionFamily.eval, pqxdhKeyInd1KeyActiveCostedSims]
       rw [gdhActiveAtomic_eval_eq]; exact fgKeyInd1KeyGapDhActiveDslProg_sigBounded S b _ U V,
     fun U V => by
       dsimp only [KeyIndCostedReductionFamily.eval, pqxdhKeyInd1KeyActiveCostedSims]
       rw [gdhActiveAtomic_eval_eq]
       exact fgKeyInd1KeyGapDhActiveDslProg_primBounded_gdhPrimQueryBudget S b A U V⟩

end

end Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveBounds

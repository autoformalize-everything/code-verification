/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotH  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFAuthM5Base  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.LenAIRfl
import Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfStatsSend
import Computational.Proofs.WordRAM.Compile.PqQueriesInAuthPrf
import Computational.Proofs.WordRAM.Form1.PqOpsShadowAuth
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps

/-!
# Compile Stats, Op-Filter, & `RedQueriesIn` for Audit-M5 `ckRecv` & `mkRecv` (`PqMFAuthM5PrfStatsSlot`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfStatsSlot

open CompCompileOpsOn (redOpsB)
open CompOpsBLemmas (compOpsB_bind compOpsB_iteD)
open CompileSimOn (RedQueriesIn)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiAuthPrim aiPrfMk mapAuthPrimQuery tlAuthPrim
  tlPrfMk)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (RSM5
  authM5StateTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlot (
  evalSlotRecvSchedPreKC m5SlotMetaTy prfCkRecvKindFinishC prfCkRecvKindInitC prfMkRecvKindFinishC
  prfMkRecvKindInitC slotBaseArmChalC slotBaseArmPrimC slotRoArmC slotRoRootArmC slotSyncMetaC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotH (ckRecvArm_recvH
  ckRecvArm_sendH m5SlotRecvChalClosedHC m5SlotRecvChalHC m5SlotRecvPrimClosedHC m5SlotRecvPrimHC
  m5SlotSendClosedHC m5SlotSendHC mkRecvArm_recvH mkRecvArm_sendH prfCkRecv1KeyKindProgH
  prfCkRecvKindFinishCH prfCkRecvKindHandleCH prfCkRecvKindInitCH prfMkRecv1KeyKindProgH
  prfMkRecvKindFinishCH prfMkRecvKindHandleCH prfMkRecvKindInitCH)
open Form1.PqOpsShadowAuth (compOpsB_dispatchAuthQ compOpsB_shadowArmC compOpsB_shadowBindC
  compOpsB_shadowFstC compOpsB_shadowInitC)
open Form1.Pqxdh.CanonComp (AuthPTagInRange PrfMkTagInRange tightWidths)
open Form1.Pqxdh.CanonCompInst (PrfMkTagMax)
open Form1.Pqxdh.PqCanonMFOps (redOpsB_of_sites)
open PqAuthMFTable (pqAuthMFOpB)
open PqMFAuthM5Base (ExprOk LegOk authPhaseB_ite authPhaseB_liftM5Comp1_tlAuthPrim
  authPhaseB_liftM5Comp1_tlPrfMk authPhaseB_liftM5PrimChal1_tlPrfMk authPhaseB_mapComp_tlAuthPrim
  authPhaseB_mapComp_tlPrfMk authPhaseB_roM5ShadowArmC authPhaseB_roRootM5ShadowArmC
  authPhaseB_syncM5ShadowRespC compNB_ite compNB_liftM5Comp1_tlAuthPrim compNB_liftM5Comp1_tlPrfMk
  compNB_liftM5PrimChal1_tlPrfMk compNB_roM5ShadowArmC compNB_roRootM5ShadowArmC
  compNB_syncM5ShadowRespC compOpsB_liftM5Comp1_tlAuthPrim_pqAuthMF
  compOpsB_liftM5Comp1_tlPrfMk_pqAuthMF compOpsB_liftM5PrimChal1_tlPrfMk_pqAuthMF
  compOpsB_mapComp_tlAuthPrim_pqAuthMF compOpsB_mapComp_tlPrfMk_pqAuthMF
  compOpsB_roM5ShadowArmC_pqAuthMF compOpsB_roRootM5ShadowArmC_pqAuthMF
  compOpsB_syncM5ShadowRespC_pqAuthMF compQueriesB compQueriesB_bind
  compQueriesB_liftM5Comp1_tlAuthPrim compQueriesB_liftM5Comp1_tlPrfMk
  compQueriesB_liftM5PrimChal1_tlPrfMk compQueriesB_mapComp legAuthPhaseB
  legOk_evalIdealRootCacheKC legOk_finishAuthM5RecvKC legOk_finishUnifSendHC
  legOk_prepareAuthM5RecvHC legOk_prepareAuthM5SendHC legacyLitMFB qin_roM5ShadowArmC
  qin_roRootM5ShadowArmC qin_shadowArmC qin_shadowBindC qin_shadowFstC qin_shadowInitC
  qin_syncM5ShadowRespC queriesIn_of_compQueriesB_prop redQueriesIn_mono)
open PqMFAuthM5PrfStatsSend (m5AuthPTagB m5AuthPTagB_inRange m5PrfMkTagB m5PrfMkTagB_inRange
  m5PrfMkTagB_max32768)
open PqMFNodesAuth1 (compNB_dispatchAuthQ compNB_shadowArmC compNB_shadowBindC compNB_shadowFstC
  compNB_shadowInitC)
open PqMFNodesKeyInd (compNB compNB_bind compNB_mapComp_tlAuthPrim compNB_mapComp_tlPrfMk
  compNB_mono legMapNB)
open PqMFTightAuth (authPhaseB authPhaseB_bind authPhaseB_dispatchAuthQ authPhaseB_mono
  authPhaseB_shadowArmC authPhaseB_shadowBindC authPhaseB_shadowFstC authPhaseB_shadowInitC)
open PqQueriesInAuthPrf (qin_dispatchAuthQ)
open _root_.ReductionDsl (Comp Ty Var)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.SignalPqxdh.LegacyCosted (pqPrimIface pqSig pqxdhOps)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (Ext letV)

local macro "krfl" : tactic => `(tactic| as_aux_lemma => kernel_rfl)
local macro "eok_rfl" : tactic => `(tactic| exact ⟨rfl, rfl, rfl⟩)
local macro "lok_rfl" : tactic => `(tactic| exact ⟨rfl, rfl, rfl⟩)

private def legSlotAuthPTagB : pqPrimIface.Tag → Bool
  | .x25519 | .x25519Base | .isCanonical | .pow8 | .sigPkGen
  | .kemKeyGen | .kemEncaps | .kemDecaps | .rootCreateChain | .chainKdfSeed | .chainKdfNext => true
  | .sigSign m | .sigVerify m => decide (m.val ≤ tightWidths.sig.val ∧ m.val ≤ 32768)
  | .hkdfDerive96 m => decide (m.val ≤ tightWidths.hkdf.val ∧ m.val ≤ 32768)
  | .spqrInitSend p c =>
      decide (tightWidths.spqrP.val ≤ p.val ∧ tightWidths.spqrC.val ≤ c.val ∧
        p.val ≤ 32768 ∧ c.val ≤ 32768)
  | .spqrInitRecv p c =>
      decide (tightWidths.spqrP.val ≤ p.val ∧ c.val ≤ tightWidths.spqrRecvC.val ∧
        p.val ≤ 32768 ∧ c.val ≤ 32768)
  | .deriveMsgKeys s => decide (s.val ≤ tightWidths.dmk.val ∧ s.val ≤ 32768)
  | .aeadEnc a m c =>
      decide (a.val ≤ tightWidths.encA.val ∧ m.val ≤ tightWidths.encM.val ∧
        tightWidths.encC.val ≤ c.val ∧ a.val ≤ 32768 ∧ m.val ≤ 32768 ∧ c.val ≤ 32768)
  | .aeadDec a c m =>
      decide (a.val ≤ tightWidths.decA.val ∧ c.val ≤ tightWidths.decC.val ∧
        tightWidths.decM.val ≤ m.val ∧ a.val ≤ 32768 ∧ c.val ≤ 32768 ∧ m.val ≤ 32768)

private def legSlotPrfMkTagB : _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface.Tag → Bool
  | .inl t => legSlotAuthPTagB t
  | .inr s => decide (s.val ≤ 32768)

private theorem legSlotAuthPTagB_tlAuthPrim (g : pqPrimIface.Tag) {Γ'} (e')
    (h : legSlotAuthPTagB g = true) :
    compQueriesB m5AuthPTagB (tlAuthPrim.mapQuery (Γ := Γ') g e') = true := by
  cases g <;> simp only [tlAuthPrim, mapAuthPrimQuery, compQueriesB, m5AuthPTagB,
    legSlotAuthPTagB] at h ⊢ <;> exact h

private theorem legSlotPrfMkTagB_tlPrfMk (g : _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface.Tag)
    {Γ'} (e') (h : legSlotPrfMkTagB g = true) :
    compQueriesB m5PrfMkTagB (tlPrfMk.mapQuery (Γ := Γ') g e') = true := by
  rcases g with g | s
  · cases g <;> simp only [tlPrfMk, mapAuthPrimQuery, compQueriesB, m5PrfMkTagB, m5AuthPTagB,
      legSlotPrfMkTagB, legSlotAuthPTagB] at h ⊢ <;> exact h
  · exact h

/-! ### Shared Legacy `LegOk` Bounds for `m5SlotSend`, `m5SlotRecvPrim`, `m5SlotRecvChal` -/

private theorem legOk_evalSlotRecvSchedPreKC (K_on K_ro : Nat)
    {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}
    (mst : Var Γ₁ authM5StateTy) (metaV : Var Γ₂ m5SlotMetaTy)
    (p : Var Γ₃ Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.preparedM5RecvTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    LegOk 7500 140000 22 10 (evalSlotRecvSchedPreKC (Δ := Δ) K_on K_ro mst metaV p) := by
  unfold evalSlotRecvSchedPreKC
  refine LegOk.le (K := 30 + 1 + (30 + 4000 + 3000 + 1) + 1)
    (L := 300 + (300 + 75000 + 55000 + 21) + 6) (S := 14 + 8) (Q := 7 + 3) ?_
  refine LegOk.letV (K0 := 30) (L0 := 300) (K1 := 30 + 4000 + 3000 + 1)
    (L1 := 300 + 75000 + 55000 + 21) (S1 := 14 + 8) (Q1 := 7 + 3) ?_ ?_
  · exact ⟨by krfl, by krfl, by krfl⟩
  dsimp only []
  refine LegOk.caseOpt (K0 := 30) (L0 := 300) (K1 := 4000) (L1 := 75000) (S1 := 14) (Q1 := 7)
    (K2 := 3000) (L2 := 55000) (S2 := 8) (Q2 := 3) ?_ ?_ ?_
  · exact ⟨by krfl, by krfl, by krfl⟩
  · exact (LegOk.bind (⟨by krfl, by krfl, by krfl⟩ : LegOk 200 4000 3 0 _) <|
      LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 10 100 _) <| LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 10 100 _) <|
      LegOk.ite (⟨by krfl, by krfl, by krfl⟩ : ExprOk 30 300 _)
        (LegOk.ite (⟨by krfl, by krfl, by krfl⟩ : ExprOk 200 3000 _)
          (LegOk.bind (⟨by krfl, by krfl, by krfl⟩ : LegOk 200 4000 2 0 _) (⟨by krfl, by krfl, by krfl⟩ : LegOk 120 1500 0 0 _))
          (LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 30 300 _) <|
           LegOk.ite (⟨by krfl, by krfl, by krfl⟩ : ExprOk 250 4000 _)
             (LegOk.ite (⟨by krfl, by krfl, by krfl⟩ : ExprOk 250 4000 _)
               (⟨by krfl, by krfl, by krfl⟩ : LegOk 140 1800 0 0 _)
               (LegOk.bind (⟨by krfl, by krfl, by krfl⟩ : LegOk 200 4000 2 0 _) (⟨by krfl, by krfl, by krfl⟩ : LegOk 120 1500 0 0 _)))
             (LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 30 300 _) <| LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 30 300 _) <|
              LegOk.ite (⟨by krfl, by krfl, by krfl⟩ : ExprOk 30 300 _)
                (LegOk.bind (LegOk.samplePrim .bytes32) <| LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 100 1200 _) <|
                 (⟨by krfl, by krfl, by krfl⟩ : LegOk 200 3000 0 0 _))
                (LegOk.bind (⟨by krfl, by krfl, by krfl⟩ : LegOk 200 4000 2 0 _)
                  (⟨by krfl, by krfl, by krfl⟩ : LegOk 200 2800 0 0 _)))))
        (LegOk.ite (⟨by krfl, by krfl, by krfl⟩ : ExprOk 200 3000 _) (⟨by krfl, by krfl, by krfl⟩ : LegOk 10 100 0 0 _)
          (LegOk.bind (⟨by krfl, by krfl, by krfl⟩ : LegOk 200 4000 2 0 _) <|
           LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 10 100 _) <| LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 10 100 _) <|
           LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 10 100 _) <|
           LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 160 2200 _) <|
           LegOk.bind (LegOk.query _ (ExprOk.var _)) <|
           LegOk.bind (LegOk.query _ (ExprOk.var _)) <|
           LegOk.bind (LegOk.query _ (⟨by krfl, by krfl, by krfl⟩ : ExprOk 60 700 _)) <|
           LegOk.caseOpt (ExprOk.var _) (⟨by krfl, by krfl, by krfl⟩ : LegOk 120 1500 0 0 _) <|
           LegOk.bind (LegOk.query _ (⟨by krfl, by krfl, by krfl⟩ : ExprOk 30 300 _)) <|
           LegOk.bind (LegOk.query _ (⟨by krfl, by krfl, by krfl⟩ : ExprOk 60 700 _)) <|
           LegOk.caseOpt (ExprOk.var _) (⟨by krfl, by krfl, by krfl⟩ : LegOk 120 1500 0 0 _)
             (⟨by krfl, by krfl, by krfl⟩ : LegOk 140 1800 0 0 _)))).le
  · exact (LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 30 300 _) <|
      LegOk.ite (⟨by krfl, by krfl, by krfl⟩ : ExprOk 30 300 _)
        (LegOk.bind (LegOk.query _ (⟨by krfl, by krfl, by krfl⟩ : ExprOk 60 700 _)) <|
         LegOk.caseOpt (ExprOk.var _) (⟨by krfl, by krfl, by krfl⟩ : LegOk 120 1500 0 0 _)
           (LegOk.ite (⟨by krfl, by krfl, by krfl⟩ : ExprOk 250 3500 _)
             (⟨by krfl, by krfl, by krfl⟩ : LegOk 320 4500 0 0 _) (⟨by krfl, by krfl, by krfl⟩ : LegOk 120 1500 0 0 _)))
        (LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 30 300 _) <|
         LegOk.ite (⟨by krfl, by krfl, by krfl⟩ : ExprOk 250 4000 _)
           (LegOk.ite (⟨by krfl, by krfl, by krfl⟩ : ExprOk 250 4000 _)
             (⟨by krfl, by krfl, by krfl⟩ : LegOk 140 1800 0 0 _)
             (LegOk.bind (legOk_evalIdealRootCacheKC K_on (⟨by krfl, by krfl, by krfl⟩ : ExprOk 60 800 _))
               (⟨by krfl, by krfl, by krfl⟩ : LegOk 120 1500 0 0 _)))
           (LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 30 300 _) <| LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 30 300 _) <|
            LegOk.ite (⟨by krfl, by krfl, by krfl⟩ : ExprOk 30 300 _)
              (LegOk.bind (LegOk.samplePrim .bytes32) <| LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 100 1200 _) <|
               (⟨by krfl, by krfl, by krfl⟩ : LegOk 200 3000 0 0 _))
              (LegOk.bind (legOk_evalIdealRootCacheKC K_on (⟨by krfl, by krfl, by krfl⟩ : ExprOk 60 800 _))
                (⟨by krfl, by krfl, by krfl⟩ : LegOk 200 2800 0 0 _))))).le

private theorem legOk_m5SlotSendClosedHC (S : Setup) (K_on K_ro : Nat) (opk : Bool) :
    LegOk 12000 250000 25 70 (m5SlotSendClosedHC S K_on K_ro opk) := by
  unfold m5SlotSendClosedHC m5SlotSendHC
  exact (LegOk.letV (by eok_rfl : ExprOk 10 100 _) <| LegOk.letV (by eok_rfl : ExprOk 10 100 _) <|
    LegOk.letV (by eok_rfl : ExprOk 10 100 _) <| LegOk.letV (by eok_rfl : ExprOk 10 100 _) <|
    LegOk.letV (by eok_rfl : ExprOk 10 100 _) <|
    LegOk.ite (by cases opk <;> eok_rfl : ExprOk 30 400 _) (by lok_rfl : LegOk 40 500 0 0 _) <|
    LegOk.bind (legOk_prepareAuthM5SendHC false S K_on K_ro opk (by eok_rfl : ExprOk 5 10 _) _ _) <|
    LegOk.caseOpt (ExprOk.var _) (by lok_rfl : LegOk 40 500 0 0 _) <|
    LegOk.ite (⟨by krfl, by krfl, by krfl⟩ : ExprOk 150 2500 _)
      (⟨by krfl, by krfl, by krfl⟩ : LegOk 150 2000 0 0 _) <|
    LegOk.letV (by eok_rfl : ExprOk 30 300 _) <|
    LegOk.bind (legOk_finishUnifSendHC _ _ _ _)
      (⟨by krfl, by krfl, by krfl⟩ : LegOk 150 2000 0 0 _)).le

private theorem legOk_m5SlotRecvPrimClosedHC (S : Setup) (K_on K_ro : Nat) (opk : Bool) :
    LegOk 18000 400000 30 90 (m5SlotRecvPrimClosedHC S K_on K_ro opk) := by
  unfold m5SlotRecvPrimClosedHC m5SlotRecvPrimHC
  exact (LegOk.letV (by eok_rfl : ExprOk 10 100 _) <| LegOk.letV (by eok_rfl : ExprOk 10 100 _) <|
    LegOk.letV (by eok_rfl : ExprOk 10 100 _) <| LegOk.letV (by eok_rfl : ExprOk 10 100 _) <|
    LegOk.bind (legOk_prepareAuthM5RecvHC false S K_on opk _ _ _) <|
    LegOk.caseOpt (ExprOk.var _) (by lok_rfl : LegOk 40 500 0 0 _) <|
    LegOk.bind (legOk_evalSlotRecvSchedPreKC K_on K_ro _ _ _) <|
    LegOk.caseOpt (ExprOk.var _) (⟨by krfl, by krfl, by krfl⟩ : LegOk 150 2000 0 0 _) <|
    LegOk.letV (by eok_rfl : ExprOk 10 100 _) <| LegOk.letV (by eok_rfl : ExprOk 10 100 _) <|
    LegOk.letV (by eok_rfl : ExprOk 10 100 _) <|
    LegOk.bind (LegOk.caseOpt (ExprOk.var _) (by lok_rfl : LegOk 10 100 0 0 _)
      (⟨by krfl, by krfl, by krfl⟩ : LegOk 200 7000 0 4 _)) <|
    LegOk.letV (by eok_rfl : ExprOk 30 300 _) <|
    LegOk.bind (legOk_finishAuthM5RecvKC false S K_on _ (ExprOk.var _)) <|
    (⟨by krfl, by krfl, by krfl⟩ : LegOk 150 2000 0 0 _)).le

private theorem legOk_m5SlotRecvChalClosedHC (S : Setup) (K_on K_ro : Nat) (opk : Bool) :
    LegOk 18000 400000 30 90 (m5SlotRecvChalClosedHC S K_on K_ro opk) := by
  unfold m5SlotRecvChalClosedHC m5SlotRecvChalHC
  exact (LegOk.letV (by eok_rfl : ExprOk 10 100 _) <| LegOk.letV (by eok_rfl : ExprOk 10 100 _) <|
    LegOk.letV (by eok_rfl : ExprOk 10 100 _) <| LegOk.letV (by eok_rfl : ExprOk 10 100 _) <|
    LegOk.bind (LegOk.liftPrimComp (legOk_prepareAuthM5RecvHC false S K_on opk _ _ _)) <|
    LegOk.caseOpt (ExprOk.var _) (by lok_rfl : LegOk 40 500 0 0 _) <|
    LegOk.bind (LegOk.liftPrimComp (legOk_evalSlotRecvSchedPreKC K_on K_ro _ _ _)) <|
    LegOk.caseOpt (ExprOk.var _) (⟨by krfl, by krfl, by krfl⟩ : LegOk 150 2000 0 0 _) <|
    LegOk.letV (by eok_rfl : ExprOk 10 100 _) <| LegOk.letV (by eok_rfl : ExprOk 10 100 _) <|
    LegOk.letV (by eok_rfl : ExprOk 10 100 _) <|
    LegOk.bind (LegOk.caseOpt (ExprOk.var _) (by lok_rfl : LegOk 10 100 0 0 _)
      (⟨by krfl, by krfl, by krfl⟩ : LegOk 200 7000 0 4 _)) <|
    LegOk.letV (by eok_rfl : ExprOk 30 300 _) <|
    LegOk.bind (LegOk.liftPrimComp (legOk_finishAuthM5RecvKC false S K_on _ (ExprOk.var _))) <|
    (⟨by krfl, by krfl, by krfl⟩ : LegOk 150 2000 0 0 _)).le

/-! ### Shared Atomic Sync & Base-Arm Helpers -/

private theorem slotBasePrim_nb {arg : Ty pqSig}
    {step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5}
    {Γ}
    (hs : legMapNB 5800
      (letV (Γ := [.prod authM5StateTy arg]) (.fst (.var .zero)) fun mst =>
       letV (.snd (.var (.succ .zero))) fun x => step mst x) = true) :
    compNB 5980 (slotBaseArmPrimC (Γ := Γ) step) = true := by
  unfold slotBaseArmPrimC
  exact compNB_mono (K := (5800 + 30 + 5) + 50 + 1) (by decide)
    (compNB_bind (compNB_liftM5Comp1_tlAuthPrim (K := 5800) (Ke := 30) rfl hs) rfl)

private theorem slotBasePrim_pb {arg : Ty pqSig}
    {step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5}
    {Γ}
    (hs : legAuthPhaseB 48000 15 10
      (letV (Γ := [.prod authM5StateTy arg]) (.fst (.var .zero)) fun mst =>
       letV (.snd (.var (.succ .zero))) fun x => step mst x) = true) :
    authPhaseB 49880 15 10 (slotBaseArmPrimC (Γ := Γ) step) = true := by
  unfold slotBaseArmPrimC
  exact authPhaseB_mono (L := (48000 + 300 + 10) + 600 + 6) (S := 15 + 0) (Q := 10 + 0)
    (by decide) (by decide) (by decide)
    (authPhaseB_bind (L1 := 48000 + 300 + 10) (S1 := 15) (Q1 := 10) (L2 := 600) (S2 := 0) (Q2 := 0)
      (authPhaseB_liftM5Comp1_tlAuthPrim (L := 48000) (S := 15) (Q := 10) (Le := 300) rfl hs) rfl)

private theorem slotBasePrim_ops {arg : Ty pqSig}
    {step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5}
    {Γ}
    (hs : SitesBudgetV.compOpsB legacyLitMFB
      (letV (Γ := [.prod authM5StateTy arg]) (.fst (.var .zero)) fun mst =>
       letV (.snd (.var (.succ .zero))) fun x => step mst x) = true) :
    SitesBudgetV.compOpsB pqAuthMFOpB (slotBaseArmPrimC (Γ := Γ) step) = true := by
  unfold slotBaseArmPrimC; exact compOpsB_bind (compOpsB_liftM5Comp1_tlAuthPrim_pqAuthMF rfl hs) rfl

private theorem slotBaseChal_nb {arg : Ty pqSig}
    {step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5}
    {Γ}
    (hs : legMapNB 5800
      (letV (Γ := [.prod authM5StateTy arg]) (.fst (.var .zero)) fun mst =>
       letV (.snd (.var (.succ .zero))) fun x => step mst x) = true) :
    compNB 5980 (slotBaseArmChalC (Γ := Γ) step) = true := by
  unfold slotBaseArmChalC
  exact compNB_mono (K := (5800 + 30 + 5) + 50 + 1) (by decide)
    (compNB_bind (compNB_liftM5PrimChal1_tlPrfMk (K := 5800) (Ke := 30) rfl hs) rfl)

private theorem slotBaseChal_pb {arg : Ty pqSig}
    {step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5}
    {Γ}
    (hs : legAuthPhaseB 48000 15 10
      (letV (Γ := [.prod authM5StateTy arg]) (.fst (.var .zero)) fun mst =>
       letV (.snd (.var (.succ .zero))) fun x => step mst x) = true) :
    authPhaseB 49880 15 10 (slotBaseArmChalC (Γ := Γ) step) = true := by
  unfold slotBaseArmChalC
  exact authPhaseB_mono (L := (48000 + 300 + 10) + 600 + 6) (S := 15 + 0) (Q := 10 + 0)
    (by decide) (by decide) (by decide)
    (authPhaseB_bind (L1 := 48000 + 300 + 10) (S1 := 15) (Q1 := 10) (L2 := 600) (S2 := 0) (Q2 := 0)
      (authPhaseB_liftM5PrimChal1_tlPrfMk (L := 48000) (S := 15) (Q := 10) (Le := 300) rfl hs) rfl)

private theorem slotBaseChal_ops {arg : Ty pqSig}
    {step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5}
    {Γ}
    (hs : SitesBudgetV.compOpsB legacyLitMFB
      (letV (Γ := [.prod authM5StateTy arg]) (.fst (.var .zero)) fun mst =>
       letV (.snd (.var (.succ .zero))) fun x => step mst x) = true) :
    SitesBudgetV.compOpsB pqAuthMFOpB (slotBaseArmChalC (Γ := Γ) step) = true := by
  unfold slotBaseArmChalC; exact compOpsB_bind (compOpsB_liftM5PrimChal1_tlPrfMk_pqAuthMF rfl hs) rfl

/-! ## `prfCkRecv1KeyKindProgH` -/

theorem ckRecvH_init_nb (S : Setup) (b : QueryBudget) :
    compNB (1000 + 10 + 10) (prfCkRecv1KeyKindProgH S b).init = true := by
  simp only [prfCkRecv1KeyKindProgH, prfCkRecvKindInitCH, prfCkRecvKindInitC]
  exact compNB_shadowInitC (compNB_mono (K := 700 + 280 + 1) (by decide)
    (compNB_bind (compNB_mapComp_tlAuthPrim (K := 700) (by krfl)) rfl)) rfl

theorem ckRecvH_finish_nb (S : Setup) (b : QueryBudget) :
    compNB (200 + 10) (prfCkRecv1KeyKindProgH S b).finish = true := by
  simp only [prfCkRecv1KeyKindProgH, prfCkRecvKindFinishCH, prfCkRecvKindFinishC]
  exact compNB_shadowFstC rfl

theorem ckRecvH_handle_nb (S : Setup) (b : QueryBudget) :
    compNB (20 + 50 + (8 * 6000 + 4 * 52000 + 35) + 1) (prfCkRecv1KeyKindProgH S b).handle = true := by
  let F := AuthKindFuels.ofBudget S b
  have hS : ∀ opk, compNB 52000 (ckRecvArm_sendH S F opk) = true := fun opk => by
    unfold ckRecvArm_sendH slotSyncMetaC
    exact compNB_shadowBindC (K1 := 47970) (K2 := 4000)
      (compNB_mono (K := 12000 + 30 + 5) (by decide)
        (compNB_liftM5Comp1_tlAuthPrim (K := 12000) (Ke := 30) rfl
          (legOk_m5SlotSendClosedHC S F.K_on F.K_ro opk).nb))
      (compNB_mono (K := 30 + (3800 + 40 + 1) + 1) (by decide)
        (compNB_bind rfl (compNB_bind (compNB_syncM5ShadowRespC F.K_cap rfl rfl) rfl)))
  have hR : ∀ opk, compNB 52000 (ckRecvArm_recvH S F opk) = true := fun opk => by
    unfold ckRecvArm_recvH slotSyncMetaC
    exact compNB_shadowBindC (K1 := 47970) (K2 := 4000)
      (compNB_mono (K := 18000 + 30 + 5) (by decide)
        (compNB_liftM5Comp1_tlAuthPrim (K := 18000) (Ke := 30) rfl
          (legOk_m5SlotRecvPrimClosedHC S F.K_on F.K_ro opk).nb))
      (compNB_mono (K := 30 + (3800 + 40 + 1) + 1) (by decide)
        (compNB_bind rfl (compNB_bind (compNB_syncM5ShadowRespC F.K_cap rfl rfl) rfl)))
  simp only [prfCkRecv1KeyKindProgH, prfCkRecvKindHandleCH]
  apply compNB_ite 20 50 (8 * 6000 + 4 * 52000 + 35)
  · krfl
  · krfl
  refine compNB_dispatchAuthQ 6000 52000 rfl ?_ ?_ ?_ ?_ (hS true) (hS false) (hR true) (hR false)
    (compNB_shadowArmC (K := 5980) (by
      unfold slotRoArmC; exact compNB_mono (K := 2500 + 40 + 1) (by decide)
        (compNB_bind (compNB_roM5ShadowArmC aiAuthPrim false F.K_cap rfl rfl) rfl)))
    (compNB_shadowArmC (K := 5980) (by
      unfold slotRoRootArmC; refine compNB_mono (K := 80 + 60 + (2500 + 80 + 1) + 1) (by decide) ?_
      apply compNB_ite 80 60 (2500 + 80 + 1)
      · krfl
      · krfl
      exact compNB_bind (compNB_roRootM5ShadowArmC aiAuthPrim false F.K_cap rfl rfl) (by krfl)))
    (compNB_shadowArmC (K := 5980) (by krfl)) ?_
  all_goals exact compNB_shadowArmC (K := 5980) (slotBasePrim_nb (by krfl))

theorem ckRecvH_init_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (20000 + 200 + 80) 20 20 (prfCkRecv1KeyKindProgH S b).init = true := by
  simp only [prfCkRecv1KeyKindProgH, prfCkRecvKindInitCH, prfCkRecvKindInitC]
  exact authPhaseB_shadowInitC (authPhaseB_mono (L := 14000 + 5000 + 6) (S := 20 + 0) (Q := 20 + 0)
    (by decide) (by decide) (by decide)
    (authPhaseB_bind (L1 := 14000) (S1 := 20) (Q1 := 20) (L2 := 5000) (S2 := 0) (Q2 := 0)
      (authPhaseB_mapComp_tlAuthPrim (L := 14000) (S := 20) (Q := 20) (by krfl)) (by krfl))) rfl

theorem ckRecvH_finish_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (2000 + 25) 0 0 (prfCkRecv1KeyKindProgH S b).finish = true := by
  simp only [prfCkRecv1KeyKindProgH, prfCkRecvKindFinishCH, prfCkRecvKindFinishC]
  exact authPhaseB_shadowFstC rfl

theorem ckRecvH_handle_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (100 + 500 + (8 * 50000 + 2 * 600000 + 2 * 850000 + 550) + 20)
      (0 + (8 * 15 + 2 * 50 + 2 * 90)) (0 + (8 * 10 + 2 * 180 + 2 * 280))
      (prfCkRecv1KeyKindProgH S b).handle = true := by
  let F := AuthKindFuels.ofBudget S b
  have hS : ∀ opk, authPhaseB 600000 50 180 (ckRecvArm_sendH S F opk) = true := fun opk => by
    unfold ckRecvArm_sendH slotSyncMetaC
    exact authPhaseB_shadowBindC (L1 := 559840) (S1 := 45) (Q1 := 175) (L2 := 40000) (S2 := 5) (Q2 := 5)
      (authPhaseB_mono (L := 250000 + 300 + 10) (S := 25) (Q := 70) (by decide) (by decide) (by decide)
        (authPhaseB_liftM5Comp1_tlAuthPrim (L := 250000) (S := 25) (Q := 70) (Le := 300) rfl
          (legOk_m5SlotSendClosedHC S F.K_on F.K_ro opk).pb))
      (authPhaseB_mono (L := 300 + (37000 + 500 + 6) + 6) (S := 0 + (0 + 0)) (Q := 0 + (0 + 0))
        (by decide) (by decide) (by decide)
        (authPhaseB_bind (L1 := 300) (S1 := 0) (Q1 := 0) (L2 := 37000 + 500 + 6) (S2 := 0) (Q2 := 0) rfl
          (authPhaseB_bind (L1 := 37000) (S1 := 0) (Q1 := 0) (L2 := 500) (S2 := 0) (Q2 := 0)
            (authPhaseB_syncM5ShadowRespC F.K_cap rfl rfl) rfl)))
  have hR : ∀ opk, authPhaseB 850000 90 280 (ckRecvArm_recvH S F opk) = true := fun opk => by
    unfold ckRecvArm_recvH slotSyncMetaC
    exact authPhaseB_shadowBindC (L1 := 809840) (S1 := 85) (Q1 := 275) (L2 := 40000) (S2 := 5) (Q2 := 5)
      (authPhaseB_mono (L := 400000 + 300 + 10) (S := 30) (Q := 90) (by decide) (by decide) (by decide)
        (authPhaseB_liftM5Comp1_tlAuthPrim (L := 400000) (S := 30) (Q := 90) (Le := 300) rfl
          (legOk_m5SlotRecvPrimClosedHC S F.K_on F.K_ro opk).pb))
      (authPhaseB_mono (L := 300 + (37000 + 500 + 6) + 6) (S := 0 + (0 + 0)) (Q := 0 + (0 + 0))
        (by decide) (by decide) (by decide)
        (authPhaseB_bind (L1 := 300) (S1 := 0) (Q1 := 0) (L2 := 37000 + 500 + 6) (S2 := 0) (Q2 := 0) rfl
          (authPhaseB_bind (L1 := 37000) (S1 := 0) (Q1 := 0) (L2 := 500) (S2 := 0) (Q2 := 0)
            (authPhaseB_syncM5ShadowRespC F.K_cap rfl rfl) rfl)))
  simp only [prfCkRecv1KeyKindProgH, prfCkRecvKindHandleCH]
  refine authPhaseB_ite (Lc := 100) (Lt := 500) (St := 0) (Qt := 0)
    (Le := 8 * 50000 + 2 * 600000 + 2 * 850000 + 550)
    (Se := 8 * 15 + 2 * 50 + 2 * 90) (Qe := 8 * 10 + 2 * 180 + 2 * 280) rfl rfl ?_
  refine authPhaseB_dispatchAuthQ 50000 15 10 600000 50 180 850000 90 280 rfl ?_ ?_ ?_ ?_
    (hS true) (hS false) (hR true) (hR false)
    (authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) (by
      unfold slotRoArmC
      exact authPhaseB_mono (L := 26000 + 500 + 6) (S := 3 + 0) (Q := 0 + 0) (by decide) (by decide) (by decide)
        (authPhaseB_bind (L1 := 26000) (S1 := 3) (Q1 := 0) (L2 := 500) (S2 := 0) (Q2 := 0)
          (authPhaseB_roM5ShadowArmC aiAuthPrim false F.K_cap rfl rfl) rfl)))
    (authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) (by
      unfold slotRoRootArmC
      exact authPhaseB_mono (L := 1200 + 800 + (26000 + 800 + 6) + 20) (S := 0 + (3 + 0)) (Q := 0 + (0 + 0))
        (by decide) (by decide) (by decide)
        (authPhaseB_ite (Lc := 1200) (Lt := 800) (St := 0) (Qt := 0) (Le := 26000 + 800 + 6) (Se := 3 + 0) (Qe := 0 + 0)
          rfl rfl (authPhaseB_bind (L1 := 26000) (S1 := 3) (Q1 := 0) (L2 := 800) (S2 := 0) (Q2 := 0)
            (authPhaseB_roRootM5ShadowArmC aiAuthPrim false F.K_cap rfl rfl) rfl))))
    (authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) rfl) ?_
  all_goals exact authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) (slotBasePrim_pb (by krfl))

theorem ckRecvH_pqAuthMFOpB (S : Setup) (b : QueryBudget) :
    redOpsB pqAuthMFOpB (prfCkRecv1KeyKindProgH S b) = true := by
  let F := AuthKindFuels.ofBudget S b
  refine redOpsB_of_sites
    (by simp only [prfCkRecv1KeyKindProgH, prfCkRecvKindInitCH, prfCkRecvKindInitC]
        exact compOpsB_shadowInitC (compOpsB_bind (compOpsB_mapComp_tlAuthPrim_pqAuthMF (by krfl)) rfl) rfl) ?_
    (by simp only [prfCkRecv1KeyKindProgH, prfCkRecvKindFinishCH, prfCkRecvKindFinishC]
        exact compOpsB_shadowFstC rfl)
  have hS : ∀ opk, SitesBudgetV.compOpsB pqAuthMFOpB (ckRecvArm_sendH S F opk) = true := fun opk => by
    unfold ckRecvArm_sendH slotSyncMetaC
    exact compOpsB_shadowBindC
      (compOpsB_liftM5Comp1_tlAuthPrim_pqAuthMF rfl (legOk_m5SlotSendClosedHC S F.K_on F.K_ro opk).ops)
      (compOpsB_bind rfl (compOpsB_bind (compOpsB_syncM5ShadowRespC_pqAuthMF F.K_cap rfl rfl) rfl))
  have hR : ∀ opk, SitesBudgetV.compOpsB pqAuthMFOpB (ckRecvArm_recvH S F opk) = true := fun opk => by
    unfold ckRecvArm_recvH slotSyncMetaC
    exact compOpsB_shadowBindC
      (compOpsB_liftM5Comp1_tlAuthPrim_pqAuthMF rfl (legOk_m5SlotRecvPrimClosedHC S F.K_on F.K_ro opk).ops)
      (compOpsB_bind rfl (compOpsB_bind (compOpsB_syncM5ShadowRespC_pqAuthMF F.K_cap rfl rfl) rfl))
  simp only [prfCkRecv1KeyKindProgH, prfCkRecvKindHandleCH]
  refine compOpsB_iteD rfl rfl ?_
  refine compOpsB_dispatchAuthQ rfl ?_ ?_ ?_ ?_ (hS true) (hS false) (hR true) (hR false)
    (compOpsB_shadowArmC (by unfold slotRoArmC; exact compOpsB_bind (compOpsB_roM5ShadowArmC_pqAuthMF aiAuthPrim false F.K_cap rfl rfl) rfl))
    (compOpsB_shadowArmC (by unfold slotRoRootArmC; exact compOpsB_iteD rfl rfl (compOpsB_bind (compOpsB_roRootM5ShadowArmC_pqAuthMF aiAuthPrim false F.K_cap rfl rfl) rfl)))
    (compOpsB_shadowArmC rfl) ?_
  all_goals exact compOpsB_shadowArmC (slotBasePrim_ops (by krfl))

theorem ckRecvH_inRange (S : Setup) (b : QueryBudget) :
    RedQueriesIn (AuthPTagInRange tightWidths) (prfCkRecv1KeyKindProgH S b) := by
  let F := AuthKindFuels.ofBudget S b
  have hBase : ∀ {arg : Ty pqSig}
      {step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
        Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5} {Γ},
      compQueriesB legSlotAuthPTagB
        (letV (Γ := [.prod authM5StateTy arg]) (.fst (.var .zero)) fun mst =>
         letV (.snd (.var (.succ .zero))) fun x => step mst x) = true →
      CompCompileOn.QueriesIn (AuthPTagInRange tightWidths) (slotBaseArmPrimC (Γ := Γ) step) := fun hs => by
    unfold slotBaseArmPrimC
    exact ⟨queriesIn_of_compQueriesB_prop m5AuthPTagB m5AuthPTagB_inRange _
      (compQueriesB_liftM5Comp1_tlAuthPrim legSlotAuthPTagB_tlAuthPrim hs), trivial⟩
  have hS : ∀ opk, CompCompileOn.QueriesIn (AuthPTagInRange tightWidths) (ckRecvArm_sendH S F opk) := fun opk => by
    unfold ckRecvArm_sendH slotSyncMetaC
    exact qin_shadowBindC
      (queriesIn_of_compQueriesB_prop m5AuthPTagB m5AuthPTagB_inRange _
        (compQueriesB_liftM5Comp1_tlAuthPrim legSlotAuthPTagB_tlAuthPrim (by cases opk <;> krfl)))
      ⟨trivial, qin_syncM5ShadowRespC _ _ _, trivial⟩
  have hR : ∀ opk, CompCompileOn.QueriesIn (AuthPTagInRange tightWidths) (ckRecvArm_recvH S F opk) := fun opk => by
    unfold ckRecvArm_recvH slotSyncMetaC
    exact qin_shadowBindC
      (queriesIn_of_compQueriesB_prop m5AuthPTagB m5AuthPTagB_inRange _
        (compQueriesB_liftM5Comp1_tlAuthPrim legSlotAuthPTagB_tlAuthPrim (by cases opk <;> krfl)))
      ⟨trivial, qin_syncM5ShadowRespC _ _ _, trivial⟩
  refine ⟨by simp only [prfCkRecv1KeyKindProgH, prfCkRecvKindInitCH, prfCkRecvKindInitC]
             exact qin_shadowInitC ⟨queriesIn_of_compQueriesB_prop m5AuthPTagB m5AuthPTagB_inRange _
               (compQueriesB_mapComp tlAuthPrim _ _ legSlotAuthPTagB_tlAuthPrim _ (by krfl)), trivial⟩,
    ?_, qin_shadowFstC trivial⟩
  simp only [prfCkRecv1KeyKindProgH, prfCkRecvKindHandleCH]
  refine ⟨trivial, qin_dispatchAuthQ ?_ ?_ ?_ ?_ (hS true) (hS false) (hR true) (hR false)
    (qin_shadowArmC (by unfold slotRoArmC; exact ⟨qin_roM5ShadowArmC aiAuthPrim false F.K_cap _ _, trivial⟩))
    (qin_shadowArmC (by unfold slotRoRootArmC; exact ⟨trivial, qin_roRootM5ShadowArmC aiAuthPrim false F.K_cap _ _, trivial⟩))
    (qin_shadowArmC trivial) ?_⟩
  all_goals exact qin_shadowArmC (hBase (by krfl))

/-! ## `prfMkRecv1KeyKindProgH` -/

theorem mkRecvH_init_nb (S : Setup) (b : QueryBudget) :
    compNB (1000 + 10 + 10) (prfMkRecv1KeyKindProgH S b).init = true := by
  simp only [prfMkRecv1KeyKindProgH, prfMkRecvKindInitCH, prfMkRecvKindInitC]
  exact compNB_shadowInitC (compNB_mono (K := 700 + 280 + 1) (by decide)
    (compNB_bind (compNB_mapComp_tlPrfMk (K := 700) (by krfl)) rfl)) rfl

theorem mkRecvH_finish_nb (S : Setup) (b : QueryBudget) :
    compNB (200 + 10) (prfMkRecv1KeyKindProgH S b).finish = true := by
  simp only [prfMkRecv1KeyKindProgH, prfMkRecvKindFinishCH, prfMkRecvKindFinishC]
  exact compNB_shadowFstC rfl

theorem mkRecvH_handle_nb (S : Setup) (b : QueryBudget) :
    compNB (20 + 50 + (8 * 6000 + 4 * 52000 + 35) + 1) (prfMkRecv1KeyKindProgH S b).handle = true := by
  let F := AuthKindFuels.ofBudget S b
  have hS : ∀ opk, compNB 52000 (mkRecvArm_sendH S F opk) = true := fun opk => by
    unfold mkRecvArm_sendH slotSyncMetaC
    exact compNB_shadowBindC (K1 := 47970) (K2 := 4000)
      (compNB_mono (K := 12000 + 30 + 5) (by decide)
        (compNB_liftM5PrimChal1_tlPrfMk (K := 12000) (Ke := 30) rfl
          (legOk_m5SlotSendClosedHC S F.K_on F.K_ro opk).nb))
      (compNB_mono (K := 30 + (3800 + 40 + 1) + 1) (by decide)
        (compNB_bind rfl (compNB_bind (compNB_syncM5ShadowRespC F.K_cap rfl rfl) rfl)))
  have hR : ∀ opk, compNB 52000 (mkRecvArm_recvH S F opk) = true := fun opk => by
    unfold mkRecvArm_recvH slotSyncMetaC
    exact compNB_shadowBindC (K1 := 47970) (K2 := 4000)
      (compNB_mono (K := 18000 + 30 + 5) (by decide)
        (compNB_liftM5Comp1_tlPrfMk (K := 18000) (Ke := 30) rfl
          (legOk_m5SlotRecvChalClosedHC S F.K_on F.K_ro opk).nb))
      (compNB_mono (K := 30 + (3800 + 40 + 1) + 1) (by decide)
        (compNB_bind rfl (compNB_bind (compNB_syncM5ShadowRespC F.K_cap rfl rfl) rfl)))
  simp only [prfMkRecv1KeyKindProgH, prfMkRecvKindHandleCH]
  apply compNB_ite 20 50 (8 * 6000 + 4 * 52000 + 35)
  · krfl
  · krfl
  refine compNB_dispatchAuthQ 6000 52000 rfl ?_ ?_ ?_ ?_ (hS true) (hS false) (hR true) (hR false)
    (compNB_shadowArmC (K := 5980) (by
      unfold slotRoArmC; exact compNB_mono (K := 2500 + 40 + 1) (by decide)
        (compNB_bind (compNB_roM5ShadowArmC aiPrfMk false F.K_cap rfl rfl) rfl)))
    (compNB_shadowArmC (K := 5980) (by
      unfold slotRoRootArmC; refine compNB_mono (K := 80 + 60 + (2500 + 80 + 1) + 1) (by decide) ?_
      apply compNB_ite 80 60 (2500 + 80 + 1)
      · krfl
      · krfl
      exact compNB_bind (compNB_roRootM5ShadowArmC aiPrfMk false F.K_cap rfl rfl) (by krfl)))
    (compNB_shadowArmC (K := 5980) (by krfl)) ?_
  all_goals exact compNB_shadowArmC (K := 5980) (slotBaseChal_nb (by krfl))

theorem mkRecvH_init_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (20000 + 200 + 80) 20 20 (prfMkRecv1KeyKindProgH S b).init = true := by
  simp only [prfMkRecv1KeyKindProgH, prfMkRecvKindInitCH, prfMkRecvKindInitC]
  exact authPhaseB_shadowInitC (authPhaseB_mono (L := 14000 + 5000 + 6) (S := 20 + 0) (Q := 20 + 0)
    (by decide) (by decide) (by decide)
    (authPhaseB_bind (L1 := 14000) (S1 := 20) (Q1 := 20) (L2 := 5000) (S2 := 0) (Q2 := 0)
      (authPhaseB_mapComp_tlPrfMk (L := 14000) (S := 20) (Q := 20) (by krfl)) (by krfl))) rfl

theorem mkRecvH_finish_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (2000 + 25) 0 0 (prfMkRecv1KeyKindProgH S b).finish = true := by
  simp only [prfMkRecv1KeyKindProgH, prfMkRecvKindFinishCH, prfMkRecvKindFinishC]
  exact authPhaseB_shadowFstC rfl

theorem mkRecvH_handle_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (100 + 500 + (8 * 50000 + 2 * 600000 + 2 * 850000 + 550) + 20)
      (0 + (8 * 15 + 2 * 50 + 2 * 90)) (0 + (8 * 10 + 2 * 180 + 2 * 280))
      (prfMkRecv1KeyKindProgH S b).handle = true := by
  let F := AuthKindFuels.ofBudget S b
  have hS : ∀ opk, authPhaseB 600000 50 180 (mkRecvArm_sendH S F opk) = true := fun opk => by
    unfold mkRecvArm_sendH slotSyncMetaC
    exact authPhaseB_shadowBindC (L1 := 559840) (S1 := 45) (Q1 := 175) (L2 := 40000) (S2 := 5) (Q2 := 5)
      (authPhaseB_mono (L := 250000 + 300 + 10) (S := 25) (Q := 70) (by decide) (by decide) (by decide)
        (authPhaseB_liftM5PrimChal1_tlPrfMk (L := 250000) (S := 25) (Q := 70) (Le := 300) rfl
          (legOk_m5SlotSendClosedHC S F.K_on F.K_ro opk).pb))
      (authPhaseB_mono (L := 300 + (37000 + 500 + 6) + 6) (S := 0 + (0 + 0)) (Q := 0 + (0 + 0))
        (by decide) (by decide) (by decide)
        (authPhaseB_bind (L1 := 300) (S1 := 0) (Q1 := 0) (L2 := 37000 + 500 + 6) (S2 := 0) (Q2 := 0) rfl
          (authPhaseB_bind (L1 := 37000) (S1 := 0) (Q1 := 0) (L2 := 500) (S2 := 0) (Q2 := 0)
            (authPhaseB_syncM5ShadowRespC F.K_cap rfl rfl) rfl)))
  have hR : ∀ opk, authPhaseB 850000 90 280 (mkRecvArm_recvH S F opk) = true := fun opk => by
    unfold mkRecvArm_recvH slotSyncMetaC
    exact authPhaseB_shadowBindC (L1 := 809840) (S1 := 85) (Q1 := 275) (L2 := 40000) (S2 := 5) (Q2 := 5)
      (authPhaseB_mono (L := 400000 + 300 + 10) (S := 30) (Q := 90) (by decide) (by decide) (by decide)
        (authPhaseB_liftM5Comp1_tlPrfMk (L := 400000) (S := 30) (Q := 90) (Le := 300) rfl
          (legOk_m5SlotRecvChalClosedHC S F.K_on F.K_ro opk).pb))
      (authPhaseB_mono (L := 300 + (37000 + 500 + 6) + 6) (S := 0 + (0 + 0)) (Q := 0 + (0 + 0))
        (by decide) (by decide) (by decide)
        (authPhaseB_bind (L1 := 300) (S1 := 0) (Q1 := 0) (L2 := 37000 + 500 + 6) (S2 := 0) (Q2 := 0) rfl
          (authPhaseB_bind (L1 := 37000) (S1 := 0) (Q1 := 0) (L2 := 500) (S2 := 0) (Q2 := 0)
            (authPhaseB_syncM5ShadowRespC F.K_cap rfl rfl) rfl)))
  simp only [prfMkRecv1KeyKindProgH, prfMkRecvKindHandleCH]
  refine authPhaseB_ite (Lc := 100) (Lt := 500) (St := 0) (Qt := 0)
    (Le := 8 * 50000 + 2 * 600000 + 2 * 850000 + 550)
    (Se := 8 * 15 + 2 * 50 + 2 * 90) (Qe := 8 * 10 + 2 * 180 + 2 * 280) rfl rfl ?_
  refine authPhaseB_dispatchAuthQ 50000 15 10 600000 50 180 850000 90 280 rfl ?_ ?_ ?_ ?_
    (hS true) (hS false) (hR true) (hR false)
    (authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) (by
      unfold slotRoArmC
      exact authPhaseB_mono (L := 26000 + 500 + 6) (S := 3 + 0) (Q := 0 + 0) (by decide) (by decide) (by decide)
        (authPhaseB_bind (L1 := 26000) (S1 := 3) (Q1 := 0) (L2 := 500) (S2 := 0) (Q2 := 0)
          (authPhaseB_roM5ShadowArmC aiPrfMk false F.K_cap rfl rfl) rfl)))
    (authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) (by
      unfold slotRoRootArmC
      exact authPhaseB_mono (L := 1200 + 800 + (26000 + 800 + 6) + 20) (S := 0 + (3 + 0)) (Q := 0 + (0 + 0))
        (by decide) (by decide) (by decide)
        (authPhaseB_ite (Lc := 1200) (Lt := 800) (St := 0) (Qt := 0) (Le := 26000 + 800 + 6) (Se := 3 + 0) (Qe := 0 + 0)
          rfl rfl (authPhaseB_bind (L1 := 26000) (S1 := 3) (Q1 := 0) (L2 := 800) (S2 := 0) (Q2 := 0)
            (authPhaseB_roRootM5ShadowArmC aiPrfMk false F.K_cap rfl rfl) rfl))))
    (authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) rfl) ?_
  all_goals exact authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) (slotBaseChal_pb (by krfl))

theorem mkRecvH_pqAuthMFOpB (S : Setup) (b : QueryBudget) :
    redOpsB pqAuthMFOpB (prfMkRecv1KeyKindProgH S b) = true := by
  let F := AuthKindFuels.ofBudget S b
  refine redOpsB_of_sites
    (by simp only [prfMkRecv1KeyKindProgH, prfMkRecvKindInitCH, prfMkRecvKindInitC]
        exact compOpsB_shadowInitC (compOpsB_bind (compOpsB_mapComp_tlPrfMk_pqAuthMF (by krfl)) rfl) rfl) ?_
    (by simp only [prfMkRecv1KeyKindProgH, prfMkRecvKindFinishCH, prfMkRecvKindFinishC]
        exact compOpsB_shadowFstC rfl)
  have hS : ∀ opk, SitesBudgetV.compOpsB pqAuthMFOpB (mkRecvArm_sendH S F opk) = true := fun opk => by
    unfold mkRecvArm_sendH slotSyncMetaC
    exact compOpsB_shadowBindC
      (compOpsB_liftM5PrimChal1_tlPrfMk_pqAuthMF rfl (legOk_m5SlotSendClosedHC S F.K_on F.K_ro opk).ops)
      (compOpsB_bind rfl (compOpsB_bind (compOpsB_syncM5ShadowRespC_pqAuthMF F.K_cap rfl rfl) rfl))
  have hR : ∀ opk, SitesBudgetV.compOpsB pqAuthMFOpB (mkRecvArm_recvH S F opk) = true := fun opk => by
    unfold mkRecvArm_recvH slotSyncMetaC
    exact compOpsB_shadowBindC
      (compOpsB_liftM5Comp1_tlPrfMk_pqAuthMF rfl (legOk_m5SlotRecvChalClosedHC S F.K_on F.K_ro opk).ops)
      (compOpsB_bind rfl (compOpsB_bind (compOpsB_syncM5ShadowRespC_pqAuthMF F.K_cap rfl rfl) rfl))
  simp only [prfMkRecv1KeyKindProgH, prfMkRecvKindHandleCH]
  refine compOpsB_iteD rfl rfl ?_
  refine compOpsB_dispatchAuthQ rfl ?_ ?_ ?_ ?_ (hS true) (hS false) (hR true) (hR false)
    (compOpsB_shadowArmC (by unfold slotRoArmC; exact compOpsB_bind (compOpsB_roM5ShadowArmC_pqAuthMF aiPrfMk false F.K_cap rfl rfl) rfl))
    (compOpsB_shadowArmC (by unfold slotRoRootArmC; exact compOpsB_iteD rfl rfl (compOpsB_bind (compOpsB_roRootM5ShadowArmC_pqAuthMF aiPrfMk false F.K_cap rfl rfl) rfl)))
    (compOpsB_shadowArmC rfl) ?_
  all_goals exact compOpsB_shadowArmC (slotBaseChal_ops (by krfl))

private theorem mkRecvH_queriesB (S : Setup) (b : QueryBudget) :
    RedQueriesIn (fun g => m5PrfMkTagB g = true) (prfMkRecv1KeyKindProgH S b) := by
  let F := AuthKindFuels.ofBudget S b
  have hBase : ∀ {arg : Ty pqSig}
      {step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
        Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5} {Γ},
      compQueriesB legSlotAuthPTagB
        (letV (Γ := [.prod authM5StateTy arg]) (.fst (.var .zero)) fun mst =>
         letV (.snd (.var (.succ .zero))) fun x => step mst x) = true →
      CompCompileOn.QueriesIn (fun g => m5PrfMkTagB g = true) (slotBaseArmChalC (Γ := Γ) step) := fun hs => by
    unfold slotBaseArmChalC
    exact ⟨queriesIn_of_compQueriesB_prop m5PrfMkTagB (fun _ h => h) _
      (compQueriesB_liftM5PrimChal1_tlPrfMk (fun g {_} e' h => legSlotPrfMkTagB_tlPrfMk (.inl g) e' h) hs), trivial⟩
  have hS : ∀ opk, CompCompileOn.QueriesIn (fun g => m5PrfMkTagB g = true) (mkRecvArm_sendH S F opk) := fun opk => by
    unfold mkRecvArm_sendH slotSyncMetaC
    exact qin_shadowBindC
      (queriesIn_of_compQueriesB_prop m5PrfMkTagB (fun _ h => h) _
        (compQueriesB_liftM5PrimChal1_tlPrfMk (fun g {_} e' h => legSlotPrfMkTagB_tlPrfMk (.inl g) e' h)
          (by cases opk <;> krfl)))
      ⟨trivial, qin_syncM5ShadowRespC _ _ _, trivial⟩
  have hR : ∀ opk, CompCompileOn.QueriesIn (fun g => m5PrfMkTagB g = true) (mkRecvArm_recvH S F opk) := fun opk => by
    unfold mkRecvArm_recvH slotSyncMetaC
    exact qin_shadowBindC
      (queriesIn_of_compQueriesB_prop m5PrfMkTagB (fun _ h => h) _
        (compQueriesB_liftM5Comp1_tlPrfMk legSlotPrfMkTagB_tlPrfMk (by cases opk <;> krfl)))
      ⟨trivial, qin_syncM5ShadowRespC _ _ _, trivial⟩
  refine ⟨by simp only [prfMkRecv1KeyKindProgH, prfMkRecvKindInitCH, prfMkRecvKindInitC]
             exact qin_shadowInitC ⟨queriesIn_of_compQueriesB_prop m5PrfMkTagB (fun _ h => h) _
               (compQueriesB_mapComp tlPrfMk _ _ legSlotPrfMkTagB_tlPrfMk _ (by krfl)), trivial⟩,
    ?_, qin_shadowFstC trivial⟩
  simp only [prfMkRecv1KeyKindProgH, prfMkRecvKindHandleCH]
  refine ⟨trivial, qin_dispatchAuthQ ?_ ?_ ?_ ?_ (hS true) (hS false) (hR true) (hR false)
    (qin_shadowArmC (by unfold slotRoArmC; exact ⟨qin_roM5ShadowArmC aiPrfMk false F.K_cap _ _, trivial⟩))
    (qin_shadowArmC (by unfold slotRoRootArmC; exact ⟨trivial, qin_roRootM5ShadowArmC aiPrfMk false F.K_cap _ _, trivial⟩))
    (qin_shadowArmC trivial) ?_⟩
  all_goals exact qin_shadowArmC (hBase (by krfl))

theorem mkRecvH_inRange (S : Setup) (b : QueryBudget) :
    RedQueriesIn (PrfMkTagInRange tightWidths) (prfMkRecv1KeyKindProgH S b) :=
  redQueriesIn_mono m5PrfMkTagB_inRange (mkRecvH_queriesB S b)

theorem mkRecvH_max32768 (S : Setup) (b : QueryBudget) :
    RedQueriesIn (PrfMkTagMax 32768) (prfMkRecv1KeyKindProgH S b) :=
  redQueriesIn_mono m5PrfMkTagB_max32768 (mkRecvH_queriesB S b)

end Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfStatsSlot

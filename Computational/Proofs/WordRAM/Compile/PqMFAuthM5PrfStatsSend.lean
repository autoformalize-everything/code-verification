/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendH  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFAuthM5Base  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.LenAIRfl
import Computational.Proofs.WordRAM.Compile.PqQueriesInAuthPrf
import Computational.Proofs.WordRAM.Form1.PqOpsShadowAuth
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps

/-!
# Compile Stats, Op-Filter, & `RedQueriesIn` for Audit-M5 `ckSend` & `mkSend` (`PqMFAuthM5PrfStatsSend`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfStatsSend

export Computational.Proofs.WordRAM.Compile.PqMFAuthM5Base (compQueriesB)

abbrev queriesIn_of_compQueriesB :=
  @Computational.Proofs.WordRAM.Compile.PqMFAuthM5Base.queriesIn_of_compQueriesB_prop

open CompCompileOpsOn (redOpsB)
open CompOpsBLemmas (compOpsB_bind)
open CompileSimOn (RedQueriesIn)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiAuthPrim aiPrfMk mapAuthPrimQuery tlAuthPrim
  tlPrfMk)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (RSM5
  authM5StateTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend (ckSendArm_roQuery
  ckSendArm_roRootQuery ckSendBaseArmC ckSendKindFinishC ckSendKindInitC evalRecvScheduleMkChalKC
  mkSendArm_roQuery mkSendArm_roRootQuery mkSendBaseArmC mkSendKindFinishC mkSendKindInitC
  syncCkSendShadowRespC syncMkSendShadowRespC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendH (ckSendArm_recvH
  ckSendArm_sendH ckSendKindFinishCH ckSendKindHandleCH ckSendKindInitCH ckSendLegRecvHC
  ckSendLegSendHC finishPreparedSendCkHC finishPreparedSendMkChalHC mkSendArm_recvH mkSendArm_sendH
  mkSendKindFinishCH mkSendKindHandleCH mkSendKindInitCH mkSendLegRecvHC mkSendLegSendHC
  prfCkSend1KeyKindProgH prfMkSend1KeyKindProgH)
open Form1.PqOpsShadowAuth (compOpsB_dispatchAuthQ compOpsB_shadowArmC compOpsB_shadowBindC
  compOpsB_shadowFstC compOpsB_shadowInitC)
open Form1.Pqxdh.CanonComp (AuthPTagInRange PrfMkTagInRange tightWidths)
open Form1.Pqxdh.CanonCompInst (PrfMkTagMax)
open Form1.Pqxdh.PqCanonMFOps (redOpsB_of_sites)
open PqAuthMFTable (pqAuthMFOpB)
open PqMFAuthM5Base (ExprOk LegOk authPhaseB_liftM5Comp1_tlAuthPrim authPhaseB_liftM5Comp1_tlPrfMk
  authPhaseB_liftM5PrimChal1_tlPrfMk authPhaseB_mapComp_tlAuthPrim authPhaseB_mapComp_tlPrfMk
  authPhaseB_roM5ShadowArmC authPhaseB_roRootM5ShadowArmC authPhaseB_syncM5ShadowRespC
  authPhaseB_syncRoBothC compNB_liftM5Comp1_tlAuthPrim compNB_liftM5Comp1_tlPrfMk
  compNB_liftM5PrimChal1_tlPrfMk compNB_roM5ShadowArmC compNB_roRootM5ShadowArmC
  compNB_syncM5ShadowRespC compOpsB_liftM5Comp1_tlAuthPrim_pqAuthMF
  compOpsB_liftM5Comp1_tlPrfMk_pqAuthMF compOpsB_liftM5PrimChal1_tlPrfMk_pqAuthMF
  compOpsB_mapComp_tlAuthPrim_pqAuthMF compOpsB_mapComp_tlPrfMk_pqAuthMF
  compOpsB_roM5ShadowArmC_pqAuthMF compOpsB_roRootM5ShadowArmC_pqAuthMF
  compOpsB_syncM5ShadowRespC_pqAuthMF compOpsB_syncRoBothC_pqAuthMF compQueriesB_bind
  compQueriesB_liftM5Comp1_tlAuthPrim compQueriesB_liftM5Comp1_tlPrfMk
  compQueriesB_liftM5PrimChal1_tlPrfMk compQueriesB_mapComp compQueriesB_roM5ShadowArmC
  compQueriesB_roRootM5ShadowArmC compQueriesB_syncM5ShadowRespC
  legAuthPhaseB legOk_evalRecvScheduleG3_7KC legOk_finishAuthM5RecvKC legOk_finishAuthM5SendNoPHC
  legOk_prepareAuthM5RecvHC legOk_prepareAuthM5SendHC legacyLitMFB qin_roM5ShadowArmC
  qin_roRootM5ShadowArmC qin_shadowArmC qin_shadowBindC qin_shadowFstC qin_shadowInitC
  queriesIn_of_compQueriesB_prop redQueriesIn_mono)
open PqMFNodesAuth1 (compNB_dispatchAuthQ compNB_shadowArmC compNB_shadowBindC compNB_shadowFstC
  compNB_shadowInitC compNB_syncRoBothC)
open PqMFNodesKeyInd (compNB compNB_bind compNB_mapComp_tlAuthPrim compNB_mapComp_tlPrfMk
  compNB_mono legMapNB)
open PqMFTightAuth (authPhaseB authPhaseB_bind authPhaseB_dispatchAuthQ authPhaseB_mono
  authPhaseB_shadowArmC authPhaseB_shadowBindC authPhaseB_shadowFstC authPhaseB_shadowInitC)
open PqQueriesInAuthPrf (qin_dispatchAuthQ)
open _root_.ReductionDsl (Comp Ty Var)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.SignalPqxdh.Costed (AuthPTag pqPrfMkIface)
open _root_.SignalPqxdh.LegacyCosted (pqPrimIface pqSig pqxdhOps)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (Ext letV)

local macro "krfl" : tactic => `(tactic| as_aux_lemma => kernel_rfl)
local macro "eok_rfl" : tactic => `(tactic| exact ⟨rfl, rfl, rfl⟩)
local macro "lok_rfl" : tactic => `(tactic| exact ⟨rfl, rfl, rfl⟩)

/-! ## §1. Boolean Tag Filters (`m5AuthPTagB`, `m5PrfMkTagB`) -/

@[expose] def m5AuthPTagB : AuthPTag → Bool
  | .inl .x25519 | .inl .x25519Base | .inl .isCanonical | .inl .pow8 | .inl .sigPkGen
  | .inl .kemKeyGen | .inl .kemEncaps | .inl .kemDecaps => true
  | .inl (.sigSign m) | .inl (.sigVerify m) => decide (m.val ≤ tightWidths.sig.val ∧ m.val ≤ 32768)
  | .inl (.hkdfDerive96 m) => decide (m.val ≤ tightWidths.hkdf.val ∧ m.val ≤ 32768)
  | .inr .rootCreateChain | .inr .chainKdfSeed | .inr .chainKdfNext => true
  | .inr (.spqrInitSend p c) =>
      decide (tightWidths.spqrP.val ≤ p.val ∧ tightWidths.spqrC.val ≤ c.val ∧
        p.val ≤ 32768 ∧ c.val ≤ 32768)
  | .inr (.spqrInitRecv p c) =>
      decide (tightWidths.spqrP.val ≤ p.val ∧ c.val ≤ tightWidths.spqrRecvC.val ∧
        p.val ≤ 32768 ∧ c.val ≤ 32768)
  | .inr (.deriveMsgKeys s) => decide (s.val ≤ tightWidths.dmk.val ∧ s.val ≤ 32768)
  | .inr (.aeadEnc a m c) =>
      decide (a.val ≤ tightWidths.encA.val ∧ m.val ≤ tightWidths.encM.val ∧
        tightWidths.encC.val ≤ c.val ∧ a.val ≤ 32768 ∧ m.val ≤ 32768 ∧ c.val ≤ 32768)
  | .inr (.aeadDec a c m) =>
      decide (a.val ≤ tightWidths.decA.val ∧ c.val ≤ tightWidths.decC.val ∧
        tightWidths.decM.val ≤ m.val ∧ a.val ≤ 32768 ∧ c.val ≤ 32768 ∧ m.val ≤ 32768)

@[expose] def m5PrfMkTagB : pqPrfMkIface.Tag → Bool
  | .inl t => m5AuthPTagB t
  | .inr s => decide (s.val ≤ 32768)

theorem m5AuthPTagB_inRange (t : AuthPTag) (h : m5AuthPTagB t = true) :
    AuthPTagInRange tightWidths t := by
  rcases t with t | t <;> cases t <;> simp only [m5AuthPTagB, AuthPTagInRange, decide_eq_true_eq] at h ⊢
  all_goals first | exact h.1 | exact ⟨h.1, h.2.1⟩ | exact ⟨h.1, h.2.1, h.2.2.1⟩

theorem m5PrfMkTagB_inRange (g : pqPrfMkIface.Tag) (h : m5PrfMkTagB g = true) :
    PrfMkTagInRange tightWidths g := by
  rcases g with t | _; · exact m5AuthPTagB_inRange t h
  · trivial

theorem m5PrfMkTagB_max32768 (g : pqPrfMkIface.Tag) (h : m5PrfMkTagB g = true) :
    PrfMkTagMax 32768 g := by
  rcases g with t | s
  · rcases t with t | t <;> cases t <;>
      simp only [m5PrfMkTagB, m5AuthPTagB, PrfMkTagMax,
        Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst.AuthPTagMax, decide_eq_true_eq] at h ⊢
    all_goals first | exact h.2 | exact ⟨h.2.2.1, h.2.2.2⟩ | exact ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  · simpa only [m5PrfMkTagB, PrfMkTagMax, decide_eq_true_eq] using h

private def legM5AuthPTagB : pqPrimIface.Tag → Bool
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

private def legM5PrfMkTagB : _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface.Tag → Bool
  | .inl t => legM5AuthPTagB t
  | .inr s => decide (s.val ≤ 32768)

private theorem legM5AuthPTagB_tlAuthPrim (g : pqPrimIface.Tag) {Γ'} (e')
    (h : legM5AuthPTagB g = true) :
    compQueriesB m5AuthPTagB (tlAuthPrim.mapQuery (Γ := Γ') g e') = true := by
  cases g <;> simp only [tlAuthPrim, mapAuthPrimQuery, compQueriesB, m5AuthPTagB,
    legM5AuthPTagB] at h ⊢ <;> exact h

private theorem legM5PrfMkTagB_tlPrfMk (g : _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface.Tag)
    {Γ'} (e') (h : legM5PrfMkTagB g = true) :
    compQueriesB m5PrfMkTagB (tlPrfMk.mapQuery (Γ := Γ') g e') = true := by
  rcases g with g | s
  · cases g <;> simp only [tlPrfMk, mapAuthPrimQuery, compQueriesB, m5PrfMkTagB, m5AuthPTagB,
      legM5PrfMkTagB, legM5AuthPTagB] at h ⊢ <;> exact h
  · exact h

private theorem qin_syncRoBothC {ι : Type} {T : OracleSpec ι}
    {I : _root_.ReductionDsl.Iface _root_.ReductionDsl.pqAtomicSig T}
    {U : I.Tag → Prop} (cap : Nat) {Γ}
    (roE : _root_.ReductionDsl.Expr _root_.ReductionDsl.pqAtomicOps Γ _)
    (rootE : _root_.ReductionDsl.Expr _root_.ReductionDsl.pqAtomicOps Γ _)
    (bothE : _root_.ReductionDsl.Expr _root_.ReductionDsl.pqAtomicOps Γ _) :
    CompCompileOn.QueriesIn U
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.syncRoBothC (I := I) cap roE rootE bothE) := by
  simp [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.syncRoBothC,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.syncRoHeadB192C,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.syncRoHeadPair32C,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlSearchB192C,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlSearchPair32C,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlInsertAtPathC,
    CompCompileOn.QueriesIn]

/-! ### Legacy `LegOk` Bounds for `ckSend` & `mkSend` Send/Recv Arms -/

private theorem legOk_ckSendLegSendHC (S : Setup) (K_on K_ro : Nat) (opk : Bool) :
    LegOk 12000 260000 30 70 (ckSendLegSendHC S K_on K_ro opk) := by
  unfold ckSendLegSendHC finishPreparedSendCkHC
  exact (LegOk.letV (by eok_rfl : ExprOk 10 100 _) <| LegOk.letV (by eok_rfl : ExprOk 10 100 _) <|
    LegOk.letV (by eok_rfl : ExprOk 10 100 _) <| LegOk.letV (by eok_rfl : ExprOk 20 200 _) <|
    LegOk.letV (by eok_rfl : ExprOk 20 200 _) <| LegOk.letV (by eok_rfl : ExprOk 20 200 _) <|
    LegOk.letV (by eok_rfl : ExprOk 20 200 _) <| LegOk.letV (by eok_rfl : ExprOk 20 200 _) <|
    LegOk.letV (by eok_rfl : ExprOk 10 100 _) <| LegOk.letV (by eok_rfl : ExprOk 30 300 _) <|
    LegOk.letV (by eok_rfl : ExprOk 10 100 _) <|
    LegOk.ite (by cases opk <;> eok_rfl : ExprOk 30 400 _) (by lok_rfl : LegOk 30 300 0 0 _) <|
    LegOk.bind (legOk_prepareAuthM5SendHC true S K_on K_ro opk (by eok_rfl : ExprOk 5 10 _) _ _) <|
    LegOk.caseOpt (ExprOk.var _) (by lok_rfl : LegOk 30 300 0 0 _) <|
    LegOk.bind (⟨by krfl, by krfl, by krfl⟩ : LegOk 300 10000 6 6 _) <|
    LegOk.bind
      (LegOk.bind (LegOk.query _ (by eok_rfl : ExprOk 40 400 _)) <|
       LegOk.caseOpt (ExprOk.var _) (⟨by krfl, by krfl, by krfl⟩ : LegOk 400 7000 0 0 _) <|
       LegOk.letV (by eok_rfl : ExprOk 10 100 _) <| LegOk.letV (by eok_rfl : ExprOk 10 100 _) <|
       LegOk.bind (LegOk.query _ (by eok_rfl : ExprOk 30 300 _)) <|
       LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 200 4000 _) <|
       LegOk.bind (LegOk.query _ (by eok_rfl : ExprOk 40 400 _)) <|
       legOk_finishAuthM5SendNoPHC (by eok_rfl : ExprOk 100 1500 _))
      (by lok_rfl : LegOk 40 500 0 0 _)).le

private theorem legOk_ckSendLegRecvHC (S : Setup) (K_on K_ro : Nat) (opk : Bool) :
    LegOk 15000 300000 10 85 (ckSendLegRecvHC S K_on K_ro opk) := by
  unfold ckSendLegRecvHC
  exact (LegOk.letV (by eok_rfl : ExprOk 10 100 _) <| LegOk.letV (by eok_rfl : ExprOk 10 100 _) <|
    LegOk.letV (by eok_rfl : ExprOk 10 100 _) <|
    LegOk.bind (legOk_prepareAuthM5RecvHC true S K_on opk _ _ _) <|
    LegOk.caseOpt (ExprOk.var _) (by lok_rfl : LegOk 30 300 0 0 _) <|
    LegOk.letV (by eok_rfl : ExprOk 40 500 _) <|
    LegOk.bind (legOk_evalRecvScheduleG3_7KC K_on K_ro _ _) <|
    LegOk.letV (by eok_rfl : ExprOk 30 300 _) <|
    LegOk.bind (legOk_finishAuthM5RecvKC true S K_on _ (ExprOk.var _)) <|
    (by lok_rfl : LegOk 20 200 0 0 _)).le

private theorem legOk_mkSendLegSendHC (S : Setup) (K_on K_ro : Nat) (opk : Bool) :
    LegOk 12000 260000 30 70 (mkSendLegSendHC S K_on K_ro opk) := by
  unfold mkSendLegSendHC finishPreparedSendMkChalHC
  exact (LegOk.letV (by eok_rfl : ExprOk 10 100 _) <| LegOk.letV (by eok_rfl : ExprOk 10 100 _) <|
    LegOk.letV (by eok_rfl : ExprOk 10 100 _) <| LegOk.letV (by eok_rfl : ExprOk 20 200 _) <|
    LegOk.letV (by eok_rfl : ExprOk 20 200 _) <| LegOk.letV (by eok_rfl : ExprOk 20 200 _) <|
    LegOk.letV (by eok_rfl : ExprOk 20 200 _) <| LegOk.letV (by eok_rfl : ExprOk 20 200 _) <|
    LegOk.letV (by eok_rfl : ExprOk 10 100 _) <| LegOk.letV (by eok_rfl : ExprOk 30 300 _) <|
    LegOk.letV (by eok_rfl : ExprOk 10 100 _) <|
    LegOk.ite (by cases opk <;> eok_rfl : ExprOk 30 400 _) (by lok_rfl : LegOk 30 300 0 0 _) <|
    LegOk.bind (LegOk.liftPrimComp (legOk_prepareAuthM5SendHC true S K_on K_ro opk
        (by eok_rfl : ExprOk 5 10 _) _ _)) <|
    LegOk.caseOpt (ExprOk.var _) (by lok_rfl : LegOk 30 300 0 0 _) <|
    LegOk.letV (by eok_rfl : ExprOk 20 200 _) <| LegOk.letV (by eok_rfl : ExprOk 20 200 _) <|
    LegOk.bind (LegOk.liftPrimComp (⟨by krfl, by krfl, by krfl⟩ : LegOk 200 5000 4 4 _)) <|
    LegOk.letV (by eok_rfl : ExprOk 10 100 _) <| LegOk.letV (by eok_rfl : ExprOk 10 100 _) <|
    LegOk.letV (by eok_rfl : ExprOk 20 200 _) <| LegOk.letV (by eok_rfl : ExprOk 20 200 _) <|
    LegOk.letV (by eok_rfl : ExprOk 20 200 _) <| LegOk.letV (by eok_rfl : ExprOk 20 200 _) <|
    LegOk.letV (by eok_rfl : ExprOk 20 200 _) <| LegOk.letV (by eok_rfl : ExprOk 10 100 _) <|
    LegOk.bind (LegOk.liftPrimComp (LegOk.query _ (by eok_rfl : ExprOk 40 400 _))) <|
    LegOk.caseOpt (ExprOk.var _) (⟨by krfl, by krfl, by krfl⟩ : LegOk 450 8000 0 0 _) <|
    LegOk.letV (by eok_rfl : ExprOk 10 100 _) <| LegOk.letV (by eok_rfl : ExprOk 10 100 _) <|
    LegOk.letV (by eok_rfl : ExprOk 20 200 _) <|
    LegOk.bind (⟨by krfl, by krfl, by krfl⟩ : LegOk 300 10000 6 6 _) <|
    LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 200 4000 _) <|
    LegOk.bind (LegOk.liftPrimComp (LegOk.query _ (by eok_rfl : ExprOk 40 400 _))) <|
    LegOk.bind (LegOk.liftPrimComp (legOk_finishAuthM5SendNoPHC (by eok_rfl : ExprOk 100 1500 _))) <|
    LegOk.letV (by eok_rfl : ExprOk 40 500 _) <|
    (by lok_rfl : LegOk 40 500 0 0 _)).le

private theorem legOk_mkSendLegRecvHC (S : Setup) (K_on K_ro : Nat) (opk : Bool) :
    LegOk 20000 420000 35 120 (mkSendLegRecvHC S K_on K_ro opk) := by
  unfold mkSendLegRecvHC evalRecvScheduleMkChalKC
  exact (LegOk.letV (by eok_rfl : ExprOk 10 100 _) <| LegOk.letV (by eok_rfl : ExprOk 10 100 _) <|
    LegOk.letV (by eok_rfl : ExprOk 10 100 _) <| LegOk.letV (by eok_rfl : ExprOk 20 200 _) <|
    LegOk.letV (by eok_rfl : ExprOk 20 200 _) <| LegOk.letV (by eok_rfl : ExprOk 20 200 _) <|
    LegOk.letV (by eok_rfl : ExprOk 20 200 _) <| LegOk.letV (by eok_rfl : ExprOk 20 200 _) <|
    LegOk.bind (LegOk.liftPrimComp (legOk_prepareAuthM5RecvHC true S K_on opk _ _ _)) <|
    LegOk.caseOpt (ExprOk.var _) (by lok_rfl : LegOk 30 300 0 0 _) <|
    LegOk.bind
      (LegOk.letV (by eok_rfl : ExprOk 40 500 _) <|
       LegOk.caseOpt (by eok_rfl : ExprOk 30 300 _)
         (LegOk.liftPrimComp (legOk_evalRecvScheduleG3_7KC K_on K_ro _ _))
         (LegOk.ite (by eok_rfl : ExprOk 30 300 _)
           (⟨by krfl, by krfl, by krfl⟩ : LegOk 1200 24000 10 10 _)
           (LegOk.liftPrimComp (legOk_evalRecvScheduleG3_7KC K_on K_ro _ _)))) <|
    LegOk.letV (by eok_rfl : ExprOk 30 300 _) <|
    LegOk.bind (LegOk.liftPrimComp (legOk_finishAuthM5RecvKC true S K_on _ (ExprOk.var _))) <|
    (by lok_rfl : LegOk 40 500 0 0 _)).le

/-! ### Shared Atomic Sync & Base-Arm Helpers -/

private theorem ckSendBaseArm_nb (S : Setup) {arg : Ty pqSig}
    {step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5}
    (hs : legMapNB 5800
      (letV (Γ := [.prod authM5StateTy arg]) (.fst (.var .zero)) fun mst =>
       letV (.snd (.var (.succ .zero))) fun x => step mst x) = true) :
    compNB 5980 (ckSendBaseArmC S step) = true := by
  unfold ckSendBaseArmC
  exact compNB_mono (K := (5800 + 30 + 5) + 80 + 1) (by decide)
    (compNB_bind (compNB_liftM5Comp1_tlAuthPrim (K := 5800) (Ke := 30) rfl hs) (by krfl))

private theorem ckSendBaseArm_pb (S : Setup) {arg : Ty pqSig}
    {step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5}
    (hs : legAuthPhaseB 48000 15 10
      (letV (Γ := [.prod authM5StateTy arg]) (.fst (.var .zero)) fun mst =>
       letV (.snd (.var (.succ .zero))) fun x => step mst x) = true) :
    authPhaseB 49880 15 10 (ckSendBaseArmC S step) = true := by
  unfold ckSendBaseArmC
  exact authPhaseB_mono (L := (48000 + 300 + 10) + 1000 + 6) (S := 15 + 0) (Q := 10 + 0)
    (by decide) (by decide) (by decide)
    (authPhaseB_bind (L1 := 48000 + 300 + 10) (S1 := 15) (Q1 := 10) (L2 := 1000) (S2 := 0) (Q2 := 0)
      (authPhaseB_liftM5Comp1_tlAuthPrim (L := 48000) (S := 15) (Q := 10) (Le := 300) rfl hs) (by krfl))

private theorem ckSendBaseArm_ops (S : Setup) {arg : Ty pqSig}
    {step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5}
    (hs : SitesBudgetV.compOpsB legacyLitMFB
      (letV (Γ := [.prod authM5StateTy arg]) (.fst (.var .zero)) fun mst =>
       letV (.snd (.var (.succ .zero))) fun x => step mst x) = true) :
    SitesBudgetV.compOpsB pqAuthMFOpB (ckSendBaseArmC S step) = true := by
  unfold ckSendBaseArmC; exact compOpsB_bind (compOpsB_liftM5Comp1_tlAuthPrim_pqAuthMF rfl hs) rfl

private theorem mkSendBaseArm_nb (S : Setup) {arg : Ty pqSig}
    {step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5}
    (hs : legMapNB 5800
      (letV (Γ := [.prod authM5StateTy arg]) (.fst (.var .zero)) fun mst =>
       letV (.snd (.var (.succ .zero))) fun x => step mst x) = true) :
    compNB 5980 (mkSendBaseArmC S step) = true := by
  unfold mkSendBaseArmC
  exact compNB_mono (K := (5800 + 30 + 5) + 80 + 1) (by decide)
    (compNB_bind (compNB_liftM5PrimChal1_tlPrfMk (K := 5800) (Ke := 30) rfl hs) (by krfl))

private theorem mkSendBaseArm_pb (S : Setup) {arg : Ty pqSig}
    {step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5}
    (hs : legAuthPhaseB 48000 15 10
      (letV (Γ := [.prod authM5StateTy arg]) (.fst (.var .zero)) fun mst =>
       letV (.snd (.var (.succ .zero))) fun x => step mst x) = true) :
    authPhaseB 49880 15 10 (mkSendBaseArmC S step) = true := by
  unfold mkSendBaseArmC
  exact authPhaseB_mono (L := (48000 + 300 + 10) + 1000 + 6) (S := 15 + 0) (Q := 10 + 0)
    (by decide) (by decide) (by decide)
    (authPhaseB_bind (L1 := 48000 + 300 + 10) (S1 := 15) (Q1 := 10) (L2 := 1000) (S2 := 0) (Q2 := 0)
      (authPhaseB_liftM5PrimChal1_tlPrfMk (L := 48000) (S := 15) (Q := 10) (Le := 300) rfl hs) (by krfl))

private theorem mkSendBaseArm_ops (S : Setup) {arg : Ty pqSig}
    {step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5}
    (hs : SitesBudgetV.compOpsB legacyLitMFB
      (letV (Γ := [.prod authM5StateTy arg]) (.fst (.var .zero)) fun mst =>
       letV (.snd (.var (.succ .zero))) fun x => step mst x) = true) :
    SitesBudgetV.compOpsB pqAuthMFOpB (mkSendBaseArmC S step) = true := by
  unfold mkSendBaseArmC; exact compOpsB_bind (compOpsB_liftM5PrimChal1_tlPrfMk_pqAuthMF rfl hs) rfl

/-! ## §2. `prfCkSend1KeyKindProgH` & `prfMkSend1KeyKindProgH` -/

theorem ckSendH_init_nb (S : Setup) (b : QueryBudget) :
    compNB (1000 + 10 + 10) (prfCkSend1KeyKindProgH S b).init = true := by
  simp only [prfCkSend1KeyKindProgH, ckSendKindInitCH, ckSendKindInitC]
  exact compNB_shadowInitC (compNB_mono (K := 700 + 280 + 1) (by decide)
    (compNB_bind (compNB_mapComp_tlAuthPrim (K := 700) (by krfl)) rfl)) rfl

theorem ckSendH_finish_nb (S : Setup) (b : QueryBudget) :
    compNB (1500 + 10) (prfCkSend1KeyKindProgH S b).finish = true := by
  simp only [prfCkSend1KeyKindProgH, ckSendKindFinishCH, ckSendKindFinishC]
  exact compNB_shadowFstC (compNB_mono (K := 1450 + 30 + 5) (by decide)
    (compNB_liftM5Comp1_tlAuthPrim (K := 1450) (Ke := 30) rfl (by krfl)))

theorem ckSendH_handle_nb (S : Setup) (b : QueryBudget) :
    compNB (8 * 6000 + 4 * 45000 + 35) (prfCkSend1KeyKindProgH S b).handle = true := by
  let F := AuthKindFuels.ofBudget S b
  have hS : ∀ opk, compNB 45000 (ckSendArm_sendH S F opk) = true := fun opk => by
    unfold ckSendArm_sendH syncCkSendShadowRespC
    exact compNB_shadowBindC (K1 := 40970) (K2 := 4000)
      (compNB_mono (K := 12000 + 30 + 5) (by decide)
        (compNB_liftM5Comp1_tlAuthPrim (K := 12000) (Ke := 30) rfl
          (legOk_ckSendLegSendHC S F.K_on F.K_ro opk).nb))
      (compNB_mono (K := 30 + (3600 + 40 + 1) + 1) (by decide)
        (compNB_bind rfl (compNB_bind (compNB_syncRoBothC F.K_cap rfl rfl rfl) rfl)))
  have hR : ∀ opk, compNB 45000 (ckSendArm_recvH S F opk) = true := fun opk => by
    unfold ckSendArm_recvH
    exact compNB_shadowBindC (K1 := 40970) (K2 := 4000)
      (compNB_mono (K := 15000 + 30 + 5) (by decide)
        (compNB_liftM5Comp1_tlAuthPrim (K := 15000) (Ke := 30) rfl
          (legOk_ckSendLegRecvHC S F.K_on F.K_ro opk).nb))
      (compNB_mono (K := 3800 + 60 + 1) (by decide)
        (compNB_bind (compNB_syncM5ShadowRespC F.K_cap rfl rfl) rfl))
  simp only [prfCkSend1KeyKindProgH, ckSendKindHandleCH]
  refine compNB_dispatchAuthQ 6000 45000 rfl ?_ ?_ ?_ ?_ (hS true) (hS false) (hR true) (hR false)
    (compNB_shadowArmC (K := 5980) (by
      unfold ckSendArm_roQuery; exact compNB_mono (K := 2500 + 60 + 1) (by decide)
        (compNB_bind (compNB_roM5ShadowArmC aiAuthPrim true F.K_cap rfl rfl) (by krfl))))
    (compNB_shadowArmC (K := 5980) (by
      unfold ckSendArm_roRootQuery; exact compNB_mono (K := 2500 + 60 + 1) (by decide)
        (compNB_bind (compNB_roRootM5ShadowArmC aiAuthPrim true F.K_cap rfl rfl) (by krfl))))
    (compNB_shadowArmC (K := 5980) rfl) ?_
  all_goals exact compNB_shadowArmC (K := 5980) (ckSendBaseArm_nb S (by krfl))

theorem ckSendH_init_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (20000 + 200 + 80) 20 20 (prfCkSend1KeyKindProgH S b).init = true := by
  simp only [prfCkSend1KeyKindProgH, ckSendKindInitCH, ckSendKindInitC]
  exact authPhaseB_shadowInitC (authPhaseB_mono (L := 14000 + 5000 + 6) (S := 20 + 0) (Q := 20 + 0)
    (by decide) (by decide) (by decide)
    (authPhaseB_bind (L1 := 14000) (S1 := 20) (Q1 := 20) (L2 := 5000) (S2 := 0) (Q2 := 0)
      (authPhaseB_mapComp_tlAuthPrim (L := 14000) (S := 20) (Q := 20) (by krfl)) (by krfl))) rfl

theorem ckSendH_finish_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (30000 + 25) 10 15 (prfCkSend1KeyKindProgH S b).finish = true := by
  simp only [prfCkSend1KeyKindProgH, ckSendKindFinishCH, ckSendKindFinishC]
  exact authPhaseB_shadowFstC (authPhaseB_mono (L := 29000 + 300 + 10) (S := 10) (Q := 15)
    (by decide) (by decide) (by decide)
    (authPhaseB_liftM5Comp1_tlAuthPrim (L := 29000) (S := 10) (Q := 15) (Le := 300) rfl (by krfl)))

theorem ckSendH_handle_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (8 * 50000 + 2 * 550000 + 2 * 700000 + 550)
      (8 * 15 + 2 * 50 + 2 * 80) (8 * 10 + 2 * 180 + 2 * 260)
      (prfCkSend1KeyKindProgH S b).handle = true := by
  let F := AuthKindFuels.ofBudget S b
  have hS : ∀ opk, authPhaseB 550000 50 180 (ckSendArm_sendH S F opk) = true := fun opk => by
    unfold ckSendArm_sendH syncCkSendShadowRespC
    exact authPhaseB_shadowBindC (L1 := 509840) (S1 := 45) (Q1 := 175) (L2 := 40000) (S2 := 5) (Q2 := 5)
      (authPhaseB_mono (L := 260000 + 300 + 10) (S := 30) (Q := 70) (by decide) (by decide) (by decide)
        (authPhaseB_liftM5Comp1_tlAuthPrim (L := 260000) (S := 30) (Q := 70) (Le := 300) rfl
          (legOk_ckSendLegSendHC S F.K_on F.K_ro opk).pb))
      (authPhaseB_mono (L := 300 + (36000 + 400 + 6) + 6) (S := 0 + (0 + 0)) (Q := 0 + (0 + 0))
        (by decide) (by decide) (by decide)
        (authPhaseB_bind (L1 := 300) (S1 := 0) (Q1 := 0) (L2 := 36000 + 400 + 6) (S2 := 0) (Q2 := 0) rfl
          (authPhaseB_bind (L1 := 36000) (S1 := 0) (Q1 := 0) (L2 := 400) (S2 := 0) (Q2 := 0)
            (authPhaseB_syncRoBothC F.K_cap rfl rfl rfl) rfl)))
  have hR : ∀ opk, authPhaseB 700000 80 260 (ckSendArm_recvH S F opk) = true := fun opk => by
    unfold ckSendArm_recvH
    exact authPhaseB_shadowBindC (L1 := 659840) (S1 := 75) (Q1 := 255) (L2 := 40000) (S2 := 5) (Q2 := 5)
      (authPhaseB_mono (L := 300000 + 300 + 10) (S := 10) (Q := 85) (by decide) (by decide) (by decide)
        (authPhaseB_liftM5Comp1_tlAuthPrim (L := 300000) (S := 10) (Q := 85) (Le := 300) rfl
          (legOk_ckSendLegRecvHC S F.K_on F.K_ro opk).pb))
      (authPhaseB_mono (L := 37000 + 800 + 6) (S := 0 + 0) (Q := 0 + 0) (by decide) (by decide) (by decide)
        (authPhaseB_bind (L1 := 37000) (S1 := 0) (Q1 := 0) (L2 := 800) (S2 := 0) (Q2 := 0)
          (authPhaseB_syncM5ShadowRespC F.K_cap rfl rfl) rfl))
  simp only [prfCkSend1KeyKindProgH, ckSendKindHandleCH]
  refine authPhaseB_dispatchAuthQ 50000 15 10 550000 50 180 700000 80 260 rfl ?_ ?_ ?_ ?_
    (hS true) (hS false) (hR true) (hR false)
    (authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) (by
      unfold ckSendArm_roQuery
      exact authPhaseB_mono (L := 26000 + 800 + 6) (S := 3 + 0) (Q := 0 + 0) (by decide) (by decide) (by decide)
        (authPhaseB_bind (L1 := 26000) (S1 := 3) (Q1 := 0) (L2 := 800) (S2 := 0) (Q2 := 0)
          (authPhaseB_roM5ShadowArmC aiAuthPrim true F.K_cap rfl rfl) rfl)))
    (authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) (by
      unfold ckSendArm_roRootQuery
      exact authPhaseB_mono (L := 26000 + 800 + 6) (S := 3 + 0) (Q := 0 + 0) (by decide) (by decide) (by decide)
        (authPhaseB_bind (L1 := 26000) (S1 := 3) (Q1 := 0) (L2 := 800) (S2 := 0) (Q2 := 0)
          (authPhaseB_roRootM5ShadowArmC aiAuthPrim true F.K_cap rfl rfl) rfl)))
    (authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) rfl) ?_
  all_goals exact authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) (ckSendBaseArm_pb S (by krfl))

theorem ckSendH_pqAuthMFOpB (S : Setup) (b : QueryBudget) :
    redOpsB pqAuthMFOpB (prfCkSend1KeyKindProgH S b) = true := by
  let F := AuthKindFuels.ofBudget S b
  refine redOpsB_of_sites
    (by simp only [prfCkSend1KeyKindProgH, ckSendKindInitCH, ckSendKindInitC]
        exact compOpsB_shadowInitC (compOpsB_bind (compOpsB_mapComp_tlAuthPrim_pqAuthMF (by krfl)) rfl) rfl) ?_
    (by simp only [prfCkSend1KeyKindProgH, ckSendKindFinishCH, ckSendKindFinishC]
        exact compOpsB_shadowFstC (compOpsB_liftM5Comp1_tlAuthPrim_pqAuthMF rfl (by krfl)))
  have hS : ∀ opk, SitesBudgetV.compOpsB pqAuthMFOpB (ckSendArm_sendH S F opk) = true := fun opk => by
    unfold ckSendArm_sendH syncCkSendShadowRespC
    exact compOpsB_shadowBindC
      (compOpsB_liftM5Comp1_tlAuthPrim_pqAuthMF rfl (legOk_ckSendLegSendHC S F.K_on F.K_ro opk).ops)
      (compOpsB_bind rfl (compOpsB_bind (compOpsB_syncRoBothC_pqAuthMF F.K_cap rfl rfl rfl) rfl))
  have hR : ∀ opk, SitesBudgetV.compOpsB pqAuthMFOpB (ckSendArm_recvH S F opk) = true := fun opk => by
    unfold ckSendArm_recvH
    exact compOpsB_shadowBindC
      (compOpsB_liftM5Comp1_tlAuthPrim_pqAuthMF rfl (legOk_ckSendLegRecvHC S F.K_on F.K_ro opk).ops)
      (compOpsB_bind (compOpsB_syncM5ShadowRespC_pqAuthMF F.K_cap rfl rfl) rfl)
  simp only [prfCkSend1KeyKindProgH, ckSendKindHandleCH]
  refine compOpsB_dispatchAuthQ rfl ?_ ?_ ?_ ?_ (hS true) (hS false) (hR true) (hR false)
    (compOpsB_shadowArmC (by unfold ckSendArm_roQuery; exact compOpsB_bind (compOpsB_roM5ShadowArmC_pqAuthMF aiAuthPrim true F.K_cap rfl rfl) rfl))
    (compOpsB_shadowArmC (by unfold ckSendArm_roRootQuery; exact compOpsB_bind (compOpsB_roRootM5ShadowArmC_pqAuthMF aiAuthPrim true F.K_cap rfl rfl) rfl))
    (compOpsB_shadowArmC rfl) ?_
  all_goals exact compOpsB_shadowArmC (ckSendBaseArm_ops S (by krfl))

theorem ckSendH_inRange (S : Setup) (b : QueryBudget) :
    RedQueriesIn (AuthPTagInRange tightWidths) (prfCkSend1KeyKindProgH S b) := by
  let F := AuthKindFuels.ofBudget S b
  have hBase : ∀ {arg : Ty pqSig}
      {step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
        Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5},
      compQueriesB legM5AuthPTagB
        (letV (Γ := [.prod authM5StateTy arg]) (.fst (.var .zero)) fun mst =>
         letV (.snd (.var (.succ .zero))) fun x => step mst x) = true →
      CompCompileOn.QueriesIn (AuthPTagInRange tightWidths) (ckSendBaseArmC S step) := fun hs => by
    unfold ckSendBaseArmC
    exact ⟨queriesIn_of_compQueriesB_prop m5AuthPTagB m5AuthPTagB_inRange _
      (compQueriesB_liftM5Comp1_tlAuthPrim legM5AuthPTagB_tlAuthPrim hs), trivial⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [prfCkSend1KeyKindProgH, ckSendKindInitCH, ckSendKindInitC]
    exact qin_shadowInitC (queriesIn_of_compQueriesB_prop m5AuthPTagB m5AuthPTagB_inRange _
      (compQueriesB_bind (compQueriesB_mapComp tlAuthPrim _ _ legM5AuthPTagB_tlAuthPrim _ (by krfl)) rfl))
  · have hS : ∀ opk, CompCompileOn.QueriesIn (AuthPTagInRange tightWidths) (ckSendArm_sendH S F opk) := fun opk => by
      unfold ckSendArm_sendH
      exact qin_shadowBindC
        (queriesIn_of_compQueriesB_prop m5AuthPTagB m5AuthPTagB_inRange _
          (compQueriesB_liftM5Comp1_tlAuthPrim legM5AuthPTagB_tlAuthPrim (by cases opk <;> krfl)))
        (by unfold syncCkSendShadowRespC; exact ⟨trivial, qin_syncRoBothC _ _ _ _, trivial⟩)
    have hR : ∀ opk, CompCompileOn.QueriesIn (AuthPTagInRange tightWidths) (ckSendArm_recvH S F opk) := fun opk => by
      unfold ckSendArm_recvH
      exact qin_shadowBindC
        (queriesIn_of_compQueriesB_prop m5AuthPTagB m5AuthPTagB_inRange _
          (compQueriesB_liftM5Comp1_tlAuthPrim legM5AuthPTagB_tlAuthPrim (by cases opk <;> krfl)))
        (queriesIn_of_compQueriesB_prop m5AuthPTagB m5AuthPTagB_inRange _
          (compQueriesB_bind (compQueriesB_syncM5ShadowRespC _ _ _) rfl))
    simp only [prfCkSend1KeyKindProgH, ckSendKindHandleCH]
    refine qin_dispatchAuthQ ?_ ?_ ?_ ?_ (hS true) (hS false) (hR true) (hR false)
      (qin_shadowArmC (by unfold ckSendArm_roQuery; exact ⟨qin_roM5ShadowArmC aiAuthPrim true F.K_cap _ _, trivial⟩))
      (qin_shadowArmC (by unfold ckSendArm_roRootQuery; exact ⟨qin_roRootM5ShadowArmC aiAuthPrim true F.K_cap _ _, trivial⟩))
      (qin_shadowArmC trivial) ?_
    all_goals exact qin_shadowArmC (hBase (by krfl))
  · simp only [prfCkSend1KeyKindProgH, ckSendKindFinishCH, ckSendKindFinishC]
    exact qin_shadowFstC (queriesIn_of_compQueriesB_prop m5AuthPTagB m5AuthPTagB_inRange _
      (compQueriesB_liftM5Comp1_tlAuthPrim legM5AuthPTagB_tlAuthPrim (by krfl)))

theorem mkSendH_init_nb (S : Setup) (b : QueryBudget) :
    compNB (1000 + 10 + 10) (prfMkSend1KeyKindProgH S b).init = true := by
  simp only [prfMkSend1KeyKindProgH, mkSendKindInitCH, mkSendKindInitC]
  exact compNB_shadowInitC (compNB_mono (K := 700 + 280 + 1) (by decide)
    (compNB_bind (compNB_mapComp_tlPrfMk (K := 700) (by krfl)) rfl)) rfl

theorem mkSendH_finish_nb (S : Setup) (b : QueryBudget) :
    compNB (1500 + 10) (prfMkSend1KeyKindProgH S b).finish = true := by
  simp only [prfMkSend1KeyKindProgH, mkSendKindFinishCH, mkSendKindFinishC]
  exact compNB_shadowFstC (compNB_mono (K := 1450 + 30 + 5) (by decide)
    (compNB_liftM5PrimChal1_tlPrfMk (K := 1450) (Ke := 30) rfl (by krfl)))

theorem mkSendH_handle_nb (S : Setup) (b : QueryBudget) :
    compNB (8 * 6000 + 4 * 50000 + 35) (prfMkSend1KeyKindProgH S b).handle = true := by
  let F := AuthKindFuels.ofBudget S b
  have hS : ∀ opk, compNB 50000 (mkSendArm_sendH S F opk) = true := fun opk => by
    unfold mkSendArm_sendH syncMkSendShadowRespC
    exact compNB_shadowBindC (K1 := 45970) (K2 := 4000)
      (compNB_mono (K := 12000 + 30 + 5) (by decide)
        (compNB_liftM5Comp1_tlPrfMk (K := 12000) (Ke := 30) rfl
          (legOk_mkSendLegSendHC S F.K_on F.K_ro opk).nb))
      (compNB_mono (K := 30 + (3600 + 40 + 1) + 1) (by decide)
        (compNB_bind rfl (compNB_bind (compNB_syncRoBothC F.K_cap rfl rfl rfl) rfl)))
  have hR : ∀ opk, compNB 50000 (mkSendArm_recvH S F opk) = true := fun opk => by
    unfold mkSendArm_recvH syncMkSendShadowRespC
    exact compNB_shadowBindC (K1 := 45970) (K2 := 4000)
      (compNB_mono (K := 20000 + 30 + 5) (by decide)
        (compNB_liftM5Comp1_tlPrfMk (K := 20000) (Ke := 30) rfl
          (legOk_mkSendLegRecvHC S F.K_on F.K_ro opk).nb))
      (compNB_mono (K := 30 + (3600 + 40 + 1) + 1) (by decide)
        (compNB_bind rfl (compNB_bind (compNB_syncRoBothC F.K_cap rfl rfl rfl) rfl)))
  simp only [prfMkSend1KeyKindProgH, mkSendKindHandleCH]
  refine compNB_dispatchAuthQ 6000 50000 rfl ?_ ?_ ?_ ?_ (hS true) (hS false) (hR true) (hR false)
    (compNB_shadowArmC (K := 5980) (by
      unfold mkSendArm_roQuery; exact compNB_mono (K := 2500 + 60 + 1) (by decide)
        (compNB_bind (compNB_roM5ShadowArmC aiPrfMk true F.K_cap rfl rfl) (by krfl))))
    (compNB_shadowArmC (K := 5980) (by
      unfold mkSendArm_roRootQuery; exact compNB_mono (K := 2500 + 60 + 1) (by decide)
        (compNB_bind (compNB_roRootM5ShadowArmC aiPrfMk true F.K_cap rfl rfl) (by krfl))))
    (compNB_shadowArmC (K := 5980) rfl) ?_
  all_goals exact compNB_shadowArmC (K := 5980) (mkSendBaseArm_nb S (by krfl))

theorem mkSendH_init_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (20000 + 200 + 80) 20 20 (prfMkSend1KeyKindProgH S b).init = true := by
  simp only [prfMkSend1KeyKindProgH, mkSendKindInitCH, mkSendKindInitC]
  exact authPhaseB_shadowInitC (authPhaseB_mono (L := 14000 + 5000 + 6) (S := 20 + 0) (Q := 20 + 0)
    (by decide) (by decide) (by decide)
    (authPhaseB_bind (L1 := 14000) (S1 := 20) (Q1 := 20) (L2 := 5000) (S2 := 0) (Q2 := 0)
      (authPhaseB_mapComp_tlPrfMk (L := 14000) (S := 20) (Q := 20) (by krfl)) (by krfl))) rfl

theorem mkSendH_finish_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (30000 + 25) 10 15 (prfMkSend1KeyKindProgH S b).finish = true := by
  simp only [prfMkSend1KeyKindProgH, mkSendKindFinishCH, mkSendKindFinishC]
  exact authPhaseB_shadowFstC (authPhaseB_mono (L := 29000 + 300 + 10) (S := 10) (Q := 15)
    (by decide) (by decide) (by decide)
    (authPhaseB_liftM5PrimChal1_tlPrfMk (L := 29000) (S := 10) (Q := 15) (Le := 300) rfl (by krfl)))

theorem mkSendH_handle_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (8 * 50000 + 2 * 550000 + 2 * 850000 + 550)
      (8 * 15 + 2 * 50 + 2 * 80) (8 * 10 + 2 * 180 + 2 * 300)
      (prfMkSend1KeyKindProgH S b).handle = true := by
  let F := AuthKindFuels.ofBudget S b
  have hS : ∀ opk, authPhaseB 550000 50 180 (mkSendArm_sendH S F opk) = true := fun opk => by
    unfold mkSendArm_sendH syncMkSendShadowRespC
    exact authPhaseB_shadowBindC (L1 := 509840) (S1 := 45) (Q1 := 175) (L2 := 40000) (S2 := 5) (Q2 := 5)
      (authPhaseB_mono (L := 260000 + 300 + 10) (S := 30) (Q := 70) (by decide) (by decide) (by decide)
        (authPhaseB_liftM5Comp1_tlPrfMk (L := 260000) (S := 30) (Q := 70) (Le := 300) rfl
          (legOk_mkSendLegSendHC S F.K_on F.K_ro opk).pb))
      (authPhaseB_mono (L := 300 + (36000 + 400 + 6) + 6) (S := 0 + (0 + 0)) (Q := 0 + (0 + 0))
        (by decide) (by decide) (by decide)
        (authPhaseB_bind (L1 := 300) (S1 := 0) (Q1 := 0) (L2 := 36000 + 400 + 6) (S2 := 0) (Q2 := 0) rfl
          (authPhaseB_bind (L1 := 36000) (S1 := 0) (Q1 := 0) (L2 := 400) (S2 := 0) (Q2 := 0)
            (authPhaseB_syncRoBothC F.K_cap rfl rfl rfl) rfl)))
  have hR : ∀ opk, authPhaseB 850000 80 300 (mkSendArm_recvH S F opk) = true := fun opk => by
    unfold mkSendArm_recvH syncMkSendShadowRespC
    exact authPhaseB_shadowBindC (L1 := 809840) (S1 := 75) (Q1 := 295) (L2 := 40000) (S2 := 5) (Q2 := 5)
      (authPhaseB_mono (L := 420000 + 300 + 10) (S := 35) (Q := 120) (by decide) (by decide) (by decide)
        (authPhaseB_liftM5Comp1_tlPrfMk (L := 420000) (S := 35) (Q := 120) (Le := 300) rfl
          (legOk_mkSendLegRecvHC S F.K_on F.K_ro opk).pb))
      (authPhaseB_mono (L := 300 + (36000 + 400 + 6) + 6) (S := 0 + (0 + 0)) (Q := 0 + (0 + 0))
        (by decide) (by decide) (by decide)
        (authPhaseB_bind (L1 := 300) (S1 := 0) (Q1 := 0) (L2 := 36000 + 400 + 6) (S2 := 0) (Q2 := 0) rfl
          (authPhaseB_bind (L1 := 36000) (S1 := 0) (Q1 := 0) (L2 := 400) (S2 := 0) (Q2 := 0)
            (authPhaseB_syncRoBothC F.K_cap rfl rfl rfl) rfl)))
  simp only [prfMkSend1KeyKindProgH, mkSendKindHandleCH]
  refine authPhaseB_dispatchAuthQ 50000 15 10 550000 50 180 850000 80 300 rfl ?_ ?_ ?_ ?_
    (hS true) (hS false) (hR true) (hR false)
    (authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) (by
      unfold mkSendArm_roQuery
      exact authPhaseB_mono (L := 26000 + 800 + 6) (S := 3 + 0) (Q := 0 + 0) (by decide) (by decide) (by decide)
        (authPhaseB_bind (L1 := 26000) (S1 := 3) (Q1 := 0) (L2 := 800) (S2 := 0) (Q2 := 0)
          (authPhaseB_roM5ShadowArmC aiPrfMk true F.K_cap rfl rfl) rfl)))
    (authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) (by
      unfold mkSendArm_roRootQuery
      exact authPhaseB_mono (L := 26000 + 800 + 6) (S := 3 + 0) (Q := 0 + 0) (by decide) (by decide) (by decide)
        (authPhaseB_bind (L1 := 26000) (S1 := 3) (Q1 := 0) (L2 := 800) (S2 := 0) (Q2 := 0)
          (authPhaseB_roRootM5ShadowArmC aiPrfMk true F.K_cap rfl rfl) rfl)))
    (authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) rfl) ?_
  all_goals exact authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) (mkSendBaseArm_pb S (by krfl))

theorem mkSendH_pqAuthMFOpB (S : Setup) (b : QueryBudget) :
    redOpsB pqAuthMFOpB (prfMkSend1KeyKindProgH S b) = true := by
  let F := AuthKindFuels.ofBudget S b
  refine redOpsB_of_sites
    (by simp only [prfMkSend1KeyKindProgH, mkSendKindInitCH, mkSendKindInitC]
        exact compOpsB_shadowInitC (compOpsB_bind (compOpsB_mapComp_tlPrfMk_pqAuthMF (by krfl)) rfl) rfl) ?_
    (by simp only [prfMkSend1KeyKindProgH, mkSendKindFinishCH, mkSendKindFinishC]
        exact compOpsB_shadowFstC (compOpsB_liftM5PrimChal1_tlPrfMk_pqAuthMF rfl (by krfl)))
  have hS : ∀ opk, SitesBudgetV.compOpsB pqAuthMFOpB (mkSendArm_sendH S F opk) = true := fun opk => by
    unfold mkSendArm_sendH syncMkSendShadowRespC
    exact compOpsB_shadowBindC
      (compOpsB_liftM5Comp1_tlPrfMk_pqAuthMF rfl (legOk_mkSendLegSendHC S F.K_on F.K_ro opk).ops)
      (compOpsB_bind rfl (compOpsB_bind (compOpsB_syncRoBothC_pqAuthMF F.K_cap rfl rfl rfl) rfl))
  have hR : ∀ opk, SitesBudgetV.compOpsB pqAuthMFOpB (mkSendArm_recvH S F opk) = true := fun opk => by
    unfold mkSendArm_recvH syncMkSendShadowRespC
    exact compOpsB_shadowBindC
      (compOpsB_liftM5Comp1_tlPrfMk_pqAuthMF rfl (legOk_mkSendLegRecvHC S F.K_on F.K_ro opk).ops)
      (compOpsB_bind rfl (compOpsB_bind (compOpsB_syncRoBothC_pqAuthMF F.K_cap rfl rfl rfl) rfl))
  simp only [prfMkSend1KeyKindProgH, mkSendKindHandleCH]
  refine compOpsB_dispatchAuthQ rfl ?_ ?_ ?_ ?_ (hS true) (hS false) (hR true) (hR false)
    (compOpsB_shadowArmC (by unfold mkSendArm_roQuery; exact compOpsB_bind (compOpsB_roM5ShadowArmC_pqAuthMF aiPrfMk true F.K_cap rfl rfl) rfl))
    (compOpsB_shadowArmC (by unfold mkSendArm_roRootQuery; exact compOpsB_bind (compOpsB_roRootM5ShadowArmC_pqAuthMF aiPrfMk true F.K_cap rfl rfl) rfl))
    (compOpsB_shadowArmC rfl) ?_
  all_goals exact compOpsB_shadowArmC (mkSendBaseArm_ops S (by krfl))

theorem mkSendH_queriesB (S : Setup) (b : QueryBudget) :
    RedQueriesIn (fun g => m5PrfMkTagB g = true) (prfMkSend1KeyKindProgH S b) := by
  let F := AuthKindFuels.ofBudget S b
  have hBase : ∀ {arg : Ty pqSig}
      {step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
        Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5},
      compQueriesB legM5AuthPTagB
        (letV (Γ := [.prod authM5StateTy arg]) (.fst (.var .zero)) fun mst =>
         letV (.snd (.var (.succ .zero))) fun x => step mst x) = true →
      CompCompileOn.QueriesIn (fun g => m5PrfMkTagB g = true) (mkSendBaseArmC S step) := fun hs => by
    unfold mkSendBaseArmC
    exact ⟨queriesIn_of_compQueriesB_prop m5PrfMkTagB (fun _ h => h) _
      (compQueriesB_liftM5PrimChal1_tlPrfMk (fun g {_} e' h => legM5PrfMkTagB_tlPrfMk (.inl g) e' h) hs), trivial⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [prfMkSend1KeyKindProgH, mkSendKindInitCH, mkSendKindInitC]
    exact qin_shadowInitC (queriesIn_of_compQueriesB_prop m5PrfMkTagB (fun _ h => h) _
      (compQueriesB_bind (compQueriesB_mapComp tlPrfMk _ _ legM5PrfMkTagB_tlPrfMk _ (by krfl)) rfl))
  · have hS : ∀ opk, CompCompileOn.QueriesIn (fun g => m5PrfMkTagB g = true) (mkSendArm_sendH S F opk) := fun opk => by
      unfold mkSendArm_sendH
      exact qin_shadowBindC
        (queriesIn_of_compQueriesB_prop m5PrfMkTagB (fun _ h => h) _
          (compQueriesB_liftM5Comp1_tlPrfMk legM5PrfMkTagB_tlPrfMk (by cases opk <;> krfl)))
        (by unfold syncMkSendShadowRespC; exact ⟨trivial, qin_syncRoBothC _ _ _ _, trivial⟩)
    have hR : ∀ opk, CompCompileOn.QueriesIn (fun g => m5PrfMkTagB g = true) (mkSendArm_recvH S F opk) := fun opk => by
      unfold mkSendArm_recvH
      exact qin_shadowBindC
        (queriesIn_of_compQueriesB_prop m5PrfMkTagB (fun _ h => h) _
          (compQueriesB_liftM5Comp1_tlPrfMk legM5PrfMkTagB_tlPrfMk (by cases opk <;> krfl)))
        (by unfold syncMkSendShadowRespC; exact ⟨trivial, qin_syncRoBothC _ _ _ _, trivial⟩)
    simp only [prfMkSend1KeyKindProgH, mkSendKindHandleCH]
    refine qin_dispatchAuthQ ?_ ?_ ?_ ?_ (hS true) (hS false) (hR true) (hR false)
      (qin_shadowArmC (by unfold mkSendArm_roQuery; exact ⟨qin_roM5ShadowArmC aiPrfMk true F.K_cap _ _, trivial⟩))
      (qin_shadowArmC (by unfold mkSendArm_roRootQuery; exact ⟨qin_roRootM5ShadowArmC aiPrfMk true F.K_cap _ _, trivial⟩))
      (qin_shadowArmC trivial) ?_
    all_goals exact qin_shadowArmC (hBase (by krfl))
  · simp only [prfMkSend1KeyKindProgH, mkSendKindFinishCH, mkSendKindFinishC]
    exact qin_shadowFstC (queriesIn_of_compQueriesB_prop m5PrfMkTagB (fun _ h => h) _
      (compQueriesB_liftM5PrimChal1_tlPrfMk (fun g {_} e' h => legM5PrfMkTagB_tlPrfMk (.inl g) e' h) (by krfl)))

theorem mkSendH_inRange (S : Setup) (b : QueryBudget) :
    RedQueriesIn (PrfMkTagInRange tightWidths) (prfMkSend1KeyKindProgH S b) :=
  redQueriesIn_mono m5PrfMkTagB_inRange (mkSendH_queriesB S b)

theorem mkSendH_max32768 (S : Setup) (b : QueryBudget) :
    RedQueriesIn (PrfMkTagMax 32768) (prfMkSend1KeyKindProgH S b) :=
  redQueriesIn_mono m5PrfMkTagB_max32768 (mkSendH_queriesB S b)

end Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfStatsSend

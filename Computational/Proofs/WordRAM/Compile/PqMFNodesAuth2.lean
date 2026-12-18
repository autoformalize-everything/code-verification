/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PqMFNodesAuth1  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.LenAIRfl

/-!
# Node-budget (`compNB`) proofs for two-stage Auth handlers (`PqMFNodesAuth2`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqMFNodesAuth2

open _root_.ReductionDsl (Ty Expr Comp Var pqAtomicSig pqAtomicOps)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface)
open Computational.Proofs.WordRAM.Compile.CodeSize (exprNodes compNodes)
open Computational.Proofs.WordRAM.Compile.PqMFNodesKeyInd (exprNB compNB compNB_bind compNB_caseOpt
  compNB_caseSum compNB_mono compNB_rename compNB_ret exprNodes_mapExpr exprNodes_rename
  legMapNodes legMapNB compNB_mapComp_tlAuthPrim)
open Computational.Proofs.WordRAM.Compile.PqMFNodesAuth1 (compNB_shadowArmC compNB_shadowFstC
  compNB_shadowInitC compNB_shadowBindC compNB_shadowBind2C compNB_liftAuthPrim1_leg
  compNB_dispatchAuthQ compNB_roBaseShadowArmC compNB_roRootBaseShadowArmC compNB_roFixedShadowArmC
  compNB_roRootFixedShadowArmC compNB_syncRoBothC compNB_syncFixedShadowRespC
  legMapNB_fixedKB_initPrin legMapNB_fixedKB_corrupt legMapNB_fixedKB_genSpk
  legMapNB_fixedKB_genOpk legMapNB_fixedKB_register legMapNodes_letV legMapNodes_bindV
  legMapNodes_caseOptV legMapNodes_caseSumV legMapNodes_letV_le legMapNodes_hkdfRoC
  legMapNodes_rootRoC exprNodes_cond_le exprNodes_sendGuardE)
open Computational.Proofs.SignalPqxdh.AtomicLift (embedTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  liftExpr1 baseRoCacheE baseRootRoCacheE fixedRoCacheE fixedRootRoCacheE roBothAvlTy
  roBaseShadowArmC roRootBaseShadowArmC roFixedShadowArmC roRootFixedShadowArmC syncRoBothC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (shcrAuth1KeyKindProgH aeadCpa1KeyKindProgH shcrKindInitC shcrKindHandlePreC shcrKindChDoneC
   shcrKindResumeC shcrKindHandlePostC shcrKindFinishC shcrBaseArmC syncShcrShadowRespC
   shcrSendKC shcrAcceptKB liftAuthPrim1 cpaKindInitC cpaKindChDoneC cpaKindResumeC
   cpaKindFinishC cpaBaseArmC cpaRecvArmC cpaKindHandlePreC cpaKindHandlePostC
   cpaSendSlotKB cpaRecvKC)

local macro "nb_rfl" : tactic => `(tactic| as_aux_lemma => kernel_rfl)

local syntax "try_apply_list" "[" ident,* "]" : tactic
local macro_rules
  | `(tactic| try_apply_list []) => `(tactic| fail)
  | `(tactic| try_apply_list [$t:ident]) => `(tactic| with_reducible apply $t)
  | `(tactic| try_apply_list [$t:ident, $ts:ident,*]) =>
      `(tactic| (first | (with_reducible apply $t) | try_apply_list [$ts,*]))

local macro "add_le_sub" "[" ts:ident,* "]" : tactic => `(tactic| (
  apply Nat.le_trans
  · repeat (first | (with_reducible apply Nat.add_le_add) | try_apply_list [$ts,*] | exact le_rfl)
  · exact Nat.le_of_ble_eq_true (by nb_rfl)))

private theorem exprNodes_liftExpr1 {a b : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqxdhOps [a] b) (argE : Expr pqAtomicOps Γ _) :
    exprNodes (liftExpr1 e argE) = 1 + exprNodes argE + exprNodes e := by
  simp only [liftExpr1, exprNodes, exprNodes_rename, exprNodes_mapExpr]

private theorem compNB_shcrBaseArmC (S : SignalPqxdh.Setup)
    {arg : Ty pqSig}
    {step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)}
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Ext Γ₁ Δ]
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Ext Γ₂ Δ],
      Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.authStateTy → Var Γ₂ arg →
      Comp pqxdhOps pqPrimIface Δ _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.RS}
    {Γ : List (Ty pqAtomicSig)}
    (h : legMapNB 5900
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV
        (Γ := [.prod _root_.SignalPqxdh.Security.ReductionDsl.authStateTy arg]) (.fst (.var .zero)) fun st =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x =>
       step st x) = true) :
    compNB 5989 (shcrBaseArmC S step (Γ := Γ)) = true := by
  unfold shcrBaseArmC
  exact compNB_mono (K := (5900 + 10 + 5) + 30 + 1) (by decide)
    (compNB_bind (compNB_liftAuthPrim1_leg (K := 5900) (Ke := 10) rfl h) rfl)

private theorem compNB_shcrGenSpkArm (S : SignalPqxdh.Setup) (F : AuthKindFuels)
    {Γ : List (Ty pqAtomicSig)} :
    compNB 5989 (.bind (liftAuthPrim1
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.fst (.var .zero)) fun s =>
         _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x =>
         _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrGenSpkB S F.K_on s x)
        (.pair (.fst .v1) .v0))
      (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v2)))) :
      Comp pqAtomicOps _root_.SignalPqxdh.Costed.pqAuthPrimIface
        (_ :: .prod (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrStTy) roBothAvlTy :: Γ) _) = true :=
  compNB_mono (K := (5900 + 10 + 5) + 30 + 1) (by decide)
    (compNB_bind (compNB_liftAuthPrim1_leg (K := 5900) (Ke := 10) rfl (by nb_rfl)) rfl)

private theorem compNB_syncShcrShadowRespC (cap : Nat) {Γ : List (Ty pqAtomicSig)}
    {scsE roBothE} (h1 : exprNB 10 scsE = true) (h2 : exprNB 10 roBothE = true) :
    compNB 4000 (syncShcrShadowRespC (Γ := Γ) cap scsE roBothE) = true := by
  unfold syncShcrShadowRespC
  refine compNB_mono (K := 30 + (3600 + 30 + 1) + 1) (by decide)
    (compNB_bind (K1 := 30) (K2 := 3600 + 30 + 1) ?_ (compNB_bind (K1 := 3600) (K2 := 30) ?_ (by nb_rfl)))
  · exact compNB_mono (K := 29 + 1) (by decide) (compNB_ret (Nat.ble_eq_true_of_le (by
      have := Nat.le_of_ble_eq_true h1; have := Nat.le_of_ble_eq_true h2; simp only [exprNodes]; omega)))
  · refine compNB_syncRoBothC cap ?_ ?_ (by nb_rfl)
    · simp only [exprNB, baseRoCacheE, exprNodes, exprNodes_liftExpr1, Expr.v0]; nb_rfl
    · simp only [exprNB, baseRootRoCacheE, exprNodes, exprNodes_liftExpr1, Expr.v0]; nb_rfl

private theorem compNB_shcrRoArm (cap : Nat) {Γ : List (Ty pqAtomicSig)} :
    compNB 5989 (.bind (roBaseShadowArmC Computational.Proofs.SignalPqxdh.AtomicLift.aiAuthPrim cap
        (.pair (.fst (.fst .v1)) (.snd .v1)) .v0)
      (.ret (.pair (.fst .v0) (.pair (.pair (.fst (.snd .v0)) (.snd (.fst .v2))) (.snd (.snd .v0))))) :
      Comp pqAtomicOps _root_.SignalPqxdh.Costed.pqAuthPrimIface
        (_ :: .prod (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrStTy) roBothAvlTy :: Γ) _) = true :=
  compNB_mono (K := 2500 + 40 + 1) (by decide)
    (compNB_bind (K1 := 2500) (K2 := 40) (compNB_roBaseShadowArmC _ cap (by nb_rfl) (by nb_rfl)) (by nb_rfl))

private theorem compNB_shcrRoRootArm (cap : Nat) {Γ : List (Ty pqAtomicSig)} :
    compNB 5989 (.bind (roRootBaseShadowArmC Computational.Proofs.SignalPqxdh.AtomicLift.aiAuthPrim cap
        (.pair (.fst (.fst .v1)) (.snd .v1)) .v0)
      (.ret (.pair (.fst .v0) (.pair (.pair (.fst (.snd .v0)) (.snd (.fst .v2))) (.snd (.snd .v0))))) :
      Comp pqAtomicOps _root_.SignalPqxdh.Costed.pqAuthPrimIface
        (_ :: .prod (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrStTy) roBothAvlTy :: Γ) _) = true :=
  compNB_mono (K := 2500 + 40 + 1) (by decide)
    (compNB_bind (K1 := 2500) (K2 := 40) (compNB_roRootBaseShadowArmC _ cap (by nb_rfl) (by nb_rfl)) (by nb_rfl))

private theorem legMapNB_shcrSend (S : SignalPqxdh.Setup) (F : AuthKindFuels) (opk : Bool) :
    legMapNB 16876
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV
        (Γ := [.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrStTy
          _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sendQTy]) (.fst (.var .zero)) fun s =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x =>
       shcrSendKC S F.K_on F.K_ro opk s x) = true := by
  cases opk <;> nb_rfl

private theorem compNB_shcrSendArm (S : SignalPqxdh.Setup) (F : AuthKindFuels) (opk : Bool)
    {Γ : List (Ty pqAtomicSig)} :
    compNB 35989 (.bind (liftAuthPrim1
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.fst (.var .zero)) fun s =>
         _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x =>
         shcrSendKC S F.K_on F.K_ro opk s x)
        (.pair (.fst .v1) .v0))
      (syncShcrShadowRespC F.K_cap .v0 (.snd .v2)) :
      Comp pqAtomicOps _root_.SignalPqxdh.Costed.pqAuthPrimIface (_ :: _ :: Γ) _) = true :=
  compNB_mono (K := (16876 + 30 + 5) + 4000 + 1) (by decide)
    (compNB_bind (compNB_liftAuthPrim1_leg (K := 16876) (Ke := 30) rfl (legMapNB_shcrSend S F opk))
      (compNB_syncShcrShadowRespC F.K_cap rfl rfl))

private theorem compNB_shcrRecvArm (S : SignalPqxdh.Setup) (F : AuthKindFuels) (opk : Bool)
    {Γ : List (Ty pqAtomicSig)} :
    compNB 35989 (.bind (liftAuthPrim1
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.fst (.var .zero)) fun s =>
         _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x =>
         shcrAcceptKB S F.K_on F.K_ro opk s x)
        (.pair (.fst .v1) .v0))
      (syncShcrShadowRespC F.K_cap .v0 (.snd .v2)) :
      Comp pqAtomicOps _root_.SignalPqxdh.Costed.pqAuthPrimIface (_ :: _ :: Γ) _) = true :=
  compNB_mono (K := (31900 + 30 + 5) + 4000 + 1) (by decide)
    (compNB_bind (compNB_liftAuthPrim1_leg (K := 31900) (Ke := 30) rfl (by cases opk <;> nb_rfl))
      (compNB_syncShcrShadowRespC F.K_cap rfl rfl))

theorem shcrAH_init_nb (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compNB 2000 (shcrAuth1KeyKindProgH S b).init = true := by
  simp only [shcrAuth1KeyKindProgH, shcrKindInitC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrInit1KeyC]
  refine compNB_mono (K := 1700 + 250 + 1) (by decide)
    (compNB_bind (K1 := 1700) (K2 := 250) (compNB_mapComp_tlAuthPrim (K := 1700) ?_) (by nb_rfl))
  split <;> nb_rfl

theorem shcrAH_handlePre_nb (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compNB (8 * 6000 + 4 * 36000 + 35) (shcrAuth1KeyKindProgH S b).handlePre = true := by
  simp only [shcrAuth1KeyKindProgH, shcrKindHandlePreC]
  let F := AuthKindFuels.ofBudget S b
  have hSendPre : ∀ opk, compNB 36000
      (.bind (liftAuthPrim1
          (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.fst (.var .zero)) fun s =>
           _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x =>
           _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV
             (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.tryPauseC S F.K_on opk s x) fun p =>
           .ret (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.eCaseOpt
             (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.v p) .noneE fun d =>
             .someE (.pair (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.buPqspkB
               (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.pdBu
                 (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.v d)))
               (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.v d))))
          (.pair (.fst .v1) .v0))
        (.caseOpt .v0
          (.bind (.bind (liftAuthPrim1
              (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.fst (.var .zero)) fun s =>
               _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x =>
               shcrSendKC S F.K_on F.K_ro opk s x)
              (.pair (.fst .v2) .v1))
            (syncShcrShadowRespC F.K_cap .v0 (.snd .v3)))
            (.ret (.inl .v0)))
          (.ret (.inr (.pair (.fst .v0) (.pair (.snd .v0) .v3))))) :
        Comp pqAtomicOps _root_.SignalPqxdh.Costed.pqAuthPrimIface
          [_, _, (SignalPqxdh.Costed.authCodec S).Q] _) = true := fun opk => by
    refine compNB_bind (K1 := 14965) (K2 := 21034)
      (compNB_liftAuthPrim1_leg (K := 14930) (Ke := 30) rfl (by cases opk <;> nb_rfl)) ?_
    refine compNB_caseOpt (K0 := 10) (K1 := 20923) (K2 := 100) rfl ?_ rfl
    exact compNB_bind (K1 := 20912) (K2 := 10)
      (compNB_mono (K := (16876 + 30 + 5) + 4000 + 1) (by decide)
        (compNB_bind (compNB_liftAuthPrim1_leg (K := 16876) (Ke := 30) rfl (legMapNB_shcrSend S F opk))
          (compNB_syncShcrShadowRespC _ rfl rfl))) rfl
  refine compNB_dispatchAuthQ 6000 36000 rfl
    (compNB_bind (K1 := 5989) (K2 := 10) (compNB_shcrBaseArmC S (by nb_rfl)) rfl)
    (compNB_bind (K1 := 5989) (K2 := 10) (compNB_shcrBaseArmC S (by nb_rfl)) rfl)
    (compNB_bind (K1 := 5989) (K2 := 10) (compNB_shcrGenSpkArm S _) rfl)
    (compNB_bind (K1 := 5989) (K2 := 10) (compNB_shcrBaseArmC S (by nb_rfl)) rfl)
    (hSendPre true) (hSendPre false)
    (compNB_bind (K1 := 35989) (K2 := 10) (compNB_shcrRecvArm S _ true) rfl)
    (compNB_bind (K1 := 35989) (K2 := 10) (compNB_shcrRecvArm S _ false) rfl)
    (compNB_bind (K1 := 5989) (K2 := 10) (compNB_shcrRoArm _) rfl)
    (compNB_bind (K1 := 5989) (K2 := 10) (compNB_shcrRoRootArm _) rfl)
    rfl
    (compNB_bind (K1 := 5989) (K2 := 10) (compNB_shcrBaseArmC S (by nb_rfl)) rfl)

theorem shcrAH_chDone_nb (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compNB 500 (shcrAuth1KeyKindProgH S b).chDone = true := by
  simp only [shcrAuth1KeyKindProgH, shcrKindChDoneC]
  refine compNB_mono (K := 10 + 480 + 1) (by decide) (compNB_bind (K1 := 10) (K2 := 480) (by nb_rfl) ?_)
  exact (compNB_rename 480 _ _).trans (compNB_mapComp_tlAuthPrim (K := 480) (by nb_rfl))

theorem shcrAH_resume_nb (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compNB 24000 (shcrAuth1KeyKindProgH S b).resume = true := by
  simp only [shcrAuth1KeyKindProgH, shcrKindResumeC]
  exact compNB_mono (K := (19964 + 30 + 5) + 4000 + 1) (by decide)
    (compNB_bind (compNB_liftAuthPrim1_leg (K := 19964) (Ke := 30) rfl (by nb_rfl))
      (compNB_syncShcrShadowRespC _ rfl rfl))

theorem shcrAH_handlePost_nb (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compNB (8 * 6000 + 4 * 36000 + 35) (shcrAuth1KeyKindProgH S b).handlePost = true := by
  simp only [shcrAuth1KeyKindProgH, shcrKindHandlePostC]
  refine compNB_dispatchAuthQ 6000 36000 rfl
    (compNB_mono (by decide) (compNB_shcrBaseArmC S (by nb_rfl)))
    (compNB_mono (by decide) (compNB_shcrBaseArmC S (by nb_rfl)))
    (compNB_mono (by decide) (compNB_shcrGenSpkArm S _))
    (compNB_mono (by decide) (compNB_shcrBaseArmC S (by nb_rfl)))
    (compNB_mono (by decide) (compNB_shcrSendArm S _ true))
    (compNB_mono (by decide) (compNB_shcrSendArm S _ false))
    (compNB_mono (by decide) (compNB_shcrRecvArm S _ true))
    (compNB_mono (by decide) (compNB_shcrRecvArm S _ false))
    (compNB_mono (by decide) (compNB_shcrRoArm _))
    (compNB_mono (by decide) (compNB_shcrRoRootArm _))
    rfl
    (compNB_mono (by decide) (compNB_shcrBaseArmC S (by nb_rfl)))

theorem shcrAH_finish_nb (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compNB 500 (shcrAuth1KeyKindProgH S b).finish = true := by
  simp only [shcrAuth1KeyKindProgH, shcrKindFinishC]
  refine compNB_mono (K := 10 + 480 + 1) (by decide) (compNB_bind (K1 := 10) (K2 := 480) (by nb_rfl) ?_)
  exact (compNB_rename 480 _ _).trans (compNB_mapComp_tlAuthPrim (K := 480) (by nb_rfl))

private theorem compNB_cpaBaseArmC (S : SignalPqxdh.Setup) {arg : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    {step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ]
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ],
      Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authHybridStateFixedTy → Var Γ₂ arg →
      Comp pqxdhOps pqPrimIface Δ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.RSF}
    (hs : legMapNB 5000 (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
      (Γ := [.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authHybridStateFixedTy arg])
      (.fst (.var .zero)) fun fhst =>
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.var (.succ .zero))) fun x => step fhst x) = true) :
    compNB 5960 (cpaBaseArmC S (Γ := Γ) step) = true := by
  unfold cpaBaseArmC
  exact compNB_mono (K := (5000 + 20 + 5) + 60 + 1) (by decide)
    (compNB_bind (K1 := 5000 + 20 + 5) (K2 := 60)
      (compNB_liftAuthPrim1_leg (K := 5000) (Ke := 20) (by nb_rfl) hs) (by nb_rfl))

private theorem legMapNodes_finishCpaHC {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (fhst : Var Γ₁ _) (sh : Var Γ₂ _) (fresh isIdeal p aeadCt : Expr pqxdhOps Δ _)
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ] :
    legMapNodes (_root_.SignalPqxdh.Security.ReductionDsl.AuthAead.finishCpaHC (Δ := Δ) fhst sh fresh isIdeal p aeadCt) ≤
      exprNodes (.pair fresh (.pair isIdeal (.pair p aeadCt))) + 1800 := by
  unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthAead.finishCpaHC
  exact legMapNodes_letV_le (K := 1798) _ _ (Nat.le_of_ble_eq_true (by nb_rfl))

private theorem legMapNodes_optPause {Γ t} (b : Bool) (c : Expr pqxdhOps Γ .bool)
    (e k : Comp pqxdhOps pqPrimIface Γ t) :
    legMapNodes ((if b then Comp.ite c e else id) k) ≤ 1 + exprNodes c + legMapNodes e + legMapNodes k := by
  cases b <;> simp only [↓reduceIte, Bool.false_eq_true, id, legMapNodes] <;> omega

private theorem legMapNodes_cpaSendSlotKB (S : SignalPqxdh.Setup) (K_on K_ro : Nat) (opk allowPause : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List (Ty pqSig)}
    (idx : Var Γ₁ _) (ns : Var Γ₂ _) (fhst : Var Γ₃ _) (x : Var Γ₄ _) (sh : Var Γ₅ _)
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₃ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₄ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₅ Δ] :
    legMapNodes (cpaSendSlotKB S K_on K_ro opk allowPause (Δ := Δ) idx ns fhst x sh) ≤ 25000 := by
  unfold cpaSendSlotKB
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsBaseH.cpaSendSlotKB
  apply Nat.le_trans
  · simp only [legMapNodes_letV, legMapNodes_bindV, legMapNodes_caseOptV, legMapNodes]
    repeat (first | (with_reducible apply Nat.add_le_add) | (with_reducible apply legMapNodes_optPause) | exact le_rfl)
  · simp only [legMapNodes_bindV, legMapNodes]
    add_le_sub [legMapNodes_finishCpaHC, legMapNodes_hkdfRoC, legMapNodes_rootRoC,
      exprNodes_sendGuardE, exprNodes_cond_le]

private theorem legMapNodes_cpaRecvKC (S : SignalPqxdh.Setup) (K_on K_ro : Nat) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)} (fhst : Var Γ₁ _) (x : Var Γ₂ _) (sh : Var Γ₃ _)
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₃ Δ] :
    legMapNodes (cpaRecvKC S K_on K_ro opk (Δ := Δ) fhst x sh) ≤ 25000 := by
  unfold cpaRecvKC
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsBaseH.cpaRecvKC
  cases opk <;> (
    simp only [legMapNodes_letV, legMapNodes_bindV, legMapNodes_caseOptV, legMapNodes_caseSumV, legMapNodes]
    add_le_sub [legMapNodes_hkdfRoC, legMapNodes_rootRoC])

private theorem compNB_cpaRecvArmC (S : SignalPqxdh.Setup) (F : AuthKindFuels) (opk : Bool)
    {Γ : List (Ty pqAtomicSig)} :
    compNB 35989 (cpaRecvArmC S F opk (Γ := Γ)) = true := by
  unfold cpaRecvArmC
  refine compNB_mono (K := 30959 + 4000 + 1000 + 30) (by decide)
    (compNB_shadowBind2C (K1 := 30959) (K2 := 4000) (K3 := 1000)
      (compNB_liftAuthPrim1_leg (K := 30924) (Ke := 30) (by nb_rfl) (Nat.ble_eq_true_of_le ?_))
      (compNB_mono (K := 3800) (by decide) (compNB_syncFixedShadowRespC F.K_cap (by nb_rfl) (by nb_rfl)))
      (by nb_rfl))
  simp only [legMapNodes_letV, legMapNodes_bindV, legMapNodes]
  add_le_sub [legMapNodes_cpaRecvKC]

theorem cpaH_init_nb (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compNB (1000 + 10 + 10) (aeadCpa1KeyKindProgH S b).init = true := by
  simp only [aeadCpa1KeyKindProgH, cpaKindInitC]
  refine compNB_shadowInitC ?_ rfl
  refine compNB_mono (K := 700 + 250 + 1) (by decide) ?_
  exact compNB_bind (K1 := 700) (K2 := 250) (compNB_mapComp_tlAuthPrim (K := 700) (by nb_rfl)) (by nb_rfl)

theorem cpaH_chDone_nb (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compNB (500 + 10) (aeadCpa1KeyKindProgH S b).chDone = true := by
  simp only [aeadCpa1KeyKindProgH, cpaKindChDoneC]
  refine compNB_shadowFstC ?_
  refine compNB_mono (K := 10 + 480 + 1) (by decide) (compNB_bind (K1 := 10) (K2 := 480) (by nb_rfl) ?_)
  exact (compNB_rename 480 _ _).trans (compNB_mapComp_tlAuthPrim (K := 480) (by nb_rfl))

theorem cpaH_resume_nb (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compNB 5000 (aeadCpa1KeyKindProgH S b).resume = true := by
  simp only [aeadCpa1KeyKindProgH, cpaKindResumeC]
  refine compNB_mono (K := (20 + 4900 + 1) + 40 + 1) (by decide)
    (compNB_bind (K1 := 20 + 4900 + 1) (K2 := 40)
      (compNB_bind (K1 := 20) (K2 := 4900) (by nb_rfl)
        ((compNB_rename 4900 _ _).trans (compNB_mapComp_tlAuthPrim (K := 4900) (by nb_rfl)))) (by nb_rfl))

theorem cpaH_finish_nb (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compNB (1000 + 10) (aeadCpa1KeyKindProgH S b).finish = true := by
  simp only [aeadCpa1KeyKindProgH, cpaKindFinishC]
  refine compNB_shadowFstC ?_
  refine compNB_mono (K := 10 + 980 + 1) (by decide) (compNB_bind (K1 := 10) (K2 := 980) (by nb_rfl) ?_)
  exact (compNB_rename 980 _ _).trans (compNB_mapComp_tlAuthPrim (K := 980) (by nb_rfl))

theorem cpaH_handlePre_nb (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compNB (8 * 6000 + 4 * 36000 + 35) (aeadCpa1KeyKindProgH S b).handlePre = true := by
  simp only [aeadCpa1KeyKindProgH, cpaKindHandlePreC]
  let F := AuthKindFuels.ofBudget S b
  refine compNB_dispatchAuthQ 6000 36000 rfl
    (compNB_bind (K1 := 5989) (K2 := 10) (compNB_mono (K := 5960 + 20) (by decide) (compNB_shadowArmC (compNB_cpaBaseArmC S (legMapNB_fixedKB_initPrin F)))) rfl)
    (compNB_bind (K1 := 5989) (K2 := 10) (compNB_mono (K := 5960 + 20) (by decide) (compNB_shadowArmC (compNB_cpaBaseArmC S (legMapNB_fixedKB_corrupt F)))) rfl)
    (compNB_bind (K1 := 5989) (K2 := 10) (compNB_mono (K := 5960 + 20) (by decide) (compNB_shadowArmC (compNB_cpaBaseArmC S (legMapNB_fixedKB_genSpk F)))) rfl)
    (compNB_bind (K1 := 5989) (K2 := 10) (compNB_mono (K := 5960 + 20) (by decide) (compNB_shadowArmC (compNB_cpaBaseArmC S (legMapNB_fixedKB_genOpk F)))) rfl)
    ?_ ?_
    (compNB_bind (K1 := 35989) (K2 := 10) (compNB_cpaRecvArmC S F true) rfl)
    (compNB_bind (K1 := 35989) (K2 := 10) (compNB_cpaRecvArmC S F false) rfl)
    (compNB_bind (K1 := 5989) (K2 := 10) (compNB_mono (K := 2561 + 20) (by decide) (compNB_shadowArmC (K := 2561)
      (compNB_bind (K1 := 2500) (K2 := 60) (compNB_roFixedShadowArmC _ F.K_cap (by nb_rfl) (by nb_rfl)) (by nb_rfl)))) rfl)
    (compNB_bind (K1 := 5989) (K2 := 10) (compNB_mono (K := 2561 + 20) (by decide) (compNB_shadowArmC (K := 2561)
      (compNB_bind (K1 := 2500) (K2 := 60) (compNB_roRootFixedShadowArmC _ F.K_cap (by nb_rfl) (by nb_rfl)) (by nb_rfl)))) rfl)
    (compNB_bind (K1 := 5989) (K2 := 10) (compNB_shadowArmC (K := 5969) (by nb_rfl)) rfl)
    (compNB_bind (K1 := 5989) (K2 := 10) (compNB_mono (K := 5960 + 20) (by decide) (compNB_shadowArmC (compNB_cpaBaseArmC S legMapNB_fixedKB_register))) rfl)
  all_goals
    refine compNB_bind (K1 := 10) (K2 := 35989) (by nb_rfl)
      (compNB_bind (K1 := 10) (K2 := 35978) (by nb_rfl)
        (compNB_bind (K1 := 30977) (K2 := 5000)
          (compNB_liftAuthPrim1_leg (K := 30942) (Ke := 30) (by nb_rfl) (Nat.ble_eq_true_of_le ?_)) ?_))
    · simp only [legMapNodes_letV, legMapNodes_bindV, legMapNodes_caseSumV, legMapNodes]
      add_le_sub [legMapNodes_cpaSendSlotKB]
    · refine compNB_mono (K := 5 + (3600 + 40 + 1) + 40 + 1) (by decide)
        (compNB_caseSum (K0 := 5) (by nb_rfl)
          (compNB_bind (K1 := 3600) (K2 := 40) (compNB_syncRoBothC F.K_cap
            (by simp only [exprNB, fixedRoCacheE, exprNodes, exprNodes_liftExpr1, Expr.v0]; nb_rfl)
            (by simp only [exprNB, fixedRootRoCacheE, exprNodes, exprNodes_liftExpr1, Expr.v0]; nb_rfl)
            (by nb_rfl)) (by nb_rfl))
          (by nb_rfl))

theorem cpaH_handlePost_nb (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compNB (8 * 6000 + 4 * 36000 + 35) (aeadCpa1KeyKindProgH S b).handlePost = true := by
  simp only [aeadCpa1KeyKindProgH, cpaKindHandlePostC]
  let F := AuthKindFuels.ofBudget S b
  refine compNB_dispatchAuthQ 6000 36000 rfl
    (compNB_mono (K := 5960 + 20) (by decide) (compNB_shadowArmC (compNB_cpaBaseArmC S (legMapNB_fixedKB_initPrin F))))
    (compNB_mono (K := 5960 + 20) (by decide) (compNB_shadowArmC (compNB_cpaBaseArmC S (legMapNB_fixedKB_corrupt F))))
    (compNB_mono (K := 5960 + 20) (by decide) (compNB_shadowArmC (compNB_cpaBaseArmC S (legMapNB_fixedKB_genSpk F))))
    (compNB_mono (K := 5960 + 20) (by decide) (compNB_shadowArmC (compNB_cpaBaseArmC S (legMapNB_fixedKB_genOpk F))))
    ?_ ?_
    (compNB_mono (K := 35989) (by decide) (compNB_cpaRecvArmC S F true))
    (compNB_mono (K := 35989) (by decide) (compNB_cpaRecvArmC S F false))
    (compNB_mono (K := 2561 + 20) (by decide) (compNB_shadowArmC (K := 2561)
      (compNB_bind (K1 := 2500) (K2 := 60) (compNB_roFixedShadowArmC _ F.K_cap (by nb_rfl) (by nb_rfl)) (by nb_rfl))))
    (compNB_mono (K := 2561 + 20) (by decide) (compNB_shadowArmC (K := 2561)
      (compNB_bind (K1 := 2500) (K2 := 60) (compNB_roRootFixedShadowArmC _ F.K_cap (by nb_rfl) (by nb_rfl)) (by nb_rfl))))
    (compNB_shadowArmC (K := 5980) (by nb_rfl))
    (compNB_mono (K := 5960 + 20) (by decide) (compNB_shadowArmC (compNB_cpaBaseArmC S legMapNB_fixedKB_register)))
  all_goals
    refine compNB_shadowBindC (K1 := 31970) (K2 := 4000)
      (compNB_liftAuthPrim1_leg (K := 31935) (Ke := 30) (by nb_rfl) (Nat.ble_eq_true_of_le ?_))
      (compNB_mono (K := 3600 + 40 + 1) (by decide)
        (compNB_bind (K1 := 3600) (K2 := 40) (compNB_syncRoBothC F.K_cap
          (by simp only [exprNB, fixedRoCacheE, exprNodes, exprNodes_liftExpr1, Expr.v0]; nb_rfl)
          (by simp only [exprNB, fixedRootRoCacheE, exprNodes, exprNodes_liftExpr1, Expr.v0]; nb_rfl)
          (by nb_rfl)) (by nb_rfl)))
    simp only [legMapNodes_letV, legMapNodes_bindV, legMapNodes_caseSumV, legMapNodes]
    add_le_sub [legMapNodes_cpaSendSlotKB]

end Computational.Proofs.WordRAM.Compile.PqMFNodesAuth2

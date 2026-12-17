/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PqMFNodesKeyInd  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.LenAIRfl

/-!
# AST Node Bounds (`compNodes`) for Hoisted `Auth` Reductions (`PqMFNodesAuth1` & `PqMFNodesAuth2`)

Untrusted, proofs only. Provides `compNB` combinators for `AuthShadowWrapH` wrappers, lifts, and
12-way `dispatchAuthQ`, and proves phase `compNodes` bounds (`≤ 350,000`) for all 5 single-stage
and 2 two-stage hoisted `Auth` reductions.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqMFNodesAuth1

open _root_.ReductionDsl (Sig Ty Ops Expr Comp Iface Var pqAtomicSig pqAtomicOps)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface)
open _root_.SignalPqxdh.Costed (pqAuthPrimIface pqPrfMkIface pqPrfHmacIface)
open Computational.Proofs.WordRAM.Compile.CodeSize (exprNodes compNodes)
open Computational.Proofs.WordRAM.Compile.PqMFNodesKeyInd (exprNB compNB compNodes_le_of_nb
  compNodes_rename compNB_bind compNB_mono compNB_rename)
open Computational.Proofs.SignalPqxdh.AtomicLift (embedTy mapComp tlAuthPrim tlPrfMk tlPrfHmac)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH
  (shadowArmC shadowFstC shadowInitC shadowBindC shadowBind2C)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (dispatchAuthQ
  authQueryAtomicTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (prfCk1KeyKindProgH prfMsgKeys1KeyKindProgH prfHmac1KeyKindProgH
   prfCkKindHandleC prfMkKindHandleC prfHmacKindHandleC
   liftAuthPrim1 liftPrfMk1 liftPrfHmac1)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1g2KindInit)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH
  (a1s2KindProgH a1g2KindProgH a1s2KindHandleH a1g2KindHandleH)

local macro "nb_rfl" : tactic => `(tactic| as_aux_lemma => kernel_rfl)

section ShadowAndDispatch

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

theorem compNB_shadowArmC {K : Nat} {a σR sh r : Ty S} {Γ : List (Ty S)}
    {arm : Comp O I (a :: σR :: Γ) (.prod r σR)} (h : compNB K arm = true) :
    compNB (K + 20) (shadowArmC (sh := sh) arm) = true := by
  have := Nat.le_of_ble_eq_true h
  exact Nat.ble_eq_true_of_le (by simp only [shadowArmC, compNodes, exprNodes, compNodes_rename]; omega)

theorem compNB_shadowFstC {K : Nat} {σR sh r : Ty S} {Γ : List (Ty S)}
    {c : Comp O I (σR :: Γ) r} (h : compNB K c = true) :
    compNB (K + 10) (shadowFstC (sh := sh) c) = true := by
  have := Nat.le_of_ble_eq_true h
  exact Nat.ble_eq_true_of_le (by simp only [shadowFstC, compNodes, exprNodes, compNodes_rename]; omega)

theorem compNB_shadowInitC {K K0 : Nat} {u σR sh : Ty S} {Γ : List (Ty S)}
    {c : Comp O I Γ (.prod u σR)} {sh0 : Expr O (.prod u σR :: Γ) sh}
    (h : compNB K c = true) (h0 : exprNB K0 sh0 = true) :
    compNB (K + K0 + 10) (shadowInitC c sh0) = true := by
  have := Nat.le_of_ble_eq_true h; have := Nat.le_of_ble_eq_true h0
  exact Nat.ble_eq_true_of_le (by simp only [shadowInitC, compNodes, exprNodes]; omega)

theorem compNB_shadowBindC {K1 K2 : Nat} {a σR sh t r : Ty S} {Γ : List (Ty S)}
    {pre : Comp O I (a :: σR :: sh :: Γ) (.prod t sh)}
    {post : Comp O I (t :: a :: σR :: Γ) (.prod r σR)}
    (h1 : compNB K1 pre = true) (h2 : compNB K2 post = true) :
    compNB (K1 + K2 + 30) (shadowBindC pre post) = true := by
  have := Nat.le_of_ble_eq_true h1; have := Nat.le_of_ble_eq_true h2
  exact Nat.ble_eq_true_of_le (by simp only [shadowBindC, compNodes, exprNodes, compNodes_rename]; omega)

theorem compNB_shadowBind2C {K1 K2 K3 : Nat} {a σR sh t r₁ r : Ty S} {Γ : List (Ty S)}
    {pre : Comp O I (a :: σR :: sh :: Γ) (.prod t sh)}
    {post1 : Comp O I (t :: a :: σR :: Γ) r₁}
    {post2 : Comp O I (r₁ :: a :: σR :: Γ) (.prod r σR)}
    (h1 : compNB K1 pre = true) (h2 : compNB K2 post1 = true) (h3 : compNB K3 post2 = true) :
    compNB (K1 + K2 + K3 + 30) (shadowBind2C pre post1 post2) = true := by
  have := Nat.le_of_ble_eq_true h1; have := Nat.le_of_ble_eq_true h2; have := Nat.le_of_ble_eq_true h3
  exact Nat.ble_eq_true_of_le (by simp only [shadowBind2C, compNodes, exprNodes, compNodes_rename]; omega)

end ShadowAndDispatch

private theorem compNB_liftAux {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {K Ke : Nat} {a r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {e : Expr pqAtomicOps Γ a} {c : Comp pqAtomicOps I [a] r}
    (he : exprNB Ke e = true) (hc : compNB K c = true)
    (ξ : ∀ {u}, Var [a] u → Var (a :: Γ) u) :
    compNB (K + Ke + 5) (.bind (.ret e) (Computational.Proofs.SignalPqxdh.AtomicLift.compRename ξ c)) = true :=
  compNB_mono (K := (Ke + 1) + K + 1) (by omega)
    (compNB_bind (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true he; dsimp only [compNodes]; omega))
      (Eq.trans (compNB_rename K c ξ) hc))

theorem compNB_liftAuthPrim1 {K Ke : Nat} {a r : Ty pqSig}
    {c : Comp pqxdhOps pqPrimIface [a] r} {Γ : List (Ty pqAtomicSig)}
    {e : Expr pqAtomicOps Γ (embedTy a)}
    (he : exprNB Ke e = true) (hc : compNB K (mapComp tlAuthPrim c) = true) :
    compNB (K + Ke + 5) (liftAuthPrim1 c e) = true := compNB_liftAux he hc _

theorem compNB_liftPrfMk1 {K Ke : Nat} {a r : Ty pqSig}
    {c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface [a] r}
    {Γ : List (Ty pqAtomicSig)} {e : Expr pqAtomicOps Γ (embedTy a)}
    (he : exprNB Ke e = true) (hc : compNB K (mapComp tlPrfMk c) = true) :
    compNB (K + Ke + 5) (liftPrfMk1 c e) = true := compNB_liftAux he hc _

theorem compNB_liftPrfHmac1 {K Ke : Nat} {a r : Ty pqSig}
    {c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface [a] r}
    {Γ : List (Ty pqAtomicSig)} {e : Expr pqAtomicOps Γ (embedTy a)}
    (he : exprNB Ke e = true) (hc : compNB K (mapComp tlPrfHmac c) = true) :
    compNB (K + Ke + 5) (liftPrfHmac1 c e) = true := compNB_liftAux he hc _

theorem compNB_dispatchAuthQ {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (Ks Ko : Nat) {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}
    {qE : Expr pqAtomicOps Γ authQueryAtomicTy}
    {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12}
    (hq : exprNB 10 qE = true)
    (h1 : compNB Ks a1 = true) (h2 : compNB Ks a2 = true)
    (h3 : compNB Ks a3 = true) (h4 : compNB Ks a4 = true)
    (h5 : compNB Ko a5 = true) (h6 : compNB Ko a6 = true)
    (h7 : compNB Ko a7 = true) (h8 : compNB Ko a8 = true)
    (h9 : compNB Ks a9 = true) (h10 : compNB Ks a10 = true)
    (h11 : compNB Ks a11 = true) (h12 : compNB Ks a12 = true) :
    compNB (8 * Ks + 4 * Ko + 35)
      (dispatchAuthQ (I := I) (out := out) qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) = true := by
  have := Nat.le_of_ble_eq_true hq; have := Nat.le_of_ble_eq_true h1
  have := Nat.le_of_ble_eq_true h2; have := Nat.le_of_ble_eq_true h3
  have := Nat.le_of_ble_eq_true h4; have := Nat.le_of_ble_eq_true h5
  have := Nat.le_of_ble_eq_true h6; have := Nat.le_of_ble_eq_true h7
  have := Nat.le_of_ble_eq_true h8; have := Nat.le_of_ble_eq_true h9
  have := Nat.le_of_ble_eq_true h10; have := Nat.le_of_ble_eq_true h11
  have := Nat.le_of_ble_eq_true h12
  exact Nat.ble_eq_true_of_le (by simp only [dispatchAuthQ, compNodes, exprNodes, Expr.v0, compNodes_rename]; omega)

theorem a1s2H_init_nb (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compNB 2000 (a1s2KindProgH S b).init = true := by nb_rfl

theorem a1s2H_handle_nb (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compNB (8 * 6000 + 4 * 25000 + 35) (a1s2KindProgH S b).handle = true := by
  show compNB (8 * 6000 + 4 * 25000 + 35) (a1s2KindHandleH S b) = true
  refine compNB_dispatchAuthQ 6000 25000 rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals nb_rfl

theorem a1s2H_finish_nb (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compNB 2000 (a1s2KindProgH S b).finish = true := by nb_rfl

theorem a1g2H_init_nb (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compNB 2000 (a1g2KindProgH S b).init = true := by
  simp only [a1g2KindProgH, a1g2KindInit,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.a1g2InitDsl,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.fgInit2Dsl,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sampleRole2C,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sampleSpkPair2C,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bernoulliRatioC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV]
  repeat' split
  all_goals nb_rfl

theorem a1g2H_handle_nb (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compNB (8 * 6000 + 4 * 25000 + 35) (a1g2KindProgH S b).handle = true := by
  show compNB (8 * 6000 + 4 * 25000 + 35) (a1g2KindHandleH S b) = true
  refine compNB_dispatchAuthQ 6000 25000 rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals nb_rfl

theorem a1g2H_finish_nb (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compNB 2000 (a1g2KindProgH S b).finish = true := by nb_rfl

local macro "nb_disp12" ks:term "," ko:term "," out:tacticSeq "," m1:tacticSeq "," m2:tacticSeq : tactic => `(tactic| (
  refine compNB_dispatchAuthQ $ks $ko rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · $out
  · $out
  · $out
  · $out
  · $m1
  · $m1
  · $m2
  · $m2
  · $out
  · $out
  · $out
  · $out))

local macro "nb_disp_shadow" ko:term "," mid:tacticSeq : tactic => `(tactic|
  nb_disp12 6000, $ko, exact compNB_shadowArmC (K := 5980) (by nb_rfl), $mid, $mid)

theorem ckH_init_nb (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compNB (1000 + 10 + 10) (prfCk1KeyKindProgH S b).init = true := by
  simp only [prfCk1KeyKindProgH]; exact compNB_shadowInitC (by nb_rfl) rfl

theorem ckH_finish_nb (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compNB (1000 + 10) (prfCk1KeyKindProgH S b).finish = true := by
  simp only [prfCk1KeyKindProgH]; exact compNB_shadowFstC (by nb_rfl)

theorem ckH_handle_nb (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compNB (8 * 6000 + 4 * 36000 + 35) (prfCk1KeyKindProgH S b).handle = true := by
  simp only [prfCk1KeyKindProgH, prfCkKindHandleC]
  nb_disp_shadow 36000,
    exact compNB_shadowBind2C (K1 := 30970) (K2 := 4000) (K3 := 1000)
      (compNB_liftAuthPrim1 (K := 30935) (Ke := 30) (by nb_rfl) (by nb_rfl)) (by nb_rfl) (by nb_rfl)

theorem mkH_init_nb (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compNB (1000 + 10 + 10) (prfMsgKeys1KeyKindProgH S b).init = true := by
  simp only [prfMsgKeys1KeyKindProgH]; exact compNB_shadowInitC (by nb_rfl) rfl

theorem mkH_finish_nb (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compNB (1000 + 10) (prfMsgKeys1KeyKindProgH S b).finish = true := by
  simp only [prfMsgKeys1KeyKindProgH]; exact compNB_shadowFstC (by nb_rfl)

theorem mkH_handle_nb (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compNB (8 * 6000 + 4 * 50000 + 35) (prfMsgKeys1KeyKindProgH S b).handle = true := by
  simp only [prfMsgKeys1KeyKindProgH, prfMkKindHandleC]
  nb_disp_shadow 50000,
    exact compNB_shadowBindC (K1 := 45970) (K2 := 4000)
      (compNB_liftPrfMk1 (K := 45935) (Ke := 30) (by nb_rfl) (by nb_rfl)) (by nb_rfl)

theorem hmH_init_nb (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compNB (1000 + 10 + 10) (prfHmac1KeyKindProgH S b).init = true := by
  simp only [prfHmac1KeyKindProgH]; exact compNB_shadowInitC (by nb_rfl) rfl

theorem hmH_finish_nb (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compNB (1000 + 10) (prfHmac1KeyKindProgH S b).finish = true := by
  simp only [prfHmac1KeyKindProgH]; exact compNB_shadowFstC (by nb_rfl)

theorem hmH_handle_nb (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compNB (8 * 6000 + 4 * 36000 + 35) (prfHmac1KeyKindProgH S b).handle = true := by
  simp only [prfHmac1KeyKindProgH, prfHmacKindHandleC]
  nb_disp_shadow 36000,
    exact compNB_shadowBindC (K1 := 31970) (K2 := 4000)
      (compNB_liftPrfHmac1 (K := 31935) (Ke := 30) (by nb_rfl) (by nb_rfl)) (by nb_rfl)

end Computational.Proofs.WordRAM.Compile.PqMFNodesAuth1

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
  compNodes_mapSamp_le compNodes_rename exprNodes_rename exprNodes_mapExpr compNB_bind compNB_caseOpt
  compNB_caseSum compNB_iteG compNB_mono compNB_rename compNB_ret legMapNodes legMapNB
  compNB_mapComp_tlAuthPrim compNB_mapComp_tlPrfMk compNB_mapComp_tlPrfHmac
  compNB_mapComp_tlAuthSigDdh legMapNodes_liftGdhComp)
open Computational.Proofs.SignalPqxdh.AtomicLift (AtomicIface embedTy mapComp tlAuthPrim tlPrfMk
  tlPrfHmac tlAuthSigDdh)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH
  (shadowArmC shadowFstC shadowInitC shadowBindC shadowBind2C)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  dispatchAuthQ authQueryAtomicTy aNoneAtomicE aDrKeyAtomicE aRootKdfAtomicE liftExpr1 liftExpr2
  baseRoCacheE baseRootRoCacheE fixedRoCacheE fixedRootRoCacheE fixedHasWonE baseSetRoCacheE
  baseSetRootRoCacheE fixedSetRoCacheE fixedSetRootRoCacheE roShadowStepC roRootShadowStepC
  roBaseShadowArmC roRootBaseShadowArmC roFixedShadowArmC roRootFixedShadowArmC syncRoHeadB192C
  syncRoHeadPair32C syncRoBothC syncBaseShadowRespC syncFixedShadowRespC emptyRoBothAvlE
  listHeadOptE initPrin1KeyFixedKB corruptFixedKB genSpkFixedKB genOpkFixedKB registerFixedKB)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (prfCk1KeyKindProgH prfMsgKeys1KeyKindProgH prfHmac1KeyKindProgH
   prfCkKindInitC prfCkKindHandleC prfCkKindFinishC ckBaseArmC ckRebuildE
   prfMkKindInitC prfMkKindHandleC prfMkKindFinishC mkBaseArmC mkRebuildE
   prfHmacKindInitC prfHmacKindHandleC prfHmacKindFinishC hmBaseArmC hmRebuildE
   liftAuthPrim1 liftPrfMk1 liftPrfHmac1)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK
  (a1g2KindFinish a1g2KindInit a1s2KindInit a1s2KindFinish a1g2ShadowStTy a1s2ShadowStTy
   a1gHaltGuard2E a1gWrapCoreArm a1sCaseAPa2AtomicE a1sDelegateCoreArm a1sIsFrozenE a1sPutSimSigBE
   a1sSimAtomicE a1sSigBAtomicE a1sWrapNonSendArm a1gArm_corrupt a1gArm_genOPK a1gArm_initPrin
   a1gArm_recv a1gArm_registerKey a1gArm_revealDh a1gArm_roQuery a1sArm_corrupt a1sArm_genOPK
   a1sArm_initPrin a1sArm_recv a1sArm_registerKey a1sArm_revealDh a1sArm_roQuery auxPutSessSliceE
   auxSessSliceE emptyFgAuthShadowAuxE fgAuxMkE auxFgSessE auxFgCtrE auxFgRoAvlE auxFgRootSessE
   auxFgRootCtrE auxFgRootRoAvlE auxRawAvlE fgCoreArm_corrupt fgCoreArm_genOPK fgCoreArm_initPrin
   fgCoreArm_recv fgCoreArm_registerKey fgCoreArm_revealDh fgCoreArm_roQuery liftCs0 liftCs1
   liftGdh0 liftGdh1 simPrependFgAndLogE simPrependLogE simPrependRawAndLogE simPrependRootE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH
  (a1s2KindProgH a1g2KindProgH a1s2KindHandleH a1g2KindHandleH a1gArm_genSPKH a1gArm_roRootQueryH
   a1gArm_sendH a1sArm_genSPKH a1sArm_roRootQueryH a1sArm_sendH fgCoreArm_genSPKH
   fgCoreArm_roRootQueryH fgCoreArm_sendH roRootBoth32E)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs
  (avlInsertAtPathC avlSearchB192C avlSearchPair32C)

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

theorem compNB_liftAuthPrim1 {K Ke : Nat} {a r : Ty pqSig} {c : Comp pqxdhOps pqPrimIface [a] r}
    {Γ : List (Ty pqAtomicSig)} {e : Expr pqAtomicOps Γ (embedTy a)}
    (he : exprNB Ke e = true) (hc : compNB K (mapComp tlAuthPrim c) = true) :
    compNB (K + Ke + 5) (liftAuthPrim1 c e) = true := compNB_liftAux he hc _
theorem compNB_liftPrfMk1 {K Ke : Nat} {a r : Ty pqSig} {c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface [a] r}
    {Γ : List (Ty pqAtomicSig)} {e : Expr pqAtomicOps Γ (embedTy a)}
    (he : exprNB Ke e = true) (hc : compNB K (mapComp tlPrfMk c) = true) :
    compNB (K + Ke + 5) (liftPrfMk1 c e) = true := compNB_liftAux he hc _
theorem compNB_liftPrfHmac1 {K Ke : Nat} {a r : Ty pqSig} {c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface [a] r}
    {Γ : List (Ty pqAtomicSig)} {e : Expr pqAtomicOps Γ (embedTy a)}
    (he : exprNB Ke e = true) (hc : compNB K (mapComp tlPrfHmac c) = true) :
    compNB (K + Ke + 5) (liftPrfHmac1 c e) = true := compNB_liftAux he hc _
theorem compNB_liftAuthPrim1_leg {K Ke : Nat} {a r : Ty pqSig} {c : Comp pqxdhOps pqPrimIface [a] r}
    {Γ : List (Ty pqAtomicSig)} {e : Expr pqAtomicOps Γ (embedTy a)}
    (he : exprNB Ke e = true) (hc : legMapNB K c = true) :
    compNB (K + Ke + 5) (liftAuthPrim1 c e) = true := compNB_liftAuthPrim1 he (compNB_mapComp_tlAuthPrim hc)
theorem compNB_liftPrfMk1_leg {K Ke : Nat} {a r : Ty pqSig} {c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface [a] r}
    {Γ : List (Ty pqAtomicSig)} {e : Expr pqAtomicOps Γ (embedTy a)}
    (he : exprNB Ke e = true) (hc : legMapNB K c = true) :
    compNB (K + Ke + 5) (liftPrfMk1 c e) = true := compNB_liftPrfMk1 he (compNB_mapComp_tlPrfMk hc)
theorem compNB_liftPrfHmac1_leg {K Ke : Nat} {a r : Ty pqSig} {c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface [a] r}
    {Γ : List (Ty pqAtomicSig)} {e : Expr pqAtomicOps Γ (embedTy a)}
    (he : exprNB Ke e = true) (hc : legMapNB K c = true) :
    compNB (K + Ke + 5) (liftPrfHmac1 c e) = true := compNB_liftPrfHmac1 he (compNB_mapComp_tlPrfHmac hc)
theorem compNB_liftCs0 {K : Nat} {out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    {c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface [] out}
    (hc : legMapNB K c = true) : compNB K (liftCs0 (Γ := Γ) c) = true :=
  (compNB_rename K _ _).trans (compNB_mapComp_tlAuthSigDdh hc)
theorem compNB_liftCs1 {K Ke : Nat} {a out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    {c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface [a] out}
    {e : Expr pqAtomicOps Γ (embedTy a)} (he : exprNB Ke e = true) (hc : legMapNB K c = true) :
    compNB (K + Ke + 5) (liftCs1 c e) = true := compNB_liftAux he (compNB_mapComp_tlAuthSigDdh hc) _
theorem compNB_liftGdh0 {K : Nat} {out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    {c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface [] out}
    (hc : legMapNB K c = true) : compNB K (liftGdh0 (Γ := Γ) c) = true :=
  compNB_liftCs0 (by simp only [legMapNB, legMapNodes_liftGdhComp]; exact hc)
theorem compNB_liftGdh1 {K Ke : Nat} {a out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    {c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface [a] out}
    {e : Expr pqAtomicOps Γ (embedTy a)} (he : exprNB Ke e = true) (hc : legMapNB K c = true) :
    compNB (K + Ke + 5) (liftGdh1 c e) = true :=
  compNB_liftCs1 he (by simp only [legMapNB, legMapNodes_liftGdhComp]; exact hc)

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

section AuthGapDhHelpers

private theorem exprNodes_liftExpr1 {a b : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqxdhOps [a] b) (argE : Expr pqAtomicOps Γ (embedTy a)) :
    exprNodes (liftExpr1 e argE) = 1 + exprNodes argE + exprNodes e := by
  simp only [liftExpr1, exprNodes, exprNodes_rename, exprNodes_mapExpr]

private theorem exprNodes_liftExpr2 {a b c : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqxdhOps [a, b] c) (arg0 : Expr pqAtomicOps Γ (embedTy a))
    (arg1 : Expr pqAtomicOps Γ (embedTy b)) :
    exprNodes (liftExpr2 e arg0 arg1) = 2 + exprNodes arg0 + exprNodes arg1 + exprNodes e := by
  simp only [liftExpr2, exprNodes, exprNodes_rename, exprNodes_mapExpr]; omega

private theorem exprNodes_liftExpr1_le {a b : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    {e : Expr pqxdhOps [a] b} {argE : Expr pqAtomicOps Γ (embedTy a)} {K : Nat}
    (he : exprNB K e = true) : exprNodes (liftExpr1 e argE) ≤ exprNodes argE + (K + 1) := by
  rw [exprNodes_liftExpr1]; have := Nat.le_of_ble_eq_true he; omega

private theorem exprNodes_liftExpr2_le {a b c : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    {e : Expr pqxdhOps [a, b] c} {arg0 : Expr pqAtomicOps Γ (embedTy a)}
    {arg1 : Expr pqAtomicOps Γ (embedTy b)} {K : Nat}
    (he : exprNB K e = true) : exprNodes (liftExpr2 e arg0 arg1) ≤ exprNodes arg0 + exprNodes arg1 + (K + 2) := by
  rw [exprNodes_liftExpr2]; have := Nat.le_of_ble_eq_true he; omega

private theorem exprNodes_a1gHaltGuard2E_le (K_on : Nat) {Γ : List (Ty pqAtomicSig)}
    (paE : Expr pqAtomicOps Γ _) (simE : Expr pqAtomicOps Γ _) :
    exprNodes (a1gHaltGuard2E K_on paE simE) ≤ exprNodes paE + exprNodes simE + 60 := by
  unfold a1gHaltGuard2E; exact exprNodes_liftExpr2_le (K := 58) (by nb_rfl)

private theorem exprNodes_a1sIsFrozenE_le {Γ : List (Ty pqAtomicSig)} (sE : Expr pqAtomicOps Γ _) :
    exprNodes (a1sIsFrozenE sE) ≤ exprNodes sE + 15 := by
  unfold a1sIsFrozenE; exact exprNodes_liftExpr1_le (K := 14) (by nb_rfl)

private theorem exprNodes_a1sCaseAPa2AtomicE_le {Γ : List (Ty pqAtomicSig)} (sE : Expr pqAtomicOps Γ _) :
    exprNodes (a1sCaseAPa2AtomicE sE) ≤ exprNodes sE + 30 := by
  unfold a1sCaseAPa2AtomicE; exact exprNodes_liftExpr1_le (K := 29) (by nb_rfl)

private theorem exprNodes_a1sPutSimSigBE_le {Γ : List (Ty pqAtomicSig)}
    (sE : Expr pqAtomicOps Γ _) (pE : Expr pqAtomicOps Γ _) :
    exprNodes (a1sPutSimSigBE sE pE) ≤ exprNodes sE + exprNodes pE + 50 := by
  unfold a1sPutSimSigBE; exact exprNodes_liftExpr2_le (K := 48) (by nb_rfl)

theorem compNB_a1gWrapCoreArm {K Ks : Nat} (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    {stE : Expr pqAtomicOps Γ a1g2ShadowStTy} {core : Comp pqAtomicOps _ Γ _}
    (hs : exprNB Ks stE = true) (hc : compNB K core = true) :
    compNB (K + 4 * Ks + 120) (a1gWrapCoreArm F stE core) = true := by
  have hst := Nat.le_of_ble_eq_true hs; have hco := Nat.le_of_ble_eq_true hc
  have hG := exprNodes_a1gHaltGuard2E_le F.K_on (.fst (.fst (.fst stE))) (.snd (.fst (.fst stE)))
  exact Nat.ble_eq_true_of_le (by
    simp only [a1gWrapCoreArm, aNoneAtomicE, compNodes, exprNodes, Expr.v0, Expr.v1, compNodes_rename] at hG ⊢
    omega)

theorem compNB_a1sDelegateCoreArm {K Ks : Nat} (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    {stE : Expr pqAtomicOps Γ a1s2ShadowStTy} {core : Comp pqAtomicOps _ Γ _}
    (hs : exprNB Ks stE = true) (hc : compNB K core = true) :
    compNB (K + 4 * Ks + 200) (a1sDelegateCoreArm F stE core) = true := by
  have hst := Nat.le_of_ble_eq_true hs
  unfold a1sDelegateCoreArm
  refine compNB_mono (K := (2 * Ks + 95) + (Ks + 10) + ((Ks + 3) + (K + 78 + 1) + 1) + 1) (by omega)
    (compNB_iteG (K0 := 2 * Ks + 95) (K1 := Ks + 10) (K2 := (Ks + 3) + (K + 78 + 1) + 1) ?_ ?_ ?_)
  · exact Nat.ble_eq_true_of_le (by
      have hP := exprNodes_a1sCaseAPa2AtomicE_le (.fst stE)
      have hG := exprNodes_a1gHaltGuard2E_le F.K_on (a1sCaseAPa2AtomicE (.fst stE)) (a1sSimAtomicE (.fst stE))
      simp only [a1sSimAtomicE, exprNodes] at hP hG ⊢; omega)
  · exact compNB_mono (K := (Ks + 9) + 1) (by omega) (compNB_ret (Nat.ble_eq_true_of_le (by
      simp only [aNoneAtomicE, exprNodes]; omega)))
  · refine compNB_bind (K1 := Ks + 3) (K2 := K + 78 + 1) ?_ (compNB_bind (K1 := K) (K2 := 78) ?_ ?_)
    · exact compNB_mono (K := (Ks + 2) + 1) (by omega) (compNB_ret (Nat.ble_eq_true_of_le (by
        simp only [exprNodes]; omega)))
    · exact (compNB_rename K core _).trans hc
    · exact compNB_mono (K := 77 + 1) (by omega) (compNB_ret (by
        simp only [exprNB, a1sPutSimSigBE, exprNodes, exprNodes_liftExpr2, Expr.v0, Expr.v1]; nb_rfl))

theorem compNB_a1sWrapNonSendArm {K Ks : Nat} (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    {stE : Expr pqAtomicOps Γ a1s2ShadowStTy} {core : Comp pqAtomicOps _ Γ _}
    (hs : exprNB Ks stE = true) (hc : compNB K core = true) :
    compNB (K + 6 * Ks + 230) (a1sWrapNonSendArm F stE core) = true := by
  have hst := Nat.le_of_ble_eq_true hs
  have hF := exprNodes_a1sIsFrozenE_le (.fst stE)
  have hD := Nat.le_of_ble_eq_true (compNB_a1sDelegateCoreArm F hs hc)
  exact Nat.ble_eq_true_of_le (by
    simp only [a1sWrapNonSendArm, aNoneAtomicE, compNodes, exprNodes] at hF ⊢
    omega)

private theorem compNB_avlSearchB192C {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (cap : Nat) {Γ : List (Ty pqAtomicSig)} {V : Ty pqAtomicSig}
    {tblE : Expr pqAtomicOps Γ _} {keyE : Expr pqAtomicOps Γ _}
    (ht : exprNB 30 tblE = true) (hk : exprNB 30 keyE = true) :
    compNB 500 (avlSearchB192C (I := I) (V := V) cap tblE keyE) = true := by
  unfold avlSearchB192C
  exact compNB_mono (K := (61 + 1) + 430 + 1) (by omega)
    (compNB_bind (compNB_ret (Nat.ble_eq_true_of_le (by
      have := Nat.le_of_ble_eq_true ht; have := Nat.le_of_ble_eq_true hk
      dsimp only [exprNodes]; omega))) (by nb_rfl))

private theorem compNB_avlSearchPair32C {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (cap : Nat) {Γ : List (Ty pqAtomicSig)} {V : Ty pqAtomicSig}
    {tblE : Expr pqAtomicOps Γ _} {keyE : Expr pqAtomicOps Γ _}
    (ht : exprNB 30 tblE = true) (hk : exprNB 30 keyE = true) :
    compNB 500 (avlSearchPair32C (I := I) (V := V) cap tblE keyE) = true := by
  unfold avlSearchPair32C
  exact compNB_mono (K := (61 + 1) + 430 + 1) (by omega)
    (compNB_bind (compNB_ret (Nat.ble_eq_true_of_le (by
      have := Nat.le_of_ble_eq_true ht; have := Nat.le_of_ble_eq_true hk
      dsimp only [exprNodes]; omega))) (by nb_rfl))

private theorem compNB_avlInsertAtPathC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (cap : Nat) {Γ : List (Ty pqAtomicSig)} {K V : Ty pqAtomicSig}
    {tblE : Expr pqAtomicOps Γ _} {pathE : Expr pqAtomicOps Γ _}
    {keyE : Expr pqAtomicOps Γ _} {valE : Expr pqAtomicOps Γ _}
    (ht : exprNB 30 tblE = true) (hp : exprNB 30 pathE = true)
    (hk : exprNB 30 keyE = true) (hv : exprNB 30 valE = true) :
    compNB 1000 (avlInsertAtPathC (I := I) (K := K) (V := V) cap tblE pathE keyE valE) = true := by
  unfold avlInsertAtPathC
  exact compNB_mono (K := (123 + 1) + 870 + 1) (by omega)
    (compNB_bind (compNB_ret (Nat.ble_eq_true_of_le (by
      have := Nat.le_of_ble_eq_true ht; have := Nat.le_of_ble_eq_true hp
      have := Nat.le_of_ble_eq_true hk; have := Nat.le_of_ble_eq_true hv
      dsimp only [exprNodes]; omega))) (by nb_rfl))

private theorem compNB_fgCoreArm_initPrin (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    {paE simE sigBE auxE uE}
    (hp : exprNB 40 paE = true) (hs : exprNB 10 simE = true) (hb : exprNB 10 sigBE = true)
    (ha : exprNB 10 auxE = true) (hu : exprNB 10 uE = true) :
    compNB 5000 (fgCoreArm_initPrin F (Γ := Γ) paE simE sigBE auxE uE) = true := by
  unfold fgCoreArm_initPrin
  refine compNB_mono (K := 30 + ((4800 + 80 + 5) + 20 + 1) + 1) (by omega)
    (compNB_bind ?_ (compNB_bind ?_ ?_))
  · exact compNB_mono (K := 29 + 1) (by omega) (compNB_ret (Nat.ble_eq_true_of_le (by
      have := Nat.le_of_ble_eq_true hb; have := Nat.le_of_ble_eq_true ha; simp only [exprNodes]; omega)))
  · refine compNB_liftGdh1 (K := 4800) (Ke := 80) ?_ (by nb_rfl)
    exact Nat.ble_eq_true_of_le (by
      have := Nat.le_of_ble_eq_true hp; have := Nat.le_of_ble_eq_true hs; have := Nat.le_of_ble_eq_true hu
      simp only [exprNodes, exprNodes_rename]; omega)
  · exact compNB_mono (K := 19 + 1) (by omega) (compNB_ret (by nb_rfl))

private theorem compNB_fgCoreArm_corrupt (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    {simE sigBE auxE uE}
    (hs : exprNB 10 simE = true) (hb : exprNB 10 sigBE = true)
    (ha : exprNB 10 auxE = true) (hu : exprNB 10 uE = true) :
    compNB 5000 (fgCoreArm_corrupt F (Γ := Γ) simE sigBE auxE uE) = true := by
  unfold fgCoreArm_corrupt
  refine compNB_mono (K := 30 + ((4800 + 40 + 5) + 20 + 1) + 1) (by omega)
    (compNB_bind ?_ (compNB_bind ?_ ?_))
  · exact compNB_mono (K := 29 + 1) (by omega) (compNB_ret (Nat.ble_eq_true_of_le (by
      have := Nat.le_of_ble_eq_true hb; have := Nat.le_of_ble_eq_true ha; simp only [exprNodes]; omega)))
  · refine compNB_liftGdh1 (K := 4800) (Ke := 40) ?_ (by nb_rfl)
    exact Nat.ble_eq_true_of_le (by
      have := Nat.le_of_ble_eq_true hs; have := Nat.le_of_ble_eq_true hu
      simp only [exprNodes, exprNodes_rename]; omega)
  · exact compNB_mono (K := 19 + 1) (by omega) (compNB_ret (by nb_rfl))

private theorem compNB_fgCoreArm_genSPKH (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    {paE simE sigBE auxE xE}
    (hp : exprNB 40 paE = true) (hs : exprNB 10 simE = true) (hb : exprNB 10 sigBE = true)
    (ha : exprNB 10 auxE = true) (hx : exprNB 10 xE = true) :
    compNB 5000 (fgCoreArm_genSPKH F (Γ := Γ) paE simE sigBE auxE xE) = true := by
  unfold fgCoreArm_genSPKH
  refine compNB_mono (K := 20 + ((4800 + 90 + 5) + 20 + 1) + 1) (by omega)
    (compNB_bind ?_ (compNB_bind ?_ ?_))
  · exact compNB_mono (K := 19 + 1) (by omega) (compNB_ret (Nat.ble_eq_true_of_le (by
      have := Nat.le_of_ble_eq_true ha; omega)))
  · refine compNB_liftCs1 (K := 4800) (Ke := 90) ?_ (by nb_rfl)
    exact Nat.ble_eq_true_of_le (by
      have := Nat.le_of_ble_eq_true hp; have := Nat.le_of_ble_eq_true hs
      have := Nat.le_of_ble_eq_true hb; have := Nat.le_of_ble_eq_true hx
      simp only [exprNodes, exprNodes_rename]; omega)
  · exact compNB_mono (K := 19 + 1) (by omega) (compNB_ret (by nb_rfl))

private theorem compNB_fgCoreArm_genOPK (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    {simE sigBE auxE xE}
    (hs : exprNB 10 simE = true) (hb : exprNB 10 sigBE = true)
    (ha : exprNB 10 auxE = true) (hx : exprNB 10 xE = true) :
    compNB 5000 (fgCoreArm_genOPK F (Γ := Γ) simE sigBE auxE xE) = true := by
  unfold fgCoreArm_genOPK
  refine compNB_mono (K := 30 + ((4800 + 40 + 5) + 20 + 1) + 1) (by omega)
    (compNB_bind ?_ (compNB_bind ?_ ?_))
  · exact compNB_mono (K := 29 + 1) (by omega) (compNB_ret (Nat.ble_eq_true_of_le (by
      have := Nat.le_of_ble_eq_true hb; have := Nat.le_of_ble_eq_true ha; simp only [exprNodes]; omega)))
  · refine compNB_liftGdh1 (K := 4800) (Ke := 40) ?_ (by nb_rfl)
    exact Nat.ble_eq_true_of_le (by
      have := Nat.le_of_ble_eq_true hs; have := Nat.le_of_ble_eq_true hx
      simp only [exprNodes, exprNodes_rename]; omega)
  · exact compNB_mono (K := 19 + 1) (by omega) (compNB_ret (by nb_rfl))

private theorem compNB_fgCoreArm_sendH (S : SignalPqxdh.Setup) (F : AuthKindFuels) (opk : Bool)
    {Γ : List (Ty pqAtomicSig)} {paE simE sigBE auxE xE}
    (hp : exprNB 40 paE = true) (hs : exprNB 10 simE = true) (hb : exprNB 10 sigBE = true)
    (ha : exprNB 10 auxE = true) (hx : exprNB 10 xE = true) :
    compNB 20000 (fgCoreArm_sendH S F opk (Γ := Γ) paE simE sigBE auxE xE) = true := by
  unfold fgCoreArm_sendH
  refine compNB_mono (K := 30 + ((19500 + 150 + 5) + 100 + 1) + 1) (by omega)
    (compNB_bind ?_ (compNB_bind ?_ ?_))
  · exact compNB_mono (K := 29 + 1) (by omega) (compNB_ret (Nat.ble_eq_true_of_le (by
      have := Nat.le_of_ble_eq_true hb; have := Nat.le_of_ble_eq_true ha; simp only [exprNodes]; omega)))
  · refine compNB_liftGdh1 (K := 19500) (Ke := 150) ?_ (by cases opk <;> nb_rfl)
    exact Nat.ble_eq_true_of_le (by
      have := Nat.le_of_ble_eq_true hp; have := Nat.le_of_ble_eq_true hs; have := Nat.le_of_ble_eq_true hx
      simp only [exprNodes, exprNodes_rename, auxSessSliceE, auxFgSessE, auxFgCtrE, auxFgRootSessE, auxFgRootCtrE, Expr.v0]; omega)
  · exact compNB_mono (K := 99 + 1) (by omega) (compNB_ret (by nb_rfl))

private theorem compNB_fgCoreArm_recv (S : SignalPqxdh.Setup) (F : AuthKindFuels) (opk : Bool)
    {Γ : List (Ty pqAtomicSig)} {simE sigBE auxE xE}
    (hs : exprNB 10 simE = true) (hb : exprNB 10 sigBE = true)
    (ha : exprNB 10 auxE = true) (hx : exprNB 10 xE = true) :
    compNB 20000 (fgCoreArm_recv S F opk (Γ := Γ) simE sigBE auxE xE) = true := by
  unfold fgCoreArm_recv
  refine compNB_mono (K := 30 + ((19500 + 100 + 5) + 100 + 1) + 1) (by omega)
    (compNB_bind ?_ (compNB_bind ?_ ?_))
  · exact compNB_mono (K := 29 + 1) (by omega) (compNB_ret (Nat.ble_eq_true_of_le (by
      have := Nat.le_of_ble_eq_true hb; have := Nat.le_of_ble_eq_true ha; simp only [exprNodes]; omega)))
  · refine compNB_liftGdh1 (K := 19500) (Ke := 100) ?_ (by cases opk <;> nb_rfl)
    exact Nat.ble_eq_true_of_le (by
      have := Nat.le_of_ble_eq_true hs; have := Nat.le_of_ble_eq_true hx
      simp only [exprNodes, exprNodes_rename, auxSessSliceE, auxFgSessE, auxFgCtrE, auxFgRootSessE, auxFgRootCtrE, Expr.v0]; omega)
  · exact compNB_mono (K := 99 + 1) (by omega) (compNB_ret (by nb_rfl))

private theorem compNB_fgCoreArm_roQuery (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    {simE sigBE auxE secE}
    (hs : exprNB 10 simE = true) (hb : exprNB 10 sigBE = true)
    (ha : exprNB 10 auxE = true) (he : exprNB 10 secE = true) :
    compNB 5000 (fgCoreArm_roQuery F (Γ := Γ) simE sigBE auxE secE) = true := by
  unfold fgCoreArm_roQuery
  refine compNB_mono (K := 60 + 4900 + 1) (by omega) (compNB_bind ?_ ?_)
  · exact compNB_mono (K := 59 + 1) (by omega) (compNB_ret (Nat.ble_eq_true_of_le (by
      have := Nat.le_of_ble_eq_true hs; have := Nat.le_of_ble_eq_true hb
      have := Nat.le_of_ble_eq_true ha; have := Nat.le_of_ble_eq_true he; simp only [exprNodes]; omega)))
  · refine compNB_mono (K := (300 + 20 + 5) + 4550 + 1) (by omega)
      (compNB_bind (compNB_liftGdh1 (K := 300) (Ke := 20) (by nb_rfl) (by nb_rfl)) ?_)
    refine compNB_mono (K := 1 + 1900 + 2620 + 1) (by omega) (compNB_caseOpt (K0 := 1) (by nb_rfl) ?_ ?_)
    · refine compNB_mono (K := 500 + 1390 + 1) (by omega)
        (compNB_bind (compNB_avlSearchB192C F.K_cap (by nb_rfl) (by nb_rfl)) ?_)
      refine compNB_mono (K := 5 + 1220 + 160 + 1) (by omega) (compNB_caseOpt (K0 := 5) (by nb_rfl) ?_ ?_)
      · refine compNB_mono (K := 30 + 1185 + 1) (by omega)
          (compNB_bind (compNB_liftGdh0 (K := 30) (by nb_rfl)) ?_)
        refine compNB_mono (K := 1000 + 180 + 1) (by omega)
          (compNB_bind (compNB_avlInsertAtPathC F.K_cap (by nb_rfl) (by nb_rfl) (by nb_rfl) (by nb_rfl)) ?_)
        exact compNB_mono (K := 179 + 1) (by omega) (compNB_ret (by
          simp only [exprNB, aDrKeyAtomicE, simPrependRawAndLogE, exprNodes, exprNodes_liftExpr1,
            exprNodes_liftExpr2, Expr.v0, Expr.v1, Expr.v4, fgAuxMkE, auxFgSessE, auxFgCtrE,
            auxFgRoAvlE, auxFgRootSessE, auxFgRootCtrE, auxFgRootRoAvlE]; nb_rfl))
      · exact compNB_mono (K := 159 + 1) (by omega) (compNB_ret (by
          simp only [exprNB, aDrKeyAtomicE, simPrependLogE, exprNodes, exprNodes_liftExpr1, exprNodes_liftExpr2, Expr.v0, Expr.v3]; nb_rfl))
    · refine compNB_mono (K := 500 + 2110 + 1) (by omega)
        (compNB_bind (compNB_avlSearchB192C F.K_cap (by nb_rfl) (by nb_rfl)) ?_)
      refine compNB_mono (K := (500 + 40 + 5) + 1560 + 1) (by omega)
        (compNB_bind (compNB_liftGdh1 (K := 500) (Ke := 40) (by nb_rfl) (by nb_rfl)) ?_)
      refine compNB_mono (K := 1 + 1415 + 135 + 1) (by omega) (compNB_caseOpt (K0 := 1) (by nb_rfl) ?_ ?_)
      · refine compNB_mono (K := 5 + 1275 + 130 + 1) (by omega) (compNB_caseOpt (K0 := 5) (by nb_rfl) ?_ ?_)
        · refine compNB_mono (K := 30 + 1240 + 1) (by omega)
            (compNB_bind (compNB_liftGdh0 (K := 30) (by nb_rfl)) ?_)
          refine compNB_mono (K := 1000 + 235 + 1) (by omega)
            (compNB_bind (compNB_avlInsertAtPathC F.K_cap (by nb_rfl) (by nb_rfl) (by nb_rfl) (by nb_rfl)) ?_)
          exact compNB_mono (K := 225 + 1) (by omega) (compNB_ret (by
            simp only [exprNB, aDrKeyAtomicE, simPrependFgAndLogE, exprNodes, exprNodes_liftExpr1,
              exprNodes_liftExpr2, Expr.v0, Expr.v1, Expr.v4, fgAuxMkE, auxFgSessE, auxFgCtrE,
              auxFgRootSessE, auxFgRootCtrE, auxFgRootRoAvlE, auxRawAvlE]; nb_rfl))
        · exact compNB_mono (K := 129 + 1) (by omega) (compNB_ret (by
            simp only [exprNB, aDrKeyAtomicE, simPrependLogE, exprNodes, exprNodes_liftExpr1, exprNodes_liftExpr2, Expr.v0, Expr.v5]; nb_rfl))
      · exact compNB_mono (K := 134 + 1) (by omega) (compNB_ret (by
          simp only [exprNB, aDrKeyAtomicE, simPrependLogE, exprNodes, exprNodes_liftExpr1, exprNodes_liftExpr2, Expr.v0, Expr.v5]; nb_rfl))

private theorem compNB_fgCoreArm_roRootQueryH (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    {simE sigBE auxE inpE}
    (hs : exprNB 10 simE = true) (hb : exprNB 10 sigBE = true)
    (ha : exprNB 10 auxE = true) (hi : exprNB 10 inpE = true) :
    compNB 5000 (fgCoreArm_roRootQueryH F (Γ := Γ) simE sigBE auxE inpE) = true := by
  unfold fgCoreArm_roRootQueryH
  refine compNB_mono (K := 70 + 4900 + 1) (by omega) (compNB_bind ?_ ?_)
  · exact compNB_mono (K := 69 + 1) (by omega) (compNB_ret (Nat.ble_eq_true_of_le (by
      have := Nat.le_of_ble_eq_true hs; have := Nat.le_of_ble_eq_true hb
      have := Nat.le_of_ble_eq_true ha; have := Nat.le_of_ble_eq_true hi; simp only [exprNodes, Expr.v0]; omega)))
  · refine compNB_mono (K := 500 + 4390 + 1) (by omega) (compNB_bind ?_ ?_)
    · exact compNB_mono (K := 30 + (400 + 20 + 5) + 10 + 1) (by omega)
        (compNB_iteG (K0 := 30) (K1 := 400 + 20 + 5) (K2 := 10) (by nb_rfl)
          (compNB_liftGdh1 (K := 400) (Ke := 20) (by nb_rfl) (by nb_rfl)) (by nb_rfl))
    · refine compNB_mono (K := 500 + 3880 + 1) (by omega)
        (compNB_bind (compNB_avlSearchPair32C F.K_cap (by nb_rfl) (by nb_rfl)) ?_)
      refine compNB_mono (K := 1000 + 2870 + 1) (by omega) (compNB_bind ?_ ?_)
      · exact compNB_mono (K := 30 + (800 + 50 + 5) + 5 + 1) (by omega)
          (compNB_iteG (K0 := 30) (K1 := 800 + 50 + 5) (K2 := 5) (by nb_rfl)
            (compNB_liftGdh1 (K := 800) (Ke := 50) (by nb_rfl) (by nb_rfl)) (by nb_rfl))
      · refine compNB_mono (K := 1 + 2750 + 100 + 1) (by omega) (compNB_caseOpt (K0 := 1) (by nb_rfl) ?_ ?_)
        · refine compNB_mono (K := 5 + 2600 + 100 + 1) (by omega) (compNB_caseOpt (K0 := 5) (by nb_rfl) ?_ ?_)
          · refine compNB_mono (K := 60 + 2500 + 1) (by omega) (compNB_bind (compNB_liftGdh0 (K := 60) (by nb_rfl)) ?_)
            refine compNB_mono (K := 1000 + 1400 + 1) (by omega)
              (compNB_bind (compNB_avlInsertAtPathC F.K_cap (by nb_rfl) (by nb_rfl) (by nb_rfl) (by nb_rfl)) ?_)
            exact compNB_mono (K := 300 + 1) (by omega) (compNB_ret (by
              simp only [exprNB, aRootKdfAtomicE, simPrependRootE, roRootBoth32E, exprNodes,
                exprNodes_liftExpr1, exprNodes_liftExpr2, Expr.v0, Expr.v1, Expr.v4, Expr.v5, fgAuxMkE,
                auxFgSessE, auxFgCtrE, auxFgRoAvlE, auxFgRootSessE, auxFgRootCtrE, auxRawAvlE]; nb_rfl))
          · exact compNB_mono (K := 99 + 1) (by omega) (compNB_ret (by
              simp only [exprNB, aRootKdfAtomicE, exprNodes, exprNodes_liftExpr1, Expr.v0, Expr.v4]; nb_rfl))
        · exact compNB_mono (K := 99 + 1) (by omega) (compNB_ret (by
            simp only [exprNB, aRootKdfAtomicE, exprNodes, exprNodes_liftExpr1, Expr.v0, Expr.v4]; nb_rfl))

private theorem compNB_fgCoreArm_revealDh {Γ : List (Ty pqAtomicSig)}
    {simE sigBE auxE}
    (hs : exprNB 10 simE = true) (hb : exprNB 10 sigBE = true) (ha : exprNB 10 auxE = true) :
    compNB 100 (fgCoreArm_revealDh (Γ := Γ) simE sigBE auxE) = true := by
  have := Nat.le_of_ble_eq_true hs; have := Nat.le_of_ble_eq_true hb; have := Nat.le_of_ble_eq_true ha
  exact Nat.ble_eq_true_of_le (by simp only [fgCoreArm_revealDh, aNoneAtomicE, compNodes, exprNodes]; omega)

private theorem compNB_fgCoreArm_registerKey {Γ : List (Ty pqAtomicSig)}
    {simE sigBE auxE skE}
    (hs : exprNB 10 simE = true) (hb : exprNB 10 sigBE = true)
    (ha : exprNB 10 auxE = true) (hk : exprNB 10 skE = true) :
    compNB 5000 (fgCoreArm_registerKey (Γ := Γ) simE sigBE auxE skE) = true := by
  unfold fgCoreArm_registerKey
  refine compNB_mono (K := 30 + ((4800 + 40 + 5) + 20 + 1) + 1) (by omega)
    (compNB_bind ?_ (compNB_bind ?_ ?_))
  · exact compNB_mono (K := 29 + 1) (by omega) (compNB_ret (Nat.ble_eq_true_of_le (by
      have := Nat.le_of_ble_eq_true hb; have := Nat.le_of_ble_eq_true ha; simp only [exprNodes]; omega)))
  · refine compNB_liftGdh1 (K := 4800) (Ke := 40) ?_ (by nb_rfl)
    exact Nat.ble_eq_true_of_le (by
      have := Nat.le_of_ble_eq_true hs; have := Nat.le_of_ble_eq_true hk
      simp only [exprNodes, exprNodes_rename]; omega)
  · exact compNB_mono (K := 19 + 1) (by omega) (compNB_ret (by nb_rfl))

theorem compNB_a1gArm_initPrin (F : AuthKindFuels) : compNB 6000 (a1gArm_initPrin F) = true :=
  compNB_mono (K := 5000 + 4 * 5 + 120) (by omega) (compNB_a1gWrapCoreArm F (Ks := 5) rfl (compNB_fgCoreArm_initPrin F rfl rfl rfl rfl rfl))
theorem compNB_a1gArm_corrupt (F : AuthKindFuels) : compNB 6000 (a1gArm_corrupt F) = true :=
  compNB_mono (K := 5000 + 4 * 5 + 120) (by omega) (compNB_a1gWrapCoreArm F (Ks := 5) rfl (compNB_fgCoreArm_corrupt F rfl rfl rfl rfl))
theorem compNB_a1gArm_genSPKH (F : AuthKindFuels) : compNB 6000 (a1gArm_genSPKH F) = true :=
  compNB_mono (K := 5000 + 4 * 5 + 120) (by omega) (compNB_a1gWrapCoreArm F (Ks := 5) rfl (compNB_fgCoreArm_genSPKH F rfl rfl rfl rfl rfl))
theorem compNB_a1gArm_genOPK (F : AuthKindFuels) : compNB 6000 (a1gArm_genOPK F) = true :=
  compNB_mono (K := 5000 + 4 * 5 + 120) (by omega) (compNB_a1gWrapCoreArm F (Ks := 5) rfl (compNB_fgCoreArm_genOPK F rfl rfl rfl rfl))
theorem compNB_a1gArm_sendH (S : SignalPqxdh.Setup) (F : AuthKindFuels) (opk : Bool) : compNB 25000 (a1gArm_sendH S F opk) = true :=
  compNB_mono (K := 20000 + 4 * 5 + 120) (by omega) (compNB_a1gWrapCoreArm F (Ks := 5) rfl (compNB_fgCoreArm_sendH S F opk rfl rfl rfl rfl rfl))
theorem compNB_a1gArm_recv (S : SignalPqxdh.Setup) (F : AuthKindFuels) (opk : Bool) : compNB 25000 (a1gArm_recv S F opk) = true :=
  compNB_mono (K := 20000 + 4 * 5 + 120) (by omega) (compNB_a1gWrapCoreArm F (Ks := 5) rfl (compNB_fgCoreArm_recv S F opk rfl rfl rfl rfl))
theorem compNB_a1gArm_roQuery (F : AuthKindFuels) : compNB 6000 (a1gArm_roQuery F) = true :=
  compNB_mono (K := 5000 + 4 * 5 + 120) (by omega) (compNB_a1gWrapCoreArm F (Ks := 5) rfl (compNB_fgCoreArm_roQuery F rfl rfl rfl rfl))
theorem compNB_a1gArm_roRootQueryH (F : AuthKindFuels) : compNB 6000 (a1gArm_roRootQueryH F) = true :=
  compNB_mono (K := 5000 + 4 * 5 + 120) (by omega) (compNB_a1gWrapCoreArm F (Ks := 5) rfl (compNB_fgCoreArm_roRootQueryH F rfl rfl rfl rfl))
theorem compNB_a1gArm_revealDh (F : AuthKindFuels) : compNB 6000 (a1gArm_revealDh F) = true :=
  compNB_mono (K := 100 + 4 * 5 + 120) (by omega) (compNB_a1gWrapCoreArm F (Ks := 5) rfl (compNB_fgCoreArm_revealDh rfl rfl rfl))
theorem compNB_a1gArm_registerKey (F : AuthKindFuels) : compNB 6000 (a1gArm_registerKey F) = true :=
  compNB_mono (K := 5000 + 4 * 5 + 120) (by omega) (compNB_a1gWrapCoreArm F (Ks := 5) rfl (compNB_fgCoreArm_registerKey rfl rfl rfl rfl))

private theorem exprNB_a1sPa2 {Γ : List (Ty pqAtomicSig)} (v : Expr pqAtomicOps Γ a1s2ShadowStTy)
    (hv : exprNB 5 v = true) : exprNB 40 (a1sCaseAPa2AtomicE (.fst v)) = true :=
  Nat.ble_eq_true_of_le (by
    have h1 := exprNodes_a1sCaseAPa2AtomicE_le (.fst v); have h2 := Nat.le_of_ble_eq_true hv
    dsimp only [exprNodes] at h1; omega)

private theorem exprNB_a1sIsFrozen {Γ : List (Ty pqAtomicSig)} (v : Expr pqAtomicOps Γ a1s2ShadowStTy)
    (hv : exprNB 5 v = true) : exprNB 25 (a1sIsFrozenE (.fst v)) = true :=
  Nat.ble_eq_true_of_le (by
    have h1 := exprNodes_a1sIsFrozenE_le (.fst v); have h2 := Nat.le_of_ble_eq_true hv
    dsimp only [exprNodes] at h1; omega)

private theorem compNB_a1sArm_sendH (S : SignalPqxdh.Setup) (F : AuthKindFuels) (opk : Bool) :
    compNB 25000 (a1sArm_sendH S F opk) = true := by
  unfold a1sArm_sendH
  refine compNB_mono (K := 25 + 15 + 24500 + 1) (by decide) (compNB_iteG (exprNB_a1sIsFrozen .v1 rfl) ?_ ?_)
  · nb_rfl
  · refine compNB_mono (K := (4000 + 10 + 5) + 20400 + 1) (by decide)
      (compNB_bind (compNB_liftCs1 (K := 4000) (Ke := 10) (by nb_rfl) (by nb_rfl)) ?_)
    refine compNB_mono (K := 1 + 20 + (20000 + 4 * 5 + 200) + 1) (by decide)
      (compNB_caseSum (K0 := 1) (by nb_rfl) (by nb_rfl) ?_)
    exact compNB_a1sDelegateCoreArm F (Ks := 5) rfl
      (compNB_fgCoreArm_sendH S F opk (exprNB_a1sPa2 .v3 rfl) rfl rfl rfl rfl)

end AuthGapDhHelpers

section ShadowRoSyncHelpers

theorem legMapNodes_liftPrimComp {C : _root_.SignalPqxdh.LegacyCosted.ChallengerOracle}
    {Γ : List (Ty pqSig)} {t : Ty pqSig} (c : Comp pqxdhOps pqPrimIface Γ t) :
    legMapNodes (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp (C := C) c) =
      legMapNodes c := by
  induction c with
  | query _ _ => rfl
  | _ => simp [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp, legMapNodes, *]

theorem compNB_roShadowStepC {ι : Type} {T : OracleSpec ι} (A : AtomicIface T) (cap : Nat)
    {Γ : List (Ty pqAtomicSig)} {roE : Expr pqAtomicOps Γ _} {tblE : Expr pqAtomicOps Γ _}
    {secE : Expr pqAtomicOps Γ _} (hr : exprNB 40 roE = true) (ht : exprNB 20 tblE = true)
    (hs : exprNB 20 secE = true) :
    compNB 1800 (roShadowStepC A cap roE tblE secE) = true := by
  unfold roShadowStepC
  refine compNB_mono (K := 120 + 1650 + 1) (by decide) (compNB_bind ?_ ?_)
  · exact compNB_mono (K := 119 + 1) (by decide) (compNB_ret (Nat.ble_eq_true_of_le (by
      have := Nat.le_of_ble_eq_true hr; have := Nat.le_of_ble_eq_true ht; have := Nat.le_of_ble_eq_true hs
      simp only [exprNodes]; omega)))
  · refine compNB_mono (K := 500 + 1140 + 1) (by decide)
      (compNB_bind (compNB_avlSearchB192C cap (by nb_rfl) (by nb_rfl)) ?_)
    refine compNB_mono (K := 5 + 1100 + 20 + 1) (by decide) (compNB_caseOpt (K0 := 5) (by nb_rfl) ?_ (by nb_rfl))
    refine compNB_mono (K := 20 + 1060 + 1) (by decide)
      (compNB_bind (Nat.ble_eq_true_of_le (compNodes_mapSamp_le A .drKey96)) ?_)
    exact compNB_mono (K := 1000 + 30 + 1) (by decide)
      (compNB_bind (compNB_avlInsertAtPathC cap (by nb_rfl) (by nb_rfl) (by nb_rfl) (by nb_rfl)) (by nb_rfl))

theorem compNB_roRootShadowStepC {ι : Type} {T : OracleSpec ι} (A : AtomicIface T) (cap : Nat)
    {Γ : List (Ty pqAtomicSig)} {roE : Expr pqAtomicOps Γ _} {tblE : Expr pqAtomicOps Γ _}
    {inpE : Expr pqAtomicOps Γ _} (hr : exprNB 40 roE = true) (ht : exprNB 20 tblE = true)
    (hi : exprNB 20 inpE = true) :
    compNB 1800 (roRootShadowStepC A cap roE tblE inpE) = true := by
  unfold roRootShadowStepC
  refine compNB_mono (K := 120 + 1650 + 1) (by decide) (compNB_bind ?_ ?_)
  · exact compNB_mono (K := 119 + 1) (by decide) (compNB_ret (Nat.ble_eq_true_of_le (by
      have := Nat.le_of_ble_eq_true hr; have := Nat.le_of_ble_eq_true ht; have := Nat.le_of_ble_eq_true hi
      simp only [exprNodes, Expr.v0]; omega)))
  · refine compNB_mono (K := 500 + 1140 + 1) (by decide)
      (compNB_bind (compNB_avlSearchPair32C cap (by nb_rfl) (by nb_rfl)) ?_)
    refine compNB_mono (K := 5 + 1100 + 20 + 1) (by decide) (compNB_caseOpt (K0 := 5) (by nb_rfl) ?_ (by nb_rfl))
    refine compNB_mono (K := 55 + 1040 + 1) (by decide) (compNB_bind ?_ ?_)
    · refine compNB_mono (K := 20 + 32 + 1) (by decide)
        (compNB_bind (Nat.ble_eq_true_of_le (compNodes_mapSamp_le A .bytes32)) ?_)
      exact compNB_mono (K := 20 + 10 + 1) (by decide)
        (compNB_bind (Nat.ble_eq_true_of_le (compNodes_mapSamp_le A .bytes32)) (by nb_rfl))
    · exact compNB_mono (K := 1000 + 30 + 1) (by decide)
        (compNB_bind (compNB_avlInsertAtPathC cap (by nb_rfl) (by nb_rfl) (by nb_rfl) (by nb_rfl)) (by nb_rfl))

theorem compNB_roBaseShadowArmC {ι : Type} {T : OracleSpec ι} (A : AtomicIface T) (cap : Nat)
    {Γ : List (Ty pqAtomicSig)} {sE : Expr pqAtomicOps Γ _} {secE : Expr pqAtomicOps Γ _}
    (hs : exprNB 30 sE = true) (he : exprNB 20 secE = true) :
    compNB 2500 (roBaseShadowArmC A cap sE secE) = true := by
  unfold roBaseShadowArmC
  refine compNB_mono (K := 60 + (1800 + 300 + 1) + 1) (by omega) (compNB_bind ?_ (compNB_bind ?_ ?_))
  · exact compNB_mono (K := 59 + 1) (by omega) (compNB_ret (Nat.ble_eq_true_of_le (by
      have := Nat.le_of_ble_eq_true hs; have := Nat.le_of_ble_eq_true he; simp only [exprNodes]; omega)))
  · refine compNB_roShadowStepC A cap ?_ (by nb_rfl) (by nb_rfl)
    simp only [exprNB, baseRoCacheE, exprNodes, exprNodes_liftExpr1, Expr.v0]; nb_rfl
  · refine compNB_mono (K := 299 + 1) (by omega) (compNB_ret (by
      simp only [exprNB, aDrKeyAtomicE, baseSetRoCacheE, exprNodes, exprNodes_liftExpr1,
        exprNodes_liftExpr2, Expr.v0, Expr.v1]; nb_rfl))

theorem compNB_roRootBaseShadowArmC {ι : Type} {T : OracleSpec ι} (A : AtomicIface T) (cap : Nat)
    {Γ : List (Ty pqAtomicSig)} {sE : Expr pqAtomicOps Γ _} {inpE : Expr pqAtomicOps Γ _}
    (hs : exprNB 30 sE = true) (hi : exprNB 20 inpE = true) :
    compNB 2500 (roRootBaseShadowArmC A cap sE inpE) = true := by
  unfold roRootBaseShadowArmC
  refine compNB_mono (K := 60 + (1800 + 300 + 1) + 1) (by omega) (compNB_bind ?_ (compNB_bind ?_ ?_))
  · exact compNB_mono (K := 59 + 1) (by omega) (compNB_ret (Nat.ble_eq_true_of_le (by
      have := Nat.le_of_ble_eq_true hs; have := Nat.le_of_ble_eq_true hi; simp only [exprNodes]; omega)))
  · refine compNB_roRootShadowStepC A cap ?_ (by nb_rfl) (by nb_rfl)
    simp only [exprNB, baseRootRoCacheE, exprNodes, exprNodes_liftExpr1, Expr.v0]; nb_rfl
  · refine compNB_mono (K := 299 + 1) (by omega) (compNB_ret (by
      simp only [exprNB, aRootKdfAtomicE, baseSetRootRoCacheE, exprNodes, exprNodes_liftExpr1,
        exprNodes_liftExpr2, Expr.v0, Expr.v1]; nb_rfl))

theorem compNB_roFixedShadowArmC {ι : Type} {T : OracleSpec ι} (A : AtomicIface T) (cap : Nat)
    {Γ : List (Ty pqAtomicSig)} {fsE : Expr pqAtomicOps Γ _} {secE : Expr pqAtomicOps Γ _}
    (hf : exprNB 30 fsE = true) (he : exprNB 20 secE = true) :
    compNB 2500 (roFixedShadowArmC A cap fsE secE) = true := by
  unfold roFixedShadowArmC
  refine compNB_mono (K := 60 + 2400 + 1) (by decide) (compNB_bind ?_ ?_)
  · exact compNB_mono (K := 59 + 1) (by decide) (compNB_ret (Nat.ble_eq_true_of_le (by
      have := Nat.le_of_ble_eq_true hf; have := Nat.le_of_ble_eq_true he; simp only [exprNodes]; omega)))
  · refine compNB_mono (K := 80 + 20 + 2200 + 1) (by decide) (compNB_iteG ?_ ?_ ?_)
    · simp only [exprNB, fixedHasWonE, exprNodes, exprNodes_liftExpr1, Expr.v0]; nb_rfl
    · nb_rfl
    · refine compNB_mono (K := 1800 + 300 + 1) (by decide) (compNB_bind ?_ ?_)
      · refine compNB_roShadowStepC A cap ?_ (by nb_rfl) (by nb_rfl)
        simp only [exprNB, fixedRoCacheE, exprNodes, exprNodes_liftExpr1, Expr.v0]; nb_rfl
      · refine compNB_mono (K := 299 + 1) (by decide) (compNB_ret (by
          simp only [exprNB, aDrKeyAtomicE, fixedSetRoCacheE, exprNodes, exprNodes_liftExpr1,
            exprNodes_liftExpr2, Expr.v0, Expr.v1]; nb_rfl))

theorem compNB_roRootFixedShadowArmC {ι : Type} {T : OracleSpec ι} (A : AtomicIface T) (cap : Nat)
    {Γ : List (Ty pqAtomicSig)} {fsE : Expr pqAtomicOps Γ _} {inpE : Expr pqAtomicOps Γ _}
    (hf : exprNB 30 fsE = true) (hi : exprNB 20 inpE = true) :
    compNB 2500 (roRootFixedShadowArmC A cap fsE inpE) = true := by
  unfold roRootFixedShadowArmC
  refine compNB_mono (K := 60 + 2400 + 1) (by decide) (compNB_bind ?_ ?_)
  · exact compNB_mono (K := 59 + 1) (by decide) (compNB_ret (Nat.ble_eq_true_of_le (by
      have := Nat.le_of_ble_eq_true hf; have := Nat.le_of_ble_eq_true hi; simp only [exprNodes]; omega)))
  · refine compNB_mono (K := 80 + 20 + 2200 + 1) (by decide) (compNB_iteG ?_ ?_ ?_)
    · simp only [exprNB, fixedHasWonE, exprNodes, exprNodes_liftExpr1, Expr.v0]; nb_rfl
    · nb_rfl
    · refine compNB_mono (K := 1800 + 300 + 1) (by decide) (compNB_bind ?_ ?_)
      · refine compNB_roRootShadowStepC A cap ?_ (by nb_rfl) (by nb_rfl)
        simp only [exprNB, fixedRootRoCacheE, exprNodes, exprNodes_liftExpr1, Expr.v0]; nb_rfl
      · refine compNB_mono (K := 299 + 1) (by decide) (compNB_ret (by
          simp only [exprNB, aRootKdfAtomicE, fixedSetRootRoCacheE, exprNodes, exprNodes_liftExpr1,
            exprNodes_liftExpr2, Expr.v0, Expr.v1]; nb_rfl))

theorem compNB_syncRoBothC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} (cap : Nat)
    {Γ : List (Ty pqAtomicSig)} {roE : Expr pqAtomicOps Γ _} {rootE : Expr pqAtomicOps Γ _}
    {bothE : Expr pqAtomicOps Γ _}
    (hr : exprNB 60 roE = true) (hrr : exprNB 60 rootE = true) (hb : exprNB 20 bothE = true) :
    compNB 3600 (syncRoBothC (I := I) cap roE rootE bothE) = true := by
  have h1 : ∀ {Δ : List (Ty pqAtomicSig)} (rE : Expr pqAtomicOps Δ _) (tE : Expr pqAtomicOps Δ _),
      exprNB 20 rE = true → exprNB 20 tE = true → compNB 1700 (syncRoHeadB192C (I := I) cap rE tE) = true := by
    intro Δ rE tE hre hte; unfold syncRoHeadB192C
    refine compNB_mono (K := 50 + 1620 + 1) (by decide) (compNB_bind ?_ ?_)
    · exact compNB_mono (K := 49 + 1) (by decide) (compNB_ret (Nat.ble_eq_true_of_le (by
        have := Nat.le_of_ble_eq_true hre; have := Nat.le_of_ble_eq_true hte; simp only [exprNodes]; omega)))
    · refine compNB_mono (K := 10 + 10 + 1590 + 1) (by decide) (compNB_caseOpt (K0 := 10) (by nb_rfl) (by nb_rfl) ?_)
      refine compNB_mono (K := 30 + 1550 + 1) (by decide) (compNB_bind (by nb_rfl) ?_)
      refine compNB_mono (K := 500 + 1030 + 1) (by decide)
        (compNB_bind (compNB_avlSearchB192C cap (by nb_rfl) (by nb_rfl)) ?_)
      exact compNB_mono (K := 5 + 1000 + 10 + 1) (by decide)
        (compNB_caseOpt (K0 := 5) (by nb_rfl)
          (compNB_avlInsertAtPathC cap (by nb_rfl) (by nb_rfl) (by nb_rfl) (by nb_rfl)) (by nb_rfl))
  have h2 : ∀ {Δ : List (Ty pqAtomicSig)} (rE : Expr pqAtomicOps Δ _) (tE : Expr pqAtomicOps Δ _),
      exprNB 20 rE = true → exprNB 20 tE = true → compNB 1700 (syncRoHeadPair32C (I := I) cap rE tE) = true := by
    intro Δ rE tE hre hte; unfold syncRoHeadPair32C
    refine compNB_mono (K := 50 + 1620 + 1) (by decide) (compNB_bind ?_ ?_)
    · exact compNB_mono (K := 49 + 1) (by decide) (compNB_ret (Nat.ble_eq_true_of_le (by
        have := Nat.le_of_ble_eq_true hre; have := Nat.le_of_ble_eq_true hte; simp only [exprNodes]; omega)))
    · refine compNB_mono (K := 10 + 10 + 1590 + 1) (by decide) (compNB_caseOpt (K0 := 10) (by nb_rfl) (by nb_rfl) ?_)
      refine compNB_mono (K := 40 + 1540 + 1) (by decide) (compNB_bind (by nb_rfl) ?_)
      refine compNB_mono (K := 500 + 1030 + 1) (by decide)
        (compNB_bind (compNB_avlSearchPair32C cap (by nb_rfl) (by nb_rfl)) ?_)
      exact compNB_mono (K := 5 + 1000 + 10 + 1) (by decide)
        (compNB_caseOpt (K0 := 5) (by nb_rfl)
          (compNB_avlInsertAtPathC cap (by nb_rfl) (by nb_rfl) (by nb_rfl) (by nb_rfl)) (by nb_rfl))
  unfold syncRoBothC
  refine compNB_mono (K := 160 + (1700 + (1700 + 10 + 1) + 1) + 1) (by decide) ?_
  refine compNB_bind (K1 := 160) (K2 := 1700 + (1700 + 10 + 1) + 1) ?_ ?_
  · exact compNB_mono (K := 159 + 1) (by decide) (compNB_ret (Nat.ble_eq_true_of_le (by
      have := Nat.le_of_ble_eq_true hr; have := Nat.le_of_ble_eq_true hrr; have := Nat.le_of_ble_eq_true hb
      simp only [exprNodes]; omega)))
  · exact compNB_bind (K1 := 1700) (K2 := 1700 + 10 + 1) (h1 _ _ (by nb_rfl) (by nb_rfl))
      (compNB_bind (K1 := 1700) (K2 := 10) (h2 _ _ (by nb_rfl) (by nb_rfl)) (by nb_rfl))

theorem compNB_syncFixedShadowRespC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} (cap : Nat)
    {Γ : List (Ty pqAtomicSig)} {rsfE : Expr pqAtomicOps Γ _} {roBothE : Expr pqAtomicOps Γ _}
    (hr : exprNB 20 rsfE = true) (hb : exprNB 20 roBothE = true) :
    compNB 3800 (syncFixedShadowRespC (I := I) cap rsfE roBothE) = true := by
  unfold syncFixedShadowRespC
  refine compNB_mono (K := 50 + (3600 + 20 + 1) + 1) (by omega)
    (compNB_bind (K1 := 50) (K2 := 3600 + 20 + 1) ?_ (compNB_bind (K1 := 3600) (K2 := 20) ?_ (by nb_rfl)))
  · exact compNB_mono (K := 49 + 1) (by omega) (compNB_ret (Nat.ble_eq_true_of_le (by
      have := Nat.le_of_ble_eq_true hr; have := Nat.le_of_ble_eq_true hb; simp only [exprNodes]; omega)))
  · refine compNB_syncRoBothC cap ?_ ?_ (by nb_rfl)
    · simp only [exprNB, fixedRoCacheE, exprNodes, exprNodes_liftExpr1, Expr.v0]; nb_rfl
    · simp only [exprNB, fixedRootRoCacheE, exprNodes, exprNodes_liftExpr1, Expr.v0]; nb_rfl

theorem legMapNB_fixedKB_initPrin (F : AuthKindFuels) :
    legMapNB 5000 (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (Γ := [.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authHybridStateFixedTy .nat])
      (.fst (.var .zero)) fun fhst => _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.var (.succ .zero))) fun u => initPrin1KeyFixedKB F fhst u) = true := by nb_rfl
theorem legMapNB_fixedKB_corrupt (F : AuthKindFuels) :
    legMapNB 5000 (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (Γ := [.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authHybridStateFixedTy .nat])
      (.fst (.var .zero)) fun fhst => _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.var (.succ .zero))) fun u => corruptFixedKB F fhst u) = true := by nb_rfl
theorem legMapNB_fixedKB_genSpk (F : AuthKindFuels) :
    legMapNB 5000 (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (Γ := [.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authHybridStateFixedTy (.prod .nat .nat)])
      (.fst (.var .zero)) fun fhst => _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.var (.succ .zero))) fun x => genSpkFixedKB F fhst x) = true := by nb_rfl
theorem legMapNB_fixedKB_genOpk (F : AuthKindFuels) :
    legMapNB 5000 (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (Γ := [.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authHybridStateFixedTy (.prod .nat (.prod .nat .nat))])
      (.fst (.var .zero)) fun fhst => _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.var (.succ .zero))) fun x => genOpkFixedKB F fhst x) = true := by nb_rfl
theorem legMapNB_fixedKB_register :
    legMapNB 5000 (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (Γ := [.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authHybridStateFixedTy (_root_.SignalPqxdh.LegacyCosted.B 32)])
      (.fst (.var .zero)) fun fhst => _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.var (.succ .zero))) fun sk => registerFixedKB fhst sk) = true := by nb_rfl

private theorem compNB_ckBaseArmC (S : SignalPqxdh.Setup) {arg : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    {step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ]
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ],
      Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authHybridStateFixedTy →
      Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.RSF}
    (hs : legMapNB 5000 (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
      (Γ := [.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authHybridStateFixedTy arg])
      (.fst (.var .zero)) fun fhst =>
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.var (.succ .zero))) fun x => step fhst x) = true) :
    compNB 5980 (ckBaseArmC S (Γ := Γ) step) = true := by
  unfold ckBaseArmC
  exact compNB_mono (K := (5000 + 20 + 5) + 60 + 1) (by omega)
    (compNB_bind (K1 := 5000 + 20 + 5) (K2 := 60)
      (compNB_liftAuthPrim1_leg (K := 5000) (Ke := 20) (by nb_rfl) hs) (by nb_rfl))

private theorem compNB_mkBaseArmC (S : SignalPqxdh.Setup) {arg : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    {step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ]
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ],
      Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authHybridStateFixedTy →
      Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.RSF}
    (hs : legMapNB 5000 (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
      (Γ := [.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authHybridStateFixedTy arg])
      (.fst (.var .zero)) fun fhst =>
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.var (.succ .zero))) fun x => step fhst x) = true) :
    compNB 5180 (mkBaseArmC S (Γ := Γ) step) = true := by
  unfold mkBaseArmC
  refine compNB_mono (K := (5000 + 25 + 5) + 80 + 1) (by omega)
    (compNB_bind (K1 := 5000 + 25 + 5) (K2 := 80)
      (compNB_liftPrfMk1_leg (K := 5000) (Ke := 25) (by nb_rfl) ?_) (by nb_rfl))
  simp only [legMapNB, legMapNodes_liftPrimComp]; exact hs

private theorem compNB_hmBaseArmC (S : SignalPqxdh.Setup) {arg : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    {step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ]
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ],
      Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authHybridStateFixedTy →
      Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.RSF}
    (hs : legMapNB 5000 (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
      (Γ := [.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authHybridStateFixedTy arg])
      (.fst (.var .zero)) fun fhst =>
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.var (.succ .zero))) fun x => step fhst x) = true) :
    compNB 5980 (hmBaseArmC S (Γ := Γ) step) = true := by
  unfold hmBaseArmC
  refine compNB_mono (K := (5000 + 25 + 5) + 60 + 1) (by omega)
    (compNB_bind (K1 := 5000 + 25 + 5) (K2 := 60)
      (compNB_liftPrfHmac1_leg (K := 5000) (Ke := 25) (by nb_rfl) ?_) (by nb_rfl))
  simp only [legMapNB, legMapNodes_liftPrimComp]; exact hs

end ShadowRoSyncHelpers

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

section LegacyAuthPrfNodes

open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (Ext letV bindV caseOptV caseSumV
  hkdfRoC rootRoC recvFinishTagRunC finishAuthRecvCkC finishAuthRecvMkC finishRecvUnmatchedMkPreC
  prepareAuthHybridRecvHC finishAuthHybridSendHC finishAuthSendMkHC prfMkStepPostHC)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac (hmPostHC hmSchedFinC hmRecvPrepC hmSendTailHC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (authCkSendKB authCkRecvKB authMkSendPreKB authMkRecvPreKB mkPostRunC hmSendKC hmRecvKC hmPostRunC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsBaseH
  (intSendPrepKC hmSchedPrepKC hmSchedKC hmRecvTailKC)

theorem legMapNodes_letV {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ : List (Ty pqSig)} {a t : Ty pqSig} (e : Expr pqxdhOps Γ a)
    (k : Var (a :: Γ) a → Comp pqxdhOps I (a :: Γ) t) :
    legMapNodes (letV e k) = 2 + exprNodes e + legMapNodes (k .zero) := by
  change 1 + (1 + exprNodes e) + legMapNodes (k .zero) = _; omega

theorem legMapNodes_bindV {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ : List (Ty pqSig)} {a t : Ty pqSig} (c : Comp pqxdhOps I Γ a)
    (k : Var (a :: Γ) a → Comp pqxdhOps I (a :: Γ) t) :
    legMapNodes (bindV c k) = 1 + legMapNodes c + legMapNodes (k .zero) := rfl

theorem legMapNodes_caseOptV {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ : List (Ty pqSig)} {a t : Ty pqSig} (e : Expr pqxdhOps Γ (.opt a))
    (n : Comp pqxdhOps I Γ t) (s : Var (a :: Γ) a → Comp pqxdhOps I (a :: Γ) t) :
    legMapNodes (caseOptV e n s) = 1 + exprNodes e + legMapNodes n + legMapNodes (s .zero) := rfl

theorem legMapNodes_caseSumV {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ : List (Ty pqSig)} {a b t : Ty pqSig} (e : Expr pqxdhOps Γ (.sum a b))
    (l : Var (a :: Γ) a → Comp pqxdhOps I (a :: Γ) t)
    (r : Var (b :: Γ) b → Comp pqxdhOps I (b :: Γ) t) :
    legMapNodes (caseSumV e l r) = 1 + exprNodes e + legMapNodes (l .zero) + legMapNodes (r .zero) := rfl

theorem legMapNodes_letV_le {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ : List (Ty pqSig)} {a t : Ty pqSig} {K : Nat} (e : Expr pqxdhOps Γ a)
    (k : Var (a :: Γ) a → Comp pqxdhOps I (a :: Γ) t) (hk : legMapNodes (k .zero) ≤ K) :
    legMapNodes (letV e k) ≤ exprNodes e + (K + 2) := by
  rw [legMapNodes_letV]; omega

theorem exprNodes_cond_le {S : Sig} {O : Ops S} {Γ : List (Ty S)} {t : Ty S} (b : Bool) (e1 e2 : Expr O Γ t) :
    exprNodes (if b then e1 else e2) ≤ exprNodes e1 + exprNodes e2 := by cases b <;> simp

theorem legMapNodes_cond_le {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (b : Bool) (c1 c2 : Comp pqxdhOps I Γ t) :
    legMapNodes (if b then c1 else c2) ≤ legMapNodes c1 + legMapNodes c2 := by cases b <;> simp

theorem exprNodes_sendGuardE (opk : Bool) {Γ : List (Ty pqSig)}
    (x : Expr pqxdhOps Γ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sendQTy) :
    exprNodes (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sendGuardE opk x) ≤ exprNodes x + 20 := by
  cases opk <;> simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sendGuardE,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.isSomeE,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbOpkB?,
    ↓reduceIte, Bool.false_eq_true, exprNodes] <;> omega

theorem legMapNodes_hkdfRoC (K : Nat) {Γ Δ} (st : Var Γ _) [Ext Γ Δ] (sec : Expr pqxdhOps Δ _) :
    legMapNodes (hkdfRoC K st sec) ≤ exprNodes sec + 150 := by
  unfold hkdfRoC; exact legMapNodes_letV_le (K := 148) sec _ (Nat.le_of_ble_eq_true (by nb_rfl))

theorem legMapNodes_rootRoC (K : Nat) {Γ Δ} (st : Var Γ _) [Ext Γ Δ] (rk dh : Expr pqxdhOps Δ _) :
    legMapNodes (rootRoC K st rk dh) ≤ exprNodes (.pair rk dh) + 200 := by
  unfold rootRoC; exact legMapNodes_letV_le (K := 198) (.pair rk dh) _ (Nat.le_of_ble_eq_true (by nb_rfl))

theorem legMapNodes_recvFinishTagRunC (S : SignalPqxdh.Setup) (K : Nat) {Γ₁ Δ}
    (tag : Var Γ₁ _) (res? : Expr pqxdhOps Δ _) [Ext Γ₁ Δ] :
    legMapNodes (recvFinishTagRunC S K tag res?) ≤ exprNodes res? + 1950 := by
  unfold recvFinishTagRunC; exact legMapNodes_letV_le (K := 1948) res? _ (Nat.le_of_ble_eq_true (by nb_rfl))

theorem legMapNodes_prepareAuthHybridRecvHC (S : SignalPqxdh.Setup) (K : Nat) (opk : Bool) {Γ₁ Γ₂ Γ₃ Δ}
    (hst : Var Γ₁ _) (x : Var Γ₂ _) (sh : Var Γ₃ _) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    legMapNodes (prepareAuthHybridRecvHC S K opk (Δ := Δ) hst x sh) ≤ 2400 :=
  Nat.le_of_ble_eq_true (by cases opk <;> nb_rfl)

theorem legMapNodes_finishAuthHybridSendHC (S : SignalPqxdh.Setup) (K : Nat) {Γ₁ Γ₂ Δ}
    (hst : Var Γ₁ _) (sh : Var Γ₂ _) (args : Expr pqxdhOps Δ _) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    legMapNodes (finishAuthHybridSendHC S K hst sh args) ≤ exprNodes args + 1700 := by
  unfold finishAuthHybridSendHC; exact legMapNodes_letV_le (K := 1698) args _ (Nat.le_of_ble_eq_true (by nb_rfl))

theorem legMapNodes_finishAuthRecvCkC (S : SignalPqxdh.Setup) (K : Nat) {Γ₁ Γ₂ Δ}
    (msg : Var Γ₁ _) (prep : Var Γ₂ _) (drKey rk1 spqrSalt? rc' p : Expr pqxdhOps Δ _) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    legMapNodes (finishAuthRecvCkC S K (Δ := Δ) msg prep drKey rk1 spqrSalt? rc' p) ≤
      exprNodes (.pair drKey (.pair rk1 (.pair spqrSalt? (.pair rc' p)))) + 2200 := by
  unfold finishAuthRecvCkC; refine legMapNodes_letV_le (K := 2198) _ _ ?_
  simp only [legMapNodes_letV, legMapNodes_bindV, legMapNodes]
  add_le_sub [legMapNodes_recvFinishTagRunC]

theorem legMapNodes_finishAuthRecvMkC (S : SignalPqxdh.Setup) (K : Nat) {Γ₁ Γ₂ Δ}
    (msg : Var Γ₁ _) (prep : Var Γ₂ _) (drKey rk1 ck1_1 rc' cache' mks : Expr pqxdhOps Δ _) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    legMapNodes (finishAuthRecvMkC S K (Δ := Δ) msg prep drKey rk1 ck1_1 rc' cache' mks) ≤
      exprNodes (.pair drKey (.pair rk1 (.pair ck1_1 (.pair rc' (.pair cache' mks))))) + 2200 := by
  unfold finishAuthRecvMkC; refine legMapNodes_letV_le (K := 2198) _ _ ?_
  simp only [legMapNodes_letV, legMapNodes_bindV, legMapNodes]
  add_le_sub [legMapNodes_recvFinishTagRunC]

theorem legMapNodes_finishRecvUnmatchedMkPreC (S : SignalPqxdh.Setup) (K : Nat) {Γ₁ Γ₂ Γ₃ Δ}
    (core : Var Γ₁ _) (msg : Var Γ₂ _) (prep : Var Γ₃ _)
    (drKey rk1 spqrSalt? rSlot rc' : Expr pqxdhOps Δ _) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    legMapNodes (finishRecvUnmatchedMkPreC S K (Δ := Δ) core msg prep drKey rk1 spqrSalt? rSlot rc') ≤
      exprNodes (.pair drKey (.pair rk1 (.pair spqrSalt? (.pair rSlot rc')))) + 7050 := by
  unfold finishRecvUnmatchedMkPreC; refine legMapNodes_letV_le (K := 7048) _ _ ?_
  simp only [legMapNodes_letV, legMapNodes_bindV, legMapNodes]
  add_le_sub [legMapNodes_finishAuthRecvMkC]

theorem legMapNodes_finishAuthSendMkHC (S : SignalPqxdh.Setup) (K : Nat) {Γ₁ Γ₂ Δ}
    (fhst : Var Γ₁ _) (sh : Var Γ₂ _)
    (sid uE pp isFresh bu m01 keys6 drKey rk1 mkSeed ck1_1 spqrSalt? pqMsg msgPlain mks : Expr pqxdhOps Δ _)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    legMapNodes (finishAuthSendMkHC S K (Δ := Δ) fhst sh sid uE pp isFresh bu m01 keys6 drKey rk1
      mkSeed ck1_1 spqrSalt? pqMsg msgPlain mks) ≤
      exprNodes (.pair sid (.pair uE (.pair pp (.pair isFresh (.pair bu (.pair m01
        (.pair keys6 (.pair drKey (.pair rk1 (.pair mkSeed (.pair ck1_1
          (.pair spqrSalt? (.pair pqMsg (.pair msgPlain mks)))))))))))))) + 2200 := by
  unfold finishAuthSendMkHC; refine legMapNodes_letV_le (K := 2198) _ _ ?_
  simp only [legMapNodes_letV, legMapNodes_bindV, legMapNodes]
  add_le_sub [legMapNodes_finishAuthHybridSendHC]

theorem legMapNodes_prfMkStepPostHC (S : SignalPqxdh.Setup) (K : Nat) {Γ₁ Γ₂ Γ₃ Δ}
    (cont : Var Γ₁ _) (mk : Var Γ₂ _) (sh : Var Γ₃ _) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    legMapNodes (prfMkStepPostHC S K (Δ := Δ) cont mk sh) ≤ 4900 := by
  unfold prfMkStepPostHC
  simp only [legMapNodes_letV, legMapNodes_bindV, legMapNodes_caseSumV, legMapNodes]
  add_le_sub [legMapNodes_finishAuthSendMkHC, legMapNodes_finishAuthRecvMkC]

theorem legMapNodes_mkPostRunC (S : SignalPqxdh.Setup) (K : Nat) {Δ}
    (bud : Var Δ _) (core : Var Δ _) (pre : Var Δ _) (sh : Var Δ _) :
    legMapNodes (mkPostRunC S K bud core pre sh) ≤ 5150 := by
  unfold mkPostRunC
  simp only [legMapNodes_letV, legMapNodes_bindV, legMapNodes_caseSumV, legMapNodes_liftPrimComp, legMapNodes]
  add_le_sub [legMapNodes_prfMkStepPostHC]

theorem legMapNodes_hmPostHC (K : Nat) {Γ₁ Δ} (sh : Var Γ₁ _) [Ext Γ₁ Δ] (a : Expr pqxdhOps Δ _) :
    legMapNodes (hmPostHC K sh a) ≤ exprNodes a + 2200 := by
  unfold hmPostHC; exact legMapNodes_letV_le (K := 2198) a _ (Nat.le_of_ble_eq_true (by nb_rfl))

theorem legMapNodes_hmPostRunC (K : Nat) {Δ} (jt : Var Δ _) (pre : Var Δ _) (sh : Var Δ _) :
    legMapNodes (hmPostRunC K jt pre sh) ≤ 2500 := by
  unfold hmPostRunC
  simp only [legMapNodes_bindV, legMapNodes_caseOptV, legMapNodes_caseSumV,
    legMapNodes_liftPrimComp, legMapNodes]
  add_le_sub [legMapNodes_hmPostHC]

theorem legMapNodes_hmSchedPrepKC (S : SignalPqxdh.Setup) (K_on K_ro : Nat) {Γ₀ Δ}
    (sh : Var Γ₀ _) [Ext Γ₀ Δ] (a : Expr pqxdhOps Δ _) :
    legMapNodes (hmSchedPrepKC S K_on K_ro sh a) ≤ exprNodes a + 2500 := by
  unfold hmSchedPrepKC
  refine legMapNodes_letV_le (K := 2498) a _ ?_
  simp only [legMapNodes_letV, legMapNodes_bindV, legMapNodes_caseOptV, legMapNodes]
  add_le_sub [legMapNodes_hkdfRoC, legMapNodes_rootRoC]

theorem legMapNodes_hmSchedFinC (S : SignalPqxdh.Setup) (K : Nat) {Δ} (a : Expr pqxdhOps Δ _) :
    legMapNodes (hmSchedFinC S K a) ≤ exprNodes a + 6000 := by
  unfold hmSchedFinC; exact legMapNodes_letV_le (K := 5998) a _ (Nat.le_of_ble_eq_true (by nb_rfl))

theorem legMapNodes_hmSchedKC (S : SignalPqxdh.Setup) (K_on K_ro : Nat) {Γ₀ Δ}
    (sh : Var Γ₀ _) [Ext Γ₀ Δ] (a : Expr pqxdhOps Δ _) :
    legMapNodes (hmSchedKC S K_on K_ro sh a) ≤ exprNodes a + 9000 := by
  unfold hmSchedKC
  refine legMapNodes_letV_le (K := 8998) a _ ?_
  simp only [legMapNodes_letV, legMapNodes_bindV, legMapNodes_caseOptV, legMapNodes]
  add_le_sub [legMapNodes_hmSchedPrepKC, legMapNodes_hmSchedFinC]

theorem legMapNodes_hmRecvPrepC (S : SignalPqxdh.Setup) (K : Nat) (opk : Bool) {Γ₁ Γ₂ Δ}
    (fhst : Var Γ₁ _) (x : Var Γ₂ _) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    legMapNodes (hmRecvPrepC S K opk (Δ := Δ) fhst x) ≤ 2500 :=
  Nat.le_of_ble_eq_true (by cases opk <;> nb_rfl)

theorem legMapNodes_intSendPrepKC (S : SignalPqxdh.Setup) (K_on K_ro : Nat) (opk : Bool) {Γ₁ Γ₂ Δ}
    (fhst : Var Γ₁ _) (x : Var Γ₂ _) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    legMapNodes (intSendPrepKC S K_on K_ro opk (Δ := Δ) fhst x) ≤ 4500 := by
  unfold intSendPrepKC
  simp only [legMapNodes_letV, legMapNodes_bindV, legMapNodes_caseOptV, legMapNodes]
  add_le_sub [legMapNodes_hkdfRoC, legMapNodes_rootRoC, exprNodes_sendGuardE, exprNodes_cond_le]

theorem legMapNodes_hmSendTailHC (S : SignalPqxdh.Setup) (K : Nat) (opk : Bool) {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Γ₆ Δ}
    (jt : Var Γ₁ _) (fhst : Var Γ₂ _) (mst : Var Γ₃ _) (x : Var Γ₄ _) (p : Var Γ₅ _) (sh : Var Γ₆ _)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] [Ext Γ₆ Δ] :
    legMapNodes (hmSendTailHC S K opk (Δ := Δ) jt fhst mst x p sh) ≤ 3000 :=
  Nat.le_of_ble_eq_true (by cases opk <;> nb_rfl)

private theorem legMapNodes_authCkSendKB (S : SignalPqxdh.Setup) (K_on K_ro : Nat) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ} (idx : Var Γ₁ _) (chalP : Var Γ₂ _) (fhst : Var Γ₃ _) (x : Var Γ₄ _)
    (sh : Var Γ₅ _) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] :
    legMapNodes (authCkSendKB S K_on K_ro opk (Δ := Δ) idx chalP fhst x sh) ≤ 15000 := by
  unfold authCkSendKB
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsBaseH.authCkSendKB
  simp only [legMapNodes_letV, legMapNodes_bindV, legMapNodes_caseOptV, legMapNodes]
  add_le_sub [legMapNodes_finishAuthHybridSendHC, legMapNodes_hkdfRoC, legMapNodes_rootRoC,
    exprNodes_sendGuardE, exprNodes_cond_le]

private theorem legMapNodes_authCkRecvKB (S : SignalPqxdh.Setup) (K_on K_ro : Nat) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ} (idx : Var Γ₁ _) (chalP : Var Γ₂ _) (fhst : Var Γ₃ _) (x : Var Γ₄ _)
    (sh : Var Γ₅ _) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] :
    legMapNodes (authCkRecvKB S K_on K_ro opk (Δ := Δ) idx chalP fhst x sh) ≤ 28000 := by
  unfold authCkRecvKB
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsBaseH.authCkRecvKB
  simp only [legMapNodes_letV, legMapNodes_bindV, legMapNodes_caseOptV, legMapNodes]
  add_le_sub [legMapNodes_prepareAuthHybridRecvHC, legMapNodes_recvFinishTagRunC,
    legMapNodes_finishAuthRecvCkC, legMapNodes_hkdfRoC, legMapNodes_rootRoC]

private theorem legMapNodes_authMkSendPreKB (S : SignalPqxdh.Setup) (K_on K_ro : Nat) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Δ} (core : Var Γ₁ _) (x : Var Γ₂ _) (sh : Var Γ₃ _) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    legMapNodes (authMkSendPreKB S K_on K_ro opk (Δ := Δ) core x sh) ≤ 20000 := by
  unfold authMkSendPreKB
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsBaseH.authMkSendPreKB
  simp only [legMapNodes_letV, legMapNodes_bindV, legMapNodes_caseOptV, legMapNodes]
  add_le_sub [legMapNodes_finishAuthSendMkHC, legMapNodes_finishAuthHybridSendHC,
    legMapNodes_hkdfRoC, legMapNodes_rootRoC, exprNodes_sendGuardE, exprNodes_cond_le]

private theorem legMapNodes_authMkRecvPreKB (S : SignalPqxdh.Setup) (K_on K_ro : Nat) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Δ} (core : Var Γ₁ _) (x : Var Γ₂ _) (sh : Var Γ₃ _) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    legMapNodes (authMkRecvPreKB S K_on K_ro opk (Δ := Δ) core x sh) ≤ 42600 := by
  unfold authMkRecvPreKB
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsBaseH.authMkRecvPreKB
  simp only [legMapNodes_letV, legMapNodes_bindV, legMapNodes_caseOptV, legMapNodes]
  add_le_sub [legMapNodes_prepareAuthHybridRecvHC, legMapNodes_recvFinishTagRunC,
    legMapNodes_finishAuthRecvMkC, legMapNodes_finishRecvUnmatchedMkPreC,
    legMapNodes_hkdfRoC, legMapNodes_rootRoC]

private theorem legMapNodes_hmSendKC (S : SignalPqxdh.Setup) (K_on K_ro : Nat) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ} (jt : Var Γ₁ _) (fhst : Var Γ₂ _) (mst : Var Γ₃ _) (x : Var Γ₄ _)
    (sh : Var Γ₅ _) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] :
    legMapNodes (hmSendKC S K_on K_ro opk (Δ := Δ) jt fhst mst x sh) ≤ 10000 := by
  unfold hmSendKC
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsBaseH.hmSendKC
  cases opk <;> (
    simp only [legMapNodes_bindV, legMapNodes_caseOptV, legMapNodes]
    add_le_sub [legMapNodes_intSendPrepKC, legMapNodes_hmSendTailHC])

private theorem legMapNodes_hmRecvKC (S : SignalPqxdh.Setup) (K_on K_ro : Nat) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ} (jt : Var Γ₁ _) (fhst : Var Γ₂ _) (mst : Var Γ₃ _) (x : Var Γ₄ _)
    (sh : Var Γ₅ _) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] :
    legMapNodes (hmRecvKC S K_on K_ro opk (Δ := Δ) jt fhst mst x sh) ≤ 15000 := by
  unfold hmRecvKC
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsBaseH.hmRecvKC
  unfold hmRecvTailKC
  cases opk <;> (
    simp only [legMapNodes_letV, legMapNodes_bindV, legMapNodes_caseOptV, legMapNodes]
    add_le_sub [legMapNodes_hmRecvPrepC, legMapNodes_hmSchedKC])

end LegacyAuthPrfNodes

theorem a1s2H_init_nb (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compNB 2000 (a1s2KindProgH S b).init = true := by
  show compNB 2000 (a1s2KindInit S b) = true; unfold a1s2KindInit
  refine compNB_mono (K := 1500 + 400 + 1) (by decide) ?_
  exact compNB_bind (K1 := 1500) (K2 := 400) (compNB_mapComp_tlAuthSigDdh (K := 1500) (by nb_rfl)) (by nb_rfl)

theorem a1s2H_handle_nb (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compNB (8 * 6000 + 4 * 25000 + 35) (a1s2KindProgH S b).handle = true := by
  show compNB (8 * 6000 + 4 * 25000 + 35) (a1s2KindHandleH S b) = true
  let F := AuthKindFuels.ofBudget S b
  refine compNB_dispatchAuthQ 6000 25000 rfl
    (compNB_mono (K := 5000 + 6 * 5 + 230) (by omega) (compNB_a1sWrapNonSendArm F (Ks := 5) rfl (compNB_fgCoreArm_initPrin F (exprNB_a1sPa2 .v1 rfl) rfl rfl rfl rfl)))
    (compNB_mono (K := 5000 + 6 * 5 + 230) (by omega) (compNB_a1sWrapNonSendArm F (Ks := 5) rfl (compNB_fgCoreArm_corrupt F rfl rfl rfl rfl)))
    (compNB_mono (K := 5000 + 6 * 5 + 230) (by omega) (compNB_a1sWrapNonSendArm F (Ks := 5) rfl (compNB_fgCoreArm_genSPKH F (exprNB_a1sPa2 .v1 rfl) rfl rfl rfl rfl)))
    (compNB_mono (K := 5000 + 6 * 5 + 230) (by omega) (compNB_a1sWrapNonSendArm F (Ks := 5) rfl (compNB_fgCoreArm_genOPK F rfl rfl rfl rfl)))
    (compNB_a1sArm_sendH S F true) (compNB_a1sArm_sendH S F false)
    (compNB_mono (K := 20000 + 6 * 5 + 230) (by omega) (compNB_a1sWrapNonSendArm F (Ks := 5) rfl (compNB_fgCoreArm_recv S F true rfl rfl rfl rfl)))
    (compNB_mono (K := 20000 + 6 * 5 + 230) (by omega) (compNB_a1sWrapNonSendArm F (Ks := 5) rfl (compNB_fgCoreArm_recv S F false rfl rfl rfl rfl)))
    (compNB_mono (K := 5000 + 6 * 5 + 230) (by omega) (compNB_a1sWrapNonSendArm F (Ks := 5) rfl (compNB_fgCoreArm_roQuery F rfl rfl rfl rfl)))
    (compNB_mono (K := 5000 + 6 * 5 + 230) (by omega) (compNB_a1sWrapNonSendArm F (Ks := 5) rfl (compNB_fgCoreArm_roRootQueryH F rfl rfl rfl rfl)))
    (compNB_mono (K := 100 + 6 * 5 + 230) (by omega) (compNB_a1sWrapNonSendArm F (Ks := 5) rfl (compNB_fgCoreArm_revealDh rfl rfl rfl)))
    (compNB_mono (K := 5000 + 6 * 5 + 230) (by omega) (compNB_a1sWrapNonSendArm F (Ks := 5) rfl (compNB_fgCoreArm_registerKey rfl rfl rfl rfl)))

theorem a1s2H_finish_nb (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compNB 2000 (a1s2KindProgH S b).finish = true := by
  show compNB 2000 a1s2KindFinish = true; unfold a1s2KindFinish
  refine compNB_mono (K := 1999 + 1) (by omega) (compNB_ret (by
    simp only [exprNB, exprNodes, exprNodes_liftExpr1, Expr.v0]; nb_rfl))

theorem a1g2H_init_nb (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compNB 2000 (a1g2KindProgH S b).init = true := by
  show compNB 2000 (a1g2KindInit S b) = true; unfold a1g2KindInit
  refine compNB_mono (K := 1500 + 400 + 1) (by decide) ?_
  refine compNB_bind (K1 := 1500) (K2 := 400) (compNB_mapComp_tlAuthSigDdh (K := 1500) ?_) (by nb_rfl)
  simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.a1g2InitDsl,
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
  let F := AuthKindFuels.ofBudget S b
  exact compNB_dispatchAuthQ 6000 25000 rfl
    (compNB_a1gArm_initPrin F) (compNB_a1gArm_corrupt F) (compNB_a1gArm_genSPKH F) (compNB_a1gArm_genOPK F)
    (compNB_a1gArm_sendH S F true) (compNB_a1gArm_sendH S F false)
    (compNB_a1gArm_recv S F true) (compNB_a1gArm_recv S F false)
    (compNB_a1gArm_roQuery F) (compNB_a1gArm_roRootQueryH F)
    (compNB_a1gArm_revealDh F) (compNB_a1gArm_registerKey F)

theorem a1g2H_finish_nb (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compNB 2000 (a1g2KindProgH S b).finish = true := by
  show compNB 2000 (a1g2KindFinish S b) = true
  unfold a1g2KindFinish
  exact compNB_mono (K := 1985 + 10 + 5) (by decide) (compNB_liftGdh1 (K := 1985) (Ke := 10) rfl (by nb_rfl))

theorem ckH_init_nb (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) : compNB (1000 + 10 + 10) (prfCk1KeyKindProgH S b).init = true := by
  simp only [prfCk1KeyKindProgH, prfCkKindInitC]; refine compNB_shadowInitC ?_ rfl
  exact compNB_mono (K := 700 + 250 + 1) (by decide) (compNB_bind (K1 := 700) (K2 := 250) (compNB_mapComp_tlAuthPrim (K := 700) (by nb_rfl)) (by nb_rfl))
theorem ckH_finish_nb (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) : compNB (1000 + 10) (prfCk1KeyKindProgH S b).finish = true := by
  simp only [prfCk1KeyKindProgH, prfCkKindFinishC]; refine compNB_shadowFstC ?_
  exact compNB_mono (K := 10 + 980 + 1) (by decide) (compNB_bind (K1 := 10) (K2 := 980) (by nb_rfl) ((compNB_rename 980 _ _).trans (compNB_mapComp_tlAuthPrim (K := 980) (by nb_rfl))))

theorem ckH_handle_nb (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compNB (8 * 6000 + 4 * 36000 + 35) (prfCk1KeyKindProgH S b).handle = true := by
  simp only [prfCk1KeyKindProgH, prfCkKindHandleC]
  let F := AuthKindFuels.ofBudget S b
  refine compNB_dispatchAuthQ 6000 36000 rfl
    (compNB_shadowArmC (compNB_ckBaseArmC S (legMapNB_fixedKB_initPrin F)))
    (compNB_shadowArmC (compNB_ckBaseArmC S (legMapNB_fixedKB_corrupt F)))
    (compNB_shadowArmC (compNB_ckBaseArmC S (legMapNB_fixedKB_genSpk F)))
    (compNB_shadowArmC (compNB_ckBaseArmC S (legMapNB_fixedKB_genOpk F)))
    ?_ ?_ ?_ ?_
    (compNB_shadowArmC (compNB_mono (K := 2500 + 60 + 1) (by decide)
      (compNB_bind (K1 := 2500) (K2 := 60) (compNB_roFixedShadowArmC _ F.K_cap (by nb_rfl) (by nb_rfl)) (by nb_rfl))))
    (compNB_shadowArmC (compNB_mono (K := 2500 + 60 + 1) (by decide)
      (compNB_bind (K1 := 2500) (K2 := 60) (compNB_roRootFixedShadowArmC _ F.K_cap (by nb_rfl) (by nb_rfl)) (by nb_rfl))))
    (compNB_shadowArmC (K := 5980) (by nb_rfl))
    (compNB_shadowArmC (compNB_ckBaseArmC S legMapNB_fixedKB_register))
  all_goals
    refine compNB_shadowBind2C (K1 := 30970) (K2 := 4000) (K3 := 1000)
      (compNB_liftAuthPrim1_leg (K := 30935) (Ke := 30) (by nb_rfl) (Nat.ble_eq_true_of_le ?_))
      (compNB_mono (K := 3800) (by decide) (compNB_syncFixedShadowRespC F.K_cap (by nb_rfl) (by nb_rfl)))
      (by nb_rfl)
    simp only [legMapNodes_letV, legMapNodes_bindV, legMapNodes]
    add_le_sub [legMapNodes_authCkSendKB, legMapNodes_authCkRecvKB]

theorem mkH_init_nb (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) : compNB (1000 + 10 + 10) (prfMsgKeys1KeyKindProgH S b).init = true := by
  simp only [prfMsgKeys1KeyKindProgH, prfMkKindInitC]; refine compNB_shadowInitC ?_ rfl
  exact compNB_mono (K := 700 + 250 + 1) (by decide) (compNB_bind (K1 := 700) (K2 := 250) (compNB_mapComp_tlPrfMk (K := 700) (by nb_rfl)) (by nb_rfl))
theorem mkH_finish_nb (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) : compNB (1000 + 10) (prfMsgKeys1KeyKindProgH S b).finish = true := by
  simp only [prfMsgKeys1KeyKindProgH, prfMkKindFinishC]; refine compNB_shadowFstC ?_
  exact compNB_mono (K := 10 + 980 + 1) (by decide) (compNB_bind (K1 := 10) (K2 := 980) (by nb_rfl) ((compNB_rename 980 _ _).trans (compNB_mapComp_tlPrfMk (K := 980) (by nb_rfl))))

theorem mkH_handle_nb (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compNB (8 * 6000 + 4 * 50000 + 35) (prfMsgKeys1KeyKindProgH S b).handle = true := by
  simp only [prfMsgKeys1KeyKindProgH, prfMkKindHandleC]
  let F := AuthKindFuels.ofBudget S b
  refine compNB_mono (K := 8 * 5200 + 4 * 51600 + 35) (by decide)
    (compNB_dispatchAuthQ 5200 51600 rfl
      (compNB_shadowArmC (compNB_mkBaseArmC S (legMapNB_fixedKB_initPrin F)))
      (compNB_shadowArmC (compNB_mkBaseArmC S (legMapNB_fixedKB_corrupt F)))
      (compNB_shadowArmC (compNB_mkBaseArmC S (legMapNB_fixedKB_genSpk F)))
      (compNB_shadowArmC (compNB_mkBaseArmC S (legMapNB_fixedKB_genOpk F)))
      ?_ ?_ ?_ ?_
      (compNB_shadowArmC (compNB_mono (K := 2500 + 80 + 1) (by decide)
        (compNB_bind (K1 := 2500) (K2 := 80) (compNB_roFixedShadowArmC _ F.K_cap (by nb_rfl) (by nb_rfl)) (by nb_rfl))))
      (compNB_shadowArmC (compNB_mono (K := 2500 + 80 + 1) (by decide)
        (compNB_bind (K1 := 2500) (K2 := 80) (compNB_roRootFixedShadowArmC _ F.K_cap (by nb_rfl) (by nb_rfl)) (by nb_rfl))))
      (compNB_shadowArmC (K := 5180) (by nb_rfl))
      (compNB_shadowArmC (compNB_mkBaseArmC S legMapNB_fixedKB_register)))
  all_goals
    refine compNB_shadowBindC (K1 := 47930) (K2 := 3640)
      (compNB_liftPrfMk1_leg (K := 47895) (Ke := 30) (by nb_rfl) (Nat.ble_eq_true_of_le ?_))
      (compNB_mono (K := 3600 + 30 + 1) (by decide)
        (compNB_bind (K1 := 3600) (K2 := 30) (compNB_syncRoBothC F.K_cap
          (by simp only [exprNB, fixedRoCacheE, exprNodes, exprNodes_liftExpr1, Expr.v0]; nb_rfl)
          (by simp only [exprNB, fixedRootRoCacheE, exprNodes, exprNodes_liftExpr1, Expr.v0]; nb_rfl)
          (by nb_rfl)) (by nb_rfl)))
    simp only [legMapNodes_letV, legMapNodes_bindV, legMapNodes_liftPrimComp, legMapNodes]
    add_le_sub [legMapNodes_authMkSendPreKB, legMapNodes_authMkRecvPreKB, legMapNodes_mkPostRunC]

theorem hmH_init_nb (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) : compNB (1000 + 10 + 10) (prfHmac1KeyKindProgH S b).init = true := by
  simp only [prfHmac1KeyKindProgH, prfHmacKindInitC]; refine compNB_shadowInitC ?_ rfl
  exact compNB_mono (K := 700 + 250 + 1) (by decide) (compNB_bind (K1 := 700) (K2 := 250) (compNB_mapComp_tlPrfHmac (K := 700) (by nb_rfl)) (by nb_rfl))
theorem hmH_finish_nb (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) : compNB (1000 + 10) (prfHmac1KeyKindProgH S b).finish = true := by
  simp only [prfHmac1KeyKindProgH, prfHmacKindFinishC]; refine compNB_shadowFstC ?_
  exact compNB_mono (K := 10 + 980 + 1) (by decide) (compNB_bind (K1 := 10) (K2 := 980) (by nb_rfl) ((compNB_rename 980 _ _).trans (compNB_mapComp_tlPrfHmac (K := 980) (by nb_rfl))))

theorem hmH_handle_nb (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compNB (8 * 6000 + 4 * 36000 + 35) (prfHmac1KeyKindProgH S b).handle = true := by
  simp only [prfHmac1KeyKindProgH, prfHmacKindHandleC]
  let F := AuthKindFuels.ofBudget S b
  refine compNB_dispatchAuthQ 6000 36000 rfl
    (compNB_shadowArmC (compNB_hmBaseArmC S (legMapNB_fixedKB_initPrin F)))
    (compNB_shadowArmC (compNB_hmBaseArmC S (legMapNB_fixedKB_corrupt F)))
    (compNB_shadowArmC (compNB_hmBaseArmC S (legMapNB_fixedKB_genSpk F)))
    (compNB_shadowArmC (compNB_hmBaseArmC S (legMapNB_fixedKB_genOpk F)))
    ?_ ?_ ?_ ?_
    (compNB_shadowArmC (compNB_mono (K := 2500 + 60 + 1) (by decide)
      (compNB_bind (K1 := 2500) (K2 := 60) (compNB_roFixedShadowArmC _ F.K_cap (by nb_rfl) (by nb_rfl)) (by nb_rfl))))
    (compNB_shadowArmC (compNB_mono (K := 2500 + 60 + 1) (by decide)
      (compNB_bind (K1 := 2500) (K2 := 60) (compNB_roRootFixedShadowArmC _ F.K_cap (by nb_rfl) (by nb_rfl)) (by nb_rfl))))
    (compNB_shadowArmC (K := 5980) (by nb_rfl))
    (compNB_shadowArmC (compNB_hmBaseArmC S legMapNB_fixedKB_register))
  all_goals
    refine compNB_shadowBindC (K1 := 31970) (K2 := 4000)
      (compNB_liftPrfHmac1_leg (K := 31935) (Ke := 30) (by nb_rfl) (Nat.ble_eq_true_of_le ?_))
      (compNB_mono (K := 3600 + 30 + 1) (by decide)
        (compNB_bind (K1 := 3600) (K2 := 30) (compNB_syncRoBothC F.K_cap
          (by simp only [exprNB, fixedRoCacheE, exprNodes, exprNodes_liftExpr1, Expr.v0]; nb_rfl)
          (by simp only [exprNB, fixedRootRoCacheE, exprNodes, exprNodes_liftExpr1, Expr.v0]; nb_rfl)
          (by nb_rfl)) (by nb_rfl)))
    simp only [legMapNodes_letV, legMapNodes_bindV, legMapNodes_liftPrimComp]
    add_le_sub [legMapNodes_hmSendKC, legMapNodes_hmRecvKC, legMapNodes_hmPostRunC]

end Computational.Proofs.WordRAM.Compile.PqMFNodesAuth1

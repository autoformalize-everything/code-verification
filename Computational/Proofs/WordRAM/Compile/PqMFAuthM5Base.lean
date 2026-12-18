/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileSim2On  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompOpsBLemmas  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFNodesAuth1  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFTightRawAuth  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqQueriesInLift  -- proof-setup: allow-public-import

import Computational.Proofs.WordRAM.Compile.LenAIRfl
import Computational.Proofs.WordRAM.Form1.PqOpsShadowAuth

/-!
# Shared Compile-Stats & Static-Filter Combinators for Audit-M5 Reductions (`PqMFAuthM5Base`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqMFAuthM5Base

open OracleSpec
open CodeSize (compNodes exprNodes)
open CompCompileOn (QueriesIn)
open CompOpsBLemmas (compOpsB_bind compOpsB_caseSum compOpsB_iteD compOpsB_rename exprOpsB_rename)
open CompileSim2On (RedQueriesIn2)
open CompileSimOn (RedQueriesIn)
open Computational.Proofs.SignalPqxdh.AtomicLift (AtomicIface TagLift compRename embedTy mapAuthPrimQuery
  mapComp mapExpr mapOpExpr mapSamp mapSampH tlAuthGapDh tlAuthPrim tlAuthSigDdh tlPrfHmac tlPrfMk)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (aDrKeyAtomicE
  aNoneAtomicE aRootKdfAtomicE authQueryAtomicTy authRespAtomicTy dispatchAuthQ roBothAvlTy
  roRootShadowStepC roShadowStepC syncRoBothC syncRoHeadB192C syncRoHeadPair32C)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (authM5AtomicTy
  authM5ShadowStTy liftM5Comp1 liftM5PrimChal1 m5HasWonE m5RoCacheE m5RootRoCacheE m5SetRoCacheE
  m5SetRootRoCacheE roM5ShadowArmC roRootM5ShadowArmC syncM5ShadowRespC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shadowArmC
  shadowBindC shadowFstC shadowInitC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlInsertAtPathC
  avlPathItemTy avlSearchB192C avlSearchPair32C avlTy)
open Form1.Pqxdh.Desc (compQueries compSamps isPqMFTbl0Op)
open PqAuthMFTable (pqAuthExtraOpB pqAuthMFOpB)
open PqMFNodesAuth1 (compNB_roRootShadowStepC compNB_roShadowStepC compNB_syncRoBothC
  legMapNodes_liftPrimComp)
open PqMFNodesKeyInd (compNB compNB_bind compNB_mapComp_tlAuthGapDh compNB_mapComp_tlAuthPrim
  compNB_mapComp_tlAuthSigDdh compNB_mapComp_tlPrfHmac compNB_mapComp_tlPrfMk compNB_mono
  compNB_rename compNB_ret exprNB exprNodes_rename legMapNB legMapNodes)
open PqMFTable (pqLitK pqMFOpB)
open PqMFTightAuth (authPhaseB authPhaseB_bind authPhaseB_caseOpt authPhaseB_mono authPhaseB_rename
  compQueries_rename compSamps_rename exprLenB of_authPhaseB of_exprLenB pqAuthTightCompLen
  pqAuthTightCompLen_rename pqAuthTightExprLen pqAuthTightExprLen_rename pqAuthTightOpLen)
open PqQueriesInLift (qin_compRename qin_mapComp)
open SitesBudgetV (compOpsB exprOpsB)
open _root_.ReductionDsl (Comp CostedReduction Expr GameCodec Iface Ops PB Sig
  TwoStageCostedReduction Ty Var pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh.LegacyCosted (ChallengerOracle PSamp pqChalIface pqPrimIface pqSamplers
  pqSig pqxdhOps)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (liftPrimComp)

section Lifts

variable {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {A : AtomicIface T}

theorem compNB_liftM5Comp1 (tl : TagLift I A) {K Ke : ℕ} {a r : Ty pqSig}
    {c : Comp pqxdhOps I [a] r} {Γ} {e : Expr pqAtomicOps Γ (embedTy a)}
    (he : exprNB Ke e = true) (hc : compNB K (mapComp tl c) = true) :
    compNB (K + Ke + 5) (liftM5Comp1 tl c e) = true :=
  compNB_mono (K := (Ke + 1) + K + 1) (by omega)
    (compNB_bind (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true he; dsimp only [compNodes]; omega))
      (Eq.trans (compNB_rename K (mapComp tl c) _) hc))

theorem compNB_liftM5PrimChal1 {C : ChallengerOracle}
    {A : AtomicIface (_root_.SignalPqxdh.PrimBaseSpec + C.spec)} (tl : TagLift (pqChalIface C) A)
    {K Ke : ℕ} {a r : Ty pqSig} {c : Comp pqxdhOps pqPrimIface [a] r} {Γ}
    {e : Expr pqAtomicOps Γ (embedTy a)} (he : exprNB Ke e = true)
    (hc : compNB K (mapComp tl (liftPrimComp (C := C) c)) = true) :
    compNB (K + Ke + 5) (liftM5PrimChal1 tl c e) = true := compNB_liftM5Comp1 tl he hc

theorem authPhaseB_liftM5Comp1 (tl : TagLift I A) {L S Q Le : ℕ} {a r : Ty pqSig}
    {c : Comp pqxdhOps I [a] r} {Γ} {e : Expr pqAtomicOps Γ (embedTy a)}
    (he : exprLenB Le e = true) (hc : authPhaseB L S Q (mapComp tl c) = true) :
    authPhaseB (L + Le + 10) S Q (liftM5Comp1 tl c e) = true := by
  have hRet : authPhaseB Le 0 0 (Comp.ret (I := A.toIface) e) = true := by
    simp only [authPhaseB, Bool.and_eq_true]
    exact ⟨⟨Nat.ble_eq_true_of_le (of_exprLenB he), Nat.ble_eq_true_of_le le_rfl⟩, Nat.ble_eq_true_of_le le_rfl⟩
  exact authPhaseB_mono (L := Le + L + 6) (S := 0 + S) (Q := 0 + Q) (by omega) (by omega) (by omega)
    (authPhaseB_bind hRet (Eq.trans (authPhaseB_rename L S Q (mapComp tl c) _) hc))

theorem authPhaseB_liftM5PrimChal1 {C : ChallengerOracle}
    {A : AtomicIface (_root_.SignalPqxdh.PrimBaseSpec + C.spec)} (tl : TagLift (pqChalIface C) A)
    {L S Q Le : ℕ} {a r : Ty pqSig} {c : Comp pqxdhOps pqPrimIface [a] r} {Γ}
    {e : Expr pqAtomicOps Γ (embedTy a)} (he : exprLenB Le e = true)
    (hc : authPhaseB L S Q (mapComp tl (liftPrimComp (C := C) c)) = true) :
    authPhaseB (L + Le + 10) S Q (liftM5PrimChal1 tl c e) = true := authPhaseB_liftM5Comp1 tl he hc

theorem compOpsB_liftM5Comp1 (tl : TagLift I A) (p : pqAtomicOps.Op → Bool)
    {a r : Ty pqSig} {c : Comp pqxdhOps I [a] r} {Γ} {e : Expr pqAtomicOps Γ (embedTy a)}
    (he : exprOpsB p e = true) (hc : compOpsB p (mapComp tl c) = true) :
    compOpsB p (liftM5Comp1 tl c e) = true :=
  compOpsB_bind (by simpa [compOpsB] using he) (by rw [compOpsB_rename]; exact hc)

theorem compOpsB_liftM5PrimChal1 {C : ChallengerOracle}
    {A : AtomicIface (_root_.SignalPqxdh.PrimBaseSpec + C.spec)} (tl : TagLift (pqChalIface C) A)
    (p : pqAtomicOps.Op → Bool) {a r : Ty pqSig} {c : Comp pqxdhOps pqPrimIface [a] r} {Γ}
    {e : Expr pqAtomicOps Γ (embedTy a)} (he : exprOpsB p e = true)
    (hc : compOpsB p (mapComp tl (liftPrimComp (C := C) c)) = true) :
    compOpsB p (liftM5PrimChal1 tl c e) = true := compOpsB_liftM5Comp1 tl p he hc

theorem qin_liftM5Comp1 (tl : TagLift I A) {U : A.toIface.Tag → Prop} {a r : Ty pqSig}
    {c : Comp pqxdhOps I [a] r} {Γ} {e : Expr pqAtomicOps Γ (embedTy a)}
    (hc : QueriesIn U (mapComp tl c)) : QueriesIn U (liftM5Comp1 tl c e) := ⟨trivial, qin_compRename hc⟩

end Lifts

section AtomicIfaceRules

variable {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}

theorem compNB_ite (Kc Kt Ke : ℕ) {Γ t} {c : Expr pqAtomicOps Γ .bool} {a b : Comp pqAtomicOps I Γ t}
    (hc : exprNB Kc c = true) (ht : compNB Kt a = true) (he : compNB Ke b = true) :
    compNB (Kc + Kt + Ke + 1) (.ite c a b) = true := by
  have := Nat.le_of_ble_eq_true hc; have := Nat.le_of_ble_eq_true ht; have := Nat.le_of_ble_eq_true he
  exact Nat.ble_eq_true_of_le (by dsimp only [compNodes]; omega)

theorem authPhaseB_ite {Lc Lt St Qt Le Se Qe : ℕ} {Γ t} {c : Expr pqAtomicOps Γ .bool}
    {a b : Comp pqAtomicOps I Γ t} (hc : exprLenB Lc c = true) (ht : authPhaseB Lt St Qt a = true)
    (he : authPhaseB Le Se Qe b = true) :
    authPhaseB (Lc + Lt + Le + 20) (St + Se) (Qt + Qe) (.ite c a b) = true := by
  have := of_exprLenB hc; obtain ⟨_, _, _⟩ := of_authPhaseB ht; obtain ⟨_, _, _⟩ := of_authPhaseB he
  simp only [authPhaseB, Bool.and_eq_true]
  exact ⟨⟨Nat.ble_eq_true_of_le (by dsimp only [pqAuthTightCompLen]; omega),
    Nat.ble_eq_true_of_le (by dsimp only [compSamps]; omega)⟩,
    Nat.ble_eq_true_of_le (by dsimp only [compQueries]; omega)⟩

theorem qin_shadowInitC {U : I.Tag → Prop} {u σR sh Γ} {c : Comp pqAtomicOps I Γ (.prod u σR)}
    {sh0 : Expr pqAtomicOps (.prod u σR :: Γ) sh} (hc : QueriesIn U c) :
    QueriesIn U (shadowInitC c sh0) := ⟨hc, trivial⟩

theorem qin_shadowFstC {U : I.Tag → Prop} {σR sh r Γ} {c : Comp pqAtomicOps I (σR :: Γ) r}
    (hc : QueriesIn U c) : QueriesIn U (shadowFstC (sh := sh) c) := ⟨trivial, qin_compRename hc⟩

theorem qin_shadowArmC {U : I.Tag → Prop} {a σR sh r Γ}
    {arm : Comp pqAtomicOps I (a :: σR :: Γ) (.prod r σR)} (h : QueriesIn U arm) :
    QueriesIn U (shadowArmC (sh := sh) arm) := ⟨trivial, ⟨qin_compRename h, trivial⟩⟩

theorem qin_shadowBindC {U : I.Tag → Prop} {a σR sh t r Γ}
    {pre : Comp pqAtomicOps I (a :: σR :: sh :: Γ) (.prod t sh)}
    {post : Comp pqAtomicOps I (t :: a :: σR :: Γ) (.prod r σR)}
    (h1 : QueriesIn U pre) (h2 : QueriesIn U post) : QueriesIn U (shadowBindC pre post) :=
  ⟨trivial, ⟨trivial, ⟨qin_compRename h1, ⟨⟨trivial, qin_compRename h2⟩, trivial⟩⟩⟩⟩

theorem qin_syncM5ShadowRespC {U : I.Tag → Prop} (cap : ℕ) {Γ}
    (rsmE : Expr pqAtomicOps Γ (.prod authRespAtomicTy authM5AtomicTy))
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy) :
    QueriesIn U (syncM5ShadowRespC (I := I) cap rsmE roBothE) := by
  simp [syncM5ShadowRespC, syncRoBothC, syncRoHeadB192C, syncRoHeadPair32C,
    avlSearchB192C, avlSearchPair32C, avlInsertAtPathC, QueriesIn]

theorem qin_roM5ShadowArmC (A : AtomicIface T) {U : A.toIface.Tag → Prop} (checkAuth : Bool)
    (cap : ℕ) {Γ} (msE : Expr pqAtomicOps Γ authM5ShadowStTy) (secE : Expr pqAtomicOps Γ (PB 192)) :
    QueriesIn U (roM5ShadowArmC A checkAuth cap msE secE) := by
  cases checkAuth <;>
    simp [roM5ShadowArmC, roShadowStepC, avlSearchB192C, avlInsertAtPathC, mapSamp, QueriesIn]

theorem qin_roRootM5ShadowArmC (A : AtomicIface T) {U : A.toIface.Tag → Prop} (checkAuth : Bool)
    (cap : ℕ) {Γ} (msE : Expr pqAtomicOps Γ authM5ShadowStTy)
    (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))) :
    QueriesIn U (roRootM5ShadowArmC A checkAuth cap msE inpE) := by
  cases checkAuth <;>
    simp [roRootM5ShadowArmC, roRootShadowStepC, avlSearchPair32C, avlInsertAtPathC, mapSamp, QueriesIn]

end AtomicIfaceRules

theorem qin_liftPrimComp {C : ChallengerOracle} {U : (pqChalIface C).Tag → Prop}
    {Γ t} {c : Comp pqxdhOps pqPrimIface Γ t} (h : QueriesIn (fun g => U (Sum.inl g)) c) :
    QueriesIn U (liftPrimComp (C := C) c) := by
  induction c with
  | ret _ | sample _ _ => trivial
  | query _ _ => exact h
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      exact ⟨ih1 h.1, ih2 h.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih h

theorem qin_liftM5PrimChal1 {C : ChallengerOracle}
    {A : AtomicIface (_root_.SignalPqxdh.PrimBaseSpec + C.spec)} (tl : TagLift (pqChalIface C) A)
    {U : A.toIface.Tag → Prop} {a r : Ty pqSig} {c : Comp pqxdhOps pqPrimIface [a] r}
    {Γ} {e : Expr pqAtomicOps Γ (embedTy a)}
    (hc : QueriesIn (fun g => ∀ (Γ' : List (Ty pqAtomicSig)) e',
      QueriesIn U (tl.mapQuery (Γ := Γ') (Sum.inl g) e')) c) :
    QueriesIn U (liftM5PrimChal1 tl c e) :=
  qin_liftM5Comp1 tl (qin_mapComp tl (qin_liftPrimComp hc))

section CompQueriesB

variable {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}

@[expose] def compQueriesB (p : I.Tag → Bool) : {Γ : List (Ty S₀)} → {t : Ty S₀} → Comp O I Γ t → Bool
  | _, _, .ret _ | _, _, .sample _ _ => true
  | _, _, .query g _ => p g
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      compQueriesB p c && compQueriesB p k
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => compQueriesB p b

theorem queriesIn_of_compQueriesB_prop {U : I.Tag → Prop} (p : I.Tag → Bool)
    (hp : ∀ g, p g = true → U g) :
    ∀ {Γ t} (c : Comp O I Γ t), compQueriesB p c = true → QueriesIn U c
  | _, _, .ret _, _ | _, _, .sample _ _, _ => trivial
  | _, _, .query g _, h => hp g h
  | _, _, .bind c k, h | _, _, .ite _ c k, h | _, _, .caseOpt _ c k, h | _, _, .caseSum _ c k, h => by
      simp only [compQueriesB, Bool.and_eq_true] at h
      exact ⟨queriesIn_of_compQueriesB_prop p hp c h.1, queriesIn_of_compQueriesB_prop p hp k h.2⟩
  | _, _, .iter _ _ b, h | _, _, .findM _ _ b, h | _, _, .anyM _ _ b, h | _, _, .mapM _ _ b, h
  | _, _, .consumeFirstM _ _ b _, h | _, _, .foldM _ _ _ b, h => queriesIn_of_compQueriesB_prop p hp b h

theorem queriesIn_of_compQueriesB {p : I.Tag → Bool} {Γ t} {c : Comp O I Γ t}
    (h : compQueriesB p c = true) : QueriesIn (fun g => p g = true) c :=
  queriesIn_of_compQueriesB_prop p (fun _ h => h) c h

theorem compQueriesB_of_queriesIn {p : I.Tag → Bool} {Γ t} {c : Comp O I Γ t}
    (h : QueriesIn (fun g => p g = true) c) : compQueriesB p c = true := by
  induction c with
  | ret _ | sample _ _ => rfl
  | query _ _ => exact h
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp only [compQueriesB, ih1 h.1, ih2 h.2, Bool.and_self]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih h

theorem queriesIn_mono {U V : I.Tag → Prop} (hUV : ∀ g, U g → V g) {Γ t} {c : Comp O I Γ t}
    (h : QueriesIn U c) : QueriesIn V c := by
  induction c with
  | ret _ | sample _ _ => trivial
  | query _ _ => exact hUV _ h
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      exact ⟨ih1 h.1, ih2 h.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih h

theorem redQueriesIn_mono {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S₀ G}
    {rIn aIn aOut out : Ty S₀} {U V : I.Tag → Prop} (hUV : ∀ g, U g → V g)
    {R : CostedReduction O I G Cd rIn aIn aOut out} (h : RedQueriesIn U R) : RedQueriesIn V R :=
  ⟨queriesIn_mono hUV h.init, queriesIn_mono hUV h.handle, queriesIn_mono hUV h.finish⟩

theorem redQueriesIn2_mono {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S₀ G}
    {rIn aIn aOut ch rIn2 out : Ty S₀} {U V : I.Tag → Prop} (hUV : ∀ g, U g → V g)
    {R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out} (h : RedQueriesIn2 U R) :
    RedQueriesIn2 V R :=
  ⟨queriesIn_mono hUV h.init, queriesIn_mono hUV h.handlePre, queriesIn_mono hUV h.chDone,
   queriesIn_mono hUV h.resume, queriesIn_mono hUV h.handlePost, queriesIn_mono hUV h.finish⟩

theorem compQueriesB_rename (p : I.Tag → Bool) {Γ Δ t} (f : ∀ {a}, Var Γ a → Var Δ a)
    (c : Comp O I Γ t) : compQueriesB p (compRename f c) = compQueriesB p c := by
  induction c generalizing Δ with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp only [compRename, compQueriesB, ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => simp only [compRename, compQueriesB, ih]

theorem compQueriesB_bind {p : I.Tag → Bool} {Γ a b} {c : Comp O I Γ a} {k : Comp O I (a :: Γ) b}
    (hc : compQueriesB p c = true) (hk : compQueriesB p k = true) :
    compQueriesB p (.bind c k) = true := by simp only [compQueriesB, hc, hk, Bool.and_self]

theorem compQueriesB_caseSum {p : I.Tag → Bool} {Γ a b r} {e : Expr O Γ (.sum a b)}
    {l : Comp O I (a :: Γ) r} {d : Comp O I (b :: Γ) r}
    (hl : compQueriesB p l = true) (hd : compQueriesB p d = true) :
    compQueriesB p (.caseSum e l d) = true := by simp only [compQueriesB, hl, hd, Bool.and_self]

theorem compQueriesB_shadowArmC {p : I.Tag → Bool} {a σR sh r Γ}
    {arm : Comp O I (a :: σR :: Γ) (.prod r σR)} (h : compQueriesB p arm = true) :
    compQueriesB p (shadowArmC (sh := sh) arm) = true := by
  simp only [shadowArmC, compQueriesB, compQueriesB_rename, h, Bool.and_self]

theorem compQueriesB_shadowFstC {p : I.Tag → Bool} {σR sh r Γ} {c : Comp O I (σR :: Γ) r}
    (h : compQueriesB p c = true) : compQueriesB p (shadowFstC (sh := sh) c) = true := by
  simp only [shadowFstC, compQueriesB, compQueriesB_rename, h, Bool.and_self]

theorem compQueriesB_shadowInitC {p : I.Tag → Bool} {u σR sh Γ} {c : Comp O I Γ (.prod u σR)}
    {sh0 : Expr O (.prod u σR :: Γ) sh} (h : compQueriesB p c = true) :
    compQueriesB p (shadowInitC c sh0) = true := by
  simp only [shadowInitC, compQueriesB, h, Bool.and_self]

theorem compQueriesB_shadowBindC {p : I.Tag → Bool} {a σR sh t r Γ}
    {pre : Comp O I (a :: σR :: sh :: Γ) (.prod t sh)}
    {post : Comp O I (t :: a :: σR :: Γ) (.prod r σR)}
    (h1 : compQueriesB p pre = true) (h2 : compQueriesB p post = true) :
    compQueriesB p (shadowBindC pre post) = true := by
  simp only [shadowBindC, compQueriesB, compQueriesB_rename, h1, h2, Bool.and_self]

end CompQueriesB

theorem compQueriesB_mapSampH {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    (A : AtomicIface T) (hsmp : I.smp = pqSamplers) (p : A.toIface.Tag → Bool) {Γ} (s : I.smp.Samp) :
    compQueriesB p (mapSampH A hsmp (Γ := Γ) s) = true := by
  revert hsmp s; rcases I with ⟨_, _, _, _, _, _, _, _, smp⟩; intro hsmp
  dsimp only at hsmp ⊢; cases hsmp; intro s; cases s <;> rfl

theorem compQueriesB_mapComp {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {A : AtomicIface T} (tl : TagLift I A) (p : A.toIface.Tag → Bool) (q : I.Tag → Bool)
    (hq : ∀ g {Γ} e, q g = true → compQueriesB p (tl.mapQuery (Γ := Γ) g e) = true) :
    ∀ {Γ t} (c : Comp pqxdhOps I Γ t), compQueriesB q c = true → compQueriesB p (mapComp tl c) = true
  | _, _, .ret _, _ => rfl
  | _, _, .sample s _, _ => compQueriesB_mapSampH A tl.hsmp p s
  | _, _, .query g _, h => hq g _ h
  | _, _, .bind c k, h | _, _, .ite _ c k, h | _, _, .caseOpt _ c k, h | _, _, .caseSum _ c k, h => by
      simp only [compQueriesB, Bool.and_eq_true] at h
      simp only [mapComp, compQueriesB, compQueriesB_mapComp tl p q hq c h.1,
        compQueriesB_mapComp tl p q hq k h.2, Bool.and_self]
  | _, _, .iter _ _ b, h | _, _, .findM _ _ b, h | _, _, .anyM _ _ b, h
  | _, _, .mapM _ _ b, h | _, _, .consumeFirstM _ _ b _, h | _, _, .foldM _ _ _ b, h =>
      compQueriesB_mapComp tl p q hq b h

theorem compQueriesB_liftM5Comp1 {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {A : AtomicIface T} (tl : TagLift I A) (p : A.toIface.Tag → Bool) {a r : Ty pqSig}
    {c : Comp pqxdhOps I [a] r} {Γ} {e : Expr pqAtomicOps Γ (embedTy a)}
    (hc : compQueriesB p (mapComp tl c) = true) : compQueriesB p (liftM5Comp1 tl c e) = true := by
  simp only [liftM5Comp1, compQueriesB, compQueriesB_rename, hc, Bool.and_self]

theorem compQueriesB_dispatchAuthQ {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {p : I.Tag → Bool} {Γ out} {qE : Expr pqAtomicOps Γ authQueryAtomicTy}
    {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12}
    (h1 : compQueriesB p a1 = true) (h2 : compQueriesB p a2 = true)
    (h3 : compQueriesB p a3 = true) (h4 : compQueriesB p a4 = true)
    (h5 : compQueriesB p a5 = true) (h6 : compQueriesB p a6 = true)
    (h7 : compQueriesB p a7 = true) (h8 : compQueriesB p a8 = true)
    (h9 : compQueriesB p a9 = true) (h10 : compQueriesB p a10 = true)
    (h11 : compQueriesB p a11 = true) (h12 : compQueriesB p a12 = true) :
    compQueriesB p (dispatchAuthQ (I := I) (out := out) qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) = true := by
  simp only [dispatchAuthQ, compQueriesB, compQueriesB_rename,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, Bool.and_self]

theorem compQueriesB_syncM5ShadowRespC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {p : I.Tag → Bool} (cap : ℕ) {Γ}
    (rsmE : Expr pqAtomicOps Γ (.prod authRespAtomicTy authM5AtomicTy))
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy) :
    compQueriesB p (syncM5ShadowRespC (I := I) cap rsmE roBothE) = true :=
  compQueriesB_of_queriesIn (qin_syncM5ShadowRespC cap rsmE roBothE)

theorem compQueriesB_roM5ShadowArmC {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    {p : A.toIface.Tag → Bool} (checkAuth : Bool) (cap : ℕ) {Γ}
    (msE : Expr pqAtomicOps Γ authM5ShadowStTy) (secE : Expr pqAtomicOps Γ (PB 192)) :
    compQueriesB p (roM5ShadowArmC A checkAuth cap msE secE) = true :=
  compQueriesB_of_queriesIn (qin_roM5ShadowArmC A checkAuth cap msE secE)

theorem compQueriesB_roRootM5ShadowArmC {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    {p : A.toIface.Tag → Bool} (checkAuth : Bool) (cap : ℕ) {Γ}
    (msE : Expr pqAtomicOps Γ authM5ShadowStTy)
    (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))) :
    compQueriesB p (roRootM5ShadowArmC A checkAuth cap msE inpE) = true :=
  compQueriesB_of_queriesIn (qin_roRootM5ShadowArmC A checkAuth cap msE inpE)

/-! ## Legacy-AST Transfer Combinators (`compNB`, `authPhaseB`, `compOpsB`, `compQueriesB`) -/

section LegacyTransfer

local macro "base_rfl" : tactic => `(tactic| as_aux_lemma => kernel_rfl)

/-! ### 1. Legacy `compNB` M5 lifts & shadow helpers -/

theorem legMapNB_liftPrimComp {C : ChallengerOracle} {K : Nat} {Γ : List (Ty pqSig)} {t : Ty pqSig}
    {c : Comp pqxdhOps pqPrimIface Γ t} (hc : legMapNB K c = true) :
    legMapNB K (liftPrimComp (C := C) c) = true := by
  simp only [legMapNB, legMapNodes_liftPrimComp]; exact hc

theorem compNB_liftM5Comp1_tlAuthPrim {K Ke : Nat} {a r : Ty pqSig}
    {c : Comp pqxdhOps pqPrimIface [a] r} {Γ} {e : Expr pqAtomicOps Γ (embedTy a)}
    (he : exprNB Ke e = true) (hc : legMapNB K c = true) :
    compNB (K + Ke + 5) (liftM5Comp1 tlAuthPrim c e) = true :=
  compNB_liftM5Comp1 tlAuthPrim he (compNB_mapComp_tlAuthPrim hc)

theorem compNB_liftM5Comp1_tlPrfMk {K Ke : Nat} {a r : Ty pqSig}
    {c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface [a] r} {Γ}
    {e : Expr pqAtomicOps Γ (embedTy a)}
    (he : exprNB Ke e = true) (hc : legMapNB K c = true) :
    compNB (K + Ke + 5) (liftM5Comp1 tlPrfMk c e) = true :=
  compNB_liftM5Comp1 tlPrfMk he (compNB_mapComp_tlPrfMk hc)

theorem compNB_liftM5Comp1_tlPrfHmac {K Ke : Nat} {a r : Ty pqSig}
    {c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface [a] r} {Γ}
    {e : Expr pqAtomicOps Γ (embedTy a)}
    (he : exprNB Ke e = true) (hc : legMapNB K c = true) :
    compNB (K + Ke + 5) (liftM5Comp1 tlPrfHmac c e) = true :=
  compNB_liftM5Comp1 tlPrfHmac he (compNB_mapComp_tlPrfHmac hc)

theorem compNB_liftM5PrimChal1_tlPrfMk {K Ke : Nat} {a r : Ty pqSig}
    {c : Comp pqxdhOps pqPrimIface [a] r} {Γ} {e : Expr pqAtomicOps Γ (embedTy a)}
    (he : exprNB Ke e = true) (hc : legMapNB K c = true) :
    compNB (K + Ke + 5) (liftM5PrimChal1 tlPrfMk c e) = true :=
  compNB_liftM5Comp1_tlPrfMk he (legMapNB_liftPrimComp hc)

theorem compNB_liftM5PrimChal1_tlPrfHmac {K Ke : Nat} {a r : Ty pqSig}
    {c : Comp pqxdhOps pqPrimIface [a] r} {Γ} {e : Expr pqAtomicOps Γ (embedTy a)}
    (he : exprNB Ke e = true) (hc : legMapNB K c = true) :
    compNB (K + Ke + 5) (liftM5PrimChal1 tlPrfHmac c e) = true :=
  compNB_liftM5Comp1_tlPrfHmac he (legMapNB_liftPrimComp hc)

theorem compNB_syncM5ShadowRespC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (cap : Nat) {Γ} {rsmE : Expr pqAtomicOps Γ (.prod authRespAtomicTy authM5AtomicTy)}
    {roBothE : Expr pqAtomicOps Γ roBothAvlTy}
    (hr : exprNB 20 rsmE = true) (hb : exprNB 20 roBothE = true) :
    compNB 3800 (syncM5ShadowRespC (I := I) cap rsmE roBothE) = true := by
  unfold syncM5ShadowRespC
  refine compNB_mono (K := 60 + (3600 + 30 + 1) + 1) (by decide) (compNB_bind ?_ (compNB_bind ?_ ?_))
  · exact compNB_mono (K := 59 + 1) (by decide) (compNB_ret (Nat.ble_eq_true_of_le (by
      have := Nat.le_of_ble_eq_true hr; have := Nat.le_of_ble_eq_true hb; simp only [exprNodes]; omega)))
  · exact compNB_syncRoBothC cap (by base_rfl) (by base_rfl) (by base_rfl)
  · exact compNB_mono (K := 29 + 1) (by decide) (compNB_ret (by base_rfl))

theorem compNB_roM5ShadowArmC {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    (checkAuth : Bool) (cap : Nat) {Γ}
    {msE : Expr pqAtomicOps Γ authM5ShadowStTy} {secE : Expr pqAtomicOps Γ (PB 192)}
    (hm : exprNB 30 msE = true) (hs : exprNB 20 secE = true) :
    compNB 2500 (roM5ShadowArmC A checkAuth cap msE secE) = true := by
  unfold roM5ShadowArmC
  refine compNB_mono (K := 60 + 2400 + 1) (by decide) (compNB_bind (K1 := 60) (K2 := 2400) ?_ ?_)
  · exact compNB_mono (K := 59 + 1) (by decide) (compNB_ret (Nat.ble_eq_true_of_le (by
      have := Nat.le_of_ble_eq_true hm; have := Nat.le_of_ble_eq_true hs; simp only [exprNodes]; omega)))
  · cases checkAuth
    · exact compNB_mono (K := 1800 + 300 + 1) (by decide)
        (compNB_bind (K1 := 1800) (K2 := 300) (compNB_roShadowStepC A cap (by base_rfl) (by base_rfl) (by base_rfl))
          (compNB_mono (K := 299 + 1) (by decide) (compNB_ret (by base_rfl))))
    · exact compNB_mono (K := 80 + 20 + 2200 + 1) (by decide)
        (compNB_ite 80 20 2200 (by base_rfl) (by base_rfl)
          (compNB_mono (K := 1800 + 300 + 1) (by decide)
            (compNB_bind (K1 := 1800) (K2 := 300) (compNB_roShadowStepC A cap (by base_rfl) (by base_rfl) (by base_rfl))
              (compNB_mono (K := 299 + 1) (by decide) (compNB_ret (by base_rfl))))))

theorem compNB_roRootM5ShadowArmC {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    (checkAuth : Bool) (cap : Nat) {Γ}
    {msE : Expr pqAtomicOps Γ authM5ShadowStTy} {inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))}
    (hm : exprNB 30 msE = true) (hi : exprNB 20 inpE = true) :
    compNB 2500 (roRootM5ShadowArmC A checkAuth cap msE inpE) = true := by
  unfold roRootM5ShadowArmC
  refine compNB_mono (K := 60 + 2400 + 1) (by decide) (compNB_bind (K1 := 60) (K2 := 2400) ?_ ?_)
  · exact compNB_mono (K := 59 + 1) (by decide) (compNB_ret (Nat.ble_eq_true_of_le (by
      have := Nat.le_of_ble_eq_true hm; have := Nat.le_of_ble_eq_true hi; simp only [exprNodes]; omega)))
  · cases checkAuth
    · exact compNB_mono (K := 1800 + 300 + 1) (by decide)
        (compNB_bind (K1 := 1800) (K2 := 300) (compNB_roRootShadowStepC A cap (by base_rfl) (by base_rfl) (by base_rfl))
          (compNB_mono (K := 299 + 1) (by decide) (compNB_ret (by base_rfl))))
    · exact compNB_mono (K := 80 + 20 + 2200 + 1) (by decide)
        (compNB_ite 80 20 2200 (by base_rfl) (by base_rfl)
          (compNB_mono (K := 1800 + 300 + 1) (by decide)
            (compNB_bind (K1 := 1800) (K2 := 300) (compNB_roRootShadowStepC A cap (by base_rfl) (by base_rfl) (by base_rfl))
              (compNB_mono (K := 299 + 1) (by decide) (compNB_ret (by base_rfl))))))

/-! ### 2. Legacy `authPhaseB` (exact `pqAuthTightCompLen`, `compSamps`, `compQueries` on legacy AST) -/

@[expose] def legAuthOpLen : pqxdhOps.Op → Nat
  | .inl (.widen _ _) | .inl (.len _) | .inl (.eq _ _)
  | .inr .ofNat | .inr .toNat | .inr .eq => 48
  | _ => 98

@[expose] def legAuthExprLen : {Γ : List (Ty pqSig)} → {t : Ty pqSig} → Expr pqxdhOps Γ t → Nat
  | _, _, .var _ => 6
  | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none => 4
  | _, _, .add a b | _, _, .sub a b | _, _, .and a b => legAuthExprLen a + legAuthExprLen b + 10
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a => legAuthExprLen a + 8
  | _, _, .lt a b => legAuthExprLen a + legAuthExprLen b + 11
  | _, _, .eqN a b => legAuthExprLen a + legAuthExprLen b + 15
  | _, _, .ite c a b => legAuthExprLen c + legAuthExprLen a + legAuthExprLen b + 6
  | _, _, .pair a b => legAuthExprLen a + legAuthExprLen b + 18
  | _, _, .fst a | _, _, .snd a => legAuthExprLen a + 9
  | _, _, .inl a | _, _, .inr a | _, _, .some a => legAuthExprLen a + 16
  | _, _, .caseOpt e n s => legAuthExprLen e + legAuthExprLen n + legAuthExprLen s + 21
  | _, _, .caseSum e l r => legAuthExprLen e + legAuthExprLen l + legAuthExprLen r + 39
  | _, _, .letE x b => legAuthExprLen x + legAuthExprLen b + 6
  | _, _, .op o a => legAuthExprLen a + legAuthOpLen o
  | _, _, .nil => 11
  | _, _, .cons x l => legAuthExprLen x + legAuthExprLen l + 28
  | _, _, .len l => legAuthExprLen l + 5
  | _, _, .take n l => legAuthExprLen n + legAuthExprLen l + 19
  | _, _, .appendL _ a b => legAuthExprLen a + legAuthExprLen b + 37
  | _, _, .findB _ l q | _, _, .anyB _ l q | _, _, .mapB _ l q => legAuthExprLen l + legAuthExprLen q + 98
  | _, _, .foldrB _ l z f => legAuthExprLen l + legAuthExprLen z + legAuthExprLen f + 98
  | _, _, .tconst a => legAuthExprLen a + 13
  | _, _, .tget m i => legAuthExprLen m + legAuthExprLen i + 26
  | _, _, .tset m i a => legAuthExprLen m + legAuthExprLen i + legAuthExprLen a + 52

@[expose] def legAuthExprLenB (L : Nat) {Γ : List (Ty pqSig)} {t : Ty pqSig} (e : Expr pqxdhOps Γ t) : Bool :=
  Nat.ble (legAuthExprLen e) L

@[expose] def legSampLen : PSamp → Nat
  | .bool | .index _ => 51
  | .bytes32 => 161
  | .random64 => 438
  | .drKey96 => 519
  | .msgKeys80 => 567

@[expose] def legSampCount : PSamp → Nat
  | .bool | .index _ | .bytes32 => 1
  | .random64 => 2
  | .drKey96 | .msgKeys80 => 3

@[expose] def legAuthCompLen {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    (hsmp : I.smp = pqSamplers := by rfl) :
    {Γ : List (Ty pqSig)} → {t : Ty pqSig} → Comp pqxdhOps I Γ t → Nat
  | _, _, .ret e => legAuthExprLen e
  | _, _, .bind c k => legAuthCompLen hsmp c + legAuthCompLen hsmp k + 6
  | _, _, .ite b c d => legAuthExprLen b + legAuthCompLen hsmp c + legAuthCompLen hsmp d + 6
  | _, _, .caseOpt e n s => legAuthExprLen e + legAuthCompLen hsmp n + legAuthCompLen hsmp s + 21
  | _, _, .caseSum e l r => legAuthExprLen e + legAuthCompLen hsmp l + legAuthCompLen hsmp r + 39
  | _, _, .sample s _ => legSampLen (cast (congrArg _root_.ReductionDsl.Samplers.Samp hsmp) s)
  | _, _, .query _ e => legAuthExprLen e + 1145
  | _, _, .iter _ e b => legAuthExprLen e + legAuthCompLen hsmp b + 28
  | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => legAuthExprLen e + legAuthCompLen hsmp b + 52
  | _, _, .consumeFirstM _ l p mk => legAuthExprLen l + legAuthCompLen hsmp p + legAuthExprLen mk + 104
  | _, _, .foldM _ l z f => legAuthExprLen l + legAuthExprLen z + legAuthCompLen hsmp f + 47

@[expose] def legAuthSamps {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    (hsmp : I.smp = pqSamplers := by rfl) :
    {Γ : List (Ty pqSig)} → {t : Ty pqSig} → Comp pqxdhOps I Γ t → Nat
  | _, _, .ret _ | _, _, .query _ _ => 0
  | _, _, .sample s _ => legSampCount (cast (congrArg _root_.ReductionDsl.Samplers.Samp hsmp) s)
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      legAuthSamps hsmp c + legAuthSamps hsmp k
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => legAuthSamps hsmp b

@[expose] def legAuthPhaseB {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    (L S Q : Nat) {Γ : List (Ty pqSig)} {t : Ty pqSig} (c : Comp pqxdhOps I Γ t)
    (hsmp : I.smp = pqSamplers := by rfl) : Bool :=
  Nat.ble (legAuthCompLen hsmp c) L && Nat.ble (legAuthSamps hsmp c) S && Nat.ble (compQueries c) Q

theorem pqAuthTightExprLen_mapOpExpr (o : pqxdhOps.Op) {Γ : List (Ty pqAtomicSig)}
    (a : Expr pqAtomicOps Γ (embedTy (pqxdhOps.dom o))) :
    pqAuthTightExprLen (mapOpExpr o a) = pqAuthTightExprLen a + legAuthOpLen o := by
  rcases o with o | o <;> cases o <;> rfl

theorem pqAuthTightExprLen_mapExpr {Γ : List (Ty pqSig)} {t : Ty pqSig} (e : Expr pqxdhOps Γ t) :
    pqAuthTightExprLen (mapExpr e) = legAuthExprLen e := by
  induction e <;> simp only [mapExpr, pqAuthTightExprLen, legAuthExprLen, pqAuthTightExprLen_mapOpExpr, *]

theorem pqAuthTightCompLen_mapSamp_eq {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    {Γ : List (Ty pqAtomicSig)} (s : PSamp) :
    pqAuthTightCompLen (mapSamp A (Γ := Γ) s) = legSampLen s ∧
      compSamps (mapSamp A (Γ := Γ) s) = legSampCount s ∧
      compQueries (mapSamp A (Γ := Γ) s) = 0 := by
  cases s <;> simp only [mapSamp, Computational.Proofs.SignalPqxdh.AtomicLift.aop,
    pqAuthTightCompLen, pqAuthTightExprLen, pqAuthTightOpLen, isPqMFTbl0Op, pqAuthExtraOpB,
    compSamps, compQueries, legSampLen, legSampCount, Expr.v0, Expr.v1, Expr.v2,
    Bool.false_eq_true, ↓reduceIte] <;> decide

theorem pqAuthTightCompLen_mapSampH_eq {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    (A : AtomicIface T) (hsmp : I.smp = pqSamplers) {Γ : List (Ty pqAtomicSig)} (s : I.smp.Samp) :
    pqAuthTightCompLen (mapSampH A hsmp (Γ := Γ) s) = legSampLen (cast (congrArg _root_.ReductionDsl.Samplers.Samp hsmp) s) ∧
      compSamps (mapSampH A hsmp (Γ := Γ) s) = legSampCount (cast (congrArg _root_.ReductionDsl.Samplers.Samp hsmp) s) ∧
      compQueries (mapSampH A hsmp (Γ := Γ) s) = 0 := by
  revert hsmp s; rcases I with ⟨_, _, _, _, _, _, _, _, smp⟩; intro hsmp
  dsimp only at hsmp ⊢; cases hsmp; intro s
  exact pqAuthTightCompLen_mapSamp_eq A s

theorem authStats_mapComp_le {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {A : AtomicIface T}
    (tl : TagLift I A)
    (hq : ∀ {Γ' : List (Ty pqAtomicSig)} (g : I.Tag) (e : Expr pqAtomicOps Γ' (embedTy (I.dom g))),
      pqAuthTightCompLen (tl.mapQuery g e) ≤ pqAuthTightExprLen e + 1145 ∧
      compSamps (tl.mapQuery g e) = 0 ∧
      compQueries (tl.mapQuery g e) ≤ 1) :
    ∀ {Γ : List (Ty pqSig)} {t : Ty pqSig} (c : Comp pqxdhOps I Γ t),
      pqAuthTightCompLen (mapComp tl c) ≤ legAuthCompLen tl.hsmp c ∧
      compSamps (mapComp tl c) ≤ legAuthSamps tl.hsmp c ∧
      compQueries (mapComp tl c) ≤ compQueries c
  | _, _, .ret e => by
      simp only [mapComp, pqAuthTightCompLen, legAuthCompLen, pqAuthTightExprLen_mapExpr,
        compSamps, legAuthSamps, compQueries]; exact ⟨le_rfl, le_rfl, le_rfl⟩
  | _, _, .sample s _ => by
      obtain ⟨h1, h2, h3⟩ := pqAuthTightCompLen_mapSampH_eq A tl.hsmp s
      exact ⟨le_of_eq h1, le_of_eq h2, le_of_eq h3⟩
  | _, _, .query g e => by
      obtain ⟨h1, h2, h3⟩ := hq g (mapExpr e)
      rw [pqAuthTightExprLen_mapExpr] at h1
      exact ⟨h1, le_of_eq h2, h3⟩
  | _, _, .bind c k => by
      obtain ⟨c1, c2, c3⟩ := authStats_mapComp_le tl hq c
      obtain ⟨k1, k2, k3⟩ := authStats_mapComp_le tl hq k
      simp only [mapComp, pqAuthTightCompLen, legAuthCompLen, compSamps, legAuthSamps, compQueries]
      exact ⟨by omega, by omega, by omega⟩
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      obtain ⟨c1, c2, c3⟩ := authStats_mapComp_le tl hq c
      obtain ⟨d1, d2, d3⟩ := authStats_mapComp_le tl hq d
      simp only [mapComp, pqAuthTightCompLen, legAuthCompLen, pqAuthTightExprLen_mapExpr,
        compSamps, legAuthSamps, compQueries]
      exact ⟨by omega, by omega, by omega⟩
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      obtain ⟨b1, b2, b3⟩ := authStats_mapComp_le tl hq b
      simp only [mapComp, pqAuthTightCompLen, legAuthCompLen, pqAuthTightExprLen_mapExpr,
        compSamps, legAuthSamps, compQueries]
      exact ⟨by omega, by omega, by omega⟩
  | _, _, .consumeFirstM _ l p mk => by
      obtain ⟨p1, p2, p3⟩ := authStats_mapComp_le tl hq p
      simp only [mapComp, pqAuthTightCompLen, legAuthCompLen, pqAuthTightExprLen_mapExpr,
        compSamps, legAuthSamps, compQueries]
      exact ⟨by omega, by omega, by omega⟩
  | _, _, .foldM _ l z f => by
      obtain ⟨f1, f2, f3⟩ := authStats_mapComp_le tl hq f
      simp only [mapComp, pqAuthTightCompLen, legAuthCompLen, pqAuthTightExprLen_mapExpr,
        compSamps, legAuthSamps, compQueries]
      exact ⟨by omega, by omega, by omega⟩

private theorem authStats_mapAuthPrimQuery {ι : Type} {T : OracleSpec ι} {A : AtomicIface T}
    {Γ : List (Ty pqAtomicSig)}
    (inj : ∀ (t : _root_.SignalPqxdh.Costed.AuthPTag),
      Expr pqAtomicOps Γ t.dom → Comp pqAtomicOps A.toIface Γ t.cod)
    (hinj : ∀ t e, pqAuthTightCompLen (inj t e) = pqAuthTightExprLen e + 1145 ∧
      compSamps (inj t e) = 0 ∧ compQueries (inj t e) = 1)
    (g : _root_.SignalPqxdh.LegacyCosted.PTag) (e : Expr pqAtomicOps Γ (embedTy g.dom)) :
    pqAuthTightCompLen (mapAuthPrimQuery inj g e) ≤ pqAuthTightExprLen e + 1145 ∧
      compSamps (mapAuthPrimQuery inj g e) = 0 ∧
      compQueries (mapAuthPrimQuery inj g e) ≤ 1 := by
  cases g <;> (simp only [mapAuthPrimQuery, hinj]; exact ⟨le_rfl, trivial, le_rfl⟩)

private theorem authPhaseB_of_legAuthPhaseB_gen {ι : Type} {T : OracleSpec ι}
    {I : Iface pqSig T} {A : AtomicIface T} (tl : TagLift I A)
    (hq : ∀ {Γ' : List (Ty pqAtomicSig)} (g : I.Tag) (e : Expr pqAtomicOps Γ' (embedTy (I.dom g))),
      pqAuthTightCompLen (tl.mapQuery g e) ≤ pqAuthTightExprLen e + 1145 ∧
      compSamps (tl.mapQuery g e) = 0 ∧
      compQueries (tl.mapQuery g e) ≤ 1)
    {L S Q : Nat} {Γ : List (Ty pqSig)} {t : Ty pqSig} {c : Comp pqxdhOps I Γ t}
    (hc : legAuthPhaseB L S Q c tl.hsmp = true) : authPhaseB L S Q (mapComp tl c) = true := by
  simp only [legAuthPhaseB, Bool.and_eq_true] at hc
  obtain ⟨h1, h2, h3⟩ := authStats_mapComp_le tl hq c
  simp only [authPhaseB, Bool.and_eq_true]
  exact ⟨⟨Nat.ble_eq_true_of_le (h1.trans (Nat.le_of_ble_eq_true hc.1.1)),
    Nat.ble_eq_true_of_le (h2.trans (Nat.le_of_ble_eq_true hc.1.2))⟩,
    Nat.ble_eq_true_of_le (h3.trans (Nat.le_of_ble_eq_true hc.2))⟩

theorem authPhaseB_mapComp_tlAuthPrim {L S Q : Nat} {Γ : List (Ty pqSig)} {t : Ty pqSig}
    {c : Comp pqxdhOps pqPrimIface Γ t} (hc : legAuthPhaseB L S Q c = true) :
    authPhaseB L S Q (mapComp tlAuthPrim c) = true :=
  authPhaseB_of_legAuthPhaseB_gen tlAuthPrim
    (fun g e => authStats_mapAuthPrimQuery _ (fun _ _ => ⟨rfl, rfl, rfl⟩) g e) hc

theorem authPhaseB_mapComp_tlPrfMk {L S Q : Nat} {Γ : List (Ty pqSig)} {t : Ty pqSig}
    {c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Γ t}
    (hc : legAuthPhaseB L S Q c = true) :
    authPhaseB L S Q (mapComp tlPrfMk c) = true :=
  authPhaseB_of_legAuthPhaseB_gen tlPrfMk
    (fun g e => by
      rcases g with g | _
      · dsimp only [tlPrfMk]; exact authStats_mapAuthPrimQuery _ (fun _ _ => ⟨rfl, rfl, rfl⟩) g e
      · exact ⟨le_rfl, rfl, le_rfl⟩) hc

theorem authPhaseB_mapComp_tlPrfHmac {L S Q : Nat} {Γ : List (Ty pqSig)} {t : Ty pqSig}
    {c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface Γ t}
    (hc : legAuthPhaseB L S Q c = true) :
    authPhaseB L S Q (mapComp tlPrfHmac c) = true :=
  authPhaseB_of_legAuthPhaseB_gen tlPrfHmac
    (fun g e => by
      rcases g with g | _
      · dsimp only [tlPrfHmac]; exact authStats_mapAuthPrimQuery _ (fun _ _ => ⟨rfl, rfl, rfl⟩) g e
      · exact ⟨le_rfl, rfl, le_rfl⟩) hc

theorem authPhaseB_mapComp_tlAuthSigDdh {L S Q : Nat} {Γ : List (Ty pqSig)} {t : Ty pqSig}
    {c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface Γ t}
    (hc : legAuthPhaseB L S Q c = true) :
    authPhaseB L S Q (mapComp tlAuthSigDdh c) = true :=
  authPhaseB_of_legAuthPhaseB_gen tlAuthSigDdh
    (fun g e => by
      rcases g with g | (_ | _)
      · dsimp only [tlAuthSigDdh]; exact authStats_mapAuthPrimQuery _ (fun _ _ => ⟨rfl, rfl, rfl⟩) g e
      · exact ⟨le_rfl, rfl, le_rfl⟩
      · exact ⟨le_rfl, rfl, le_rfl⟩) hc

theorem authPhaseB_mapComp_tlAuthGapDh {L S Q : Nat} {Γ : List (Ty pqSig)} {t : Ty pqSig}
    {c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface Γ t}
    (hc : legAuthPhaseB L S Q c = true) :
    authPhaseB L S Q (mapComp tlAuthGapDh c) = true :=
  authPhaseB_of_legAuthPhaseB_gen tlAuthGapDh
    (fun g e => by
      rcases g with g | _
      · dsimp only [tlAuthGapDh]; exact authStats_mapAuthPrimQuery _ (fun _ _ => ⟨rfl, rfl, rfl⟩) g e
      · exact ⟨le_rfl, rfl, le_rfl⟩) hc

theorem legAuthPhaseB_liftPrimComp {C : ChallengerOracle} {L S Q : Nat} {Γ : List (Ty pqSig)}
    {t : Ty pqSig} {c : Comp pqxdhOps pqPrimIface Γ t} (hc : legAuthPhaseB L S Q c = true) :
    legAuthPhaseB L S Q (liftPrimComp (C := C) c) = true := by
  have h1 : ∀ {Γ t} (c : Comp pqxdhOps pqPrimIface Γ t),
      legAuthCompLen rfl (liftPrimComp (C := C) c) = legAuthCompLen rfl c ∧
      legAuthSamps rfl (liftPrimComp (C := C) c) = legAuthSamps rfl c ∧
      compQueries (liftPrimComp (C := C) c) = compQueries c := by
    intro Γ t c
    induction c <;> simp [liftPrimComp, legAuthCompLen, legAuthSamps, compQueries, *]; rfl
  obtain ⟨e1, e2, e3⟩ := h1 c
  simp only [legAuthPhaseB, e1, e2, e3]; exact hc

theorem legAuthPhaseB_liftGdhComp {L S Q : Nat} {Γ : List (Ty pqSig)} {t : Ty pqSig}
    {c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface Γ t}
    (hc : legAuthPhaseB L S Q c = true) :
    legAuthPhaseB L S Q (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp c) = true := by
  have h1 : ∀ {Γ t} (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface Γ t),
      legAuthCompLen rfl (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp c) = legAuthCompLen rfl c ∧
      legAuthSamps rfl (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp c) = legAuthSamps rfl c ∧
      compQueries (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp c) = compQueries c := by
    intro Γ t c
    induction c with
    | query g _ => cases g <;> exact ⟨rfl, rfl, rfl⟩
    | _ => simp [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp,
        legAuthCompLen, legAuthSamps, compQueries, *]
  obtain ⟨e1, e2, e3⟩ := h1 c
  simp only [legAuthPhaseB, e1, e2, e3]; exact hc

theorem authPhaseB_liftM5Comp1_tlAuthPrim {L S Q Le : Nat} {a r : Ty pqSig}
    {c : Comp pqxdhOps pqPrimIface [a] r} {Γ} {e : Expr pqAtomicOps Γ (embedTy a)}
    (he : exprLenB Le e = true) (hc : legAuthPhaseB L S Q c = true) :
    authPhaseB (L + Le + 10) S Q (liftM5Comp1 tlAuthPrim c e) = true :=
  authPhaseB_liftM5Comp1 tlAuthPrim he (authPhaseB_mapComp_tlAuthPrim hc)

theorem authPhaseB_liftM5Comp1_tlPrfMk {L S Q Le : Nat} {a r : Ty pqSig}
    {c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface [a] r} {Γ}
    {e : Expr pqAtomicOps Γ (embedTy a)}
    (he : exprLenB Le e = true) (hc : legAuthPhaseB L S Q c = true) :
    authPhaseB (L + Le + 10) S Q (liftM5Comp1 tlPrfMk c e) = true :=
  authPhaseB_liftM5Comp1 tlPrfMk he (authPhaseB_mapComp_tlPrfMk hc)

theorem authPhaseB_liftM5Comp1_tlPrfHmac {L S Q Le : Nat} {a r : Ty pqSig}
    {c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface [a] r} {Γ}
    {e : Expr pqAtomicOps Γ (embedTy a)}
    (he : exprLenB Le e = true) (hc : legAuthPhaseB L S Q c = true) :
    authPhaseB (L + Le + 10) S Q (liftM5Comp1 tlPrfHmac c e) = true :=
  authPhaseB_liftM5Comp1 tlPrfHmac he (authPhaseB_mapComp_tlPrfHmac hc)

theorem authPhaseB_liftM5PrimChal1_tlPrfMk {L S Q Le : Nat} {a r : Ty pqSig}
    {c : Comp pqxdhOps pqPrimIface [a] r} {Γ} {e : Expr pqAtomicOps Γ (embedTy a)}
    (he : exprLenB Le e = true) (hc : legAuthPhaseB L S Q c = true) :
    authPhaseB (L + Le + 10) S Q (liftM5PrimChal1 tlPrfMk c e) = true :=
  authPhaseB_liftM5Comp1_tlPrfMk he (legAuthPhaseB_liftPrimComp hc)

theorem authPhaseB_liftM5PrimChal1_tlPrfHmac {L S Q Le : Nat} {a r : Ty pqSig}
    {c : Comp pqxdhOps pqPrimIface [a] r} {Γ} {e : Expr pqAtomicOps Γ (embedTy a)}
    (he : exprLenB Le e = true) (hc : legAuthPhaseB L S Q c = true) :
    authPhaseB (L + Le + 10) S Q (liftM5PrimChal1 tlPrfHmac c e) = true :=
  authPhaseB_liftM5Comp1_tlPrfHmac he (legAuthPhaseB_liftPrimComp hc)

private theorem ap_bind {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {L S Q L1 S1 Q1 L2 S2 Q2 : Nat} {Γ a t}
    {c : Comp pqAtomicOps I Γ a} {k : Comp pqAtomicOps I (a :: Γ) t}
    (hc : authPhaseB L1 S1 Q1 c = true) (hk : authPhaseB L2 S2 Q2 k = true)
    (hL : L1 + L2 + 6 ≤ L := by decide) (hS : S1 + S2 ≤ S := by decide)
    (hQ : Q1 + Q2 ≤ Q := by decide) : authPhaseB L S Q (.bind c k) = true :=
  authPhaseB_mono hL hS hQ (authPhaseB_bind hc hk)

private theorem ap_caseOpt {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {L S Q L0 L1 S1 Q1 L2 S2 Q2 : Nat} {Γ a t}
    {e : Expr pqAtomicOps Γ (.opt a)} {n : Comp pqAtomicOps I Γ t} {s : Comp pqAtomicOps I (a :: Γ) t}
    (he : exprLenB L0 e = true) (hn : authPhaseB L1 S1 Q1 n = true)
    (hs : authPhaseB L2 S2 Q2 s = true) (hL : L0 + L1 + L2 + 21 ≤ L := by decide)
    (hS : S1 + S2 ≤ S := by decide) (hQ : Q1 + Q2 ≤ Q := by decide) :
    authPhaseB L S Q (.caseOpt e n s) = true :=
  authPhaseB_mono hL hS hQ (authPhaseB_caseOpt he hn hs)

theorem authPhaseB_ret {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {L : Nat} {Γ t} {e : Expr pqAtomicOps Γ t} (he : exprLenB L e = true) :
    authPhaseB L 0 0 (.ret (I := I) e) = true := by
  simp only [authPhaseB, Bool.and_eq_true]
  exact ⟨⟨Nat.ble_eq_true_of_le (of_exprLenB he), Nat.ble_eq_true_of_le le_rfl⟩,
    Nat.ble_eq_true_of_le le_rfl⟩

private theorem authPhaseB_avlSearchB192C {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (cap : Nat) {V : Ty pqAtomicSig} {Γ}
    {tE : Expr pqAtomicOps Γ (avlTy (_root_.ReductionDsl.B 192) V)}
    {kE : Expr pqAtomicOps Γ (_root_.ReductionDsl.B 192)}
    (ht : exprLenB 200 tE = true) (hk : exprLenB 200 kE = true) :
    authPhaseB 4000 0 0 (avlSearchB192C (I := I) cap tE kE) = true := by
  have := of_exprLenB ht; have := of_exprLenB hk; unfold avlSearchB192C
  exact ap_bind (L1 := 450) (S1 := 0) (Q1 := 0) (L2 := 3500) (S2 := 0) (Q2 := 0)
    (authPhaseB_ret (Nat.ble_eq_true_of_le (by dsimp only [pqAuthTightExprLen]; omega))) (by base_rfl)

private theorem authPhaseB_avlSearchPair32C {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (cap : Nat) {V : Ty pqAtomicSig} {Γ}
    {tE : Expr pqAtomicOps Γ (avlTy (.prod (_root_.ReductionDsl.B 32) (_root_.ReductionDsl.B 32)) V)}
    {kE : Expr pqAtomicOps Γ (.prod (_root_.ReductionDsl.B 32) (_root_.ReductionDsl.B 32))}
    (ht : exprLenB 200 tE = true) (hk : exprLenB 200 kE = true) :
    authPhaseB 4000 0 0 (avlSearchPair32C (I := I) cap tE kE) = true := by
  have := of_exprLenB ht; have := of_exprLenB hk; unfold avlSearchPair32C
  exact ap_bind (L1 := 450) (S1 := 0) (Q1 := 0) (L2 := 3500) (S2 := 0) (Q2 := 0)
    (authPhaseB_ret (Nat.ble_eq_true_of_le (by dsimp only [pqAuthTightExprLen]; omega))) (by base_rfl)

private theorem authPhaseB_avlInsertAtPathC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (cap : Nat) {K V : Ty pqAtomicSig} {Γ}
    {tE : Expr pqAtomicOps Γ (avlTy K V)} {pE : Expr pqAtomicOps Γ (.list avlPathItemTy)}
    {kE : Expr pqAtomicOps Γ K} {vE : Expr pqAtomicOps Γ V}
    (ht : exprLenB 200 tE = true) (hp : exprLenB 200 pE = true)
    (hk : exprLenB 200 kE = true) (hv : exprLenB 200 vE = true) :
    authPhaseB 12000 0 0 (avlInsertAtPathC (I := I) cap tE pE kE vE) = true := by
  have := of_exprLenB ht; have := of_exprLenB hp; have := of_exprLenB hk; have := of_exprLenB hv
  unfold avlInsertAtPathC
  exact ap_bind (L1 := 900) (S1 := 0) (Q1 := 0) (L2 := 11000) (S2 := 0) (Q2 := 0)
    (authPhaseB_ret (Nat.ble_eq_true_of_le (by dsimp only [pqAuthTightExprLen]; omega))) (by base_rfl)

private theorem authPhaseB_mapSamp_exact {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    {Γ : List (Ty pqAtomicSig)} (s : PSamp) :
    authPhaseB (legSampLen s) (legSampCount s) 0 (mapSamp A (Γ := Γ) s) = true := by
  obtain ⟨h1, h2, h3⟩ := pqAuthTightCompLen_mapSamp_eq A (Γ := Γ) s
  simp only [authPhaseB, h1, h2, h3, Nat.ble_eq_true_of_le le_rfl, Bool.and_self]

theorem authPhaseB_roShadowStepC {ι : Type} {T : OracleSpec ι} (A : AtomicIface T) (cap : Nat)
    {Γ} {roE : Expr pqAtomicOps Γ _} {tblE : Expr pqAtomicOps Γ _} {secE : Expr pqAtomicOps Γ _}
    (hr : exprLenB 600 roE = true) (ht : exprLenB 200 tblE = true) (hs : exprLenB 200 secE = true) :
    authPhaseB 20000 3 0 (roShadowStepC A cap roE tblE secE) = true := by
  have := of_exprLenB hr; have := of_exprLenB ht; have := of_exprLenB hs; unfold roShadowStepC
  refine ap_bind (L1 := 1500) (S1 := 0) (Q1 := 0) (L2 := 18400) (S2 := 3) (Q2 := 0)
    (authPhaseB_ret (Nat.ble_eq_true_of_le (by
      simp only [pqAuthTightExprLen, pqAuthTightOpLen, isPqMFTbl0Op, ↓reduceIte]; omega))) ?_
  refine ap_bind (L1 := 4000) (S1 := 0) (Q1 := 0) (L2 := 14300) (S2 := 3) (Q2 := 0)
    (authPhaseB_avlSearchB192C cap (by base_rfl) (by base_rfl)) ?_
  refine ap_caseOpt (L0 := 100) (L1 := 13800) (S1 := 3) (Q1 := 0) (L2 := 200) (S2 := 0) (Q2 := 0)
    (by base_rfl) ?_ (by base_rfl)
  exact ap_bind (L1 := 519) (S1 := 3) (Q1 := 0) (L2 := 13000) (S2 := 0) (Q2 := 0)
    (authPhaseB_mapSamp_exact A .drKey96)
    (ap_bind (L1 := 12000) (S1 := 0) (Q1 := 0) (L2 := 500) (S2 := 0) (Q2 := 0)
      (authPhaseB_avlInsertAtPathC cap (by base_rfl) (by base_rfl) (by base_rfl) (by base_rfl)) (by base_rfl))

theorem authPhaseB_roRootShadowStepC {ι : Type} {T : OracleSpec ι} (A : AtomicIface T) (cap : Nat)
    {Γ} {roE : Expr pqAtomicOps Γ _} {tblE : Expr pqAtomicOps Γ _} {inpE : Expr pqAtomicOps Γ _}
    (hr : exprLenB 600 roE = true) (ht : exprLenB 200 tblE = true) (hi : exprLenB 200 inpE = true) :
    authPhaseB 20000 3 0 (roRootShadowStepC A cap roE tblE inpE) = true := by
  have := of_exprLenB hr; have := of_exprLenB ht; have := of_exprLenB hi; unfold roRootShadowStepC
  refine ap_bind (L1 := 1600) (S1 := 0) (Q1 := 0) (L2 := 18300) (S2 := 3) (Q2 := 0)
    (authPhaseB_ret (Nat.ble_eq_true_of_le (by
      simp only [pqAuthTightExprLen, pqAuthTightOpLen, isPqMFTbl0Op, Expr.v0, ↓reduceIte]; omega))) ?_
  refine ap_bind (L1 := 4000) (S1 := 0) (Q1 := 0) (L2 := 14200) (S2 := 3) (Q2 := 0)
    (authPhaseB_avlSearchPair32C cap (by base_rfl) (by base_rfl)) ?_
  refine ap_caseOpt (L0 := 100) (L1 := 13800) (S1 := 3) (Q1 := 0) (L2 := 200) (S2 := 0) (Q2 := 0)
    (by base_rfl) ?_ (by base_rfl)
  exact ap_bind (L1 := 1250) (S1 := 2) (Q1 := 0) (L2 := 12520) (S2 := 0) (Q2 := 0)
    (ap_bind (L1 := 161) (S1 := 1) (Q1 := 0) (L2 := 600) (S2 := 1) (Q2 := 0)
      (authPhaseB_mapSamp_exact A .bytes32)
      (ap_bind (L1 := 161) (S1 := 1) (Q1 := 0) (L2 := 60) (S2 := 0) (Q2 := 0)
        (authPhaseB_mapSamp_exact A .bytes32) (by base_rfl)))
    (ap_bind (L1 := 12000) (S1 := 0) (Q1 := 0) (L2 := 500) (S2 := 0) (Q2 := 0)
      (authPhaseB_avlInsertAtPathC cap (by base_rfl) (by base_rfl) (by base_rfl) (by base_rfl)) (by base_rfl))

theorem authPhaseB_syncRoBothC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (cap : Nat) {Γ} {roE : Expr pqAtomicOps Γ _} {rootE : Expr pqAtomicOps Γ _}
    {bothE : Expr pqAtomicOps Γ _}
    (hr : exprLenB 800 roE = true) (hrr : exprLenB 800 rootE = true) (hb : exprLenB 200 bothE = true) :
    authPhaseB 36000 0 0 (syncRoBothC (I := I) cap roE rootE bothE) = true := by
  have h1 : ∀ {Δ : List (Ty pqAtomicSig)} (rE tE : Expr pqAtomicOps Δ _),
      exprLenB 200 rE = true → exprLenB 200 tE = true →
      authPhaseB 17000 0 0 (syncRoHeadB192C (I := I) cap rE tE) = true := by
    intro Δ rE tE hre hte; have := of_exprLenB hre; have := of_exprLenB hte; unfold syncRoHeadB192C
    exact ap_bind (L1 := 500) (S1 := 0) (Q1 := 0) (L2 := 16400) (S2 := 0) (Q2 := 0)
      (authPhaseB_ret (Nat.ble_eq_true_of_le (by dsimp only [pqAuthTightExprLen]; omega)))
      (ap_caseOpt (L0 := 300) (L1 := 100) (S1 := 0) (Q1 := 0) (L2 := 15900) (S2 := 0) (Q2 := 0)
        (by base_rfl) (by base_rfl)
        (ap_bind (L1 := 300) (S1 := 0) (Q1 := 0) (L2 := 15500) (S2 := 0) (Q2 := 0) (by base_rfl)
          (ap_bind (L1 := 4000) (S1 := 0) (Q1 := 0) (L2 := 11400) (S2 := 0) (Q2 := 0)
            (authPhaseB_avlSearchB192C cap (by base_rfl) (by base_rfl))
            (ap_caseOpt (L0 := 100) (L1 := 11100) (S1 := 0) (Q1 := 0) (L2 := 100) (S2 := 0) (Q2 := 0)
              (by base_rfl)
              (by unfold avlInsertAtPathC; exact ap_bind (L1 := 900) (S1 := 0) (Q1 := 0)
                    (L2 := 10100) (S2 := 0) (Q2 := 0) (by base_rfl) (by base_rfl))
              (by base_rfl)))))
  have h2 : ∀ {Δ : List (Ty pqAtomicSig)} (rE tE : Expr pqAtomicOps Δ _),
      exprLenB 200 rE = true → exprLenB 200 tE = true →
      authPhaseB 17000 0 0 (syncRoHeadPair32C (I := I) cap rE tE) = true := by
    intro Δ rE tE hre hte; have := of_exprLenB hre; have := of_exprLenB hte; unfold syncRoHeadPair32C
    exact ap_bind (L1 := 500) (S1 := 0) (Q1 := 0) (L2 := 16400) (S2 := 0) (Q2 := 0)
      (authPhaseB_ret (Nat.ble_eq_true_of_le (by dsimp only [pqAuthTightExprLen]; omega)))
      (ap_caseOpt (L0 := 300) (L1 := 100) (S1 := 0) (Q1 := 0) (L2 := 15900) (S2 := 0) (Q2 := 0)
        (by base_rfl) (by base_rfl)
        (ap_bind (L1 := 400) (S1 := 0) (Q1 := 0) (L2 := 15400) (S2 := 0) (Q2 := 0) (by base_rfl)
          (ap_bind (L1 := 4000) (S1 := 0) (Q1 := 0) (L2 := 11300) (S2 := 0) (Q2 := 0)
            (authPhaseB_avlSearchPair32C cap (by base_rfl) (by base_rfl))
            (ap_caseOpt (L0 := 100) (L1 := 11000) (S1 := 0) (Q1 := 0) (L2 := 100) (S2 := 0) (Q2 := 0)
              (by base_rfl)
              (by unfold avlInsertAtPathC; exact ap_bind (L1 := 900) (S1 := 0) (Q1 := 0)
                    (L2 := 10000) (S2 := 0) (Q2 := 0) (by base_rfl) (by base_rfl))
              (by base_rfl)))))
  have := of_exprLenB hr; have := of_exprLenB hrr; have := of_exprLenB hb; unfold syncRoBothC
  exact ap_bind (L1 := 1900) (S1 := 0) (Q1 := 0) (L2 := 34090) (S2 := 0) (Q2 := 0)
    (authPhaseB_ret (Nat.ble_eq_true_of_le (by dsimp only [pqAuthTightExprLen]; omega)))
    (ap_bind (L1 := 17000) (S1 := 0) (Q1 := 0) (L2 := 17084) (S2 := 0) (Q2 := 0)
      (h1 _ _ (by base_rfl) (by base_rfl))
      (ap_bind (L1 := 17000) (S1 := 0) (Q1 := 0) (L2 := 78) (S2 := 0) (Q2 := 0)
        (h2 _ _ (by base_rfl) (by base_rfl)) (by base_rfl)))

theorem authPhaseB_syncM5ShadowRespC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (cap : Nat) {Γ} {rsmE : Expr pqAtomicOps Γ (.prod authRespAtomicTy authM5AtomicTy)}
    {roBothE : Expr pqAtomicOps Γ roBothAvlTy}
    (hr : exprLenB 200 rsmE = true) (hb : exprLenB 200 roBothE = true) :
    authPhaseB 37000 0 0 (syncM5ShadowRespC (I := I) cap rsmE roBothE) = true := by
  have := of_exprLenB hr; have := of_exprLenB hb; unfold syncM5ShadowRespC
  exact ap_bind (L1 := 500) (S1 := 0) (Q1 := 0) (L2 := 36400) (S2 := 0) (Q2 := 0)
    (authPhaseB_ret (Nat.ble_eq_true_of_le (by dsimp only [pqAuthTightExprLen]; omega)))
    (ap_bind (L1 := 36000) (S1 := 0) (Q1 := 0) (L2 := 300) (S2 := 0) (Q2 := 0)
      (authPhaseB_syncRoBothC cap (by base_rfl) (by base_rfl) (by base_rfl)) (by base_rfl))

theorem authPhaseB_roM5ShadowArmC {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    (checkAuth : Bool) (cap : Nat) {Γ}
    {msE : Expr pqAtomicOps Γ authM5ShadowStTy} {secE : Expr pqAtomicOps Γ (PB 192)}
    (hm : exprLenB 300 msE = true) (hs : exprLenB 200 secE = true) :
    authPhaseB 26000 3 0 (roM5ShadowArmC A checkAuth cap msE secE) = true := by
  have := of_exprLenB hm; have := of_exprLenB hs; unfold roM5ShadowArmC
  refine ap_bind (L1 := 600) (S1 := 0) (Q1 := 0) (L2 := 25000) (S2 := 3) (Q2 := 0)
    (authPhaseB_ret (Nat.ble_eq_true_of_le (by dsimp only [pqAuthTightExprLen]; omega))) ?_
  cases checkAuth
  · exact ap_bind (L1 := 20000) (S1 := 3) (Q1 := 0) (L2 := 2800) (S2 := 0) (Q2 := 0)
      (authPhaseB_roShadowStepC A cap (by base_rfl) (by base_rfl) (by base_rfl)) (by base_rfl)
  · exact authPhaseB_mono (L := 800 + 300 + 23000 + 20) (S := 0 + 3) (Q := 0 + 0)
      (by decide) (by decide) (by decide)
      (authPhaseB_ite (Lc := 800) (Lt := 300) (St := 0) (Qt := 0) (Le := 23000) (Se := 3) (Qe := 0)
        (by base_rfl) (by base_rfl)
        (ap_bind (L1 := 20000) (S1 := 3) (Q1 := 0) (L2 := 2800) (S2 := 0) (Q2 := 0)
          (authPhaseB_roShadowStepC A cap (by base_rfl) (by base_rfl) (by base_rfl)) (by base_rfl)))

theorem authPhaseB_roRootM5ShadowArmC {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    (checkAuth : Bool) (cap : Nat) {Γ}
    {msE : Expr pqAtomicOps Γ authM5ShadowStTy} {inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))}
    (hm : exprLenB 300 msE = true) (hi : exprLenB 200 inpE = true) :
    authPhaseB 26000 3 0 (roRootM5ShadowArmC A checkAuth cap msE inpE) = true := by
  have := of_exprLenB hm; have := of_exprLenB hi; unfold roRootM5ShadowArmC
  refine ap_bind (L1 := 600) (S1 := 0) (Q1 := 0) (L2 := 25000) (S2 := 3) (Q2 := 0)
    (authPhaseB_ret (Nat.ble_eq_true_of_le (by dsimp only [pqAuthTightExprLen]; omega))) ?_
  cases checkAuth
  · exact ap_bind (L1 := 20000) (S1 := 3) (Q1 := 0) (L2 := 2800) (S2 := 0) (Q2 := 0)
      (authPhaseB_roRootShadowStepC A cap (by base_rfl) (by base_rfl) (by base_rfl)) (by base_rfl)
  · exact authPhaseB_mono (L := 800 + 300 + 23000 + 20) (S := 0 + 3) (Q := 0 + 0)
      (by decide) (by decide) (by decide)
      (authPhaseB_ite (Lc := 800) (Lt := 300) (St := 0) (Qt := 0) (Le := 23000) (Se := 3) (Qe := 0)
        (by base_rfl) (by base_rfl)
        (ap_bind (L1 := 20000) (S1 := 3) (Q1 := 0) (L2 := 2800) (S2 := 0) (Q2 := 0)
          (authPhaseB_roRootShadowStepC A cap (by base_rfl) (by base_rfl) (by base_rfl)) (by base_rfl)))

/-! ### 3. Legacy `compOpsB pqAuthMFOpB` transfer & shadow helpers -/

@[expose] def legacyLitMFB : pqxdhOps.Op → Bool
  | .inl (.lit _ v) => decide (v.length ≤ pqLitK)
  | _ => true

theorem exprOpsB_mapOpExpr_pqAuthMF (o : pqxdhOps.Op) {Γ : List (Ty pqAtomicSig)}
    (a : Expr pqAtomicOps Γ (embedTy (pqxdhOps.dom o))) :
    exprOpsB pqAuthMFOpB (mapOpExpr o a) = (legacyLitMFB o && exprOpsB pqAuthMFOpB a) := by
  rcases o with o | o <;> cases o <;> first
    | rfl
    | (dsimp only [mapOpExpr, Computational.Proofs.SignalPqxdh.AtomicLift.aop, exprOpsB,
        pqAuthMFOpB, pqMFOpB, pqAuthExtraOpB, legacyLitMFB]
       simp; rfl)

theorem exprOpsB_mapExpr_pqAuthMF {Γ : List (Ty pqSig)} {t : Ty pqSig} (e : Expr pqxdhOps Γ t) :
    exprOpsB pqAuthMFOpB (mapExpr e) = exprOpsB legacyLitMFB e := by
  induction e <;> simp [mapExpr, exprOpsB, exprOpsB_mapOpExpr_pqAuthMF, *]

theorem compOpsB_mapSamp_pqAuthMF {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    {Γ : List (Ty pqAtomicSig)} (s : PSamp) :
    compOpsB pqAuthMFOpB (mapSamp A (Γ := Γ) s) = true := by
  cases s <;> rfl

theorem compOpsB_mapSampH_pqAuthMF {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    (A : AtomicIface T) (hsmp : I.smp = pqSamplers) {Γ : List (Ty pqAtomicSig)} (s : I.smp.Samp) :
    compOpsB pqAuthMFOpB (mapSampH A hsmp (Γ := Γ) s) = true := by
  revert hsmp s; rcases I with ⟨_, _, _, _, _, _, _, _, smp⟩; intro hsmp
  dsimp only at hsmp ⊢; cases hsmp; intro s
  exact compOpsB_mapSamp_pqAuthMF A s

theorem compOpsB_mapComp_pqAuthMF {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {A : AtomicIface T} (tl : TagLift I A)
    (hq : ∀ {Γ' : List (Ty pqAtomicSig)} (g : I.Tag) (e : Expr pqAtomicOps Γ' (embedTy (I.dom g))),
      compOpsB pqAuthMFOpB (tl.mapQuery g e) = exprOpsB pqAuthMFOpB e) :
    ∀ {Γ : List (Ty pqSig)} {t : Ty pqSig} (c : Comp pqxdhOps I Γ t),
      compOpsB legacyLitMFB c = true → compOpsB pqAuthMFOpB (mapComp tl c) = true := by
  intro Γ t c
  induction c with
  | sample s _ => intro _; exact compOpsB_mapSampH_pqAuthMF A tl.hsmp s
  | query g e =>
    intro h
    exact (hq g (mapExpr e)).trans ((exprOpsB_mapExpr_pqAuthMF e).trans h)
  | _ => simp_all [mapComp, compOpsB, exprOpsB_mapExpr_pqAuthMF]

theorem compOpsB_mapComp_tlAuthPrim_pqAuthMF {Γ : List (Ty pqSig)} {t : Ty pqSig}
    {c : Comp pqxdhOps pqPrimIface Γ t} (hc : compOpsB legacyLitMFB c = true) :
    compOpsB pqAuthMFOpB (mapComp tlAuthPrim c) = true :=
  compOpsB_mapComp_pqAuthMF tlAuthPrim (fun g _ => by cases g <;> rfl) c hc

theorem compOpsB_mapComp_tlPrfMk_pqAuthMF {Γ : List (Ty pqSig)} {t : Ty pqSig}
    {c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Γ t}
    (hc : compOpsB legacyLitMFB c = true) :
    compOpsB pqAuthMFOpB (mapComp tlPrfMk c) = true :=
  compOpsB_mapComp_pqAuthMF tlPrfMk (fun g _ => by rcases g with g | _ <;> first | (cases g <;> rfl) | rfl) c hc

theorem compOpsB_mapComp_tlPrfHmac_pqAuthMF {Γ : List (Ty pqSig)} {t : Ty pqSig}
    {c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface Γ t}
    (hc : compOpsB legacyLitMFB c = true) :
    compOpsB pqAuthMFOpB (mapComp tlPrfHmac c) = true :=
  compOpsB_mapComp_pqAuthMF tlPrfHmac (fun g _ => by rcases g with g | _ <;> first | (cases g <;> rfl) | rfl) c hc

theorem compOpsB_mapComp_tlAuthSigDdh_pqAuthMF {Γ : List (Ty pqSig)} {t : Ty pqSig}
    {c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface Γ t}
    (hc : compOpsB legacyLitMFB c = true) :
    compOpsB pqAuthMFOpB (mapComp tlAuthSigDdh c) = true :=
  compOpsB_mapComp_pqAuthMF tlAuthSigDdh
    (fun g _ => by rcases g with g | (_ | _) <;> first | (cases g <;> rfl) | rfl) c hc

theorem compOpsB_liftPrimComp_legacy {C : ChallengerOracle} {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    compOpsB legacyLitMFB (liftPrimComp (C := C) c) = compOpsB legacyLitMFB c := by
  induction c <;> simp [liftPrimComp, compOpsB, *]; rfl

theorem compOpsB_liftGdhComp_legacy {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface Γ t) :
    compOpsB legacyLitMFB (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp c) =
      compOpsB legacyLitMFB c := by
  induction c with
  | query g _ => cases g <;> rfl
  | _ => simp [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp, compOpsB, *]

theorem compOpsB_liftM5Comp1_tlAuthPrim_pqAuthMF {a r : Ty pqSig}
    {c : Comp pqxdhOps pqPrimIface [a] r} {Γ} {e : Expr pqAtomicOps Γ (embedTy a)}
    (he : exprOpsB pqAuthMFOpB e = true) (hc : compOpsB legacyLitMFB c = true) :
    compOpsB pqAuthMFOpB (liftM5Comp1 tlAuthPrim c e) = true :=
  compOpsB_liftM5Comp1 tlAuthPrim pqAuthMFOpB he (compOpsB_mapComp_tlAuthPrim_pqAuthMF hc)

theorem compOpsB_liftM5Comp1_tlPrfMk_pqAuthMF {a r : Ty pqSig}
    {c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface [a] r} {Γ}
    {e : Expr pqAtomicOps Γ (embedTy a)}
    (he : exprOpsB pqAuthMFOpB e = true) (hc : compOpsB legacyLitMFB c = true) :
    compOpsB pqAuthMFOpB (liftM5Comp1 tlPrfMk c e) = true :=
  compOpsB_liftM5Comp1 tlPrfMk pqAuthMFOpB he (compOpsB_mapComp_tlPrfMk_pqAuthMF hc)

theorem compOpsB_liftM5Comp1_tlPrfHmac_pqAuthMF {a r : Ty pqSig}
    {c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface [a] r} {Γ}
    {e : Expr pqAtomicOps Γ (embedTy a)}
    (he : exprOpsB pqAuthMFOpB e = true) (hc : compOpsB legacyLitMFB c = true) :
    compOpsB pqAuthMFOpB (liftM5Comp1 tlPrfHmac c e) = true :=
  compOpsB_liftM5Comp1 tlPrfHmac pqAuthMFOpB he (compOpsB_mapComp_tlPrfHmac_pqAuthMF hc)

theorem compOpsB_liftM5PrimChal1_tlPrfMk_pqAuthMF {a r : Ty pqSig}
    {c : Comp pqxdhOps pqPrimIface [a] r} {Γ} {e : Expr pqAtomicOps Γ (embedTy a)}
    (he : exprOpsB pqAuthMFOpB e = true) (hc : compOpsB legacyLitMFB c = true) :
    compOpsB pqAuthMFOpB (liftM5PrimChal1 tlPrfMk c e) = true :=
  compOpsB_liftM5Comp1_tlPrfMk_pqAuthMF he ((compOpsB_liftPrimComp_legacy c).trans hc)

theorem compOpsB_liftM5PrimChal1_tlPrfHmac_pqAuthMF {a r : Ty pqSig}
    {c : Comp pqxdhOps pqPrimIface [a] r} {Γ} {e : Expr pqAtomicOps Γ (embedTy a)}
    (he : exprOpsB pqAuthMFOpB e = true) (hc : compOpsB legacyLitMFB c = true) :
    compOpsB pqAuthMFOpB (liftM5PrimChal1 tlPrfHmac c e) = true :=
  compOpsB_liftM5Comp1_tlPrfHmac_pqAuthMF he ((compOpsB_liftPrimComp_legacy c).trans hc)

theorem compOpsB_caseOpt {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {p : O.Op → Bool} {Γ a t} {e : Expr O Γ (.opt a)}
    {n : Comp O I Γ t} {s : Comp O I (a :: Γ) t}
    (he : exprOpsB p e = true) (hn : compOpsB p n = true) (hs : compOpsB p s = true) :
    compOpsB p (.caseOpt e n s) = true := by
  simp [compOpsB, he, hn, hs]

private theorem compOpsB_avlSearchB192C {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (cap : Nat) {V : Ty pqAtomicSig} {Γ}
    {tE : Expr pqAtomicOps Γ (avlTy (_root_.ReductionDsl.B 192) V)}
    {kE : Expr pqAtomicOps Γ (_root_.ReductionDsl.B 192)}
    (ht : exprOpsB pqAuthMFOpB tE = true) (hk : exprOpsB pqAuthMFOpB kE = true) :
    compOpsB pqAuthMFOpB (avlSearchB192C (I := I) cap tE kE) = true := by
  unfold avlSearchB192C; exact compOpsB_bind (by simp [compOpsB, exprOpsB, ht, hk]) (by base_rfl)

private theorem compOpsB_avlSearchPair32C {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (cap : Nat) {V : Ty pqAtomicSig} {Γ}
    {tE : Expr pqAtomicOps Γ (avlTy (.prod (_root_.ReductionDsl.B 32) (_root_.ReductionDsl.B 32)) V)}
    {kE : Expr pqAtomicOps Γ (.prod (_root_.ReductionDsl.B 32) (_root_.ReductionDsl.B 32))}
    (ht : exprOpsB pqAuthMFOpB tE = true) (hk : exprOpsB pqAuthMFOpB kE = true) :
    compOpsB pqAuthMFOpB (avlSearchPair32C (I := I) cap tE kE) = true := by
  unfold avlSearchPair32C; exact compOpsB_bind (by simp [compOpsB, exprOpsB, ht, hk]) (by base_rfl)

private theorem compOpsB_avlInsertAtPathC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (cap : Nat) {K V : Ty pqAtomicSig} {Γ}
    {tE : Expr pqAtomicOps Γ (avlTy K V)} {pE : Expr pqAtomicOps Γ (.list avlPathItemTy)}
    {kE : Expr pqAtomicOps Γ K} {vE : Expr pqAtomicOps Γ V}
    (ht : exprOpsB pqAuthMFOpB tE = true) (hp : exprOpsB pqAuthMFOpB pE = true)
    (hk : exprOpsB pqAuthMFOpB kE = true) (hv : exprOpsB pqAuthMFOpB vE = true) :
    compOpsB pqAuthMFOpB (avlInsertAtPathC (I := I) cap tE pE kE vE) = true := by
  unfold avlInsertAtPathC; exact compOpsB_bind (by simp [compOpsB, exprOpsB, ht, hp, hk, hv]) (by base_rfl)

theorem compOpsB_roShadowStepC_pqAuthMF {ι : Type} {T : OracleSpec ι} (A : AtomicIface T) (cap : Nat)
    {Γ} {roE : Expr pqAtomicOps Γ _} {tblE : Expr pqAtomicOps Γ _} {secE : Expr pqAtomicOps Γ _}
    (hr : exprOpsB pqAuthMFOpB roE = true) (ht : exprOpsB pqAuthMFOpB tblE = true)
    (hs : exprOpsB pqAuthMFOpB secE = true) :
    compOpsB pqAuthMFOpB (roShadowStepC A cap roE tblE secE) = true := by
  unfold roShadowStepC
  refine compOpsB_bind (by simp [compOpsB, exprOpsB, hr, ht, hs, pqAuthMFOpB, pqMFOpB])
    (compOpsB_bind (compOpsB_avlSearchB192C cap rfl rfl) ?_)
  exact compOpsB_caseOpt rfl (compOpsB_bind (compOpsB_mapSamp_pqAuthMF A .drKey96)
    (compOpsB_bind (compOpsB_avlInsertAtPathC cap rfl rfl rfl rfl) rfl)) rfl

theorem compOpsB_roRootShadowStepC_pqAuthMF {ι : Type} {T : OracleSpec ι} (A : AtomicIface T) (cap : Nat)
    {Γ} {roE : Expr pqAtomicOps Γ _} {tblE : Expr pqAtomicOps Γ _} {inpE : Expr pqAtomicOps Γ _}
    (hr : exprOpsB pqAuthMFOpB roE = true) (ht : exprOpsB pqAuthMFOpB tblE = true)
    (hi : exprOpsB pqAuthMFOpB inpE = true) :
    compOpsB pqAuthMFOpB (roRootShadowStepC A cap roE tblE inpE) = true := by
  unfold roRootShadowStepC
  refine compOpsB_bind (by simp [compOpsB, exprOpsB, hr, ht, hi, pqAuthMFOpB, pqMFOpB, Expr.v0])
    (compOpsB_bind (compOpsB_avlSearchPair32C cap rfl rfl) ?_)
  exact compOpsB_caseOpt rfl
    (compOpsB_bind
      (compOpsB_bind (compOpsB_mapSamp_pqAuthMF A .bytes32)
        (compOpsB_bind (compOpsB_mapSamp_pqAuthMF A .bytes32) rfl))
      (compOpsB_bind (compOpsB_avlInsertAtPathC cap rfl rfl rfl rfl) rfl)) rfl

theorem compOpsB_syncRoBothC_pqAuthMF {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (cap : Nat) {Γ} {roE : Expr pqAtomicOps Γ _} {rootE : Expr pqAtomicOps Γ _}
    {bothE : Expr pqAtomicOps Γ _}
    (hr : exprOpsB pqAuthMFOpB roE = true) (hrr : exprOpsB pqAuthMFOpB rootE = true)
    (hb : exprOpsB pqAuthMFOpB bothE = true) :
    compOpsB pqAuthMFOpB (syncRoBothC (I := I) cap roE rootE bothE) = true := by
  have h1 : ∀ {Δ : List (Ty pqAtomicSig)} (rE : Expr pqAtomicOps Δ _) (tE : Expr pqAtomicOps Δ _),
      exprOpsB pqAuthMFOpB rE = true → exprOpsB pqAuthMFOpB tE = true →
      compOpsB pqAuthMFOpB (syncRoHeadB192C (I := I) cap rE tE) = true := by
    intro Δ rE tE hre hte; unfold syncRoHeadB192C
    refine compOpsB_bind (by simp [compOpsB, exprOpsB, hre, hte]) ?_
    refine compOpsB_caseOpt rfl rfl (compOpsB_bind (by base_rfl) ?_)
    exact compOpsB_bind (compOpsB_avlSearchB192C cap rfl rfl)
      (compOpsB_caseOpt rfl (compOpsB_avlInsertAtPathC cap rfl rfl rfl rfl) rfl)
  have h2 : ∀ {Δ : List (Ty pqAtomicSig)} (rE : Expr pqAtomicOps Δ _) (tE : Expr pqAtomicOps Δ _),
      exprOpsB pqAuthMFOpB rE = true → exprOpsB pqAuthMFOpB tE = true →
      compOpsB pqAuthMFOpB (syncRoHeadPair32C (I := I) cap rE tE) = true := by
    intro Δ rE tE hre hte; unfold syncRoHeadPair32C
    refine compOpsB_bind (by simp [compOpsB, exprOpsB, hre, hte]) ?_
    refine compOpsB_caseOpt rfl rfl (compOpsB_bind (by base_rfl) ?_)
    exact compOpsB_bind (compOpsB_avlSearchPair32C cap rfl rfl)
      (compOpsB_caseOpt rfl (compOpsB_avlInsertAtPathC cap rfl rfl rfl rfl) rfl)
  unfold syncRoBothC
  exact compOpsB_bind (by simp [compOpsB, exprOpsB, hr, hrr, hb])
    (compOpsB_bind (h1 _ _ rfl rfl) (compOpsB_bind (h2 _ _ rfl rfl) rfl))

theorem compOpsB_syncM5ShadowRespC_pqAuthMF {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (cap : Nat) {Γ} {rsmE : Expr pqAtomicOps Γ (.prod authRespAtomicTy authM5AtomicTy)}
    {roBothE : Expr pqAtomicOps Γ roBothAvlTy}
    (hr : exprOpsB pqAuthMFOpB rsmE = true) (hb : exprOpsB pqAuthMFOpB roBothE = true) :
    compOpsB pqAuthMFOpB (syncM5ShadowRespC (I := I) cap rsmE roBothE) = true := by
  unfold syncM5ShadowRespC
  exact compOpsB_bind (by simp [compOpsB, exprOpsB, hr, hb])
    (compOpsB_bind (compOpsB_syncRoBothC_pqAuthMF cap (by base_rfl) (by base_rfl) rfl) rfl)

theorem compOpsB_roM5ShadowArmC_pqAuthMF {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    (checkAuth : Bool) (cap : Nat) {Γ}
    {msE : Expr pqAtomicOps Γ authM5ShadowStTy} {secE : Expr pqAtomicOps Γ (PB 192)}
    (hm : exprOpsB pqAuthMFOpB msE = true) (hs : exprOpsB pqAuthMFOpB secE = true) :
    compOpsB pqAuthMFOpB (roM5ShadowArmC A checkAuth cap msE secE) = true := by
  unfold roM5ShadowArmC
  refine compOpsB_bind (by simp [compOpsB, exprOpsB, hm, hs]) ?_
  cases checkAuth
  · exact compOpsB_bind (compOpsB_roShadowStepC_pqAuthMF A cap (by base_rfl) rfl rfl) (by base_rfl)
  · exact compOpsB_iteD (by base_rfl) (by base_rfl)
      (compOpsB_bind (compOpsB_roShadowStepC_pqAuthMF A cap (by base_rfl) rfl rfl) (by base_rfl))

theorem compOpsB_roRootM5ShadowArmC_pqAuthMF {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    (checkAuth : Bool) (cap : Nat) {Γ}
    {msE : Expr pqAtomicOps Γ authM5ShadowStTy} {inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))}
    (hm : exprOpsB pqAuthMFOpB msE = true) (hi : exprOpsB pqAuthMFOpB inpE = true) :
    compOpsB pqAuthMFOpB (roRootM5ShadowArmC A checkAuth cap msE inpE) = true := by
  unfold roRootM5ShadowArmC
  refine compOpsB_bind (by simp [compOpsB, exprOpsB, hm, hi]) ?_
  cases checkAuth
  · exact compOpsB_bind (compOpsB_roRootShadowStepC_pqAuthMF A cap (by base_rfl) rfl rfl) (by base_rfl)
  · exact compOpsB_iteD (by base_rfl) (by base_rfl)
      (compOpsB_bind (compOpsB_roRootShadowStepC_pqAuthMF A cap (by base_rfl) rfl rfl) (by base_rfl))

/-! ### 4. Legacy `compQueriesB` helpers -/

theorem compQueriesB_true {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {Γ t} (c : Comp O I Γ t) : compQueriesB (fun _ => true) c = true := by
  induction c <;> simp [compQueriesB, *]

theorem compQueriesB_liftPrimComp {C : ChallengerOracle}
    {p : (pqChalIface C).Tag → Bool} {q : pqPrimIface.Tag → Bool}
    (hpq : ∀ g, q g = true → p (.inl g) = true)
    {Γ t} (c : Comp pqxdhOps pqPrimIface Γ t) (hc : compQueriesB q c = true) :
    compQueriesB p (liftPrimComp (C := C) c) = true := by
  induction c with
  | ret _ | sample _ _ => rfl
  | query _ _ => exact hpq _ hc
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp only [compQueriesB, Bool.and_eq_true] at hc
      simp only [liftPrimComp, compQueriesB, ih1 hc.1, ih2 hc.2, Bool.and_self]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih hc

theorem compQueriesB_liftM5Comp1_tlAuthPrim {p : _root_.SignalPqxdh.Costed.pqAuthPrimIface.Tag → Bool}
    {q : pqPrimIface.Tag → Bool}
    (hpq : ∀ g {Γ'} e', q g = true → compQueriesB p (tlAuthPrim.mapQuery (Γ := Γ') g e') = true)
    {a r : Ty pqSig} {c : Comp pqxdhOps pqPrimIface [a] r} {Γ} {e : Expr pqAtomicOps Γ (embedTy a)}
    (hc : compQueriesB q c = true) : compQueriesB p (liftM5Comp1 tlAuthPrim c e) = true :=
  compQueriesB_liftM5Comp1 tlAuthPrim p (compQueriesB_mapComp tlAuthPrim p q hpq c hc)

theorem compQueriesB_liftM5Comp1_tlPrfMk {p : _root_.SignalPqxdh.Costed.pqPrfMkIface.Tag → Bool}
    {q : _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface.Tag → Bool}
    (hpq : ∀ g {Γ'} e', q g = true → compQueriesB p (tlPrfMk.mapQuery (Γ := Γ') g e') = true)
    {a r : Ty pqSig} {c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface [a] r} {Γ}
    {e : Expr pqAtomicOps Γ (embedTy a)}
    (hc : compQueriesB q c = true) : compQueriesB p (liftM5Comp1 tlPrfMk c e) = true :=
  compQueriesB_liftM5Comp1 tlPrfMk p (compQueriesB_mapComp tlPrfMk p q hpq c hc)

theorem compQueriesB_liftM5Comp1_tlPrfHmac {p : _root_.SignalPqxdh.Costed.pqPrfHmacIface.Tag → Bool}
    {q : _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface.Tag → Bool}
    (hpq : ∀ g {Γ'} e', q g = true → compQueriesB p (tlPrfHmac.mapQuery (Γ := Γ') g e') = true)
    {a r : Ty pqSig} {c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface [a] r} {Γ}
    {e : Expr pqAtomicOps Γ (embedTy a)}
    (hc : compQueriesB q c = true) : compQueriesB p (liftM5Comp1 tlPrfHmac c e) = true :=
  compQueriesB_liftM5Comp1 tlPrfHmac p (compQueriesB_mapComp tlPrfHmac p q hpq c hc)

theorem compQueriesB_liftM5PrimChal1_tlPrfMk {p : _root_.SignalPqxdh.Costed.pqPrfMkIface.Tag → Bool}
    {q : pqPrimIface.Tag → Bool}
    (hpq : ∀ g {Γ'} e', q g = true → compQueriesB p (tlPrfMk.mapQuery (Γ := Γ') (.inl g) e') = true)
    {a r : Ty pqSig} {c : Comp pqxdhOps pqPrimIface [a] r} {Γ} {e : Expr pqAtomicOps Γ (embedTy a)}
    (hc : compQueriesB q c = true) : compQueriesB p (liftM5PrimChal1 tlPrfMk c e) = true :=
  compQueriesB_liftM5Comp1_tlPrfMk (q := fun g => match g with | .inl g => q g | .inr _ => false)
    (fun g _ e' h => by cases g with | inl g => exact hpq g e' h | inr _ => cases h)
    (compQueriesB_liftPrimComp (fun _ h => h) c hc)

theorem compQueriesB_liftM5PrimChal1_tlPrfHmac {p : _root_.SignalPqxdh.Costed.pqPrfHmacIface.Tag → Bool}
    {q : pqPrimIface.Tag → Bool}
    (hpq : ∀ g {Γ'} e', q g = true → compQueriesB p (tlPrfHmac.mapQuery (Γ := Γ') (.inl g) e') = true)
    {a r : Ty pqSig} {c : Comp pqxdhOps pqPrimIface [a] r} {Γ} {e : Expr pqAtomicOps Γ (embedTy a)}
    (hc : compQueriesB q c = true) : compQueriesB p (liftM5PrimChal1 tlPrfHmac c e) = true :=
  compQueriesB_liftM5Comp1_tlPrfHmac (q := fun g => match g with | .inl g => q g | .inr _ => false)
    (fun g _ e' h => by cases g with | inl g => exact hpq g e' h | inr _ => cases h)
    (compQueriesB_liftPrimComp (fun _ h => h) c hc)

/-! ### 5. Unified 3-in-1 Legacy Bound Bundle (`ExprOk`, `LegOk`) -/

structure ExprOk (K L : Nat) {Γ : List (Ty pqSig)} {t : Ty pqSig} (e : Expr pqxdhOps Γ t) : Prop where
  nb : exprNB K e = true
  pb : legAuthExprLenB L e = true
  ops : exprOpsB legacyLitMFB e = true

structure LegOk {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    (K L S Q : Nat) {Γ : List (Ty pqSig)} {t : Ty pqSig} (c : Comp pqxdhOps I Γ t)
    (hsmp : I.smp = pqSamplers := by rfl) : Prop where
  nb : legMapNB K c = true
  pb : legAuthPhaseB L S Q c hsmp = true
  ops : compOpsB legacyLitMFB c = true

theorem ExprOk.le {K K' L L' : Nat} {Γ t} {e : Expr pqxdhOps Γ t} (he : ExprOk K L e)
    (hK : K ≤ K' := by decide) (hL : L ≤ L' := by decide) : ExprOk K' L' e :=
  ⟨Nat.ble_eq_true_of_le ((Nat.le_of_ble_eq_true he.nb).trans hK),
   Nat.ble_eq_true_of_le ((Nat.le_of_ble_eq_true he.pb).trans hL), he.ops⟩

theorem ExprOk.var {Γ t} (x : Var Γ t) : ExprOk 1 6 (.var (O := pqxdhOps) x) := ⟨rfl, rfl, rfl⟩

theorem LegOk.le {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {hsmp : I.smp = pqSamplers} {K K' L L' S S' Q Q' : Nat} {Γ t} {c : Comp pqxdhOps I Γ t}
    (hc : LegOk K L S Q c hsmp) (hK : K ≤ K' := by decide) (hL : L ≤ L' := by decide)
    (hS : S ≤ S' := by decide) (hQ : Q ≤ Q' := by decide) : LegOk K' L' S' Q' c hsmp := by
  have hpb := hc.pb; simp only [legAuthPhaseB, Bool.and_eq_true] at hpb
  exact ⟨Nat.ble_eq_true_of_le ((Nat.le_of_ble_eq_true hc.nb).trans hK), by
    simp only [legAuthPhaseB, Bool.and_eq_true]
    exact ⟨⟨Nat.ble_eq_true_of_le ((Nat.le_of_ble_eq_true hpb.1.1).trans hL),
      Nat.ble_eq_true_of_le ((Nat.le_of_ble_eq_true hpb.1.2).trans hS)⟩,
      Nat.ble_eq_true_of_le ((Nat.le_of_ble_eq_true hpb.2).trans hQ)⟩, hc.ops⟩

theorem LegOk.ret {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {hsmp : I.smp = pqSamplers} {K L : Nat} {Γ t} {e : Expr pqxdhOps Γ t}
    (he : ExprOk K L e) : LegOk (K + 1) L 0 0 (.ret (I := I) e) hsmp := by
  have := Nat.le_of_ble_eq_true he.nb; have := Nat.le_of_ble_eq_true he.pb
  exact ⟨Nat.ble_eq_true_of_le (by dsimp only [legMapNodes]; omega), by
    simp only [legAuthPhaseB, legAuthCompLen, legAuthSamps, compQueries, Bool.and_eq_true]
    exact ⟨⟨Nat.ble_eq_true_of_le (by omega), rfl⟩, rfl⟩, he.ops⟩

theorem LegOk.query {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {hsmp : I.smp = pqSamplers} {K L : Nat} {Γ} (g : I.Tag) {e : Expr pqxdhOps Γ (I.dom g)}
    (he : ExprOk K L e) : LegOk (K + 1) (L + 1145) 0 1 (.query g e) hsmp := by
  have := Nat.le_of_ble_eq_true he.nb; have := Nat.le_of_ble_eq_true he.pb
  exact ⟨Nat.ble_eq_true_of_le (by dsimp only [legMapNodes]; omega), by
    simp only [legAuthPhaseB, legAuthCompLen, legAuthSamps, compQueries, Bool.and_eq_true]
    exact ⟨⟨Nat.ble_eq_true_of_le (by omega), rfl⟩, rfl⟩, he.ops⟩

theorem LegOk.samplePrim {Γ} (s : PSamp) :
    LegOk 20 (legSampLen s) (legSampCount s) 0
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.samplePrim (Γ := Γ) s) rfl := by
  cases s <;> exact ⟨rfl, rfl, rfl⟩

theorem LegOk.bind {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {hsmp : I.smp = pqSamplers} {K1 L1 S1 Q1 K2 L2 S2 Q2 : Nat} {Γ a t}
    {c : Comp pqxdhOps I Γ a} {k : Comp pqxdhOps I (a :: Γ) t}
    (hc : LegOk K1 L1 S1 Q1 c hsmp) (hk : LegOk K2 L2 S2 Q2 k hsmp) :
    LegOk (K1 + K2 + 1) (L1 + L2 + 6) (S1 + S2) (Q1 + Q2) (.bind c k) hsmp := by
  have h1 := hc.pb; have h2 := hk.pb; simp only [legAuthPhaseB, Bool.and_eq_true] at h1 h2
  have := Nat.le_of_ble_eq_true hc.nb; have := Nat.le_of_ble_eq_true hk.nb
  have := Nat.le_of_ble_eq_true h1.1.1; have := Nat.le_of_ble_eq_true h1.1.2; have := Nat.le_of_ble_eq_true h1.2
  have := Nat.le_of_ble_eq_true h2.1.1; have := Nat.le_of_ble_eq_true h2.1.2; have := Nat.le_of_ble_eq_true h2.2
  exact ⟨Nat.ble_eq_true_of_le (by dsimp only [legMapNodes]; omega), by
    simp only [legAuthPhaseB, Bool.and_eq_true]
    exact ⟨⟨Nat.ble_eq_true_of_le (by dsimp only [legAuthCompLen]; omega),
      Nat.ble_eq_true_of_le (by dsimp only [legAuthSamps]; omega)⟩,
      Nat.ble_eq_true_of_le (by dsimp only [compQueries]; omega)⟩,
    by simp only [compOpsB, hc.ops, hk.ops, Bool.and_self]⟩

theorem LegOk.letV {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {hsmp : I.smp = pqSamplers} {K0 L0 K1 L1 S1 Q1 : Nat} {Γ a t}
    {e : Expr pqxdhOps Γ a} {k : Comp pqxdhOps I (a :: Γ) t}
    (he : ExprOk K0 L0 e) (hk : LegOk K1 L1 S1 Q1 k hsmp) :
    LegOk (K0 + 1 + K1 + 1) (L0 + L1 + 6) S1 Q1 (.bind (.ret e) k) hsmp := by
  simpa only [Nat.zero_add] using LegOk.bind (LegOk.ret (hsmp := hsmp) he) hk

theorem LegOk.ite {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {hsmp : I.smp = pqSamplers} {K0 L0 K1 L1 S1 Q1 K2 L2 S2 Q2 : Nat} {Γ t}
    {b : Expr pqxdhOps Γ .bool} {c d : Comp pqxdhOps I Γ t}
    (hb : ExprOk K0 L0 b) (hc : LegOk K1 L1 S1 Q1 c hsmp) (hd : LegOk K2 L2 S2 Q2 d hsmp) :
    LegOk (K0 + K1 + K2 + 1) (L0 + L1 + L2 + 6) (S1 + S2) (Q1 + Q2) (.ite b c d) hsmp := by
  have h1 := hc.pb; have h2 := hd.pb; simp only [legAuthPhaseB, Bool.and_eq_true] at h1 h2
  have := Nat.le_of_ble_eq_true hb.nb; have := Nat.le_of_ble_eq_true hb.pb
  have := Nat.le_of_ble_eq_true hc.nb; have := Nat.le_of_ble_eq_true hd.nb
  have := Nat.le_of_ble_eq_true h1.1.1; have := Nat.le_of_ble_eq_true h1.1.2; have := Nat.le_of_ble_eq_true h1.2
  have := Nat.le_of_ble_eq_true h2.1.1; have := Nat.le_of_ble_eq_true h2.1.2; have := Nat.le_of_ble_eq_true h2.2
  exact ⟨Nat.ble_eq_true_of_le (by dsimp only [legMapNodes]; omega), by
    simp only [legAuthPhaseB, Bool.and_eq_true]
    exact ⟨⟨Nat.ble_eq_true_of_le (by dsimp only [legAuthCompLen]; omega),
      Nat.ble_eq_true_of_le (by dsimp only [legAuthSamps]; omega)⟩,
      Nat.ble_eq_true_of_le (by dsimp only [compQueries]; omega)⟩,
    by simp only [compOpsB, hb.ops, hc.ops, hd.ops, Bool.and_self]⟩

theorem LegOk.caseOpt {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {hsmp : I.smp = pqSamplers} {K0 L0 K1 L1 S1 Q1 K2 L2 S2 Q2 : Nat} {Γ a t}
    {e : Expr pqxdhOps Γ (.opt a)} {n : Comp pqxdhOps I Γ t} {s : Comp pqxdhOps I (a :: Γ) t}
    (he : ExprOk K0 L0 e) (hn : LegOk K1 L1 S1 Q1 n hsmp) (hs : LegOk K2 L2 S2 Q2 s hsmp) :
    LegOk (K0 + K1 + K2 + 1) (L0 + L1 + L2 + 21) (S1 + S2) (Q1 + Q2) (.caseOpt e n s) hsmp := by
  have h1 := hn.pb; have h2 := hs.pb; simp only [legAuthPhaseB, Bool.and_eq_true] at h1 h2
  have := Nat.le_of_ble_eq_true he.nb; have := Nat.le_of_ble_eq_true he.pb
  have := Nat.le_of_ble_eq_true hn.nb; have := Nat.le_of_ble_eq_true hs.nb
  have := Nat.le_of_ble_eq_true h1.1.1; have := Nat.le_of_ble_eq_true h1.1.2; have := Nat.le_of_ble_eq_true h1.2
  have := Nat.le_of_ble_eq_true h2.1.1; have := Nat.le_of_ble_eq_true h2.1.2; have := Nat.le_of_ble_eq_true h2.2
  exact ⟨Nat.ble_eq_true_of_le (by dsimp only [legMapNodes]; omega), by
    simp only [legAuthPhaseB, Bool.and_eq_true]
    exact ⟨⟨Nat.ble_eq_true_of_le (by dsimp only [legAuthCompLen]; omega),
      Nat.ble_eq_true_of_le (by dsimp only [legAuthSamps]; omega)⟩,
      Nat.ble_eq_true_of_le (by dsimp only [compQueries]; omega)⟩,
    by simp only [compOpsB, he.ops, hn.ops, hs.ops, Bool.and_self]⟩

theorem LegOk.caseSum {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {hsmp : I.smp = pqSamplers} {K0 L0 K1 L1 S1 Q1 K2 L2 S2 Q2 : Nat} {Γ a b t}
    {e : Expr pqxdhOps Γ (.sum a b)} {l : Comp pqxdhOps I (a :: Γ) t} {r : Comp pqxdhOps I (b :: Γ) t}
    (he : ExprOk K0 L0 e) (hl : LegOk K1 L1 S1 Q1 l hsmp) (hr : LegOk K2 L2 S2 Q2 r hsmp) :
    LegOk (K0 + K1 + K2 + 1) (L0 + L1 + L2 + 39) (S1 + S2) (Q1 + Q2) (.caseSum e l r) hsmp := by
  have h1 := hl.pb; have h2 := hr.pb; simp only [legAuthPhaseB, Bool.and_eq_true] at h1 h2
  have := Nat.le_of_ble_eq_true he.nb; have := Nat.le_of_ble_eq_true he.pb
  have := Nat.le_of_ble_eq_true hl.nb; have := Nat.le_of_ble_eq_true hr.nb
  have := Nat.le_of_ble_eq_true h1.1.1; have := Nat.le_of_ble_eq_true h1.1.2; have := Nat.le_of_ble_eq_true h1.2
  have := Nat.le_of_ble_eq_true h2.1.1; have := Nat.le_of_ble_eq_true h2.1.2; have := Nat.le_of_ble_eq_true h2.2
  exact ⟨Nat.ble_eq_true_of_le (by dsimp only [legMapNodes]; omega), by
    simp only [legAuthPhaseB, Bool.and_eq_true]
    exact ⟨⟨Nat.ble_eq_true_of_le (by dsimp only [legAuthCompLen]; omega),
      Nat.ble_eq_true_of_le (by dsimp only [legAuthSamps]; omega)⟩,
      Nat.ble_eq_true_of_le (by dsimp only [compQueries]; omega)⟩,
    by simp only [compOpsB, he.ops, hl.ops, hr.ops, Bool.and_self]⟩

theorem LegOk.findM {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {hsmp : I.smp = pqSamplers} {K0 L0 K1 L1 S1 Q1 : Nat} (n : Nat) {Γ a}
    {e : Expr pqxdhOps Γ (.list a)} {b : Comp pqxdhOps I (a :: Γ) .bool}
    (he : ExprOk K0 L0 e) (hb : LegOk K1 L1 S1 Q1 b hsmp) :
    LegOk (K0 + K1 + 1) (L0 + L1 + 52) S1 Q1 (.findM n e b) hsmp := by
  have h1 := hb.pb; simp only [legAuthPhaseB, Bool.and_eq_true] at h1
  have := Nat.le_of_ble_eq_true he.nb; have := Nat.le_of_ble_eq_true he.pb
  have := Nat.le_of_ble_eq_true hb.nb; have := Nat.le_of_ble_eq_true h1.1.1
  exact ⟨Nat.ble_eq_true_of_le (by dsimp only [legMapNodes]; omega), by
    simp only [legAuthPhaseB, Bool.and_eq_true]
    exact ⟨⟨Nat.ble_eq_true_of_le (by dsimp only [legAuthCompLen]; omega), h1.1.2⟩, h1.2⟩,
    by simp only [compOpsB, he.ops, hb.ops, Bool.and_self]⟩

theorem LegOk.consumeFirstM {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {hsmp : I.smp = pqSamplers} {K0 L0 K1 L1 S1 Q1 K2 L2 : Nat} (n : Nat) {Γ a}
    {l : Expr pqxdhOps Γ (.list a)} {p : Comp pqxdhOps I (a :: Γ) .bool}
    {mk : Expr pqxdhOps (a :: Γ) a}
    (hl : ExprOk K0 L0 l) (hp : LegOk K1 L1 S1 Q1 p hsmp) (hmk : ExprOk K2 L2 mk) :
    LegOk (K0 + K1 + K2 + 1) (L0 + L1 + L2 + 104) S1 Q1 (.consumeFirstM n l p mk) hsmp := by
  have h1 := hp.pb; simp only [legAuthPhaseB, Bool.and_eq_true] at h1
  have := Nat.le_of_ble_eq_true hl.nb; have := Nat.le_of_ble_eq_true hl.pb
  have := Nat.le_of_ble_eq_true hp.nb; have := Nat.le_of_ble_eq_true h1.1.1
  have := Nat.le_of_ble_eq_true hmk.nb; have := Nat.le_of_ble_eq_true hmk.pb
  exact ⟨Nat.ble_eq_true_of_le (by dsimp only [legMapNodes]; omega), by
    simp only [legAuthPhaseB, Bool.and_eq_true]
    exact ⟨⟨Nat.ble_eq_true_of_le (by dsimp only [legAuthCompLen]; omega), h1.1.2⟩, h1.2⟩,
    by simp only [compOpsB, hl.ops, hp.ops, hmk.ops, Bool.and_self]⟩

theorem LegOk.liftPrimComp {C : ChallengerOracle} {K L S Q : Nat} {Γ t}
    {c : Comp pqxdhOps pqPrimIface Γ t} (hc : LegOk K L S Q c) :
    LegOk K L S Q (liftPrimComp (C := C) c) :=
  ⟨legMapNB_liftPrimComp hc.nb, legAuthPhaseB_liftPrimComp hc.pb,
   (compOpsB_liftPrimComp_legacy c).trans hc.ops⟩

theorem legMapNodes_liftGdhComp {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface Γ t) :
    legMapNodes (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp c) = legMapNodes c := by
  induction c with
  | query g _ => cases g <;> rfl
  | _ => simp [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp, legMapNodes, *]

theorem LegOk.liftGdhComp {K L S Q : Nat} {Γ t}
    {c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface Γ t} (hc : LegOk K L S Q c) :
    LegOk K L S Q (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp c) :=
  ⟨by simpa only [legMapNB, legMapNodes_liftGdhComp] using hc.nb,
   legAuthPhaseB_liftGdhComp hc.pb, (compOpsB_liftGdhComp_legacy c).trans hc.ops⟩

/-! ### 6. Shared M5 Building-Block `LegOk` Lemmas -/

local macro "eok_rfl" : tactic => `(tactic| exact ⟨by base_rfl, by base_rfl, by base_rfl⟩)
local macro "lok_rfl" : tactic => `(tactic| exact ⟨by base_rfl, by base_rfl, by base_rfl⟩)

section SharedM5LegOk

open _root_.SignalPqxdh (Setup authMaxMsgLen authMaxWireLen)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (Ext PT v letV bindV caseOptV caseSumV
  findMV consumeFirstMV drKeyTy msgKeysTy idealShadowTy sendQTy recvQTy recvFinishTagTy
  sessionIdTy findHonestC findHonestHC koskBundleOkHC koskSenderOkC resolveSigPkHC
  hkdfRoC rootRoC checkBundleProvenanceExactHC checkBundleSpkHonIdealHC matchIdealHC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (RSM5
  authM5StateTy evalCorruptedTailKC evalIdealRootCacheKC evalMkSaltCacheKC evalRecvScheduleG3_7KC
  finalizeAuthM5BodyKC finalizeAuthM5ClosedKC finalizeAuthM5HybKC finishAuthM5RecvKC
  finishRecvG3_7TailKC idealRootCacheTy m5MkSaltCacheTy m5RecvSchedResTy preparedM5RecvTy
  preparedM5SendTy roCacheLegTy rootRoCacheLegTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH (
  finishAuthM5SendNoPHC finishNonIdealSendHC finishUnifSendHC prepareAuthM5RecvHC
  prepareAuthM5SendHC)

theorem legOk_finishAuthM5SendNoPHC {Ka La : Nat} {Γ : List PT}
    {p : Expr pqxdhOps Γ preparedM5SendTy}
    {mkSeed ck1_1 : Expr pqxdhOps Γ (_root_.SignalPqxdh.LegacyCosted.B 32)}
    {spqrSalt? : Expr pqxdhOps Γ (.opt (_root_.SignalPqxdh.LegacyCosted.B 32))}
    {pqMsg : Expr pqxdhOps Γ (_root_.SignalPqxdh.LegacyCosted.B authMaxWireLen)}
    {mk : Expr pqxdhOps Γ msgKeysTy}
    {ad : Expr pqxdhOps Γ (_root_.SignalPqxdh.LegacyCosted.B 8318)}
    {aeadCt : Expr pqxdhOps Γ (_root_.SignalPqxdh.LegacyCosted.B authMaxWireLen)}
    {msgPlain : Expr pqxdhOps Γ (_root_.SignalPqxdh.LegacyCosted.B authMaxMsgLen)}
    {mst : Expr pqxdhOps Γ authM5StateTy} {sh : Expr pqxdhOps Γ idealShadowTy}
    (hargs : ExprOk Ka La (.pair p (.pair mst (.pair sh (.pair mkSeed (.pair ck1_1 (.pair spqrSalt?
      (.pair pqMsg (.pair mk (.pair ad (.pair aeadCt msgPlain))))))))))) :
    LegOk (Ka + 1600) (La + 28000) 0 3
      (finishAuthM5SendNoPHC p mkSeed ck1_1 spqrSalt? pqMsg mk ad aeadCt msgPlain mst sh) := by
  unfold finishAuthM5SendNoPHC
  exact (LegOk.letV hargs (⟨by base_rfl, by base_rfl, by base_rfl⟩ : LegOk 1590 27990 0 3 _)).le
    (by omega) (by omega) (by decide) (by decide)

theorem LegOk.iteOpt (flag : Bool) {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {hsmp : I.smp = pqSamplers} {K0 L0 K1 L1 S1 Q1 : Nat} {Γ a}
    {cond : Expr pqxdhOps Γ .bool} {body : Comp pqxdhOps I Γ (.opt a)}
    (hc : ExprOk K0 L0 cond) (hb : LegOk K1 L1 S1 Q1 body hsmp) :
    LegOk (K0 + 5 + K1 + 1) (L0 + 10 + L1 + 6) S1 Q1
      ((if flag then fun b => .ite cond (.ret .none) b else id) body) hsmp := by
  cases flag
  · exact hb.le (by omega) (by omega) le_rfl le_rfl
  · exact (LegOk.ite hc (LegOk.ret (⟨rfl, rfl, rfl⟩ : ExprOk 4 10 .none)) hb).le
      (by omega) (by omega) (by omega) (by omega)

theorem LegOk.ifBool (flag : Bool) {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {hsmp : I.smp = pqSamplers} {K L S Q : Nat} {Γ t} {c1 c2 : Comp pqxdhOps I Γ t}
    (h1 : LegOk K L S Q c1 hsmp) (h2 : LegOk K L S Q c2 hsmp) :
    LegOk K L S Q (if flag then c1 else c2) hsmp := by
  cases flag <;> assumption

theorem legOk_finishNonIdealSendHC {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy) (sh : Var Γ₃ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    LegOk 2500 48000 0 8 (finishNonIdealSendHC (Δ := Δ) p mst sh) := by
  unfold finishNonIdealSendHC
  exact (LegOk.bind (LegOk.query _ (by eok_rfl : ExprOk 30 300 _)) <|
    LegOk.bind (LegOk.query _ (by eok_rfl : ExprOk 30 300 _)) <|
    LegOk.bind (LegOk.query _ (by eok_rfl : ExprOk 40 400 _)) <|
    LegOk.caseOpt (ExprOk.var _) (by lok_rfl : LegOk 350 6000 0 0 _) <|
    LegOk.letV (by eok_rfl : ExprOk 200 4000 _) <|
    LegOk.bind (LegOk.query _ (by eok_rfl : ExprOk 30 300 _)) <|
    LegOk.bind (LegOk.query _ (by eok_rfl : ExprOk 40 400 _)) <|
    legOk_finishAuthM5SendNoPHC (by eok_rfl : ExprOk 80 1200 _)).le

theorem legOk_finishUnifSendHC {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy)
    (nonB2 : Var Γ₃ (.list (_root_.SignalPqxdh.LegacyCosted.B 32))) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    LegOk 4500 84000 6 12 (finishUnifSendHC (Δ := Δ) p mst nonB2 sh) := by
  unfold finishUnifSendHC
  exact (LegOk.letV (by eok_rfl : ExprOk 40 500 _) <|
    LegOk.bind (by lok_rfl : LegOk 150 4000 2 2 _) <|
    LegOk.bind (LegOk.query _ (by eok_rfl : ExprOk 40 400 _)) <|
    LegOk.caseOpt (ExprOk.var _) (by lok_rfl : LegOk 350 6000 0 0 _) <|
    LegOk.letV (by eok_rfl : ExprOk 200 4000 _) <|
    LegOk.ite (by eok_rfl : ExprOk 30 300 _)
      (LegOk.bind (LegOk.samplePrim .msgKeys80) <|
       LegOk.bind (LegOk.query _ (by eok_rfl : ExprOk 40 400 _)) <|
       LegOk.bind (LegOk.samplePrim .bytes32) <|
       LegOk.letV (by eok_rfl : ExprOk 80 1200 _) <|
       LegOk.bind (legOk_finishAuthM5SendNoPHC (by eok_rfl : ExprOk 80 1200 _))
         (by lok_rfl : LegOk 30 400 0 0 _))
      (LegOk.bind (LegOk.query _ (by eok_rfl : ExprOk 30 300 _)) <|
       LegOk.bind (LegOk.query _ (by eok_rfl : ExprOk 40 400 _)) <|
       LegOk.bind (legOk_finishAuthM5SendNoPHC (by eok_rfl : ExprOk 80 1200 _))
         (by lok_rfl : LegOk 30 400 0 0 _))).le

theorem legOk_prepareAuthM5SendHC (checkAuth : Bool) (S : Setup) (K_on K_ro : Nat) (opk : Bool)
    {Γ₁ Γ₂ Δ : List PT} {Ka La : Nat} {idealFreshAead : Expr pqxdhOps Δ .bool}
    (hid : ExprOk Ka La idealFreshAead)
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    LegOk (Ka + 5200) (La + 135000) 14 48
      (prepareAuthM5SendHC (Δ := Δ) checkAuth S K_on K_ro opk idealFreshAead mst x) := by
  unfold prepareAuthM5SendHC
  exact (LegOk.letV hid <| LegOk.letV (by eok_rfl : ExprOk 20 200 _) <|
    LegOk.iteOpt checkAuth (by eok_rfl : ExprOk 30 300 _) <|
    LegOk.letV (by eok_rfl : ExprOk 20 200 _) <| LegOk.letV (by eok_rfl : ExprOk 20 200 _) <|
    LegOk.letV (by eok_rfl : ExprOk 20 200 _) <| LegOk.letV (by eok_rfl : ExprOk 20 200 _) <|
    LegOk.letV (by eok_rfl : ExprOk 20 200 _) <|
    LegOk.letV (by cases opk <;> eok_rfl : ExprOk 20 200 _) <|
    LegOk.ite (by eok_rfl : ExprOk 40 500 _) (by lok_rfl : LegOk 5 10 0 0 _) <|
    LegOk.ite (by eok_rfl : ExprOk 120 2000 _) (by lok_rfl : LegOk 5 10 0 0 _) <|
    LegOk.caseOpt (by eok_rfl : ExprOk 80 1200 _) (by lok_rfl : LegOk 5 10 0 0 _) <|
    LegOk.letV (by eok_rfl : ExprOk 20 200 _) <|
    LegOk.bind (by lok_rfl : LegOk 200 5000 0 4 _) <|
    LegOk.letV (by eok_rfl : ExprOk 40 500 _) <|
    LegOk.ite (by eok_rfl : ExprOk 40 600 _) (by lok_rfl : LegOk 5 10 0 0 _) <|
    LegOk.letV (by eok_rfl : ExprOk 40 600 _) <|
    LegOk.bind (by lok_rfl : LegOk 800 28000 0 14 _) <|
    LegOk.ite (by eok_rfl : ExprOk 20 200 _) (by lok_rfl : LegOk 5 10 0 0 _) <|
    LegOk.bind (LegOk.samplePrim .bytes32) <| LegOk.bind (LegOk.samplePrim .bytes32) <|
    LegOk.bind (LegOk.samplePrim .bytes32) <| LegOk.bind (LegOk.samplePrim .bytes32) <|
    LegOk.bind (by lok_rfl : LegOk 200 5000 0 4 _) <|
    LegOk.bind (LegOk.query _ (by eok_rfl : ExprOk 120 2000 _)) <|
    LegOk.bind (LegOk.query _ (by eok_rfl : ExprOk 120 2000 _)) <|
    LegOk.ite (by eok_rfl : ExprOk 20 200 _) (by lok_rfl : LegOk 5 10 0 0 _) <|
    LegOk.bind (LegOk.query _ (by eok_rfl : ExprOk 40 500 _)) <|
    LegOk.caseOpt (ExprOk.var _) (by lok_rfl : LegOk 5 10 0 0 _) <|
    LegOk.letV (by eok_rfl : ExprOk 20 200 _) <| LegOk.letV (by eok_rfl : ExprOk 20 200 _) <|
    LegOk.bind (LegOk.query _ (ExprOk.var _)) <|
    LegOk.bind (by lok_rfl : LegOk 800 22000 0 10 _) <|
    LegOk.bind (by lok_rfl : LegOk 600 16000 0 6 _) <|
    LegOk.letV (by eok_rfl : ExprOk 60 800 _) <|
    LegOk.bind (LegOk.query _ (by eok_rfl : ExprOk 40 500 _)) <|
    LegOk.bind (LegOk.query _ (by eok_rfl : ExprOk 40 500 _)) <|
    LegOk.bind (LegOk.query _ (by eok_rfl : ExprOk 40 500 _)) <|
    LegOk.bind (by lok_rfl : LegOk 50 2000 0 1 _) <|
    LegOk.letV (by eok_rfl : ExprOk 250 4500 _) <|
    LegOk.bind (LegOk.ite (ExprOk.var _) (by lok_rfl : LegOk 60 900 3 0 _) (by lok_rfl : LegOk 200 4000 3 0 _)) <|
    LegOk.bind (LegOk.query _ (ExprOk.var _)) <|
    LegOk.bind (LegOk.query _ (by eok_rfl : ExprOk 40 500 _)) <|
    LegOk.bind (LegOk.ite (ExprOk.var _) (by lok_rfl : LegOk 80 800 2 0 _) (by lok_rfl : LegOk 200 4000 2 0 _)) <|
    (by lok_rfl : LegOk 150 2000 0 0 _)).le
    (by omega) (by dsimp only [legSampLen]; omega) (by decide) (by decide)

theorem legOk_prepareAuthM5RecvHC (checkAuth : Bool) (S : Setup) (K_on : Nat) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ recvQTy) (sh : Var Γ₃ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    LegOk 4200 105000 0 36 (prepareAuthM5RecvHC (Δ := Δ) checkAuth S K_on opk mst x sh) := by
  unfold prepareAuthM5RecvHC
  exact (LegOk.letV (by eok_rfl : ExprOk 20 200 _) <| LegOk.letV (by eok_rfl : ExprOk 20 200 _) <|
    LegOk.iteOpt checkAuth (by eok_rfl : ExprOk 30 300 _) <|
    LegOk.letV (by eok_rfl : ExprOk 20 200 _) <| LegOk.letV (by eok_rfl : ExprOk 20 200 _) <|
    LegOk.letV (by eok_rfl : ExprOk 30 300 _) <|
    LegOk.ite (by cases opk <;> eok_rfl : ExprOk 160 2800 _) (by lok_rfl : LegOk 5 10 0 0 _) <|
    LegOk.ite (by cases opk <;> eok_rfl : ExprOk 120 2000 _) (by lok_rfl : LegOk 5 10 0 0 _) <|
    LegOk.bind (by lok_rfl : LegOk 200 5000 0 5 _) <|
    LegOk.ite (by eok_rfl : ExprOk 20 200 _) (by lok_rfl : LegOk 5 10 0 0 _) <|
    LegOk.caseOpt (by eok_rfl : ExprOk 80 1200 _) (by lok_rfl : LegOk 5 10 0 0 _) <|
    LegOk.caseOpt (by eok_rfl : ExprOk 80 1200 _) (by lok_rfl : LegOk 5 10 0 0 _) <|
    LegOk.letV (by eok_rfl : ExprOk 20 200 _) <| LegOk.letV (by eok_rfl : ExprOk 20 200 _) <|
    LegOk.letV (by eok_rfl : ExprOk 250 4500 _) <|
    LegOk.ifBool opk (K := 3000) (L := 76000) (S := 0) (Q := 30)
      (LegOk.caseOpt (by eok_rfl : ExprOk 80 1200 _) (by lok_rfl : LegOk 5 10 0 0 _) <|
        LegOk.letV (by eok_rfl : ExprOk 20 200 _) <|
        LegOk.ite (by eok_rfl : ExprOk 30 300 _) (by lok_rfl : LegOk 5 10 0 0 _) <|
        LegOk.bind (LegOk.query _ (by eok_rfl : ExprOk 30 300 _)) <|
        LegOk.bind (LegOk.query _ (by eok_rfl : ExprOk 30 300 _)) <|
        LegOk.ite (by eok_rfl : ExprOk 40 500 _) (by lok_rfl : LegOk 5 10 0 0 _) <|
        LegOk.bind (LegOk.query _ (by eok_rfl : ExprOk 40 500 _)) <|
        LegOk.caseOpt (ExprOk.var _) (by lok_rfl : LegOk 5 10 0 0 _) <|
        LegOk.letV (by eok_rfl : ExprOk 60 800 _) <| LegOk.letV (by eok_rfl : ExprOk 60 800 _) <|
        LegOk.bind (LegOk.query _ (by eok_rfl : ExprOk 40 500 _)) <|
        LegOk.bind (LegOk.query _ (by eok_rfl : ExprOk 40 500 _)) <|
        LegOk.bind (LegOk.query _ (by eok_rfl : ExprOk 40 500 _)) <|
        LegOk.bind (LegOk.query _ (by eok_rfl : ExprOk 40 500 _)) <|
        LegOk.letV (by eok_rfl : ExprOk 250 4500 _) <|
        LegOk.bind (LegOk.query _ (by eok_rfl : ExprOk 40 500 _)) <|
        LegOk.bind (by lok_rfl : LegOk 200 5000 0 4 _) <|
        LegOk.letV (by eok_rfl : ExprOk 40 500 _) <| LegOk.letV (by eok_rfl : ExprOk 30 300 _) <|
        LegOk.letV (by eok_rfl : ExprOk 30 300 _) <| LegOk.letV (by eok_rfl : ExprOk 30 300 _) <|
        LegOk.letV (by eok_rfl : ExprOk 30 300 _) <|
        LegOk.bind (LegOk.findM _ (ExprOk.var _) (by lok_rfl : LegOk 800 22000 0 12 _)) <|
        LegOk.letV (by eok_rfl : ExprOk 30 300 _) <|
        LegOk.bind (by lok_rfl : LegOk 60 4000 0 2 _) <|
        LegOk.letV (by eok_rfl : ExprOk 200 4000 _) <| LegOk.letV (by eok_rfl : ExprOk 60 800 _) <|
        (by lok_rfl : LegOk 80 1000 0 0 _)).le
      (LegOk.bind (LegOk.query _ (by eok_rfl : ExprOk 30 300 _)) <|
        LegOk.bind (LegOk.query _ (by eok_rfl : ExprOk 30 300 _)) <|
        LegOk.ite (by eok_rfl : ExprOk 40 500 _) (by lok_rfl : LegOk 5 10 0 0 _) <|
        LegOk.bind (LegOk.query _ (by eok_rfl : ExprOk 40 500 _)) <|
        LegOk.caseOpt (ExprOk.var _) (by lok_rfl : LegOk 5 10 0 0 _) <|
        LegOk.letV (by eok_rfl : ExprOk 60 800 _) <| LegOk.letV (by eok_rfl : ExprOk 60 800 _) <|
        LegOk.bind (LegOk.query _ (by eok_rfl : ExprOk 40 500 _)) <|
        LegOk.bind (LegOk.query _ (by eok_rfl : ExprOk 40 500 _)) <|
        LegOk.bind (LegOk.query _ (by eok_rfl : ExprOk 40 500 _)) <|
        LegOk.letV (by eok_rfl : ExprOk 250 4500 _) <|
        LegOk.bind (LegOk.query _ (by eok_rfl : ExprOk 40 500 _)) <|
        LegOk.bind (by lok_rfl : LegOk 200 5000 0 4 _) <|
        LegOk.letV (by eok_rfl : ExprOk 40 500 _) <| LegOk.letV (by eok_rfl : ExprOk 30 300 _) <|
        LegOk.letV (by eok_rfl : ExprOk 30 300 _) <| LegOk.letV (by eok_rfl : ExprOk 20 200 _) <|
        LegOk.letV (by eok_rfl : ExprOk 30 300 _) <|
        LegOk.bind (LegOk.findM _ (ExprOk.var _) (by lok_rfl : LegOk 800 22000 0 12 _)) <|
        LegOk.letV (by eok_rfl : ExprOk 30 300 _) <|
        LegOk.bind (by lok_rfl : LegOk 60 4000 0 2 _) <|
        LegOk.letV (by eok_rfl : ExprOk 200 4000 _) <| LegOk.letV (by eok_rfl : ExprOk 60 800 _) <|
        (by lok_rfl : LegOk 80 1000 0 0 _)).le).le

theorem legOk_finishAuthM5RecvKC (checkAuth : Bool) (S : Setup) (K_on : Nat)
    {Γ₁ Δ : List PT} {Ka La : Nat} (tag : Var Γ₁ recvFinishTagTy)
    {schedRes : Expr pqxdhOps Δ m5RecvSchedResTy} (hsr : ExprOk Ka La schedRes) [Ext Γ₁ Δ] :
    LegOk (Ka + 5200) (La + 102000) 0 26 (finishAuthM5RecvKC (Δ := Δ) checkAuth S K_on tag schedRes) := by
  unfold finishAuthM5RecvKC
  exact (LegOk.letV hsr <|
    LegOk.letV (by eok_rfl : ExprOk 10 100 _) <|
    LegOk.letV (by eok_rfl : ExprOk 10 100 _) <|
    LegOk.letV (by eok_rfl : ExprOk 10 100 _) <|
    LegOk.letV (by eok_rfl : ExprOk 10 100 _) <|
    LegOk.letV (by eok_rfl : ExprOk 10 100 _) <|
    LegOk.caseSum (ExprOk.var _)
      (LegOk.letV (by eok_rfl : ExprOk 10 100 _) <| LegOk.letV (by eok_rfl : ExprOk 10 100 _) <|
       LegOk.letV (by eok_rfl : ExprOk 10 100 _) <| LegOk.letV (by eok_rfl : ExprOk 10 100 _) <|
       LegOk.letV (by eok_rfl : ExprOk 10 100 _) <| LegOk.letV (by eok_rfl : ExprOk 10 100 _) <|
       LegOk.letV (by eok_rfl : ExprOk 10 100 _) <| LegOk.letV (by eok_rfl : ExprOk 20 200 _) <|
       LegOk.caseOpt (ExprOk.var _) (by lok_rfl : LegOk 250 4000 0 0 _) <|
       LegOk.letV (by eok_rfl : ExprOk 10 100 _) <| LegOk.letV (by eok_rfl : ExprOk 10 100 _) <|
       LegOk.letV (by eok_rfl : ExprOk 10 100 _) <| LegOk.letV (by eok_rfl : ExprOk 10 100 _) <|
       LegOk.letV (by eok_rfl : ExprOk 200 3500 _) <|
       LegOk.bind (by lok_rfl : LegOk 150 4500 0 3 _) <|
       LegOk.caseOpt (ExprOk.var _) (by lok_rfl : LegOk 350 5500 0 0 _) <|
       LegOk.ite (by eok_rfl : ExprOk 30 300 _)
         (LegOk.letV (by eok_rfl : ExprOk 100 1500 _) <|
          LegOk.bind (LegOk.consumeFirstM _ (by eok_rfl : ExprOk 30 300 _)
            (by lok_rfl : LegOk 400 16000 0 10 _) (by eok_rfl : ExprOk 60 800 _)) <|
          LegOk.letV (by cases checkAuth <;> eok_rfl : ExprOk 40 600 _) <|
          (by lok_rfl : LegOk 400 6500 0 0 _))
         (by lok_rfl : LegOk 350 5500 0 0 _))
      (LegOk.letV (by eok_rfl : ExprOk 10 100 _) <| LegOk.letV (by eok_rfl : ExprOk 10 100 _) <|
       LegOk.letV (by eok_rfl : ExprOk 10 100 _) <| LegOk.letV (by eok_rfl : ExprOk 10 100 _) <|
       LegOk.letV (by eok_rfl : ExprOk 10 100 _) <| LegOk.letV (by eok_rfl : ExprOk 10 100 _) <|
       LegOk.letV (by eok_rfl : ExprOk 20 200 _) <|
       LegOk.caseOpt (ExprOk.var _) (by lok_rfl : LegOk 250 4000 0 0 _) <|
       LegOk.letV (by eok_rfl : ExprOk 10 100 _) <| LegOk.letV (by eok_rfl : ExprOk 10 100 _) <|
       LegOk.letV (by eok_rfl : ExprOk 10 100 _) <| LegOk.letV (by eok_rfl : ExprOk 10 100 _) <|
       LegOk.bind (by lok_rfl : LegOk 150 4500 0 3 _) <|
       LegOk.caseOpt (ExprOk.var _) (by lok_rfl : LegOk 350 5500 0 0 _) <|
       LegOk.ite (by eok_rfl : ExprOk 30 300 _)
         (LegOk.letV (by eok_rfl : ExprOk 100 1500 _) <|
          LegOk.bind (LegOk.consumeFirstM _ (by eok_rfl : ExprOk 30 300 _)
            (by lok_rfl : LegOk 400 16000 0 10 _) (by eok_rfl : ExprOk 60 800 _)) <|
          LegOk.letV (by cases checkAuth <;> eok_rfl : ExprOk 40 600 _) <|
          (by lok_rfl : LegOk 400 6500 0 0 _))
         (by lok_rfl : LegOk 350 5500 0 0 _))).le
    (by omega) (by omega) (by decide) (by decide)

theorem legOk_evalIdealRootCacheKC (K_on : Nat) {Ka La : Nat} {Γ : List PT}
    {irc : Expr pqxdhOps Γ idealRootCacheTy} {sid : Expr pqxdhOps Γ sessionIdTy}
    {dh : Expr pqxdhOps Γ (_root_.SignalPqxdh.LegacyCosted.B 32)}
    (hargs : ExprOk Ka La (.pair irc (.pair sid dh))) :
    LegOk (Ka + 250) (La + 4000) 2 0 (evalIdealRootCacheKC K_on irc sid dh) := by
  unfold evalIdealRootCacheKC
  exact (LegOk.letV hargs (by lok_rfl : LegOk 245 3990 2 0 _)).le
    (by omega) (by omega) (by decide) (by decide)

theorem legOk_evalMkSaltCacheKC (K_on : Nat) {Ka La : Nat} {Γ : List PT}
    {mkc : Expr pqxdhOps Γ m5MkSaltCacheTy} {sid : Expr pqxdhOps Γ sessionIdTy}
    {effSalt : Expr pqxdhOps Γ (_root_.SignalPqxdh.LegacyCosted.B 32)}
    (hargs : ExprOk Ka La (.pair mkc (.pair sid effSalt))) :
    LegOk (Ka + 250) (La + 4000) 3 0 (evalMkSaltCacheKC K_on mkc sid effSalt) := by
  unfold evalMkSaltCacheKC
  exact (LegOk.letV hargs (by lok_rfl : LegOk 245 3990 3 0 _)).le
    (by omega) (by omega) (by decide) (by decide)

theorem legOk_evalCorruptedTailKC {Ka La : Nat} {Γ : List PT}
    {drKey : Expr pqxdhOps Γ drKeyTy}
    {rk1 ck1_0 : Expr pqxdhOps Γ (_root_.SignalPqxdh.LegacyCosted.B 32)}
    {ad : Expr pqxdhOps Γ (_root_.SignalPqxdh.LegacyCosted.B 8318)}
    {pqMsg aeadCt : Expr pqxdhOps Γ (_root_.SignalPqxdh.LegacyCosted.B authMaxWireLen)}
    (hargs : ExprOk Ka La (.pair drKey (.pair rk1 (.pair ck1_0 (.pair ad (.pair pqMsg aeadCt)))))) :
    LegOk (Ka + 200) (La + 8500) 0 5 (evalCorruptedTailKC drKey rk1 ck1_0 ad pqMsg aeadCt) := by
  unfold evalCorruptedTailKC
  exact (LegOk.letV hargs (by lok_rfl : LegOk 195 8490 0 5 _)).le
    (by omega) (by omega) (by decide) (by decide)

theorem legOk_finishRecvG3_7TailKC {Ka La : Nat} {Γ : List PT}
    {drKey : Expr pqxdhOps Γ drKeyTy}
    {rk1 mkSeed ck1_1 : Expr pqxdhOps Γ (_root_.SignalPqxdh.LegacyCosted.B 32)}
    {ad : Expr pqxdhOps Γ (_root_.SignalPqxdh.LegacyCosted.B 8318)}
    {pqMsg aeadCt : Expr pqxdhOps Γ (_root_.SignalPqxdh.LegacyCosted.B authMaxWireLen)}
    {roC : Expr pqxdhOps Γ roCacheLegTy} {rootC : Expr pqxdhOps Γ rootRoCacheLegTy}
    {irc : Expr pqxdhOps Γ idealRootCacheTy} {mkc : Expr pqxdhOps Γ m5MkSaltCacheTy}
    (hargs : ExprOk Ka La (.pair drKey (.pair rk1 (.pair mkSeed (.pair ck1_1 (.pair ad (.pair pqMsg
      (.pair aeadCt (.pair roC (.pair rootC (.pair irc mkc))))))))))) :
    LegOk (Ka + 250) (La + 7500) 0 3
      (finishRecvG3_7TailKC drKey rk1 mkSeed ck1_1 ad pqMsg aeadCt roC rootC irc mkc) := by
  unfold finishRecvG3_7TailKC
  exact (LegOk.letV hargs (by lok_rfl : LegOk 245 7490 0 3 _)).le
    (by omega) (by omega) (by decide) (by decide)

theorem legOk_evalRecvScheduleG3_7KC (K_on K_ro : Nat) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (p : Var Γ₂ preparedM5RecvTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    LegOk 2300 54000 7 13 (evalRecvScheduleG3_7KC (Δ := Δ) K_on K_ro mst p) := by
  unfold evalRecvScheduleG3_7KC
  exact (LegOk.letV (by eok_rfl : ExprOk 30 300 _) <|
    LegOk.caseOpt (by eok_rfl : ExprOk 30 300 _)
      (LegOk.bind (by lok_rfl : LegOk 200 4000 3 0 _) <|
       LegOk.bind (by lok_rfl : LegOk 200 4000 2 0 _) <|
       LegOk.bind (LegOk.query _ (by eok_rfl : ExprOk 20 200 _)) <|
       LegOk.bind (LegOk.query _ (by eok_rfl : ExprOk 20 200 _)) <|
       legOk_finishRecvG3_7TailKC (by eok_rfl : ExprOk 180 2500 _))
      (LegOk.ite (by eok_rfl : ExprOk 30 300 _)
        (legOk_finishRecvG3_7TailKC (by eok_rfl : ExprOk 200 3000 _))
        (LegOk.bind (legOk_evalIdealRootCacheKC K_on (by eok_rfl : ExprOk 60 800 _)) <|
         LegOk.bind (LegOk.query _ (by eok_rfl : ExprOk 20 200 _)) <|
         LegOk.bind (LegOk.query _ (by eok_rfl : ExprOk 20 200 _)) <|
         legOk_finishRecvG3_7TailKC (by eok_rfl : ExprOk 200 3000 _)))).le

theorem legOk_finalizeAuthM5ClosedKC (checkAuth : Bool) (S : Setup) (K_on : Nat) :
    LegOk 1500 29000 3 10 (finalizeAuthM5ClosedKC checkAuth S K_on) := by
  unfold finalizeAuthM5ClosedKC finalizeAuthM5HybKC finalizeAuthM5BodyKC
  exact (LegOk.bind (by lok_rfl : LegOk 20 200 0 0 _) <|
    LegOk.bind (by lok_rfl : LegOk 20 200 0 0 _) <|
    LegOk.bind (by lok_rfl : LegOk 30 300 0 0 _) <|
    LegOk.bind (by lok_rfl : LegOk 30 300 0 0 _) <|
    LegOk.bind (by lok_rfl : LegOk 400 10000 0 10 _) <|
    LegOk.ite (by eok_rfl : ExprOk 500 12000 _) (LegOk.samplePrim .bool)
      (LegOk.ifBool checkAuth (K := 250) (L := 5000) (S := 2) (Q := 0)
        (by lok_rfl) (by lok_rfl))).le

end SharedM5LegOk

end LegacyTransfer

end Computational.Proofs.WordRAM.Compile.PqMFAuthM5Base

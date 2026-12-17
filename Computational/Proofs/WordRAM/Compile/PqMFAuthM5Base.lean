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

/-!
# Shared Compile-Stats & Static-Filter Combinators for Audit-M5 Reductions (`PqMFAuthM5Base`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqMFAuthM5Base

open OracleSpec
open CodeSize (compNodes)
open CompCompileOn (QueriesIn)
open CompOpsBLemmas (compOpsB_bind compOpsB_rename)
open CompileSim2On (RedQueriesIn2)
open CompileSimOn (RedQueriesIn)
open Computational.Proofs.SignalPqxdh.AtomicLift (AtomicIface TagLift compRename embedTy mapComp
  mapSamp mapSampH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (authQueryAtomicTy
  authRespAtomicTy dispatchAuthQ roBothAvlTy roRootShadowStepC roShadowStepC syncRoBothC
  syncRoHeadB192C syncRoHeadPair32C)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (authM5AtomicTy
  authM5ShadowStTy liftM5Comp1 liftM5PrimChal1 roM5ShadowArmC roRootM5ShadowArmC
  syncM5ShadowRespC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shadowArmC
  shadowBindC shadowFstC shadowInitC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlInsertAtPathC
  avlSearchB192C avlSearchPair32C)
open Form1.Pqxdh.Desc (compQueries compSamps)
open PqMFNodesKeyInd (compNB compNB_bind compNB_mono compNB_rename exprNB)
open PqMFTightAuth (authPhaseB authPhaseB_bind authPhaseB_mono authPhaseB_rename exprLenB
  of_authPhaseB of_exprLenB pqAuthTightCompLen)
open PqQueriesInLift (qin_compRename qin_mapComp)
open SitesBudgetV (compOpsB exprOpsB)
open _root_.ReductionDsl (Comp CostedReduction Expr GameCodec Iface Ops PB Sig
  TwoStageCostedReduction Ty Var pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh.LegacyCosted (ChallengerOracle pqChalIface pqPrimIface pqSamplers pqSig
  pqxdhOps)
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

end Computational.Proofs.WordRAM.Compile.PqMFAuthM5Base

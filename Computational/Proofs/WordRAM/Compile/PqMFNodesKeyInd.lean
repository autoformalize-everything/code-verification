/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CodeSize  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.AtomicLift  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH  -- proof-setup: allow-public-import

/-!
# Generic Boolean AST Node-Count Combinators (`PqMFNodesKeyInd`)

Untrusted, proofs only. Boolean node-count checkers `exprNB` / `compNB` (`Nat.ble`),
renaming-invariance (`compNodes_rename`), and structural combinators.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqMFNodesKeyInd

open _root_.ReductionDsl (Sig Ty Ops Expr Comp Iface Var)
open Computational.Proofs.WordRAM.Compile.CodeSize (exprNodes compNodes)
open Computational.Proofs.SignalPqxdh.AtomicLift (exprRename compRename)

section Generic

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

@[expose] def exprNB (K : Nat) {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) : Bool :=
  Nat.ble (exprNodes e) K

@[expose] def compNB (K : Nat) {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) : Bool :=
  Nat.ble (compNodes c) K

theorem compNodes_le_of_nb {K : Nat} {Γ t} {c : Comp O I Γ t} (h : compNB K c = true) :
    compNodes c ≤ K := Nat.le_of_ble_eq_true h

theorem compNB_mono {K K' : Nat} (h : K ≤ K') {Γ t} {c : Comp O I Γ t} (hc : compNB K c = true) :
    compNB K' c = true := Nat.ble_eq_true_of_le (le_trans (Nat.le_of_ble_eq_true hc) h)

theorem exprNodes_rename {Γ t} (e : Expr O Γ t) :
    ∀ {Δ : List (Ty S)} (ξ : ∀ {a}, Var Γ a → Var Δ a), exprNodes (exprRename ξ e) = exprNodes e := by
  induction e <;> intro Δ ξ <;> simp [exprRename, exprNodes, *]

theorem compNodes_rename {Γ t} (c : Comp O I Γ t) :
    ∀ {Δ : List (Ty S)} (ξ : ∀ {a}, Var Γ a → Var Δ a), compNodes (compRename ξ c) = compNodes c := by
  induction c <;> intro Δ ξ <;> simp [compRename, compNodes, exprNodes_rename, *]

theorem compNB_rename (K : Nat) {Γ t} (c : Comp O I Γ t) {Δ : List (Ty S)}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) : compNB K (compRename ξ c) = compNB K c := by
  simp [compNB, compNodes_rename]

theorem compNB_bind {K1 K2 : Nat} {Γ a t} {c : Comp O I Γ a} {k : Comp O I (a :: Γ) t}
    (hc : compNB K1 c = true) (hk : compNB K2 k = true) : compNB (K1 + K2 + 1) (.bind c k) = true := by
  have := Nat.le_of_ble_eq_true hc; have := Nat.le_of_ble_eq_true hk
  exact Nat.ble_eq_true_of_le (by simp only [compNodes]; omega)

theorem compNB_caseOpt {K0 K1 K2 : Nat} {Γ a t} {e : Expr O Γ (.opt a)} {n : Comp O I Γ t}
    {s : Comp O I (a :: Γ) t} (he : exprNB K0 e = true) (hn : compNB K1 n = true)
    (hs : compNB K2 s = true) : compNB (K0 + K1 + K2 + 1) (.caseOpt e n s) = true := by
  have := Nat.le_of_ble_eq_true he; have := Nat.le_of_ble_eq_true hn; have := Nat.le_of_ble_eq_true hs
  exact Nat.ble_eq_true_of_le (by simp only [compNodes]; omega)

theorem compNB_ret {K : Nat} {Γ t} {e : Expr O Γ t} (he : exprNB K e = true) :
    compNB (K + 1) (.ret (I := I) e) = true :=
  Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true he; simp only [compNodes]; omega)

theorem compNB_query {K : Nat} {Γ} {g : I.Tag} {e : Expr O Γ (I.dom g)} (he : exprNB K e = true) :
    compNB (K + 1) (.query g e) = true :=
  Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true he; simp only [compNodes]; omega)

theorem compNB_sample {K : Nat} {Γ} {s : I.smp.Samp} {e : Expr O Γ (I.smp.sDom s)}
    (he : exprNB K e = true) : compNB (K + 1) (.sample (I := I) s e) = true :=
  Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true he; simp only [compNodes]; omega)

theorem compNB_iteG {K0 K1 K2 : Nat} {Γ t} {b : Expr O Γ .bool} {c d : Comp O I Γ t}
    (hb : exprNB K0 b = true) (hc : compNB K1 c = true) (hd : compNB K2 d = true) :
    compNB (K0 + K1 + K2 + 1) (.ite b c d) = true := by
  have := Nat.le_of_ble_eq_true hb; have := Nat.le_of_ble_eq_true hc; have := Nat.le_of_ble_eq_true hd
  exact Nat.ble_eq_true_of_le (by simp only [compNodes]; omega)

theorem compNB_caseSum {K0 K1 K2 : Nat} {Γ a b t} {e : Expr O Γ (.sum a b)}
    {l : Comp O I (a :: Γ) t} {r : Comp O I (b :: Γ) t}
    (he : exprNB K0 e = true) (hl : compNB K1 l = true) (hr : compNB K2 r = true) :
    compNB (K0 + K1 + K2 + 1) (.caseSum e l r) = true := by
  have := Nat.le_of_ble_eq_true he; have := Nat.le_of_ble_eq_true hl; have := Nat.le_of_ble_eq_true hr
  exact Nat.ble_eq_true_of_le (by simp only [compNodes]; omega)

end Generic

section LegacyMapNodes

open _root_.ReductionDsl (pqAtomicSig pqAtomicOps)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqSamplers)
open Computational.Proofs.SignalPqxdh.AtomicLift (AtomicIface TagLift aop embedTy mapAuthPrimQuery
  mapComp mapExpr mapOpExpr mapSamp mapSampH tlAuthEufCma tlAuthGapDh tlAuthPrim tlAuthSigDdh
  tlPrfHmac tlPrfMk)

theorem exprNodes_mapExpr {Γ : List (Ty pqSig)} {t : Ty pqSig} (e : Expr pqxdhOps Γ t) :
    exprNodes (mapExpr e) = exprNodes e := by
  induction e with
  | op o a ih =>
    rcases o with o | o <;> cases o <;> exact congrArg (1 + ·) ih
  | _ => simp [mapExpr, exprNodes, *]

theorem compNodes_mapSamp_le {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    {Γ : List (Ty pqAtomicSig)} (s : _root_.SignalPqxdh.LegacyCosted.PSamp) :
    compNodes (mapSamp A (Γ := Γ) s) ≤ 20 := by
  cases s <;> simp [mapSamp, aop, compNodes, exprNodes, Expr.v0, Expr.v1, Expr.v2]

theorem compNodes_mapSampH_le {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    (A : AtomicIface T) (hsmp : I.smp = pqSamplers) {Γ : List (Ty pqAtomicSig)} (s : I.smp.Samp) :
    compNodes (mapSampH A hsmp (Γ := Γ) s) ≤ 20 := by
  revert hsmp s; rcases I with ⟨_, _, _, _, _, _, _, _, smp⟩; intro hsmp
  dsimp only at hsmp ⊢; cases hsmp; intro s
  exact compNodes_mapSamp_le A s

/-- Upper bound on `compNodes (mapComp tl c)` evaluated directly on the legacy AST `c`. -/
@[expose] def legMapNodes {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} :
    {Γ : List (Ty pqSig)} → {t : Ty pqSig} → Comp pqxdhOps I Γ t → Nat
  | _, _, .ret e | _, _, .query _ e => 1 + exprNodes e
  | _, _, .sample _ _ => 20
  | _, _, .bind c k => 1 + legMapNodes c + legMapNodes k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      1 + exprNodes b + legMapNodes c + legMapNodes d
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b =>
      1 + exprNodes e + legMapNodes b
  | _, _, .consumeFirstM _ l p mk => 1 + exprNodes l + legMapNodes p + exprNodes mk
  | _, _, .foldM _ l z f => 1 + exprNodes l + exprNodes z + legMapNodes f

@[expose] def legMapNB {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} (K : Nat)
    {Γ : List (Ty pqSig)} {t : Ty pqSig} (c : Comp pqxdhOps I Γ t) : Bool :=
  Nat.ble (legMapNodes c) K

theorem legMapNodes_le_of_nb {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {K : Nat}
    {Γ : List (Ty pqSig)} {t : Ty pqSig} {c : Comp pqxdhOps I Γ t} (h : legMapNB K c = true) :
    legMapNodes c ≤ K := Nat.le_of_ble_eq_true h

theorem legMapNB_mono {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {K K' : Nat} (h : K ≤ K')
    {Γ : List (Ty pqSig)} {t : Ty pqSig} {c : Comp pqxdhOps I Γ t} (hc : legMapNB K c = true) :
    legMapNB K' c = true := Nat.ble_eq_true_of_le (le_trans (Nat.le_of_ble_eq_true hc) h)

theorem compNodes_mapComp_le {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {A : AtomicIface T}
    (tl : TagLift I A)
    (hq : ∀ {Γ' : List (Ty pqAtomicSig)} (g : I.Tag) (e : Expr pqAtomicOps Γ' (embedTy (I.dom g))),
      compNodes (tl.mapQuery g e) ≤ 1 + exprNodes e) :
    ∀ {Γ : List (Ty pqSig)} {t : Ty pqSig} (c : Comp pqxdhOps I Γ t),
      compNodes (mapComp tl c) ≤ legMapNodes c
  | _, _, .ret e => by simp only [mapComp, compNodes, legMapNodes, exprNodes_mapExpr]; omega
  | _, _, .sample s _ => compNodes_mapSampH_le A tl.hsmp s
  | _, _, .query g e => by
      have := hq g (mapExpr e); rw [exprNodes_mapExpr] at this; exact this
  | _, _, .bind c k => by
      have := compNodes_mapComp_le tl hq c; have := compNodes_mapComp_le tl hq k
      simp only [mapComp, compNodes, legMapNodes]; omega
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      have := compNodes_mapComp_le tl hq c; have := compNodes_mapComp_le tl hq d
      simp only [mapComp, compNodes, legMapNodes, exprNodes_mapExpr]; omega
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      have := compNodes_mapComp_le tl hq b
      simp only [mapComp, compNodes, legMapNodes, exprNodes_mapExpr]; omega
  | _, _, .consumeFirstM _ l p mk => by
      have := compNodes_mapComp_le tl hq p
      simp only [mapComp, compNodes, legMapNodes, exprNodes_mapExpr]; omega
  | _, _, .foldM _ l z f => by
      have := compNodes_mapComp_le tl hq f
      simp only [mapComp, compNodes, legMapNodes, exprNodes_mapExpr]; omega

theorem compNodes_mapAuthPrimQuery {ι : Type} {T : OracleSpec ι} {A : AtomicIface T}
    {Γ : List (Ty pqAtomicSig)}
    (inj : ∀ (t : _root_.SignalPqxdh.Costed.AuthPTag),
      Expr pqAtomicOps Γ t.dom → Comp pqAtomicOps A.toIface Γ t.cod)
    (hinj : ∀ t e, compNodes (inj t e) = 1 + exprNodes e)
    (g : _root_.SignalPqxdh.LegacyCosted.PTag) (e : Expr pqAtomicOps Γ (embedTy g.dom)) :
    compNodes (mapAuthPrimQuery inj g e) = 1 + exprNodes e := by
  cases g <;> simp only [mapAuthPrimQuery, hinj]

theorem compNB_mapComp_tlAuthPrim {K : Nat} {Γ : List (Ty pqSig)} {t : Ty pqSig}
    {c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t}
    (h : legMapNB K c = true) : compNB K (mapComp tlAuthPrim c) = true :=
  Nat.ble_eq_true_of_le (le_trans (compNodes_mapComp_le tlAuthPrim
    (fun g e => le_of_eq (compNodes_mapAuthPrimQuery _ (fun _ _ => rfl) g e)) c) (Nat.le_of_ble_eq_true h))

theorem compNB_mapComp_tlPrfMk {K : Nat} {Γ : List (Ty pqSig)} {t : Ty pqSig}
    {c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Γ t}
    (h : legMapNB K c = true) : compNB K (mapComp tlPrfMk c) = true :=
  Nat.ble_eq_true_of_le (le_trans (compNodes_mapComp_le tlPrfMk
    (fun g e => by
      rcases g with g | _
      · dsimp only [tlPrfMk]; exact le_of_eq (compNodes_mapAuthPrimQuery _ (fun _ _ => rfl) g e)
      · exact le_rfl) c)
    (Nat.le_of_ble_eq_true h))

theorem compNB_mapComp_tlPrfHmac {K : Nat} {Γ : List (Ty pqSig)} {t : Ty pqSig}
    {c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface Γ t}
    (h : legMapNB K c = true) : compNB K (mapComp tlPrfHmac c) = true :=
  Nat.ble_eq_true_of_le (le_trans (compNodes_mapComp_le tlPrfHmac
    (fun g e => by
      rcases g with g | _
      · dsimp only [tlPrfHmac]; exact le_of_eq (compNodes_mapAuthPrimQuery _ (fun _ _ => rfl) g e)
      · exact le_rfl) c)
    (Nat.le_of_ble_eq_true h))

theorem compNB_mapComp_tlAuthSigDdh {K : Nat} {Γ : List (Ty pqSig)} {t : Ty pqSig}
    {c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface Γ t}
    (h : legMapNB K c = true) : compNB K (mapComp tlAuthSigDdh c) = true :=
  Nat.ble_eq_true_of_le (le_trans (compNodes_mapComp_le tlAuthSigDdh
    (fun g e => by
      rcases g with g | (m | ⟨⟩)
      · dsimp only [tlAuthSigDdh]; exact le_of_eq (compNodes_mapAuthPrimQuery _ (fun _ _ => rfl) g e)
      · exact le_rfl
      · exact le_rfl) c)
    (Nat.le_of_ble_eq_true h))

theorem compNB_mapComp_tlAuthEufCma {K : Nat} {Γ : List (Ty pqSig)} {t : Ty pqSig}
    {c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqxdhEufCmaIface Γ t}
    (h : legMapNB K c = true) : compNB K (mapComp tlAuthEufCma c) = true :=
  Nat.ble_eq_true_of_le (le_trans (compNodes_mapComp_le tlAuthEufCma
    (fun g e => by
      rcases g with g | _
      · dsimp only [tlAuthEufCma]; exact le_of_eq (compNodes_mapAuthPrimQuery _ (fun _ _ => rfl) g e)
      · exact le_rfl) c)
    (Nat.le_of_ble_eq_true h))

theorem compNB_mapComp_tlAuthGapDh {K : Nat} {Γ : List (Ty pqSig)} {t : Ty pqSig}
    {c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface Γ t}
    (h : legMapNB K c = true) : compNB K (mapComp tlAuthGapDh c) = true :=
  Nat.ble_eq_true_of_le (le_trans (compNodes_mapComp_le tlAuthGapDh
    (fun g e => by
      rcases g with g | ⟨⟩
      · dsimp only [tlAuthGapDh]; exact le_of_eq (compNodes_mapAuthPrimQuery _ (fun _ _ => rfl) g e)
      · exact le_rfl) c)
    (Nat.le_of_ble_eq_true h))

theorem legMapNodes_bind {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ : List (Ty pqSig)} {a t : Ty pqSig}
    (c : Comp pqxdhOps I Γ a) (k : Comp pqxdhOps I (a :: Γ) t) :
    legMapNodes (.bind c k) = 1 + legMapNodes c + legMapNodes k := rfl

theorem legMapNB_bind {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {K1 K2 : Nat}
    {Γ : List (Ty pqSig)} {a t : Ty pqSig}
    {c : Comp pqxdhOps I Γ a} {k : Comp pqxdhOps I (a :: Γ) t}
    (hc : legMapNB K1 c = true) (hk : legMapNB K2 k = true) :
    legMapNB (K1 + K2 + 1) (.bind c k) = true := by
  have := Nat.le_of_ble_eq_true hc; have := Nat.le_of_ble_eq_true hk
  exact Nat.ble_eq_true_of_le (by simp only [legMapNodes]; omega)

theorem legMapNB_ite {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {K0 K1 K2 : Nat}
    {Γ : List (Ty pqSig)} {t : Ty pqSig}
    {b : Expr pqxdhOps Γ .bool} {c d : Comp pqxdhOps I Γ t}
    (hb : exprNB K0 b = true) (hc : legMapNB K1 c = true) (hd : legMapNB K2 d = true) :
    legMapNB (K0 + K1 + K2 + 1) (.ite b c d) = true := by
  have := Nat.le_of_ble_eq_true hb; have := Nat.le_of_ble_eq_true hc; have := Nat.le_of_ble_eq_true hd
  exact Nat.ble_eq_true_of_le (by simp only [legMapNodes]; omega)

theorem legMapNB_caseOpt {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {K0 K1 K2 : Nat}
    {Γ : List (Ty pqSig)} {a t : Ty pqSig}
    {e : Expr pqxdhOps Γ (.opt a)} {n : Comp pqxdhOps I Γ t} {s : Comp pqxdhOps I (a :: Γ) t}
    (he : exprNB K0 e = true) (hn : legMapNB K1 n = true) (hs : legMapNB K2 s = true) :
    legMapNB (K0 + K1 + K2 + 1) (.caseOpt e n s) = true := by
  have := Nat.le_of_ble_eq_true he; have := Nat.le_of_ble_eq_true hn; have := Nat.le_of_ble_eq_true hs
  exact Nat.ble_eq_true_of_le (by simp only [legMapNodes]; omega)

theorem legMapNB_caseSum {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {K0 K1 K2 : Nat}
    {Γ : List (Ty pqSig)} {a b t : Ty pqSig}
    {e : Expr pqxdhOps Γ (.sum a b)} {l : Comp pqxdhOps I (a :: Γ) t} {r : Comp pqxdhOps I (b :: Γ) t}
    (he : exprNB K0 e = true) (hl : legMapNB K1 l = true) (hr : legMapNB K2 r = true) :
    legMapNB (K0 + K1 + K2 + 1) (.caseSum e l r) = true := by
  have := Nat.le_of_ble_eq_true he; have := Nat.le_of_ble_eq_true hl; have := Nat.le_of_ble_eq_true hr
  exact Nat.ble_eq_true_of_le (by simp only [legMapNodes]; omega)

theorem legMapNB_ret {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {K : Nat}
    {Γ : List (Ty pqSig)} {t : Ty pqSig} {e : Expr pqxdhOps Γ t} (he : exprNB K e = true) :
    legMapNB (K + 1) (.ret (I := I) e) = true :=
  Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true he; simp only [legMapNodes]; omega)

theorem legMapNodes_liftGdhComp {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface Γ t) :
    legMapNodes (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp c) =
      legMapNodes c := by
  induction c with
  | query g _ => cases g <;> rfl
  | _ => simp [
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp, legMapNodes, *]

end LegacyMapNodes

end Computational.Proofs.WordRAM.Compile.PqMFNodesKeyInd

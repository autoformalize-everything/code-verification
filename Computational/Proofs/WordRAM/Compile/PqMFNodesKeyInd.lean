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

end Generic

end Computational.Proofs.WordRAM.Compile.PqMFNodesKeyInd

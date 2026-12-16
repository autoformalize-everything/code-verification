/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (statement dependencies)
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
-- proof-setup: allow-public-import (transitive re-exports for downstream Form1/Pqxdh importers)
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostShcrH
-- proof-setup: allow-public-import (transitive re-exports for downstream Form1/Pqxdh importers)
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostCpaH
-- proof-setup: allow-public-import (transitive re-exports for downstream Form1/Pqxdh importers)
public import Computational.Proofs.WordRAM.Compile.NatRangeCut
-- proof-setup: allow-public-import (transitive re-exports for downstream Form1/Pqxdh importers)
public import Computational.Proofs.WordRAM.Form1.PqTagCapAuthClosed
-- proof-setup: allow-public-import (statement dependencies)
public import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.LenAIRfl

/-!
# Syntactic `AvoidsDhSecrets` and `compNoDhB` checker for `shcrAH` (`AuthNoDhSecrets`)

Untrusted, proof-side only. Provides `AvoidsDhSecrets`, `EnvAvoidsDh`, `exprNoDhB`, `compNoDhB`,
soundness across `wireEval`/`gsupp`, generic `TagLift` lifting helpers (`legacyCompNoDhB`,
`compNoDhB_mapComp`), and `compNoDhB = true` for `shcrAuth1KeyKindProgH`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets

open OracleSpec
open _root_.ReductionDsl (Sig Ops Ty Var Env Expr Comp Iface pqAtomicSig pqAtomicOps PB)
open _root_.SignalPqxdh (Setup QueryBudget)
open Computational.Proofs.SignalPqxdh.AtomicLift (TagLift AtomicIface embedTy embedCtx mapOpExpr
  mapExpr mapComp exprRename compRename tlAuthPrim)
open Computational.Proofs.WordRAM.Compile.Interface (wireEval gsupp AnsPred)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_pure mem_gsupp_bind gsupp_iterM_fits
  gsupp_foldML_fits gsupp_findML_mem gsupp_mapML_mem gsupp_consumeFirstML_mem)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH
  (shadowArmC shadowBindC shadowBind2C)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK
  (dispatchAuthQ authQueryAtomicTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (shcrAuth1KeyKindProgH shcrKindHandlePreC shcrKindResumeC shcrKindHandlePostC shcrBaseArmC
   liftAuthPrim1)

/-! ## 1. `AvoidsDhSecrets` -/

@[expose] def isPB32ListTy : Ty pqAtomicSig → Bool
  | .list (.base (.pbytes m)) => (m : Nat) == 32
  | _ => false

@[expose] def isDhSecretsTy : Ty pqAtomicSig → Bool
  | .prod a (.prod b (.prod c d)) =>
    isPB32ListTy a && isPB32ListTy b && isPB32ListTy c && isPB32ListTy d
  | _ => false

@[expose] def containsDhSecretsB : Ty pqAtomicSig → Bool
  | .base _ | .unit | .bool | .nat => false
  | .opt t | .list t | .tbl t => containsDhSecretsB t
  | .sum t u => containsDhSecretsB t || containsDhSecretsB u
  | .prod t u => isDhSecretsTy (.prod t u) || containsDhSecretsB t || containsDhSecretsB u

/-- Semantic predicate forbidding any inhabited `dhSecretsT` node inside a value. -/
@[expose] def AvoidsDhSecrets : (t : Ty pqAtomicSig) → t.denote → Prop
  | .base _, _ | .unit, _ | .bool, _ | .nat, _ => True
  | .opt _, Option.none => True
  | .opt t, Option.some x => AvoidsDhSecrets t x
  | .sum t _, Sum.inl a => AvoidsDhSecrets t a
  | .sum _ u, Sum.inr b => AvoidsDhSecrets u b
  | .prod t u, v =>
    (if isDhSecretsTy (.prod t u) then False else True) ∧
      AvoidsDhSecrets t v.1 ∧ AvoidsDhSecrets u v.2
  | .list t, l => ∀ x ∈ l, AvoidsDhSecrets t x
  | .tbl t, f => ∀ i, AvoidsDhSecrets t (f i)

theorem avoidsDhSecrets_of_not_contains :
    ∀ (t : Ty pqAtomicSig), containsDhSecretsB t = false → ∀ v : t.denote, AvoidsDhSecrets t v
  | .base _, _, _ | .unit, _, _ | .bool, _, _ | .nat, _, _ | .opt _, _, Option.none => trivial
  | .opt t, h, Option.some x => avoidsDhSecrets_of_not_contains t h x
  | .sum t _, h, Sum.inl a => by
    simp only [containsDhSecretsB, Bool.or_eq_false_iff] at h
    exact avoidsDhSecrets_of_not_contains t h.1 a
  | .sum _ u, h, Sum.inr b => by
    simp only [containsDhSecretsB, Bool.or_eq_false_iff] at h
    exact avoidsDhSecrets_of_not_contains u h.2 b
  | .prod t u, h, v => by
    simp only [containsDhSecretsB, Bool.or_eq_false_iff] at h
    exact ⟨by simp [h.1.1], avoidsDhSecrets_of_not_contains t h.1.2 v.1,
      avoidsDhSecrets_of_not_contains u h.2 v.2⟩
  | .list t, h, _ => fun x _ => avoidsDhSecrets_of_not_contains t h x
  | .tbl t, h, f => fun i => avoidsDhSecrets_of_not_contains t h (f i)

/-! ## 2. Syntactic `exprNoDhB` / `compNoDhB` checker and `gsupp` soundness -/

@[expose] def EnvAvoidsDh : {Γ : List (Ty pqAtomicSig)} → Env Γ → Prop
  | [], .nil => True
  | t :: _, .cons x ρ => AvoidsDhSecrets t x ∧ EnvAvoidsDh ρ

private theorem envAvoidsDh_get :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (ρ : Env Γ)
      (v : Var Γ t), EnvAvoidsDh ρ → AvoidsDhSecrets t (ρ.get v)
  | _ :: _, _, .cons _ _, .zero, h => h.1
  | _ :: _, _, .cons _ ρ, .succ v, h => envAvoidsDh_get ρ v h.2

theorem envAvoidsDh_of_all :
    ∀ {Γ : List (Ty pqAtomicSig)}, (∀ t ∈ Γ, containsDhSecretsB t = false) → ∀ (ρ : Env Γ),
      EnvAvoidsDh ρ
  | [], _, .nil => trivial
  | t :: _, hΓ, .cons x ρ =>
    ⟨avoidsDhSecrets_of_not_contains t (hΓ t List.mem_cons_self) x,
      envAvoidsDh_of_all (fun u hu => hΓ u (List.mem_cons_of_mem t hu)) ρ⟩

@[expose] def exprNoDhB {Γ : List (Ty pqAtomicSig)} :
    {t : Ty pqAtomicSig} → Expr pqAtomicOps Γ t → Bool
  | _, .var _ | _, .unit | _, .bool _ | _, .nat _ | _, .none | _, .nil => true
  | .prod t u, .pair a b => !isDhSecretsTy (.prod t u) && exprNoDhB a && exprNoDhB b
  | _, .mulK _ a | _, .divK _ a | _, .modK _ a | _, .not a | _, .fst a | _, .snd a
  | _, .inl a | _, .inr a | _, .some a | _, .op _ a | _, .len a | _, .tconst a => exprNoDhB a
  | _, .add a b | _, .sub a b | _, .lt a b | _, .eqN a b | _, .and a b | _, .letE a b
  | _, .cons a b | _, .take a b | _, .appendL _ a b | _, .findB _ a b | _, .anyB _ a b
  | _, .mapB _ a b | _, .tget a b => exprNoDhB a && exprNoDhB b
  | _, .ite a b c | _, .caseOpt a b c | _, .caseSum a b c
  | _, .foldrB _ a b c | _, .tset a b c => exprNoDhB a && exprNoDhB b && exprNoDhB c

@[expose] def compNoDhB {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} :
    {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} → Comp pqAtomicOps I Γ t → Bool
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => exprNoDhB e
  | _, _, .bind c k => compNoDhB c && compNoDhB k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
    exprNoDhB b && compNoDhB c && compNoDhB d
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b =>
    exprNoDhB e && compNoDhB b
  | _, _, .consumeFirstM _ l p mk => exprNoDhB l && compNoDhB p && exprNoDhB mk
  | _, _, .foldM _ l z f => exprNoDhB l && exprNoDhB z && compNoDhB f

private theorem op_cod_noDh (o : _root_.ReductionDsl.AtomicPureOp) :
    containsDhSecretsB (pqAtomicOps.cod o) = false := by
  cases o <;> rfl

private theorem foldr_avoidsDh {α β : Type} (Q : α → Prop) (P : β → Prop)
    (F : α → β → β) (hF : ∀ x b, Q x → P b → P (F x b)) :
    ∀ (xs : List α) (z : β), (∀ x ∈ xs, Q x) → P z → P (xs.foldr F z)
  | [], _, _, hz => hz
  | x :: xs, z, hxs, hz =>
    hF x (xs.foldr F z) (hxs x List.mem_cons_self)
      (foldr_avoidsDh Q P F hF xs z (fun y hy => hxs y (List.mem_cons_of_mem x hy)) hz)

theorem exprNoDhB_sound {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) :
    ∀ (ρ : Env Γ), EnvAvoidsDh ρ → exprNoDhB e = true → AvoidsDhSecrets t (e.eval ρ) := by
  induction e with
  | var v => exact fun ρ hρ _ => envAvoidsDh_get ρ v hρ
  | unit | bool _ | nat _ | none | add _ _ | sub _ _ | mulK _ _ | divK _ _ | modK _ _
  | lt _ _ | eqN _ _ | not _ | and _ _ | len _ | anyB _ _ _ => exact fun _ _ _ => trivial
  | nil => exact fun _ _ _ _ hx => nomatch hx
  | ite c a b _ iha ihb =>
    intro ρ hρ h
    simp only [exprNoDhB, Bool.and_eq_true] at h
    simp only [Expr.eval]; split
    · exact iha ρ hρ h.1.2
    · exact ihb ρ hρ h.2
  | pair a b iha ihb =>
    intro ρ hρ h
    simp only [exprNoDhB, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨by simp [h.1.1], iha ρ hρ h.1.2, ihb ρ hρ h.2⟩
  | fst _ iha => exact fun ρ hρ h => (iha ρ hρ h).2.1
  | snd _ iha => exact fun ρ hρ h => (iha ρ hρ h).2.2
  | inl _ iha | inr _ iha | some _ iha => exact fun ρ hρ h => iha ρ hρ h
  | caseOpt e n s ihe ihn ihs =>
    intro ρ hρ h
    simp only [exprNoDhB, Bool.and_eq_true] at h
    have he := ihe ρ hρ h.1.1
    simp only [Expr.eval]; split
    · exact ihn ρ hρ h.1.2
    · next x hx => rw [hx] at he; exact ihs (.cons x ρ) ⟨he, hρ⟩ h.2
  | caseSum e l r ihe ihl ihr =>
    intro ρ hρ h
    simp only [exprNoDhB, Bool.and_eq_true] at h
    have he := ihe ρ hρ h.1.1
    simp only [Expr.eval]; split
    · next x hx => rw [hx] at he; exact ihl (.cons x ρ) ⟨he, hρ⟩ h.1.2
    · next x hx => rw [hx] at he; exact ihr (.cons x ρ) ⟨he, hρ⟩ h.2
  | letE e b ihe ihb =>
    intro ρ hρ h
    simp only [exprNoDhB, Bool.and_eq_true] at h
    exact ihb (.cons (e.eval ρ) ρ) ⟨ihe ρ hρ h.1, hρ⟩ h.2
  | op o _ _ => exact fun _ _ _ => avoidsDhSecrets_of_not_contains _ (op_cod_noDh o) _
  | cons x l ihx ihl =>
    intro ρ hρ h y hy
    simp only [exprNoDhB, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ihx ρ hρ h.1
    · exact ihl ρ hρ h.2 y hy
  | take n l _ ihl =>
    intro ρ hρ h y hy
    simp only [exprNoDhB, Bool.and_eq_true] at h
    exact ihl ρ hρ h.2 y (List.mem_of_mem_take hy)
  | appendL _ a b iha ihb =>
    intro ρ hρ h y hy
    simp only [exprNoDhB, Bool.and_eq_true] at h
    rcases List.mem_append.1 (List.mem_of_mem_take hy) with hy | hy
    · exact iha ρ hρ h.1 y hy
    · exact ihb ρ hρ h.2 y hy
  | findB K l p ihl _ =>
    intro ρ hρ h
    simp only [exprNoDhB, Bool.and_eq_true] at h
    have hl := ihl ρ hρ h.1
    simp only [Expr.eval]
    rcases hf : ((l.eval ρ).take K).find? (fun x => p.eval (.cons x ρ)) with _ | v
    · trivial
    · exact hl v (List.mem_of_mem_take (List.mem_of_find?_eq_some hf))
  | mapB K l f ihl ihf =>
    intro ρ hρ h y hy
    simp only [exprNoDhB, Bool.and_eq_true] at h
    have hl := ihl ρ hρ h.1
    simp only [Expr.eval, List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ihf (.cons x ρ) ⟨hl x (List.mem_of_mem_take hx), hρ⟩ h.2
  | foldrB K l z f ihl ihz ihf =>
    intro ρ hρ h
    simp only [exprNoDhB, Bool.and_eq_true] at h
    exact foldr_avoidsDh (fun x => AvoidsDhSecrets _ x) (fun acc => AvoidsDhSecrets _ acc)
      (fun x acc => f.eval (.cons x (.cons acc ρ)))
      (fun x acc hx hacc => ihf (.cons x (.cons acc ρ)) ⟨hx, hacc, hρ⟩ h.2)
      ((l.eval ρ).take K) (z.eval ρ)
      (fun x hx => ihl ρ hρ h.1.1 x (List.mem_of_mem_take hx)) (ihz ρ hρ h.1.2)
  | tconst _ iha => exact fun ρ hρ h _ => iha ρ hρ h
  | tget m i ihm _ =>
    intro ρ hρ h
    simp only [exprNoDhB, Bool.and_eq_true] at h
    exact ihm ρ hρ h.1 (i.eval ρ)
  | tset m i a ihm _ iha =>
    intro ρ hρ h j
    simp only [exprNoDhB, Bool.and_eq_true] at h
    simp only [Expr.eval]; split
    · exact iha ρ hρ h.2
    · exact ihm ρ hρ h.1.1 j

theorem compNoDhB_sound {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (hSmp : ∀ s, containsDhSecretsB (I.smp.sTy s) = false)
    (hCod : ∀ g, containsDhSecretsB (I.cod g) = false)
    (A : AnsPred I) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I Γ t) :
    ∀ (ρ : Env Γ), EnvAvoidsDh ρ → compNoDhB c = true →
      ∀ y ∈ gsupp I A (wireEval c ρ), AvoidsDhSecrets t y := by
  induction c with
  | ret e =>
    intro ρ hρ h y hy
    simp only [wireEval] at hy; cases mem_gsupp_pure hy
    exact exprNoDhB_sound e ρ hρ h
  | bind c k ihc ihk =>
    intro ρ hρ h y hy
    simp only [compNoDhB, Bool.and_eq_true] at h
    simp only [wireEval] at hy
    obtain ⟨x, hx, hy⟩ := mem_gsupp_bind hy
    exact ihk (.cons x ρ) ⟨ihc ρ hρ h.1 x hx, hρ⟩ h.2 y hy
  | ite b c d ihc ihd =>
    intro ρ hρ h y hy
    simp only [compNoDhB, Bool.and_eq_true] at h
    simp only [wireEval] at hy; split at hy
    · exact ihc ρ hρ h.1.2 y hy
    · exact ihd ρ hρ h.2 y hy
  | caseOpt e n s ihn ihs =>
    intro ρ hρ h y hy
    simp only [compNoDhB, Bool.and_eq_true] at h
    have he := exprNoDhB_sound e ρ hρ h.1.1
    simp only [wireEval] at hy; split at hy
    · exact ihn ρ hρ h.1.2 y hy
    · next x hx => rw [hx] at he; exact ihs (.cons x ρ) ⟨he, hρ⟩ h.2 y hy
  | caseSum e l r ihl ihr =>
    intro ρ hρ h y hy
    simp only [compNoDhB, Bool.and_eq_true] at h
    have he := exprNoDhB_sound e ρ hρ h.1.1
    simp only [wireEval] at hy; split at hy
    · next x hx => rw [hx] at he; exact ihl (.cons x ρ) ⟨he, hρ⟩ h.1.2 y hy
    · next x hx => rw [hx] at he; exact ihr (.cons x ρ) ⟨he, hρ⟩ h.2 y hy
  | sample s _ => exact fun _ _ _ y _ => avoidsDhSecrets_of_not_contains _ (hSmp s) y
  | query g _ => exact fun _ _ _ y _ => avoidsDhSecrets_of_not_contains _ (hCod g) y
  | iter n e body ihb =>
    intro ρ hρ h y hy
    simp only [compNoDhB, Bool.and_eq_true] at h
    simp only [wireEval] at hy
    exact gsupp_iterM_fits A (fun _ a => AvoidsDhSecrets _ a) 0
      (fun a => wireEval body (.cons a ρ))
      (fun _ a ha z hz => ihb (.cons a ρ) ⟨ha, hρ⟩ h.2 z hz)
      n 0 (e.eval ρ) (exprNoDhB_sound e ρ hρ h.1) y hy
  | findM K l _ _ =>
    intro ρ hρ h y hy
    simp only [compNoDhB, Bool.and_eq_true] at h
    simp only [wireEval] at hy
    rcases y with _ | v
    · trivial
    · exact exprNoDhB_sound l ρ hρ h.1 v
        (List.mem_of_mem_take (gsupp_findML_mem A _ _ v hy))
  | anyM _ _ _ _ => exact fun _ _ _ _ _ => trivial
  | mapM K l f ihf =>
    intro ρ hρ h y hy
    simp only [compNoDhB, Bool.and_eq_true] at h
    have hl := exprNoDhB_sound l ρ hρ h.1
    simp only [wireEval] at hy
    obtain ⟨_, hm⟩ := gsupp_mapML_mem A _ _ y hy
    intro z hz
    obtain ⟨x, hx, hz⟩ := hm z hz
    exact ihf (.cons x ρ) ⟨hl x (List.mem_of_mem_take hx), hρ⟩ h.2 z hz
  | consumeFirstM K l _ mk _ =>
    intro ρ hρ h y hy
    simp only [compNoDhB, Bool.and_eq_true] at h
    have hl := exprNoDhB_sound l ρ hρ h.1.1
    simp only [wireEval] at hy
    obtain ⟨_, hm⟩ := gsupp_consumeFirstML_mem A _ _ _ y hy
    refine ⟨trivial, trivial, fun z hz => ?_⟩
    obtain ⟨x, hx, rfl | rfl⟩ := hm z hz
    · exact hl z (List.mem_of_mem_take hx)
    · exact exprNoDhB_sound mk (.cons x ρ) ⟨hl x (List.mem_of_mem_take hx), hρ⟩ h.2
  | foldM K l z f ihf =>
    intro ρ hρ h y hy
    simp only [compNoDhB, Bool.and_eq_true] at h
    have hl := exprNoDhB_sound l ρ hρ h.1.1
    simp only [wireEval] at hy
    exact gsupp_foldML_fits A (fun _ b => AvoidsDhSecrets _ b) (fun x => AvoidsDhSecrets _ x) 0
      (fun x acc => wireEval f (.cons x (.cons acc ρ)))
      (fun _ x b hx hb b' hb' => ihf (.cons x (.cons b ρ)) ⟨hx, hb, hρ⟩ h.2 b' hb')
      ((l.eval ρ).take K) 0 (z.eval ρ)
      (fun x hx => hl x (List.mem_of_mem_take hx)) (exprNoDhB_sound z ρ hρ h.1.2) y hy

/-! ## 3. Shared `legacyCompNoDhB`, `TagLift`, and structural `compNoDhB` combinators -/

theorem exprNoDhB_rename {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) :
    ∀ {Δ : List (Ty pqAtomicSig)} (ξ : ∀ {a}, Var Γ a → Var Δ a),
      exprNoDhB (exprRename ξ e) = exprNoDhB e := by
  induction e <;> intro Δ ξ <;> simp [exprRename, exprNoDhB, *]

theorem compNoDhB_rename {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t) :
    ∀ {Δ : List (Ty pqAtomicSig)} (ξ : ∀ {a}, Var Γ a → Var Δ a),
      compNoDhB (compRename ξ c) = compNoDhB c := by
  induction c <;> intro Δ ξ <;> simp [compRename, compNoDhB, exprNoDhB_rename, *]

@[expose] def isB32ListTy : Ty _root_.SignalPqxdh.LegacyCosted.pqSig → Bool
  | .list (.base (.bytes m)) => (m : Nat) == 32
  | _ => false

@[expose] def legacyIsDhSecretsTy : Ty _root_.SignalPqxdh.LegacyCosted.pqSig → Bool
  | .prod a (.prod b (.prod c d)) =>
    isB32ListTy a && isB32ListTy b && isB32ListTy c && isB32ListTy d
  | _ => false

@[expose] def legacyExprNoDhB {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} :
    {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig} →
      Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ t → Bool
  | _, .var _ | _, .unit | _, .bool _ | _, .nat _ | _, .none | _, .nil => true
  | .prod t u, .pair a b =>
    !legacyIsDhSecretsTy (.prod t u) && legacyExprNoDhB a && legacyExprNoDhB b
  | _, .mulK _ a | _, .divK _ a | _, .modK _ a | _, .not a | _, .fst a | _, .snd a
  | _, .inl a | _, .inr a | _, .some a | _, .op _ a | _, .len a | _, .tconst a =>
    legacyExprNoDhB a
  | _, .add a b | _, .sub a b | _, .lt a b | _, .eqN a b | _, .and a b | _, .letE a b
  | _, .cons a b | _, .take a b | _, .appendL _ a b | _, .findB _ a b | _, .anyB _ a b
  | _, .mapB _ a b | _, .tget a b => legacyExprNoDhB a && legacyExprNoDhB b
  | _, .ite a b c | _, .caseOpt a b c | _, .caseSum a b c
  | _, .foldrB _ a b c | _, .tset a b c =>
    legacyExprNoDhB a && legacyExprNoDhB b && legacyExprNoDhB c

@[expose] def legacyCompNoDhB {ι : Type} {T : OracleSpec ι}
    {I : Iface _root_.SignalPqxdh.LegacyCosted.pqSig T} :
    {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} →
    {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig} →
      Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps I Γ t → Bool
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => legacyExprNoDhB e
  | _, _, .bind c k => legacyCompNoDhB c && legacyCompNoDhB k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
    legacyExprNoDhB b && legacyCompNoDhB c && legacyCompNoDhB d
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b =>
    legacyExprNoDhB e && legacyCompNoDhB b
  | _, _, .consumeFirstM _ l p mk =>
    legacyExprNoDhB l && legacyCompNoDhB p && legacyExprNoDhB mk
  | _, _, .foldM _ l z f => legacyExprNoDhB l && legacyExprNoDhB z && legacyCompNoDhB f

private theorem isPB32ListTy_embedTy :
    ∀ t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig, isPB32ListTy (embedTy t) = isB32ListTy t
  | .list (.base (.bytes _)) | .list (.base .u32) | .list .unit | .list .bool | .list .nat
  | .list (.opt _) | .list (.prod _ _) | .list (.sum _ _) | .list (.list _) | .list (.tbl _)
  | .base (.bytes _) | .base .u32 | .unit | .bool | .nat | .opt _ | .prod _ _
  | .sum _ _ | .tbl _ => rfl

private theorem isDhSecretsTy_embedTy_prod (t u : Ty _root_.SignalPqxdh.LegacyCosted.pqSig) :
    isDhSecretsTy (.prod (embedTy t) (embedTy u)) = legacyIsDhSecretsTy (.prod t u) := by
  rcases u with b | _ | _ | _ | _ | ⟨u1, u2⟩ | _ | _ | _
  · cases b <;> rfl
  all_goals try rfl
  rcases u2 with b | _ | _ | _ | _ | ⟨u3, u4⟩ | _ | _ | _
  · cases b <;> rfl
  all_goals try rfl
  simp [isDhSecretsTy, legacyIsDhSecretsTy, isPB32ListTy_embedTy]

private theorem exprNoDhB_mapOpExpr (o : _root_.SignalPqxdh.LegacyCosted.pqxdhOps.Op)
    {Γ : List (Ty pqAtomicSig)}
    (a : Expr pqAtomicOps Γ (embedTy (_root_.SignalPqxdh.LegacyCosted.pqxdhOps.dom o))) :
    exprNoDhB (mapOpExpr o a) = exprNoDhB a := by
  rcases o with o | o <;> cases o <;> rfl

theorem exprNoDhB_mapExpr {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ t) :
    exprNoDhB (mapExpr e) = legacyExprNoDhB e := by
  induction e <;>
    simp [mapExpr, exprNoDhB, legacyExprNoDhB, exprNoDhB_mapOpExpr, isDhSecretsTy_embedTy_prod, *]

theorem compNoDhB_mapComp {ι : Type} {T : OracleSpec ι}
    {I : Iface _root_.SignalPqxdh.LegacyCosted.pqSig T} {I' : AtomicIface T}
    (tl : TagLift I I')
    (hS : ∀ {Γ} (s : I.smp.Samp)
      (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (I.smp.sDom s)),
      compNoDhB (mapComp tl (.sample s e)) = true)
    (hQ : ∀ {Γ} (g : I.Tag) (e : Expr pqAtomicOps Γ (embedTy (I.dom g))),
      exprNoDhB e = true → compNoDhB (tl.mapQuery g e) = true)
    {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps I Γ t)
    (hc : legacyCompNoDhB c = true) :
    compNoDhB (mapComp tl c) = true := by
  induction c with
  | sample s e => exact hS s e
  | query g e => exact hQ g (mapExpr e) ((exprNoDhB_mapExpr e).trans hc)
  | _ => simp_all [mapComp, compNoDhB, legacyCompNoDhB, exprNoDhB_mapExpr]

theorem compNoDhB_bind {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    {c : Comp pqAtomicOps I Γ a} {k : Comp pqAtomicOps I (a :: Γ) b}
    (hc : compNoDhB c = true) (hk : compNoDhB k = true) :
    compNoDhB (.bind c k) = true := by
  simp [compNoDhB, hc, hk]

theorem compNoDhB_caseOpt {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ (.opt a)} {n : Comp pqAtomicOps I Γ b}
    {s : Comp pqAtomicOps I (a :: Γ) b}
    (he : exprNoDhB e = true) (hn : compNoDhB n = true) (hs : compNoDhB s = true) :
    compNoDhB (.caseOpt e n s) = true := by
  simp [compNoDhB, he, hn, hs]

theorem compNoDhB_caseSum {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {a b out : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ (.sum a b)} {l : Comp pqAtomicOps I (a :: Γ) out}
    {r : Comp pqAtomicOps I (b :: Γ) out}
    (he : exprNoDhB e = true) (hl : compNoDhB l = true) (hr : compNoDhB r = true) :
    compNoDhB (.caseSum e l r) = true := by
  simp [compNoDhB, he, hl, hr]

theorem compNoDhB_liftAuthPrim1 {a r : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    {c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
      _root_.SignalPqxdh.LegacyCosted.pqPrimIface [a] r}
    {Γ : List (Ty pqAtomicSig)} {e : Expr pqAtomicOps Γ (embedTy a)}
    (he : exprNoDhB e = true) (hc : legacyCompNoDhB c = true) :
    compNoDhB (liftAuthPrim1 c e) = true :=
  compNoDhB_bind he ((compNoDhB_rename (mapComp tlAuthPrim c) _).trans
    (compNoDhB_mapComp tlAuthPrim (fun s _ => by cases s <;> rfl)
      (fun g _ h => by cases g <;> exact h) c hc))

theorem compNoDhB_shadowArmC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {a σR sh r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {arm : Comp pqAtomicOps I (a :: σR :: Γ) (.prod r σR)}
    (hd1 : isDhSecretsTy (.prod r (.prod σR sh)) = false)
    (hd2 : isDhSecretsTy (.prod σR sh) = false)
    (h : compNoDhB arm = true) :
    compNoDhB (shadowArmC (sh := sh) arm) = true := by
  simp [shadowArmC, compNoDhB, exprNoDhB, compNoDhB_rename, hd1, hd2, h]

theorem compNoDhB_shadowBindC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {a σR sh t r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {pre : Comp pqAtomicOps I (a :: σR :: sh :: Γ) (.prod t sh)}
    {post : Comp pqAtomicOps I (t :: a :: σR :: Γ) (.prod r σR)}
    (hd1 : isDhSecretsTy (.prod r (.prod σR sh)) = false)
    (hd2 : isDhSecretsTy (.prod σR sh) = false)
    (h1 : compNoDhB pre = true) (h2 : compNoDhB post = true) :
    compNoDhB (shadowBindC pre post) = true := by
  simp [shadowBindC, compNoDhB, exprNoDhB, compNoDhB_rename, hd1, hd2, h1, h2]

theorem compNoDhB_shadowBind2C {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {a σR sh t r₁ r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {pre : Comp pqAtomicOps I (a :: σR :: sh :: Γ) (.prod t sh)}
    {post1 : Comp pqAtomicOps I (t :: a :: σR :: Γ) r₁}
    {post2 : Comp pqAtomicOps I (r₁ :: a :: σR :: Γ) (.prod r σR)}
    (hd1 : isDhSecretsTy (.prod r (.prod σR sh)) = false)
    (hd2 : isDhSecretsTy (.prod σR sh) = false)
    (h1 : compNoDhB pre = true) (h2 : compNoDhB post1 = true) (h3 : compNoDhB post2 = true) :
    compNoDhB (shadowBind2C pre post1 post2) = true := by
  simp [shadowBind2C, compNoDhB, exprNoDhB, compNoDhB_rename, hd1, hd2, h1, h2, h3]

theorem compNoDhB_dispatchAuthQ {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}
    {qE : Expr pqAtomicOps Γ authQueryAtomicTy}
    {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12}
    (hq : exprNoDhB qE = true)
    (h1 : compNoDhB a1 = true) (h2 : compNoDhB a2 = true) (h3 : compNoDhB a3 = true)
    (h4 : compNoDhB a4 = true) (h5 : compNoDhB a5 = true) (h6 : compNoDhB a6 = true)
    (h7 : compNoDhB a7 = true) (h8 : compNoDhB a8 = true) (h9 : compNoDhB a9 = true)
    (h10 : compNoDhB a10 = true) (h11 : compNoDhB a11 = true) (h12 : compNoDhB a12 = true) :
    compNoDhB (I := I) (t := out)
      (dispatchAuthQ qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) = true := by
  simp [dispatchAuthQ, compNoDhB, compNoDhB_rename, Expr.v0, exprNoDhB, *]

/-! ## 4. `compNoDhB = true` for `shcrAuth1KeyKindProgH` -/

theorem shcrAH_noDh_resume (S : Setup) (b : QueryBudget) :
    compNoDhB (shcrAuth1KeyKindProgH S b).resume = true := by
  simp only [shcrAuth1KeyKindProgH, shcrKindResumeC]
  exact compNoDhB_bind
    (compNoDhB_liftAuthPrim1 rfl (by as_aux_lemma => kernel_rfl))
    (by as_aux_lemma => kernel_rfl)

theorem shcrAH_noDh_handlePost (S : Setup) (b : QueryBudget) :
    compNoDhB (shcrAuth1KeyKindProgH S b).handlePost = true := by
  simp only [shcrAuth1KeyKindProgH, shcrKindHandlePostC]
  refine compNoDhB_dispatchAuthQ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    try unfold shcrBaseArmC
    first
    | (with_reducible refine compNoDhB_bind (compNoDhB_liftAuthPrim1 ?_ ?_) ?_)
      · rfl
      · as_aux_lemma => kernel_rfl
      · rfl
    | as_aux_lemma => kernel_rfl

theorem shcrAH_noDh_handlePre (S : Setup) (b : QueryBudget) :
    compNoDhB (shcrAuth1KeyKindProgH S b).handlePre = true := by
  simp only [shcrAuth1KeyKindProgH, shcrKindHandlePreC]
  refine compNoDhB_dispatchAuthQ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first
    | (with_reducible refine compNoDhB_bind (compNoDhB_liftAuthPrim1 ?_ ?_) ?_)
      · rfl
      · as_aux_lemma => kernel_rfl
      · refine compNoDhB_caseOpt rfl ?_ rfl
        refine compNoDhB_bind ?_ rfl
        exact compNoDhB_bind (compNoDhB_liftAuthPrim1 rfl (by as_aux_lemma => kernel_rfl))
          (by as_aux_lemma => kernel_rfl)
    | (with_reducible refine compNoDhB_bind ?_ rfl)
      try unfold shcrBaseArmC
      with_reducible refine compNoDhB_bind (compNoDhB_liftAuthPrim1 ?_ ?_) ?_
      · rfl
      · as_aux_lemma => kernel_rfl
      · rfl
    | as_aux_lemma => kernel_rfl

end Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets

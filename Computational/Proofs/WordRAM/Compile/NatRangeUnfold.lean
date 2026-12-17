/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public import Computational.Proofs.WordRAM.Compile.NatRangePq  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.AtomicLift  -- proof-setup: allow-public-import

/-!
# Context-renaming commutation (`NatRangeRename`) & goal-local DSL unfolding (`NatRangeUnfoldLocal`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.NatRangeUnfold

open OracleComp OracleSpec
open _root_.ReductionDsl (Sig Ty Var Ops Expr Comp Iface)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv IfHooks OpHooks Shp aComp aExpr)
open Computational.Proofs.SignalPqxdh.AtomicLift (liftRen exprRename compRename)

variable {S : Sig} {O : Ops S}

private theorem get_liftRen {Γ Δ : List (Ty S)} {u : Ty S} (ξ : ∀ {a}, Var Γ a → Var Δ a)
    (ε : AEnv Γ) (ε' : AEnv Δ) (h : ∀ {a} (v : Var Γ a), ε'.get (ξ v) = ε.get v) (s : Shp u) :
    ∀ {a} (v : Var (u :: Γ) a),
      (AEnv.cons s ε').get (liftRen ξ v) = (AEnv.cons s ε).get v
  | _, .zero => rfl
  | _, .succ v => h v

theorem aExpr_rename (w : Nat) (H : OpHooks O) {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    ∀ {Δ : List (Ty S)} (ξ : ∀ {a}, Var Γ a → Var Δ a) (ε : AEnv Γ) (ε' : AEnv Δ),
      (∀ {a} (v : Var Γ a), ε'.get (ξ v) = ε.get v) →
      aExpr w H ε' (exprRename ξ e) = aExpr w H ε e := by
  induction e with
  | var v => intro _ _ _ _ h; simp only [exprRename, aExpr, h v]
  | unit | bool _ | nat _ | none | nil => intros; rfl
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | tget _ _ iha ihb =>
      intro _ ξ ε ε' h; simp only [exprRename, aExpr, iha ξ ε ε' h, ihb ξ ε ε' h]
  | mulK _ _ iha | divK _ _ iha | modK _ _ iha | not _ iha | fst _ iha | snd _ iha
  | inl _ iha | inr _ iha | some _ iha | op _ _ iha | len _ iha | tconst _ iha =>
      intro _ ξ ε ε' h; simp only [exprRename, aExpr, iha ξ ε ε' h]
  | ite _ _ _ ihc iha ihb | tset _ _ _ ihc iha ihb =>
      intro _ ξ ε ε' h; simp only [exprRename, aExpr, ihc ξ ε ε' h, iha ξ ε ε' h, ihb ξ ε ε' h]
  | caseOpt _ _ _ ihe ihn ihs =>
      intro _ ξ ε ε' h
      simp only [exprRename, aExpr, ihe ξ ε ε' h, ihn ξ ε ε' h,
        ihs (liftRen ξ) _ _ (get_liftRen ξ ε ε' h _)]
  | caseSum _ _ _ ihe ihl ihr =>
      intro _ ξ ε ε' h
      simp only [exprRename, aExpr, ihe ξ ε ε' h, ihl (liftRen ξ) _ _ (get_liftRen ξ ε ε' h _),
        ihr (liftRen ξ) _ _ (get_liftRen ξ ε ε' h _)]
  | letE _ _ ihe ihb | findB _ _ _ ihe ihb | anyB _ _ _ ihe ihb | mapB _ _ _ ihe ihb =>
      intro _ ξ ε ε' h
      simp only [exprRename, aExpr, ihe ξ ε ε' h, ihb (liftRen ξ) _ _ (get_liftRen ξ ε ε' h _)]
  | foldrB _ _ _ _ ihl ihz ihf =>
      intro _ ξ ε ε' h
      simp only [exprRename, aExpr, ihl ξ ε ε' h, ihz ξ ε ε' h,
        ihf (liftRen (liftRen ξ)) _ _ (get_liftRen _ _ _ (get_liftRen ξ ε ε' h _) _)]

theorem aComp_rename (w : Nat) (H : OpHooks O) {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (G : IfHooks I) {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    ∀ {Δ : List (Ty S)} (ξ : ∀ {a}, Var Γ a → Var Δ a) (ε : AEnv Γ) (ε' : AEnv Δ),
      (∀ {a} (v : Var Γ a), ε'.get (ξ v) = ε.get v) →
      aComp w H G ε' (compRename ξ c) = aComp w H G ε c := by
  induction c with
  | ret e | sample _ e | query _ e =>
      intro _ ξ ε ε' h; simp only [compRename, aComp, aExpr_rename w H e ξ ε ε' h]
  | bind _ _ ihc ihk =>
      intro _ ξ ε ε' h
      simp only [compRename, aComp, ihc ξ ε ε' h, ihk (liftRen ξ) _ _ (get_liftRen ξ ε ε' h _)]
  | ite b _ _ ihc ihd =>
      intro _ ξ ε ε' h
      simp only [compRename, aComp, aExpr_rename w H b ξ ε ε' h, ihc ξ ε ε' h, ihd ξ ε ε' h]
  | caseOpt e _ _ ihn ihs =>
      intro _ ξ ε ε' h
      simp only [compRename, aComp, aExpr_rename w H e ξ ε ε' h, ihn ξ ε ε' h,
        ihs (liftRen ξ) _ _ (get_liftRen ξ ε ε' h _)]
  | caseSum e _ _ ihl ihr =>
      intro _ ξ ε ε' h
      simp only [compRename, aComp, aExpr_rename w H e ξ ε ε' h,
        ihl (liftRen ξ) _ _ (get_liftRen ξ ε ε' h _), ihr (liftRen ξ) _ _ (get_liftRen ξ ε ε' h _)]
  | iter _ e _ ihb =>
      intro _ ξ ε ε' h
      simp only [compRename, aComp, aExpr_rename w H e ξ ε ε' h,
        fun s => ihb (liftRen ξ) (.cons s ε) (.cons s ε') (get_liftRen ξ ε ε' h s)]
  | findM _ l _ ihp | anyM _ l _ ihp | mapM _ l _ ihp =>
      intro _ ξ ε ε' h
      simp only [compRename, aComp, aExpr_rename w H l ξ ε ε' h,
        ihp (liftRen ξ) _ _ (get_liftRen ξ ε ε' h _)]
  | consumeFirstM _ l _ mk ihp =>
      intro _ ξ ε ε' h
      simp only [compRename, aComp, aExpr_rename w H l ξ ε ε' h,
        ihp (liftRen ξ) _ _ (get_liftRen ξ ε ε' h _),
        aExpr_rename w H mk (liftRen ξ) _ _ (get_liftRen ξ ε ε' h _)]
  | foldM _ l z _ ihf =>
      intro _ ξ ε ε' h
      simp only [compRename, aComp, aExpr_rename w H l ξ ε ε' h, aExpr_rename w H z ξ ε ε' h,
        fun s => ihf (liftRen (liftRen ξ)) (.cons (aExpr w H ε l).1.2 (.cons s ε))
          (.cons (aExpr w H ε l).1.2 (.cons s ε')) (get_liftRen _ _ _ (get_liftRen ξ ε ε' h _) _)]

@[expose] def AEnv.ofFn : (Γ : List (Ty S)) → (∀ {a}, Var Γ a → Shp a) → AEnv Γ
  | [], _ => .nil
  | _ :: Γ, f => .cons (f .zero) (AEnv.ofFn Γ (fun v => f (.succ v)))

theorem AEnv.get_ofFn : ∀ {Γ : List (Ty S)} (f : ∀ {a}, Var Γ a → Shp a) {a : Ty S} (v : Var Γ a),
    (AEnv.ofFn Γ f).get v = f v
  | _ :: _, _, _, .zero => rfl
  | _ :: _, f, _, .succ v => AEnv.get_ofFn (fun v => f (.succ v)) v

theorem aExpr_exprRename (w : Nat) (H : OpHooks O) {Γ Δ : List (Ty S)} {t : Ty S}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) (e : Expr O Γ t) (ε' : AEnv Δ) :
    aExpr w H ε' (exprRename ξ e) = aExpr w H (AEnv.ofFn Γ (fun v => ε'.get (ξ v))) e :=
  aExpr_rename w H e ξ _ ε' (fun v => (AEnv.get_ofFn (fun {_} v => ε'.get (ξ v)) v).symm)

theorem aComp_compRename (w : Nat) (H : OpHooks O) {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (G : IfHooks I) {Γ Δ : List (Ty S)} {t : Ty S}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) (c : Comp O I Γ t) (ε' : AEnv Δ) :
    aComp w H G ε' (compRename ξ c) = aComp w H G (AEnv.ofFn Γ (fun v => ε'.get (ξ v))) c :=
  aComp_rename w H G c ξ _ ε' (fun v => (AEnv.get_ofFn (fun {_} v => ε'.get (ξ v)) v).symm)

section UnfoldLocal

open Lean Meta Elab Tactic

meta def isDslDef (n : Name) : MetaM Bool := do
  let pref : List Name := [`SignalPqxdh.Security.ReductionDsl, `Computational.Proofs.SignalPqxdh,
    `ReductionDsl]
  unless pref.any (·.isPrefixOf n) do return false
  if n.isInternalDetail then return false
  if n.getString! ∈ ["mapSampCast", "mapSampH", "compRename", "exprRename"] then return false
  let some ci := (← getEnv).find? n | return false
  unless ci matches .defnInfo _ do return false
  try
    forallTelescope ci.type fun _ b => do
      let b ← whnfR b
      pure (b.getAppFn.constName? == some ``ReductionDsl.Expr ||
            b.getAppFn.constName? == some ``ReductionDsl.Comp)
  catch _ => pure false

syntax "natr_unfold_local" "[" ident,* "]" : tactic
elab_rules : tactic
  | `(tactic| natr_unfold_local [ $xs,* ]) => do
    let mut base : SimpTheorems := {}
    for x in xs.getElems do
      let n ← realizeGlobalConstNoOverloadWithInfo x
      if (← getEnv).find? n |>.any (·.isDefinition) then base ← base.addDeclToUnfold n
      else base ← base.addConst n
    let mut seen : NameSet := {}
    let mut progress := false
    for _ in [0:64] do
      let g ← getMainGoal
      let ty ← instantiateMVars (← g.getType)
      let mut thms := base
      for n in ty.getUsedConstants.qsort Name.lt do
        if seen.contains n then thms ← thms.addDeclToUnfold n
        else if ← isDslDef n then
          seen := seen.insert n; thms ← thms.addDeclToUnfold n
      let ctx ← Simp.mkContext (config := { maxSteps := 10000000 }) (simpTheorems := #[thms])
        (congrTheorems := ← getSimpCongrTheorems)
      let before ← getMainGoal
      let r ← observing? (simpLocation ctx {} none (.targets #[] true))
      if r.isNone then break
      match ← getGoals with
      | [] => progress := true; break
      | g' :: _ => if g' == before then break else progress := true
    unless progress do throwError "natr_unfold_local: no progress"

end UnfoldLocal

end Computational.Proofs.WordRAM.Compile.NatRangeUnfold

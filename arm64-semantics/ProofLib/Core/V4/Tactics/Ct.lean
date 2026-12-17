/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public import AsmCore.Linux.Effects
public import ProofLib.Core.V4.Core.CallConv
public import ProofLib.Core.V4.WP.Refinement
public import ProofLib.Core.V4.Shallow.Origins
public import ProofLib.Core.V4.Shallow.CtCallSite

/-!
# Single-Pass Constant-Time Discharge Tactic (`ProofLib.Core.V4.Tactics.Ct`)

Provides the O(1) head-dispatched, single-pass `v4_ct_call` tactic (zero speculative rollback
loops) together with clean-trace, public-layout, and leakage-bridge helper lemmas in
`ProofLib.V4.Tactics`.

Supported goal shapes:
1. `AsmCore.ctTraceEquiv tr₁ tr₂` (append decomposition, `nil`, `cons`, `CtCallSummary`
   noninterference, and reflexive/equal clean traces).
2. Existential / universal `CtCallSummary` soundness (`∃ δ, AsmCore.ctTraceEquiv δ δ ∧ ∀ sec, ...`).
3. `PublicLayout os₁ os₂` (reflexivity, equality, and structural preservation across memory updates).
4. Public-address, public-offset, `AsmCore.Effect`, `LeakEvent`, and `V4Arch.emitLeak` equalities.
5. `CtCallStep` advancement and `And` conjunctions of constant-time goals.
-/

namespace ProofLib.V4.Tactics

public section

open ProofLib.V4 ProofLib.V4.Shallow

/-! ## 1. Clean-Trace, Effect-Equivalence, & Public-Layout Helper Lemmas -/

theorem ctEffect_clean_of_eq {DivW : Type} {e e' : AsmCore.Effect DivW}
    (h : AsmCore.ctEffect? e = some e') : ∃ x, AsmCore.ctEffect? e = some x := ⟨e', h⟩

theorem ctTrace_clean_of_eq {DivW : Type} {tr t : List (AsmCore.Effect DivW)}
    (h : AsmCore.ctTrace? tr = some t) : ∃ x, AsmCore.ctTrace? tr = some x := ⟨t, h⟩

theorem ctEffect?_syscall_exists {DivW : Type} (ev : AsmCore.SyscallEvent) :
    ∃ e', AsmCore.ctEffect? (.syscall ev : AsmCore.Effect DivW) = some e' := by
  cases ev with
  | write fd data ret => cases data <;> exact ⟨_, rfl⟩
  | _ => exact ⟨_, rfl⟩

theorem ctTrace_clean_nil {DivW : Type} :
    ∃ t, AsmCore.ctTrace? ([] : List (AsmCore.Effect DivW)) = some t :=
  ⟨[], ctTrace?_nil⟩

theorem ctTrace_clean_singleton {DivW : Type} {e : AsmCore.Effect DivW}
    (he : ∃ e', AsmCore.ctEffect? e = some e') :
    ∃ t, AsmCore.ctTrace? [e] = some t := by
  obtain ⟨e', he'⟩ := he; exact ⟨[e'], ctTrace?_singleton he'⟩

theorem ctTrace_clean_cons {DivW : Type} {e : AsmCore.Effect DivW} {tr : List (AsmCore.Effect DivW)}
    (he : ∃ e', AsmCore.ctEffect? e = some e') (ht : ∃ t, AsmCore.ctTrace? tr = some t) :
    ∃ t, AsmCore.ctTrace? (e :: tr) = some t := by
  obtain ⟨e', he'⟩ := he; obtain ⟨t, ht'⟩ := ht; exact ⟨e' :: t, ctTrace?_cons_some he' ht'⟩

theorem ctTrace_clean_append {DivW : Type} {tr₁ tr₂ : List (AsmCore.Effect DivW)}
    (h₁ : ∃ t₁, AsmCore.ctTrace? tr₁ = some t₁) (h₂ : ∃ t₂, AsmCore.ctTrace? tr₂ = some t₂) :
    ∃ t, AsmCore.ctTrace? (tr₁ ++ tr₂) = some t := by
  obtain ⟨t₁, ht₁⟩ := h₁; obtain ⟨t₂, ht₂⟩ := h₂; exact ⟨t₁ ++ t₂, ctTrace?_append_some ht₁ ht₂⟩

theorem ctTrace_clean_replicate {DivW : Type} (n : Nat) {e : AsmCore.Effect DivW}
    (he : ∃ e', AsmCore.ctEffect? e = some e') :
    ∃ t, AsmCore.ctTrace? (List.replicate n e) = some t := by
  obtain ⟨e', he'⟩ := he; exact ⟨List.replicate n e', ctTrace?_replicate n he'⟩

theorem ctTrace_clean_of_ctTraceEquiv_left {DivW : Type} {tr₁ tr₂ : List (AsmCore.Effect DivW)}
    (h : AsmCore.ctTraceEquiv tr₁ tr₂) : ∃ t, AsmCore.ctTrace? tr₁ = some t := by
  obtain ⟨t, h₁, _⟩ := h; exact ⟨t, h₁⟩

theorem ctTrace_clean_of_ctTraceEquiv_right {DivW : Type} {tr₁ tr₂ : List (AsmCore.Effect DivW)}
    (h : AsmCore.ctTraceEquiv tr₁ tr₂) : ∃ t, AsmCore.ctTrace? tr₂ = some t := by
  obtain ⟨t, _, h₂⟩ := h; exact ⟨t, h₂⟩

theorem ctTrace_clean_of_summary {Pub Sec DivW : Type} (S : CtCallSummary Pub Sec DivW)
    {pub : Pub} {sec : Sec} {tr : List (AsmCore.Effect DivW)}
    (h : (S.summary pub sec).ctDelta = some tr) :
    ∃ t, AsmCore.ctTrace? tr = some t := by
  have heq : tr = S.ctDelta pub := Option.some.inj (h.symm.trans (S.ctDelta_eq pub sec))
  simpa [heq] using S.ctDelta_clean pub

theorem ctEffectEquiv_of_eq_of_clean {DivW : Type} {e₁ e₂ : AsmCore.Effect DivW}
    (heq : e₁ = e₂) (hclean : ∃ e', AsmCore.ctEffect? e₁ = some e') :
    AsmCore.ctEffectEquiv e₁ e₂ := by
  subst heq; obtain ⟨e', he'⟩ := hclean; exact ⟨e', he', he'⟩

theorem ctEffectEquiv_memRead {DivW : Type} {os₁ os₂ : Origins} {addr₁ addr₂ : BitVec 64}
    {n : Nat} {s : Slice} (hlay : PublicLayout os₁ os₂)
    (h₁ : Resolves os₁ addr₁ n s) (h₂ : Resolves os₂ addr₂ n s) :
    AsmCore.ctEffectEquiv (.memRead addr₁ n : AsmCore.Effect DivW) (.memRead addr₂ n) :=
  ctEffectEquiv_of_eq_of_clean (ct_memRead_effect_eq hlay h₁ h₂).1 ⟨_, rfl⟩

theorem ctEffectEquiv_memWrite {DivW : Type} {os₁ os₂ : Origins} {addr₁ addr₂ : BitVec 64}
    {n : Nat} {s : Slice} (hlay : PublicLayout os₁ os₂)
    (h₁ : Resolves os₁ addr₁ n s) (h₂ : Resolves os₂ addr₂ n s) :
    AsmCore.ctEffectEquiv (.memWrite addr₁ n : AsmCore.Effect DivW) (.memWrite addr₂ n) :=
  ctEffectEquiv_of_eq_of_clean (ct_memWrite_effect_eq hlay h₁ h₂).1 ⟨_, rfl⟩

theorem emitLeak_memRead_eq_of_layout {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    {os₁ os₂ : Origins} {addr₁ addr₂ : BitVec 64} {w : MemW} {s : Slice}
    (hlay : PublicLayout os₁ os₂)
    (h₁ : Resolves os₁ addr₁ w.bytes s) (h₂ : Resolves os₂ addr₂ w.bytes s) :
    A.emitLeak lm (.memRead addr₁ w) = A.emitLeak lm (.memRead addr₂ w) := by
  cases lm with
  | erased => have h := emitLeak_memRead_public_eq A hlay h₁ h₂; exact h.2.1.trans h.2.2.symm
  | traced => exact (emitLeak_memRead_public_eq A hlay h₁ h₂).1

theorem emitLeak_memWrite_eq_of_layout {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    {os₁ os₂ : Origins} {addr₁ addr₂ : BitVec 64} {w : MemW} {s : Slice}
    (hlay : PublicLayout os₁ os₂)
    (h₁ : Resolves os₁ addr₁ w.bytes s) (h₂ : Resolves os₂ addr₂ w.bytes s) :
    A.emitLeak lm (.memWrite addr₁ w) = A.emitLeak lm (.memWrite addr₂ w) := by
  cases lm with
  | erased => have h := emitLeak_memWrite_public_eq A hlay h₁ h₂; exact h.2.1.trans h.2.2.symm
  | traced => exact (emitLeak_memWrite_public_eq A hlay h₁ h₂).1

theorem publicLayout_cast_left {os₁ os₁' os₂ : Origins}
    (heq : os₁' = os₁) (h : PublicLayout os₁ os₂) : PublicLayout os₁' os₂ := by
  rw [heq]; exact h

theorem publicLayout_cast_right {os₁ os₂ os₂' : Origins}
    (heq : os₂' = os₂) (h : PublicLayout os₁ os₂) : PublicLayout os₁ os₂' := by
  rw [heq]; exact h

theorem publicLayout_preserve_free_left {st₁ : MemState} {os₂ : Origins}
    (h : PublicLayout st₁.origins os₂) (oid : OriginId) :
    PublicLayout (st₁.free oid).origins os₂ := by
  intro i o₁ o₂ h₁ h₂
  simp only [MemState.free, List.getElem?_set] at h₁
  split at h₁
  · split at h₁ <;> cases h₁
  · exact h i o₁ o₂ h₁ h₂

theorem publicLayout_preserve_free_right {os₁ : Origins} {st₂ : MemState}
    (h : PublicLayout os₁ st₂.origins) (oid : OriginId) :
    PublicLayout os₁ (st₂.free oid).origins :=
  PublicLayout.symm (publicLayout_preserve_free_left (PublicLayout.symm h) oid)

theorem publicLayout_preserve_applyConsumed_left {st₁ : MemState} {os₂ : Origins}
    (h : PublicLayout st₁.origins os₂) (σ : List Slice) (consumed : List Nat) :
    PublicLayout (st₁.applyConsumed σ consumed).origins os₂ := by
  induction consumed generalizing st₁ with
  | nil => exact h
  | cons k ks ih =>
    simp only [MemState.applyConsumed]
    cases σ[k]? with
    | none => exact ih h
    | some s => exact ih (publicLayout_preserve_free_left h s.origin)

theorem publicLayout_preserve_applyConsumed_right {os₁ : Origins} {st₂ : MemState}
    (h : PublicLayout os₁ st₂.origins) (σ : List Slice) (consumed : List Nat) :
    PublicLayout os₁ (st₂.applyConsumed σ consumed).origins :=
  PublicLayout.symm (publicLayout_preserve_applyConsumed_left (PublicLayout.symm h) σ consumed)

theorem origins_length_free (st : MemState) (oid : OriginId) :
    (st.free oid).origins.length = st.origins.length := by
  simp [MemState.free]

/-! ## 2. `v4_ct_call` Tactic Syntax -/

/-- Single-pass constant-time call-site, trace-equivalence, public-layout, and public-address
    discharge tactic. -/
syntax (name := v4CtCall) "v4_ct_call" : tactic
/-- Single-pass constant-time discharge with an explicit list of `CtCallSummary` or trace
    witnesses for sequential `++` trace composition. -/
syntax (name := v4CtCallList) "v4_ct_call" colGt "[" term,* "]" : tactic
/-- Single-pass constant-time discharge with an explicit `CtCallSummary` or `CtCallStep` witness. -/
syntax (name := v4CtCallTerm) (priority := low) "v4_ct_call" colGt term : tactic

end

public meta section

open Lean Meta Elab Tactic
open ProofLib.V4 ProofLib.V4.Shallow

/-! ## 3. O(1) Expression Matchers & Single-Pass Context Index -/

private structure CtCtx where
  traceEquivs : Array (Expr × Expr × Expr) := #[]
  effectEquivs : Array (Expr × Expr × Expr) := #[]
  layouts : Array (Expr × Expr × Expr) := #[]
  resolves : Array (Expr × Expr × Expr × Expr × Expr) := #[]
  callSteps : Array (Expr × Expr × Expr × Expr × Expr × Expr × Expr) := #[]
  deltaEqs : Array (Expr × Expr × Expr × Expr × Expr) := #[]
  cleanTraces : Array (Expr × Expr) := #[]
  cleanTraceExists : Array (Expr × Expr) := #[]
  cleanEffects : Array (Expr × Expr) := #[]
  cleanEffectExists : Array (Expr × Expr) := #[]
  originLookups : Array (Expr × Expr × Expr × Expr) := #[]
  instOks : Array (Expr × Expr × Expr × Expr) := #[]
  eqs : Array (Expr × Expr × Expr) := #[]
  explicitSummaries : Array Expr := #[]
  otherHyps : Array (Expr × Expr) := #[]

private def matchAppend? (e : Expr) : Option (Expr × Expr) :=
  let e := e.consumeMData; let fn := e.getAppFn; let a := e.getAppArgs
  if fn.isConstOf ``HAppend.hAppend && a.size == 6 then some (a[4]!, a[5]!)
  else if fn.isConstOf ``List.append && a.size == 3 then some (a[1]!, a[2]!)
  else none

private def matchNil? (e : Expr) : Bool :=
  let e := e.consumeMData; e.getAppFn.isConstOf ``List.nil && e.getAppArgs.size == 1

private def matchCons? (e : Expr) : Option (Expr × Expr) :=
  let e := e.consumeMData; let a := e.getAppArgs
  if e.getAppFn.isConstOf ``List.cons && a.size == 3 then some (a[1]!, a[2]!) else none

private def matchProj1? (sName fName : Name) (idx arity : Nat) (e : Expr) : Option Expr :=
  match e.consumeMData with
  | .proj s i x => if s == sName && i == idx then some x else none
  | e => let a := e.getAppArgs
         if e.getAppFn.isConstOf fName && a.size == arity then some a[arity - 1]! else none

private def matchMemOrigins? := matchProj1? ``MemState ``MemState.origins 0 1
private def matchCallSummaryCtDelta? := matchProj1? ``CallSummary ``CallSummary.ctDelta 4 2

private def matchAllocFst? (e : Expr) : Option (Expr × Expr × Expr) := do
  let p := (← matchProj1? ``Prod ``Prod.fst 0 3 e).consumeMData
  let a := p.getAppArgs
  if p.getAppFn.isConstOf ``MemState.alloc && a.size == 3 then some (a[0]!, a[1]!, a[2]!) else none

private def matchOriginBase? (e : Expr) : Option Expr := do
  let ext ← matchProj1? ``Extent ``Extent.base 0 1 e
  matchProj1? ``ProofLib.V4.Shallow.Origin ``ProofLib.V4.Shallow.Origin.ext 1 1 ext

private def matchCtSummaryApp? (e : Expr) : Option (Expr × Expr × Expr) :=
  let e := e.consumeMData; let fn := e.getAppFn; let a := e.getAppArgs
  if fn.isConstOf ``CtCallSummary.summary && a.size == 6 then some (a[3]!, a[4]!, a[5]!)
  else match fn with
    | .proj ``CtCallSummary 1 S => if a.size == 2 then some (S, a[0]!, a[1]!) else none
    | _ => none

private def matchCtDeltaApp? (e : Expr) : Option (Expr × Expr) :=
  let e := e.consumeMData; let fn := e.getAppFn; let a := e.getAppArgs
  if fn.isConstOf ``CtCallSummary.ctDelta && a.size == 5 then some (a[3]!, a[4]!)
  else match fn with
    | .proj ``CtCallSummary 0 S => if a.size == 1 then some (S, a[0]!) else none
    | _ => none

private def matchEmitLeak? (e : Expr) : Option (Expr × Expr × Expr) :=
  let e := e.consumeMData; let fn := e.getAppFn; let a := e.getAppArgs
  if fn.isConstOf ``V4Arch.emitLeak && a.size == 4 then some (a[1]!, a[2]!, a[3]!)
  else match fn with
    | .proj ``V4Arch 11 A => if a.size == 2 then some (A, a[0]!, a[1]!) else none
    | _ => none

private def matchSome? (e : Expr) : Option Expr :=
  let e := e.consumeMData; let a := e.getAppArgs
  if e.getAppFn.isConstOf ``Option.some && a.size == 2 then some a[1]! else none

private def matchGetElem? (e : Expr) : Option (Expr × Expr) :=
  let e := e.consumeMData; let a := e.getAppArgs
  if e.getAppFn.isConstOf ``GetElem?.getElem? && a.size >= 2 then
    some (a[a.size - 2]!, a[a.size - 1]!)
  else none

private def exprMatch (a b : Expr) : MetaM Bool := do
  let a := a.consumeMData; let b := b.consumeMData
  if a == b then return true
  withTransparency .reducible (isDefEq a b)

private def indexEq (ctx : CtCtx) (proof lhs rhs : Expr) : CtCtx := Id.run do
  let mut ctx := ctx
  if let (some cs, some tr) := (matchCallSummaryCtDelta? lhs, matchSome? rhs) then
    if let some (S, pub, sec) := matchCtSummaryApp? cs then
      ctx := { ctx with deltaEqs := ctx.deltaEqs.push (proof, S, pub, sec, tr) }
  if lhs.getAppFn.isConstOf ``AsmCore.ctTrace? && lhs.getAppArgs.size == 2 && (matchSome? rhs).isSome then
    ctx := { ctx with cleanTraces := ctx.cleanTraces.push (proof, lhs.getAppArgs[1]!) }
  if lhs.getAppFn.isConstOf ``AsmCore.ctEffect? && lhs.getAppArgs.size == 2 && (matchSome? rhs).isSome then
    ctx := { ctx with cleanEffects := ctx.cleanEffects.push (proof, lhs.getAppArgs[1]!) }
  if let (some (os, oid), some inner) := (matchGetElem? lhs, matchSome? rhs) then
    if let some o := matchSome? inner then
      ctx := { ctx with originLookups := ctx.originLookups.push (proof, os, oid, o) }
  return ctx

private def indexHypothesis (ctx : CtCtx) (proof ty : Expr) (isExplicit : Bool) : MetaM CtCtx := do
  let ty := ty.consumeMData; let fn := ty.getAppFn; let a := ty.getAppArgs
  if fn.isConstOf ``AsmCore.ctTraceEquiv && a.size == 3 then
    return { ctx with traceEquivs := ctx.traceEquivs.push (proof, a[1]!, a[2]!) }
  if fn.isConstOf ``AsmCore.ctEffectEquiv && a.size == 3 then
    return { ctx with effectEquivs := ctx.effectEquivs.push (proof, a[1]!, a[2]!) }
  if fn.isConstOf ``PublicLayout && a.size == 2 then
    return { ctx with layouts := ctx.layouts.push (proof, a[0]!, a[1]!) }
  if fn.isConstOf ``Resolves && a.size == 4 then
    return { ctx with resolves := ctx.resolves.push (proof, a[0]!, a[1]!, a[2]!, a[3]!) }
  if fn.isConstOf ``CtCallStep && a.size == 7 then
    return { ctx with callSteps := ctx.callSteps.push (proof, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, a[6]!) }
  if fn.isConstOf ``CtCallSummary && a.size == 3 then
    return if isExplicit then { ctx with explicitSummaries := ctx.explicitSummaries.push proof } else ctx
  if fn.isConstOf ``InstOk && a.size == 4 then
    return { ctx with instOks := ctx.instOks.push (proof, a[0]!, a[2]!, a[3]!) }
  if fn.isConstOf ``Exists && a.size == 2 then
    if let .lam _ _ body _ := a[1]!.consumeMData then
      let b := body.consumeMData; let ba := b.getAppArgs
      if b.getAppFn.isConstOf ``Eq && ba.size == 3 then
        let lhs := ba[1]!.consumeMData; let rhs := ba[2]!.consumeMData
        if rhs.getAppFn.isConstOf ``Option.some && rhs.getAppArgs.size == 2 && rhs.getAppArgs[1]!.isBVar then
          if lhs.getAppFn.isConstOf ``AsmCore.ctTrace? && lhs.getAppArgs.size == 2 then
            return { ctx with cleanTraceExists := ctx.cleanTraceExists.push (proof, lhs.getAppArgs[1]!) }
          if lhs.getAppFn.isConstOf ``AsmCore.ctEffect? && lhs.getAppArgs.size == 2 then
            return { ctx with cleanEffectExists := ctx.cleanEffectExists.push (proof, lhs.getAppArgs[1]!) }
  if fn.isConstOf ``Eq && a.size == 3 then
    let lhs := a[1]!.consumeMData; let rhs := a[2]!.consumeMData
    let ctx := { ctx with eqs := ctx.eqs.push (proof, lhs, rhs) }
    return indexEq ctx proof lhs rhs
  return { ctx with otherHyps := ctx.otherHyps.push (proof, ty) }

private def buildCtCtx (explicits : List (Expr × Expr)) : MetaM CtCtx := do
  let mut ctx : CtCtx := {}
  for (e, ty) in explicits do ctx ← indexHypothesis ctx e (← instantiateMVars ty) true
  for ldecl in (← getLCtx) do
    if !ldecl.isImplementationDetail then
      ctx ← indexHypothesis ctx ldecl.toExpr (← instantiateMVars ldecl.type) false
  return ctx

/-! ## 4. Single-Pass Discharge Helpers -/

private def proveEq? (ctx : CtCtx) (lhs rhs : Expr) : MetaM (Option Expr) := do
  if ← exprMatch lhs rhs then return some (← mkEqRefl lhs)
  for (h, l, r) in ctx.eqs do
    if (← exprMatch l lhs) && (← exprMatch r rhs) then return some h
    if (← exprMatch l rhs) && (← exprMatch r lhs) then return some (← mkEqSymm h)
  return none

private def mkFreshExtMap (fresh : Expr) : MetaM Expr := do
  let fTy := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``ProofLib.V4.Shallow.Origin) (mkConst ``Bytes)
  let extFn ← withLocalDeclD `p fTy fun p => do
    mkLambdaFVars #[p] (← mkAppM ``ProofLib.V4.Shallow.Origin.ext #[← mkAppM ``Prod.fst #[p]])
  mkAppM ``List.map #[extFn, fresh]

private def peelSameOrigins? (os : Expr) : MetaM (Option (Expr × Expr)) := do
  let some st := matchMemOrigins? os | return none
  let st := st.consumeMData; let fn := st.getAppFn; let a := st.getAppArgs
  if (fn.isConstOf ``MemState.writeOrigin && a.size == 3) ||
     (fn.isConstOf ``MemState.writeSlice && a.size == 3) ||
     (fn.isConstOf ``MemState.storeVal && a.size == 4) then
    let inner ← mkAppM ``MemState.origins #[a[0]!]; return some (inner, ← mkEqRefl inner)
  if fn.isConstOf ``MemState.applyWrites && a.size == 4 then
    let inner ← mkAppM ``MemState.origins #[a[0]!]
    return some (inner, ← mkAppM ``applyWrites_origins #[a[0]!, a[1]!, a[2]!, a[3]!])
  return none

private def peelSameLen? (os : Expr) : MetaM (Option (Expr × Expr)) := do
  if let some (inner, eq) ← peelSameOrigins? os then
    let osTy ← inferType os
    let lenFn ← withLocalDeclD `xs osTy fun xs => do mkLambdaFVars #[xs] (← mkAppM ``List.length #[xs])
    return some (inner, ← mkCongrArg lenFn eq)
  let some st := matchMemOrigins? os | return none
  let st := st.consumeMData; let fn := st.getAppFn; let a := st.getAppArgs
  if fn.isConstOf ``MemState.free && a.size == 2 then
    return some (← mkAppM ``MemState.origins #[a[0]!], ← mkAppM ``origins_length_free #[a[0]!, a[1]!])
  if fn.isConstOf ``MemState.applyConsumed && a.size == 3 then
    return some (← mkAppM ``MemState.origins #[a[0]!],
      ← mkAppM ``applyConsumed_origins_length #[a[0]!, a[1]!, a[2]!])
  return none

private partial def proveOriginsLenEq? (ctx : CtCtx) (os₁ os₂ : Expr) : MetaM (Option Expr) := do
  if ← exprMatch os₁ os₂ then return some (← mkEqRefl (← mkAppM ``List.length #[os₁]))
  if let some h ← proveEq? ctx (← mkAppM ``List.length #[os₁]) (← mkAppM ``List.length #[os₂]) then
    return some h
  for (h, st₁, st₂, _, _, _, _) in ctx.callSteps do
    let s₁ ← mkAppM ``MemState.origins #[st₁]; let s₂ ← mkAppM ``MemState.origins #[st₂]
    if (← exprMatch s₁ os₁) && (← exprMatch s₂ os₂) then return some (← mkAppM ``CtCallStep.originsLen #[h])
    if (← exprMatch s₁ os₂) && (← exprMatch s₂ os₁) then
      return some (← mkEqSymm (← mkAppM ``CtCallStep.originsLen #[h]))
  if let some h ← proveEq? ctx os₁ os₂ then
    let osTy ← inferType os₁
    let lenFn ← withLocalDeclD `xs osTy fun xs => do mkLambdaFVars #[xs] (← mkAppM ``List.length #[xs])
    return some (← mkCongrArg lenFn h)
  if let some (in₁, eq₁) ← peelSameLen? os₁ then
    if let some h ← proveOriginsLenEq? ctx in₁ os₂ then return some (← mkEqTrans eq₁ h)
  if let some (in₂, eq₂) ← peelSameLen? os₂ then
    if let some h ← proveOriginsLenEq? ctx os₁ in₂ then return some (← mkEqTrans h (← mkEqSymm eq₂))
  return none

private def mkSubgoalOrProof (proof? : Option Expr) (ty : Expr) (subgoals : IO.Ref (List MVarId)) :
    MetaM Expr := do
  match proof? with
  | some p => return p
  | none =>
    let mv ← mkFreshExprSyntheticOpaqueMVar ty
    subgoals.modify fun gs => gs ++ [mv.mvarId!]
    return mv

private partial def provePublicLayoutAux? (ctx : CtCtx) (os₁ os₂ : Expr)
    (subgoals : IO.Ref (List MVarId)) : MetaM (Option Expr) := do
  if ← exprMatch os₁ os₂ then return some (← mkAppM ``PublicLayout.refl #[os₁])
  for (h, a, b) in ctx.layouts do
    if (← exprMatch a os₁) && (← exprMatch b os₂) then return some h
    if (← exprMatch a os₂) && (← exprMatch b os₁) then return some (← mkAppM ``PublicLayout.symm #[h])
  for (h, st₁, st₂, _, _, _, _) in ctx.callSteps do
    let s₁ ← mkAppM ``MemState.origins #[st₁]; let s₂ ← mkAppM ``MemState.origins #[st₂]
    if (← exprMatch s₁ os₁) && (← exprMatch s₂ os₂) then return some (← mkAppM ``CtCallStep.layout #[h])
    if (← exprMatch s₁ os₂) && (← exprMatch s₂ os₁) then
      return some (← mkAppM ``PublicLayout.symm #[← mkAppM ``CtCallStep.layout #[h]])
  if let some heq ← proveEq? ctx os₁ os₂ then
    return some (← mkAppM ``PublicLayout.of_origins_eq #[heq])
  -- Pairwise structural preservation
  if let (some st₁, some st₂) := (matchMemOrigins? os₁, matchMemOrigins? os₂) then
    let st₁ := st₁.consumeMData; let fn₁ := st₁.getAppFn; let a₁ := st₁.getAppArgs
    let st₂ := st₂.consumeMData; let fn₂ := st₂.getAppFn; let a₂ := st₂.getAppArgs
    let simplePairs := #[
      (``MemState.writeOrigin, 3, ``PublicLayout.preserve_writeOrigin),
      (``MemState.writeSlice, 3, ``PublicLayout.preserve_writeSlice),
      (``MemState.storeVal, 4, ``PublicLayout.preserve_storeVal),
      (``MemState.applyWrites, 4, ``PublicLayout.preserve_applyWrites),
      (``MemState.applyConsumed, 3, ``PublicLayout.preserve_applyConsumed)]
    for (opName, arity, lemName) in simplePairs do
      if fn₁.isConstOf opName && a₁.size == arity && fn₂.isConstOf opName && a₂.size == arity then
        if let some h ← provePublicLayoutAux? ctx (← mkAppM ``MemState.origins #[a₁[0]!])
            (← mkAppM ``MemState.origins #[a₂[0]!]) subgoals then
          let mut extra : Array Expr := #[h]
          for i in [1:arity] do extra := extra.push a₁[i]!; extra := extra.push a₂[i]!
          return some (← mkAppM lemName extra)
    if fn₁.isConstOf ``MemState.free && a₁.size == 2 && fn₂.isConstOf ``MemState.free && a₂.size == 2 then
      if let some h ← provePublicLayoutAux? ctx (← mkAppM ``MemState.origins #[a₁[0]!])
          (← mkAppM ``MemState.origins #[a₂[0]!]) subgoals then
        if ← exprMatch a₁[1]! a₂[1]! then return some (← mkAppM ``PublicLayout.preserve_free #[h, a₁[1]!])
        return some (← mkAppM ``PublicLayout.preserve_free_pair #[h, a₁[1]!, a₂[1]!])
    if let (some (s₁, o₁, bs₁), some (s₂, o₂, bs₂)) := (matchAllocFst? st₁, matchAllocFst? st₂) then
      let o₁s ← mkAppM ``MemState.origins #[s₁]; let o₂s ← mkAppM ``MemState.origins #[s₂]
      if let some h ← provePublicLayoutAux? ctx o₁s o₂s subgoals then
        let lenTy ← mkEq (← mkAppM ``List.length #[o₁s]) (← mkAppM ``List.length #[o₂s])
        let hlen ← mkSubgoalOrProof (← proveOriginsLenEq? ctx o₁s o₂s) lenTy subgoals
        let ext₁ ← mkAppM ``ProofLib.V4.Shallow.Origin.ext #[o₁]
        let ext₂ ← mkAppM ``ProofLib.V4.Shallow.Origin.ext #[o₂]
        let hext ← mkSubgoalOrProof (← proveEq? ctx ext₁ ext₂) (← mkEq ext₁ ext₂) subgoals
        return some (← mkAppM ``PublicLayout.preserve_alloc #[h, hlen, hext, bs₁, bs₂])
    if fn₁.isConstOf ``MemState.applyFresh && a₁.size == 2 &&
       fn₂.isConstOf ``MemState.applyFresh && a₂.size == 2 then
      let o₁s ← mkAppM ``MemState.origins #[a₁[0]!]; let o₂s ← mkAppM ``MemState.origins #[a₂[0]!]
      if let some h ← provePublicLayoutAux? ctx o₁s o₂s subgoals then
        let lenTy ← mkEq (← mkAppM ``List.length #[o₁s]) (← mkAppM ``List.length #[o₂s])
        let hlen ← mkSubgoalOrProof (← proveOriginsLenEq? ctx o₁s o₂s) lenTy subgoals
        let m₁ ← mkFreshExtMap a₁[1]!; let m₂ ← mkFreshExtMap a₂[1]!
        let hfresh ← mkSubgoalOrProof (← proveEq? ctx m₁ m₂) (← mkEq m₁ m₂) subgoals
        return some (← mkAppM ``PublicLayout.preserve_applyFresh #[h, hlen, a₁[1]!, a₂[1]!, hfresh])
    if fn₁.isConstOf ``MemState.applyCall && a₁.size == 6 &&
       fn₂.isConstOf ``MemState.applyCall && a₂.size == 6 then
      let o₁s ← mkAppM ``MemState.origins #[a₁[0]!]; let o₂s ← mkAppM ``MemState.origins #[a₂[0]!]
      if let some h ← provePublicLayoutAux? ctx o₁s o₂s subgoals then
        let lenTy ← mkEq (← mkAppM ``List.length #[o₁s]) (← mkAppM ``List.length #[o₂s])
        let hlen ← mkSubgoalOrProof (← proveOriginsLenEq? ctx o₁s o₂s) lenTy subgoals
        let m₁ ← mkFreshExtMap a₁[5]!; let m₂ ← mkFreshExtMap a₂[5]!
        let hfresh ← mkSubgoalOrProof (← proveEq? ctx m₁ m₂) (← mkEq m₁ m₂) subgoals
        return some (← mkAppM ``PublicLayout.preserve_applyCall
          #[h, hlen, a₁[1]!, a₂[1]!, a₁[2]!, a₂[2]!, a₁[3]!, a₂[3]!, a₁[4]!, a₂[4]!, a₁[5]!, a₂[5]!, hfresh])
  -- Single-sided peeling (`write*`, `storeVal`, `applyWrites`, `free`, `applyConsumed`)
  if let some (in₁, eq₁) ← peelSameOrigins? os₁ then
    if let some h ← provePublicLayoutAux? ctx in₁ os₂ subgoals then
      return some (← mkAppM ``publicLayout_cast_left #[eq₁, h])
  if let some (in₂, eq₂) ← peelSameOrigins? os₂ then
    if let some h ← provePublicLayoutAux? ctx os₁ in₂ subgoals then
      return some (← mkAppM ``publicLayout_cast_right #[eq₂, h])
  let peelSide (isLeft : Bool) (os : Expr) : MetaM (Option Expr) := do
    let some st := matchMemOrigins? os | return none
    let st := st.consumeMData; let fn := st.getAppFn; let a := st.getAppArgs
    let recCall (st0 : Expr) := do
      let inner ← mkAppM ``MemState.origins #[st0]
      if isLeft then provePublicLayoutAux? ctx inner os₂ subgoals
      else provePublicLayoutAux? ctx os₁ inner subgoals
    if fn.isConstOf ``MemState.free && a.size == 2 then
      if let some h ← recCall a[0]! then
        let lem := if isLeft then ``publicLayout_preserve_free_left else ``publicLayout_preserve_free_right
        return some (← mkAppM lem #[h, a[1]!])
    if fn.isConstOf ``MemState.applyConsumed && a.size == 3 then
      if let some h ← recCall a[0]! then
        let lem := if isLeft then ``publicLayout_preserve_applyConsumed_left
          else ``publicLayout_preserve_applyConsumed_right
        return some (← mkAppM lem #[h, a[1]!, a[2]!])
    return none
  if let some p ← peelSide true os₁ then return some p
  peelSide false os₂

private def provePublicLayoutClosed? (ctx : CtCtx) (os₁ os₂ : Expr) : MetaM (Option Expr) := do
  let subgoals ← IO.mkRef ([] : List MVarId)
  if let some p ← provePublicLayoutAux? ctx os₁ os₂ subgoals then
    if (← subgoals.get).isEmpty then return some p
  return none

private def proveCleanEffect? (ctx : CtCtx) (e : Expr) : MetaM (Option Expr) := do
  for (h, e₀) in ctx.cleanEffectExists do if ← exprMatch e₀ e then return some h
  for (h, e₀) in ctx.cleanEffects do
    if ← exprMatch e₀ e then return some (← mkAppM ``ctEffect_clean_of_eq #[h])
  let c := e.consumeMData; let fn := c.getAppFn; let a := c.getAppArgs
  if fn.isConstOf ``AsmCore.Effect.syscall && a.size == 2 then
    return some (← mkAppOptM ``ctEffect?_syscall_exists #[some a[0]!, some a[1]!])
  if fn.isConstOf ``AsmCore.Effect.pc || fn.isConstOf ``AsmCore.Effect.memRead ||
     fn.isConstOf ``AsmCore.Effect.memWrite || fn.isConstOf ``AsmCore.Effect.nonDit ||
     fn.isConstOf ``AsmCore.Effect.divOp || fn.isConstOf ``AsmCore.Effect.svcObs then
    let someE ← mkAppM ``Option.some #[e]
    let eqTy ← mkEq (← mkAppM ``AsmCore.ctEffect? #[e]) someE
    let rflProof ← mkEqRefl someE
    if ← isDefEq (← inferType rflProof) eqTy then
      return some (← mkAppM ``ctEffect_clean_of_eq #[← mkExpectedTypeHint rflProof eqTy])
  return none

private partial def proveCleanTrace? (ctx : CtCtx) (tr : Expr) : MetaM (Option Expr) := do
  for (h, t₀) in ctx.cleanTraceExists do if ← exprMatch t₀ tr then return some h
  for (h, t₀) in ctx.cleanTraces do
    if ← exprMatch t₀ tr then return some (← mkAppM ``ctTrace_clean_of_eq #[h])
  for (h, S, _, _, t₀) in ctx.deltaEqs do
    if ← exprMatch t₀ tr then return some (← mkAppM ``ctTrace_clean_of_summary #[S, h])
  for (h, t₁, t₂) in ctx.traceEquivs do
    if ← exprMatch t₁ tr then return some (← mkAppM ``ctTrace_clean_of_ctTraceEquiv_left #[h])
    if ← exprMatch t₂ tr then return some (← mkAppM ``ctTrace_clean_of_ctTraceEquiv_right #[h])
  if let some (S, pub) := matchCtDeltaApp? tr then
    return some (← mkAppM ``CtCallSummary.ctDelta_clean #[S, pub])
  if matchNil? tr then
    let divW := ((← inferType tr).getAppArgs[0]!).getAppArgs[0]!
    return some (← mkAppOptM ``ctTrace_clean_nil #[some divW])
  if let some (e, rest) := matchCons? tr then
    if matchNil? rest then
      if let some he ← proveCleanEffect? ctx e then return some (← mkAppM ``ctTrace_clean_singleton #[he])
    else if let (some he, some hr) := (← proveCleanEffect? ctx e, ← proveCleanTrace? ctx rest) then
      return some (← mkAppM ``ctTrace_clean_cons #[he, hr])
  if let some (a, b) := matchAppend? tr then
    if let (some ha, some hb) := (← proveCleanTrace? ctx a, ← proveCleanTrace? ctx b) then
      return some (← mkAppM ``ctTrace_clean_append #[ha, hb])
  let trc := tr.consumeMData
  if trc.getAppFn.isConstOf ``List.replicate && trc.getAppArgs.size == 3 then
    if let some he ← proveCleanEffect? ctx trc.getAppArgs[2]! then
      return some (← mkAppM ``ctTrace_clean_replicate #[trc.getAppArgs[1]!, he])
  return none

private def findResolvesTriple? (ctx : CtCtx) (addr₁ addr₂ : Expr) (nOpt : Option Expr) :
    MetaM (Option (Expr × Expr × Expr)) := do
  for (h₁, os₁, a₁, n₁, s₁) in ctx.resolves do
    if !(← exprMatch a₁ addr₁) then continue
    if let some n := nOpt then if !(← exprMatch n₁ n) then continue
    for (h₂, os₂, a₂, n₂, s₂) in ctx.resolves do
      if !(← exprMatch a₂ addr₂) || !(← exprMatch s₁ s₂) || !(← exprMatch n₁ n₂) then continue
      if let some hlay ← provePublicLayoutClosed? ctx os₁ os₂ then return some (hlay, h₁, h₂)
  return none

private def proveAddrEq? (ctx : CtCtx) (addr₁ addr₂ : Expr) : MetaM (Option Expr) := do
  if let some h ← proveEq? ctx addr₁ addr₂ then return some h
  let a₁ := addr₁.consumeMData; let a₂ := addr₂.consumeMData
  if a₁.getAppFn.isConstOf ``HAdd.hAdd && a₁.getAppArgs.size == 6 &&
     a₂.getAppFn.isConstOf ``HAdd.hAdd && a₂.getAppArgs.size == 6 then
    let b₁ := a₁.getAppArgs[4]!; let o₁e := a₁.getAppArgs[5]!.consumeMData
    let b₂ := a₂.getAppArgs[4]!; let o₂e := a₂.getAppArgs[5]!.consumeMData
    if let (some o₁, some o₂) := (matchOriginBase? b₁, matchOriginBase? b₂) then
      if o₁e.getAppFn.isConstOf ``BitVec.ofNat && o₁e.getAppArgs.size == 2 &&
         o₂e.getAppFn.isConstOf ``BitVec.ofNat && o₂e.getAppArgs.size == 2 then
        if let some hoff ← proveEq? ctx o₁e.getAppArgs[1]! o₂e.getAppArgs[1]! then
          if let some hbase ← proveEq? ctx b₁ b₂ then
            return some (← mkAppM ``resolves_public_offset_eq #[hbase, hoff])
          for (ho₁, os₁, oid₁, obj₁) in ctx.originLookups do
            if !(← exprMatch obj₁ o₁) then continue
            for (ho₂, os₂, oid₂, obj₂) in ctx.originLookups do
              if !(← exprMatch obj₂ o₂) || !(← exprMatch oid₁ oid₂) then continue
              if let some hlay ← provePublicLayoutClosed? ctx os₁ os₂ then
                return some (← mkAppM ``resolves_public_offset_of_layout #[hlay, ho₁, ho₂, hoff])
  if let some (hlay, h₁, h₂) ← findResolvesTriple? ctx addr₁ addr₂ none then
    return some (← mkAppM ``resolves_public_addr_of_layout #[hlay, h₁, h₂])
  for (h₁, _, a₁, n₁, s₁) in ctx.resolves do
    if !(← exprMatch a₁ addr₁) then continue
    for (h₂, _, a₂, n₂, s₂) in ctx.resolves do
      if !(← exprMatch a₂ addr₂) || !(← exprMatch s₁ s₂) || !(← exprMatch n₁ n₂) then continue
      let target ← mkAppM ``resolves_public_addr #[h₁, h₂]
      let expectedBaseTy := (← inferType target).bindingDomain!
      for (hb, ty) in ctx.otherHyps do
        if ← exprMatch ty expectedBaseTy then return some (mkApp target hb)
  return none

private def proveCtEffectEquiv? (ctx : CtCtx) (e₁ e₂ : Expr) : MetaM (Option Expr) := do
  for (h, a, b) in ctx.effectEquivs do
    if (← exprMatch a e₁) && (← exprMatch b e₂) then return some h
  let c₁ := e₁.consumeMData; let fn₁ := c₁.getAppFn; let a₁ := c₁.getAppArgs
  let c₂ := e₂.consumeMData; let fn₂ := c₂.getAppFn; let a₂ := c₂.getAppArgs
  for (ctor, lem) in #[(``AsmCore.Effect.memRead, ``ctEffectEquiv_memRead),
                       (``AsmCore.Effect.memWrite, ``ctEffectEquiv_memWrite)] do
    if fn₁.isConstOf ctor && a₁.size == 3 && fn₂.isConstOf ctor && a₂.size == 3 then
      if ← exprMatch a₁[2]! a₂[2]! then
        if let some (hlay, h₁, h₂) ← findResolvesTriple? ctx a₁[1]! a₂[1]! (some a₁[2]!) then
          return some (← mkAppOptM lem #[some a₁[0]!, none, none, none, none, none, none, some hlay, some h₁, some h₂])
  if let some heq ← proveEq? ctx e₁ e₂ then
    if let some hc ← proveCleanEffect? ctx e₁ then
      return some (← mkAppM ``ctEffectEquiv_of_eq_of_clean #[heq, hc])
  return none

private def findDeltaPair? (ctx : CtCtx) (tr₁ tr₂ : Expr) :
    MetaM (Option (Expr × Expr × Expr × Expr × Expr × Expr)) := do
  let check (onlyExplicit : Bool) := do
    for (h₁, S₁, pub₁, sec₁, t₁) in ctx.deltaEqs do
      if !(← exprMatch t₁ tr₁) then continue
      if onlyExplicit then
        let mut ok := false
        for sExp in ctx.explicitSummaries do if ← exprMatch sExp S₁ then ok := true; break
        if !ok then continue
      for (h₂, S₂, pub₂, sec₂, t₂) in ctx.deltaEqs do
        if (← exprMatch t₂ tr₂) && (← exprMatch S₁ S₂) && (← exprMatch pub₁ pub₂) then
          return some (S₁, pub₁, sec₁, sec₂, h₁, h₂)
    return none
  if !ctx.explicitSummaries.isEmpty then
    if let some res ← check true then return some res
  check false

private partial def proveCtTraceEquiv? (ctx : CtCtx) (divW tr₁ tr₂ : Expr) : MetaM (Option Expr) := do
  for (h, t₁, t₂) in ctx.traceEquivs do
    if (← exprMatch t₁ tr₁) && (← exprMatch t₂ tr₂) then return some h
    if (← exprMatch t₁ tr₂) && (← exprMatch t₂ tr₁) then return some (← mkAppM ``ctTraceEquiv_symm #[h])
  for (h, _, _, pref₁, pref₂, δ₁, δ₂) in ctx.callSteps do
    if (← exprMatch δ₁ tr₁) && (← exprMatch δ₂ tr₂) then return some (← mkAppM ``CtCallStep.deltaEquiv #[h])
    if (← exprMatch δ₁ tr₂) && (← exprMatch δ₂ tr₁) then
      return some (← mkAppM ``ctTraceEquiv_symm #[← mkAppM ``CtCallStep.deltaEquiv #[h]])
    let full₁ ← mkAppM ``HAppend.hAppend #[pref₁, δ₁]; let full₂ ← mkAppM ``HAppend.hAppend #[pref₂, δ₂]
    if (← exprMatch full₁ tr₁) && (← exprMatch full₂ tr₂) then return some (← mkAppM ``CtCallStep.traceEquiv #[h])
  if matchNil? tr₁ && matchNil? tr₂ then return some (← mkAppOptM ``ctTraceEquiv_nil #[some divW])
  if let (some (a₁, b₁), some (a₂, b₂)) := (matchAppend? tr₁, matchAppend? tr₂) then
    if let (some pa, some pb) := (← proveCtTraceEquiv? ctx divW a₁ a₂, ← proveCtTraceEquiv? ctx divW b₁ b₂) then
      return some (← mkAppM ``ctTraceEquiv_append #[pa, pb])
  if let (some (e₁, r₁), some (e₂, r₂)) := (matchCons? tr₁, matchCons? tr₂) then
    if let (some pe, some pr) := (← proveCtEffectEquiv? ctx e₁ e₂, ← proveCtTraceEquiv? ctx divW r₁ r₂) then
      return some (← mkAppM ``ctTraceEquiv_cons #[pe, pr])
  if let some (S, pub, sec₁, sec₂, h₁, h₂) ← findDeltaPair? ctx tr₁ tr₂ then
    return some (← mkAppM ``CtCallSummary.noninterference #[S, pub, sec₁, sec₂, tr₁, tr₂, h₁, h₂])
  if ← exprMatch tr₁ tr₂ then
    if let some hc ← proveCleanTrace? ctx tr₁ then return some (← mkAppM ``ctTraceEquiv_refl_of_clean #[hc])
  if let some heq ← proveEq? ctx tr₁ tr₂ then
    if let some hc ← proveCleanTrace? ctx tr₁ then return some (← mkAppM ``ctTraceEquiv_of_eq_of_clean #[heq, hc])
  return none

private def proveEqBranch4? (ctx : CtCtx) (lhs rhs : Expr) : MetaM (Option Expr) := do
  if let some h ← proveEq? ctx lhs rhs then return some h
  let l := lhs.consumeMData; let lfn := l.getAppFn; let la := l.getAppArgs
  let r := rhs.consumeMData; let rfn := r.getAppFn; let ra := r.getAppArgs
  for (ctor, lem) in #[(``AsmCore.Effect.memRead, ``ct_memRead_effect_eq),
                       (``AsmCore.Effect.memWrite, ``ct_memWrite_effect_eq)] do
    if lfn.isConstOf ctor && la.size == 3 && rfn.isConstOf ctor && ra.size == 3 then
      if ← exprMatch la[2]! ra[2]! then
        if let some (hlay, h₁, h₂) ← findResolvesTriple? ctx la[1]! ra[1]! (some la[2]!) then
          let pair ← mkAppOptM lem #[none, none, none, none, none, some la[0]!, none, some hlay, some h₁, some h₂]
          return some (← mkAppM ``And.left #[pair])
  for (ctor, lem) in #[(``LeakEvent.memRead, ``ct_memRead_leakEvent_eq),
                       (``LeakEvent.memWrite, ``ct_memWrite_leakEvent_eq)] do
    if lfn.isConstOf ctor && la.size == 2 && rfn.isConstOf ctor && ra.size == 2 then
      if ← exprMatch la[1]! ra[1]! then
        let n ← mkAppM ``MemW.bytes #[la[1]!]
        if let some (hlay, h₁, h₂) ← findResolvesTriple? ctx la[0]! ra[0]! (some n) then
          return some (← mkAppM ``And.left #[← mkAppM lem #[hlay, h₁, h₂]])
  if let some (A₁, lm₁, ev₁) := matchEmitLeak? l then
    if lm₁.consumeMData.isConstOf ``LeakModel.erased then
      let empTerm ← mkAppM ``V4Arch.emitLeak_erased #[A₁, ev₁]
      if ← exprMatch (← inferType empTerm) (← mkEq lhs rhs) then return some empTerm
    if let some (A₂, lm₂, ev₂) := matchEmitLeak? r then
      if (← exprMatch A₁ A₂) && (← exprMatch lm₁ lm₂) then
        let e₁ := ev₁.consumeMData; let e₂ := ev₂.consumeMData
        for (ctor, lem) in #[(``LeakEvent.memRead, ``emitLeak_memRead_eq_of_layout),
                             (``LeakEvent.memWrite, ``emitLeak_memWrite_eq_of_layout)] do
          if e₁.getAppFn.isConstOf ctor && e₁.getAppArgs.size == 2 &&
             e₂.getAppFn.isConstOf ctor && e₂.getAppArgs.size == 2 then
            if ← exprMatch e₁.getAppArgs[1]! e₂.getAppArgs[1]! then
              let n ← mkAppM ``MemW.bytes #[e₁.getAppArgs[1]!]
              if let some (hlay, h₁, h₂) ← findResolvesTriple? ctx e₁.getAppArgs[0]! e₂.getAppArgs[0]! (some n) then
                return some (← mkAppM lem #[A₁, lm₁, hlay, h₁, h₂])
  if lfn.isConstOf ``List.length && la.size == 2 && rfn.isConstOf ``List.length && ra.size == 2 then
    if let some h ← proveOriginsLenEq? ctx la[1]! ra[1]! then return some h
  if let (some cs, some tr) := (matchCallSummaryCtDelta? l, matchSome? r) then
    if let some (S, pub, sec) := matchCtSummaryApp? cs then
      let eqProof ← mkAppM ``CtCallSummary.ctDelta_eq #[S, pub, sec]
      if let some tr' := matchSome? (← inferType eqProof).getAppArgs[2]! then
        if ← exprMatch tr tr' then return some eqProof
  proveAddrEq? ctx lhs rhs

/-! ## 5. Single-Pass Goal Dispatcher (`v4_ct_call`) -/

private def extractSoundnessTarget? (body : Expr) : Option (Expr × Expr) := Id.run do
  let mut cur := body.consumeMData
  while cur.getAppFn.isConstOf ``And && cur.getAppArgs.size == 2 do
    cur := cur.getAppArgs[1]!.consumeMData
  match cur with
  | .forallE _ _ b _ =>
    let b := b.consumeMData
    if b.getAppFn.isConstOf ``Eq && b.getAppArgs.size == 3 then
      if let some cs := matchCallSummaryCtDelta? b.getAppArgs[1]! then
        if let some (S, pub, _) := matchCtSummaryApp? cs then return some (S, pub)
    return none
  | _ => return none

private partial def dispatchCtGoal (ctx : CtCtx) (mvarId : MVarId) (strict : Bool := true) :
    MetaM (List MVarId) :=
  mvarId.withContext do
    let fail (msg : MessageData) : MetaM (List MVarId) :=
      if strict then throwError msg else return [mvarId]
    let target ← instantiateMVars (← mvarId.getType)
    let t := target.consumeMData; let fn := t.getAppFn; let args := t.getAppArgs
    -- Branch 5a: `And P Q`
    if fn.isConstOf ``And && args.size == 2 then
      let [g₁, g₂] ← mvarId.apply (mkConst ``And.intro)
        | return ← fail "v4_ct_call: failed to split `And` goal"
      return (← dispatchCtGoal ctx g₁ strict) ++ (← dispatchCtGoal ctx g₂ strict)
    -- Branch 1: `AsmCore.ctTraceEquiv` / `AsmCore.ctEffectEquiv`
    if fn.isConstOf ``AsmCore.ctTraceEquiv && args.size == 3 then
      if let some p ← proveCtTraceEquiv? ctx args[0]! args[1]! args[2]! then mvarId.assign p; return []
      return ← fail m!"v4_ct_call: could not discharge `AsmCore.ctTraceEquiv` goal:\n{target}"
    if fn.isConstOf ``AsmCore.ctEffectEquiv && args.size == 3 then
      if let some p ← proveCtEffectEquiv? ctx args[1]! args[2]! then mvarId.assign p; return []
      return ← fail m!"v4_ct_call: could not discharge `AsmCore.ctEffectEquiv` goal:\n{target}"
    -- Branch 2: Existential / universal `CtCallSummary` soundness & clean-trace existentials
    if fn.isConstOf ``Exists && args.size == 2 then
      if let .lam _ _ body _ := args[1]!.consumeMData then
        let b := body.consumeMData
        if b.getAppFn.isConstOf ``Eq && b.getAppArgs.size == 3 then
          let lhs := b.getAppArgs[1]!.consumeMData
          if lhs.getAppFn.isConstOf ``AsmCore.ctTrace? && lhs.getAppArgs.size == 2 then
            if let some p ← proveCleanTrace? ctx lhs.getAppArgs[1]! then mvarId.assign p; return []
        if let some (SGoal, pub) := extractSoundnessTarget? body then
          let S := ctx.explicitSummaries[0]?.getD SGoal
          let p ← mkAppM ``CtCallSummary.sound #[S, pub]
          if ← isDefEq (← inferType p) target then mvarId.assign p; return []
          let sc := S.consumeMData
          if sc.getAppFn.isConstOf ``CtCallSummary.seq && sc.getAppArgs.size == 5 then
            let pSeq ← mkAppM ``CtCallSummary.seq_sound #[sc.getAppArgs[3]!, sc.getAppArgs[4]!, pub]
            if ← isDefEq (← inferType pSeq) target then mvarId.assign pSeq; return []
          if sc.getAppFn.isConstOf ``CtCallSummary.seqList && sc.getAppArgs.size == 4 then
            let pList ← mkAppM ``CtCallSummary.seqList_sound #[sc.getAppArgs[3]!, pub]
            if ← isDefEq (← inferType pList) target then mvarId.assign pList; return []
      return ← fail m!"v4_ct_call: could not discharge existential CT goal:\n{target}"
    if let .forallE _ _ body _ := t then
      if body.consumeMData.getAppFn.isConstOf ``Exists then
        if let some S := ctx.explicitSummaries[0]? then
          let p ← mkAppM ``CtCallSummary.sound #[S]
          if ← isDefEq (← inferType p) target then mvarId.assign p; return []
        let (_, mvarId') ← mvarId.intro1
        let ctx' ← mvarId'.withContext do
          buildCtCtx (← ctx.explicitSummaries.toList.mapM fun s => do return (s, ← inferType s))
        return ← dispatchCtGoal ctx' mvarId' strict
    -- Branch 3: `PublicLayout`
    if fn.isConstOf ``PublicLayout && args.size == 2 then
      let subgoals ← IO.mkRef ([] : List MVarId)
      if let some p ← provePublicLayoutAux? ctx args[0]! args[1]! subgoals then
        mvarId.assign p; return ← subgoals.get
      return ← fail m!"v4_ct_call: could not discharge `PublicLayout` goal:\n{target}"
    -- Branch 4: Public-address / public-offset / leakage-event equality
    if fn.isConstOf ``Eq && args.size == 3 then
      if let some p ← proveEqBranch4? ctx args[1]! args[2]! then mvarId.assign p; return []
      return ← fail m!"v4_ct_call: could not discharge equality goal:\n{target}"
    if fn.isConstOf ``LeakEvent.preservesCT && args.size == 1 then
      if !args[0]!.consumeMData.getAppFn.isConstOf ``LeakEvent.rawVarTime then
        let p ← mkEqRefl (mkConst ``Bool.false)
        if ← isDefEq (← inferType p) target then mvarId.assign p; return []
    if fn.isConstOf ``InstOk && args.size == 4 then
      for (h, st, S, σ) in ctx.instOks do
        if (← exprMatch st args[0]!) && (← exprMatch S args[2]!) && (← exprMatch σ args[3]!) then
          mvarId.assign h; return []
      return ← fail m!"v4_ct_call: could not discharge `InstOk` goal:\n{target}"
    -- Branch 5b: `CtCallStep`
    if fn.isConstOf ``CtCallStep && args.size == 7 then
      for (h, st₁, st₂, pref₁, pref₂, δ₁, δ₂) in ctx.callSteps do
        if (← exprMatch st₁ args[1]!) && (← exprMatch st₂ args[2]!) &&
           (← exprMatch pref₁ args[3]!) && (← exprMatch pref₂ args[4]!) &&
           (← exprMatch δ₁ args[5]!) && (← exprMatch δ₂ args[6]!) then
          mvarId.assign h; return []
      let lem ←
        if let some (S, pub, sec₁, sec₂, _, _) ← findDeltaPair? ctx args[5]! args[6]! then
          mkAppM ``ct_call_site_step #[S, pub, sec₁, sec₂]
        else if let some S := ctx.explicitSummaries[0]? then
          mkAppM ``ct_call_site_step #[S]
        else mkConstWithFreshMVarLevels ``ct_call_site_step
      let subgoals ← mvarId.apply lem
      let mut remaining : List MVarId := []
      for sg in subgoals do
        remaining := remaining ++ (← dispatchCtGoal ctx sg false)
      return remaining
    fail m!"v4_ct_call: unsupported goal head `{fn}`:\n{target}"

private def runV4CtCall (witnesses : List (TSyntax `term)) : TacticM Unit :=
  withMainContext do
    let mut explicits : List (Expr × Expr) := []
    for w in witnesses do
      let e ← elabTerm w none
      explicits := explicits ++ [(e, ← inferType e)]
    let ctx ← buildCtCtx explicits
    replaceMainGoal (← dispatchCtGoal ctx (← getMainGoal))

elab_rules : tactic
  | `(tactic| v4_ct_call) => runV4CtCall []
  | `(tactic| v4_ct_call [$ts,*]) => runV4CtCall ts.getElems.toList
  | `(tactic| v4_ct_call $t:term) => runV4CtCall [t]

end

end ProofLib.V4.Tactics

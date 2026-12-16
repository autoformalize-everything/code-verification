/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public import ProofLib.Core.V4.WP.Refinement
public import ProofLib.Core.V4.Tactics.Frame
public import ProofLib.IPM.Memory

/-!
# ProofLib V4 Alloca Reclamation Helpers & `wp_alloca_reclaim` (`ProofLib.Core.V4.Tactics.Alloca`)

- **Layer / Role**: ISA-agnostic V4 tactic library (`prooflib-core`, `Role::Proof`, zero target-ISA
  imports, zero extra axioms).
- **Purpose**: Eliminates manual `|==>` / `ptsTo_uninit_of_full` / `ptsToUninit_merge` boilerplate
  when reclaiming written stack allocas (or mixed initialized/uninitialized contiguous byte ranges)
  at `Term.ret`, tail calls, and overlapping stack stores (`wpOp_store_bupd_intro`).
- **Exports**:
  - Compositional polymorphic `IpmLogic` reclamation lemmas (`bupd_reclaim_ptsTo`,
    `bupd_reclaim_ptsTo_len`, `bupd_reclaim_uninit`, `bupd_reclaim_zero`, `bupd_reclaim_merge`,
    `bupd_reclaim_frame_pulled`, `bupd_reclaim_wpWritable`, `bupd_reclaim_pure_*`).
  - Shared `IpmLogic` MetaM matching/pulling utilities (`IpmOps`, `extractIpmEntails?`,
    `buildSepPull?`, `buildContiguousReclaim?`) usable across both abstract `L : IpmLogic Prop_`
    and concrete separation-logic backends without unfolding `SepProp` or `interp`.
  - The `wp_alloca_reclaim` tactic (and `wp_alloca_reclaim keep_bupd` variant) for single-slot,
    multi-slot (`allocaRes` / `allocasUninit`), and `wpWritable` reclamation goals.
-/

set_option autoImplicit false

namespace ProofLib.V4.Tactics

open AtomSep.IPM
open ProofLib.V4

public section

/-! ## 1. Compositional Polymorphic `|==>` Reclamation Lemmas -/

/-- Reclaim a fully initialized `ptsTo` chunk into `|==> ptsToUninit` with its list length. -/
theorem bupd_reclaim_ptsTo {Prop_ : Type} [L : IpmLogic Prop_]
    (addr : BitVec 64) (bs : List (BitVec 8)) :
    L.Entails (L.ptsTo addr .full bs) (L.bupd (L.ptsToUninit addr bs.length)) :=
  AtomSep.IPM.ptsTo_reclaim

/-- Reclaim a fully initialized `ptsTo` chunk into `|==> ptsToUninit` with explicit length `n`. -/
theorem bupd_reclaim_ptsTo_len {Prop_ : Type} [L : IpmLogic Prop_]
    (addr : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (hLen : bs.length = n) :
    L.Entails (L.ptsTo addr .full bs) (L.bupd (L.ptsToUninit addr n)) :=
  AtomSep.IPM.ptsTo_reclaim_len n hLen

/-- Reclaim an already-uninitialized chunk via `bupd_intro`. -/
theorem bupd_reclaim_uninit {Prop_ : Type} [L : IpmLogic Prop_]
    (addr : BitVec 64) (n : Nat) :
    L.Entails (L.ptsToUninit addr n) (L.bupd (L.ptsToUninit addr n)) :=
  L.bupd_intro _

/-- Reclaim a zero-length `ptsToUninit` directly from `emp`. -/
theorem bupd_reclaim_zero {Prop_ : Type} [L : IpmLogic Prop_]
    (addr : BitVec 64) :
    L.Entails L.emp (L.bupd (L.ptsToUninit addr 0)) := by
  rw [L.ptsToUninit_zero]
  exact L.bupd_intro _

/-- Combine two adjacent `|==>` alloca-reclamation derivations into one contiguous
`L.ptsToUninit a₁ total` without `bupd` nesting or `≤ 2^64` side conditions. -/
theorem bupd_reclaim_merge {Prop_ : Type} [L : IpmLogic Prop_]
    {P₁ P₂ : Prop_} {a₁ a₂ : BitVec 64} {n₁ n₂ total : Nat}
    (h₁ : L.Entails P₁ (L.bupd (L.ptsToUninit a₁ n₁)))
    (h₂ : L.Entails P₂ (L.bupd (L.ptsToUninit a₂ n₂)))
    (hAddr : a₂ = a₁ + BitVec.ofNat 64 n₁)
    (hSum : n₁ + n₂ = total) :
    L.Entails (L.sepConj P₁ P₂) (L.bupd (L.ptsToUninit a₁ total)) := by
  subst hSum
  exact L.entails_trans (L.sepConj_mono h₁ h₂)
    (L.entails_trans (L.bupd_sepConj _ _)
      (L.bupd_mono (AtomSep.IPM.ptsToUninit_merge_at hAddr)))

/-- Split a larger `ptsToUninit base total` chunk into a leading prefix of size `n`
(`hLe : n ≤ total`) while leaving the trailing `total - n` uninitialized slice in the frame. -/
theorem sepConj_pull_uninit_prefix {Prop_ : Type} [L : IpmLogic Prop_]
    {P R : Prop_} {base : BitVec 64} {total n : Nat}
    (hPull : P = L.sepConj (L.ptsToUninit base total) R)
    (hLe : n ≤ total) :
    L.Entails P
      (L.sepConj (L.ptsToUninit base n)
        (L.sepConj (L.ptsToUninit (base + BitVec.ofNat 64 n) (total - n)) R)) := by
  rw [hPull]
  refine L.entails_trans (L.sepConj_mono (AtomSep.IPM.ptsToUninit_slice0 n hLe) (L.entails_refl R)) ?_
  rw [L.sepConj_assoc]
  exact L.entails_refl _

/-- Pull a contiguous chunk group `C` out of `P` via an entailment `hSplit : L.Entails P (L.sepConj C R)`,
reclaim `C` into `|==> ptsToUninit base total`, and frame `R` into `|==> Q`. -/
theorem bupd_reclaim_frame_entails {Prop_ : Type} [L : IpmLogic Prop_]
    {P C R Q : Prop_} {base : BitVec 64} {total : Nat}
    (hSplit : L.Entails P (L.sepConj C R))
    (hRec : L.Entails C (L.bupd (L.ptsToUninit base total)))
    (hRest : L.Entails R (L.bupd Q)) :
    L.Entails P (L.bupd (L.sepConj (L.ptsToUninit base total) Q)) :=
  L.entails_trans hSplit (L.entails_trans (L.sepConj_mono hRec hRest) (L.bupd_sepConj _ _))

/-- Pull a contiguous chunk group `C` out of `P` via an entailment `hSplit : L.Entails P (L.sepConj C R)`
and reclaim `C` into `|==> ptsToUninit base total` (discarding any affine remainder `R`). -/
theorem bupd_reclaim_solo_entails {Prop_ : Type} [L : IpmLogic Prop_]
    {P C R : Prop_} {base : BitVec 64} {total : Nat}
    (hSplit : L.Entails P (L.sepConj C R))
    (hRec : L.Entails C (L.bupd (L.ptsToUninit base total))) :
    L.Entails P (L.bupd (L.ptsToUninit base total)) :=
  L.entails_trans hSplit (L.entails_trans (L.sepConj_elim_left C R) hRec)

/-- Pull a contiguous chunk group `C` out of `P`, reclaim `C` into `|==> ptsToUninit base total`,
and frame the remaining `R` into `|==> Q`. -/
theorem bupd_reclaim_frame_pulled {Prop_ : Type} [L : IpmLogic Prop_]
    {P C R Q : Prop_} {base : BitVec 64} {total : Nat}
    (hPull : P = L.sepConj C R)
    (hRec : L.Entails C (L.bupd (L.ptsToUninit base total)))
    (hRest : L.Entails R (L.bupd Q)) :
    L.Entails P (L.bupd (L.sepConj (L.ptsToUninit base total) Q)) := by
  rw [hPull]
  exact L.entails_trans (L.sepConj_mono hRec hRest) (L.bupd_sepConj _ _)

/-- Pull a contiguous chunk group `C` out of `P` and reclaim `C` directly into
`|==> ptsToUninit base total` (discarding any affine remainder `R`). -/
theorem bupd_reclaim_solo_pulled {Prop_ : Type} [L : IpmLogic Prop_]
    {P C R : Prop_} {base : BitVec 64} {total : Nat}
    (hPull : P = L.sepConj C R)
    (hRec : L.Entails C (L.bupd (L.ptsToUninit base total))) :
    L.Entails P (L.bupd (L.ptsToUninit base total)) := by
  rw [hPull]
  exact L.entails_trans (L.sepConj_elim_left C R) hRec

/-- Pull a contiguous chunk group `C` out of `P` and reclaim `C` into `|==> wpWritable L base total`,
framing `R` into `|==> Q`. Useful for overlapping stack stores via `wpOp_store_bupd_intro`. -/
theorem bupd_reclaim_wpWritable_pulled {Prop_ : Type} [L : IpmLogic Prop_]
    {P C R Q : Prop_} {base : BitVec 64} {total : Nat}
    (hPull : P = L.sepConj C R)
    (hRec : L.Entails C (L.bupd (L.ptsToUninit base total)))
    (hRest : L.Entails R (L.bupd Q)) :
    L.Entails P (L.bupd (L.sepConj (wpWritable L base total) Q)) := by
  rw [hPull]
  have hW : L.Entails C (L.bupd (wpWritable L base total)) :=
    L.entails_trans hRec (L.bupd_mono (L.sepOr_intro_left _ _))
  exact L.entails_trans (L.sepConj_mono hW hRest) (L.bupd_sepConj _ _)

/-- Solo variant of `bupd_reclaim_wpWritable_pulled` without a trailing frame `Q`. -/
theorem bupd_reclaim_wpWritable_solo_pulled {Prop_ : Type} [L : IpmLogic Prop_]
    {P C R : Prop_} {base : BitVec 64} {total : Nat}
    (hPull : P = L.sepConj C R)
    (hRec : L.Entails C (L.bupd (L.ptsToUninit base total))) :
    L.Entails P (L.bupd (wpWritable L base total)) := by
  rw [hPull]
  exact L.entails_trans (L.sepConj_elim_left C R)
    (L.entails_trans hRec (L.bupd_mono (L.sepOr_intro_left _ _)))

/-- Discharge a leading pure conjunct `L.pure φ` inside `|==>` from a Lean proof `hφ : φ`. -/
theorem bupd_reclaim_pure_conj {Prop_ : Type} [L : IpmLogic Prop_]
    {P Q : Prop_} {φ : Prop}
    (hφ : φ) (hRest : L.Entails P (L.bupd Q)) :
    L.Entails P (L.bupd (L.sepConj (L.pure φ) Q)) :=
  L.entails_trans hRest (L.bupd_mono (L.pure_sepConj_intro_left hφ (L.entails_refl Q)))

/-- Cancel a leading pure conjunct `L.pure φ` inside `|==>` against one already present in `P`. -/
theorem bupd_reclaim_pure_cancel {Prop_ : Type} [L : IpmLogic Prop_]
    {P R Q : Prop_} {φ : Prop}
    (hPull : P = L.sepConj (L.pure φ) R)
    (hRest : L.Entails R (L.bupd Q)) :
    L.Entails P (L.bupd (L.sepConj (L.pure φ) Q)) := by
  rw [hPull]
  exact L.entails_trans (L.sepConj_mono (L.bupd_intro (L.pure φ)) hRest) (L.bupd_sepConj _ _)

/-- Strip a leading `L.emp` inside `|==>`. -/
theorem bupd_reclaim_emp_left {Prop_ : Type} [L : IpmLogic Prop_]
    {P Q : Prop_} (hRest : L.Entails P (L.bupd Q)) :
    L.Entails P (L.bupd (L.sepConj L.emp Q)) := by
  rw [L.emp_sepConj]
  exact hRest

/-- Strip a trailing `L.emp` inside `|==>`. -/
theorem bupd_reclaim_emp_right {Prop_ : Type} [L : IpmLogic Prop_]
    {P Q : Prop_} (hRest : L.Entails P (L.bupd Q)) :
    L.Entails P (L.bupd (L.sepConj Q L.emp)) := by
  rw [IpmLogic.sepConj_emp]
  exact hRest

/-- Close `P ⊢ |==> emp` by affineness. -/
theorem bupd_reclaim_emp {Prop_ : Type} [L : IpmLogic Prop_] (P : Prop_) :
    L.Entails P (L.bupd L.emp) :=
  L.entails_trans (IpmLogic.affine_elim P) (L.bupd_intro L.emp)

/-- Rewrite the right-hand side inside `|==>` along an equality `hEq : Q₁ = Q₂`. -/
theorem bupd_reclaim_rhs_eq {Prop_ : Type} [L : IpmLogic Prop_]
    {P Q₁ Q₂ : Prop_} (hEq : Q₁ = Q₂) (h : L.Entails P (L.bupd Q₁)) :
    L.Entails P (L.bupd Q₂) := by
  rw [← hEq]
  exact h

/-- Reassociate `((A ∗ B) ∗ C)` inside `|==>` to `(A ∗ (B ∗ C))`. -/
theorem bupd_reclaim_rhs_assoc {Prop_ : Type} [L : IpmLogic Prop_]
    {P A B C : Prop_} (h : L.Entails P (L.bupd (L.sepConj A (L.sepConj B C)))) :
    L.Entails P (L.bupd (L.sepConj (L.sepConj A B) C)) := by
  rw [L.sepConj_assoc]
  exact h

/-- Commute `(A ∗ B)` inside `|==>` to `(B ∗ A)`. -/
theorem bupd_reclaim_rhs_comm {Prop_ : Type} [L : IpmLogic Prop_]
    {P A B : Prop_} (h : L.Entails P (L.bupd (L.sepConj B A))) :
    L.Entails P (L.bupd (L.sepConj A B)) := by
  rw [L.sepConj_comm]
  exact h

/-- Close `P ⊢ |==> Q` from a pure entailment `P ⊢ Q`. -/
theorem bupd_reclaim_intro {Prop_ : Type} [L : IpmLogic Prop_]
    {P Q : Prop_} (h : L.Entails P Q) :
    L.Entails P (L.bupd Q) :=
  L.entails_trans h (L.bupd_intro Q)

/-- Cast a `ptsTo` chunk along a definitional or propositional equality `hEq : A = L.ptsTo a .full bs`
before reclaiming it into `|==> L.ptsToUninit a n`. -/
theorem bupd_reclaim_of_eq_ptsTo_len {Prop_ : Type} [L : IpmLogic Prop_]
    {A : Prop_} {addr : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (hEq : A = L.ptsTo addr .full bs) (hLen : bs.length = n) :
    L.Entails A (L.bupd (L.ptsToUninit addr n)) := by
  rw [hEq]
  exact AtomSep.IPM.ptsTo_reclaim_len n hLen

/-- Cast an uninitialized chunk along `hEq : A = L.ptsToUninit a n` before reclaiming. -/
theorem bupd_reclaim_of_eq_uninit {Prop_ : Type} [L : IpmLogic Prop_]
    {A : Prop_} {addr : BitVec 64} {n : Nat}
    (hEq : A = L.ptsToUninit addr n) :
    L.Entails A (L.bupd (L.ptsToUninit addr n)) := by
  rw [hEq]
  exact L.bupd_intro _

/-- Build a 2-chunk pull equality `P = (C₁ ∗ C₂) ∗ R` from pulling `C₁` out of `P` and `C₂` out of `R₁`. -/
theorem sepConj_pull_group_cons {Prop_ : Type} [L : IpmLogic Prop_]
    {P C₁ R₁ C₂ R : Prop_}
    (h₁ : P = L.sepConj C₁ R₁)
    (h₂ : R₁ = L.sepConj C₂ R) :
    P = L.sepConj (L.sepConj C₁ C₂) R := by
  rw [h₁, h₂, L.sepConj_assoc]

/-- Reclaim a pulled `L.ptsToUninit` chunk whose size `total` is larger than needed `n`,
splitting off the leading `n` bytes and leaving the trailing `total - n` bytes in the frame. -/
theorem bupd_reclaim_frame_uninit_prefix {Prop_ : Type} [L : IpmLogic Prop_]
    {P R Q : Prop_} {base : BitVec 64} {total n : Nat}
    (hPull : P = L.sepConj (L.ptsToUninit base total) R)
    (hLe : n ≤ total)
    (hRest : L.Entails (L.sepConj (L.ptsToUninit (base + BitVec.ofNat 64 n) (total - n)) R) (L.bupd Q)) :
    L.Entails P (L.bupd (L.sepConj (L.ptsToUninit base n) Q)) := by
  have hSplit := sepConj_pull_uninit_prefix (L := L) hPull hLe
  exact L.entails_trans hSplit
    (L.entails_trans (L.sepConj_mono (L.bupd_intro _) hRest) (L.bupd_sepConj _ _))

/-- Strip `wpTerm ... (.ret retVars) env` in `.erased` mode to expose `P ⊢ post (envGetList env retVars)`. -/
theorem wpTerm_ret_erased_step {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {blkId : BlockId}
    {jump : BlockId → List Val → Prop_} {post tailPost : List Val → Prop_}
    {retVars : List VarId} {env : List Val} {P : Prop_}
    (h : A.logic.Entails P (post (envGetList env retVars))) :
    A.logic.Entails P (wpTerm A .erased envCtx blkId jump post tailPost (.ret retVars) env) :=
  h

/-- Introduce a left `emp` factor on the RHS of an entailment (`P ⊢ emp ∗ P`). -/
theorem entails_emp_sepConj_self {Prop_ : Type} [L : IpmLogic Prop_] (P : Prop_) :
    L.Entails P (L.sepConj L.emp P) :=
  (L.emp_sepConj P).symm ▸ L.entails_refl P

/-- Convert a propositional equality `P = Q` into an entailment `P ⊢ Q`. -/
theorem entails_of_eq {Prop_ : Type} [L : IpmLogic Prop_] {P Q : Prop_} (h : P = Q) :
    L.Entails P Q :=
  h ▸ L.entails_refl P

/-- Chain two separating-conjunction framing steps: `P ⊢ A ∗ R1` and `R1 ⊢ B ∗ F` yield
`P ⊢ (A ∗ B) ∗ F`. -/
theorem entails_sepConj_frame_step {Prop_ : Type} [L : IpmLogic Prop_]
    {P A R1 B F : Prop_}
    (h1 : L.Entails P (L.sepConj A R1)) (h2 : L.Entails R1 (L.sepConj B F)) :
    L.Entails P (L.sepConj (L.sepConj A B) F) := by
  rw [L.sepConj_assoc]
  exact L.entails_trans h1 (L.sepConj_mono (L.entails_refl A) h2)

end

/-! ## 2. ISA-Neutral MetaM Helpers for `IpmLogic` Matching, Pulling, & Contiguous Reclamation -/

public meta section

open Lean Meta Elab Tactic

/-- Resolved head-constant cache for an `IpmLogic Prop_` instance `L`.
Works identically for polymorphic `L : IpmLogic Prop_` and concrete backends
(e.g. `AtomSep.SepProp`) without importing any backend or unfolding `SepProp`/`interp`. -/
structure IpmOps where
  propTy : Expr
  logic : Expr
  entailsHead? : Option Name
  sepConjHead? : Option Name
  ptsToHead? : Option Name
  ptsToUninitHead? : Option Name
  bupdHead? : Option Name
  pureHead? : Option Name
  empHead? : Option Name
  /-- Concrete backend field expressions extracted from `IpmLogic.mk` without unfolding them
  (`none` when `logic` is a polymorphic `IpmLogic` parameter). -/
  entailsFn? : Option Expr
  empFn? : Option Expr
  pureFn? : Option Expr
  sepConjFn? : Option Expr
  bupdFn? : Option Expr
  ptsToFn? : Option Expr
  ptsToUninitFn? : Option Expr

/-- Inspect the WHNF head constant of a single-step `IpmLogic` projection without touching `SepProp`. -/
def resolveIpmHead (proj : Name) (propTy logic : Expr) (nArgs : Nat) : MetaM (Option Name) := do
  let app := mkApp2 (mkConst proj) propTy logic
  let ty ← inferType app
  let rec go (e ty : Expr) : Nat → MetaM (Option Name)
    | 0 => do
      let e' ← whnfR e
      return e'.getAppFn.constName?
    | k + 1 => do
      let e' ← whnfR e
      let ty' ← whnf ty
      match ty' with
      | .forallE n d b bi =>
        withLocalDecl n bi d fun fv =>
          go (mkApp e' fv) (b.instantiate1 fv) k
      | _ => return e'.getAppFn.constName?
  let res ← go app ty nArgs
  -- If `whnfR` didn't reduce the class projection (instance is semireducible), try one default whnf step.
  if res == some proj then
    let rec goDefault (e ty : Expr) : Nat → MetaM (Option Name)
      | 0 => do
        let e' ← withTransparency .default <| whnf e
        return e'.getAppFn.constName?
      | k + 1 => do
        let e' ← withTransparency .default <| whnf e
        let ty' ← whnf ty
        match ty' with
        | .forallE n d b bi =>
          withLocalDecl n bi d fun fv =>
            goDefault (mkApp e' fv) (b.instantiate1 fv) k
        | _ => return e'.getAppFn.constName?
    goDefault app ty nArgs
  else
    return res

/-- Build an `IpmOps` cache for a given `(propTy, logic)` pair. -/
def mkIpmOps (propTy logic : Expr) : MetaM IpmOps := do
  let logicWhnf ← withTransparency .default <| whnf logic
  let (entailsFn?, empFn?, pureFn?, sepConjFn?, bupdFn?, ptsToFn?, ptsToUninitFn?) :=
    if logicWhnf.isAppOf ``IpmLogic.mk then
      let args := logicWhnf.getAppArgs
      -- `IpmLogic.mk` takes 1 type parameter (`Prop_`) followed by structure fields
      -- `0: Entails`, `1: emp`, `2: pure`, `3: sepConj`, `8: bupd`, `12: ptsTo`, `13: ptsToUninit`.
      if args.size > 14 then
        (some args[1]!, some args[2]!, some args[3]!, some args[4]!,
         some args[9]!, some args[13]!, some args[14]!)
      else
        (none, none, none, none, none, none, none)
    else
      (none, none, none, none, none, none, none)
  let headOf (fn? : Option Expr) (proj : Name) (nArgs : Nat) : MetaM (Option Name) := do
    match fn? with
    | some e =>
      let mut cur := e
      while cur.isLambda do
        cur := cur.bindingBody!
      match cur.getAppFn.constName? with
      | some nm => return some nm
      | none => resolveIpmHead proj propTy logic nArgs
    | none => resolveIpmHead proj propTy logic nArgs
  let entailsHead? ← headOf entailsFn? ``IpmLogic.Entails 2
  let sepConjHead? ← headOf sepConjFn? ``IpmLogic.sepConj 2
  let ptsToHead? ← headOf ptsToFn? ``IpmLogic.ptsTo 3
  let ptsToUninitHead? ← headOf ptsToUninitFn? ``IpmLogic.ptsToUninit 2
  let bupdHead? ← headOf bupdFn? ``IpmLogic.bupd 1
  let pureHead? ← headOf pureFn? ``IpmLogic.pure 1
  let empHead? ← headOf empFn? ``IpmLogic.emp 0
  return {
    propTy, logic,
    entailsHead?, sepConjHead?, ptsToHead?, ptsToUninitHead?, bupdHead?, pureHead?, empHead?,
    entailsFn?, empFn?, pureFn?, sepConjFn?, bupdFn?, ptsToFn?, ptsToUninitFn?
  }

/-- Replace `IpmLogic.{Entails,emp,pure,sepConj,bupd,ptsTo,ptsToUninit}` applications with the
concrete backend's native field expressions (e.g. `AtomSep.*`) so downstream tactics such as
`sep_perm` and concrete notation (`⊢`, `∗`, `|==>`) work seamlessly. No-op for polymorphic `L`. -/
partial def denormalizeIpmExpr (ops : IpmOps) (e : Expr) : MetaM Expr := do
  if ops.entailsFn?.isNone then return e
  let e := (← instantiateMVars e).consumeMData
  match e with
  | .forallE n d b bi =>
    withLocalDecl n bi d fun fv => do
      let bInst := b.instantiate1 fv
      let b' ← denormalizeIpmExpr ops bInst
      if b' == bInst then return e
      mkForallFVars #[fv] b'
  | _ =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    let isProj (nm : Name) (idx : Nat) : Bool :=
      match fn with
      | .const c _ => c == nm
      | .proj ``IpmLogic i _ => i == idx
      | _ => false
    if isProj ``IpmLogic.Entails 0 && args.size ≥ 2 then
      if let some f := ops.entailsFn? then
        let p ← denormalizeIpmExpr ops args[args.size - 2]!
        let q ← denormalizeIpmExpr ops args[args.size - 1]!
        return f.beta #[p, q]
    if isProj ``IpmLogic.sepConj 3 && args.size ≥ 2 then
      if let some f := ops.sepConjFn? then
        let a ← denormalizeIpmExpr ops args[args.size - 2]!
        let b ← denormalizeIpmExpr ops args[args.size - 1]!
        return f.beta #[a, b]
    if isProj ``IpmLogic.bupd 8 && args.size ≥ 1 then
      if let some f := ops.bupdFn? then
        let a ← denormalizeIpmExpr ops args[args.size - 1]!
        return f.beta #[a]
    if isProj ``IpmLogic.pure 2 && args.size ≥ 1 then
      if let some f := ops.pureFn? then
        return f.beta #[args[args.size - 1]!]
    if isProj ``IpmLogic.emp 1 then
      if let some f := ops.empFn? then
        return f
    if isProj ``IpmLogic.ptsTo 12 && args.size ≥ 3 then
      if let some f := ops.ptsToFn? then
        return f.beta #[args[args.size - 3]!, args[args.size - 2]!, args[args.size - 1]!]
    if isProj ``IpmLogic.ptsToUninit 13 && args.size ≥ 2 then
      if let some f := ops.ptsToUninitFn? then
        return f.beta #[args[args.size - 2]!, args[args.size - 1]!]
    -- Also descend into concrete `Entails`/`sepConj`/`bupd` containers in case an `IpmLogic.*`
    -- node sits inside them.
    if ops.entailsHead?.isSome && fn.constName? == ops.entailsHead? && args.size ≥ 2 then
      let p0 := args[args.size - 2]!
      let q0 := args[args.size - 1]!
      let p ← denormalizeIpmExpr ops p0
      let q ← denormalizeIpmExpr ops q0
      if p == p0 && q == q0 then return e
      return mkAppN fn ((args.set! (args.size - 2) p).set! (args.size - 1) q)
    if ops.sepConjHead?.isSome && fn.constName? == ops.sepConjHead? && args.size ≥ 2 then
      let a0 := args[args.size - 2]!
      let b0 := args[args.size - 1]!
      let a ← denormalizeIpmExpr ops a0
      let b ← denormalizeIpmExpr ops b0
      if a == a0 && b == b0 then return e
      return mkAppN fn ((args.set! (args.size - 2) a).set! (args.size - 1) b)
    if ops.bupdHead?.isSome && fn.constName? == ops.bupdHead? && args.size ≥ 1 then
      let a0 := args[args.size - 1]!
      let a ← denormalizeIpmExpr ops a0
      if a == a0 then return e
      return mkAppN fn (args.set! (args.size - 1) a)
    return e

/-- Rewrite concrete `IpmLogic.*` heads in `g`'s target back to native backend constants via
`replaceTargetDefEq`. No-op for polymorphic `IpmLogic` goals. -/
def denormalizeGoal (ops : IpmOps) (g : MVarId) : MetaM MVarId := do
  if ops.entailsFn?.isNone then return g
  g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let ty' ← denormalizeIpmExpr ops ty
    if ty' == ty then return g
    if ← withTransparency .default <| isDefEq ty ty' then
      withTransparency .default <| g.replaceTargetDefEq ty'
    else
      return g

/-- Extract `(archExpr, propTy)` if `rhs` has a V4 WP head (`wpOp`, `wpOps`, `wpTerm`,
`wpBlockFuel`, `wpBlockTerm`, `wpFn`, `wpFnTerm`). -/
def extractArchFromWp? (rhs : Expr) : Option (Expr × Expr) :=
  let rhs := rhs.consumeMData
  let fn := rhs.getAppFn
  let args := rhs.getAppArgs
  match fn.constName? with
  | some ``ProofLib.V4.wpOp
  | some ``ProofLib.V4.wpOps
  | some ``ProofLib.V4.wpTerm
  | some ``ProofLib.V4.wpBlockFuel
  | some ``ProofLib.V4.wpBlockStep
  | some ``ProofLib.V4.wpBlockTerm
  | some ``ProofLib.V4.wpFn
  | some ``ProofLib.V4.wpFnTerm =>
    if args.size ≥ 2 then some (args[1]!, args[0]!) else none
  | _ => none

/-- Extract `(IpmOps, lhs, rhs)` from an entailment goal `G`, supporting both polymorphic
`IpmLogic.Entails P Q` (including raw `Expr.proj`) and concrete backend entailment `P ⊢ Q`.
Strips leading `Expr.mdata` wrappers (such as those attached by `have` / `show` in tactic mode). -/
def extractIpmEntails? (goal : Expr) : MetaM (Option (IpmOps × Expr × Expr)) := do
  let g := (← instantiateMVars goal).consumeMData
  let fn := g.getAppFn
  let args := g.getAppArgs
  if fn.constName? == some ``IpmLogic.Entails && args.size == 4 then
    let ops ← mkIpmOps args[0]! args[1]!
    return some (ops, args[2]!.consumeMData, args[3]!.consumeMData)
  match fn with
  | .proj ``IpmLogic 0 logic =>
    if args.size == 2 then
      let logicTy ← inferType logic
      let logicTy' ← whnfR logicTy
      if logicTy'.isAppOfArity ``IpmLogic 1 then
        let ops ← mkIpmOps logicTy'.getAppArgs[0]! logic
        return some (ops, args[0]!.consumeMData, args[1]!.consumeMData)
  | _ => pure ()
  -- Concrete backend entailment: last two arguments are `(P, Q)` of the same `propTy : Type`.
  if args.size ≥ 2 then
    let lhs := args[args.size - 2]!.consumeMData
    let rhs := args[args.size - 1]!.consumeMData
    let lhsTy ← inferType lhs
    let rhsTy ← inferType rhs
    if ← isDefEq lhsTy rhsTy then
      -- Prefer `A.logic` directly when RHS is a V4 WP expression; otherwise synthesize `IpmLogic`.
      let logic? : Option Expr ←
        match extractArchFromWp? rhs with
        | some (arch, propTy) =>
          if ← isDefEq propTy lhsTy then
            pure (some (mkApp2 (mkConst ``ProofLib.V4.V4Arch.logic) propTy arch))
          else
            synthInstance? (mkApp (mkConst ``IpmLogic) lhsTy)
        | none => synthInstance? (mkApp (mkConst ``IpmLogic) lhsTy)
      match logic? with
      | some logic =>
        let expected := mkApp4 (mkConst ``IpmLogic.Entails) lhsTy logic lhs rhs
        if ← withTransparency .default <| isDefEq g expected then
          let ops ← mkIpmOps lhsTy logic
          return some (ops, lhs, rhs)
      | none => pure ()
  return none

/-- Denormalize all remaining goals back to their concrete backend heads (peeking through
leading `∀` binders). -/
def denormalizeCurrentGoals : TacticM Unit := do
  let gs ← getGoals
  let gs' ← gs.mapM fun g => do
    let gType ← g.withContext <| instantiateMVars (← g.getType)
    let ops? ← g.withContext <| forallTelescope gType fun _ body => do
      match ← extractIpmEntails? body with
      | some (ops, _, _) => pure (some ops)
      | none => pure none
    match ops? with
    | some ops => denormalizeGoal ops g
    | none => pure g
  setGoals gs'

/-- Syntactic head check matching an `IpmLogic` projection constant, its raw `Expr.proj` index,
or the resolved backend constant. -/
def matchesHead (opsHead? : Option Name) (ipmProj : Name) (projIdx : Nat) (e : Expr) : Bool :=
  match e.consumeMData.getAppFn with
  | .const n _ => n == ipmProj || opsHead? == some n
  | .proj ``IpmLogic idx _ => idx == projIdx
  | _ => false

/-- Match a separating conjunction `A ∗ B` in `ops`. -/
def matchSepConj? (ops : IpmOps) (e : Expr) : Option (Expr × Expr) :=
  let e := e.consumeMData
  let args := e.getAppArgs
  if matchesHead ops.sepConjHead? ``IpmLogic.sepConj 3 e && args.size ≥ 2 then
    some (args[args.size - 2]!.consumeMData, args[args.size - 1]!.consumeMData)
  else
    none

/-- Match a basic update modality `|==> Q` in `ops`. -/
def matchBupd? (ops : IpmOps) (e : Expr) : Option Expr :=
  let e := e.consumeMData
  let args := e.getAppArgs
  if matchesHead ops.bupdHead? ``IpmLogic.bupd 8 e && args.size ≥ 1 then
    some args[args.size - 1]!.consumeMData
  else
    none

/-- Match a pure proposition `⌜φ⌝` in `ops`. -/
def matchPure? (ops : IpmOps) (e : Expr) : Option Expr :=
  let e := e.consumeMData
  let args := e.getAppArgs
  if matchesHead ops.pureHead? ``IpmLogic.pure 2 e && args.size ≥ 1 then
    some args[args.size - 1]!.consumeMData
  else
    none

/-- Match `emp` in `ops`. -/
def isEmp (ops : IpmOps) (e : Expr) : Bool :=
  matchesHead ops.empHead? ``IpmLogic.emp 1 e

/-- Match `wpWritable L addr n`. -/
def matchWpWritable? (e : Expr) : Option (Expr × Expr) :=
  let e := e.consumeMData
  let fn := e.getAppFn
  let args := e.getAppArgs
  if fn.constName? == some ``ProofLib.V4.wpWritable && args.size == 4 then
    some (args[2]!, args[3]!)
  else
    none

/-- Safely unfold a scalar `ptsToU*` wrapper (never touching `SepProp`, `interp`, or `wp*`). -/
def unfoldScalarPtsTo? (e : Expr) : MetaM (Option Expr) := do
  let e := e.consumeMData
  -- First try reducible-only WHNF (handles `AtomSep.IPM.ptsToU*G`).
  let eR ← whnfR e
  if eR != e then
    return some eR.consumeMData
  match e.getAppFn.constName? with
  | some n =>
    let base := n.getString!
    if base.startsWith "ptsToU" && !base.startsWith "ptsToUninit" then
      return (← unfoldDefinition? e).map (·.consumeMData)
    else
      return none
  | none => return none

/-- Match `ptsTo addr dq bs` (including scalar `ptsToU*` wrappers).
Returns `(addr, dq, bs, wasUnfolded)`. -/
def matchPtsTo? (ops : IpmOps) (e : Expr) : MetaM (Option (Expr × Expr × Expr × Bool)) := do
  let e := e.consumeMData
  let checkDirect (x : Expr) (unfolded : Bool) : Option (Expr × Expr × Expr × Bool) :=
    let x := x.consumeMData
    let args := x.getAppArgs
    if matchesHead ops.ptsToHead? ``IpmLogic.ptsTo 12 x && args.size ≥ 3 then
      some (args[args.size - 3]!, args[args.size - 2]!, args[args.size - 1]!, unfolded)
    else
      none
  if let some r := checkDirect e false then
    return some r
  if let some e' ← unfoldScalarPtsTo? e then
    return checkDirect e' true
  return none

/-- Match `ptsToUninit addr n`. -/
def matchPtsToUninit? (ops : IpmOps) (e : Expr) : Option (Expr × Expr) :=
  let e := e.consumeMData
  let args := e.getAppArgs
  if matchesHead ops.ptsToUninitHead? ``IpmLogic.ptsToUninit 13 e && args.size ≥ 2 then
    some (args[args.size - 2]!, args[args.size - 1]!)
  else
    none

/-- Introduce any leading `let`-bindings on the current goal into the local context. -/
def introLeadingLets : TacticM Unit := do
  for _ in [:32] do
    let g ← getMainGoal
    let gType := (← g.withContext <| instantiateMVars (← g.getType)).consumeMData
    if gType.isLet then
      let (_, g') ← g.intro1P
      replaceMainGoal [g']
    else
      break

/-- Normalize a concrete backend entailment goal (`P ⊢ Q`) to the definitionally equal
`IpmLogic.Entails (self := L) P Q` form so polymorphic V4 lemmas unify without stuck projections. -/
def normalizeGoalToIpmEntails : TacticM (Option (IpmOps × Expr × Expr)) := do
  let g ← getMainGoal
  let gType ← g.withContext <| instantiateMVars (← g.getType)
  let some (ops, lhs, rhs) ← g.withContext <| extractIpmEntails? gType | return none
  if gType.isMData || gType.getAppFn.constName? != some ``IpmLogic.Entails then
    let ipmGoal := mkApp4 (mkConst ``IpmLogic.Entails) ops.propTy ops.logic lhs rhs
    let g' ← g.withContext <| g.replaceTargetDefEq ipmGoal
    replaceMainGoal [g']
  return some (ops, lhs, rhs)

/-- Check if an expression is `AtomSep.Dfrac.full` (handling both unexpanded `.full` and reduced `.own 1`). -/
def isDfracFull (dq : Expr) : MetaM Bool := do
  if dq.getAppFn.constName? == some ``AtomSep.Dfrac.full then
    return true
  withTransparency .default <| isDefEq dq (mkConst ``AtomSep.Dfrac.full)

/-- Build a proof of `e = L.sepConj target rest` by pulling the first atom satisfying `pred`
out of a `sepConj` tree `e`. Uses `Frame.lean`'s `sepConj_pull_*` lemmas in `O(depth)` time. -/
partial def buildSepPullBy? (ops : IpmOps) (e : Expr) (pred : Expr → MetaM Bool) :
    MetaM (Option (Expr × Expr × Expr)) := do
  -- Returns `(target, rest, eqProof : e = L.sepConj target rest)`.
  if ← pred e then
    let emp := mkApp2 (mkConst ``IpmLogic.emp) ops.propTy ops.logic
    let pf := mkApp3 (mkConst ``sepConj_pull_here) ops.propTy ops.logic e
    return some (e, emp, pf)
  match matchSepConj? ops e with
  | some (a, b) =>
    if ← pred a then
      let pf := mkApp4 (mkConst ``sepConj_pull_left_atom) ops.propTy ops.logic a b
      return some (a, b, pf)
    if ← pred b then
      let pf := mkApp4 (mkConst ``sepConj_pull_right_atom) ops.propTy ops.logic a b
      return some (b, a, pf)
    if let some (t, r, hA) ← buildSepPullBy? ops a pred then
      let rest := mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic r b
      let pf := mkApp7 (mkConst ``sepConj_pull_left_eq) ops.propTy ops.logic a t r b hA
      return some (t, rest, pf)
    if let some (t, r, hB) ← buildSepPullBy? ops b pred then
      let rest := mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic a r
      let pf := mkApp7 (mkConst ``sepConj_pull_right_eq) ops.propTy ops.logic a b t r hB
      return some (t, rest, pf)
    return none
  | none => return none

/-- Pull a specific atom `target` (matched by `isDefEq` at reducible transparency) out of `e`. -/
def buildSepPullExact? (ops : IpmOps) (e target : Expr) : MetaM (Option (Expr × Expr)) := do
  match ← buildSepPullBy? ops e (fun atom => withTransparency .reducible <| isDefEq atom target) with
  | some (_, rest, pf) => return some (rest, pf)
  | none => return none

/-- Flatten a `sepConj` tree into its list of leaf atoms (preserving left-to-right order). -/
partial def flattenSepConj (ops : IpmOps) (e : Expr) : Array Expr :=
  match matchSepConj? ops e with
  | some (a, b) => flattenSepConj ops a ++ flattenSepConj ops b
  | none => #[e]

/-- Evaluate a closed `Nat` expression to a concrete `Nat` literal if possible (handling `Nat.add` /
`HAdd.hAdd`, `Nat.mul` / `HMul.hMul`, `Nat.sub` / `HSub.hSub`, `Nat.succ`, `MemW.bytes`,
`AllocaSlot.size`, and closed `Fact.resolveAlias` / `VarId` expressions via default-transparency
`whnf` fallback). -/
private partial def evalNatLitAux (e : Expr) (allowWhnf : Bool) : MetaM (Option Nat) := do
  let e := e.consumeMData
  if let some n := e.rawNatLit? then
    return some n
  let e ← whnfR e
  let e := e.consumeMData
  if let some n := e.nat? then
    return some n
  if let some n := e.rawNatLit? then
    return some n
  match e.getAppFn.constName?, e.getAppArgs with
  | some ``OfNat.ofNat, #[_, n, _] =>
    evalNatLitAux n allowWhnf
  | some ``Nat.zero, #[] =>
    return some 0
  | some ``Nat.succ, #[a] =>
    return (← evalNatLitAux a true).map (· + 1)
  | some ``Nat.add, #[a, b] =>
    match ← evalNatLitAux a true, ← evalNatLitAux b true with
    | some na, some nb => return some (na + nb)
    | _, _ => return none
  | some ``HAdd.hAdd, #[_, _, _, _, a, b] =>
    match ← evalNatLitAux a true, ← evalNatLitAux b true with
    | some na, some nb => return some (na + nb)
    | _, _ => return none
  | some ``Nat.mul, #[a, b] =>
    match ← evalNatLitAux a true, ← evalNatLitAux b true with
    | some na, some nb => return some (na * nb)
    | _, _ => return none
  | some ``HMul.hMul, #[_, _, _, _, a, b] =>
    match ← evalNatLitAux a true, ← evalNatLitAux b true with
    | some na, some nb => return some (na * nb)
    | _, _ => return none
  | some ``Nat.sub, #[a, b] =>
    match ← evalNatLitAux a true, ← evalNatLitAux b true with
    | some na, some nb => return some (na - nb)
    | _, _ => return none
  | some ``HSub.hSub, #[_, _, _, _, a, b] =>
    match ← evalNatLitAux a true, ← evalNatLitAux b true with
    | some na, some nb => return some (na - nb)
    | _, _ => return none
  | some ``ProofLib.V4.MemW.bytes, #[w] =>
    let w' ← whnfR w
    match w'.getAppFn.constName? with
    | some ``ProofLib.V4.MemW.w8 => return some 1
    | some ``ProofLib.V4.MemW.w16 => return some 2
    | some ``ProofLib.V4.MemW.w32 => return some 4
    | some ``ProofLib.V4.MemW.w64 => return some 8
    | some ``ProofLib.V4.MemW.w128 => return some 16
    | _ => return none
  | some ``ProofLib.V4.AllocaSlot.size, #[slot] =>
    let slot' ← whnf slot
    if slot'.isAppOfArity ``ProofLib.V4.AllocaSlot.mk 2 then
      evalNatLitAux slot'.getAppArgs[0]! true
    else
      return none
  | _, _ =>
    if allowWhnf then
      let e' := (← withTransparency .default <| whnf e).consumeMData
      if e' != e then
        return ← evalNatLitAux e' false
    return none

/-- Evaluate a closed `Nat` expression to a concrete `Nat` literal if possible. -/
def evalNatLit? (e : Expr) : MetaM (Option Nat) :=
  evalNatLitAux e true

/-- Evaluate a `BitVec 64` constant offset expression (e.g., `8#64`, `BitVec.ofNat 64 16`,
`BitVec.ofInt 64 16`, `0#64`). -/
partial def evalBv64Lit? (e : Expr) : MetaM (Option Nat) := do
  let e := (← whnfR e.consumeMData).consumeMData
  match e.getAppFn.constName?, e.getAppArgs with
  | some ``BitVec.ofNat, #[_, n] => evalNatLit? n
  | some ``BitVec.ofInt, #[_, i] =>
    let i' := (← whnfR i.consumeMData).consumeMData
    match i'.getAppFn.constName?, i'.getAppArgs with
    | some ``Int.ofNat, #[n] => evalNatLit? n
    | some ``OfNat.ofNat, #[_, n, _] => evalNatLit? n
    | _, _ => return none
  | some ``OfNat.ofNat, #[_, n, _] => evalNatLit? n
  | some ``HAdd.hAdd, #[_, _, _, _, a, b] =>
    match ← evalBv64Lit? a, ← evalBv64Lit? b with
    | some na, some nb => return some ((na + nb) % (2 ^ 64))
    | _, _ => return none
  | _, _ => return none

/-- Parse `addr` as `base + off` (with concrete `off : Nat`), checking `isDefEq` on `base`
and nested additions `(base + k₁) + k₂`. -/
partial def parseBaseOffset? (base addr : Expr) : MetaM (Option Nat) := do
  let addr := (← whnfR addr.consumeMData).consumeMData
  let base := base.consumeMData
  if ← withTransparency .reducible <| isDefEq addr base then
    return some 0
  match addr.getAppFn.constName?, addr.getAppArgs with
  | some ``HAdd.hAdd, #[_, _, _, _, a, b] =>
    if let some offB ← evalBv64Lit? b then
      if let some offA ← parseBaseOffset? base a then
        return some (offA + offB)
    if let some offA ← evalBv64Lit? a then
      if let some offB ← parseBaseOffset? base b then
        return some (offA + offB)
    return none
  | _, _ => return none

/-- Extract a symbolic or concrete `Nat` expression `n` from a `BitVec 64` offset expression
(`BitVec.ofNat 64 n`, `k#64`, `BitVec.ofInt 64 (Int.ofNat n)`, or sums thereof). -/
partial def extractBv64NatOffset? (e : Expr) : MetaM (Option Expr) := do
  if let some k ← evalBv64Lit? e then
    return some (mkNatLit k)
  let e := (← whnfR e.consumeMData).consumeMData
  match e.getAppFn.constName?, e.getAppArgs with
  | some ``BitVec.ofNat, #[w, n] =>
    if (← evalNatLit? w) == some 64 then return some n.consumeMData
    return none
  | some ``BitVec.ofInt, #[w, i] =>
    if (← evalNatLit? w) == some 64 then
      let i' := (← whnfR i.consumeMData).consumeMData
      if i'.isAppOfArity ``Int.ofNat 1 then
        return some i'.getAppArgs[0]!.consumeMData
    return none
  | some ``HAdd.hAdd, #[_, _, _, _, a, b] =>
    match ← extractBv64NatOffset? a, ← extractBv64NatOffset? b with
    | some na, some nb =>
      let naLit ← evalNatLit? na
      let nbLit ← evalNatLit? nb
      match naLit, nbLit with
      | some 0, _ => return some nb
      | _, some 0 => return some na
      | some x, some y => return some (mkNatLit (x + y))
      | _, _ => return some (← mkAppM ``HAdd.hAdd #[na, nb])
    | _, _ => return none
  | _, _ => return none

/-- Parse `addr` as `base + BitVec.ofNat 64 idxExpr`, supporting both concrete literals and
symbolic `Nat` index expressions (e.g. `buf + BitVec.ofNat 64 off` or `dt + BitVec.ofNat 64 (2 * i)`). -/
partial def parseBaseSymOffset? (base addr : Expr) : MetaM (Option Expr) := do
  if let some k ← parseBaseOffset? base addr then
    return some (mkNatLit k)
  let addr := (← whnfR addr.consumeMData).consumeMData
  let base := base.consumeMData
  if ← withTransparency .reducible <| isDefEq addr base then
    return some (mkNatLit 0)
  match addr.getAppFn.constName?, addr.getAppArgs with
  | some ``HAdd.hAdd, #[_, _, _, _, a, b] =>
    let combine (x y : Expr) : MetaM Expr := do
      match ← evalNatLit? x, ← evalNatLit? y with
      | some 0, _ => return y
      | _, some 0 => return x
      | some nx, some ny => return mkNatLit (nx + ny)
      | _, _ => mkAppM ``HAdd.hAdd #[x, y]
    if let some offB ← extractBv64NatOffset? b then
      if let some offA ← parseBaseSymOffset? base a then
        return some (← combine offA offB)
    if let some offA ← extractBv64NatOffset? a then
      if let some offB ← parseBaseSymOffset? base b then
        return some (← combine offA offB)
    return none
  | _, _ => return none

/-- Run a tactic speculatively on `mvarId`, suppressing any error messages if it fails or leaves
unsolved goals, and never accepting error-recovered `sorry` proofs. -/
def tryRunTacticSilent (mvarId : MVarId) (tac : Syntax) : MetaM Bool := do
  let savedMsgs ← Core.getMessageLog
  let savedLen := savedMsgs.toList.length
  let savedState ← saveState
  try
    let goals ← Elab.Term.TermElabM.run' (Elab.Tactic.run mvarId (Elab.Tactic.evalTactic tac))
    let newMsgs ← Core.getMessageLog
    let val ← instantiateMVars (mkMVar mvarId)
    if goals.isEmpty && newMsgs.toList.length == savedLen && !val.hasSorry then
      return true
    else
      restoreState savedState
      Core.setMessageLog savedMsgs
      return false
  catch _ =>
    restoreState savedState
    Core.setMessageLog savedMsgs
    return false

/-- Determine the byte length of a `List (BitVec 8)` expression `bs`, returning
`(lenNat, lenProof : bs.length = lenNat)` when statically derivable or present in local hypotheses. -/
partial def inferByteListLen? (bs : Expr) : MetaM (Option (Nat × Expr)) := do
  let bsR ← whnfR bs
  -- Check `Val.encodeLE w v`
  if bsR.isAppOfArity ``ProofLib.V4.Val.encodeLE 2 then
    let w := bsR.getAppArgs[0]!
    let v := bsR.getAppArgs[1]!
    if let some n ← evalNatLit? (mkApp (mkConst ``ProofLib.V4.MemW.bytes) w) then
      let pf := mkApp2 (mkConst ``ProofLib.V4.Val.encodeLE_length) w v
      -- Ensure `w.bytes = n` holds by rfl
      return some (n, pf)
  -- Check `AsmCore.leBytes{16,32,64,128}` or any `leBytes*` with 1 arg
  match bsR.getAppFn.constName?, bsR.getAppArgs with
  | some ``List.nil, _ =>
    let pf ← mkEqRefl (mkNatLit 0)
    return some (0, pf)
  | some ``List.cons, #[_, _, tl] =>
    if let some (nTl, pfTl) ← inferByteListLen? tl then
      let n := nTl + 1
      let lhs := mkApp2 (mkConst ``List.length [0]) (mkApp (mkConst ``BitVec) (mkNatLit 8)) bs
      let ty ← mkEq lhs (mkNatLit n)
      -- Try `rfl` first (covers concrete byte list literals `[b0, b1, ...]`).
      if ← isDefEq lhs (mkNatLit n) then
        return some (n, ← mkEqRefl (mkNatLit n))
      -- Otherwise prove via `congrArg Nat.succ pfTl`
      let pf ← mkAppM ``congrArg #[mkConst ``Nat.succ, pfTl]
      if ← isDefEq (← inferType pf) ty then
        return some (n, pf)
  | some ``HAppend.hAppend, #[_, _, _, _, a, b] =>
    if let some (na, pfa) ← inferByteListLen? a then
      if let some (nb, pfb) ← inferByteListLen? b then
        let n := na + nb
        let hApp ← mkAppM ``List.length_append #[a, b]
        let hCongr ← mkCongr (← mkCongrArg (mkConst ``Nat.add) pfa) pfb
        let pf ← mkEqTrans hApp hCongr
        let lhs := mkApp2 (mkConst ``List.length [0]) (mkApp (mkConst ``BitVec) (mkNatLit 8)) bs
        let ty ← mkEq lhs (mkNatLit n)
        if ← isDefEq (← inferType pf) ty then
          return some (n, pf)
  | some name, #[_] =>
    let s := name.getString!
    let k? : Option Nat :=
      if s == "leBytes16" then some 2
      else if s == "leBytes32" then some 4
      else if s == "leBytes64" then some 8
      else if s == "leBytes128" then some 16
      else none
    if let some k := k? then
      let lhs := mkApp2 (mkConst ``List.length [0]) (mkApp (mkConst ``BitVec) (mkNatLit 8)) bs
      if ← withTransparency .default <| isDefEq lhs (mkNatLit k) then
        return some (k, ← mkEqRefl (mkNatLit k))
      let ty ← mkEq lhs (mkNatLit k)
      let mv ← mkFreshExprMVar ty
      if ← tryRunTacticSilent mv.mvarId! (← `(tactic| simp)) then
        return some (k, ← instantiateMVars mv)
  | _, _ => pure ()
  -- Finally, scan local context for `h : bs.length = k`.
  let lctx ← getLCtx
  let bsLenExpr := mkApp2 (mkConst ``List.length [0]) (mkApp (mkConst ``BitVec) (mkNatLit 8)) bs
  for decl in lctx do
    if decl.isImplementationDetail then continue
    let ty ← instantiateMVars decl.type
    match ty.eq? with
    | some (_, lhs, rhs) =>
      if ← withTransparency .reducible <| isDefEq lhs bsLenExpr then
        if let some n ← evalNatLit? rhs then
          let targetTy ← mkEq bsLenExpr (mkNatLit n)
          if ← isDefEq ty targetTy then
            return some (n, decl.toExpr)
    | none => pure ()
  return none

/-- Prove a simple BitVec 64 address equality `a2 = a1 + BitVec.ofNat 64 n1` (used when merging
contiguous chunks). Tries `rfl` first, then `simp [BitVec.add_assoc]` and `bv_omega` silently. -/
def proveBv64AddrEq? (a2 a1 : Expr) (n1 : Nat) : MetaM (Option Expr) := do
  let rhs ← mkAppM ``HAdd.hAdd #[a1, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit n1)]
  let ty ← mkEq a2 rhs
  if ← isDefEq a2 rhs then
    return some (← mkEqRefl a2)
  let mv ← mkFreshExprMVar ty
  if ← tryRunTacticSilent mv.mvarId! (← `(tactic| simp only [BitVec.add_assoc, BitVec.add_zero, BitVec.zero_add]; rfl)) then
    return some (← instantiateMVars mv)
  if ← tryRunTacticSilent mv.mvarId! (← `(tactic| bv_omega)) then
    return some (← instantiateMVars mv)
  return none

/-- Prove `n1 + n2 = total` for concrete `Nat`s (or via `omega` silently). -/
def proveNatSumEq? (n1 n2 total : Expr) : MetaM (Option Expr) := do
  let lhs ← mkAppM ``HAdd.hAdd #[n1, n2]
  let ty ← mkEq lhs total
  if ← isDefEq lhs total then
    return some (← mkEqRefl total)
  let mv ← mkFreshExprMVar ty
  if ← tryRunTacticSilent mv.mvarId! (← `(tactic| omega)) then
    return some (← instantiateMVars mv)
  return none

/-- A candidate memory chunk discovered on the LHS of an entailment. -/
structure ReclaimChunk where
  atom : Expr
  addr : Expr
  off : Nat
  len : Nat
  reclaimPf : Expr -- Proof of `L.Entails atom (L.bupd (L.ptsToUninit addr len))`
  deriving Inhabited

/-- Collect all reclaimable chunks (`ptsTo .full` and `ptsToUninit`) in `lhs` that sit at a
known constant offset from `base`. -/
def collectReclaimChunks (ops : IpmOps) (lhs base : Expr) : MetaM (Array ReclaimChunk) := do
  let atoms := flattenSepConj ops lhs
  let mut chunks : Array ReclaimChunk := #[]
  for atom in atoms do
    if let some (addr, lenExpr) := matchPtsToUninit? ops atom then
      if let some off ← parseBaseOffset? base addr then
        if let some len ← evalNatLit? lenExpr then
          let pf := mkApp4 (mkConst ``bupd_reclaim_uninit) ops.propTy ops.logic addr (mkNatLit len)
          -- Ensure `pf` typechecks against `atom` (in case `lenExpr` isn't literally `mkNatLit len`).
          let targetTy := mkApp4 (mkConst ``IpmLogic.Entails) ops.propTy ops.logic atom
            (mkApp3 (mkConst ``IpmLogic.bupd) ops.propTy ops.logic
              (mkApp4 (mkConst ``IpmLogic.ptsToUninit) ops.propTy ops.logic addr (mkNatLit len)))
          if ← isDefEq (← inferType pf) targetTy then
            chunks := chunks.push { atom, addr, off, len, reclaimPf := pf }
          else
            let eqTy ← mkEq atom (mkApp4 (mkConst ``IpmLogic.ptsToUninit) ops.propTy ops.logic addr (mkNatLit len))
            let mv ← mkFreshExprMVar eqTy
            if ← tryRunTacticSilent mv.mvarId! (← `(tactic| congr 1; omega)) then
              let pf' := mkApp6 (mkConst ``bupd_reclaim_of_eq_uninit)
                ops.propTy ops.logic atom addr (mkNatLit len) (← instantiateMVars mv)
              chunks := chunks.push { atom, addr, off, len, reclaimPf := pf' }
    else if let some (addr, dq, bs, unfolded) ← matchPtsTo? ops atom then
      if ← isDfracFull dq then
        if let some off ← parseBaseOffset? base addr then
          if let some (len, lenPf) ← inferByteListLen? bs then
            let pf ←
              if unfolded then
                let eqPf ← mkEqRefl atom
                pure (mkApp8 (mkConst ``bupd_reclaim_of_eq_ptsTo_len)
                  ops.propTy ops.logic atom addr bs (mkNatLit len) eqPf lenPf)
              else
                pure (mkApp6 (mkConst ``bupd_reclaim_ptsTo_len)
                  ops.propTy ops.logic addr bs (mkNatLit len) lenPf)
            chunks := chunks.push { atom, addr, off, len, reclaimPf := pf }
  return chunks

/-- Greedily select an ordered contiguous cover of `[0, total)` from `chunks`. -/
def selectContiguousCover (chunks : Array ReclaimChunk) (total : Nat) : Option (Array ReclaimChunk) := Id.run do
  let mut used : Array Bool := Array.replicate chunks.size false
  let mut selected : Array ReclaimChunk := #[]
  let mut cur : Nat := 0
  while cur < total do
    let mut bestIdx? : Option Nat := none
    let mut bestLen : Nat := 0
    for i in [:chunks.size] do
      if !used[i]! then
        let c := chunks[i]!
        if c.off == cur && c.len > 0 && cur + c.len ≤ total then
          if c.len > bestLen then
            bestIdx? := some i
            bestLen := c.len
    match bestIdx? with
    | some i =>
      used := used.set! i true
      selected := selected.push chunks[i]!
      cur := cur + chunks[i]!.len
    | none => return none
  return some selected

/-- Build `(C, R, hPull : lhs = L.sepConj C R, hRec : L.Entails C (L.bupd (L.ptsToUninit base total)))`
for a contiguous cover of `[base, base + total)` found inside `lhs`. -/
def buildContiguousReclaim? (ops : IpmOps) (lhs base totalExpr : Expr) :
    MetaM (Option (Expr × Expr × Expr × Expr)) := do
  let some total ← evalNatLit? totalExpr | return none
  if total == 0 then
    let emp := mkApp2 (mkConst ``IpmLogic.emp) ops.propTy ops.logic
    let hPull := mkApp3 (mkConst ``IpmLogic.emp_sepConj) ops.propTy ops.logic lhs
    let hPullSymm ← mkEqSymm hPull
    let hRec := mkApp3 (mkConst ``bupd_reclaim_zero) ops.propTy ops.logic base
    return some (emp, lhs, hPullSymm, hRec)
  let chunks ← collectReclaimChunks ops lhs base
  let some cover := selectContiguousCover chunks total | return none
  if cover.isEmpty then return none
  -- Pull the selected chunks out of `lhs` in order: `lhs = (c₀ ∗ ... ∗ cₖ) ∗ R`.
  let first := cover[0]!
  let some (rest0, pull0) ← buildSepPullExact? ops lhs first.atom | return none
  let mut curC : Expr := first.atom
  let mut curR : Expr := rest0
  let mut curPull : Expr := pull0
  let mut curRec : Expr := first.reclaimPf
  let mut curLen : Nat := first.len
  for i in [1:cover.size] do
    let c := cover[i]!
    let some (nextR, pullStep) ← buildSepPullExact? ops curR c.atom | return none
    let nextPull := mkApp9 (mkConst ``sepConj_pull_group_cons)
      ops.propTy ops.logic lhs curC curR c.atom nextR curPull pullStep
    let some hAddr ← proveBv64AddrEq? c.addr first.addr curLen | return none
    let nextLen := curLen + c.len
    let some hSum ← proveNatSumEq? (mkNatLit curLen) (mkNatLit c.len) (mkNatLit nextLen) | return none
    let nextRec := mkAppN (mkConst ``bupd_reclaim_merge)
      #[ops.propTy, ops.logic, curC, c.atom, first.addr, c.addr,
        mkNatLit curLen, mkNatLit c.len, mkNatLit nextLen,
        curRec, c.reclaimPf, hAddr, hSum]
    curC := mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic curC c.atom
    curR := nextR
    curPull := nextPull
    curRec := nextRec
    curLen := nextLen
  -- Align `first.addr` with `base` and `mkNatLit total` with `totalExpr` if needed.
  let targetTy := mkApp4 (mkConst ``IpmLogic.Entails) ops.propTy ops.logic curC
    (mkApp3 (mkConst ``IpmLogic.bupd) ops.propTy ops.logic
      (mkApp4 (mkConst ``IpmLogic.ptsToUninit) ops.propTy ops.logic base totalExpr))
  if ← isDefEq (← inferType curRec) targetTy then
    return some (curC, curR, curPull, curRec)
  return none

/-- Try to prove a pure side condition `φ : Prop` silently (fast-pathing `True` and `rfl`, then
falling back to `trivial`/`assumption`/`omega`/`decide`). -/
def tryProvePure? (phi : Expr) : MetaM (Option Expr) := do
  let phi' ← whnfR phi
  if phi'.constName? == some ``True then
    return some (mkConst ``True.intro)
  if let some (_, a, b) := phi'.eq? then
    if ← withTransparency .default <| isDefEq a b then
      return some (← mkEqRefl a)
  let mv ← mkFreshExprMVar phi
  if ← tryRunTacticSilent mv.mvarId! (← `(tactic| first | trivial | assumption | rfl | omega | decide)) then
    return some (← instantiateMVars mv)
  if ← tryRunTacticSilent mv.mvarId! (← `(tactic| (simp only [ProofLib.V4.MemW.bytes]; first | trivial | assumption | rfl | omega | decide))) then
    return some (← instantiateMVars mv)
  return none

/-- Like `buildContiguousReclaim?`, but also splits an overshooting trailing `ptsToUninit` chunk
(`cur < total < cur + bigLen`) via `sepConj_pull_uninit_prefix`, returning an entailment
`hSplit : L.Entails lhs (L.sepConj C R)` plus `hRec : L.Entails C (L.bupd (L.ptsToUninit base total))`. -/
def buildContiguousReclaimEntails? (ops : IpmOps) (lhs base totalExpr : Expr) :
    MetaM (Option (Expr × Expr × Expr × Expr)) := do
  if let some (c, r, hPull, hRec) ← buildContiguousReclaim? ops lhs base totalExpr then
    let hEnt := mkApp5 (mkConst ``IpmLogic.entails_of_eq)
      ops.propTy ops.logic lhs (mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic c r) hPull
    return some (c, r, hEnt, hRec)
  let some total ← evalNatLit? totalExpr | return none
  if total == 0 then return none
  -- Check if splitting one overshooting `ptsToUninit` chunk covering the suffix makes a cover exist.
  let atoms := flattenSepConj ops lhs
  for atom in atoms do
    if let some (addr, bigExpr) := matchPtsToUninit? ops atom then
      if let some off ← parseBaseOffset? base addr then
        if let some bigLen ← evalNatLit? bigExpr then
          if off < total && off + bigLen > total then
            let need := total - off
            if let some (r0, hPull0) ← buildSepPullExact? ops lhs atom then
              let hLeTy ← mkAppM ``LE.le #[mkNatLit need, bigExpr]
              if let some hLe ← tryProvePure? hLeTy then
                let headChunk := mkApp4 (mkConst ``IpmLogic.ptsToUninit) ops.propTy ops.logic addr (mkNatLit need)
                let tailAddr ← mkAppM ``HAdd.hAdd
                  #[addr, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit need)]
                let tailLen ← mkAppM ``HSub.hSub #[bigExpr, mkNatLit need]
                let tailChunk := mkApp4 (mkConst ``IpmLogic.ptsToUninit) ops.propTy ops.logic tailAddr tailLen
                let lhs' := mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic headChunk
                  (mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic tailChunk r0)
                let hPre := mkAppN (mkConst ``sepConj_pull_uninit_prefix)
                  #[ops.propTy, ops.logic, lhs, r0, addr, bigExpr, mkNatLit need, hPull0, hLe]
                if let some (c, r, hPull1, hRec) ← buildContiguousReclaim? ops lhs' base totalExpr then
                  let cr := mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic c r
                  let hEq1 := mkApp5 (mkConst ``IpmLogic.entails_of_eq) ops.propTy ops.logic lhs' cr hPull1
                  let hEnt := mkApp7 (mkConst ``IpmLogic.entails_trans) ops.propTy ops.logic lhs lhs' cr hPre hEq1
                  return some (c, r, hEnt, hRec)
  return none

/-- Safely expand an alloca-container head (`allocaRes`, `allocaResAux`, `allocasUninit`) by one
step without unfolding `SepProp`, `interp`, or user postconditions. -/
def expandAllocaContainer? (e : Expr) : MetaM (Option Expr) := do
  match e.getAppFn.constName? with
  | some n =>
    let s := n.getString!
    if s == "allocaRes" || s == "allocaResAux" || s == "allocasUninit" then
      let e' ← withTransparency .default <| whnf e
      if e' != e then return some e' else return none
    else
      return none
  | none => return none

/-- Single step of `wp_alloca_reclaim` on a goal `L.Entails P (L.bupd Q)`.
Returns `true` if progress was made (updating the main goal list), `false` if no further
alloca-reclamation step applies. -/
partial def stepAllocaReclaim (goal : MVarId) : TacticM Bool := do
  goal.withContext do
    let gType ← instantiateMVars (← goal.getType)
    let some (ops, lhs, rhs) ← extractIpmEntails? gType | return false
    let some body := matchBupd? ops rhs | return false
    -- 1. If `body` itself is an alloca container (`allocaRes ...` / `allocasUninit ...`), expand it.
    if let some body' ← expandAllocaContainer? body then
      let hEq ← mkEqRefl body
      let mv ← mkFreshExprMVar (mkApp4 (mkConst ``IpmLogic.Entails) ops.propTy ops.logic lhs
        (mkApp3 (mkConst ``IpmLogic.bupd) ops.propTy ops.logic body'))
      let pf := mkApp7 (mkConst ``bupd_reclaim_rhs_eq) ops.propTy ops.logic lhs body' body hEq mv
      goal.assign pf
      replaceMainGoal [mv.mvarId!]
      return true
    -- 2. If `body` is `emp`, close immediately!
    if isEmp ops body then
      goal.assign (mkApp3 (mkConst ``bupd_reclaim_emp) ops.propTy ops.logic lhs)
      replaceMainGoal []
      return true
    -- 3. Solo `ptsToUninit base total`
    if let some (base, total) := matchPtsToUninit? ops body then
      if let some (c, r, hSplit, hRec) ← buildContiguousReclaimEntails? ops lhs base total then
        let pf := mkApp9 (mkConst ``bupd_reclaim_solo_entails)
          ops.propTy ops.logic lhs c r base total hSplit hRec
        goal.assign pf
        replaceMainGoal []
        return true
      return false
    -- 4. Solo `wpWritable L base total`
    if let some (base, total) := matchWpWritable? body then
      if let some (c, r, hPull, hRec) ← buildContiguousReclaim? ops lhs base total then
        let pf := mkApp9 (mkConst ``bupd_reclaim_wpWritable_solo_pulled)
          ops.propTy ops.logic lhs c r base total hPull hRec
        goal.assign pf
        replaceMainGoal []
        return true
      return false
    -- 5. Compound `body = A ∗ B`: expand containers on `A`, reassociate, and discharge `A`.
    match matchSepConj? ops body with
    | some (a, b) =>
      -- 5a. Expand alloca container on `a` (e.g. `allocaRes fn.allocas ab ∗ post`).
      if let some a' ← expandAllocaContainer? a then
        let body' := mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic a' b
        let hEq ← mkEqRefl body
        let mv ← mkFreshExprMVar (mkApp4 (mkConst ``IpmLogic.Entails) ops.propTy ops.logic lhs
          (mkApp3 (mkConst ``IpmLogic.bupd) ops.propTy ops.logic body'))
        let pf := mkApp7 (mkConst ``bupd_reclaim_rhs_eq) ops.propTy ops.logic lhs body' body hEq mv
        goal.assign pf
        replaceMainGoal [mv.mvarId!]
        return true
      -- 5b. Reassociate `(x ∗ y) ∗ b` → `x ∗ (y ∗ b)`.
      if let some (x, y) := matchSepConj? ops a then
        let rhs' := mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic x
          (mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic y b)
        let mv ← mkFreshExprMVar (mkApp4 (mkConst ``IpmLogic.Entails) ops.propTy ops.logic lhs
          (mkApp3 (mkConst ``IpmLogic.bupd) ops.propTy ops.logic rhs'))
        let pf := mkApp7 (mkConst ``bupd_reclaim_rhs_assoc) ops.propTy ops.logic lhs x y b mv
        goal.assign pf
        replaceMainGoal [mv.mvarId!]
        return true
      -- 5c. Strip `emp ∗ b` or `a ∗ emp`.
      if isEmp ops a then
        let mv ← mkFreshExprMVar (mkApp4 (mkConst ``IpmLogic.Entails) ops.propTy ops.logic lhs
          (mkApp3 (mkConst ``IpmLogic.bupd) ops.propTy ops.logic b))
        let pf := mkApp5 (mkConst ``bupd_reclaim_emp_left) ops.propTy ops.logic lhs b mv
        goal.assign pf
        replaceMainGoal [mv.mvarId!]
        return true
      if isEmp ops b then
        let mv ← mkFreshExprMVar (mkApp4 (mkConst ``IpmLogic.Entails) ops.propTy ops.logic lhs
          (mkApp3 (mkConst ``IpmLogic.bupd) ops.propTy ops.logic a))
        let pf := mkApp5 (mkConst ``bupd_reclaim_emp_right) ops.propTy ops.logic lhs a mv
        goal.assign pf
        replaceMainGoal [mv.mvarId!]
        return true
      -- 5d. Discharge `⌜φ⌝ ∗ b`.
      if let some phi := matchPure? ops a then
        -- First check if `⌜φ⌝` is already on the LHS.
        if let some (rest, hPull) ← buildSepPullExact? ops lhs a then
          let mv ← mkFreshExprMVar (mkApp4 (mkConst ``IpmLogic.Entails) ops.propTy ops.logic rest
            (mkApp3 (mkConst ``IpmLogic.bupd) ops.propTy ops.logic b))
          let pf := mkApp8 (mkConst ``bupd_reclaim_pure_cancel)
            ops.propTy ops.logic lhs rest b phi hPull mv
          goal.assign pf
          replaceMainGoal [mv.mvarId!]
          return true
        -- Otherwise prove `φ` from local context / arithmetic.
        if let some hPhi ← tryProvePure? phi then
          let mv ← mkFreshExprMVar (mkApp4 (mkConst ``IpmLogic.Entails) ops.propTy ops.logic lhs
            (mkApp3 (mkConst ``IpmLogic.bupd) ops.propTy ops.logic b))
          let pf := mkApp7 (mkConst ``bupd_reclaim_pure_conj)
            ops.propTy ops.logic lhs b phi hPhi mv
          goal.assign pf
          replaceMainGoal [mv.mvarId!]
          return true
        return false
      -- 5e. Reclaim `ptsToUninit base total ∗ b`.
      if let some (base, total) := matchPtsToUninit? ops a then
        if let some (c, r, hSplit, hRec) ← buildContiguousReclaimEntails? ops lhs base total then
          let mv ← mkFreshExprMVar (mkApp4 (mkConst ``IpmLogic.Entails) ops.propTy ops.logic r
            (mkApp3 (mkConst ``IpmLogic.bupd) ops.propTy ops.logic b))
          let pf := mkAppN (mkConst ``bupd_reclaim_frame_entails)
            #[ops.propTy, ops.logic, lhs, c, r, b, base, total, hSplit, hRec, mv]
          goal.assign pf
          replaceMainGoal [mv.mvarId!]
          return true
        -- Fallback: check if `lhs` has a larger `ptsToUninit base totalBig` covering `[0, total)`.
        if let some nNeeded ← evalNatLit? total then
          let atoms := flattenSepConj ops lhs
          for atom in atoms do
            if let some (addr, bigExpr) := matchPtsToUninit? ops atom then
              if ← withTransparency .reducible <| isDefEq addr base then
                if let some nBig ← evalNatLit? bigExpr then
                  if nNeeded ≤ nBig then
                    if let some (r, hPull) ← buildSepPullExact? ops lhs atom then
                      let hLeTy ← mkAppM ``LE.le #[total, bigExpr]
                      if let some hLe ← tryProvePure? hLeTy then
                        let remAddr ← mkAppM ``HAdd.hAdd
                          #[base, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) total]
                        let remLen ← mkAppM ``HSub.hSub #[bigExpr, total]
                        let remChunk := mkApp4 (mkConst ``IpmLogic.ptsToUninit) ops.propTy ops.logic remAddr remLen
                        let nextLhs := mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic remChunk r
                        let mv ← mkFreshExprMVar (mkApp4 (mkConst ``IpmLogic.Entails) ops.propTy ops.logic nextLhs
                          (mkApp3 (mkConst ``IpmLogic.bupd) ops.propTy ops.logic b))
                        let pf := mkAppN (mkConst ``bupd_reclaim_frame_uninit_prefix)
                          #[ops.propTy, ops.logic, lhs, r, b, base, bigExpr, total, hPull, hLe, mv]
                        goal.assign pf
                        replaceMainGoal [mv.mvarId!]
                        return true
        return false
      -- 5f. Reclaim `wpWritable L base total ∗ b`.
      if let some (base, total) := matchWpWritable? a then
        if let some (c, r, hPull, hRec) ← buildContiguousReclaim? ops lhs base total then
          let mv ← mkFreshExprMVar (mkApp4 (mkConst ``IpmLogic.Entails) ops.propTy ops.logic r
            (mkApp3 (mkConst ``IpmLogic.bupd) ops.propTy ops.logic b))
          let pf := mkAppN (mkConst ``bupd_reclaim_wpWritable_pulled)
            #[ops.propTy, ops.logic, lhs, c, r, b, base, total, hPull, hRec, mv]
          goal.assign pf
          replaceMainGoal [mv.mvarId!]
          return true
        return false
      -- 5g. If `b` is an alloca container / `ptsToUninit` / `wpWritable` (commuted order `post ∗ allocaRes`),
      -- commute once so `a` becomes the alloca target.
      let bIsAllocaTarget : Bool ←
        if (← expandAllocaContainer? b).isSome then pure true
        else if (matchPtsToUninit? ops b).isSome then pure true
        else if (matchWpWritable? b).isSome then pure true
        else pure false
      if bIsAllocaTarget then
        let rhs' := mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic b a
        let mv ← mkFreshExprMVar (mkApp4 (mkConst ``IpmLogic.Entails) ops.propTy ops.logic lhs
          (mkApp3 (mkConst ``IpmLogic.bupd) ops.propTy ops.logic rhs'))
        let pf := mkApp6 (mkConst ``bupd_reclaim_rhs_comm) ops.propTy ops.logic lhs a b mv
        goal.assign pf
        replaceMainGoal [mv.mvarId!]
        return true
      return false
    | none => return false

/-- Syntax for `wp_alloca_reclaim` (default strips outer `|==>` when done; `keep_bupd` preserves `|==>`). -/
syntax (name := wpAllocaReclaimStx) "wp_alloca_reclaim" : tactic
syntax (name := wpAllocaReclaimKeepStx) "wp_alloca_reclaim" "keep_bupd" : tactic

/-- Core driver for `wp_alloca_reclaim`. -/
def runWpAllocaReclaim (keepBupd : Bool) : TacticM Unit := do
  introLeadingLets
  -- Optional pre-step: if the goal is `P ⊢ wpTerm A .erased ... (.ret retVars) env`, unwrap `.ret`.
  if let some (_, _, rhs0) ← normalizeGoalToIpmEntails then
    if rhs0.isAppOfArity ``ProofLib.V4.wpTerm 10 then
      let termArg := rhs0.getAppArgs[8]!
      if termArg.isAppOfArity ``ProofLib.V4.Term.ret 1 then
        evalTactic (← `(tactic| refine ProofLib.V4.Tactics.wpTerm_ret_erased_step ?_))
  let mut madeProgress := false
  for _ in [:64] do
    let gs ← getGoals
    if gs.isEmpty then break
    let g := gs.head!
    let ok ← stepAllocaReclaim g
    if ok then
      madeProgress := true
    else
      break
  let gs ← getGoals
  if gs.isEmpty then return
  -- Post-step: if we reclaimed all alloca targets and a single `P ⊢ |==> Q` remains,
  -- either close if `P` matches `Q` (modulo `sepConj` / `v4_frame`), or strip `|==>` via `bupd_intro`.
  let g ← getMainGoal
  let gType ← g.withContext <| instantiateMVars (← g.getType)
  if let some (ops, lhs, rhs) ← g.withContext <| extractIpmEntails? gType then
    if let some body := matchBupd? ops rhs then
      if !keepBupd then
        let lhsHasBupd := (flattenSepConj ops lhs).any (fun a => (matchBupd? ops a).isSome)
        if !lhsHasBupd then
          let mv ← g.withContext <| mkFreshExprMVar
            (mkApp4 (mkConst ``IpmLogic.Entails) ops.propTy ops.logic lhs body)
          g.withContext <| g.assign (mkApp5 (mkConst ``bupd_reclaim_intro) ops.propTy ops.logic lhs body mv)
          replaceMainGoal [mv.mvarId!]
          madeProgress := true
          -- Auto-close trivial reflexivity (including concrete backend defeq).
          let _ ← (do
            let g' ← getMainGoal
            g'.withContext do
              if ← withTransparency .default <| isDefEq lhs body then
                g'.assign (mkApp3 (mkConst ``IpmLogic.entails_refl) ops.propTy ops.logic lhs)
                replaceMainGoal []
            pure ()) <|> pure ()
  if !madeProgress then
    throwError "wp_alloca_reclaim: goal is not a reclaimable `|==> (allocaRes / ptsToUninit ...)` entailment"
  denormalizeCurrentGoals

@[tactic wpAllocaReclaimStx]
public def evalWpAllocaReclaim : Tactic := fun _ =>
  runWpAllocaReclaim false

@[tactic wpAllocaReclaimKeepStx]
public def evalWpAllocaReclaimKeep : Tactic := fun _ =>
  runWpAllocaReclaim true

end

end ProofLib.V4.Tactics

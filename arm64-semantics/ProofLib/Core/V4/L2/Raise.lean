/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V4.L2.Base
public import ProofLib.Core.V4.L2.ExplodedFlags
public import ProofLib.Core.V4.L2.PartialReg
public import ProofLib.Core.V4.L2.Algebraic
public import ProofLib.Core.V4.L2.Rodata
public import ProofLib.Core.V4.L2.StoreCoalesce
public import ProofLib.Core.V4.L2.DCE

/-!
# ProofLib V4 Composed `L2` Raising Checker (`ProofLib.Core.V4.L2.Raise`)

- **Layer / Role**: ISA-agnostic composed `L2` raising checker (`prooflib-core`, `Role::Proof`,
  zero `Arm64` and zero target-ISA imports).
- **Exports**:
  - `L2PassKind`: the 6 canonical `L2` rewrite passes (exploded-flag compare/branch/overflow
    fusion, cast & partial-register `insertBits` folding, `.rodata` constant inlining, total
    algebraic simplification, CT-safe `StoreCoalesce`, and CT-safe `DCE`).
  - `L2Hints`: hint schedule + optional `.rodata` slices + optional pure-island metadata table.
  - `runL2Pass`, `raiseFn`, `raise`, `checkRaise`: computable `@[expose]` pipeline runner and
    boolean checker (`raise lm fn1 hints = some fn2`).
  - `runL2PassBlock`, `raiseBlock`, `raiseFn_meta`, `raiseFn_blocks_eq_map`, `beqList_append`,
    `checkRaise_of_block_eq`: per-block raising and sharded `checkRaise` decomposition lemmas.
  - `raise_sound`, `checkRaise_sound`, `raise_sound_pure`, `raise_sound_rodata`: master
    `FnRefines A lm ctx hPers fn2 fn1` soundness theorems parameterized by `LeakModel` under
    persistent `□ ctx`.
-/

set_option autoImplicit false

public section

namespace ProofLib.V4.L2

open AtomSep AtomSep.IPM ProofLib.V4

/-! ## 1. Composed `L2` Pass Schedule & Hints -/

/-- Individual canonical `L2` raising passes. -/
inductive L2PassKind where
  /-- Fuse exploded `bool` flag comparisons, `ovf`/`adc`/`sbb`, and (in `.erased`) `condBr`. -/
  | explodedFlagCmpFusion
  /-- Fold partial-register `insertBits`, cast chains (`zext`/`sext`/`trunc`), and low-bit masks. -/
  | partialRegInsertFold
  /-- Inline read-only `.rodata` loads under persistent `□ ctx` (`.erased` mode only). -/
  | rodataConstFold
  /-- Simplify `select`, boolean/integer identities, and non-leaking constant folding. -/
  | algebraicSimplify
  /-- Coalesce adjacent stores and drop dead overwrites (disabled in `.traced` mode). -/
  | storeCoalesce
  /-- Leakage-safe dead-code elimination (forbids DCE on leaking ops in `.traced` mode). -/
  | deadCodeElim
  deriving Repr, Inhabited

@[expose] section
deriving instance DecidableEq for L2PassKind
end

/-- Explicit public `BEq` for cross-module `decide`. -/
instance : BEq L2PassKind where
  beq a b :=
    match a, b with
    | .explodedFlagCmpFusion, .explodedFlagCmpFusion => true
    | .partialRegInsertFold, .partialRegInsertFold => true
    | .rodataConstFold, .rodataConstFold => true
    | .algebraicSimplify, .algebraicSimplify => true
    | .storeCoalesce, .storeCoalesce => true
    | .deadCodeElim, .deadCodeElim => true
    | _, _ => false

/-- Hint bundle guiding one composed `L2` raising certificate (`raise lm fn1 hints = some fn2`). -/
structure L2Hints where
  /-- Ordered canonical pass schedule. -/
  passes : List L2PassKind :=
    [ .explodedFlagCmpFusion,
      .partialRegInsertFold,
      .rodataConstFold,
      .algebraicSimplify,
      .storeCoalesce,
      .deadCodeElim ]
  /-- Read-only `.rodata` slices available for `.erased` constant inlining. -/
  rodata : RodataTable := []
  /-- Pure-island metadata table for CT-safe `Op.isaRaw` DCE. -/
  rawTable : List RawTableEntry := []
  /-- Whether `StoreCoalesce` is enabled (automatically ignored in `.traced` mode). -/
  storeCoalesceEnabled : Bool := true
  deriving Repr, Inhabited

@[expose] section
deriving instance DecidableEq for L2Hints
end

namespace L2Hints

/-- Default canonical 6-pass hint schedule with empty `.rodata` and empty `rawTable`. -/
@[expose] def default : L2Hints := {}

/-- Canonical hint schedule tailored to `lm`, `ro`, and `raw`. -/
@[expose] def canonical (lm : LeakModel) (ro : RodataTable := [])
    (raw : List RawTableEntry := []) : L2Hints where
  passes :=
    [ .explodedFlagCmpFusion,
      .partialRegInsertFold,
      .rodataConstFold,
      .algebraicSimplify,
      .storeCoalesce,
      .deadCodeElim ]
  rodata := ro
  rawTable := raw
  storeCoalesceEnabled := match lm with | .erased => true | .traced => false

end L2Hints

/-! ## 2. Composed `L2` Raising Runner & Checker -/

/-- Execute a single canonical `L2` pass under `lm` and `hints`. -/
@[expose] def runL2Pass (lm : LeakModel) (hints : L2Hints) (p : L2PassKind) (fn : V4Fn) : V4Fn :=
  match p with
  | .explodedFlagCmpFusion => explodedFlagsPass lm fn
  | .partialRegInsertFold => partialRegPass fn
  | .rodataConstFold => rodataPass lm hints.rodata fn
  | .algebraicSimplify => algebraicPass lm fn
  | .storeCoalesce => if hints.storeCoalesceEnabled then storeCoalescePass lm fn else fn
  | .deadCodeElim => dcePass lm hints.rawTable fn

/-- Execute all passes in `hints.passes` sequentially on `fn1`. -/
@[expose] def raiseFn (lm : LeakModel) (fn1 : V4Fn) (hints : L2Hints) : V4Fn :=
  hints.passes.foldl (fun fn p => runL2Pass lm hints p fn) fn1

/-- Composed `L2` raising function (`raise lm fn1 hints = some fn2`). -/
@[expose] def raise (lm : LeakModel) (fn1 : V4Fn) (hints : L2Hints) : Option V4Fn :=
  some (raiseFn lm fn1 hints)

/-- Boolean certificate checker verifying that raising `fn1` under `(lm, hints)` yields `fn2`. -/
@[expose] def checkRaise (lm : LeakModel) (fn1 : V4Fn) (hints : L2Hints) (fn2 : V4Fn) : Bool :=
  beqV4Fn (raiseFn lm fn1 hints) fn2

/-! ## 3. Leakage-Preservation Structural Lemmas -/

/-- In `.traced` mode, `.storeCoalesce` is always a strict no-op (zero width changes). -/
theorem runL2Pass_traced_storeCoalesce (hints : L2Hints) (fn : V4Fn) :
    runL2Pass .traced hints .storeCoalesce fn = fn := by
  simp only [runL2Pass, storeCoalescePass]
  split <;> rfl

/-- In `.traced` mode, `.rodataConstFold` is always a strict no-op (preserves `LeakEvent.memRead`). -/
theorem runL2Pass_traced_rodata (hints : L2Hints) (fn : V4Fn) :
    runL2Pass .traced hints .rodataConstFold fn = fn := by
  rfl

/-! ## 4. Composed `FnRefines` Soundness Theorems -/

/-- Every single canonical `L2` pass refines its input under `(lm, □ ctx)`. -/
theorem runL2Pass_refines {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx)
    (hints : L2Hints)
    (hRo : RodataCtxOk A ctx hints.rodata)
    (hRaw : RawTableConsistent A (rawTableLookup hints.rawTable))
    (p : L2PassKind) (fn : V4Fn) :
    FnRefines A lm ctx hPers (runL2Pass lm hints p fn) fn := by
  cases p with
  | explodedFlagCmpFusion =>
      exact explodedFlagsPass_refines A lm ctx hPers fn
  | partialRegInsertFold =>
      exact partialRegPass_refines A lm ctx hPers fn
  | rodataConstFold =>
      exact rodataPass_refines A lm ctx hPers hints.rodata hRo fn
  | algebraicSimplify =>
      exact algebraicPass_refines A lm ctx hPers fn
  | storeCoalesce =>
      simp only [runL2Pass]
      cases hints.storeCoalesceEnabled with
      | false => exact FnRefines.refl A lm ctx hPers fn
      | true => exact storeCoalescePass_refines A lm ctx hPers fn
  | deadCodeElim =>
      exact dcePass_refines A lm ctx hPers hints.rawTable hRaw fn

private theorem foldl_runL2Pass_refines {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx)
    (hints : L2Hints)
    (hRo : RodataCtxOk A ctx hints.rodata)
    (hRaw : RawTableConsistent A (rawTableLookup hints.rawTable))
    (ps : List L2PassKind) (fn : V4Fn) :
    FnRefines A lm ctx hPers (ps.foldl (fun acc p => runL2Pass lm hints p acc) fn) fn := by
  induction ps generalizing fn with
  | nil => exact FnRefines.refl A lm ctx hPers fn
  | cons p rest ih =>
      simp only [List.foldl_cons]
      exact FnRefines.trans (ih (runL2Pass lm hints p fn))
        (runL2Pass_refines A lm ctx hPers hints hRo hRaw p fn)

/-- Total soundness of `raiseFn`: for any pass schedule `hints`, `raiseFn lm fn1 hints` refines
    `fn1` under `(lm, □ ctx)`. -/
theorem raiseFn_refines {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx)
    (fn1 : V4Fn) (hints : L2Hints)
    (hRo : RodataCtxOk A ctx hints.rodata)
    (hRaw : RawTableConsistent A (rawTableLookup hints.rawTable)) :
    FnRefines A lm ctx hPers (raiseFn lm fn1 hints) fn1 :=
  foldl_runL2Pass_refines A lm ctx hPers hints hRo hRaw hints.passes fn1

/-- Master soundness theorem for composed `L2` raising:
    if `raise lm fn1 hints = some fn2`, then `FnRefines A lm ctx hPers fn2 fn1`. -/
theorem raise_sound {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx)
    (fn1 fn2 : V4Fn) (hints : L2Hints)
    (hRo : RodataCtxOk A ctx hints.rodata)
    (hRaw : RawTableConsistent A (rawTableLookup hints.rawTable))
    (hRaise : raise lm fn1 hints = some fn2) :
    FnRefines A lm ctx hPers fn2 fn1 := by
  simp only [raise, Option.some.injEq] at hRaise
  rw [← hRaise]
  exact raiseFn_refines A lm ctx hPers fn1 hints hRo hRaw

/-- Master soundness theorem for the boolean checker `checkRaise`. -/
theorem checkRaise_sound {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx)
    (fn1 fn2 : V4Fn) (hints : L2Hints)
    (hRo : RodataCtxOk A ctx hints.rodata)
    (hRaw : RawTableConsistent A (rawTableLookup hints.rawTable))
    (hCheck : checkRaise lm fn1 hints fn2 = true) :
    FnRefines A lm ctx hPers fn2 fn1 := by
  have hEq : raiseFn lm fn1 hints = fn2 := (beqV4Fn_eq_true_iff _ _).mp hCheck
  rw [← hEq]
  exact raiseFn_refines A lm ctx hPers fn1 hints hRo hRaw

/-- Zero-assumption soundness corollary when `hints.rodata = []` and `hints.rawTable = []`,
    valid for any architecture `A`, any leakage mode `lm`, and any persistent context `ctx`. -/
theorem raise_sound_pure {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx)
    (fn1 fn2 : V4Fn) (hints : L2Hints)
    (hNoRo : hints.rodata = [])
    (hNoRaw : hints.rawTable = [])
    (hRaise : raise lm fn1 hints = some fn2) :
    FnRefines A lm ctx hPers fn2 fn1 := by
  have hRo : RodataCtxOk A ctx hints.rodata := by
    rw [hNoRo]; exact rodataCtxOk_nil A ctx
  have hRaw : RawTableConsistent A (rawTableLookup hints.rawTable) := by
    rw [hNoRaw]; exact rawTableConsistent_empty A
  exact raise_sound A lm ctx hPers fn1 fn2 hints hRo hRaw hRaise

/-- Convenience soundness theorem automatically instantiating `ctx := rodataCtx A hints.rodata`. -/
theorem raise_sound_rodata {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (fn1 fn2 : V4Fn) (hints : L2Hints)
    (hRaw : RawTableConsistent A (rawTableLookup hints.rawTable))
    (hRaise : raise lm fn1 hints = some fn2) :
    FnRefines A lm (rodataCtx A hints.rodata) (rodataCtx_persistent A hints.rodata) fn2 fn1 :=
  raise_sound A lm (rodataCtx A hints.rodata) (rodataCtx_persistent A hints.rodata)
    fn1 fn2 hints (rodataCtx_ok A hints.rodata) hRaw hRaise

/-! ## 5. Composed Total-Correctness `FnRefinesTerm` Soundness Theorems -/

/-- Every single canonical `L2` pass refines its input under `(lm, □ ctx)` for total-correctness
    `wpFnTerm`. -/
theorem runL2Pass_refines_term {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx)
    (hints : L2Hints)
    (hRo : RodataCtxOk A ctx hints.rodata)
    (hRaw : RawTableConsistent A (rawTableLookup hints.rawTable))
    (p : L2PassKind) (fn : V4Fn) :
    FnRefinesTerm A lm ctx hPers (runL2Pass lm hints p fn) fn := by
  cases p with
  | explodedFlagCmpFusion =>
      exact explodedFlagsPass_refines_term A lm ctx hPers fn
  | partialRegInsertFold =>
      exact partialRegPass_refines_term A lm ctx hPers fn
  | rodataConstFold =>
      exact rodataPass_refines_term A lm ctx hPers hints.rodata hRo fn
  | algebraicSimplify =>
      exact algebraicPass_refines_term A lm ctx hPers fn
  | storeCoalesce =>
      simp only [runL2Pass]
      cases hints.storeCoalesceEnabled with
      | false => exact FnRefinesTerm.refl A lm ctx hPers fn
      | true => exact storeCoalescePass_refines_term A lm ctx hPers fn
  | deadCodeElim =>
      exact dcePass_refines_term A lm ctx hPers hints.rawTable hRaw fn

private theorem foldl_runL2Pass_refines_term {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx)
    (hints : L2Hints)
    (hRo : RodataCtxOk A ctx hints.rodata)
    (hRaw : RawTableConsistent A (rawTableLookup hints.rawTable))
    (ps : List L2PassKind) (fn : V4Fn) :
    FnRefinesTerm A lm ctx hPers (ps.foldl (fun acc p => runL2Pass lm hints p acc) fn) fn := by
  induction ps generalizing fn with
  | nil => exact FnRefinesTerm.refl A lm ctx hPers fn
  | cons p rest ih =>
      simp only [List.foldl_cons]
      exact FnRefinesTerm.trans (ih (runL2Pass lm hints p fn))
        (runL2Pass_refines_term A lm ctx hPers hints hRo hRaw p fn)

/-- Total-correctness soundness (`FnRefinesTerm`) of `raiseFn`: for any pass schedule `hints`,
    `raiseFn lm fn1 hints` refines `fn1` under `(lm, □ ctx)`. -/
theorem raiseFn_refines_term {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx)
    (fn1 : V4Fn) (hints : L2Hints)
    (hRo : RodataCtxOk A ctx hints.rodata)
    (hRaw : RawTableConsistent A (rawTableLookup hints.rawTable)) :
    FnRefinesTerm A lm ctx hPers (raiseFn lm fn1 hints) fn1 :=
  foldl_runL2Pass_refines_term A lm ctx hPers hints hRo hRaw hints.passes fn1

/-- Master total-correctness soundness theorem for composed `L2` raising:
    if `raise lm fn1 hints = some fn2`, then `FnRefinesTerm A lm ctx hPers fn2 fn1`. -/
theorem raise_sound_term {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx)
    (fn1 fn2 : V4Fn) (hints : L2Hints)
    (hRo : RodataCtxOk A ctx hints.rodata)
    (hRaw : RawTableConsistent A (rawTableLookup hints.rawTable))
    (hRaise : raise lm fn1 hints = some fn2) :
    FnRefinesTerm A lm ctx hPers fn2 fn1 := by
  simp only [raise, Option.some.injEq] at hRaise
  rw [← hRaise]
  exact raiseFn_refines_term A lm ctx hPers fn1 hints hRo hRaw

/-- Master total-correctness soundness theorem for the boolean checker `checkRaise`. -/
theorem checkRaise_sound_term {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx)
    (fn1 fn2 : V4Fn) (hints : L2Hints)
    (hRo : RodataCtxOk A ctx hints.rodata)
    (hRaw : RawTableConsistent A (rawTableLookup hints.rawTable))
    (hCheck : checkRaise lm fn1 hints fn2 = true) :
    FnRefinesTerm A lm ctx hPers fn2 fn1 := by
  have hEq : raiseFn lm fn1 hints = fn2 := (beqV4Fn_eq_true_iff _ _).mp hCheck
  rw [← hEq]
  exact raiseFn_refines_term A lm ctx hPers fn1 hints hRo hRaw

/-- Zero-assumption total-correctness soundness corollary when `hints.rodata = []` and
    `hints.rawTable = []`, valid for any architecture `A`, any leakage mode `lm`, and any
    persistent context `ctx`. -/
theorem raise_sound_pure_term {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx)
    (fn1 fn2 : V4Fn) (hints : L2Hints)
    (hNoRo : hints.rodata = [])
    (hNoRaw : hints.rawTable = [])
    (hRaise : raise lm fn1 hints = some fn2) :
    FnRefinesTerm A lm ctx hPers fn2 fn1 := by
  have hRo : RodataCtxOk A ctx hints.rodata := by
    rw [hNoRo]; exact rodataCtxOk_nil A ctx
  have hRaw : RawTableConsistent A (rawTableLookup hints.rawTable) := by
    rw [hNoRaw]; exact rawTableConsistent_empty A
  exact raise_sound_term A lm ctx hPers fn1 fn2 hints hRo hRaw hRaise

/-- Convenience total-correctness soundness theorem automatically instantiating
    `ctx := rodataCtx A hints.rodata`. -/
theorem raise_sound_rodata_term {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (fn1 fn2 : V4Fn) (hints : L2Hints)
    (hRaw : RawTableConsistent A (rawTableLookup hints.rawTable))
    (hRaise : raise lm fn1 hints = some fn2) :
    FnRefinesTerm A lm (rodataCtx A hints.rodata) (rodataCtx_persistent A hints.rodata) fn2 fn1 :=
  raise_sound_term A lm (rodataCtx A hints.rodata) (rodataCtx_persistent A hints.rodata)
    fn1 fn2 hints (rodataCtx_ok A hints.rodata) hRaw hRaise

/-! ## 5B. Composed Partial-Correctness `FnRefinesPartial` Soundness Theorems -/

/-- Every single canonical `L2` pass refines its input under `(lm, □ ctx)` for partial-correctness
    `wpFnPartial`. -/
theorem runL2Pass_refines_partial {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx)
    (hints : L2Hints)
    (hRo : RodataCtxOk A ctx hints.rodata)
    (hRaw : RawTableConsistent A (rawTableLookup hints.rawTable))
    (p : L2PassKind) (fn : V4Fn) :
    FnRefinesPartial A lm ctx hPers (runL2Pass lm hints p fn) fn := by
  cases p with
  | explodedFlagCmpFusion =>
      exact explodedFlagsPass_refines_partial A lm ctx hPers fn
  | partialRegInsertFold =>
      exact partialRegPass_refines_partial A lm ctx hPers fn
  | rodataConstFold =>
      exact rodataPass_refines_partial A lm ctx hPers hints.rodata hRo fn
  | algebraicSimplify =>
      exact algebraicPass_refines_partial A lm ctx hPers fn
  | storeCoalesce =>
      simp only [runL2Pass]
      cases hints.storeCoalesceEnabled with
      | false => exact FnRefinesPartial.refl A lm ctx hPers fn
      | true => exact storeCoalescePass_refines_partial A lm ctx hPers fn
  | deadCodeElim =>
      exact dcePass_refines_partial A lm ctx hPers hints.rawTable hRaw fn

private theorem foldl_runL2Pass_refines_partial {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx)
    (hints : L2Hints)
    (hRo : RodataCtxOk A ctx hints.rodata)
    (hRaw : RawTableConsistent A (rawTableLookup hints.rawTable))
    (ps : List L2PassKind) (fn : V4Fn) :
    FnRefinesPartial A lm ctx hPers (ps.foldl (fun acc p => runL2Pass lm hints p acc) fn) fn := by
  induction ps generalizing fn with
  | nil => exact FnRefinesPartial.refl A lm ctx hPers fn
  | cons p rest ih =>
      simp only [List.foldl_cons]
      exact FnRefinesPartial.trans (ih (runL2Pass lm hints p fn))
        (runL2Pass_refines_partial A lm ctx hPers hints hRo hRaw p fn)

/-- Partial-correctness soundness (`FnRefinesPartial`) of `raiseFn`: for any pass schedule
    `hints`, `raiseFn lm fn1 hints` refines `fn1` under `(lm, □ ctx)`. -/
theorem raiseFn_refines_partial {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx)
    (fn1 : V4Fn) (hints : L2Hints)
    (hRo : RodataCtxOk A ctx hints.rodata)
    (hRaw : RawTableConsistent A (rawTableLookup hints.rawTable)) :
    FnRefinesPartial A lm ctx hPers (raiseFn lm fn1 hints) fn1 :=
  foldl_runL2Pass_refines_partial A lm ctx hPers hints hRo hRaw hints.passes fn1

/-- Master partial-correctness soundness theorem for composed `L2` raising:
    if `raise lm fn1 hints = some fn2`, then `FnRefinesPartial A lm ctx hPers fn2 fn1`. -/
theorem raise_sound_partial {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx)
    (fn1 fn2 : V4Fn) (hints : L2Hints)
    (hRo : RodataCtxOk A ctx hints.rodata)
    (hRaw : RawTableConsistent A (rawTableLookup hints.rawTable))
    (hRaise : raise lm fn1 hints = some fn2) :
    FnRefinesPartial A lm ctx hPers fn2 fn1 := by
  simp only [raise, Option.some.injEq] at hRaise
  rw [← hRaise]
  exact raiseFn_refines_partial A lm ctx hPers fn1 hints hRo hRaw

/-- Master partial-correctness soundness theorem for the boolean checker `checkRaise`. -/
theorem checkRaise_sound_partial {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx)
    (fn1 fn2 : V4Fn) (hints : L2Hints)
    (hRo : RodataCtxOk A ctx hints.rodata)
    (hRaw : RawTableConsistent A (rawTableLookup hints.rawTable))
    (hCheck : checkRaise lm fn1 hints fn2 = true) :
    FnRefinesPartial A lm ctx hPers fn2 fn1 := by
  have hEq : raiseFn lm fn1 hints = fn2 := (beqV4Fn_eq_true_iff _ _).mp hCheck
  rw [← hEq]
  exact raiseFn_refines_partial A lm ctx hPers fn1 hints hRo hRaw

/-! ## 6. Per-Block Raising & Sharded `checkRaise` Support -/

/-- Execute a single canonical `L2` pass on one `V4Block` (matching `runL2Pass` on every block
    whenever `hints.rodata = []` or the enclosing function contains no syscalls). -/
@[expose] def runL2PassBlock (lm : LeakModel) (hints : L2Hints) (p : L2PassKind)
    (b : V4Block) : V4Block :=
  match p with
  | .explodedFlagCmpFusion =>
      rewriteBlockWithFacts stepExplodedFlags (stepExplodedFlagsTerm lm) b
  | .partialRegInsertFold =>
      rewriteBlockWithFacts stepPartialReg (fun st t => termMapVars (Fact.resolveAlias st) t) b
  | .rodataConstFold =>
      match lm with
      | .traced => b
      | .erased =>
          if hints.rodata.isEmpty then b
          else rewriteBlockWithFacts (rodataStepOp hints.rodata) (fun _ t => t) b
  | .algebraicSimplify =>
      rewriteBlockWithFacts (stepAlgebraic lm) (fun st t => termMapVars (Fact.resolveAlias st) t) b
  | .storeCoalesce =>
      if hints.storeCoalesceEnabled then
        match lm with
        | .traced => b
        | .erased =>
            storeCoalesceBlockStep (storeCoalesceBlockStep
              (storeCoalesceBlockStep (storeCoalesceBlockStep b)))
      else b
  | .deadCodeElim => dceBlock lm (rawTableLookup hints.rawTable) b

/-- Execute all passes in `hints.passes` sequentially on a single `V4Block`. -/
@[expose] def raiseBlock (lm : LeakModel) (hints : L2Hints) (b : V4Block) : V4Block :=
  hints.passes.foldl (fun acc p => runL2PassBlock lm hints p acc) b

private theorem runL2Pass_meta (lm : LeakModel) (hints : L2Hints) (p : L2PassKind) (fn : V4Fn) :
    (runL2Pass lm hints p fn).cc = fn.cc ∧
    (runL2Pass lm hints p fn).entry = fn.entry ∧
    (runL2Pass lm hints p fn).allocas = fn.allocas := by
  cases p with
  | explodedFlagCmpFusion => exact ⟨rfl, rfl, rfl⟩
  | partialRegInsertFold => exact ⟨rfl, rfl, rfl⟩
  | rodataConstFold =>
      simp only [runL2Pass, rodataPass, rodataPassForce]
      cases lm with
      | traced => exact ⟨rfl, rfl, rfl⟩
      | erased =>
          by_cases h1 : (hints.rodata.isEmpty || fnHasSyscall fn) = true
          · simp [h1]
          · simp only [h1, Bool.false_eq_true, ↓reduceIte]
            by_cases h2 : hints.rodata.isEmpty = true
            · simp [h2]
            · simp [h2, rewriteFnWithFacts]
  | algebraicSimplify => exact ⟨rfl, rfl, rfl⟩
  | storeCoalesce =>
      simp only [runL2Pass, storeCoalescePass]
      cases hints.storeCoalesceEnabled with
      | false => exact ⟨rfl, rfl, rfl⟩
      | true =>
          cases lm with
          | traced => exact ⟨rfl, rfl, rfl⟩
          | erased => exact ⟨rfl, rfl, rfl⟩
  | deadCodeElim => exact ⟨rfl, rfl, rfl⟩

private theorem foldl_runL2Pass_meta (lm : LeakModel) (hints : L2Hints)
    (ps : List L2PassKind) (fn : V4Fn) :
    (ps.foldl (fun acc p => runL2Pass lm hints p acc) fn).cc = fn.cc ∧
    (ps.foldl (fun acc p => runL2Pass lm hints p acc) fn).entry = fn.entry ∧
    (ps.foldl (fun acc p => runL2Pass lm hints p acc) fn).allocas = fn.allocas := by
  induction ps generalizing fn with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons p rest ih =>
      simp only [List.foldl_cons]
      have hStep := runL2Pass_meta lm hints p fn
      have hRest := ih (runL2Pass lm hints p fn)
      exact ⟨hRest.1.trans hStep.1, hRest.2.1.trans hStep.2.1, hRest.2.2.trans hStep.2.2⟩

/-- `raiseFn` preserves function metadata (`cc`, `entry`, and `allocas`). -/
theorem raiseFn_meta (lm : LeakModel) (fn1 : V4Fn) (hints : L2Hints) :
    (raiseFn lm fn1 hints).cc = fn1.cc ∧
    (raiseFn lm fn1 hints).entry = fn1.entry ∧
    (raiseFn lm fn1 hints).allocas = fn1.allocas :=
  foldl_runL2Pass_meta lm hints hints.passes fn1

private theorem opHasSyscall_mapVars (f : VarId → VarId) (op : Op) :
    opHasSyscall (opMapVars f op) = opHasSyscall op := by
  cases op <;> rfl

private theorem rewriteOpsWithFacts_no_syscall
    (step : List Fact → Op → Op × List Fact)
    (hStep : ∀ st op, opHasSyscall op = false → opHasSyscall (step st op).1 = false)
    (st : List Fact) (ops : List Op) (h : ops.any opHasSyscall = false) :
    (rewriteOpsWithFacts step st ops).1.any opHasSyscall = false := by
  induction ops generalizing st with
  | nil => rfl
  | cons op rest ih =>
      simp only [List.any_cons, Bool.or_eq_false_iff] at h
      simp only [rewriteOpsWithFacts, List.any_cons, Bool.or_eq_false_iff]
      exact ⟨hStep st op h.1, ih (step st op).2 h.2⟩

private theorem rewriteBlockWithFacts_no_syscall
    (step : List Fact → Op → Op × List Fact)
    (stepTerm : List Fact → Term → Term)
    (hStep : ∀ st op, opHasSyscall op = false → opHasSyscall (step st op).1 = false)
    (b : V4Block) (h : blockHasSyscall b = false) :
    blockHasSyscall (rewriteBlockWithFacts step stepTerm b) = false :=
  rewriteOpsWithFacts_no_syscall step hStep [] b.ops h

private theorem stepExplodedFlags_no_syscall (st : List Fact) (op : Op)
    (h : opHasSyscall op = false) :
    opHasSyscall (stepExplodedFlags st op).1 = false := by
  have h1 : opHasSyscall (opMapVars (Fact.resolveAlias st) op) = false := by
    rw [opHasSyscall_mapVars]; exact h
  unfold stepExplodedFlags
  cases hOp1 : opMapVars (Fact.resolveAlias st) op with
  | pure pop args =>
      dsimp only
      cases rewritePureOp? st pop args with
      | some _ => rfl
      | none =>
          dsimp only
          cases matchDoubleNotAlias? st pop args <;> rfl
  | _ => simpa [hOp1] using h1

private theorem foldAndMask_no_syscall (st : List Fact) (w : W) (x m : VarId)
    {op' : Op} {f : Fact} (h : foldAndMask st w x m = some (op', f)) :
    opHasSyscall op' = false := by
  unfold foldAndMask at h
  repeat' (split at h <;> try contradiction)
  all_goals (simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩; rfl)

private theorem foldTruncInsertBits_no_syscall (st : List Fact) (srcW dstW : W) (x : VarId)
    {op' : Op} {f : Fact} (h : foldTruncInsertBits st srcW dstW x = some (op', f)) :
    opHasSyscall op' = false := by
  unfold foldTruncInsertBits at h
  repeat' (split at h <;> try contradiction)
  all_goals (simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩; rfl)

private theorem rewriteTruncPure_no_syscall (st : List Fact) (srcW dstW : W) (x : VarId)
    {op' : Op} {f : Fact} (h : rewriteTruncPure st srcW dstW x = some (op', f)) :
    opHasSyscall op' = false := by
  unfold rewriteTruncPure at h
  cases hFold : foldTruncInsertBits st srcW dstW x with
  | some p =>
      rw [hFold] at h
      simp only [Option.some.injEq] at h
      subst h
      exact foldTruncInsertBits_no_syscall st srcW dstW x hFold
  | none =>
      rw [hFold] at h
      dsimp only at h
      repeat' (split at h <;> try contradiction)
      all_goals (simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩; rfl)

private theorem rewritePartialRegPure_no_syscall (st : List Fact) (pop : CorePureOp)
    (args : List VarId) {op' : Op} {f : Fact}
    (h : rewritePartialRegPure st pop args = some (op', f)) :
    opHasSyscall op' = false := by
  unfold rewritePartialRegPure at h
  split at h
  · exact rewriteTruncPure_no_syscall st _ _ _ h
  · repeat' (split at h <;> try contradiction)
    all_goals (simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩; rfl)
  · repeat' (split at h <;> try contradiction)
    all_goals (simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩; rfl)
  · repeat' (split at h <;> try contradiction)
    all_goals (simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩; rfl)
  · cases hM1 : foldAndMask st _ _ _ with
    | some p =>
        rw [hM1] at h
        simp only [Option.some.injEq] at h
        subst h
        exact foldAndMask_no_syscall st _ _ _ hM1
    | none =>
        rw [hM1] at h
        exact foldAndMask_no_syscall st _ _ _ h
  · contradiction

private theorem stepPartialReg_no_syscall (st : List Fact) (op : Op)
    (h : opHasSyscall op = false) :
    opHasSyscall (stepPartialReg st op).1 = false := by
  have h1 : opHasSyscall (opMapVars (Fact.resolveAlias st) op) = false := by
    rw [opHasSyscall_mapVars]; exact h
  unfold stepPartialReg
  cases hOp1 : opMapVars (Fact.resolveAlias st) op with
  | pure pop args =>
      dsimp only
      cases hRw : rewritePartialRegPure st pop args with
      | some p => exact rewritePartialRegPure_no_syscall st pop args hRw
      | none => rfl
  | _ => simpa [hOp1] using h1

private theorem rodataStepOp_no_syscall (ro : RodataTable) (st : List Fact) (op : Op)
    (h : opHasSyscall op = false) :
    opHasSyscall (rodataStepOp ro st op).1 = false := by
  cases op with
  | load w addr =>
      simp only [rodataStepOp]
      split
      · split <;> rfl
      · rfl
  | _ => exact h

private theorem stepAlgebraic_no_syscall (lm : LeakModel) (st : List Fact) (op : Op)
    (h : opHasSyscall op = false) :
    opHasSyscall (stepAlgebraic lm st op).1 = false := by
  have h1 : opHasSyscall (opMapVars (Fact.resolveAlias st) op) = false := by
    rw [opHasSyscall_mapVars]; exact h
  unfold stepAlgebraic
  cases hOp1 : opMapVars (Fact.resolveAlias st) op with
  | pure pop args =>
      dsimp only
      cases simplifyPure lm st pop args <;> rfl
  | _ => simpa [hOp1] using h1

private theorem pendingStores_no_syscall (pending : List (MemW × VarId × VarId)) :
    (pending.map fun (w, a, v) => Op.store w a v).any opHasSyscall = false := by
  induction pending with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨w, a, v⟩
      simp [opHasSyscall, ih]

private theorem hoistPurePastStoresAux_no_syscall (ops : List Op)
    (pending : List (MemW × VarId × VarId)) (h : ops.any opHasSyscall = false) :
    (hoistPurePastStoresAux ops pending).any opHasSyscall = false := by
  induction ops generalizing pending with
  | nil => exact pendingStores_no_syscall pending
  | cons op rest ih =>
      simp only [List.any_cons, Bool.or_eq_false_iff] at h
      cases op with
      | store w a v => exact ih (pending ++ [(w, a, v)]) h.2
      | pure pop args =>
          simp only [hoistPurePastStoresAux, List.any_cons, opHasSyscall, Bool.false_or]
          exact ih (pending.map fun (w, a, v) => (w, a + 1, v + 1)) h.2
      | _ =>
          simp only [hoistPurePastStoresAux, List.any_append, List.any_cons,
            pendingStores_no_syscall, h.1, Bool.false_or]
          exact ih [] h.2

private theorem shiftOps_no_syscall (d k : Nat) (ops : List Op)
    (h : ops.any opHasSyscall = false) :
    (shiftOps d k ops).any opHasSyscall = false := by
  induction ops generalizing d with
  | nil => rfl
  | cons op rest ih =>
      simp only [List.any_cons, Bool.or_eq_false_iff] at h
      simp only [shiftOps, List.any_cons, opHasSyscall_mapVars, h.1, Bool.false_or]
      exact ih (d + scOpPushCount op) h.2

private theorem tryCoalescePair_no_syscall (st : List Fact) (w : MemW)
    (a1 v1 a2 v2 : VarId) {ops : List Op} {k : Nat}
    (h : tryCoalescePair st w a1 v1 a2 v2 = some (ops, k)) :
    ops.any opHasSyscall = false := by
  unfold tryCoalescePair at h
  repeat' (split at h <;> try contradiction)
  all_goals (simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩; rfl)

private theorem storeCoalesceOpsAux_no_syscall (fuel : Nat) (st : List Fact)
    (ops : List Op) (term : Term) (h : ops.any opHasSyscall = false) :
    (storeCoalesceOpsAux fuel st ops term).1.any opHasSyscall = false := by
  induction fuel generalizing st ops term with
  | zero => exact h
  | succ fuel ih =>
      match ops with
      | [] => rfl
      | [_] => exact h
      | op1 :: op2 :: rest2 =>
          simp only [List.any_cons, Bool.or_eq_false_iff] at h
          have h2 : (op2 :: rest2).any opHasSyscall = false := by
            simp only [List.any_cons, Bool.or_eq_false_iff]; exact h.2
          cases op1 with
          | store w1 a1 v1 =>
              cases op2 with
              | store w2 a2 v2 =>
                  simp only [storeCoalesceOpsAux]
                  cases hCls : classifyStorePair st w1 a1 v1 w2 a2 v2
                      (rest2.all opHasFixedArity) with
                  | none =>
                      simp only [List.any_cons, opHasSyscall, Bool.false_or]
                      exact ih st (.store w2 a2 v2 :: rest2) term h2
                  | some act =>
                      cases act with
                      | dropFirst => exact ih st (.store w2 a2 v2 :: rest2) term h2
                      | coalesce prefixOps k =>
                          have hPre : prefixOps.any opHasSyscall = false := by
                            unfold classifyStorePair at hCls
                            split at hCls
                            · split at hCls
                              · simp at hCls
                              · split at hCls
                                · cases hTry : tryCoalescePair st w1 a1 v1 a2 v2 with
                                  | none => simp [hTry] at hCls
                                  | some p =>
                                      simp [hTry] at hCls
                                      rcases hCls with ⟨rfl, rfl⟩
                                      exact tryCoalescePair_no_syscall st w1 a1 v1 a2 v2 hTry
                                · simp at hCls
                            · simp at hCls
                          simp only [List.any_append, hPre, Bool.false_or]
                          exact shiftOps_no_syscall 0 k _ (ih st rest2 term h.2.2)
              | _ =>
                  simp only [storeCoalesceOpsAux, List.any_cons, Bool.or_eq_false_iff]
                  exact ⟨h.1, ih (Fact.stepOp st _) _ term h2⟩
          | _ =>
              simp only [storeCoalesceOpsAux, List.any_cons, Bool.or_eq_false_iff]
              exact ⟨h.1, ih (Fact.stepOp st _) _ term h2⟩

private theorem storeCoalesceBlockStep_no_syscall (b : V4Block)
    (h : blockHasSyscall b = false) :
    blockHasSyscall (storeCoalesceBlockStep b) = false := by
  unfold storeCoalesceBlockStep blockHasSyscall
  dsimp only
  split
  · exact storeCoalesceOpsAux_no_syscall _ [] _ b.term
      (hoistPurePastStoresAux_no_syscall b.ops [] h)
  · exact h

private theorem opRemapVarsM_no_syscall (f : VarId → Option VarId) (op op' : Op)
    (h : opRemapVarsM f op = some op') (hNo : opHasSyscall op = false) :
    opHasSyscall op' = false := by
  cases op with
  | syscall _ _ => simp [opHasSyscall] at hNo
  | undef _ => simp only [opRemapVarsM, Option.some.injEq] at h; subst h; rfl
  | pure _ _ | assert _ | load _ _ | loadAtm _ _ _ | call _ _ _ | isaRaw _ _ =>
      simp only [opRemapVarsM, Option.map_eq_some_iff] at h
      rcases h with ⟨_, _, rfl⟩; rfl
  | store _ _ _ | storeAtm _ _ _ _ | rmwAtm _ _ _ _ _ | storeExcl _ _ _ _ | callInd _ _ _ =>
      simp only [opRemapVarsM, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      rcases h with ⟨_, _, _, _, rfl⟩; rfl
  | casAtm _ _ _ _ _ _ =>
      simp only [opRemapVarsM, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      rcases h with ⟨_, _, _, _, _, _, rfl⟩; rfl

private theorem applyDceOps_no_syscall (lm : LeakModel)
    (rawTable : RawId → Option (RawEffect × RawTiming × List Ty))
    (mask : List Bool) (plan : List Bool) (ops ops' : List Op) (maskEnd : List Bool)
    (h : applyDceOps lm rawTable mask plan ops = some (ops', maskEnd))
    (hNo : ops.any opHasSyscall = false) :
    ops'.any opHasSyscall = false := by
  induction plan generalizing mask ops ops' maskEnd with
  | nil =>
      cases ops with
      | nil =>
          simp only [applyDceOps, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, _⟩; rfl
      | cons _ _ => simp [applyDceOps] at h
  | cons keep ps ih =>
      cases ops with
      | nil => simp [applyDceOps] at h
      | cons op rest =>
          simp only [List.any_cons, Bool.or_eq_false_iff] at hNo
          cases keep with
          | false =>
              simp only [applyDceOps] at h
              split at h
              · split at h
                · exact ih _ rest ops' maskEnd h hNo.2
                · contradiction
              · contradiction
          | true =>
              simp only [applyDceOps, bind, pure] at h
              cases hMap : opRemapVarsM (remapVar mask) op with
              | none => simp [hMap] at h
              | some op' =>
                  simp only [hMap, Option.bind_some] at h
                  have hOp' := opRemapVarsM_no_syscall _ op op' hMap hNo.1
                  split at h
                  · rename_i k _
                    cases hRec : applyDceOps lm rawTable (List.replicate k true ++ mask) ps rest with
                    | none => simp [hRec] at h
                    | some p =>
                        simp only [hRec, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
                        rcases h with ⟨rfl, _⟩
                        simp only [List.any_cons, hOp', Bool.false_or]
                        exact ih _ rest p.1 p.2 hRec hNo.2
                  · split at h
                    · cases hRec : applyDceOps lm rawTable [] ps rest with
                      | none => simp [hRec] at h
                      | some p =>
                          simp only [hRec, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
                          rcases h with ⟨rfl, _⟩
                          simp only [List.any_cons, hOp', Bool.false_or]
                          exact ih _ rest p.1 p.2 hRec hNo.2
                    · contradiction

private theorem dceBlock_no_syscall (lm : LeakModel)
    (rawTable : RawId → Option (RawEffect × RawTiming × List Ty))
    (b : V4Block) (h : blockHasSyscall b = false) :
    blockHasSyscall (dceBlock lm rawTable b) = false := by
  unfold dceBlock
  cases hPlan : applyDcePlan lm rawTable (computeDcePlan lm rawTable b) b with
  | none => exact h
  | some b' =>
      simp only [Option.getD_some]
      simp only [applyDcePlan, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hPlan
      rcases hPlan with ⟨⟨ops', maskEnd⟩, hOps, _, _, rfl⟩
      exact applyDceOps_no_syscall lm rawTable [] _ b.ops ops' maskEnd hOps h

private theorem runL2PassBlock_no_syscall (lm : LeakModel) (hints : L2Hints)
    (p : L2PassKind) (b : V4Block) (h : blockHasSyscall b = false) :
    blockHasSyscall (runL2PassBlock lm hints p b) = false := by
  cases p with
  | explodedFlagCmpFusion =>
      exact rewriteBlockWithFacts_no_syscall _ _ stepExplodedFlags_no_syscall b h
  | partialRegInsertFold =>
      exact rewriteBlockWithFacts_no_syscall _ _ stepPartialReg_no_syscall b h
  | rodataConstFold =>
      simp only [runL2PassBlock]
      cases lm with
      | traced => exact h
      | erased =>
          by_cases hE : hints.rodata.isEmpty = true
          · simp only [hE, ↓reduceIte]; exact h
          · simp only [hE, Bool.false_eq_true, ↓reduceIte]
            exact rewriteBlockWithFacts_no_syscall _ _ (rodataStepOp_no_syscall hints.rodata) b h
  | algebraicSimplify =>
      exact rewriteBlockWithFacts_no_syscall _ _ (stepAlgebraic_no_syscall lm) b h
  | storeCoalesce =>
      simp only [runL2PassBlock]
      cases hints.storeCoalesceEnabled with
      | false => exact h
      | true =>
          cases lm with
          | traced => exact h
          | erased =>
              exact storeCoalesceBlockStep_no_syscall _
                (storeCoalesceBlockStep_no_syscall _
                  (storeCoalesceBlockStep_no_syscall _
                    (storeCoalesceBlockStep_no_syscall b h)))
  | deadCodeElim =>
      exact dceBlock_no_syscall lm (rawTableLookup hints.rawTable) b h

private theorem runL2Pass_blocks_eq_map (lm : LeakModel) (hints : L2Hints)
    (p : L2PassKind) (fn : V4Fn) (hRo : hints.rodata = [] ∨ fnHasSyscall fn = false) :
    (runL2Pass lm hints p fn).blocks = fn.blocks.map (runL2PassBlock lm hints p) := by
  cases p with
  | explodedFlagCmpFusion => rfl
  | partialRegInsertFold => rfl
  | rodataConstFold =>
      simp only [runL2Pass, rodataPass, rodataPassForce]
      cases lm with
      | traced =>
          have hId : runL2PassBlock .traced hints .rodataConstFold = id := rfl
          simp [hId]
      | erased =>
          rcases hRo with hEmpty | hNoSys
          · have hId : runL2PassBlock .erased hints .rodataConstFold = id := by
              funext b; simp [runL2PassBlock, hEmpty]
            simp [hEmpty, hId]
          · by_cases hE : hints.rodata.isEmpty = true
            · have hId : runL2PassBlock .erased hints .rodataConstFold = id := by
                funext b; simp [runL2PassBlock, hE]
              simp [hE, hId]
            · have hF : runL2PassBlock .erased hints .rodataConstFold =
                  rewriteBlockWithFacts (rodataStepOp hints.rodata) (fun _ t => t) := by
                funext b; simp [runL2PassBlock, hE]
              simp [hNoSys, hE, hF, rewriteFnWithFacts]
  | algebraicSimplify => rfl
  | storeCoalesce =>
      simp only [runL2Pass, storeCoalescePass]
      cases hEn : hints.storeCoalesceEnabled with
      | false =>
          have hId : runL2PassBlock lm hints .storeCoalesce = id := by
            funext b; simp [runL2PassBlock, hEn]
          simp [hId]
      | true =>
          cases lm with
          | traced =>
              have hId : runL2PassBlock .traced hints .storeCoalesce = id := by
                funext b; simp [runL2PassBlock, hEn]
              simp [hId]
          | erased =>
              have hF : runL2PassBlock .erased hints .storeCoalesce =
                  (fun b => storeCoalesceBlockStep (storeCoalesceBlockStep
                    (storeCoalesceBlockStep (storeCoalesceBlockStep b)))) := by
                funext b; simp [runL2PassBlock, hEn]
              simp only [↓reduceIte, iterateFn, storeCoalesceFnStep, List.map_map, hF]
              rfl
  | deadCodeElim => rfl

private theorem foldl_runL2Pass_blocks_eq_map (lm : LeakModel) (hints : L2Hints)
    (ps : List L2PassKind) (fn : V4Fn) (hRo : hints.rodata = [] ∨ fnHasSyscall fn = false) :
    (ps.foldl (fun acc p => runL2Pass lm hints p acc) fn).blocks =
      fn.blocks.map (fun b => ps.foldl (fun acc p => runL2PassBlock lm hints p acc) b) := by
  induction ps generalizing fn with
  | nil => simp
  | cons p rest ih =>
      simp only [List.foldl_cons]
      have hStep := runL2Pass_blocks_eq_map lm hints p fn hRo
      have hRo' : hints.rodata = [] ∨ fnHasSyscall (runL2Pass lm hints p fn) = false := by
        rcases hRo with hEmpty | hNoSys
        · exact Or.inl hEmpty
        · right
          simp only [fnHasSyscall, hStep, List.any_map, List.any_eq_false, Function.comp_apply,
            Bool.not_eq_true] at hNoSys ⊢
          intro b hb
          exact runL2PassBlock_no_syscall lm hints p b (hNoSys b hb)
      rw [ih (runL2Pass lm hints p fn) hRo', hStep, List.map_map]
      rfl

/-- Whenever `hints.rodata = []` or `fn1` contains no syscalls, raising `fn1` maps `raiseBlock`
    independently over each basic block. -/
theorem raiseFn_blocks_eq_map (lm : LeakModel) (fn1 : V4Fn) (hints : L2Hints)
    (hRo : hints.rodata = [] ∨ fnHasSyscall fn1 = false) :
    (raiseFn lm fn1 hints).blocks = fn1.blocks.map (raiseBlock lm hints) :=
  foldl_runL2Pass_blocks_eq_map lm hints hints.passes fn1 hRo

/-- Split `beqList` across equal-length list prefixes for sharded `decide +kernel` checks. -/
theorem beqList_append {α : Type} (eq : α → α → Bool) (xs1 xs2 ys1 ys2 : List α)
    (hLen : xs1.length = ys1.length) :
    beqList eq (xs1 ++ xs2) (ys1 ++ ys2) = (beqList eq xs1 ys1 && beqList eq xs2 ys2) := by
  induction xs1 generalizing ys1 with
  | nil =>
      cases ys1 with
      | nil => simp [beqList]
      | cons _ _ => simp at hLen
  | cons x xs1 ih =>
      cases ys1 with
      | nil => simp at hLen
      | cons y ys1 =>
          simp only [List.length_cons, Nat.succ.injEq] at hLen
          simp only [List.cons_append, beqList, ih ys1 hLen, Bool.and_assoc]

/-- `beqList eq xs ys = true` implies `xs` and `ys` have equal length. -/
theorem beqList_length_eq {α : Type} {eq : α → α → Bool} {xs ys : List α}
    (h : beqList eq xs ys = true) : xs.length = ys.length := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => rfl
      | cons _ _ => simp [beqList] at h
  | cons x xs ih =>
      cases ys with
      | nil => simp [beqList] at h
      | cons y ys =>
          simp only [beqList, Bool.and_eq_true] at h
          simp [ih h.2]

/-- Combine two verified `beqList` shards without explicitly passing a length proof. -/
theorem beqList_append_of_eq_true {α : Type} {eq : α → α → Bool}
    {xs1 xs2 ys1 ys2 : List α}
    (h1 : beqList eq xs1 ys1 = true) (h2 : beqList eq xs2 ys2 = true) :
    beqList eq (xs1 ++ xs2) (ys1 ++ ys2) = true := by
  rw [beqList_append eq xs1 xs2 ys1 ys2 (beqList_length_eq h1), h1, h2]
  rfl

/-- Prove `checkRaise lm fn1 hints fn2 = true` from header equality and per-block raised equality
    (enabling parallel sharded `decide +kernel` checks via `List.map_append` and `beqList_append`). -/
theorem checkRaise_of_block_eq (lm : LeakModel) (fn1 : V4Fn) (hints : L2Hints) (fn2 : V4Fn)
    (hRo : hints.rodata = [] ∨ fnHasSyscall fn1 = false)
    (hHdr : (fn1.cc == fn2.cc && fn1.entry == fn2.entry &&
              beqList beqAllocaSlot fn1.allocas fn2.allocas) = true)
    (hBlocks : beqList beqV4Block (fn1.blocks.map (raiseBlock lm hints)) fn2.blocks = true) :
    checkRaise lm fn1 hints fn2 = true := by
  have ⟨hCc, hEntry, hAllocas⟩ := raiseFn_meta lm fn1 hints
  have hBlks := raiseFn_blocks_eq_map lm fn1 hints hRo
  simp only [checkRaise, beqV4Fn, hCc, hEntry, hAllocas, hBlks, hHdr, hBlocks]
  rfl

/-! ## 7. Linear-Time Single-Block `raiseBlock` / `raiseFn` Reduction Lemmas -/

/-- Base case for pass-by-pass `raiseBlock` chaining. -/
theorem foldl_runL2PassBlock_nil (lm : LeakModel) (hints : L2Hints) (b : V4Block) :
    ([] : List L2PassKind).foldl (fun acc p => runL2PassBlock lm hints p acc) b = b := rfl

/-- Step case for pass-by-pass `raiseBlock` chaining (evaluating each pass on a concrete block). -/
theorem foldl_runL2PassBlock_cons (lm : LeakModel) (hints : L2Hints)
    (p : L2PassKind) (ps : List L2PassKind) {b0 b1 b2 : V4Block}
    (hStep : runL2PassBlock lm hints p b0 = b1)
    (hRest : ps.foldl (fun acc q => runL2PassBlock lm hints q acc) b1 = b2) :
    (p :: ps).foldl (fun acc q => runL2PassBlock lm hints q acc) b0 = b2 := by
  simp only [List.foldl_cons, hStep, hRest]

/-- Linear-time decomposition of `raiseBlock` via an explicit pass schedule and chained pass equalities. -/
theorem raiseBlock_eq (lm : LeakModel) (hints : L2Hints) {ps : List L2PassKind}
    {b0 bOut : V4Block}
    (hPasses : hints.passes = ps)
    (hChain : ps.foldl (fun acc p => runL2PassBlock lm hints p acc) b0 = bOut) :
    raiseBlock lm hints b0 = bOut := by
  unfold raiseBlock
  rw [hPasses, hChain]

/-- Store-free shortcut for `runL2PassBlock .erased hints .storeCoalesce`. -/
theorem runL2PassBlock_storeCoalesce_erased_of_countStores_zero (hints : L2Hints) (b : V4Block)
    (hEn : hints.storeCoalesceEnabled = true)
    (hZero : countStores b.ops = 0) :
    runL2PassBlock .erased hints .storeCoalesce b = b := by
  simp only [runL2PassBlock, hEn, ↓reduceIte]
  exact storeCoalesceBlock_of_countStores_zero hZero

/-- Explicit 4-step equality for `runL2PassBlock .erased hints .storeCoalesce`. -/
theorem runL2PassBlock_storeCoalesce_erased_eq (hints : L2Hints) {b b' : V4Block}
    (hEn : hints.storeCoalesceEnabled = true)
    (hEq : storeCoalesceBlockStep (storeCoalesceBlockStep
      (storeCoalesceBlockStep (storeCoalesceBlockStep b))) = b') :
    runL2PassBlock .erased hints .storeCoalesce b = b' := by
  simp only [runL2PassBlock, hEn, ↓reduceIte, hEq]

/-- Disabled `storeCoalesce` pass is the identity. -/
theorem runL2PassBlock_storeCoalesce_disabled (lm : LeakModel) (hints : L2Hints) (b : V4Block)
    (hDis : hints.storeCoalesceEnabled = false) :
    runL2PassBlock lm hints .storeCoalesce b = b := by
  simp only [runL2PassBlock, hDis, Bool.false_eq_true, ↓reduceIte]

/-- Traced-mode `storeCoalesce` pass is the identity. -/
theorem runL2PassBlock_storeCoalesce_traced (hints : L2Hints) (b : V4Block) :
    runL2PassBlock .traced hints .storeCoalesce b = b := by
  simp only [runL2PassBlock, ite_self]

/-- Linear-time equality wrapper for `runL2PassBlock lm hints .deadCodeElim`. -/
theorem runL2PassBlock_dce_eq (lm : LeakModel) (hints : L2Hints) {b b' : V4Block}
    (hEq : dceBlock lm (rawTableLookup hints.rawTable) b = b') :
    runL2PassBlock lm hints .deadCodeElim b = b' :=
  hEq

/-- Look up a single block `blkId` in `(raiseFn lm fn1 hints).blocks` by raising ONLY `b0`,
    without touching any other block of `fn1`. -/
theorem raiseFn_blocks_getElem?_eq_of_raiseBlock (lm : LeakModel) (fn1 : V4Fn) (hints : L2Hints)
    (blkId : BlockId) {b0 bOut : V4Block}
    (hRo : hints.rodata = [] ∨ fnHasSyscall fn1 = false)
    (hGet : fn1.blocks[blkId]? = some b0)
    (hRaise : raiseBlock lm hints b0 = bOut) :
    (raiseFn lm fn1 hints).blocks[blkId]? = some bOut := by
  rw [raiseFn_blocks_eq_map lm fn1 hints hRo, List.getElem?_map, hGet, Option.map_some, hRaise]

/-- Look up the entry block of `raiseFn lm fn1 hints` by raising ONLY `fn1`'s entry block. -/
theorem raiseFn_entry_block_eq_of_raiseBlock (lm : LeakModel) (fn1 : V4Fn) (hints : L2Hints)
    {b0 bOut : V4Block}
    (hRo : hints.rodata = [] ∨ fnHasSyscall fn1 = false)
    (hGet : fn1.blocks[fn1.entry]? = some b0)
    (hRaise : raiseBlock lm hints b0 = bOut) :
    (raiseFn lm fn1 hints).blocks[(raiseFn lm fn1 hints).entry]? = some bOut := by
  rw [(raiseFn_meta lm fn1 hints).2.1]
  exact raiseFn_blocks_getElem?_eq_of_raiseBlock lm fn1 hints fn1.entry hRo hGet hRaise

end ProofLib.V4.L2

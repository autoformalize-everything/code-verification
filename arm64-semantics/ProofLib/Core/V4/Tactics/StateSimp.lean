/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public import ProofLib.Core.V4.Shallow.CallSite
public import ProofLib.Core.V4.Shallow.ShallowState
public import ProofLib.Core.V4.Shallow.FlatFallback
public import ProofLib.Core.V4.Shallow.OriginsBudget

/-!
# ProofLib V4 Pointer-Cached `Sym.Simp` State Folding (`ProofLib.Core.V4.Tactics.StateSimp`)

- **Layer / Role**: ISA-agnostic V4 tactic library (`prooflib-core`, `Role::Proof`, zero target-ISA
  imports, zero extra axioms).
- **Attribution**: The pointer-cached `Sym.Simp` bottom-up state-folding architecture (registering
  a tight confluent `get_set` / `set_set_self` / record-projection / `BitVec` offset-association
  ruleset over Lean 4's maximally shared `Sym.Simp` engine so every shared state subterm is
  normalized once in `O(N)`) is adopted from Kraken's `StateSimp` design (`AeneasVerif/kraken`),
  re-implemented cleanly from scratch for ProofLib V4's `MemState`, `WorldState`, `FdTable`,
  `Val`/`Slice`, and `BitVec` address terms.
- **Exports**:
  - `@[v4_state_simp_rule]`: extensible `Lean.Meta.Sym.Simp` ruleset attribute.
  - Curated state-folding lemmas (`stateSimp_bv_add_assoc`, `stateSimp_val_as64`,
    `stateSimp_slice_fullOrigin_*`, etc.).
  - `runV4StateSimpGoal`, `runV4StateSimpHyp`, `runV4StateSimpExpr`: `MetaM` entry points for
    `v4_origin_rw`, `v4_vcgen`, and custom tactics.
  - `v4_state_simp` tactic (`v4_state_simp [extra,*] (at loc)?`).
-/

set_option autoImplicit false

namespace ProofLib.V4.Tactics

open ProofLib.V4 ProofLib.V4.Shallow

public section

/-! ## 1. Confluent State-Folding & Pointer-Offset Rewrite Lemmas -/

/-- Right-associate `BitVec` addition so consecutive constant offsets `(p + a) + b` fold via
    `evalGround` into `p + (a + b)` in a single bottom-up `Sym.Simp` pass (design adopted from
    Kraken's `StateSimp` `add_assoc_rev` rule). -/
theorem stateSimp_bv_add_assoc {n : Nat} (a b c : BitVec n) :
    (a + b) + c = a + (b + c) :=
  BitVec.add_assoc a b c

theorem stateSimp_bv_add_zero {n : Nat} (a : BitVec n) : a + 0 = a :=
  BitVec.add_zero a

theorem stateSimp_bv_zero_add {n : Nat} (a : BitVec n) : 0 + a = a :=
  BitVec.zero_add a

theorem stateSimp_bv_sub_zero {n : Nat} (a : BitVec n) : a - 0 = a :=
  BitVec.sub_zero a

theorem stateSimp_bv_sub_self {n : Nat} (a : BitVec n) : a - a = 0 :=
  BitVec.sub_self a

theorem stateSimp_bv_add_sub_cancel {n : Nat} (a b : BitVec n) : (a + b) - b = a := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, ← BitVec.sub_eq_add_neg, BitVec.sub_self,
    BitVec.add_zero]

theorem stateSimp_bv_sub_add_cancel {n : Nat} (a b : BitVec n) : (a - b) + b = a := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (-b) b, ← BitVec.sub_eq_add_neg,
    BitVec.sub_self, BitVec.add_zero]

theorem stateSimp_bv_ofNat_zero {n : Nat} : BitVec.ofNat n 0 = 0 := rfl

theorem stateSimp_val_as64 (x : BitVec 64) : Val.as64 (.int .w64 x) = x := rfl
theorem stateSimp_val_asBool (b : Bool) : Val.asBool (.bool b) = b := rfl

theorem stateSimp_slice_fullOrigin_origin (oid len : Nat) :
    (Slice.fullOrigin oid len).origin = oid := rfl
theorem stateSimp_slice_fullOrigin_off (oid len : Nat) :
    (Slice.fullOrigin oid len).off = 0 := rfl
theorem stateSimp_slice_fullOrigin_len (oid len : Nat) :
    (Slice.fullOrigin oid len).len = len := rfl

theorem stateSimp_slice_mk_origin (oid off len : Nat) : (Slice.mk oid off len).origin = oid := rfl
theorem stateSimp_slice_mk_off (oid off len : Nat) : (Slice.mk oid off len).off = off := rfl
theorem stateSimp_slice_mk_len (oid off len : Nat) : (Slice.mk oid off len).len = len := rfl

theorem stateSimp_envGet_zero (v : Val) (env : List Val) : envGet (v :: env) 0 = v := rfl
theorem stateSimp_envGet_succ (v : Val) (env : List Val) (n : Nat) :
    envGet (v :: env) (n + 1) = envGet env n := rfl
theorem stateSimp_envGetList_nil (env : List Val) : envGetList env [] = [] := rfl
theorem stateSimp_envGetList_cons (env : List Val) (v : VarId) (vs : List VarId) :
    envGetList env (v :: vs) = envGet env v :: envGetList env vs := rfl

theorem stateSimp_readOrigin_writeSlice_ne (st : MemState) {s : Slice} {oid : OriginId}
    (newBs : Bytes) (hne : oid ≠ s.origin) :
    (st.writeSlice s newBs).readOrigin oid = st.readOrigin oid :=
  readOrigin_writeOrigin_ne st _ hne

theorem stateSimp_readOrigin_storeVal_ne (st : MemState) (w : MemW) {s : Slice} {oid : OriginId}
    (v : Val) (hne : oid ≠ s.origin) :
    (st.storeVal w s v).readOrigin oid = st.readOrigin oid :=
  readOrigin_writeOrigin_ne st _ hne

theorem stateSimp_readSlice_storeVal_ne (st : MemState) (w : MemW) {s₁ s₂ : Slice} (v : Val)
    (hne : s₂.origin ≠ s₁.origin) :
    (st.storeVal w s₁ v).readSlice s₂ = st.readSlice s₂ :=
  readSlice_writeSlice_ne st _ hne

theorem stateSimp_readSlice_free_eq (st : MemState) (freeId : OriginId) (s : Slice) :
    (st.free freeId).readSlice s = st.readSlice s := rfl

theorem stateSimp_readSlice_alloc_lt (st : MemState) (o : Origin) (bs : Bytes) {s : Slice}
    (hlt : s.origin < st.origins.length) :
    (st.alloc o bs).1.readSlice s = st.readSlice s := by
  simp [MemState.readSlice, MemState.alloc, Nat.ne_of_lt hlt]

theorem stateSimp_origins_writeOrigin (st : MemState) (oid : OriginId) (newBs : Bytes) :
    (st.writeOrigin oid newBs).origins = st.origins := rfl

theorem stateSimp_origins_writeSlice (st : MemState) (s : Slice) (newBs : Bytes) :
    (st.writeSlice s newBs).origins = st.origins := rfl

theorem stateSimp_origins_storeVal (st : MemState) (w : MemW) (s : Slice) (v : Val) :
    (st.storeVal w s v).origins = st.origins := rfl

theorem stateSimp_origins_free_length (st : MemState) (oid : OriginId) :
    (st.free oid).origins.length = st.origins.length := by
  simp [MemState.free]

theorem stateSimp_origins_alloc_length (st : MemState) (o : Origin) (bs : Bytes) :
    (st.alloc o bs).1.origins.length = st.origins.length + 1 := by
  simp [MemState.alloc]

theorem stateSimp_readSlice_storeVal_eq (st : MemState) (w : MemW) {s : Slice} (v : Val)
    (hsLen : s.len = w.bytes) (hbound : s.off + s.len ≤ (st.bytes s.origin).length) :
    (st.storeVal w s v).readSlice s = Val.encodeLE w v :=
  readSlice_writeSlice_eq st (by rw [Val.encodeLE_length, hsLen]) hbound

theorem stateSimp_loadVal_writeSlice_ne (st : MemState) (w : MemW) {s₁ s₂ : Slice} (newBs : Bytes)
    (hne : s₂.origin ≠ s₁.origin) :
    (st.writeSlice s₁ newBs).loadVal w s₂ = st.loadVal w s₂ := by
  simp only [MemState.loadVal, readSlice_writeSlice_ne st newBs hne]

theorem stateSimp_loadVal_storeVal_ne (st : MemState) (w₁ w₂ : MemW) {s₁ s₂ : Slice} (v : Val)
    (hne : s₂.origin ≠ s₁.origin) :
    (st.storeVal w₁ s₁ v).loadVal w₂ s₂ = st.loadVal w₂ s₂ := by
  simp only [MemState.loadVal, stateSimp_readSlice_storeVal_ne st w₁ v hne]

theorem stateSimp_loadVal_writeOrigin_ne (st : MemState) (w : MemW) {oid : OriginId} {s : Slice}
    (newBs : Bytes) (hne : s.origin ≠ oid) :
    (st.writeOrigin oid newBs).loadVal w s = st.loadVal w s := by
  simp only [MemState.loadVal, readSlice_writeOrigin_ne st newBs hne]

theorem stateSimp_prod_fst {α β : Type} (a : α) (b : β) : (a, b).1 = a := rfl
theorem stateSimp_prod_snd {α β : Type} (a : α) (b : β) : (a, b).2 = b := rfl

/-- Named `Sym.Simp` attribute for extensible ProofLib V4 state-folding rules (design adopted
    from Kraken's `StateSimp`). -/
syntax (name := v4_state_simp_rule) "v4_state_simp_rule" : attr

/-- Pointer-cached `Sym.Simp` bottom-up state-folding tactic for `MemState`, `WorldState`,
    `FdTable`, `Val`/`Slice`, and `BitVec` pointer-offset expressions (design adopted from
    Kraken's `StateSimp`). Never unfolds `interp`, `interpWorld`, `wp*`, or `V4Fn`. -/
syntax (name := v4StateSimpStx)
  "v4_state_simp" (" [" term,* "]")? (Lean.Parser.Tactic.location)? : tactic

end

/-! ## 2. Pointer-Cached `Sym.Simp` Engine Implementation -/

public meta section

open Lean Meta Elab Tactic
open Lean.Meta.Sym
open Lean.Meta.Sym.Simp

/-- Persistent `Sym.Simp` extension for `@[v4_state_simp_rule]` (design adopted from Kraken's
    `StateSimp`). -/
public initialize v4StateSimpExt : SymSimpExtension ←
  registerSymSimpAttr `v4_state_simp_rule
    "ProofLib V4 pointer-cached Sym.Simp state-folding theorem (design adopted from Kraken)"

/-- Built-in curated `Sym.Simp` state-folding theorem set (never unfolds `interp`/`wp*`/`V4Fn`). -/
private def builtinStateSimpDecls : Array Name := #[
  -- MemState self-folding & read-after-write
  ``ProofLib.V4.Shallow.writeOrigin_writeOrigin_self,
  ``ProofLib.V4.Shallow.writeSlice_writeSlice_self,
  ``ProofLib.V4.Shallow.storeVal_storeVal_self,
  ``ProofLib.V4.Shallow.readOrigin_writeOrigin_eq,
  ``ProofLib.V4.Shallow.readOrigin_writeOrigin_ne,
  ``ProofLib.V4.Tactics.stateSimp_readOrigin_writeSlice_ne,
  ``ProofLib.V4.Tactics.stateSimp_readOrigin_storeVal_ne,
  ``ProofLib.V4.Shallow.readOrigin_writeSlice_full,
  ``ProofLib.V4.Shallow.readSlice_writeOrigin_ne,
  ``ProofLib.V4.Shallow.readSlice_writeSlice_ne,
  ``ProofLib.V4.Shallow.readSlice_writeSlice_eq,
  ``ProofLib.V4.Tactics.stateSimp_readSlice_storeVal_ne,
  ``ProofLib.V4.Tactics.stateSimp_readSlice_storeVal_eq,
  ``ProofLib.V4.Tactics.stateSimp_readSlice_free_eq,
  ``ProofLib.V4.Tactics.stateSimp_readSlice_alloc_lt,
  ``ProofLib.V4.Tactics.stateSimp_loadVal_writeSlice_ne,
  ``ProofLib.V4.Tactics.stateSimp_loadVal_storeVal_ne,
  ``ProofLib.V4.Tactics.stateSimp_loadVal_writeOrigin_ne,
  ``ProofLib.V4.Shallow.readOrigin_alloc_eq,
  ``ProofLib.V4.Shallow.readOrigin_alloc_lt,
  ``ProofLib.V4.Shallow.readOrigin_free_eq,
  ``ProofLib.V4.Shallow.readOrigin_applyConsumed_eq,
  ``ProofLib.V4.Shallow.readOrigin_applyFresh_lt,
  ``ProofLib.V4.Shallow.readOrigin_applyFresh_eq,
  ``ProofLib.V4.Shallow.readOrigin_applyWrites_immut,
  ``ProofLib.V4.Shallow.readOrigin_applyWrites_untouched,
  ``ProofLib.V4.Shallow.readOrigin_applyCall_immut,
  ``ProofLib.V4.Shallow.readOrigin_applyCall_untouched,
  ``ProofLib.V4.Shallow.readSlice_applyCall_immut,
  ``ProofLib.V4.Shallow.readOrigin_applyWrites_mut_full_1,
  ``ProofLib.V4.Shallow.readOrigin_applyCall_mut_full_1,
  ``ProofLib.V4.Shallow.readOrigin_applyCall_mut_full_ro_mut,
  ``ProofLib.V4.Shallow.readOrigin_applyCall_mut_full_mut_ro,
  ``ProofLib.V4.Shallow.readOrigin_applyCall_mut_full_ro_mut_mut_1,
  ``ProofLib.V4.Shallow.readOrigin_applyCall_mut_full_ro_mut_mut_2,
  -- MemState origins & budget preservation
  ``ProofLib.V4.Tactics.stateSimp_origins_writeOrigin,
  ``ProofLib.V4.Tactics.stateSimp_origins_writeSlice,
  ``ProofLib.V4.Tactics.stateSimp_origins_storeVal,
  ``ProofLib.V4.Tactics.stateSimp_origins_free_length,
  ``ProofLib.V4.Tactics.stateSimp_origins_alloc_length,
  ``ProofLib.V4.Shallow.applyWrites_origins,
  ``ProofLib.V4.Shallow.applyCall_consumed_nil_fresh_nil_origins,
  ``ProofLib.V4.Shallow.applyCall_origins_length,
  ``ProofLib.V4.Shallow.applyConsumed_origins_length,
  ``ProofLib.V4.Shallow.applyFresh_origins_length,
  ``ProofLib.V4.Shallow.MemState.liveBytes_writeOrigin,
  ``ProofLib.V4.Shallow.MemState.liveBytes_writeSlice,
  ``ProofLib.V4.Shallow.MemState.liveBytes_storeVal,
  ``ProofLib.V4.Shallow.MemState.liveBytes_applyWrites,
  ``ProofLib.V4.Shallow.MemState.liveBytes_alloc,
  ``ProofLib.V4.Shallow.MemState.liveBytes_alloc_free_cancel,
  ``ProofLib.V4.Shallow.MemState.liveCount_writeOrigin,
  ``ProofLib.V4.Shallow.MemState.liveCount_writeSlice,
  ``ProofLib.V4.Shallow.MemState.liveCount_storeVal,
  ``ProofLib.V4.Shallow.MemState.liveCount_applyWrites,
  ``ProofLib.V4.Shallow.MemState.liveCount_alloc,
  ``ProofLib.V4.Shallow.MemState.liveCount_alloc_free_cancel,
  -- WorldState projections & self-collapse
  ``ProofLib.V4.Shallow.WorldState.withMem_mem,
  ``ProofLib.V4.Shallow.WorldState.withMem_user,
  ``ProofLib.V4.Shallow.WorldState.withUser_mem,
  ``ProofLib.V4.Shallow.WorldState.withUser_user,
  ``ProofLib.V4.Shallow.WorldState.withMem_withMem,
  ``ProofLib.V4.Shallow.WorldState.withUser_withUser,
  ``ProofLib.V4.Shallow.WorldState.mk_mem,
  ``ProofLib.V4.Shallow.WorldState.mk_user,
  -- FdTable read-after-write & self-collapse
  ``ProofLib.V4.Shallow.setFd_eq,
  ``ProofLib.V4.Shallow.setFd_ne,
  ``ProofLib.V4.Shallow.setFd_setFd_self,
  ``ProofLib.V4.Shallow.openFd_eq,
  ``ProofLib.V4.Shallow.openFd_ne,
  ``ProofLib.V4.Shallow.openFd_openFd_self,
  ``ProofLib.V4.Shallow.openFd_setFd_self,
  ``ProofLib.V4.Shallow.closeFd_eq,
  ``ProofLib.V4.Shallow.closeFd_ne,
  ``ProofLib.V4.Shallow.readFd_ne,
  ``ProofLib.V4.Shallow.writeFd_ne,
  ``ProofLib.V4.Shallow.seekFd_eq,
  ``ProofLib.V4.Shallow.seekFd_ne,
  -- FlatSlab & Slice / Val / envGet projections
  ``ProofLib.V4.Shallow.FlatSlab.ofBytes_toBytes,
  ``ProofLib.V4.Shallow.FlatSlab.toBytes_writeRange,
  ``ProofLib.V4.Shallow.FlatSlab.toBytes_length,
  ``ProofLib.V4.Shallow.spliceBytes_full,
  ``ProofLib.V4.Tactics.stateSimp_val_as64,
  ``ProofLib.V4.Tactics.stateSimp_val_asBool,
  ``ProofLib.V4.Tactics.stateSimp_slice_fullOrigin_origin,
  ``ProofLib.V4.Tactics.stateSimp_slice_fullOrigin_off,
  ``ProofLib.V4.Tactics.stateSimp_slice_fullOrigin_len,
  ``ProofLib.V4.Tactics.stateSimp_slice_mk_origin,
  ``ProofLib.V4.Tactics.stateSimp_slice_mk_off,
  ``ProofLib.V4.Tactics.stateSimp_slice_mk_len,
  ``ProofLib.V4.Tactics.stateSimp_envGet_zero,
  ``ProofLib.V4.Tactics.stateSimp_envGet_succ,
  ``ProofLib.V4.Tactics.stateSimp_envGetList_nil,
  ``ProofLib.V4.Tactics.stateSimp_envGetList_cons,
  ``ProofLib.V4.Tactics.stateSimp_prod_fst,
  ``ProofLib.V4.Tactics.stateSimp_prod_snd,
  -- BitVec pointer-offset normalization
  ``ProofLib.V4.Tactics.stateSimp_bv_add_assoc,
  ``ProofLib.V4.Tactics.stateSimp_bv_add_zero,
  ``ProofLib.V4.Tactics.stateSimp_bv_zero_add,
  ``ProofLib.V4.Tactics.stateSimp_bv_sub_zero,
  ``ProofLib.V4.Tactics.stateSimp_bv_sub_self,
  ``ProofLib.V4.Tactics.stateSimp_bv_add_sub_cancel,
  ``ProofLib.V4.Tactics.stateSimp_bv_sub_add_cancel,
  ``ProofLib.V4.Tactics.stateSimp_bv_ofNat_zero,
  -- Lightweight propositional / equality cleanup
  ``eq_self, ``and_true, ``true_and, ``or_false, ``false_or,
  ``not_false_eq_true, ``not_true_eq_false
]

/-- Heads representing static IR AST literals that `Sym.Simp` should skip without descending
    into (keeps state folding `O(N)` even when `V4Fn` or `List Op` sits inside the goal). -/
private def skipStaticAstHeads : Array Name := #[
  ``ProofLib.V4.V4Fn.mk,
  ``ProofLib.V4.V4Block.mk,
  ``ProofLib.V4.Op.pure,
  ``ProofLib.V4.Op.load,
  ``ProofLib.V4.Op.store,
  ``ProofLib.V4.Op.call,
  ``ProofLib.V4.Op.callInd,
  ``ProofLib.V4.Op.syscall,
  ``ProofLib.V4.Op.isaRaw,
  ``ProofLib.V4.Op.assert,
  ``ProofLib.V4.Term.br,
  ``ProofLib.V4.Term.condBr,
  ``ProofLib.V4.Term.switch,
  ``ProofLib.V4.Term.ret,
  ``ProofLib.V4.Term.tailCall,
  ``ProofLib.V4.Term.tailCallInd,
  ``ProofLib.V4.Term.unreachable
]

/-- Pre-simproc that skips static IR AST constructors (`V4Fn`, `V4Block`, `Op`, `Term`) so
    `Sym.Simp` only traverses state, value, and address subterms. -/
private def skipStaticAstPre : Simproc := fun e => do
  if let some fnName := e.getAppFn.constName? then
    if skipStaticAstHeads.contains fnName then
      return .rfl (done := true)
  return .rfl

/-- `MetaM` fallback discharger for closed `decide` and linear arithmetic `omega` side goals. -/
private def metaDischargeSide (eInst : Expr) : MetaM (Option (Expr × Bool)) := do
  if !eInst.hasFVar && !eInst.hasMVar then
    let s ← saveState
    try
      let dec ← mkDecide eInst
      if ← isDefEq dec (mkConst ``true) then
        let prf ← mkDecideProof eInst
        return some (prf, false)
      restoreState s
    catch _ => restoreState s
  let s ← saveState
  try
    let mvar ← mkFreshExprSyntheticOpaqueMVar eInst
    let mut facts : List Expr := []
    for ldecl in (← getLCtx) do
      if !ldecl.isImplementationDetail then
        facts := ldecl.toExpr :: facts
    Lean.Elab.Tactic.Omega.omega facts mvar.mvarId!
    return some (← instantiateMVars mvar, true)
  catch _ =>
    restoreState s
    return none

/-- Fast `Sym.Simp.Discharger` for conditional state-folding rules (`oid₁ ≠ oid₂`, `i < len`,
    `fd₁ ≠ fd₂`, length bounds): tries recursive `Sym.Simp` + `evalGround`, then passes the
    simplified side condition to local context assumptions, ground `decide`, and bounded `omega`. -/
private def stateSimpDischarger : Discharger := fun e => do
  -- 1. Simplify the side condition itself first via recursive `Sym.Simp` (e.g. folding
  --    `0 < ((st.writeOrigin ...).free ...).origins.length` down to `0 < st0.origins.length`).
  let (eSimp, hSimp?, cd₁) : Expr × Option Expr × Bool ←
    if (← readThe Sym.Simp.Context).dischargeDepth > (← Sym.Simp.getConfig).maxDischargeDepth then
      pure (e, none, false)
    else
      withoutModifyingCache do
      withTheReader Sym.Simp.Context (fun ctx => { ctx with dischargeDepth := ctx.dischargeDepth + 1 }) do
        match (← Sym.Simp.simp e) with
        | .rfl _ cd => pure (e, none, cd)
        | .step e' h _ cd =>
          if e'.isTrue then
            return (e', some h, cd)
          else
            pure (e', some h, cd)
  if eSimp.isTrue then
    if let some h := hSimp? then
      return .solved (mkOfEqTrueCore e h) cd₁
  let wrapProof (prf : Expr) (cd : Bool) : Sym.Simp.SimpM DischargeResult := do
    match hSimp? with
    | none => return .solved prf cd
    | some hEq =>
      -- `hEq : e = eSimp`, `prf : eSimp` ↦ `Eq.mpr hEq prf : e`
      let mpr := mkApp4 (mkConst ``Eq.mpr [Level.zero]) e eSimp hEq prf
      return .solved mpr cd
  -- 2. Try local context assumptions on `eSimp`
  match (← dischargeAssumption eSimp) with
  | .solved prf cd₂ => wrapProof prf (cd₁ || cd₂)
  | .failed cd₂ =>
    let cd := cd₁ || cd₂
    -- 3. Try ground `decide` and `omega` in `MetaM` on the simplified side condition `eSimp`
    let eInst ← instantiateMVars eSimp
    match ← (metaDischargeSide eInst : MetaM _) with
    | some (prf, cd₃) => wrapProof prf (cd || cd₃)
    | none => return .failed true

/-- Build the `Sym.Simp.Theorems` table combining `@[v4_state_simp_rule]`, the built-in curated
    state-folding declarations, and any caller-supplied proof expressions. -/
public def mkStateSimpTheorems (extraThms : Array Expr := #[]) : MetaM Theorems := do
  let mut thms ← v4StateSimpExt.getTheorems
  for c in builtinStateSimpDecls do
    thms := thms.insert (← mkTheoremFromDecl c)
  for e in extraThms do
    let e ← instantiateMVars e
    if ← isProp (← inferType e) then
      thms := thms.insert (← mkTheoremFromExpr e)
  return thms

/-- Construct `Sym.Simp.Methods` running bottom-up pointer-cached state folding + `evalGround`
    + `simpControl` while skipping static IR AST constructors. -/
public def mkStateSimpMethods (extraThms : Array Expr := #[]) : MetaM Methods := do
  let thms ← mkStateSimpTheorems extraThms
  let rw := thms.rewrite stateSimpDischarger
  let post : Simproc := rw >> evalGround >> simpControl
  return { pre := skipStaticAstPre, post := post }

/-- Simplify a single expression `e` using pointer-cached `Sym.Simp` state folding.
    Returns `(e', proof?)` where `proof? : Option Expr` is `some h` with `h : e = e'` when
    progress was made, or `none` when `e` was already in normal form. -/
public def runV4StateSimpExpr (e : Expr) (extraThms : Array Expr := #[]) :
    MetaM (Expr × Option Expr) := SymM.run do
  let methods ← mkStateSimpMethods extraThms
  let e ← preprocessExpr e
  let res ← Sym.simp e methods
  match res with
  | .rfl .. => return (e, none)
  | .step e' h _ _ => return (e', some h)

/-- Simplify the target of `mvarId` using pointer-cached `Sym.Simp` state folding.
    Returns `none` if the goal simplified to `True` (and was closed), `some mvarId'` if
    simplified (or unchanged, preserving `mvarId`). -/
public def runV4StateSimpGoal (mvarId : MVarId) (extraThms : Array Expr := #[])
    (failIfUnchanged : Bool := false) : MetaM (Option MVarId) := SymM.run do
  let methods ← mkStateSimpMethods extraThms
  let mvarId' ← preprocessMVar mvarId
  match (← Sym.simpGoal mvarId' methods) with
  | .closed => return none
  | .goal g => return some g
  | .noProgress =>
    if failIfUnchanged then
      throwError "`v4_state_simp` made no progress"
    return some mvarId'

/-- Simplify a non-dependent hypothesis `fvarId` in `mvarId` using pointer-cached `Sym.Simp`
    state folding, replacing its type via `replaceLocalDecl`. -/
public def runV4StateSimpHyp (mvarId : MVarId) (fvarId : FVarId)
    (extraThms : Array Expr := #[]) : MetaM (Option (FVarId × MVarId)) := do
  let (ty, isLet) ← mvarId.withContext do
    let decl ← fvarId.getDecl
    return (decl.type, decl.isLet)
  if isLet then return some (fvarId, mvarId)
  let (ty', h?) ← mvarId.withContext (runV4StateSimpExpr ty extraThms)
  match h? with
  | none => return some (fvarId, mvarId)
  | some hEq =>
    let res ← mvarId.replaceLocalDecl fvarId ty' hEq
    return some (res.fvarId, res.mvarId)

@[tactic v4StateSimpStx]
public def evalV4StateSimp : Tactic := fun stx => withMainContext do
  let extraTerms : Array (TSyntax `term) := match stx with
    | `(tactic| v4_state_simp [$ts,*] $(_)?) => ts.getElems
    | _ => #[]
  let extraExprs ← extraTerms.mapM fun t => elabTerm t none
  let loc : Location := match stx with
    | `(tactic| v4_state_simp $[[$_ ,*]]? $locStx:location) => expandLocation locStx
    | _ => .targets #[] true
  let mut g ← getMainGoal
  match loc with
  | .wildcard =>
    let hyps ← g.getNondepPropHyps
    for fv in hyps do
      if let some (_, g') ← runV4StateSimpHyp g fv extraExprs then
        g := g'
    match (← runV4StateSimpGoal g extraExprs) with
    | none => replaceMainGoal []
    | some g' => replaceMainGoal [g']
  | .targets hyps simplifyTarget =>
    for hStx in hyps do
      let fvarId ← g.withContext (getFVarId hStx)
      if let some (_, g') ← runV4StateSimpHyp g fvarId extraExprs then
        g := g'
    if simplifyTarget then
      match (← runV4StateSimpGoal g extraExprs) with
      | none => replaceMainGoal []
      | some g' => replaceMainGoal [g']
    else
      replaceMainGoal [g]

end

end ProofLib.V4.Tactics

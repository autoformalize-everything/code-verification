/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Solvers.CondNormLemmas
public meta import Lean

/-!
# Support-Membership & Invariant-Transfer Lemmas & Registries (`ProofLib.Solvers.SupportSolveLemmas`)

- **Layer / Role**: Untrusted pure monadic support foundation (`ProofLib:Proof`, zero
  Mathlib/ISA/Iris/VCVio imports, zero extra axioms).
- **Purpose**:
  1. Registers `@[supp_simp]` (simp/inversion equations for monadic & relational support
     predicates) and `@[supp_inv]` (persistent registry of forward invariant-transfer lemmas).
  2. Proves polymorphic Mathlib-free support, `StateT`, `Option`, `Except`, `List`, and `Sum`
     inversion lemmas consumed by `supp_norm`, `supp_solve`, and `supp_solve!`.
-/

set_option autoImplicit false

/-- Extensible simplification & inversion set for `supp_norm`, `supp_solve`, and `supp_solve!`.
    Downstream libraries (e.g. `OracleComp.support`, `gsupp`, `supportWhere`, `MemWFRun`) register
    their `pure`/`bind`/`map`/`StateT` support characterizations with `@[supp_simp]`. -/
register_simp_attr supp_simp

public meta section

namespace AtomSep.Solvers

open Lean

/-- Persistent registry of declaration names tagged `@[supp_inv]` (invariant-transfer rules). -/
initialize suppInvExt : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun arrs =>
      arrs.foldl (fun acc arr =>
        arr.foldl (fun out n => if out.contains n then out else out.push n) acc) #[]
    addEntryFn := fun arr n => if arr.contains n then arr else arr.push n
  }

/-- Return all declaration names registered with `@[supp_inv]` in the current environment. -/
def getSuppInvDecls (env : Environment) : Array Name :=
  suppInvExt.getState env

/-- Tag an invariant-transfer lemma for automatic forward/backward use by `supp_norm`/`supp_solve`. -/
syntax (name := suppInvAttr) "supp_inv" : attr

initialize registerBuiltinAttribute {
  name := `suppInvAttr
  descr := "Register a support invariant-transfer lemma for `supp_norm` / `supp_solve`"
  add := fun decl _stx _kind => do
    modifyEnv fun env => suppInvExt.addEntry env decl
}

end AtomSep.Solvers

end

public section

namespace AtomSep.Solvers

universe u v w

/-! ## 1. `StateT` Structural Unfolding Lemmas (Any `Monad m`) -/

theorem stateT_run_pure {σ : Type u} {m : Type u → Type v} [Monad m] {α : Type u}
    (a : α) (s : σ) :
    (pure a : StateT σ m α).run s = pure (a, s) :=
  rfl

theorem stateT_run_bind {σ : Type u} {m : Type u → Type v} [Monad m] {α β : Type u}
    (x : StateT σ m α) (f : α → StateT σ m β) (s : σ) :
    (x >>= f).run s = x.run s >>= fun p => (f p.1).run p.2 :=
  rfl

theorem stateT_run_map {σ : Type u} {m : Type u → Type v} [Monad m] [LawfulMonad m] {α β : Type u}
    (f : α → β) (x : StateT σ m α) (s : σ) :
    (f <$> x).run s = (fun p : α × σ => (f p.1, p.2)) <$> x.run s := by
  change (x.run s >>= fun p => pure (f p.1, p.2)) = (fun p : α × σ => (f p.1, p.2)) <$> x.run s
  rw [map_eq_pure_bind]

theorem stateT_run_get {σ : Type u} {m : Type u → Type v} [Monad m] (s : σ) :
    (get : StateT σ m σ).run s = pure (s, s) :=
  rfl

theorem stateT_run_set {σ : Type u} {m : Type u → Type v} [Monad m] (s' s : σ) :
    (set s' : StateT σ m PUnit).run s = pure (PUnit.unit, s') :=
  rfl

theorem stateT_run_modify {σ : Type u} {m : Type u → Type v} [Monad m] (f : σ → σ) (s : σ) :
    (modify f : StateT σ m PUnit).run s = pure (PUnit.unit, f s) :=
  rfl

theorem stateT_run_modifyGet {σ : Type u} {m : Type u → Type v} [Monad m] {α : Type u}
    (f : σ → α × σ) (s : σ) :
    (modifyGet f : StateT σ m α).run s = pure (f s) :=
  rfl

theorem stateT_run_mk {σ : Type u} {m : Type u → Type v} {α : Type u}
    (f : σ → m (α × σ)) (s : σ) :
    (StateT.mk f).run s = f s :=
  rfl

theorem stateT_run_lift {σ : Type u} {m : Type u → Type v} [Monad m] {α : Type u}
    (x : m α) (s : σ) :
    (StateT.lift x : StateT σ m α).run s = x >>= fun a => pure (a, s) :=
  rfl

/-! ## 2. `List`, `Except`, `Option`, `Sum`, & `SeqRight` Support Lemmas -/

theorem seqRight_eq_bind {m : Type u → Type v} [Monad m] [LawfulMonad m] {α β : Type u}
    (x : m α) (y : m β) : (x *> y) = (x >>= fun _ => y) := by
  rw [seqRight_eq, map_eq_pure_bind, seq_eq_bind_map, bind_assoc]
  simp

theorem list_map_mem_iff {α β : Type u} (f : α → β) (xs : List α) (y : β) :
    y ∈ (f <$> xs) ↔ ∃ a, a ∈ xs ∧ f a = y := by
  change y ∈ xs.map f ↔ ∃ a, a ∈ xs ∧ f a = y
  exact List.mem_map

theorem except_map_eq_ok_iff {ε : Type u} {α : Type v} {β : Type w}
    (f : α → β) (m : Except ε α) (b : β) :
    Except.map f m = Except.ok b ↔ ∃ a, m = Except.ok a ∧ f a = b := by
  cases m with
  | error e => simp [Except.map]
  | ok a => simp [Except.map, eq_comm]

theorem except_fmap_eq_ok_iff {ε : Type u} {α β : Type v}
    (f : α → β) (m : Except ε α) (b : β) :
    (f <$> m) = Except.ok b ↔ ∃ a, m = Except.ok a ∧ f a = b :=
  except_map_eq_ok_iff f m b

theorem option_fmap_eq_some_iff {α β : Type u}
    (f : α → β) (m : Option α) (b : β) :
    (f <$> m) = some b ↔ ∃ a, m = some a ∧ f a = b :=
  option_map_eq_some_iff f m b

theorem sum_inl_ne_inr_eq {α : Type u} {β : Type v} (a : α) (b : β) :
    ((Sum.inl a : α ⊕ β) = Sum.inr b) = False := by
  simp

theorem sum_inr_ne_inl_eq {α : Type u} {β : Type v} (b : β) (a : α) :
    ((Sum.inr b : α ⊕ β) = Sum.inl a) = False := by
  simp

theorem option_pure_eq_some {α : Type u} (a : α) :
    (pure a : Option α) = some a :=
  rfl

theorem except_pure_eq_ok {ε : Type u} {α : Type v} (a : α) :
    (pure a : Except ε α) = Except.ok a :=
  rfl

theorem option_mem_pure_iff {α : Type u} (a x : α) :
    x ∈ (pure a : Option α) ↔ x = a := by
  change (pure a : Option α) = some x ↔ x = a
  simp [eq_comm]

theorem option_mem_bind_iff {α β : Type u} (m : Option α) (f : α → Option β) (b : β) :
    b ∈ (m >>= f) ↔ ∃ a, a ∈ m ∧ b ∈ f a := by
  change (m >>= f) = some b ↔ ∃ a, m = some a ∧ f a = some b
  exact option_bind_eq_some_iff m f b

theorem option_mem_map_iff {α β : Type u} (f : α → β) (m : Option α) (b : β) :
    b ∈ (f <$> m) ↔ ∃ a, a ∈ m ∧ f a = b := by
  change Option.map f m = some b ↔ ∃ a, m = some a ∧ f a = b
  exact option_map_eq_some_iff f m b

end AtomSep.Solvers

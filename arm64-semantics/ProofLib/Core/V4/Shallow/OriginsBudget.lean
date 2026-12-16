/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V4.Shallow.Origins
public import ProofLib.Core.V4.Shallow.AllocModel
public import ProofLib.Solvers.BoundSolveLemmas
public meta import Lean

/-!
# ProofLib V4 `Origins` Live-Bytes Accounting (`ProofLib.Core.V4.Shallow.OriginsBudget`)

- **Layer / Role**: ISA-agnostic shallow memory accounting layer (`prooflib-core`, `Role::Proof`,
  zero target-ISA imports).
- **Design**:
  1. Exposes `Origins.liveBytes`, `Origins.liveCount`, `MemState.liveBytes`, and
     `MemState.liveCount` directly on `Origins := List (Option Origin)` (`some orig` contributes
     `orig.ext.len` bytes and `1` live allocation; `none` tombstone contributes `0`).
  2. Registers `@[origin_budget_simp]` and proves `@[bound_simp]` delta equations for `alloc`,
     `free`, `writeOrigin`, `writeSlice`, `storeVal`, `applyWrites`, `applyFresh`,
     `applyConsumed`, `applyCall`, and `alloc`+`free` cancellation so `origin_budget_solve`
     discharges straight-line and loop `malloc`/`realloc`/`free` byte conservation in one call.
  3. Provides `OriginsAllocSync st a` synchronizing `MemState.liveBytes`/`liveCount` with
     `AllocState.liveBytes`/`liveAllocs` across allocation, deallocation, reallocation, and writes.
-/

set_option autoImplicit false

/-- Extensible simplification set for `origin_budget_norm` and `origin_budget_solve`. -/
register_simp_attr origin_budget_simp

namespace ProofLib.V4.Shallow

public section

/-! ## 1. `Origins` Live-Bytes & Live-Count Definitions -/

/-- Byte length contributed by one slot in `Origins` (`0` for a freed `none` tombstone). -/
@[expose] def Origin.slotBytes : Option Origin → Nat
  | some o => o.ext.len
  | none => 0

/-- Indicator (`1` if live, `0` if freed tombstone) for one slot in `Origins`. -/
@[expose] def Origin.slotLive : Option Origin → Nat
  | some _ => 1
  | none => 0

/-- Total live bytes across all non-tombstoned origins in `os`. -/
@[expose] def Origins.liveBytes (os : Origins) : Nat :=
  (os.map Origin.slotBytes).sum

/-- Total number of live (non-tombstoned) origins in `os`. -/
@[expose] def Origins.liveCount (os : Origins) : Nat :=
  (os.map Origin.slotLive).sum

/-- Total live bytes tracked in `st.origins`. -/
abbrev MemState.liveBytes (st : MemState) : Nat :=
  Origins.liveBytes st.origins

/-- Total live allocation count tracked in `st.origins`. -/
abbrev MemState.liveCount (st : MemState) : Nat :=
  Origins.liveCount st.origins

/-- Sum of declared extent lengths across a list of fresh `(Origin × Bytes)` allocations. -/
@[expose] def freshBytes (fresh : List (Origin × Bytes)) : Nat :=
  (fresh.map fun p => p.1.ext.len).sum

/-! ## 2. `Origins.liveBytes` & `Origins.liveCount` Algebraic Laws -/

@[bound_simp] theorem Origin.slotBytes_some (o : Origin) :
    Origin.slotBytes (some o) = o.ext.len := rfl

@[bound_simp] theorem Origin.slotBytes_none :
    Origin.slotBytes none = 0 := rfl

@[bound_simp] theorem Origin.slotLive_some (o : Origin) :
    Origin.slotLive (some o) = 1 := rfl

@[bound_simp] theorem Origin.slotLive_none :
    Origin.slotLive none = 0 := rfl

@[bound_simp] theorem Origins.liveBytes_nil :
    Origins.liveBytes [] = 0 := rfl

@[bound_simp] theorem Origins.liveBytes_cons (x : Option Origin) (os : Origins) :
    Origins.liveBytes (x :: os) = Origin.slotBytes x + Origins.liveBytes os := rfl

@[bound_simp] theorem Origins.liveBytes_append (os₁ os₂ : Origins) :
    Origins.liveBytes (os₁ ++ os₂) = Origins.liveBytes os₁ + Origins.liveBytes os₂ := by
  simp [Origins.liveBytes, List.map_append, List.sum_append]

@[bound_simp] theorem Origins.liveCount_nil :
    Origins.liveCount [] = 0 := rfl

@[bound_simp] theorem Origins.liveCount_cons (x : Option Origin) (os : Origins) :
    Origins.liveCount (x :: os) = Origin.slotLive x + Origins.liveCount os := rfl

@[bound_simp] theorem Origins.liveCount_append (os₁ os₂ : Origins) :
    Origins.liveCount (os₁ ++ os₂) = Origins.liveCount os₁ + Origins.liveCount os₂ := by
  simp [Origins.liveCount, List.map_append, List.sum_append]

@[bound_simp] theorem freshBytes_nil :
    freshBytes [] = 0 := rfl

@[bound_simp] theorem freshBytes_cons (p : Origin × Bytes) (rest : List (Origin × Bytes)) :
    freshBytes (p :: rest) = p.1.ext.len + freshBytes rest := rfl

@[bound_simp] theorem freshBytes_append (a b : List (Origin × Bytes)) :
    freshBytes (a ++ b) = freshBytes a + freshBytes b := by
  simp [freshBytes, List.map_append, List.sum_append]

private theorem list_sum_map_getElem?_le {α : Type} (f : α → Nat) :
    ∀ (xs : List α) (i : Nat) (x : α), xs[i]? = some x → f x ≤ (xs.map f).sum
  | [], _, _, h => by simp at h
  | a :: as, 0, x, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [List.map_cons, List.sum_cons]
      omega
  | a :: as, i + 1, x, h => by
      simp only [List.getElem?_cons_succ] at h
      have ih := list_sum_map_getElem?_le f as i x h
      simp only [List.map_cons, List.sum_cons]
      omega

private theorem list_sum_map_set_eq {α : Type} (f : α → Nat) :
    ∀ (xs : List α) (i : Nat) (old new : α),
      xs[i]? = some old →
      ((xs.set i new).map f).sum = (xs.map f).sum - f old + f new
  | [], _, _, _, h => by simp at h
  | a :: as, 0, old, new, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [List.set_cons_zero, List.map_cons, List.sum_cons]
      omega
  | a :: as, i + 1, old, new, h => by
      simp only [List.getElem?_cons_succ] at h
      have ih := list_sum_map_set_eq f as i old new h
      have hle := list_sum_map_getElem?_le f as i old h
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons, ih]
      omega

private theorem list_set_of_le_length {α : Type} :
    ∀ (xs : List α) (i : Nat) (new : α), xs.length ≤ i → xs.set i new = xs
  | [], _, _, _ => rfl
  | _ :: _, 0, _, hi => by simp at hi
  | a :: as, i + 1, new, hi => by
      simp only [List.set_cons_succ]
      rw [list_set_of_le_length as i new (by simp at hi; omega)]

/-- Any live origin at index `i` has byte length bounded by `Origins.liveBytes os`. -/
theorem Origins.liveBytes_getElem?_le {os : Origins} {i : Nat} {o : Origin}
    (h : os[i]? = some (some o)) : o.ext.len ≤ Origins.liveBytes os :=
  list_sum_map_getElem?_le Origin.slotBytes os i (some o) h

/-- Any live origin at index `i` witnesses `1 ≤ Origins.liveCount os`. -/
theorem Origins.liveCount_getElem?_pos {os : Origins} {i : Nat} {o : Origin}
    (h : os[i]? = some (some o)) : 1 ≤ Origins.liveCount os :=
  list_sum_map_getElem?_le Origin.slotLive os i (some o) h

/-- Tombstoning a live origin `o` at `i` subtracts exactly `o.ext.len` from `Origins.liveBytes os`. -/
theorem Origins.liveBytes_set_none_of_some {os : Origins} {i : Nat} {o : Origin}
    (h : os[i]? = some (some o)) :
    Origins.liveBytes (os.set i none) = Origins.liveBytes os - o.ext.len := by
  have eq := list_sum_map_set_eq Origin.slotBytes os i (some o) none h
  simpa [Origins.liveBytes, Origin.slotBytes] using eq

/-- Tombstoning an already-freed slot leaves `Origins.liveBytes os` unchanged. -/
theorem Origins.liveBytes_set_none_of_none {os : Origins} {i : Nat}
    (h : os[i]? = some none) :
    Origins.liveBytes (os.set i none) = Origins.liveBytes os := by
  have eq := list_sum_map_set_eq Origin.slotBytes os i none none h
  simpa [Origins.liveBytes, Origin.slotBytes] using eq

/-- Tombstoning any index never increases `Origins.liveBytes os`. -/
theorem Origins.liveBytes_set_none_le (os : Origins) (i : Nat) :
    Origins.liveBytes (os.set i none) ≤ Origins.liveBytes os := by
  rcases Nat.lt_or_ge i os.length with hlt | hge
  · have hsome : os[i]? = some (os[i]'hlt) := List.getElem?_eq_getElem hlt
    cases hslot : os[i]'hlt with
    | none =>
        rw [hslot] at hsome
        rw [Origins.liveBytes_set_none_of_none hsome]
        exact Nat.le_refl _
    | some o =>
        rw [hslot] at hsome
        rw [Origins.liveBytes_set_none_of_some hsome]
        exact Nat.sub_le _ _
  · rw [list_set_of_le_length os i none hge]
    exact Nat.le_refl _

/-- Tombstoning a live origin `o` at `i` decrements `Origins.liveCount os` by `1`. -/
theorem Origins.liveCount_set_none_of_some {os : Origins} {i : Nat} {o : Origin}
    (h : os[i]? = some (some o)) :
    Origins.liveCount (os.set i none) = Origins.liveCount os - 1 := by
  have eq := list_sum_map_set_eq Origin.slotLive os i (some o) none h
  simpa [Origins.liveCount, Origin.slotLive] using eq

/-- Tombstoning an already-freed slot leaves `Origins.liveCount os` unchanged. -/
theorem Origins.liveCount_set_none_of_none {os : Origins} {i : Nat}
    (h : os[i]? = some none) :
    Origins.liveCount (os.set i none) = Origins.liveCount os := by
  have eq := list_sum_map_set_eq Origin.slotLive os i none none h
  simpa [Origins.liveCount, Origin.slotLive] using eq

/-- Tombstoning any index never increases `Origins.liveCount os`. -/
theorem Origins.liveCount_set_none_le (os : Origins) (i : Nat) :
    Origins.liveCount (os.set i none) ≤ Origins.liveCount os := by
  rcases Nat.lt_or_ge i os.length with hlt | hge
  · have hsome : os[i]? = some (os[i]'hlt) := List.getElem?_eq_getElem hlt
    cases hslot : os[i]'hlt with
    | none =>
        rw [hslot] at hsome
        rw [Origins.liveCount_set_none_of_none hsome]
        exact Nat.le_refl _
    | some o =>
        rw [hslot] at hsome
        rw [Origins.liveCount_set_none_of_some hsome]
        exact Nat.sub_le _ _
  · rw [list_set_of_le_length os i none hge]
    exact Nat.le_refl _

/-! ## 3. `MemState.liveBytes` & `MemState.liveCount` Transition Equations -/

@[bound_simp] theorem MemState.liveBytes_writeOrigin
    (st : MemState) (oid : OriginId) (newBs : Bytes) :
    (st.writeOrigin oid newBs).liveBytes = st.liveBytes := rfl

@[bound_simp] theorem MemState.liveCount_writeOrigin
    (st : MemState) (oid : OriginId) (newBs : Bytes) :
    (st.writeOrigin oid newBs).liveCount = st.liveCount := rfl

@[bound_simp] theorem MemState.liveBytes_writeSlice
    (st : MemState) (s : Slice) (newBs : Bytes) :
    (st.writeSlice s newBs).liveBytes = st.liveBytes := rfl

@[bound_simp] theorem MemState.liveCount_writeSlice
    (st : MemState) (s : Slice) (newBs : Bytes) :
    (st.writeSlice s newBs).liveCount = st.liveCount := rfl

@[bound_simp] theorem MemState.liveBytes_storeVal
    (st : MemState) (w : MemW) (s : Slice) (v : Val) :
    (st.storeVal w s v).liveBytes = st.liveBytes := rfl

@[bound_simp] theorem MemState.liveCount_storeVal
    (st : MemState) (w : MemW) (s : Slice) (v : Val) :
    (st.storeVal w s v).liveCount = st.liveCount := rfl

@[bound_simp] theorem MemState.liveBytes_alloc
    (st : MemState) (o : Origin) (bs : Bytes) :
    (st.alloc o bs).1.liveBytes = st.liveBytes + o.ext.len := by
  simp [MemState.liveBytes, MemState.alloc, Origins.liveBytes_append, Origins.liveBytes_cons,
    Origins.liveBytes_nil, Origin.slotBytes]

@[bound_simp] theorem MemState.liveCount_alloc
    (st : MemState) (o : Origin) (bs : Bytes) :
    (st.alloc o bs).1.liveCount = st.liveCount + 1 := by
  simp [MemState.liveCount, MemState.alloc, Origins.liveCount_append, Origins.liveCount_cons,
    Origins.liveCount_nil, Origin.slotLive]

theorem MemState.liveBytes_free_of_some {st : MemState} {oid : OriginId} {o : Origin}
    (h : st.origins[oid]? = some (some o)) :
    (st.free oid).liveBytes = st.liveBytes - o.ext.len :=
  Origins.liveBytes_set_none_of_some h

theorem MemState.liveCount_free_of_some {st : MemState} {oid : OriginId} {o : Origin}
    (h : st.origins[oid]? = some (some o)) :
    (st.free oid).liveCount = st.liveCount - 1 :=
  Origins.liveCount_set_none_of_some h

theorem MemState.liveBytes_free_le (st : MemState) (oid : OriginId) :
    (st.free oid).liveBytes ≤ st.liveBytes :=
  Origins.liveBytes_set_none_le st.origins oid

theorem MemState.liveCount_free_le (st : MemState) (oid : OriginId) :
    (st.free oid).liveCount ≤ st.liveCount :=
  Origins.liveCount_set_none_le st.origins oid

/-- Allocating `(o, bs)` and freeing the returned `oid` restores exact `liveBytes`. -/
@[bound_simp] theorem MemState.liveBytes_alloc_free_cancel
    (st : MemState) (o : Origin) (bs : Bytes) :
    ((st.alloc o bs).1.free (st.alloc o bs).2).liveBytes = st.liveBytes := by
  have hget : (st.alloc o bs).1.origins[(st.alloc o bs).2]? = some (some o) := by
    simp [MemState.alloc]
  rw [MemState.liveBytes_free_of_some hget, MemState.liveBytes_alloc]
  omega

/-- Allocating `(o, bs)` and freeing the returned `oid` restores exact `liveCount`. -/
@[bound_simp] theorem MemState.liveCount_alloc_free_cancel
    (st : MemState) (o : Origin) (bs : Bytes) :
    ((st.alloc o bs).1.free (st.alloc o bs).2).liveCount = st.liveCount := by
  have hget : (st.alloc o bs).1.origins[(st.alloc o bs).2]? = some (some o) := by
    simp [MemState.alloc]
  rw [MemState.liveCount_free_of_some hget, MemState.liveCount_alloc]
  omega

@[bound_simp] theorem MemState.liveBytes_applyWrites
    (st : MemState) (params : List Bool) (σ : List Slice) (outs : List Bytes) :
    (st.applyWrites params σ outs).liveBytes = st.liveBytes := by
  simp [MemState.liveBytes, applyWrites_origins]

@[bound_simp] theorem MemState.liveCount_applyWrites
    (st : MemState) (params : List Bool) (σ : List Slice) (outs : List Bytes) :
    (st.applyWrites params σ outs).liveCount = st.liveCount := by
  simp [MemState.liveCount, applyWrites_origins]

@[bound_simp] theorem MemState.liveBytes_applyFresh
    (st : MemState) (fresh : List (Origin × Bytes)) :
    (st.applyFresh fresh).liveBytes = st.liveBytes + freshBytes fresh := by
  induction fresh generalizing st with
  | nil => simp [MemState.applyFresh, freshBytes]
  | cons p rest ih =>
      simp only [MemState.applyFresh, ih, MemState.liveBytes_alloc, freshBytes_cons]
      omega

@[bound_simp] theorem MemState.liveCount_applyFresh
    (st : MemState) (fresh : List (Origin × Bytes)) :
    (st.applyFresh fresh).liveCount = st.liveCount + fresh.length := by
  induction fresh generalizing st with
  | nil => simp [MemState.applyFresh]
  | cons p rest ih =>
      simp only [MemState.applyFresh, ih, MemState.liveCount_alloc, List.length_cons]
      omega

@[bound_simp] theorem MemState.liveBytes_applyConsumed_nil
    (st : MemState) (σ : List Slice) :
    (st.applyConsumed σ []).liveBytes = st.liveBytes := rfl

@[bound_simp] theorem MemState.liveCount_applyConsumed_nil
    (st : MemState) (σ : List Slice) :
    (st.applyConsumed σ []).liveCount = st.liveCount := rfl

theorem MemState.liveBytes_applyConsumed_le
    (st : MemState) (σ : List Slice) (consumed : List Nat) :
    (st.applyConsumed σ consumed).liveBytes ≤ st.liveBytes := by
  induction consumed generalizing st with
  | nil => exact Nat.le_refl _
  | cons k ks ih =>
      simp only [MemState.applyConsumed]
      cases σ[k]? with
      | none => exact ih st
      | some s => exact Nat.le_trans (ih _) (MemState.liveBytes_free_le st s.origin)

theorem MemState.liveCount_applyConsumed_le
    (st : MemState) (σ : List Slice) (consumed : List Nat) :
    (st.applyConsumed σ consumed).liveCount ≤ st.liveCount := by
  induction consumed generalizing st with
  | nil => exact Nat.le_refl _
  | cons k ks ih =>
      simp only [MemState.applyConsumed]
      cases σ[k]? with
      | none => exact ih st
      | some s => exact Nat.le_trans (ih _) (MemState.liveCount_free_le st s.origin)

theorem MemState.liveBytes_applyConsumed_singleton
    {st : MemState} {σ : List Slice} {k : Nat} {s : Slice} {o : Origin}
    (hs : σ[k]? = some s) (ho : st.origins[s.origin]? = some (some o)) :
    (st.applyConsumed σ [k]).liveBytes = st.liveBytes - o.ext.len := by
  simp only [MemState.applyConsumed, hs]
  exact MemState.liveBytes_free_of_some ho

theorem MemState.liveCount_applyConsumed_singleton
    {st : MemState} {σ : List Slice} {k : Nat} {s : Slice} {o : Origin}
    (hs : σ[k]? = some s) (ho : st.origins[s.origin]? = some (some o)) :
    (st.applyConsumed σ [k]).liveCount = st.liveCount - 1 := by
  simp only [MemState.applyConsumed, hs]
  exact MemState.liveCount_free_of_some ho

@[bound_simp] theorem MemState.liveBytes_applyCall_consumed_nil
    (st : MemState) (params : List Bool) (σ : List Slice) (outs : List Bytes)
    (fresh : List (Origin × Bytes)) :
    (st.applyCall params σ outs [] fresh).liveBytes = st.liveBytes + freshBytes fresh := by
  simp [MemState.applyCall, MemState.liveBytes_applyFresh, MemState.liveBytes_applyConsumed_nil,
    MemState.liveBytes_applyWrites]

@[bound_simp] theorem MemState.liveCount_applyCall_consumed_nil
    (st : MemState) (params : List Bool) (σ : List Slice) (outs : List Bytes)
    (fresh : List (Origin × Bytes)) :
    (st.applyCall params σ outs [] fresh).liveCount = st.liveCount + fresh.length := by
  simp [MemState.applyCall, MemState.liveCount_applyFresh, MemState.liveCount_applyConsumed_nil,
    MemState.liveCount_applyWrites]

/-- Exact `liveBytes` update for a single-consumed-origin call (e.g., `free` or `realloc`). -/
theorem MemState.liveBytes_applyCall_consumed_singleton
    {st : MemState} {params : List Bool} {σ : List Slice} {outs : List Bytes}
    {k : Nat} {s : Slice} {o : Origin} {fresh : List (Origin × Bytes)}
    (hs : σ[k]? = some s) (ho : st.origins[s.origin]? = some (some o)) :
    (st.applyCall params σ outs [k] fresh).liveBytes =
      st.liveBytes - o.ext.len + freshBytes fresh := by
  unfold MemState.applyCall
  rw [MemState.liveBytes_applyFresh]
  have ho' : (st.applyWrites params σ outs).origins[s.origin]? = some (some o) := by
    rw [applyWrites_origins]; exact ho
  rw [MemState.liveBytes_applyConsumed_singleton hs ho', MemState.liveBytes_applyWrites]

/-- Exact `liveCount` update for a single-consumed-origin call (e.g., `free` or `realloc`). -/
theorem MemState.liveCount_applyCall_consumed_singleton
    {st : MemState} {params : List Bool} {σ : List Slice} {outs : List Bytes}
    {k : Nat} {s : Slice} {o : Origin} {fresh : List (Origin × Bytes)}
    (hs : σ[k]? = some s) (ho : st.origins[s.origin]? = some (some o)) :
    (st.applyCall params σ outs [k] fresh).liveCount =
      st.liveCount - 1 + fresh.length := by
  unfold MemState.applyCall
  rw [MemState.liveCount_applyFresh]
  have ho' : (st.applyWrites params σ outs).origins[s.origin]? = some (some o) := by
    rw [applyWrites_origins]; exact ho
  rw [MemState.liveCount_applyConsumed_singleton hs ho', MemState.liveCount_applyWrites]

theorem MemState.liveBytes_applyCall_le
    (st : MemState) (params : List Bool) (σ : List Slice) (outs : List Bytes)
    (consumed : List Nat) (fresh : List (Origin × Bytes)) :
    (st.applyCall params σ outs consumed fresh).liveBytes ≤
      st.liveBytes + freshBytes fresh := by
  unfold MemState.applyCall
  rw [MemState.liveBytes_applyFresh]
  have hle := MemState.liveBytes_applyConsumed_le (st.applyWrites params σ outs) σ consumed
  rw [MemState.liveBytes_applyWrites] at hle
  omega

/-! ## 4. Synchronization Between `Origins` and `AllocState` (`OriginsAllocSync`) -/

/-- Synchronizes `MemState`'s live origin accounting (`liveBytes`, `liveCount`) with the orthogonal
    `AllocState` (`liveBytes`, `liveAllocs`), allowing `origin_budget_solve` to transfer bounds
    between `Origins` and `AllocModel` directly. -/
@[expose] def OriginsAllocSync (st : MemState) (a : AllocState) : Prop :=
  st.liveBytes = a.liveBytes ∧ st.liveCount = a.liveAllocs

theorem OriginsAllocSync.empty :
    OriginsAllocSync { origins := [], bytes := fun _ => [] } AllocState.empty :=
  ⟨rfl, rfl⟩

theorem OriginsAllocSync.writeOrigin {st : MemState} {a : AllocState}
    (h : OriginsAllocSync st a) (oid : OriginId) (newBs : Bytes) :
    OriginsAllocSync (st.writeOrigin oid newBs) a := h

theorem OriginsAllocSync.writeSlice {st : MemState} {a : AllocState}
    (h : OriginsAllocSync st a) (s : Slice) (newBs : Bytes) :
    OriginsAllocSync (st.writeSlice s newBs) a := h

theorem OriginsAllocSync.storeVal {st : MemState} {a : AllocState}
    (h : OriginsAllocSync st a) (w : MemW) (s : Slice) (v : Val) :
    OriginsAllocSync (st.storeVal w s v) a := h

theorem OriginsAllocSync.alloc {st : MemState} {a : AllocState}
    (h : OriginsAllocSync st a) (o : Origin) (bs : Bytes) :
    OriginsAllocSync (st.alloc o bs).1 (a.recordAlloc o.ext.len) := by
  rcases h with ⟨hb, hc⟩
  exact ⟨by rw [MemState.liveBytes_alloc, hb]; rfl, by rw [MemState.liveCount_alloc, hc]; rfl⟩

theorem OriginsAllocSync.free {st : MemState} {a : AllocState} {oid : OriginId} {o : Origin}
    (h : OriginsAllocSync st a) (ho : st.origins[oid]? = some (some o)) :
    OriginsAllocSync (st.free oid) (a.recordFree o.ext.len) := by
  rcases h with ⟨hb, hc⟩
  exact ⟨by rw [MemState.liveBytes_free_of_some ho, hb]; rfl,
    by rw [MemState.liveCount_free_of_some ho, hc]; rfl⟩

theorem OriginsAllocSync.realloc {st : MemState} {a : AllocState} {oid : OriginId}
    {oOld oNew : Origin} {newBs : Bytes}
    (h : OriginsAllocSync st a) (ho : st.origins[oid]? = some (some oOld)) :
    OriginsAllocSync ((st.free oid).alloc oNew newBs).1
      (a.recordReallocGrow oOld.ext.len oNew.ext.len) := by
  rcases h with ⟨hb, hc⟩
  have hpos := Origins.liveCount_getElem?_pos ho
  refine ⟨?_, ?_⟩
  · rw [MemState.liveBytes_alloc, MemState.liveBytes_free_of_some ho, hb]; rfl
  · rw [MemState.liveCount_alloc, MemState.liveCount_free_of_some ho]
    simp only [AllocState.recordReallocGrow]
    dsimp only [MemState.liveCount] at hc ⊢
    omega

/-- Iterate a `MemState` transition `n` times (Mathlib-free loop conservation helper). -/
@[expose] def iterMemStep (step : MemState → MemState) : Nat → MemState → MemState
  | 0, st => st
  | n + 1, st => iterMemStep step n (step st)

/-- Loop conservation helper: if every iteration preserves `liveBytes` and `liveCount` (e.g.,
    allocates temporary buffers and frees them before returning to the loop header), then
    `n` iterations preserve both `liveBytes` and `liveCount`. -/
theorem liveBytes_iter_preserved (step : MemState → MemState)
    (hstep : ∀ s, (step s).liveBytes = s.liveBytes ∧ (step s).liveCount = s.liveCount)
    (n : Nat) (st : MemState) :
    (iterMemStep step n st).liveBytes = st.liveBytes ∧
    (iterMemStep step n st).liveCount = st.liveCount := by
  induction n generalizing st with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
      simp only [iterMemStep]
      have ⟨h1, h2⟩ := ih (step st)
      have ⟨h3, h4⟩ := hstep st
      exact ⟨h1.trans h3, h2.trans h4⟩

end

end ProofLib.V4.Shallow

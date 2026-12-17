/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V4.Core.IR
public import ProofLib.Core.Dfrac
public import ProofLib.IPM.Core
public import AsmCore.Linux.Effects

/-!
# ProofLib V4 Shallow Origin Memory & Call Summaries (`ProofLib.Core.V4.Shallow.Origins`)

- **Layer / Role**: ISA-agnostic shallow memory & summary layer (`prooflib-core`, `Role::Proof`,
  zero target-ISA imports).
- **Design**:
  1. **Dynamic law-free `Origins` + `MemState`**: `Origins := List (Option Origin)` where `none`
     marks a freed slot so all surviving `OriginId` indices remain stable across `alloc` and
     `free`. Framing untouched literal origin IDs across stacked `writeOrigin`, `writeSlice`,
     `alloc`, `free`, and `applyCall` updates reduces definitionally (`rfl`).
  2. **Polymorphic separation-logic interpretation (`interp`)**: directly interprets a `MemState`
     into any `[AtomSep.IPM.IpmLogic Prop_]` carrier as an iterated separating conjunction of
     `ptsTo` assertions — zero law bundles and zero all-pairs disjointness fields.
  3. **Origin-generic `CallSummary`, `InstOk`, & `CtCallSummary`**: parameterizes subroutine
     summaries over mutability masks (`params : List Bool`), slice instantiations (`σ : List Slice`),
     consumed/freed origins, newly allocated origins, and optional constant-time effect deltas
     (`ctDelta`) matching the `∀ pub, ∃ ctDelta, ∀ sec` quantifier order.
-/

set_option autoImplicit false

public section

namespace ProofLib.V4.Shallow

open AtomSep AtomSep.IPM ProofLib.V4

/-! ## 1. Core Origin Memory Types -/

/-- Stable index into `Origins` identifying a logical memory origin. -/
abbrev OriginId := Nat

/-- Flat byte sequence backing a memory origin or slice. -/
abbrev Bytes := List (BitVec 8)

/-- Address extent `[base, base + len)` of a logical memory origin. -/
structure Extent where
  base : BitVec 64
  len : Nat
  deriving Repr, Inhabited

@[expose] section
deriving instance DecidableEq for Extent
end

/-- Non-wrapping virtual-address extent (`base + len ≤ 2^64`). -/
@[expose] def Extent.NoWrap (e : Extent) : Prop :=
  e.base.toNat + e.len ≤ 2 ^ 64

/-- Ownership mutability mode of a memory origin (`mut` = full exclusive, `immut q` = fractional). -/
inductive Kind where
  | mut
  | immut (q : AtomSep.Dfrac)
  deriving Repr, Inhabited

@[expose] section
deriving instance DecidableEq for Kind
end

/-- Discardable fraction associated with an origin `Kind`. -/
@[expose, reducible] def Kind.dq : Kind → AtomSep.Dfrac
  | .mut => .full
  | .immut q => q

/-- Whether an origin `Kind` grants exclusive write permission. -/
@[expose, reducible] def Kind.isMut : Kind → Bool
  | .mut => true
  | .immut _ => false

/-- Descriptor for one logical memory origin. -/
structure Origin where
  kind : Kind
  ext : Extent
  deriving Repr, Inhabited

@[expose] section
deriving instance DecidableEq for Origin
end

/-- Dynamic table of logical memory origins (`none` denotes a freed slot; live IDs stay stable). -/
abbrev Origins := List (Option Origin)

/-- Functional map from `OriginId` to its current byte contents. -/
abbrev Contents := OriginId → Bytes

/-- Shallow origin-indexed memory state. -/
structure MemState where
  origins : Origins
  bytes : Contents

instance : Inhabited MemState := ⟨{ origins := [], bytes := fun _ => [] }⟩

/-- Byte sub-slice `[off, off + len)` inside a logical memory origin. -/
structure Slice where
  origin : OriginId
  off : Nat
  len : Nat
  deriving Repr, Inhabited

@[expose] section
deriving instance DecidableEq for Slice
end

/-! ## 2. Predicates & Shallow Memory Operations -/

/-- `s` refers to an in-bounds sub-slice of a live, non-wrapping mutable origin in `os`. -/
@[expose] def Writable (os : Origins) (s : Slice) : Prop :=
  ∃ o, os[s.origin]? = some (some o) ∧ o.kind = .mut ∧ o.ext.NoWrap ∧ s.off + s.len ≤ o.ext.len

/-- Concrete address `addr` of width `bytes` resolves to an in-bounds sub-slice `s` of a live,
    non-wrapping origin in `os`. -/
@[expose] def Resolves (os : Origins) (addr : BitVec 64) (bytes : Nat) (s : Slice) : Prop :=
  s.len = bytes ∧ ∃ o, os[s.origin]? = some (some o) ∧ o.ext.NoWrap ∧ s.off + s.len ≤ o.ext.len ∧
    addr = o.ext.base + BitVec.ofNat 64 s.off

/-- Every live origin `i` in `st` has byte length matching its declared extent length. -/
@[expose] def MemState.WellSized (st : MemState) : Prop :=
  ∀ i o, st.origins[i]? = some (some o) → (st.bytes i).length = o.ext.len

/-- Read slice `s` from `st`. -/
@[expose] def MemState.readSlice (st : MemState) (s : Slice) : Bytes :=
  ((st.bytes s.origin).drop s.off).take s.len

/-- Read the full byte contents of origin `oid` from `st`. -/
@[expose] def MemState.readOrigin (st : MemState) (oid : OriginId) : Bytes :=
  st.bytes oid

/-- Replace the half-open byte range `[off, off + len)` of `bs` with `newBs`. -/
@[expose] def spliceBytes (bs : Bytes) (off len : Nat) (newBs : Bytes) : Bytes :=
  bs.take off ++ newBs ++ bs.drop (off + len)

/-- Overwrite the full byte contents of origin `oid`, preserving all other origin IDs by `rfl`. -/
@[expose] def MemState.writeOrigin (st : MemState) (oid : OriginId) (newBs : Bytes) : MemState :=
  { origins := st.origins, bytes := fun i => if i == oid then newBs else st.bytes i }

/-- Overwrite slice `s` with `newBs`, preserving all other origins by `rfl`. -/
@[expose] def MemState.writeSlice (st : MemState) (s : Slice) (newBs : Bytes) : MemState :=
  st.writeOrigin s.origin (spliceBytes (st.bytes s.origin) s.off s.len newBs)

/-- Dynamically allocate a fresh origin at `oid := st.origins.length` with initial bytes `bs`. -/
@[expose] def MemState.alloc (st : MemState) (o : Origin) (bs : Bytes) : MemState × OriginId :=
  let oid := st.origins.length
  ({ origins := st.origins ++ [some o]
     bytes := fun i => if i == oid then bs else st.bytes i }, oid)

/-- Free origin `oid` by tombstoning its slot to `none`; all other IDs keep their index and bytes. -/
@[expose] def MemState.free (st : MemState) (oid : OriginId) : MemState :=
  { origins := st.origins.set oid none, bytes := st.bytes }

/-- Apply slice writes for each parameter position `k` with `params[k] = true` (`outs` is aligned
    positionally with `params` and `σ`; immutable positions are skipped). -/
@[expose] def MemState.applyWrites (st : MemState) :
    List Bool → List Slice → List Bytes → MemState
  | true :: ps, s :: ss, out :: os => (st.writeSlice s out).applyWrites ps ss os
  | false :: ps, _ :: ss, _ :: os => st.applyWrites ps ss os
  | _, _, _ => st

/-- Free each origin referenced by parameter index `k ∈ consumed` via `σ[k]?`. -/
@[expose] def MemState.applyConsumed (st : MemState) (σ : List Slice) : List Nat → MemState
  | [] => st
  | k :: ks =>
      match σ[k]? with
      | some s => (st.free s.origin).applyConsumed σ ks
      | none => st.applyConsumed σ ks

/-- Append a list of freshly allocated `(Origin × Bytes)` entries in order. -/
@[expose] def MemState.applyFresh (st : MemState) : List (Origin × Bytes) → MemState
  | [] => st
  | (o, bs) :: rest => (st.alloc o bs).1.applyFresh rest

/-- Apply a call summary's memory transition: perform slice writes for `params[k] = true`,
    free origins at `σ[k]` for `k ∈ consumed`, and append `fresh` origins. -/
@[expose] def MemState.applyCall (st : MemState) (params : List Bool) (σ : List Slice)
    (outs : List Bytes) (consumed : List Nat) (fresh : List (Origin × Bytes)) : MemState :=
  ((st.applyWrites params σ outs).applyConsumed σ consumed).applyFresh fresh

/-- Typed little-endian load of width `w` from slice `s`. -/
@[expose] def MemState.loadVal (st : MemState) (w : MemW) (s : Slice) : Val :=
  Val.decodeLE w (st.readSlice s)

/-- Typed little-endian store of width `w` to slice `s`. -/
@[expose] def MemState.storeVal (st : MemState) (w : MemW) (s : Slice) (v : Val) : MemState :=
  st.writeSlice s (Val.encodeLE w v)

/-! ## 3. Polymorphic Separation-Logic Interpretation (`interp`) -/

/-- Interpret a suffix of `Origins` starting at origin index `i` into any `IpmLogic Prop_`. -/
@[expose] def interpFrom {Prop_ : Type} [L : IpmLogic Prop_] (bytes : Contents) :
    Nat → Origins → Prop_
  | _, [] => L.emp
  | i, none :: rest => interpFrom bytes (i + 1) rest
  | i, some o :: rest =>
      L.sepConj (L.ptsTo o.ext.base o.kind.dq (bytes i)) (interpFrom bytes (i + 1) rest)

/-- Interpret the entire shallow `MemState` into any `IpmLogic Prop_` carrier without law bundles
    or pairwise-disjointness side conditions. -/
@[expose] def interp {Prop_ : Type} [L : IpmLogic Prop_] (st : MemState) : Prop_ :=
  interpFrom st.bytes 0 st.origins

/-! ## 4. Origin-Generic `CallSummary`, `InstOk`, & `CtCallSummary` -/

/-- Origin-generic subroutine summary parameterized by an architecture's division-width tag `DivW`.
    - `params[k] = true` marks parameter `k` as exclusively writable; `false` marks an immutable
      (shareable/aliasable) borrow.
    - `pre` / `post` relate scalar arguments, slice extents, pre/post byte contents, return values,
      and newly allocated origins.
    - `consumed` lists parameter indices whose backing origins are freed by the call.
    - `ctDelta` optionally records the projected constant-time effect delta of the call. -/
structure CallSummary (DivW : Type) where
  params : List Bool
  pre : (args : List Val) → (ext : List Extent) → (ins : List Bytes) → Prop
  post : (args : List Val) → (ext : List Extent) → (ins : List Bytes) →
    (rets : List Val) → (outs : List Bytes) → (fresh : List (Origin × Bytes)) → Prop
  consumed : List Nat := []
  ctDelta : Option (List (AsmCore.Effect DivW)) := none

/-- Valid instantiation of `S : CallSummary DivW` with slices `σ` in state `st`:
    - Every mutable parameter points to a `Writable` slice.
    - Any pair of parameters where at least one is mutable must refer to distinct origins or
      non-overlapping byte ranges (two immutable parameters may freely alias the same origin).
    - Every consumed parameter index in `S.consumed` is unique (`Nodup`), refers to a mutable
      parameter covering the entire origin (`off = 0 ∧ len = o.ext.len`), and shares its
      `OriginId` with no other parameter in `σ`, so `applyConsumed` cannot tombstone an
      immutable, partially sliced, or still-live origin. -/
@[expose] def InstOk (st : MemState) {DivW : Type} (S : CallSummary DivW) (σ : List Slice) : Prop :=
  σ.length = S.params.length ∧
  (∀ (k : Nat) (s : Slice), σ[k]? = some s → S.params[k]? = some true → Writable st.origins s) ∧
  (∀ (k l : Nat) (s t : Slice), k < l → σ[k]? = some s → σ[l]? = some t →
    (S.params[k]? = some true ∨ S.params[l]? = some true) →
    s.origin ≠ t.origin ∨ s.off + s.len ≤ t.off ∨ t.off + t.len ≤ s.off) ∧
  S.consumed.Nodup ∧
  (∀ k ∈ S.consumed, ∃ (s : Slice) (o : Origin),
    σ[k]? = some s ∧ S.params[k]? = some true ∧
    st.origins[s.origin]? = some (some o) ∧ o.kind = .mut ∧ o.ext.NoWrap ∧
    s.off = 0 ∧ s.len = o.ext.len ∧
    (∀ (l : Nat) (t : Slice), l ≠ k → σ[l]? = some t → t.origin ≠ s.origin))

/-- Concise constructor for `InstOk` when `S.consumed = []`. -/
theorem InstOk.of_consumed_nil {st : MemState} {DivW : Type} {S : CallSummary DivW} {σ : List Slice}
    (hCons : S.consumed = [])
    (hlen : σ.length = S.params.length)
    (hw : ∀ (k : Nat) (s : Slice), σ[k]? = some s → S.params[k]? = some true → Writable st.origins s)
    (hdisj : ∀ (k l : Nat) (s t : Slice), k < l → σ[k]? = some s → σ[l]? = some t →
      (S.params[k]? = some true ∨ S.params[l]? = some true) →
      s.origin ≠ t.origin ∨ s.off + s.len ≤ t.off ∨ t.off + t.len ≤ s.off) :
    InstOk st S σ := by
  refine ⟨hlen, hw, hdisj, ?_, ?_⟩
  · rw [hCons]; exact List.nodup_nil
  · intro k hk; rw [hCons] at hk; cases hk

/-- Constant-time parameterized call summary matching the `∀ pub, ∃ ctDelta, ∀ sec` quantifier
    order: for each public input `pub`, `ctDelta pub` supplies a single secret-independent effect
    trace delta shared by every secret input `sec`, with zero `.varTime` events. -/
structure CtCallSummary (Pub Sec DivW : Type) where
  ctDelta : Pub → List (AsmCore.Effect DivW)
  summary : Pub → Sec → CallSummary DivW
  ctDelta_eq : ∀ pub sec, (summary pub sec).ctDelta = some (ctDelta pub)
  ctDelta_clean : ∀ pub, ∃ t, AsmCore.ctTrace? (ctDelta pub) = some t

/-- Soundness of `CtCallSummary`: for every public input `pub`, there exists a single clean
    constant-time trace delta `δ` shared across all secret inputs `sec`. -/
theorem CtCallSummary.sound {Pub Sec DivW : Type} (S : CtCallSummary Pub Sec DivW) :
    ∀ pub : Pub, ∃ δ : List (AsmCore.Effect DivW),
      AsmCore.ctTraceEquiv δ δ ∧
      ∀ sec : Sec, (S.summary pub sec).ctDelta = some δ := by
  intro pub
  refine ⟨S.ctDelta pub, ?_, S.ctDelta_eq pub⟩
  rcases S.ctDelta_clean pub with ⟨t, ht⟩
  exact ⟨t, ht, ht⟩

/-- Constant-time noninterference across secret inputs for a `CtCallSummary`. -/
theorem CtCallSummary.noninterference {Pub Sec DivW : Type} (S : CtCallSummary Pub Sec DivW)
    (pub : Pub) (sec₁ sec₂ : Sec) (tr₁ tr₂ : List (AsmCore.Effect DivW))
    (h₁ : (S.summary pub sec₁).ctDelta = some tr₁)
    (h₂ : (S.summary pub sec₂).ctDelta = some tr₂) :
    AsmCore.ctTraceEquiv tr₁ tr₂ := by
  rw [S.ctDelta_eq pub sec₁] at h₁
  rw [S.ctDelta_eq pub sec₂] at h₂
  injection h₁ with h₁'
  injection h₂ with h₂'
  subst h₁'; subst h₂'
  rcases S.ctDelta_clean pub with ⟨t, ht⟩
  exact ⟨t, ht, ht⟩

/-- Public-offset address noninterference: if two `Origins` tables agree on the base address of
    `s.origin`, then resolving `s` in both tables produces identical concrete addresses. -/
theorem resolves_public_addr {os₁ os₂ : Origins} {addr₁ addr₂ : BitVec 64} {n : Nat} {s : Slice}
    (h₁ : Resolves os₁ addr₁ n s)
    (h₂ : Resolves os₂ addr₂ n s)
    (hbase : ∀ o₁ o₂, os₁[s.origin]? = some (some o₁) → os₂[s.origin]? = some (some o₂) →
      o₁.ext.base = o₂.ext.base) :
    addr₁ = addr₂ := by
  rcases h₁ with ⟨_, o₁, ho₁, _, _, rfl⟩
  rcases h₂ with ⟨_, o₂, ho₂, _, _, rfl⟩
  rw [hbase o₁ o₂ ho₁ ho₂]

/-! ## 5. Shallow Byte-Level & Framing Lemmas -/

theorem spliceBytes_length {bs newBs : Bytes} {off len : Nat}
    (hlen : newBs.length = len) (hbound : off + len ≤ bs.length) :
    (spliceBytes bs off len newBs).length = bs.length := by
  simp only [spliceBytes, List.length_append, List.length_take, List.length_drop, hlen]
  omega

theorem readOrigin_writeOrigin_eq (st : MemState) (oid : OriginId) (newBs : Bytes) :
    (st.writeOrigin oid newBs).readOrigin oid = newBs := by
  simp [MemState.readOrigin, MemState.writeOrigin]

theorem readOrigin_writeOrigin_ne (st : MemState) {oid₁ oid₂ : OriginId} (newBs : Bytes)
    (hne : oid₂ ≠ oid₁) :
    (st.writeOrigin oid₁ newBs).readOrigin oid₂ = st.readOrigin oid₂ := by
  simp [MemState.readOrigin, MemState.writeOrigin, hne]

/-- Overwriting the same origin twice folds to the later write (adopted from Kraken's
    `set_set_self` state-folding ruleset for pointer-cached `Sym.Simp`). -/
theorem writeOrigin_writeOrigin_self (st : MemState) (oid : OriginId) (bs₁ bs₂ : Bytes) :
    (st.writeOrigin oid bs₁).writeOrigin oid bs₂ = st.writeOrigin oid bs₂ := by
  cases st
  simp only [MemState.writeOrigin, MemState.mk.injEq, true_and]
  funext i
  by_cases h : i == oid
  · simp [h]
  · simp [h]

/-- Overwriting a full-origin slice collapses directly to `writeOrigin`. -/
theorem writeSlice_full_eq_writeOrigin (st : MemState) {s : Slice} (newBs : Bytes)
    (hoff : s.off = 0) (hlen : (st.bytes s.origin).length ≤ s.len) :
    st.writeSlice s newBs = st.writeOrigin s.origin newBs := by
  simp only [MemState.writeSlice, hoff, spliceBytes, List.take_zero, List.nil_append,
    Nat.zero_add, List.drop_eq_nil_of_le hlen, List.append_nil]

/-- Overwriting the same slice twice with matching byte lengths folds to the later write. -/
theorem writeSlice_writeSlice_self (st : MemState) {s : Slice} {bs₁ bs₂ : Bytes}
    (hlen₁ : bs₁.length = s.len) (hbound : s.off + s.len ≤ (st.bytes s.origin).length) :
    (st.writeSlice s bs₁).writeSlice s bs₂ = st.writeSlice s bs₂ := by
  simp only [MemState.writeSlice, MemState.writeOrigin, beq_self_eq_true, ↓reduceIte,
    MemState.mk.injEq, true_and]
  funext i
  by_cases h : i == s.origin
  · simp only [h, ↓reduceIte, spliceBytes]
    have hTakeLen : ((st.bytes s.origin).take s.off).length = s.off := by
      simp [List.length_take]; omega
    have hTake : ((st.bytes s.origin).take s.off ++ bs₁ ++
        (st.bytes s.origin).drop (s.off + s.len)).take s.off =
        (st.bytes s.origin).take s.off := by
      rw [List.append_assoc, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hPrefixLen : ((st.bytes s.origin).take s.off ++ bs₁).length = s.off + s.len := by
      rw [List.length_append, hTakeLen, hlen₁]
    have hDrop : ((st.bytes s.origin).take s.off ++ bs₁ ++
        (st.bytes s.origin).drop (s.off + s.len)).drop (s.off + s.len) =
        (st.bytes s.origin).drop (s.off + s.len) := by
      rw [List.drop_append, hPrefixLen, Nat.sub_self, List.drop_zero,
        List.drop_eq_nil_of_le (by omega), List.nil_append]
    rw [hTake, hDrop]
  · simp [h]

/-- Storing twice to the same slice with matching width folds to the later store. -/
theorem storeVal_storeVal_self (st : MemState) {w : MemW} {s : Slice} (v₁ v₂ : Val)
    (hsLen : s.len = w.bytes) (hbound : s.off + s.len ≤ (st.bytes s.origin).length) :
    (st.storeVal w s v₁).storeVal w s v₂ = st.storeVal w s v₂ := by
  simp only [MemState.storeVal]
  exact writeSlice_writeSlice_self st (by rw [Val.encodeLE_length, hsLen]) hbound

theorem readSlice_writeOrigin_ne (st : MemState) {oid : OriginId} {s : Slice} (newBs : Bytes)
    (hne : s.origin ≠ oid) :
    (st.writeOrigin oid newBs).readSlice s = st.readSlice s := by
  simp [MemState.readSlice, MemState.writeOrigin, hne]

theorem readSlice_writeSlice_ne (st : MemState) {s₁ s₂ : Slice} (newBs : Bytes)
    (hne : s₂.origin ≠ s₁.origin) :
    (st.writeSlice s₁ newBs).readSlice s₂ = st.readSlice s₂ :=
  readSlice_writeOrigin_ne st _ hne

theorem readSlice_writeSlice_eq (st : MemState) {s : Slice} {newBs : Bytes}
    (hlen : newBs.length = s.len) (hbound : s.off + s.len ≤ (st.bytes s.origin).length) :
    (st.writeSlice s newBs).readSlice s = newBs := by
  simp only [MemState.readSlice, MemState.writeSlice, MemState.writeOrigin, beq_self_eq_true,
    ↓reduceIte, spliceBytes]
  have htake : ((st.bytes s.origin).take s.off).length = s.off := by
    simp [List.length_take]; omega
  rw [List.append_assoc, List.drop_append, htake, Nat.sub_self, List.drop_zero,
      List.drop_eq_nil_of_le (by omega), List.nil_append, List.take_append_of_le_length (by omega),
      List.take_of_length_le (by omega)]

theorem readSlice_writeSlice_disjoint (st : MemState) {s₁ s₂ : Slice} {newBs : Bytes}
    (hlen : newBs.length = s₁.len) (hbound : s₁.off + s₁.len ≤ (st.bytes s₁.origin).length)
    (hdisj : s₁.origin ≠ s₂.origin ∨ s₁.off + s₁.len ≤ s₂.off ∨ s₂.off + s₂.len ≤ s₁.off) :
    (st.writeSlice s₁ newBs).readSlice s₂ = st.readSlice s₂ := by
  rcases hdisj with hne | hle | hge
  · exact readSlice_writeSlice_ne st newBs (Ne.symm hne)
  · by_cases hEq : s₂.origin = s₁.origin
    · simp only [MemState.readSlice, MemState.writeSlice, MemState.writeOrigin, hEq,
        beq_self_eq_true, ↓reduceIte, spliceBytes]
      have hpre : ((st.bytes s₁.origin).take s₁.off ++ newBs).length = s₁.off + s₁.len := by
        simp [List.length_take, hlen]; omega
      rw [List.drop_append, hpre,
          List.drop_eq_nil_of_le (by omega), List.nil_append, List.drop_drop,
          show s₁.off + s₁.len + (s₂.off - (s₁.off + s₁.len)) = s₂.off by omega]
    · exact readSlice_writeSlice_ne st newBs hEq
  · by_cases hEq : s₂.origin = s₁.origin
    · simp only [MemState.readSlice, MemState.writeSlice, MemState.writeOrigin, hEq,
        beq_self_eq_true, ↓reduceIte, spliceBytes]
      have htake : ((st.bytes s₁.origin).take s₁.off).length = s₁.off := by
        simp [List.length_take]; omega
      rw [List.append_assoc, List.drop_append,
          List.take_append_of_le_length (by simp [List.length_drop, htake]; omega),
          List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    · exact readSlice_writeSlice_ne st newBs hEq

theorem readOrigin_alloc_lt (st : MemState) (o : Origin) (bs : Bytes) {oid : OriginId}
    (hlt : oid < st.origins.length) :
    (st.alloc o bs).1.readOrigin oid = st.readOrigin oid := by
  have hne : oid ≠ st.origins.length := Nat.ne_of_lt hlt
  simp [MemState.readOrigin, MemState.alloc, hne]

theorem readOrigin_alloc_eq (st : MemState) (o : Origin) (bs : Bytes) :
    (st.alloc o bs).1.readOrigin (st.alloc o bs).2 = bs := by
  simp [MemState.readOrigin, MemState.alloc]

theorem readOrigin_free_eq (st : MemState) (oid freeId : OriginId) :
    (st.free freeId).readOrigin oid = st.readOrigin oid :=
  rfl

theorem origins_writeOrigin (st : MemState) (oid : OriginId) (newBs : Bytes) :
    (st.writeOrigin oid newBs).origins = st.origins :=
  rfl

theorem origins_writeSlice (st : MemState) (s : Slice) (newBs : Bytes) :
    (st.writeSlice s newBs).origins = st.origins :=
  rfl

theorem origins_storeVal (st : MemState) (w : MemW) (s : Slice) (v : Val) :
    (st.storeVal w s v).origins = st.origins :=
  rfl

theorem origins_alloc_length (st : MemState) (o : Origin) (bs : Bytes) :
    (st.alloc o bs).1.origins.length = st.origins.length + 1 := by
  simp [MemState.alloc]

theorem origins_alloc_self (st : MemState) (o : Origin) (bs : Bytes) :
    (st.alloc o bs).1.origins[(st.alloc o bs).2]? = some (some o) := by
  simp [MemState.alloc]

theorem origins_alloc_lt (st : MemState) (o : Origin) (bs : Bytes) {oid : OriginId}
    (hlt : oid < st.origins.length) :
    (st.alloc o bs).1.origins[oid]? = st.origins[oid]? := by
  simp [MemState.alloc, List.getElem?_append_left hlt]

theorem loadVal_writeOrigin_ne (st : MemState) (w : MemW) {oid : OriginId} {s : Slice}
    (newBs : Bytes) (hne : s.origin ≠ oid) :
    (st.writeOrigin oid newBs).loadVal w s = st.loadVal w s := by
  simp [MemState.loadVal, readSlice_writeOrigin_ne st newBs hne]

theorem loadVal_writeSlice_ne (st : MemState) (w : MemW) {s₁ s₂ : Slice}
    (newBs : Bytes) (hne : s₂.origin ≠ s₁.origin) :
    (st.writeSlice s₁ newBs).loadVal w s₂ = st.loadVal w s₂ :=
  loadVal_writeOrigin_ne st w _ hne

theorem loadVal_storeVal_ne (st : MemState) (w₁ w₂ : MemW) {s₁ s₂ : Slice} (v : Val)
    (hne : s₂.origin ≠ s₁.origin) :
    (st.storeVal w₁ s₁ v).loadVal w₂ s₂ = st.loadVal w₂ s₂ :=
  loadVal_writeSlice_ne st w₂ _ hne

theorem loadVal_storeVal_disjoint (st : MemState) (w₁ w₂ : MemW) {s₁ s₂ : Slice} (v : Val)
    (hlen : w₁.bytes = s₁.len) (hbound : s₁.off + s₁.len ≤ (st.bytes s₁.origin).length)
    (hdisj : s₁.origin ≠ s₂.origin ∨ s₁.off + s₁.len ≤ s₂.off ∨ s₂.off + s₂.len ≤ s₁.off) :
    (st.storeVal w₁ s₁ v).loadVal w₂ s₂ = st.loadVal w₂ s₂ := by
  simp only [MemState.loadVal, MemState.storeVal]
  rw [readSlice_writeSlice_disjoint st (by rw [Val.encodeLE_length, hlen]) hbound hdisj]

theorem loadVal_alloc_lt (st : MemState) (w : MemW) (o : Origin) (bs : Bytes) {s : Slice}
    (hlt : s.origin < st.origins.length) :
    (st.alloc o bs).1.loadVal w s = st.loadVal w s := by
  have hne : s.origin ≠ st.origins.length := Nat.ne_of_lt hlt
  simp [MemState.loadVal, MemState.readSlice, MemState.alloc, hne]

theorem loadVal_free_eq (st : MemState) (w : MemW) (s : Slice) (freeId : OriginId) :
    (st.free freeId).loadVal w s = st.loadVal w s :=
  rfl

theorem writable_alloc_self {st : MemState} {o : Origin} {bs : Bytes} {off len : Nat}
    (hmut : o.kind = .mut) (hnw : o.ext.NoWrap) (hbound : off + len ≤ o.ext.len) :
    Writable (st.alloc o bs).1.origins ⟨(st.alloc o bs).2, off, len⟩ :=
  ⟨o, origins_alloc_self st o bs, hmut, hnw, hbound⟩

protected theorem writable_alloc_lt {st : MemState} {o : Origin} {bs : Bytes} {s : Slice}
    (hw : Writable st.origins s) :
    Writable (st.alloc o bs).1.origins s := by
  rcases hw with ⟨o', ho', hmut, hnw, hle⟩
  have hlt : s.origin < st.origins.length := by
    rcases Nat.lt_or_ge s.origin st.origins.length with hlt | hge
    · exact hlt
    · rw [List.getElem?_eq_none hge] at ho'; cases ho'
  exact ⟨o', by rw [origins_alloc_lt st o bs hlt]; exact ho', hmut, hnw, hle⟩

protected theorem writable_free_ne {st : MemState} {freeId : OriginId} {s : Slice}
    (hw : Writable st.origins s) (hne : s.origin ≠ freeId) :
    Writable (st.free freeId).origins s := by
  rcases hw with ⟨o', ho', hmut, hnw, hle⟩
  exact ⟨o', by simp only [MemState.free, List.getElem?_set_ne (Ne.symm hne)]; exact ho', hmut, hnw, hle⟩

theorem resolves_alloc_self {st : MemState} {o : Origin} {bs : Bytes} {off len : Nat}
    (hnw : o.ext.NoWrap) (hbound : off + len ≤ o.ext.len) :
    Resolves (st.alloc o bs).1.origins (o.ext.base + BitVec.ofNat 64 off) len
      ⟨(st.alloc o bs).2, off, len⟩ :=
  ⟨rfl, o, origins_alloc_self st o bs, hnw, hbound, rfl⟩

theorem resolves_alloc_lt {st : MemState} {o : Origin} {bs : Bytes}
    {addr : BitVec 64} {n : Nat} {s : Slice}
    (hres : Resolves st.origins addr n s) :
    Resolves (st.alloc o bs).1.origins addr n s := by
  rcases hres with ⟨hlen, o', ho', hnw, hle, haddr⟩
  have hlt : s.origin < st.origins.length := by
    rcases Nat.lt_or_ge s.origin st.origins.length with hlt | hge
    · exact hlt
    · rw [List.getElem?_eq_none hge] at ho'
      cases ho'
  refine ⟨hlen, o', ?_, hnw, hle, haddr⟩
  simp only [MemState.alloc, List.getElem?_append_left hlt]
  exact ho'

theorem resolves_free_ne {st : MemState} {freeId : OriginId}
    {addr : BitVec 64} {n : Nat} {s : Slice}
    (hres : Resolves st.origins addr n s) (hne : s.origin ≠ freeId) :
    Resolves (st.free freeId).origins addr n s := by
  rcases hres with ⟨hlen, o', ho', hnw, hle, haddr⟩
  refine ⟨hlen, o', ?_, hnw, hle, haddr⟩
  simp only [MemState.free, List.getElem?_set_ne (Ne.symm hne)]
  exact ho'

theorem readOrigin_applyWrites_untouched (st : MemState) (oid : OriginId) :
    ∀ (ps : List Bool) (σ : List Slice) (outs : List Bytes),
      (∀ s ∈ σ, s.origin ≠ oid) →
      (st.applyWrites ps σ outs).readOrigin oid = st.readOrigin oid
  | [], _, _, _ => rfl
  | true :: _, [], _, _ => rfl
  | false :: _, [], _, _ => rfl
  | true :: _, _ :: _, [], _ => rfl
  | false :: _, _ :: _, [], _ => rfl
  | true :: ps, s :: σ, out :: outs, h => by
      simp only [MemState.applyWrites]
      rw [readOrigin_applyWrites_untouched _ oid ps σ outs (fun t ht => h t (List.mem_cons_of_mem _ ht))]
      exact readOrigin_writeOrigin_ne st _ (Ne.symm (h s (List.mem_cons_self ..)))
  | false :: ps, _ :: σ, _ :: outs, h =>
      readOrigin_applyWrites_untouched st oid ps σ outs (fun t ht => h t (List.mem_cons_of_mem _ ht))

theorem readOrigin_applyConsumed_eq (st : MemState) (oid : OriginId) (σ : List Slice) :
    ∀ (consumed : List Nat),
      (st.applyConsumed σ consumed).readOrigin oid = st.readOrigin oid
  | [] => rfl
  | k :: ks => by
      simp only [MemState.applyConsumed]
      cases σ[k]? with
      | none => exact readOrigin_applyConsumed_eq st oid σ ks
      | some s => exact readOrigin_applyConsumed_eq (st.free s.origin) oid σ ks

theorem readOrigin_applyFresh_lt (st : MemState) {oid : OriginId} :
    ∀ (fresh : List (Origin × Bytes)),
      oid < st.origins.length →
      (st.applyFresh fresh).readOrigin oid = st.readOrigin oid
  | [], _ => rfl
  | (o, bs) :: rest, hlt => by
      simp only [MemState.applyFresh]
      have hlt' : oid < (st.alloc o bs).1.origins.length := by
        change oid < (st.origins ++ [some o]).length
        simp only [List.length_append, List.length_singleton]
        exact Nat.lt_succ_of_lt hlt
      rw [readOrigin_applyFresh_lt (st.alloc o bs).1 rest hlt']
      exact readOrigin_alloc_lt st o bs hlt

theorem applyWrites_origins (st : MemState) :
    ∀ (ps : List Bool) (σ : List Slice) (outs : List Bytes),
      (st.applyWrites ps σ outs).origins = st.origins
  | [], _, _ => rfl
  | true :: _, [], _ => rfl
  | false :: _, [], _ => rfl
  | true :: _, _ :: _, [] => rfl
  | false :: _, _ :: _, [] => rfl
  | true :: ps, s :: σ, out :: outs => by
      simp only [MemState.applyWrites]
      rw [applyWrites_origins]
      rfl
  | false :: ps, _ :: σ, _ :: outs =>
      applyWrites_origins st ps σ outs

theorem applyConsumed_origins_length (st : MemState) (σ : List Slice) :
    ∀ (consumed : List Nat),
      (st.applyConsumed σ consumed).origins.length = st.origins.length
  | [] => rfl
  | k :: ks => by
      simp only [MemState.applyConsumed]
      cases σ[k]? with
      | none => exact applyConsumed_origins_length st σ ks
      | some s =>
          rw [applyConsumed_origins_length (st.free s.origin) σ ks]
          simp [MemState.free]

/-- Compositional framing helper: an origin `oid < st.origins.length` not referenced by any slice
    in `σ` keeps its exact byte contents across `applyCall`. -/
theorem readOrigin_applyCall_untouched (st : MemState) {oid : OriginId}
    (ps : List Bool) (σ : List Slice) (outs : List Bytes)
    (consumed : List Nat) (fresh : List (Origin × Bytes))
    (hlt : oid < st.origins.length)
    (hnot : ∀ s ∈ σ, s.origin ≠ oid) :
    (st.applyCall ps σ outs consumed fresh).readOrigin oid = st.readOrigin oid := by
  unfold MemState.applyCall
  have hlt' : oid < ((st.applyWrites ps σ outs).applyConsumed σ consumed).origins.length := by
    rw [applyConsumed_origins_length, applyWrites_origins]
    exact hlt
  rw [readOrigin_applyFresh_lt _ fresh hlt',
      readOrigin_applyConsumed_eq _ oid σ consumed,
      readOrigin_applyWrites_untouched st oid ps σ outs hnot]

/-! ## 6. `WellSized` Preservation Lemmas -/

theorem wellSized_writeOrigin {st : MemState} (hws : st.WellSized)
    {oid : OriginId} {newBs : Bytes}
    (hlen : ∀ o, st.origins[oid]? = some (some o) → newBs.length = o.ext.len) :
    (st.writeOrigin oid newBs).WellSized := by
  intro i o hi
  simp only [MemState.writeOrigin] at hi ⊢
  by_cases hEq : i = oid
  · subst hEq
    simp only [beq_self_eq_true, ↓reduceIte]
    exact hlen o hi
  · have hbeq : (i == oid) = false := beq_false_of_ne hEq
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    exact hws i o hi

theorem wellSized_writeSlice {st : MemState} (hws : st.WellSized)
    {s : Slice} {newBs : Bytes}
    (hlen : newBs.length = s.len)
    (hbound : ∀ o, st.origins[s.origin]? = some (some o) → s.off + s.len ≤ o.ext.len) :
    (st.writeSlice s newBs).WellSized := by
  apply wellSized_writeOrigin hws
  intro o ho
  have hsz := hws s.origin o ho
  rw [spliceBytes_length hlen (by rw [hsz]; exact hbound o ho), hsz]

theorem wellSized_storeVal {st : MemState} (hws : st.WellSized)
    {w : MemW} {s : Slice} {v : Val}
    (hlen : w.bytes = s.len)
    (hbound : ∀ o, st.origins[s.origin]? = some (some o) → s.off + s.len ≤ o.ext.len) :
    (st.storeVal w s v).WellSized :=
  wellSized_writeSlice hws (by rw [Val.encodeLE_length, hlen]) hbound

theorem wellSized_writeSlice_of_writable {st : MemState} (hws : st.WellSized)
    {s : Slice} {newBs : Bytes}
    (hw : Writable st.origins s) (hlen : newBs.length = s.len) :
    (st.writeSlice s newBs).WellSized := by
  apply wellSized_writeSlice hws hlen
  intro o ho
  rcases hw with ⟨o', ho', _, _, hle⟩
  rw [ho] at ho'
  cases ho'
  exact hle

theorem wellSized_storeVal_of_writable {st : MemState} (hws : st.WellSized)
    {w : MemW} {s : Slice} {v : Val}
    (hw : Writable st.origins s) (hlen : w.bytes = s.len) :
    (st.storeVal w s v).WellSized :=
  wellSized_writeSlice_of_writable hws hw (by rw [Val.encodeLE_length, hlen])

/-- `WellSized` preservation across `MemState.storeVal` directly from a `Resolves` witness
    (which already carries both `s.len = w.bytes` and `s.off + s.len ≤ o.ext.len`). -/
theorem wellSized_storeVal_of_resolves {st : MemState} (hws : st.WellSized)
    {w : MemW} {addr : BitVec 64} {s : Slice} {v : Val}
    (hres : Resolves st.origins addr w.bytes s) :
    (st.storeVal w s v).WellSized := by
  apply wellSized_storeVal hws hres.1.symm
  intro o ho
  rcases hres.2 with ⟨o', ho', _, hle, _⟩
  rw [ho] at ho'
  cases ho'
  exact hle

theorem wellSized_alloc {st : MemState} (hws : st.WellSized)
    {o : Origin} {bs : Bytes} (hlen : bs.length = o.ext.len) :
    (st.alloc o bs).1.WellSized := by
  intro i o' hi
  simp only [MemState.alloc] at hi ⊢
  by_cases hlt : i < st.origins.length
  · have hbeq : (i == st.origins.length) = false := beq_false_of_ne (Nat.ne_of_lt hlt)
    rw [List.getElem?_append_left hlt] at hi
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    exact hws i o' hi
  · have hge : st.origins.length ≤ i := Nat.le_of_not_lt hlt
    rw [List.getElem?_append_right hge] at hi
    cases hsub : i - st.origins.length with
    | zero =>
        have hEq : i = st.origins.length := Nat.le_antisymm (Nat.sub_eq_zero_iff_le.mp hsub) hge
        subst hEq
        simp only [hsub, List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        simp only [beq_self_eq_true, ↓reduceIte]
        exact hlen
    | succ k =>
        simp [hsub] at hi

theorem wellSized_free {st : MemState} (hws : st.WellSized) (oid : OriginId) :
    (st.free oid).WellSized := by
  intro i o hi
  simp only [MemState.free] at hi ⊢
  by_cases hEq : i = oid
  · subst hEq
    by_cases hlt : i < st.origins.length
    · rw [List.getElem?_set_self hlt] at hi
      cases hi
    · rw [List.getElem?_eq_none (by rw [List.length_set]; exact Nat.le_of_not_lt hlt)] at hi
      cases hi
  · rw [List.getElem?_set_ne (Ne.symm hEq)] at hi
    exact hws i o hi

/-! ## 7. Polymorphic Separation-Logic `interp` Soundness Theorems -/

section InterpSoundness

variable {Prop_ : Type} [L : IpmLogic Prop_]

private theorem interpFrom_congr_live {bytes₁ bytes₂ : Contents} :
    ∀ (i : Nat) (os : Origins),
      (∀ k o, os[k]? = some (some o) → bytes₁ (i + k) = bytes₂ (i + k)) →
      interpFrom (L := L) bytes₁ i os = interpFrom (L := L) bytes₂ i os
  | _, [], _ => rfl
  | i, none :: rest, h =>
      interpFrom_congr_live (i + 1) rest fun k o hk => by
        have hk' : (none :: rest)[k + 1]? = some (some o) := hk
        have := h (k + 1) o hk'
        rwa [show i + (k + 1) = i + 1 + k by omega] at this
  | i, some o :: rest, h => by
      have h0 : bytes₁ i = bytes₂ i := by
        have := h 0 o rfl
        simpa using this
      simp only [interpFrom, h0]
      exact congrArg (L.sepConj _) (interpFrom_congr_live (i + 1) rest fun k o' hk => by
        have hk' : (some o :: rest)[k + 1]? = some (some o') := hk
        have := h (k + 1) o' hk'
        rw [show i + (k + 1) = i + 1 + k by omega] at this
        exact this)

private theorem interpFrom_append (bytes : Contents) :
    ∀ (i : Nat) (os₁ os₂ : Origins),
      interpFrom (L := L) bytes i (os₁ ++ os₂) =
        L.sepConj (interpFrom (L := L) bytes i os₁)
          (interpFrom (L := L) bytes (i + os₁.length) os₂)
  | i, [], os₂ => by
      simp [interpFrom, L.emp_sepConj]
  | i, none :: rest, os₂ => by
      simp only [List.cons_append, List.length_cons, interpFrom]
      have h := interpFrom_append bytes (i + 1) rest os₂
      rwa [show i + 1 + rest.length = i + (rest.length + 1) by omega] at h
  | i, some o :: rest, os₂ => by
      simp only [List.cons_append, List.length_cons, interpFrom]
      have h := interpFrom_append bytes (i + 1) rest os₂
      rw [show i + 1 + rest.length = i + (rest.length + 1) by omega] at h
      rw [h, L.sepConj_assoc]

private theorem interpFrom_set_none (bytes : Contents) :
    ∀ (i : Nat) (os : Origins) (k : Nat) (o : Origin),
      os[k]? = some (some o) →
      interpFrom (L := L) bytes i os =
        L.sepConj (L.ptsTo o.ext.base o.kind.dq (bytes (i + k)))
          (interpFrom (L := L) bytes i (os.set k none))
  | _, [], _, _, hk => by cases hk
  | i, none :: rest, 0, o, hk => by cases hk
  | i, some o' :: rest, 0, o, hk => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      simp [interpFrom]
  | i, none :: rest, k + 1, o, hk => by
      simp only [List.set_cons_succ, interpFrom]
      have h := interpFrom_set_none bytes (i + 1) rest k o hk
      rwa [show i + 1 + k = i + (k + 1) by omega] at h
  | i, some o' :: rest, k + 1, o, hk => by
      simp only [List.set_cons_succ, interpFrom]
      have h := interpFrom_set_none bytes (i + 1) rest k o hk
      rw [show i + 1 + k = i + (k + 1) by omega] at h
      rw [h, IpmLogic.sepConj_left_comm]

/-- Exact equality decomposing `interp st` into origin `oid` and `interp (st.free oid)`. -/
theorem interp_free_eq {st : MemState} {oid : OriginId} {o : Origin}
    (ho : st.origins[oid]? = some (some o)) :
    interp (L := L) st =
      L.sepConj (L.ptsTo o.ext.base o.kind.dq (st.bytes oid)) (interp (L := L) (st.free oid)) := by
  have h := interpFrom_set_none (L := L) st.bytes 0 st.origins oid o ho
  simpa [interp, MemState.free] using h

/-- Freeing a live origin `oid` splits off its `ptsTo` assertion from `interp st`. -/
theorem interp_free {st : MemState} {oid : OriginId} {o : Origin}
    (ho : st.origins[oid]? = some (some o)) :
    L.Entails (interp (L := L) st)
      (L.sepConj (L.ptsTo o.ext.base o.kind.dq (st.bytes oid)) (interp (L := L) (st.free oid))) :=
  IpmLogic.entails_of_eq (interp_free_eq ho)

private theorem interp_free_writeOrigin_eq {st : MemState} {oid : OriginId} (bs' : Bytes) :
    interp (L := L) ((st.writeOrigin oid bs').free oid) = interp (L := L) (st.free oid) := by
  apply interpFrom_congr_live 0 (st.origins.set oid none)
  intro k o hk
  have hne : k ≠ oid := by
    intro hEq
    subst hEq
    by_cases hlt : k < st.origins.length
    · rw [List.getElem?_set_self hlt] at hk; cases hk
    · rw [List.getElem?_eq_none (by rw [List.length_set]; exact Nat.le_of_not_lt hlt)] at hk; cases hk
  simp [MemState.free, MemState.writeOrigin, hne]

/-- Exact equality for updating origin `oid` in `interp`. -/
theorem interp_writeOrigin_eq {st : MemState} {oid : OriginId} {o : Origin}
    (ho : st.origins[oid]? = some (some o)) (bs' : Bytes) :
    interp (L := L) (st.writeOrigin oid bs') =
      L.sepConj (L.ptsTo o.ext.base o.kind.dq bs') (interp (L := L) (st.free oid)) := by
  have ho' : (st.writeOrigin oid bs').origins[oid]? = some (some o) := ho
  rw [interp_free_eq ho', interp_free_writeOrigin_eq]
  simp [MemState.writeOrigin]

/-- Exact equality for allocating a fresh origin in `interp`. -/
theorem interp_alloc_eq (st : MemState) (o : Origin) (bs : Bytes) :
    interp (L := L) (st.alloc o bs).1 =
      L.sepConj (interp (L := L) st) (L.ptsTo o.ext.base o.kind.dq bs) := by
  simp only [interp, MemState.alloc]
  rw [interpFrom_append]
  have hleft :
      interpFrom (L := L) (fun i => if i == st.origins.length then bs else st.bytes i) 0 st.origins =
        interpFrom (L := L) st.bytes 0 st.origins := by
    apply interpFrom_congr_live 0 st.origins
    intro k o' hk
    have hlt : k < st.origins.length := by
      rcases Nat.lt_or_ge k st.origins.length with hlt | hge
      · exact hlt
      · rw [List.getElem?_eq_none hge] at hk
        cases hk
    have hne : k ≠ st.origins.length := Nat.ne_of_lt hlt
    simp [hne]
  rw [hleft]
  simp [interpFrom, IpmLogic.sepConj_emp]

/-- Allocating a fresh origin absorbs its `ptsTo` assertion into `interp`. -/
theorem interp_alloc (st : MemState) (o : Origin) (bs : Bytes) :
    L.Entails (L.sepConj (interp (L := L) st) (L.ptsTo o.ext.base o.kind.dq bs))
      (interp (L := L) (st.alloc o bs).1) :=
  IpmLogic.entails_of_eq (interp_alloc_eq st o bs).symm

/-- Extract full ownership (or fractional ownership `o.kind.dq`) of origin `oid` from `interp st`
    together with a universal restoration wand updating `oid` to any `bs'`. -/
theorem interp_extract_origin {st : MemState} {oid : OriginId} {o : Origin}
    (ho : st.origins[oid]? = some (some o)) :
    L.Entails (interp (L := L) st)
      (L.sepConj (L.ptsTo o.ext.base o.kind.dq (st.bytes oid))
        (L.sepForallT fun bs' : Bytes =>
          L.sepImp (L.ptsTo o.ext.base o.kind.dq bs')
            (interp (L := L) (st.writeOrigin oid bs')))) := by
  rw [interp_free_eq ho]
  refine IpmLogic.sepConj_mono_right _ ?_
  apply L.sepForallT_intro; intro bs'
  apply L.sepImp_intro
  rw [L.sepConj_comm, ← interp_writeOrigin_eq ho bs']
  exact L.entails_refl _

/-- Focus on a readable sub-slice `s` from `interp st` using `Resolves` and `WellSized`, yielding
    `ptsTo addr o.kind.dq (st.readSlice s)` and a restoration wand back to `interp st`. -/
theorem interp_focus_read {st : MemState} {addr : BitVec 64} {n : Nat} {s : Slice} {o : Origin}
    (ho : st.origins[s.origin]? = some (some o))
    (hres : Resolves st.origins addr n s)
    (hws : st.WellSized) :
    L.Entails (interp (L := L) st)
      (L.sepConj (L.ptsTo addr o.kind.dq (st.readSlice s))
        (L.sepImp (L.ptsTo addr o.kind.dq (st.readSlice s))
          (interp (L := L) st))) := by
  rcases hres with ⟨_, o', ho', _, hle, haddr⟩
  rw [ho] at ho'
  simp only [Option.some.injEq] at ho'
  subst ho'
  have hsz : (st.bytes s.origin).length = o.ext.len := hws s.origin o ho
  have hbound : s.off + s.len ≤ (st.bytes s.origin).length := by omega
  rw [interp_free_eq ho]
  have hfocus := EnvsEntails.ptsTo_focus_ro_wandG (L := L) (base := o.ext.base) (dq := o.kind.dq)
    (bs := st.bytes s.origin) (off := s.off) (len := s.len) hbound
  rw [← haddr] at hfocus
  refine L.entails_trans (IpmLogic.sepConj_mono_left _ hfocus) ?_
  rw [L.sepConj_assoc]
  refine IpmLogic.sepConj_mono_right _ ?_
  apply L.sepImp_intro
  rw [IpmLogic.sepConj_right_comm]
  exact IpmLogic.sepConj_mono_left _ (IpmLogic.sepImp_mp _ _)

/-- Focus on a writable sub-slice `s` from `interp st` using `Writable`, `Resolves`, and
    `WellSized`, yielding exclusive `ptsTo addr .full (st.readSlice s)` and a universal restoration
    wand returning `interp (st.writeSlice s newBs)` for any `newBs` of length `n`. -/
theorem interp_focus_write {st : MemState} {addr : BitVec 64} {n : Nat} {s : Slice}
    (hw : Writable st.origins s)
    (hres : Resolves st.origins addr n s)
    (hws : st.WellSized) :
    L.Entails (interp (L := L) st)
      (L.sepConj (L.ptsTo addr .full (st.readSlice s))
        (L.sepForallT fun newBs : Bytes =>
          L.sepImp (L.pure (newBs.length = n))
            (L.sepImp (L.ptsTo addr .full newBs)
              (interp (L := L) (st.writeSlice s newBs))))) := by
  rcases hw with ⟨o, ho, hmut, _, hle⟩
  rcases hres with ⟨hlen, o', ho', _, _, haddr⟩
  subst hlen
  rw [ho] at ho'
  simp only [Option.some.injEq] at ho'
  subst ho'
  have hdq : o.kind.dq = .full := by rw [hmut]
  have hsz : (st.bytes s.origin).length = o.ext.len := hws s.origin o ho
  have hbound : s.off + s.len ≤ (st.bytes s.origin).length := by omega
  rw [interp_free_eq ho, hdq]
  have hfocus := EnvsEntails.ptsTo_focus_wandG (L := L) (base := o.ext.base) (bs := st.bytes s.origin)
    (off := s.off) (len := s.len) (endOff := s.off + s.len) rfl hbound
  rw [← haddr] at hfocus
  refine L.entails_trans (IpmLogic.sepConj_mono_left _ hfocus) ?_
  rw [L.sepConj_assoc]
  refine IpmLogic.sepConj_mono_right _ ?_
  apply L.sepForallT_intro; intro newBs
  apply L.sepImp_intro
  rw [L.sepConj_comm]
  refine L.pure_sepConj_elim_left fun hlen' => ?_
  apply L.sepImp_intro
  have hstep1 :
      L.Entails
        (L.sepForallT fun bs' : Bytes =>
          L.sepImp (L.pure (bs'.length = s.len))
            (L.sepImp (L.ptsTo addr .full bs')
              (L.ptsTo o.ext.base .full (spliceBytes (st.bytes s.origin) s.off s.len bs'))))
        (L.sepImp (L.pure (newBs.length = s.len))
          (L.sepImp (L.ptsTo addr .full newBs)
            (L.ptsTo o.ext.base .full (spliceBytes (st.bytes s.origin) s.off s.len newBs)))) :=
    L.sepForallT_elim _ newBs
  have hstep2 :
      L.Entails
        (L.sepImp (L.pure (newBs.length = s.len))
          (L.sepImp (L.ptsTo addr .full newBs)
            (L.ptsTo o.ext.base .full (spliceBytes (st.bytes s.origin) s.off s.len newBs))))
        (L.sepImp (L.ptsTo addr .full newBs)
          (L.ptsTo o.ext.base .full (spliceBytes (st.bytes s.origin) s.off s.len newBs))) := by
    refine L.entails_trans
      (L.pure_sepConj_intro_left (φ := newBs.length = s.len) hlen' (L.entails_refl _)) ?_
    rw [L.sepConj_comm]
    exact IpmLogic.sepImp_mp _ _
  have hwand := L.entails_trans hstep1 hstep2
  have hrest :
      L.Entails
        (L.sepConj (L.sepConj (L.sepImp (L.ptsTo addr .full newBs)
            (L.ptsTo o.ext.base .full (spliceBytes (st.bytes s.origin) s.off s.len newBs)))
          (interp (L := L) (st.free s.origin)))
          (L.ptsTo addr .full newBs))
        (L.sepConj (L.ptsTo o.ext.base .full (spliceBytes (st.bytes s.origin) s.off s.len newBs))
          (interp (L := L) (st.free s.origin))) := by
    rw [IpmLogic.sepConj_right_comm]
    exact IpmLogic.sepConj_mono_left _ (IpmLogic.sepImp_mp _ _)
  have hcomb := L.entails_trans (IpmLogic.sepConj_mono_left _ (IpmLogic.sepConj_mono_left _ hwand)) hrest
  change L.Entails
    (L.sepConj (L.sepConj (L.sepForallT fun bs' : Bytes =>
        L.sepImp (L.pure (bs'.length = s.len))
          (L.sepImp (L.ptsTo addr .full bs')
            (L.ptsTo o.ext.base .full (spliceBytes (st.bytes s.origin) s.off s.len bs'))))
      (interp (L := L) (st.free s.origin)))
      (L.ptsTo addr .full newBs))
    (interp (L := L) (st.writeSlice s newBs))
  rw [MemState.writeSlice, interp_writeOrigin_eq ho, hdq]
  exact hcomb

/-- Two-slice split inside a single `.full` byte buffer when `off1 + len1 ≤ off2`. -/
private theorem ptsTo_split_two_ordered {base : BitVec 64} {bs : Bytes}
    {off1 len1 off2 len2 : Nat}
    (h12 : off1 + len1 ≤ off2) (hbound : off2 + len2 ≤ bs.length) :
    let gap := off2 - (off1 + len1)
    let p0 := bs.take off1
    let p1 := (bs.drop off1).take len1
    let p2 := (bs.drop (off1 + len1)).take gap
    let p3 := (bs.drop off2).take len2
    let p4 := bs.drop (off2 + len2)
    bs.length ≤ 2 ^ 64 →
    L.ptsTo base .full bs =
      L.sepConj (L.ptsTo (base + BitVec.ofNat 64 off1) .full p1)
        (L.sepConj (L.ptsTo (base + BitVec.ofNat 64 off2) .full p3)
          (L.sepConj (L.ptsTo base .full p0)
            (L.sepConj (L.ptsTo (base + BitVec.ofNat 64 (off1 + len1)) .full p2)
              (L.ptsTo (base + BitVec.ofNat 64 (off2 + len2)) .full p4)))) := by
  intro gap p0 p1 p2 p3 p4 hlen64
  have hp0 : p0.length = off1 := by simp [p0, List.length_take]; omega
  have hp1 : p1.length = len1 := by simp [p1, List.length_take, List.length_drop]; omega
  have hp2 : p2.length = gap := by simp [p2, List.length_take, List.length_drop]; omega
  have hp3 : p3.length = len2 := by simp [p3, List.length_take, List.length_drop]; omega
  have hp4 : p4.length = bs.length - (off2 + len2) := by simp [p4, List.length_drop]
  have hsplit : bs = p0 ++ (p1 ++ (p2 ++ (p3 ++ p4))) := by
    have hA : bs = p0 ++ bs.drop off1 := (List.take_append_drop off1 bs).symm
    have hB : bs.drop off1 = p1 ++ bs.drop (off1 + len1) := by
      have := (List.take_append_drop len1 (bs.drop off1)).symm
      rwa [List.drop_drop] at this
    have hC : bs.drop (off1 + len1) = p2 ++ bs.drop off2 := by
      have := (List.take_append_drop gap (bs.drop (off1 + len1))).symm
      rwa [List.drop_drop, show off1 + len1 + gap = off2 by omega] at this
    have hD : bs.drop off2 = p3 ++ p4 := by
      have := (List.take_append_drop len2 (bs.drop off2)).symm
      rwa [List.drop_drop] at this
    rw [hA, hB, hC, hD]
  have ha1 : base + BitVec.ofNat 64 off1 + BitVec.ofNat 64 len1 =
      base + BitVec.ofNat 64 (off1 + len1) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have ha2 : base + BitVec.ofNat 64 (off1 + len1) + BitVec.ofNat 64 gap =
      base + BitVec.ofNat 64 off2 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show off1 + len1 + gap = off2 by omega]
  have ha3 : base + BitVec.ofNat 64 off2 + BitVec.ofNat 64 len2 =
      base + BitVec.ofNat 64 (off2 + len2) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have e1 := L.ptsTo_append (addr := base) (dq := .full)
    (bs1 := p0) (bs2 := p1 ++ (p2 ++ (p3 ++ p4)))
    (by simp [hp0, hp1, hp2, hp3, hp4]; omega)
  have e2 := L.ptsTo_append (addr := base + BitVec.ofNat 64 off1) (dq := .full)
    (bs1 := p1) (bs2 := p2 ++ (p3 ++ p4))
    (by simp [hp1, hp2, hp3, hp4]; omega)
  have e3 := L.ptsTo_append (addr := base + BitVec.ofNat 64 (off1 + len1)) (dq := .full)
    (bs1 := p2) (bs2 := p3 ++ p4)
    (by simp [hp2, hp3, hp4]; omega)
  have e4 := L.ptsTo_append (addr := base + BitVec.ofNat 64 off2) (dq := .full)
    (bs1 := p3) (bs2 := p4)
    (by simp [hp3, hp4]; omega)
  rw [hp0] at e1
  rw [hp1, ha1] at e2
  rw [hp2, ha2] at e3
  rw [hp3, ha3] at e4
  calc L.ptsTo base .full bs
    _ = L.ptsTo base .full (p0 ++ (p1 ++ (p2 ++ (p3 ++ p4)))) := congrArg (L.ptsTo base .full) hsplit
    _ = L.sepConj (L.ptsTo base .full p0)
          (L.sepConj (L.ptsTo (base + BitVec.ofNat 64 off1) .full p1)
            (L.sepConj (L.ptsTo (base + BitVec.ofNat 64 (off1 + len1)) .full p2)
              (L.sepConj (L.ptsTo (base + BitVec.ofNat 64 off2) .full p3)
                (L.ptsTo (base + BitVec.ofNat 64 (off2 + len2)) .full p4)))) := by
          rw [e1, e2, e3, e4]
    _ = L.sepConj (L.ptsTo (base + BitVec.ofNat 64 off1) .full p1)
          (L.sepConj (L.ptsTo base .full p0)
            (L.sepConj (L.ptsTo (base + BitVec.ofNat 64 (off1 + len1)) .full p2)
              (L.sepConj (L.ptsTo (base + BitVec.ofNat 64 off2) .full p3)
                (L.ptsTo (base + BitVec.ofNat 64 (off2 + len2)) .full p4)))) := by
          rw [IpmLogic.sepConj_left_comm]
    _ = L.sepConj (L.ptsTo (base + BitVec.ofNat 64 off1) .full p1)
          (L.sepConj (L.ptsTo base .full p0)
            (L.sepConj (L.ptsTo (base + BitVec.ofNat 64 off2) .full p3)
              (L.sepConj (L.ptsTo (base + BitVec.ofNat 64 (off1 + len1)) .full p2)
                (L.ptsTo (base + BitVec.ofNat 64 (off2 + len2)) .full p4)))) := by
          rw [IpmLogic.sepConj_left_comm (L.ptsTo (base + BitVec.ofNat 64 (off1 + len1)) .full p2)]
    _ = _ := by
          rw [IpmLogic.sepConj_left_comm (L.ptsTo base .full p0)]

private theorem ptsTo_focus_two_left {base : BitVec 64} {bs : Bytes}
    {off1 len1 off2 len2 : Nat}
    (h12 : off1 + len1 ≤ off2) (hbound : off2 + len2 ≤ bs.length) :
    L.Entails (L.ptsTo base .full bs)
      (L.sepConj (L.ptsTo (base + BitVec.ofNat 64 off1) .full ((bs.drop off1).take len1))
        (L.sepConj (L.ptsTo (base + BitVec.ofNat 64 off2) .full ((bs.drop off2).take len2))
          (L.sepForallT fun newBs : Bytes =>
            L.sepImp (L.pure (newBs.length = len1))
              (L.sepImp (L.ptsTo (base + BitVec.ofNat 64 off1) .full newBs)
                (L.sepImp (L.ptsTo (base + BitVec.ofNat 64 off2) .full ((bs.drop off2).take len2))
                  (L.ptsTo base .full (spliceBytes bs off1 len1 newBs))))))) := by
  refine L.entails_trans (L.assert_pure_left (L.ptsTo_length_le base .full bs)) ?_
  refine L.pure_sepConj_elim_left fun hlen64 => ?_
  rw [ptsTo_split_two_ordered (L := L) h12 hbound hlen64]
  refine IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_right _ ?_)
  apply L.sepForallT_intro; intro newBs
  apply L.sepImp_intro
  rw [L.sepConj_comm]
  refine L.pure_sepConj_elim_left fun hlen' => ?_
  apply L.sepImp_intro
  apply L.sepImp_intro
  have hsplice_len : (spliceBytes bs off1 len1 newBs).length = bs.length :=
    spliceBytes_length hlen' (by omega)
  have h1 := ptsTo_split_two_ordered (L := L) (base := base)
    (bs := spliceBytes bs off1 len1 newBs) h12 (by rw [hsplice_len]; exact hbound)
    (by rw [hsplice_len]; exact hlen64)
  have htake0 : (spliceBytes bs off1 len1 newBs).take off1 = bs.take off1 := by
    unfold spliceBytes
    have ht : (bs.take off1).length = off1 := by simp [List.length_take]; omega
    rw [List.append_assoc, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hdrop1 : (spliceBytes bs off1 len1 newBs).drop off1 = newBs ++ bs.drop (off1 + len1) := by
    unfold spliceBytes
    have ht : (bs.take off1).length = off1 := by simp [List.length_take]; omega
    rw [List.append_assoc, List.drop_append, ht, Nat.sub_self, List.drop_zero,
        List.drop_eq_nil_of_le (by omega), List.nil_append]
  have hdrop12 : (spliceBytes bs off1 len1 newBs).drop (off1 + len1) = bs.drop (off1 + len1) := by
    rw [← List.drop_drop, hdrop1, List.drop_append, hlen', Nat.sub_self,
        List.drop_zero, List.drop_eq_nil_of_le (by omega), List.nil_append]
  have hdrop2 : (spliceBytes bs off1 len1 newBs).drop off2 = bs.drop off2 := by
    have hsplit_off : off2 = (off1 + len1) + (off2 - (off1 + len1)) := by omega
    rw [hsplit_off, ← List.drop_drop, hdrop12, List.drop_drop]
  have hdrop2e : (spliceBytes bs off1 len1 newBs).drop (off2 + len2) = bs.drop (off2 + len2) := by
    rw [← List.drop_drop, hdrop2, List.drop_drop]
  have hmid1 : ((spliceBytes bs off1 len1 newBs).drop off1).take len1 = newBs := by
    rw [hdrop1, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  rw [h1, htake0, hmid1, hdrop12, hdrop2, hdrop2e]
  have hperm : ∀ A B C : Prop_,
      L.sepConj (L.sepConj C A) B = L.sepConj A (L.sepConj B C) := by
    intro A B C
    rw [L.sepConj_assoc, L.sepConj_comm C, L.sepConj_assoc]
  rw [hperm]
  exact L.entails_refl _

private theorem ptsTo_focus_two_right {base : BitVec 64} {bs : Bytes}
    {off1 len1 off2 len2 : Nat}
    (h12 : off1 + len1 ≤ off2) (hbound : off2 + len2 ≤ bs.length) :
    L.Entails (L.ptsTo base .full bs)
      (L.sepConj (L.ptsTo (base + BitVec.ofNat 64 off2) .full ((bs.drop off2).take len2))
        (L.sepConj (L.ptsTo (base + BitVec.ofNat 64 off1) .full ((bs.drop off1).take len1))
          (L.sepForallT fun newBs : Bytes =>
            L.sepImp (L.pure (newBs.length = len2))
              (L.sepImp (L.ptsTo (base + BitVec.ofNat 64 off2) .full newBs)
                (L.sepImp (L.ptsTo (base + BitVec.ofNat 64 off1) .full ((bs.drop off1).take len1))
                  (L.ptsTo base .full (spliceBytes bs off2 len2 newBs))))))) := by
  refine L.entails_trans (L.assert_pure_left (L.ptsTo_length_le base .full bs)) ?_
  refine L.pure_sepConj_elim_left fun hlen64 => ?_
  rw [ptsTo_split_two_ordered (L := L) h12 hbound hlen64, IpmLogic.sepConj_left_comm]
  refine IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_right _ ?_)
  apply L.sepForallT_intro; intro newBs
  apply L.sepImp_intro
  rw [L.sepConj_comm]
  refine L.pure_sepConj_elim_left fun hlen' => ?_
  apply L.sepImp_intro
  apply L.sepImp_intro
  have hsplice_len : (spliceBytes bs off2 len2 newBs).length = bs.length :=
    spliceBytes_length hlen' (by omega)
  have h1 := ptsTo_split_two_ordered (L := L) (base := base)
    (bs := spliceBytes bs off2 len2 newBs) h12 (by rw [hsplice_len]; exact hbound)
    (by rw [hsplice_len]; exact hlen64)
  have ht2 : (bs.take off2).length = off2 := by simp [List.length_take]; omega
  have htake0 : (spliceBytes bs off2 len2 newBs).take off1 = bs.take off1 := by
    unfold spliceBytes
    rw [List.append_assoc, List.take_append_of_le_length (by omega), List.take_take,
        Nat.min_eq_left (by omega)]
  have hmid1 : ((spliceBytes bs off2 len2 newBs).drop off1).take len1 = (bs.drop off1).take len1 := by
    unfold spliceBytes
    rw [List.append_assoc, List.drop_append,
        List.take_append_of_le_length (by simp [List.length_drop, ht2]; omega),
        List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have hgap : ((spliceBytes bs off2 len2 newBs).drop (off1 + len1)).take (off2 - (off1 + len1)) =
      (bs.drop (off1 + len1)).take (off2 - (off1 + len1)) := by
    unfold spliceBytes
    rw [List.append_assoc, List.drop_append,
        List.take_append_of_le_length (by simp [List.length_drop, ht2]),
        List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have hdrop2 : (spliceBytes bs off2 len2 newBs).drop off2 = newBs ++ bs.drop (off2 + len2) := by
    unfold spliceBytes
    rw [List.append_assoc, List.drop_append, ht2, Nat.sub_self, List.drop_zero,
        List.drop_eq_nil_of_le (by omega), List.nil_append]
  have hmid2 : ((spliceBytes bs off2 len2 newBs).drop off2).take len2 = newBs := by
    rw [hdrop2, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hdrop2e : (spliceBytes bs off2 len2 newBs).drop (off2 + len2) = bs.drop (off2 + len2) := by
    rw [← List.drop_drop, hdrop2, List.drop_append, hlen', Nat.sub_self,
        List.drop_zero, List.drop_eq_nil_of_le (by omega), List.nil_append]
  rw [h1, htake0, hmid1, hgap, hmid2, hdrop2e]
  have hperm : ∀ A B C : Prop_,
      L.sepConj (L.sepConj C A) B = L.sepConj B (L.sepConj A C) := by
    intro A B C
    rw [L.sepConj_comm (L.sepConj C A) B, L.sepConj_comm C A]
  rw [hperm]
  exact L.entails_refl _

/-- Framing theorem for a single-mutable + read-only-borrowed call summary (`params = [true, false]`,
    `consumed = []`, `fresh = []`): extracts both the exclusive mutable slice and the read-only
    slice from `interp st` (whether on distinct origins or disjoint sub-slices of the same origin),
    and restores `interp (st.applyCall [true, false] [sMut, sRo] [newBs, []] [] [])` for any
    updated byte slice `newBs` of length `nMut`. -/
theorem interp_call_write_frame {st : MemState}
    {addrMut addrRo : BitVec 64} {nMut nRo : Nat} {sMut sRo : Slice} {oRo : Origin}
    (hwMut : Writable st.origins sMut)
    (hresMut : Resolves st.origins addrMut nMut sMut)
    (hoRo : st.origins[sRo.origin]? = some (some oRo))
    (hresRo : Resolves st.origins addrRo nRo sRo)
    (hws : st.WellSized)
    (hdisj : sMut.origin ≠ sRo.origin ∨
      sMut.off + sMut.len ≤ sRo.off ∨ sRo.off + sRo.len ≤ sMut.off) :
    L.Entails (interp (L := L) st)
      (L.sepConj (L.ptsTo addrMut .full (st.readSlice sMut))
        (L.sepConj (L.ptsTo addrRo oRo.kind.dq (st.readSlice sRo))
          (L.sepForallT fun newBs : Bytes =>
            L.sepImp (L.pure (newBs.length = nMut))
              (L.sepImp (L.ptsTo addrMut .full newBs)
                (L.sepImp (L.ptsTo addrRo oRo.kind.dq (st.readSlice sRo))
                  (interp (L := L)
                    (st.applyCall [true, false] [sMut, sRo] [newBs, []] [] []))))))) := by
  change L.Entails (interp (L := L) st)
    (L.sepConj (L.ptsTo addrMut .full (st.readSlice sMut))
      (L.sepConj (L.ptsTo addrRo oRo.kind.dq (st.readSlice sRo))
        (L.sepForallT fun newBs : Bytes =>
          L.sepImp (L.pure (newBs.length = nMut))
            (L.sepImp (L.ptsTo addrMut .full newBs)
              (L.sepImp (L.ptsTo addrRo oRo.kind.dq (st.readSlice sRo))
                (interp (L := L) (st.writeSlice sMut newBs)))))))
  rcases hwMut with ⟨oMut, hoMut, hmut, _, hleMut⟩
  rcases hresMut with ⟨hlenMut, oMut', hoMut', _, _, haddrMut⟩
  subst hlenMut
  rw [hoMut] at hoMut'
  simp only [Option.some.injEq] at hoMut'
  subst hoMut'
  rcases hresRo with ⟨hlenRo, oRo', hoRo', _, hleRo, haddrRo⟩
  rw [hoRo] at hoRo'
  simp only [Option.some.injEq] at hoRo'
  subst hoRo'
  have hdqMut : oMut.kind.dq = .full := by rw [hmut]
  have hszMut : (st.bytes sMut.origin).length = oMut.ext.len := hws sMut.origin oMut hoMut
  have hszRo : (st.bytes sRo.origin).length = oRo.ext.len := hws sRo.origin oRo hoRo
  by_cases hsame : sMut.origin = sRo.origin
  · have hEqO : oMut = oRo := by
      rw [hsame, hoRo] at hoMut
      injection hoMut with h1; injection h1 with h2; exact h2.symm
    subst hEqO
    have hdisjOff : sMut.off + sMut.len ≤ sRo.off ∨ sRo.off + sRo.len ≤ sMut.off := by
      rcases hdisj with hne | h1 | h2
      · exact absurd hsame hne
      · exact Or.inl h1
      · exact Or.inr h2
    have hreadRo : st.readSlice sRo = ((st.bytes sMut.origin).drop sRo.off).take sRo.len := by
      simp [MemState.readSlice, hsame]
    rw [interp_free_eq hoMut, hdqMut, hreadRo]
    rcases hdisjOff with h12 | h21
    · have htwo := ptsTo_focus_two_left (L := L) (base := oMut.ext.base)
        (bs := st.bytes sMut.origin) (off1 := sMut.off) (len1 := sMut.len)
        (off2 := sRo.off) (len2 := sRo.len) h12 (by omega)
      rw [← haddrMut, ← haddrRo] at htwo
      refine L.entails_trans (IpmLogic.sepConj_mono_left _ htwo) ?_
      rw [L.sepConj_assoc, L.sepConj_assoc]
      refine IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_right _ ?_)
      apply L.sepForallT_intro; intro newBs
      apply L.sepImp_intro
      rw [L.sepConj_comm]
      refine L.pure_sepConj_elim_left fun hlen' => ?_
      apply L.sepImp_intro
      apply L.sepImp_intro
      have hinst :
          L.Entails
            (L.sepForallT fun newBs : Bytes =>
              L.sepImp (L.pure (newBs.length = sMut.len))
                (L.sepImp (L.ptsTo addrMut .full newBs)
                  (L.sepImp (L.ptsTo addrRo .full (((st.bytes sMut.origin).drop sRo.off).take sRo.len))
                    (L.ptsTo oMut.ext.base .full (spliceBytes (st.bytes sMut.origin) sMut.off sMut.len newBs)))))
            (L.sepImp (L.ptsTo addrMut .full newBs)
              (L.sepImp (L.ptsTo addrRo .full (((st.bytes sMut.origin).drop sRo.off).take sRo.len))
                (L.ptsTo oMut.ext.base .full (spliceBytes (st.bytes sMut.origin) sMut.off sMut.len newBs)))) := by
        refine L.entails_trans (L.sepForallT_elim _ newBs) ?_
        refine L.entails_trans (L.pure_sepConj_intro_left (by omega) (L.entails_refl _)) ?_
        rw [L.sepConj_comm]
        exact IpmLogic.sepImp_mp _ _
      refine L.entails_trans (IpmLogic.sepConj_mono_left _ (IpmLogic.sepConj_mono_left _ (IpmLogic.sepConj_mono_left _ hinst))) ?_
      rw [IpmLogic.sepConj_right_comm (L.sepImp _ _)]
      refine L.entails_trans (IpmLogic.sepConj_mono_left _ (IpmLogic.sepConj_mono_left _ (IpmLogic.sepImp_mp _ _))) ?_
      rw [IpmLogic.sepConj_right_comm]
      refine L.entails_trans (IpmLogic.sepConj_mono_left _ (IpmLogic.sepImp_mp _ _)) ?_
      simp [MemState.writeSlice, interp_writeOrigin_eq hoMut, hdqMut, L.entails_refl]
    · have htwo := ptsTo_focus_two_right (L := L) (base := oMut.ext.base)
        (bs := st.bytes sMut.origin) (off1 := sRo.off) (len1 := sRo.len)
        (off2 := sMut.off) (len2 := sMut.len) h21 (by omega)
      rw [← haddrMut, ← haddrRo] at htwo
      refine L.entails_trans (IpmLogic.sepConj_mono_left _ htwo) ?_
      rw [L.sepConj_assoc, L.sepConj_assoc]
      refine IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_right _ ?_)
      apply L.sepForallT_intro; intro newBs
      apply L.sepImp_intro
      rw [L.sepConj_comm]
      refine L.pure_sepConj_elim_left fun hlen' => ?_
      apply L.sepImp_intro
      apply L.sepImp_intro
      have hinst :
          L.Entails
            (L.sepForallT fun newBs : Bytes =>
              L.sepImp (L.pure (newBs.length = sMut.len))
                (L.sepImp (L.ptsTo addrMut .full newBs)
                  (L.sepImp (L.ptsTo addrRo .full (((st.bytes sMut.origin).drop sRo.off).take sRo.len))
                    (L.ptsTo oMut.ext.base .full (spliceBytes (st.bytes sMut.origin) sMut.off sMut.len newBs)))))
            (L.sepImp (L.ptsTo addrMut .full newBs)
              (L.sepImp (L.ptsTo addrRo .full (((st.bytes sMut.origin).drop sRo.off).take sRo.len))
                (L.ptsTo oMut.ext.base .full (spliceBytes (st.bytes sMut.origin) sMut.off sMut.len newBs)))) := by
        refine L.entails_trans (L.sepForallT_elim _ newBs) ?_
        refine L.entails_trans (L.pure_sepConj_intro_left (by omega) (L.entails_refl _)) ?_
        rw [L.sepConj_comm]
        exact IpmLogic.sepImp_mp _ _
      refine L.entails_trans (IpmLogic.sepConj_mono_left _ (IpmLogic.sepConj_mono_left _ (IpmLogic.sepConj_mono_left _ hinst))) ?_
      rw [IpmLogic.sepConj_right_comm (L.sepImp _ _)]
      refine L.entails_trans (IpmLogic.sepConj_mono_left _ (IpmLogic.sepConj_mono_left _ (IpmLogic.sepImp_mp _ _))) ?_
      rw [IpmLogic.sepConj_right_comm]
      refine L.entails_trans (IpmLogic.sepConj_mono_left _ (IpmLogic.sepImp_mp _ _)) ?_
      simp [MemState.writeSlice, interp_writeOrigin_eq hoMut, hdqMut, L.entails_refl]
  · -- Distinct origins: extract `sMut`, then extract `sRo` from `st.free sMut.origin`.
    have hoRoFree : (st.free sMut.origin).origins[sRo.origin]? = some (some oRo) := by
      simp only [MemState.free, List.getElem?_set_ne hsame]
      exact hoRo
    have hmutFocus := EnvsEntails.ptsTo_focus_wandG (L := L) (base := oMut.ext.base)
      (bs := st.bytes sMut.origin) (off := sMut.off) (len := sMut.len)
      (endOff := sMut.off + sMut.len) rfl (by omega)
    rw [← haddrMut] at hmutFocus
    have hroFocus := EnvsEntails.ptsTo_focus_ro_wandG (L := L) (base := oRo.ext.base) (dq := oRo.kind.dq)
      (bs := st.bytes sRo.origin) (off := sRo.off) (len := sRo.len) (by omega)
    rw [← haddrRo] at hroFocus
    rw [interp_free_eq hoMut, hdqMut, interp_free_eq hoRoFree]
    have hbytesRo : (st.free sMut.origin).bytes sRo.origin = st.bytes sRo.origin := rfl
    rw [hbytesRo]
    refine L.entails_trans (L.sepConj_mono hmutFocus (IpmLogic.sepConj_mono_left _ hroFocus)) ?_
    -- Rearrange `(M ∗ Wm) ∗ ((R ∗ Wr) ∗ Rest)` into `M ∗ (R ∗ (Wm ∗ (Wr ∗ Rest)))`.
    have hrearr : ∀ M Wm R Wr Rest : Prop_,
        L.sepConj (L.sepConj M Wm) (L.sepConj (L.sepConj R Wr) Rest) =
          L.sepConj M (L.sepConj R (L.sepConj Wm (L.sepConj Wr Rest))) := by
      intro M Wm R Wr Rest
      rw [L.sepConj_assoc, L.sepConj_assoc, IpmLogic.sepConj_left_comm Wm R]
    rw [hrearr]
    refine IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_right _ ?_)
    apply L.sepForallT_intro; intro newBs
    apply L.sepImp_intro
    rw [L.sepConj_comm]
    refine L.pure_sepConj_elim_left fun hlen' => ?_
    apply L.sepImp_intro
    apply L.sepImp_intro
    have hinst :
        L.Entails
          (L.sepForallT fun bs' : Bytes =>
            L.sepImp (L.pure (bs'.length = sMut.len))
              (L.sepImp (L.ptsTo addrMut .full bs')
                (L.ptsTo oMut.ext.base .full (spliceBytes (st.bytes sMut.origin) sMut.off sMut.len bs'))))
          (L.sepImp (L.ptsTo addrMut .full newBs)
            (L.ptsTo oMut.ext.base .full (spliceBytes (st.bytes sMut.origin) sMut.off sMut.len newBs))) := by
      refine L.entails_trans (L.sepForallT_elim _ newBs) ?_
      refine L.entails_trans
        (L.pure_sepConj_intro_left (φ := newBs.length = sMut.len) hlen' (L.entails_refl _)) ?_
      rw [L.sepConj_comm]
      exact IpmLogic.sepImp_mp _ _
    change L.Entails
      (L.sepConj
        (L.sepConj
          (L.sepConj
            (L.sepForallT fun bs' : Bytes =>
              L.sepImp (L.pure (bs'.length = sMut.len))
                (L.sepImp (L.ptsTo addrMut .full bs')
                  (L.ptsTo oMut.ext.base .full (spliceBytes (st.bytes sMut.origin) sMut.off sMut.len bs'))))
            (L.sepConj
              (L.sepImp (L.ptsTo addrRo oRo.kind.dq (st.readSlice sRo))
                (L.ptsTo oRo.ext.base oRo.kind.dq (st.bytes sRo.origin)))
              (interp (L := L) ((st.free sMut.origin).free sRo.origin))))
          (L.ptsTo addrMut .full newBs))
        (L.ptsTo addrRo oRo.kind.dq (st.readSlice sRo)))
      (interp (L := L) (st.writeSlice sMut newBs))
    refine L.entails_trans (IpmLogic.sepConj_mono_left _ (IpmLogic.sepConj_mono_left _ (IpmLogic.sepConj_mono_left _ hinst))) ?_
    have hstepA : ∀ Wm Wr Rest M' R : Prop_,
        L.sepConj (L.sepConj (L.sepConj Wm (L.sepConj Wr Rest)) M') R =
          L.sepConj (L.sepConj Wm M') (L.sepConj (L.sepConj Wr R) Rest) := by
      intro Wm Wr Rest M' R
      simp only [L.sepConj_assoc]
      rw [IpmLogic.sepConj_left_comm Wr Rest, IpmLogic.sepConj_left_comm Wr M',
          IpmLogic.sepConj_left_comm Rest M', IpmLogic.sepConj_left_comm Rest Wr,
          L.sepConj_comm Rest R]
    rw [hstepA]
    refine L.entails_trans
      (L.sepConj_mono (IpmLogic.sepImp_mp _ _)
        (IpmLogic.sepConj_mono_left _ (IpmLogic.sepImp_mp _ _))) ?_
    rw [← hbytesRo, ← interp_free_eq hoRoFree]
    rw [MemState.writeSlice, interp_writeOrigin_eq hoMut, hdqMut]
    exact L.entails_refl _

/-- Convenience specialization of `interp_call_write_frame` directly from `InstOk st S [sMut, sRo]`. -/
theorem interp_call_write_frame_of_instOk {DivW : Type} {st : MemState}
    {S : CallSummary DivW} {addrMut addrRo : BitVec 64} {nMut nRo : Nat}
    {sMut sRo : Slice} {oRo : Origin}
    (hparams : S.params = [true, false])
    (hinst : InstOk st S [sMut, sRo])
    (hresMut : Resolves st.origins addrMut nMut sMut)
    (hoRo : st.origins[sRo.origin]? = some (some oRo))
    (hresRo : Resolves st.origins addrRo nRo sRo)
    (hws : st.WellSized) :
    L.Entails (interp (L := L) st)
      (L.sepConj (L.ptsTo addrMut .full (st.readSlice sMut))
        (L.sepConj (L.ptsTo addrRo oRo.kind.dq (st.readSlice sRo))
          (L.sepForallT fun newBs : Bytes =>
            L.sepImp (L.pure (newBs.length = nMut))
              (L.sepImp (L.ptsTo addrMut .full newBs)
                (L.sepImp (L.ptsTo addrRo oRo.kind.dq (st.readSlice sRo))
                  (interp (L := L)
                    (st.applyCall S.params [sMut, sRo] [newBs, []] [] []))))))) := by
  rw [hparams]
  rcases hinst with ⟨_, hwr, hdisj, _, _⟩
  have hwMut : Writable st.origins sMut :=
    hwr 0 sMut rfl (by simp [hparams])
  have hdj : sMut.origin ≠ sRo.origin ∨ sMut.off + sMut.len ≤ sRo.off ∨ sRo.off + sRo.len ≤ sMut.off :=
    hdisj 0 1 sMut sRo (by decide) rfl rfl (Or.inl (by simp [hparams]))
  exact interp_call_write_frame hwMut hresMut hoRo hresRo hws hdj

end InterpSoundness

end ProofLib.V4.Shallow

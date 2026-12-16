/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V4.Shallow.Origins
public import ProofLib.Core.V4.Shallow.ShallowState
public import ProofLib.Core.V4.WP.Refinement
public import ProofLib.IPM.Core

/-!
# ProofLib V4 Orthogonal Heap-Allocation Effect Channel (`ProofLib.Core.V4.Shallow.AllocModel`)

- **Layer / Role**: ISA-agnostic shallow verification layer (`prooflib-core`, `Role::Proof`,
  zero target-ISA imports).
- **Design (Mirrors `LeakModel`)**:
  1. **`AllocModel`**: orthogonal heap-budget discipline separating functional correctness from
     quantitative heap bounds:
     - `.oomAllowed`: zero quantitative heap-budget obligations; heap/VA exhaustion may stop
       cleanly in `.OutOfMemory` (or return `NULL` / clean error exit).
     - `.monotonic B`: additive cumulative allocation ceiling `B` bytes (discharged by `omega`
       without tracking `free` returns).
     - `.reclaiming B`: live-bytes peak ceiling `B` bytes (credits freed bytes back on `free` and
       `realloc`).
  2. **`AllocState` & `AllocDelta`**: pure heap-accounting state (`liveBytes`, `liveAllocs`,
     `totalAllocBytes`, `peakLiveBytes`, `totalAllocOps`) and per-call effect deltas (`allocBytes`,
     `freedBytes`, `allocCount`, `freedCount`, `peakExtra`, `peakExtraAllocs`) with sequential
     composition (`AllocDelta.seq`) and monotonicity laws across `.oomAllowed`, `.monotonic B`,
     and `.reclaiming B`.
  3. **`AllocCallSummary` & `AllocShallowBackend`**: lifts one functional `WorldCallSummary`
     uniformly to all three `AllocModel` instantiations without re-proving leaf code, and bridges
     directly into `ShallowState`, `WorldState`, `RegionLiftTerm`, and `wpFnTerm`.
-/

set_option autoImplicit false

namespace ProofLib.V4.Shallow

open AtomSep.IPM ProofLib.V4

public section

/-! ## 1. Orthogonal Heap-Budget Discipline (`AllocModel`) -/

/-- Heap-allocation budget discipline, orthogonal to functional correctness (mirrors `LeakModel`). -/
inductive AllocModel where
  /-- Functional-correctness-first: zero quantitative heap-budget obligations; physical or virtual
      memory exhaustion may stop cleanly in `.OutOfMemory` (or clean error exit). -/
  | oomAllowed
  /-- Additive cumulative allocation ceiling `bound` bytes (discharged linearly by `omega` without
      requiring `free` reclamation accounting). -/
  | monotonic (bound : Nat)
  /-- Live-bytes peak ceiling `bound` bytes (credits freed bytes back on `free` and `realloc`). -/
  | reclaiming (bound : Nat)
  deriving Repr, Inhabited

@[expose] section
deriving instance DecidableEq for AllocModel
end

/-- Optional numeric byte ceiling carried by an `AllocModel` (`none` for `.oomAllowed`). -/
@[expose] def AllocModel.bound? : AllocModel → Option Nat
  | .oomAllowed => none
  | .monotonic b => some b
  | .reclaiming b => some b

/-- Whether `am` enforces a quantitative byte ceiling (`false` for `.oomAllowed`). -/
@[expose] def AllocModel.isBounded : AllocModel → Bool
  | .oomAllowed => false
  | .monotonic _ => true
  | .reclaiming _ => true

/-- Strength ordering on `AllocModel`: `am₁.Weaker am₂` means every allocation state accepted by
    `am₁` is also accepted by `am₂` (`.oomAllowed` is the weakest / top discipline). -/
@[expose] def AllocModel.Weaker : AllocModel → AllocModel → Prop
  | _, .oomAllowed => True
  | .monotonic b₁, .monotonic b₂ => b₁ ≤ b₂
  | .monotonic b₁, .reclaiming b₂ => b₁ ≤ b₂
  | .reclaiming b₁, .reclaiming b₂ => b₁ ≤ b₂
  | .oomAllowed, .monotonic _ => False
  | .oomAllowed, .reclaiming _ => False
  | .reclaiming _, .monotonic _ => False

theorem AllocModel.weaker_refl (am : AllocModel) : am.Weaker am := by
  cases am <;> simp [AllocModel.Weaker]

theorem AllocModel.weaker_oomAllowed (am : AllocModel) : am.Weaker .oomAllowed := by
  cases am <;> trivial

theorem AllocModel.weaker_trans {a b c : AllocModel}
    (h1 : a.Weaker b) (h2 : b.Weaker c) : a.Weaker c := by
  cases a <;> cases b <;> cases c <;> simp only [AllocModel.Weaker] at h1 h2 ⊢ <;> omega

/-! ## 2. Pure Allocation Accounting State (`AllocState`) -/

/-- Pure heap-allocation accounting state tracked orthogonally alongside `MemState`. -/
structure AllocState where
  /-- Current live heap bytes (increases on `alloc`, decreases on `free`). -/
  liveBytes : Nat := 0
  /-- Current number of live heap allocations. -/
  liveAllocs : Nat := 0
  /-- Cumulative allocated bytes since start (monotonically non-decreasing). -/
  totalAllocBytes : Nat := 0
  /-- High-water mark of `liveBytes` reached so far. -/
  peakLiveBytes : Nat := 0
  /-- Cumulative count of allocation operations (`malloc`/`calloc`/`realloc`). -/
  totalAllocOps : Nat := 0
  deriving Repr, Inhabited

@[expose] section
deriving instance DecidableEq for AllocState
end

/-- Empty initial heap-accounting state (`0` bytes, `0` live allocations). -/
@[expose] def AllocState.empty : AllocState := {}

/-- Internal consistency invariant on `AllocState`:
    current live bytes never exceed peak live bytes, which never exceed cumulative allocated bytes. -/
@[expose] def AllocState.WellFormed (s : AllocState) : Prop :=
  s.liveBytes ≤ s.peakLiveBytes ∧ s.peakLiveBytes ≤ s.totalAllocBytes

/-- Whether `s` satisfies the heap-budget discipline `am`. -/
@[expose] def AllocState.within : AllocModel → AllocState → Prop
  | .oomAllowed, _ => True
  | .monotonic b, s => s.totalAllocBytes ≤ b
  | .reclaiming b, s => s.liveBytes ≤ b ∧ s.peakLiveBytes ≤ b

/-- Update `s` for a fresh allocation of `bytes` bytes. -/
@[expose] def AllocState.recordAlloc (s : AllocState) (bytes : Nat) : AllocState where
  liveBytes := s.liveBytes + bytes
  liveAllocs := s.liveAllocs + 1
  totalAllocBytes := s.totalAllocBytes + bytes
  peakLiveBytes := max s.peakLiveBytes (s.liveBytes + bytes)
  totalAllocOps := s.totalAllocOps + 1

/-- Update `s` for freeing a live allocation of `bytes` bytes. -/
@[expose] def AllocState.recordFree (s : AllocState) (bytes : Nat) : AllocState where
  liveBytes := s.liveBytes - bytes
  liveAllocs := s.liveAllocs - 1
  totalAllocBytes := s.totalAllocBytes
  peakLiveBytes := s.peakLiveBytes
  totalAllocOps := s.totalAllocOps

/-- Update `s` for an in-place or steady-state `realloc` replacing `oldBytes` with `newBytes`
    (transient peak equals the post-realloc live bytes `s.liveBytes - oldBytes + newBytes`). -/
@[expose] def AllocState.recordRealloc (s : AllocState) (oldBytes newBytes : Nat) : AllocState where
  liveBytes := s.liveBytes - oldBytes + newBytes
  liveAllocs := s.liveAllocs
  totalAllocBytes := s.totalAllocBytes + newBytes
  peakLiveBytes := max s.peakLiveBytes (s.liveBytes - oldBytes + newBytes)
  totalAllocOps := s.totalAllocOps + 1

/-- Update `s` for a fallback `realloc` (`malloc(newBytes) + memcpy + free(oldBytes)`), where both
    buffers are simultaneously live during the copy (`peakLiveBytes` includes `s.liveBytes + newBytes`). -/
@[expose] def AllocState.recordReallocGrow (s : AllocState) (oldBytes newBytes : Nat) : AllocState where
  liveBytes := s.liveBytes - oldBytes + newBytes
  liveAllocs := s.liveAllocs
  totalAllocBytes := s.totalAllocBytes + newBytes
  peakLiveBytes := max s.peakLiveBytes (s.liveBytes + newBytes)
  totalAllocOps := s.totalAllocOps + 1

theorem AllocState.wellFormed_empty : AllocState.empty.WellFormed := by
  simp [AllocState.WellFormed, AllocState.empty]

theorem AllocState.wellFormed_recordAlloc {s : AllocState} (hwf : s.WellFormed) (bytes : Nat) :
    (s.recordAlloc bytes).WellFormed := by
  rcases hwf with ⟨h1, h2⟩
  simp only [AllocState.WellFormed, AllocState.recordAlloc]
  omega

theorem AllocState.wellFormed_recordFree {s : AllocState} (hwf : s.WellFormed) (bytes : Nat) :
    (s.recordFree bytes).WellFormed := by
  rcases hwf with ⟨h1, h2⟩
  simp only [AllocState.WellFormed, AllocState.recordFree]
  omega

theorem AllocState.wellFormed_recordRealloc {s : AllocState} (hwf : s.WellFormed)
    (oldBytes newBytes : Nat) :
    (s.recordRealloc oldBytes newBytes).WellFormed := by
  rcases hwf with ⟨h1, h2⟩
  simp only [AllocState.WellFormed, AllocState.recordRealloc]
  omega

theorem AllocState.wellFormed_recordReallocGrow {s : AllocState} (hwf : s.WellFormed)
    (oldBytes newBytes : Nat) :
    (s.recordReallocGrow oldBytes newBytes).WellFormed := by
  rcases hwf with ⟨h1, h2⟩
  simp only [AllocState.WellFormed, AllocState.recordReallocGrow]
  omega

@[simp] theorem AllocState.within_oomAllowed (s : AllocState) :
    s.within .oomAllowed := trivial

theorem AllocState.within_empty (am : AllocModel) :
    AllocState.empty.within am := by
  cases am <;> simp [AllocState.within, AllocState.empty]

theorem AllocState.within_of_weaker {am₁ am₂ : AllocModel} {s : AllocState}
    (hwf : s.WellFormed) (hw : am₁.Weaker am₂) (h : s.within am₁) :
    s.within am₂ := by
  rcases hwf with ⟨h1, h2⟩
  cases am₁ <;> cases am₂ <;> simp only [AllocModel.Weaker, AllocState.within] at hw h ⊢
  all_goals first | trivial | exact False.elim hw | omega | exact ⟨by omega, by omega⟩

theorem AllocState.within_reclaiming_of_monotonic {s : AllocState} {b : Nat}
    (hwf : s.WellFormed) (h : s.within (.monotonic b)) :
    s.within (.reclaiming b) :=
  AllocState.within_of_weaker (am₁ := .monotonic b) (am₂ := .reclaiming b) hwf (Nat.le_refl b) h

theorem AllocState.within_oomAllowed_of_any {am : AllocModel} {s : AllocState}
    (_h : s.within am) : s.within .oomAllowed := trivial

/-! ## 3. Per-Call Allocation Effect Deltas (`AllocDelta`) -/

/-- Orthogonal heap-allocation effect summary of a single call or region. -/
structure AllocDelta where
  /-- Cumulative bytes newly allocated during the call. -/
  allocBytes : Nat := 0
  /-- Live bytes freed during the call. -/
  freedBytes : Nat := 0
  /-- Number of allocations performed during the call. -/
  allocCount : Nat := 0
  /-- Number of frees performed during the call. -/
  freedCount : Nat := 0
  /-- Maximum transient live bytes held above entry `liveBytes` during the call
      (e.g., `bytes` for `malloc(bytes)`, `0` for `free`, `newBytes` for fallback `realloc`). -/
  peakExtra : Nat := 0
  /-- Maximum transient live allocations held above entry `liveAllocs` during the call. -/
  peakExtraAllocs : Nat := 0
  deriving Repr, Inhabited

@[expose] section
deriving instance DecidableEq for AllocDelta
end

/-- Zero allocation delta (pure / non-allocating call). -/
@[expose] def AllocDelta.zero : AllocDelta := {}

/-- Allocation delta for a single `malloc(bytes)` / `calloc(bytes)` call. -/
@[expose] def AllocDelta.ofAlloc (bytes : Nat) : AllocDelta where
  allocBytes := bytes
  freedBytes := 0
  allocCount := 1
  freedCount := 0
  peakExtra := bytes
  peakExtraAllocs := 1

/-- Allocation delta for freeing a live allocation of `bytes` bytes. -/
@[expose] def AllocDelta.ofFree (bytes : Nat) : AllocDelta where
  allocBytes := 0
  freedBytes := bytes
  allocCount := 0
  freedCount := 1
  peakExtra := 0
  peakExtraAllocs := 0

/-- Allocation delta for `realloc(oldBytes -> newBytes)` (conservatively allowing both buffers
    to be live simultaneously during copy, so `peakExtra = newBytes`). -/
@[expose] def AllocDelta.ofRealloc (oldBytes newBytes : Nat) : AllocDelta where
  allocBytes := newBytes
  freedBytes := oldBytes
  allocCount := 1
  freedCount := 1
  peakExtra := newBytes
  peakExtraAllocs := 1

/-- Sequential composition of two call allocation deltas `d₁` followed by `d₂`. -/
@[expose] def AllocDelta.seq (d₁ d₂ : AllocDelta) : AllocDelta where
  allocBytes := d₁.allocBytes + d₂.allocBytes
  freedBytes := d₁.freedBytes + d₂.freedBytes
  allocCount := d₁.allocCount + d₂.allocCount
  freedCount := d₁.freedCount + d₂.freedCount
  peakExtra := max d₁.peakExtra (d₁.allocBytes - d₁.freedBytes + d₂.peakExtra)
  peakExtraAllocs := max d₁.peakExtraAllocs (d₁.allocCount - d₁.freedCount + d₂.peakExtraAllocs)

/-- Apply `d : AllocDelta` to `s : AllocState`. Uses `s.liveBytes + d.allocBytes - d.freedBytes`
    (and `s.liveAllocs + d.allocCount - d.freedCount`) so allocating and freeing temporaries
    starting from `liveBytes = 0` never truncates early. -/
@[expose] def AllocState.applyDelta (s : AllocState) (d : AllocDelta) : AllocState where
  liveBytes := s.liveBytes + d.allocBytes - d.freedBytes
  liveAllocs := s.liveAllocs + d.allocCount - d.freedCount
  totalAllocBytes := s.totalAllocBytes + d.allocBytes
  peakLiveBytes := max s.peakLiveBytes (max (s.liveBytes + d.peakExtra)
    (s.liveBytes + d.allocBytes - d.freedBytes))
  totalAllocOps := s.totalAllocOps + d.allocCount

@[simp] theorem AllocState.applyDelta_zero {s : AllocState} (hwf : s.WellFormed) :
    s.applyDelta .zero = s := by
  rcases hwf with ⟨h1, _⟩
  rcases s with ⟨lb, la, tab, plb, ops⟩
  dsimp only [] at h1
  simp only [AllocState.applyDelta, AllocDelta.zero, Nat.sub_zero, Nat.add_zero]
  congr 1
  omega

@[simp] theorem AllocState.applyDelta_ofAlloc (s : AllocState) (bytes : Nat) :
    s.applyDelta (.ofAlloc bytes) = s.recordAlloc bytes := by
  simp only [AllocState.applyDelta, AllocDelta.ofAlloc, AllocState.recordAlloc, Nat.sub_zero,
    Nat.max_self]

@[simp] theorem AllocState.applyDelta_ofFree {s : AllocState} (bytes : Nat) (hwf : s.WellFormed) :
    s.applyDelta (.ofFree bytes) = s.recordFree bytes := by
  rcases hwf with ⟨h1, _⟩
  rcases s with ⟨lb, la, tab, plb, ops⟩
  dsimp only [] at h1
  simp only [AllocState.applyDelta, AllocDelta.ofFree, AllocState.recordFree, Nat.add_zero]
  congr 1
  omega

theorem AllocState.applyDelta_ofRealloc {s : AllocState} (oldBytes newBytes : Nat)
    (hlb : oldBytes ≤ s.liveBytes) :
    s.applyDelta (.ofRealloc oldBytes newBytes) = s.recordReallocGrow oldBytes newBytes := by
  rcases s with ⟨lb, la, tab, plb, ops⟩
  dsimp only [] at hlb
  simp only [AllocState.applyDelta, AllocDelta.ofRealloc, AllocState.recordReallocGrow]
  congr 1 <;> omega

/-- Well-formedness of an `AllocDelta`: transient peak extra never exceeds cumulative allocated bytes. -/
@[expose] def AllocDelta.WellFormed (d : AllocDelta) : Prop :=
  d.peakExtra ≤ d.allocBytes

theorem AllocDelta.wellFormed_zero : AllocDelta.zero.WellFormed := Nat.le_refl 0
theorem AllocDelta.wellFormed_ofAlloc (b : Nat) : (AllocDelta.ofAlloc b).WellFormed := Nat.le_refl b
theorem AllocDelta.wellFormed_ofFree (b : Nat) : (AllocDelta.ofFree b).WellFormed := Nat.le_refl 0
theorem AllocDelta.wellFormed_ofRealloc (o n : Nat) : (AllocDelta.ofRealloc o n).WellFormed :=
  Nat.le_refl n

theorem AllocDelta.wellFormed_seq {d₁ d₂ : AllocDelta}
    (h1 : d₁.WellFormed) (h2 : d₂.WellFormed) : (d₁.seq d₂).WellFormed := by
  simp only [AllocDelta.WellFormed, AllocDelta.seq] at h1 h2 ⊢
  omega

theorem AllocState.wellFormed_applyDelta {s : AllocState} {d : AllocDelta}
    (hs : s.WellFormed) (hd : d.WellFormed) : (s.applyDelta d).WellFormed := by
  rcases hs with ⟨h1, h2⟩
  simp only [AllocState.WellFormed, AllocState.applyDelta, AllocDelta.WellFormed] at hd ⊢
  omega

/-- Budget admission condition for applying `d : AllocDelta` to state `s` under `am : AllocModel`:
    - `.oomAllowed`: always `True` (zero budget obligations),
    - `.monotonic B`: `s.totalAllocBytes + d.allocBytes ≤ B` (purely additive, `omega`-friendly),
    - `.reclaiming B`: `s.peakLiveBytes ≤ B ∧ s.liveBytes + d.peakExtra ≤ B ∧ s.liveBytes + d.allocBytes - d.freedBytes ≤ B`. -/
@[expose] def AllocDelta.Allows : AllocModel → AllocState → AllocDelta → Prop
  | .oomAllowed, _, _ => True
  | .monotonic b, s, d => s.totalAllocBytes + d.allocBytes ≤ b
  | .reclaiming b, s, d =>
      s.peakLiveBytes ≤ b ∧
      s.liveBytes + d.peakExtra ≤ b ∧
      s.liveBytes + d.allocBytes - d.freedBytes ≤ b

@[simp] theorem AllocDelta.allows_oomAllowed (s : AllocState) (d : AllocDelta) :
    d.Allows .oomAllowed s := trivial

@[simp] theorem AllocDelta.allows_zero_of_within {am : AllocModel} {s : AllocState}
    (h : s.within am) : AllocDelta.zero.Allows am s := by
  cases am with
  | oomAllowed => trivial
  | monotonic b =>
      simp only [AllocDelta.Allows, AllocDelta.zero, AllocState.within] at h ⊢; omega
  | reclaiming b =>
      simp only [AllocDelta.Allows, AllocDelta.zero, AllocState.within] at h ⊢; omega

theorem AllocDelta.allows_of_weaker {am₁ am₂ : AllocModel} {s : AllocState} {d : AllocDelta}
    (hs : s.WellFormed) (hd : d.WellFormed) (hw : am₁.Weaker am₂)
    (h : d.Allows am₁ s) : d.Allows am₂ s := by
  rcases hs with ⟨h1, h2⟩
  simp only [AllocDelta.WellFormed] at hd
  cases am₁ <;> cases am₂ <;> simp only [AllocModel.Weaker, AllocDelta.Allows] at hw h ⊢
  all_goals first | trivial | exact False.elim hw | omega | exact ⟨by omega, by omega, by omega⟩

theorem AllocDelta.within_applyDelta {am : AllocModel} {s : AllocState} {d : AllocDelta}
    (h : d.Allows am s) : (s.applyDelta d).within am := by
  cases am with
  | oomAllowed => trivial
  | monotonic b =>
      simp only [AllocDelta.Allows, AllocState.within, AllocState.applyDelta] at h ⊢; exact h
  | reclaiming b =>
      simp only [AllocDelta.Allows, AllocState.within, AllocState.applyDelta] at h ⊢
      omega

theorem AllocDelta.allows_ofAlloc_reclaiming {b : Nat} {s : AllocState} {bytes : Nat}
    (hpeak : s.peakLiveBytes ≤ b) (hadd : s.liveBytes + bytes ≤ b) :
    (AllocDelta.ofAlloc bytes).Allows (.reclaiming b) s := by
  simp only [AllocDelta.Allows, AllocDelta.ofAlloc]
  omega

theorem AllocDelta.allows_ofFree_reclaiming {b : Nat} {s : AllocState} {bytes : Nat}
    (hwithin : s.within (.reclaiming b)) :
    (AllocDelta.ofFree bytes).Allows (.reclaiming b) s := by
  rcases hwithin with ⟨hlb, hpk⟩
  simp only [AllocDelta.Allows, AllocDelta.ofFree]
  omega

theorem AllocDelta.allows_ofFree_monotonic {b : Nat} {s : AllocState} {bytes : Nat}
    (hwithin : s.within (.monotonic b)) :
    (AllocDelta.ofFree bytes).Allows (.monotonic b) s := by
  simp only [AllocDelta.Allows, AllocDelta.ofFree, AllocState.within] at hwithin ⊢
  omega

theorem AllocDelta.allows_seq_first {am : AllocModel} {s : AllocState} {d₁ d₂ : AllocDelta}
    (h : (d₁.seq d₂).Allows am s) : d₁.Allows am s := by
  cases am with
  | oomAllowed => trivial
  | monotonic b =>
      simp only [AllocDelta.Allows, AllocDelta.seq] at h ⊢; omega
  | reclaiming b =>
      simp only [AllocDelta.Allows, AllocDelta.seq] at h ⊢
      omega

theorem AllocDelta.allows_seq_second {am : AllocModel} {s : AllocState} {d₁ d₂ : AllocDelta}
    (hfreed : d₁.freedBytes ≤ s.liveBytes)
    (h : (d₁.seq d₂).Allows am s) : d₂.Allows am (s.applyDelta d₁) := by
  cases am with
  | oomAllowed => trivial
  | monotonic b =>
      simp only [AllocDelta.Allows, AllocDelta.seq, AllocState.applyDelta] at h ⊢; omega
  | reclaiming b =>
      simp only [AllocDelta.Allows, AllocDelta.seq, AllocState.applyDelta] at h ⊢
      omega

/-! ## 4. Orthogonal Allocation-Aware Call Summaries (`AllocCallSummary`) -/

/-- Optional live-allocation count admission check (`none` = unbounded). -/
@[expose] def checkLiveAllocCap (cap : Option Nat) (s : AllocState) (d : AllocDelta) : Prop :=
  match cap with
  | none => True
  | some n => s.liveAllocs + d.peakExtraAllocs ≤ n ∧ s.liveAllocs + d.allocCount - d.freedCount ≤ n

@[simp] theorem checkLiveAllocCap_none (s : AllocState) (d : AllocDelta) :
    checkLiveAllocCap none s d := trivial

theorem checkLiveAllocCap_some_iff (n : Nat) (s : AllocState) (d : AllocDelta) :
    checkLiveAllocCap (some n) s d ↔
      s.liveAllocs + d.peakExtraAllocs ≤ n ∧ s.liveAllocs + d.allocCount - d.freedCount ≤ n :=
  Iff.rfl

/-- Orthogonal allocation-aware call summary pairing a functional `WorldCallSummary U DivW` with
    a pure allocation effect delta `delta` (and optional live-block ceiling).
    A single `AllocCallSummary` projects uniformly to `.oomAllowed`, `.monotonic B`, and
    `.reclaiming B` via `toWorldCallSummary am` without re-proving functional behavior. -/
structure AllocCallSummary (U DivW : Type) where
  /-- Functional memory + user-state call summary. -/
  summary : Shallow.WorldCallSummary U DivW
  /-- Orthogonal heap-allocation effect delta of the call. -/
  delta : List Val → List Extent → List Bytes → U → AllocDelta
  /-- Optional live-allocation count ceiling (`none` = unbounded). -/
  maxLiveAllocs : Option Nat := none

/-- Lift a non-allocating `WorldCallSummary` into an `AllocCallSummary` with `AllocDelta.zero`. -/
@[expose] def AllocCallSummary.ofPureSummary {U DivW : Type}
    (S : Shallow.WorldCallSummary U DivW) : AllocCallSummary U DivW where
  summary := S
  delta := fun _ _ _ _ => .zero
  maxLiveAllocs := none

/-- Frame an extra user-state component `U₂` untouched across an `AllocCallSummary`. -/
@[expose] def AllocCallSummary.frameUser {U₁ U₂ DivW : Type}
    (S : AllocCallSummary U₁ DivW) : AllocCallSummary (U₁ × U₂) DivW where
  summary := S.summary.frameUser
  delta := fun args ext ins u => S.delta args ext ins u.1
  maxLiveAllocs := S.maxLiveAllocs

/-- Project an `AllocCallSummary` onto `WorldCallSummary (U × AllocState) DivW` under any
    `am : AllocModel`:
    - under `.oomAllowed`, `AllocDelta.Allows .oomAllowed` reduces to `True` (zero byte obligations);
    - under `.monotonic B`, adds only `u.2.totalAllocBytes + d.allocBytes ≤ B`;
    - under `.reclaiming B`, checks live-bytes peak `u.2.liveBytes + d.peakExtra ≤ B` and credits
      freed bytes back in `u'.2 = u.2.applyDelta d`. -/
@[expose] def AllocCallSummary.toWorldCallSummary {U DivW : Type}
    (S : AllocCallSummary U DivW) (am : AllocModel) :
    Shallow.WorldCallSummary (U × AllocState) DivW where
  params := S.summary.params
  pre := fun args ext ins u =>
    let d := S.delta args ext ins u.1
    S.summary.pre args ext ins u.1 ∧
    d.Allows am u.2 ∧
    checkLiveAllocCap S.maxLiveAllocs u.2 d
  post := fun args ext ins u rets outs fresh u' =>
    let d := S.delta args ext ins u.1
    S.summary.post args ext ins u.1 rets outs fresh u'.1 ∧
    u'.2 = u.2.applyDelta d
  consumed := S.summary.consumed
  ctDelta := S.summary.ctDelta

/-- Project an `AllocCallSummary` at fixed `(u, alloc)` into a plain `CallSummary DivW`. -/
@[expose] def AllocCallSummary.toCallSummary {U DivW : Type}
    (S : AllocCallSummary U DivW) (am : AllocModel) (u : U × AllocState) : CallSummary DivW :=
  (S.toWorldCallSummary am).toCallSummary u

theorem AllocCallSummary.instOk_iff {U DivW : Type}
    (S : AllocCallSummary U DivW) (am : AllocModel)
    (w : WorldState (U × AllocState)) (σ : List Slice) :
    (S.toWorldCallSummary am).instOk w σ ↔
      S.summary.instOk ⟨w.mem, w.user.1⟩ σ :=
  Iff.rfl

theorem AllocCallSummary.pre_oomAllowed_iff {U DivW : Type}
    (S : AllocCallSummary U DivW) (hcap : S.maxLiveAllocs = none)
    (args : List Val) (ext : List Extent) (ins : List Bytes) (u : U × AllocState) :
    (S.toWorldCallSummary .oomAllowed).pre args ext ins u ↔
      S.summary.pre args ext ins u.1 := by
  simp [AllocCallSummary.toWorldCallSummary, hcap]

theorem AllocCallSummary.pre_weaken {U DivW : Type}
    (S : AllocCallSummary U DivW) {am₁ am₂ : AllocModel}
    {args : List Val} {ext : List Extent} {ins : List Bytes} {u : U × AllocState}
    (hs : u.2.WellFormed) (hd : (S.delta args ext ins u.1).WellFormed)
    (hw : am₁.Weaker am₂)
    (hpre : (S.toWorldCallSummary am₁).pre args ext ins u) :
    (S.toWorldCallSummary am₂).pre args ext ins u := by
  rcases hpre with ⟨hf, hall, hcap⟩
  exact ⟨hf, AllocDelta.allows_of_weaker hs hd hw hall, hcap⟩

/-! ## 5. ISA-Agnostic `AllocShallowBackend` & One-Proof-Three-Instantiations Combinators -/

/-- Architecture-neutral shallow allocator backend interpreting `AllocState` into `Prop_` under
    a chosen `am : AllocModel`. Application leaf proofs parameterized by `(am : AllocModel)` and
    `(backend : AllocShallowBackend Prop_ am)` instantiate uniformly to `.oomAllowed`,
    `.monotonic B`, and `.reclaiming B` with zero re-proving. -/
structure AllocShallowBackend (Prop_ : Type) [L : IpmLogic Prop_] (am : AllocModel) where
  /-- Shallow interpretation of the current allocator accounting state `AllocState`. -/
  heapState : ShallowState AllocState Prop_
  /-- Opaque per-allocation allocator metadata token (separate from payload `ptsTo`). -/
  blockToken : BitVec 64 → Nat → Prop_
  /-- Optional live-allocation count cap enforced by the concrete backend (`none` = unbounded). -/
  maxLiveAllocs : Option Nat := none

/-- Combine an application user state `userSpec` with `backend.heapState` into one
    `ShallowState (U × AllocState) Prop_`. -/
@[expose] def AllocShallowBackend.worldSpec {U Prop_ : Type} [L : IpmLogic Prop_] {am : AllocModel}
    (backend : AllocShallowBackend Prop_ am) (userSpec : ShallowState U Prop_) :
    ShallowState (U × AllocState) Prop_ :=
  ShallowState.prod userSpec backend.heapState

theorem AllocShallowBackend.interpWorld_eq {U Prop_ : Type} [L : IpmLogic Prop_] {am : AllocModel}
    (backend : AllocShallowBackend Prop_ am) (userSpec : ShallowState U Prop_)
    (m : MemState) (u : U) (a : AllocState) :
    interpWorld (L := L) (backend.worldSpec userSpec) ⟨m, (u, a)⟩ =
      L.sepConj (interpWorld (L := L) userSpec ⟨m, u⟩) (backend.heapState.interpState a) :=
  interpWorld_prod_eq userSpec backend.heapState m u a

theorem AllocShallowBackend.frame_user {U Prop_ : Type} [L : IpmLogic Prop_] {am : AllocModel}
    (backend : AllocShallowBackend Prop_ am) (userSpec : ShallowState U Prop_)
    {m m' : MemState} {u u' : U} (a : AllocState)
    (h : L.Entails (interpWorld (L := L) userSpec ⟨m, u⟩)
      (interpWorld (L := L) userSpec ⟨m', u'⟩)) :
    L.Entails (interpWorld (L := L) (backend.worldSpec userSpec) ⟨m, (u, a)⟩)
      (interpWorld (L := L) (backend.worldSpec userSpec) ⟨m', (u', a)⟩) :=
  interpWorld_prod_frame_left userSpec backend.heapState a h

theorem AllocShallowBackend.frame_alloc {U Prop_ : Type} [L : IpmLogic Prop_] {am : AllocModel}
    (backend : AllocShallowBackend Prop_ am) (userSpec : ShallowState U Prop_)
    {m m' : MemState} (u : U) {a a' : AllocState}
    (h : L.Entails (interpWorld (L := L) backend.heapState ⟨m, a⟩)
      (interpWorld (L := L) backend.heapState ⟨m', a'⟩)) :
    L.Entails (interpWorld (L := L) (backend.worldSpec userSpec) ⟨m, (u, a)⟩)
      (interpWorld (L := L) (backend.worldSpec userSpec) ⟨m', (u, a')⟩) :=
  interpWorld_prod_frame_right userSpec backend.heapState u h

/-- A leaf `wpFnTerm` proof parameterized polymorphically over `(am : AllocModel)` and
    `(backend : AllocShallowBackend Prop_ am)` instantiates directly to `.oomAllowed`,
    `.monotonic B`, and `.reclaiming B` without re-proving the function body. -/
structure AllocParametricWpFnTerm {Prop_ : Type} [L : IpmLogic Prop_]
    (A : V4Arch Prop_) (lm : LeakModel) (ctx : Prop_)
    (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (U : Type) (userSpec : ShallowState U Prop_) (summary : AllocCallSummary U A.DivW) where
  /-- Uniform proof valid for every `AllocModel` and every compatible `AllocShallowBackend`
      given a callee environment `envCtx` supplying the allocator specs. -/
  proof :
    ∀ (am : AllocModel) (backend : AllocShallowBackend Prop_ am) (envCtx : A.EnvCtx)
      (w : WorldState (U × AllocState)) (σ : List Slice) (args : List Val)
      (ext : List Extent) (ins : List Bytes),
      (summary.toWorldCallSummary am).pre args ext ins w.user →
      L.Entails
        (L.sepConj ctx (interpWorld (L := L) (backend.worldSpec userSpec) w))
        (wpFnTerm A lm envCtx cfg fn ab
          (fun rets =>
            L.sepExistsT fun outs : List Bytes =>
            L.sepExistsT fun fresh : List (Origin × Bytes) =>
            L.sepExistsT fun u' : U × AllocState =>
              L.sepConj
                (L.pure ((summary.toWorldCallSummary am).post args ext ins w.user rets outs fresh u'))
                (interpWorld (L := L) (backend.worldSpec userSpec)
                  ⟨w.mem.applyCall summary.summary.params σ outs summary.summary.consumed fresh, u'⟩))
          tailPost onExit args)

/-- Instantiate a polymorphic `AllocParametricWpFnTerm` proof to `.oomAllowed` (zero byte budget). -/
theorem AllocParametricWpFnTerm.instOomAllowed {Prop_ : Type} [L : IpmLogic Prop_]
    {A : V4Arch Prop_} {lm : LeakModel} {ctx : Prop_}
    {cfg : A.CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {tailPost : List Val → Prop_}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {U : Type} {userSpec : ShallowState U Prop_} {summary : AllocCallSummary U A.DivW}
    (p : AllocParametricWpFnTerm A lm ctx cfg fn ab tailPost onExit U userSpec summary)
    (backend : AllocShallowBackend Prop_ .oomAllowed) (envCtx : A.EnvCtx)
    (w : WorldState (U × AllocState)) (σ : List Slice) (args : List Val)
    (ext : List Extent) (ins : List Bytes)
    (hpre : summary.summary.pre args ext ins w.user.1)
    (hcap : checkLiveAllocCap summary.maxLiveAllocs w.user.2 (summary.delta args ext ins w.user.1)) :
    L.Entails
      (L.sepConj ctx (interpWorld (L := L) (backend.worldSpec userSpec) w))
      (wpFnTerm A lm envCtx cfg fn ab
        (fun rets =>
          L.sepExistsT fun outs : List Bytes =>
          L.sepExistsT fun fresh : List (Origin × Bytes) =>
          L.sepExistsT fun u' : U × AllocState =>
            L.sepConj
              (L.pure ((summary.toWorldCallSummary .oomAllowed).post args ext ins w.user rets outs fresh u'))
              (interpWorld (L := L) (backend.worldSpec userSpec)
                ⟨w.mem.applyCall summary.summary.params σ outs summary.summary.consumed fresh, u'⟩))
        tailPost onExit args) :=
  p.proof .oomAllowed backend envCtx w σ args ext ins ⟨hpre, trivial, hcap⟩

/-- Instantiate a polymorphic `AllocParametricWpFnTerm` proof to `.monotonic bound`. -/
theorem AllocParametricWpFnTerm.instMonotonic {Prop_ : Type} [L : IpmLogic Prop_]
    {A : V4Arch Prop_} {lm : LeakModel} {ctx : Prop_}
    {cfg : A.CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {tailPost : List Val → Prop_}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {U : Type} {userSpec : ShallowState U Prop_} {summary : AllocCallSummary U A.DivW}
    (p : AllocParametricWpFnTerm A lm ctx cfg fn ab tailPost onExit U userSpec summary)
    (bound : Nat) (backend : AllocShallowBackend Prop_ (.monotonic bound)) (envCtx : A.EnvCtx)
    (w : WorldState (U × AllocState)) (σ : List Slice) (args : List Val)
    (ext : List Extent) (ins : List Bytes)
    (hpre : summary.summary.pre args ext ins w.user.1)
    (hbud : w.user.2.totalAllocBytes + (summary.delta args ext ins w.user.1).allocBytes ≤ bound)
    (hcap : checkLiveAllocCap summary.maxLiveAllocs w.user.2 (summary.delta args ext ins w.user.1)) :
    L.Entails
      (L.sepConj ctx (interpWorld (L := L) (backend.worldSpec userSpec) w))
      (wpFnTerm A lm envCtx cfg fn ab
        (fun rets =>
          L.sepExistsT fun outs : List Bytes =>
          L.sepExistsT fun fresh : List (Origin × Bytes) =>
          L.sepExistsT fun u' : U × AllocState =>
            L.sepConj
              (L.pure ((summary.toWorldCallSummary (.monotonic bound)).post args ext ins w.user rets outs fresh u'))
              (interpWorld (L := L) (backend.worldSpec userSpec)
                ⟨w.mem.applyCall summary.summary.params σ outs summary.summary.consumed fresh, u'⟩))
        tailPost onExit args) :=
  p.proof (.monotonic bound) backend envCtx w σ args ext ins ⟨hpre, hbud, hcap⟩

/-- Instantiate a polymorphic `AllocParametricWpFnTerm` proof to `.reclaiming bound`. -/
theorem AllocParametricWpFnTerm.instReclaiming {Prop_ : Type} [L : IpmLogic Prop_]
    {A : V4Arch Prop_} {lm : LeakModel} {ctx : Prop_}
    {cfg : A.CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {tailPost : List Val → Prop_}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {U : Type} {userSpec : ShallowState U Prop_} {summary : AllocCallSummary U A.DivW}
    (p : AllocParametricWpFnTerm A lm ctx cfg fn ab tailPost onExit U userSpec summary)
    (bound : Nat) (backend : AllocShallowBackend Prop_ (.reclaiming bound)) (envCtx : A.EnvCtx)
    (w : WorldState (U × AllocState)) (σ : List Slice) (args : List Val)
    (ext : List Extent) (ins : List Bytes)
    (hpre : summary.summary.pre args ext ins w.user.1)
    (hbud : (summary.delta args ext ins w.user.1).Allows (.reclaiming bound) w.user.2)
    (hcap : checkLiveAllocCap summary.maxLiveAllocs w.user.2 (summary.delta args ext ins w.user.1)) :
    L.Entails
      (L.sepConj ctx (interpWorld (L := L) (backend.worldSpec userSpec) w))
      (wpFnTerm A lm envCtx cfg fn ab
        (fun rets =>
          L.sepExistsT fun outs : List Bytes =>
          L.sepExistsT fun fresh : List (Origin × Bytes) =>
          L.sepExistsT fun u' : U × AllocState =>
            L.sepConj
              (L.pure ((summary.toWorldCallSummary (.reclaiming bound)).post args ext ins w.user rets outs fresh u'))
              (interpWorld (L := L) (backend.worldSpec userSpec)
                ⟨w.mem.applyCall summary.summary.params σ outs summary.summary.consumed fresh, u'⟩))
        tailPost onExit args) :=
  p.proof (.reclaiming bound) backend envCtx w σ args ext ins ⟨hpre, hbud, hcap⟩

end

end ProofLib.V4.Shallow

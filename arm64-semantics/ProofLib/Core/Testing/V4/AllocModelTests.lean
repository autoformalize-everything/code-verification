/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Core.V4.Shallow.AllocModel
import ProofLib.Core.V4.Shallow.OriginsBudget
import ProofLib.Core.V4.Tactics.Budget
import ProofLib.Core.V4.Tactics.Frame

/-!
# ProofLib V4 `AllocModel`, `OriginsBudget`, & `origin_budget_solve` Tests

- **Layer / Role**: ISA-agnostic regression tests (`prooflib-core`, `Role::Testing`, zero
  target-ISA imports).
- **Coverage**:
  1. `AllocModel` strength lattice (`.monotonic B` → `.reclaiming B` → `.oomAllowed`) and
     `AllocState` / `AllocDelta` conservation laws.
  2. Single `AllocCallSummary` + `AllocParametricWpFnTerm` instantiated to `.oomAllowed`,
     `.monotonic B`, and `.reclaiming B` with zero leaf re-proving.
  3. `Origins.liveBytes` / `liveCount` and `MemState.liveBytes` / `liveCount` across straight-line
     `alloc`, `writeSlice`, `storeVal`, `free`, `realloc` (`applyCall`), and `iterMemStep` loops.
  4. `origin_budget_solve` positive tests (straight-line, loop conservation, `OriginsAllocSync`)
     and negative `#guard_msgs` test rejecting an exceeded budget.
  5. `v4_origin_rw` automatically simplifying `MemState.liveBytes` across writes and `alloc`+`free`.
-/

set_option autoImplicit false

namespace ProofLib.Core.Testing.V4.AllocModelTests

open AtomSep.IPM ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics

/-! ## 1. `AllocModel` Ordering & One-Summary-Three-Instantiations -/

private def sampleAllocSummary : AllocCallSummary Unit Unit where
  summary :=
    { params := []
      pre := fun _ _ _ _ => True
      post := fun _ _ _ _ _ _ _ _ => True }
  delta := fun _ _ _ _ => AllocDelta.ofAlloc 64
  maxLiveAllocs := none

example (s : AllocState) :
    (sampleAllocSummary.toWorldCallSummary .oomAllowed).pre [] [] [] ((), s) := by
  simp [sampleAllocSummary, AllocCallSummary.toWorldCallSummary]

example (s : AllocState) (h : s.totalAllocBytes + 64 ≤ 1024) :
    (sampleAllocSummary.toWorldCallSummary (.monotonic 1024)).pre [] [] [] ((), s) := by
  refine ⟨trivial, ?_, trivial⟩
  origin_budget_solve [sampleAllocSummary]

example (s : AllocState) (hpk : s.peakLiveBytes ≤ 1024) (hlb : s.liveBytes + 64 ≤ 1024) :
    (sampleAllocSummary.toWorldCallSummary (.reclaiming 1024)).pre [] [] [] ((), s) := by
  refine ⟨trivial, ?_, trivial⟩
  origin_budget_solve [sampleAllocSummary]

example (s : AllocState) (hwf : s.WellFormed)
    (hmono : (sampleAllocSummary.toWorldCallSummary (.monotonic 1024)).pre [] [] [] ((), s)) :
    (sampleAllocSummary.toWorldCallSummary (.reclaiming 1024)).pre [] [] [] ((), s) :=
  sampleAllocSummary.pre_weaken (am₁ := .monotonic 1024) hwf
    (AllocDelta.wellFormed_ofAlloc 64) (Nat.le_refl 1024) hmono

example (s : AllocState) (hwf : s.WellFormed)
    (hrec : (sampleAllocSummary.toWorldCallSummary (.reclaiming 1024)).pre [] [] [] ((), s)) :
    (sampleAllocSummary.toWorldCallSummary .oomAllowed).pre [] [] [] ((), s) :=
  sampleAllocSummary.pre_weaken (am₁ := .reclaiming 1024) hwf
    (AllocDelta.wellFormed_ofAlloc 64) trivial hrec

/-! ## 2. Sequential `AllocDelta.seq` Composition (`malloc` → `free` → `malloc`) -/

example (s : AllocState) (hpk : s.peakLiveBytes ≤ 256) (hlb : s.liveBytes + 128 ≤ 256) :
    let d := ((AllocDelta.ofAlloc 128).seq (AllocDelta.ofFree 128)).seq (AllocDelta.ofAlloc 128)
    d.Allows (.reclaiming 256) s := by
  dsimp only []
  origin_budget_solve

example (s : AllocState) (h : s.totalAllocBytes + 256 ≤ 512) :
    let d := ((AllocDelta.ofAlloc 128).seq (AllocDelta.ofFree 128)).seq (AllocDelta.ofAlloc 128)
    d.Allows (.monotonic 512) s := by
  dsimp only []
  origin_budget_solve

/-! ## 3. `Origins.liveBytes` / `liveCount` & `origin_budget_solve` -/

example (st : MemState) (o1 o2 : Origin) (b1 b2 : Bytes)
    (h1 : o1.ext.len = 64) (h2 : o2.ext.len = 128) (hB : st.liveBytes + 192 ≤ 1024) :
    let r1 := st.alloc o1 b1
    let r2 := r1.1.alloc o2 b2
    let st3 := r2.1.writeOrigin r1.2 b1
    st3.liveBytes ≤ 1024 ∧ st3.liveCount = st.liveCount + 2 := by
  dsimp only []
  origin_budget_solve [h1, h2]

example (st : MemState) (o : Origin) (bs : Bytes) (s : Slice) (v : Val) :
    let r := st.alloc o bs
    let st2 := r.1.storeVal .w64 s v
    let st3 := st2.free r.2
    st3.liveBytes = st.liveBytes ∧ st3.liveCount = st.liveCount := by
  dsimp only []
  have hget : ((st.alloc o bs).1.storeVal .w64 s v).origins[(st.alloc o bs).2]? = some (some o) := by
    simp [MemState.storeVal, MemState.writeSlice, MemState.writeOrigin, MemState.alloc]
  origin_budget_solve

/-- `realloc` modeled as `free oldOid` followed by `alloc oNew newBs`, discharged in one call. -/
example (st : MemState) (oid : OriginId) (oOld oNew : Origin) (newBs : Bytes)
    (ho : st.origins[oid]? = some (some oOld))
    (hOld : oOld.ext.len = 64) (hNew : oNew.ext.len = 128)
    (hB : st.liveBytes + 64 ≤ 512) :
    let st' := ((st.free oid).alloc oNew newBs).1
    st'.liveBytes ≤ 512 ∧ st'.liveCount = st.liveCount := by
  dsimp only []
  origin_budget_solve [hOld, hNew]

/-- Loop conservation: `n` iterations of `alloc temp` + `write` + `free temp` preserve
    both `liveBytes` and `liveCount`. -/
example (st : MemState) (oTmp : Origin) (bTmp : Bytes) (n : Nat) :
    let step : MemState → MemState := fun s =>
      let r := s.alloc oTmp bTmp
      r.1.free r.2
    (iterMemStep step n st).liveBytes = st.liveBytes ∧
    (iterMemStep step n st).liveCount = st.liveCount := by
  dsimp only []
  refine liveBytes_iter_preserved _ (fun s => ?_) n st
  origin_budget_solve

/-- `OriginsAllocSync` preservation across `alloc` and `free` in one `origin_budget_solve` call. -/
example (st : MemState) (a : AllocState) (o : Origin) (bs : Bytes)
    (hsync : OriginsAllocSync st a) :
    OriginsAllocSync (st.alloc o bs).1 (a.recordAlloc o.ext.len) := by
  origin_budget_solve

/-- `v4_origin_rw` automatically normalizes `MemState.liveBytes` across writes and `alloc`+`free`. -/
example (st : MemState) (o : Origin) (bs : Bytes) (s : Slice) (newBs : Bytes) :
    (((st.alloc o bs).1.free (st.alloc o bs).2).writeSlice s newBs).liveBytes = st.liveBytes := by
  v4_origin_rw

/-! ## 4. Negative `#guard_msgs` Regression Test (Budget Exceeded Must Fail) -/

/-- error:
bound_solve: could not close goal
  s.liveBytes + 512 ≤ 256
-/
#guard_msgs in
example (s : AllocState) (hpk : s.peakLiveBytes ≤ 256) (hlb : s.liveBytes ≤ 256) :
    (AllocDelta.ofAlloc 512).Allows (.reclaiming 256) s := by
  origin_budget_solve

end ProofLib.Core.Testing.V4.AllocModelTests

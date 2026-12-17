/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import VerifiedLibraries.Mallocng.Proofs.V4.BudgetIface
import VerifiedLibraries.Mallocng.Proofs.V4.OomIface

/-!
# Canonical `Mallocng` V4 Adapter Regression Tests (`AllocAdapterTests`)

- **Layer / Role**: Untrusted regression tests inside `VerifiedLibraries.Mallocng` (`Role::Testing`,
  `0 TCB`).
- **Coverage**:
  1. `MallocngBudgetIface` projects directly into `Arm64AllocBackend` under `.reclaiming maxBytes`,
     `.monotonic maxBytes`, and smaller bounds `B ≤ maxBytes`, and instantiates an
     `Arm64AllocLeafProof` without mentioning `vaSlots`, `VaGranularity`, or `SlabPool`.
  2. `MallocngOomIface` (both zero-`SlabPool` `mkMallocngOomIface` over any `MallocngIface` and
     recycled `MallocngOomIface.ofBudgetIface`) instantiates `Arm64AllocLeafProof` cleanly.
-/

set_option autoImplicit false

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.ObjLink
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.Arm64.V4
open VerifiedLibraries.Mallocng

namespace VerifiedLibraries.Mallocng.Proofs.V4.AllocAdapterTests

/-- A single `Arm64AllocLeafProof` instantiates directly against `MallocngBudgetIface` in both
    `.reclaiming` and `.monotonic` modes with zero `vaSlots` or `SlabPool` leakage. -/
example {U : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {entry : BitVec 64} {sig : CallSig} {ccId : CallConvId}
    {extraCtx : SepProp} {userSpec : ShallowState U SepProp}
    {summary : AllocCallSummary U RegWidth}
    (leaf : Arm64AllocLeafProof onExit entry sig ccId extraCtx userSpec summary)
    (budget : MallocngBudgetIface onExit pl)
    (w : WorldState (U × AllocState)) (σ : List Slice) :
    ((extraCtx ∗ budget.Ctx) ⊢
      FnSpecAt onExit entry
        (V4CallSpec.toCallSpec sig
          (V4CallSpec.ofAllocCallSummaryAt ccId (.reclaiming budget.maxBytes) userSpec
            budget.toArm64AllocBackend_reclaiming summary w σ))) ∧
    ((extraCtx ∗ budget.Ctx) ⊢
      FnSpecAt onExit entry
        (V4CallSpec.toCallSpec sig
          (V4CallSpec.ofAllocCallSummaryAt ccId (.monotonic budget.maxBytes) userSpec
            budget.toArm64AllocBackend_monotonic summary w σ))) := by
  refine ⟨?_, ?_⟩
  · simpa using leaf.instReclaiming budget.maxBytes budget.toArm64AllocBackend_reclaiming w σ
  · simpa using leaf.instMonotonic budget.maxBytes budget.toArm64AllocBackend_monotonic w σ

/-- `mkMallocngOomIface` wraps any `MallocngIface` at default `64 GiB` / `3,500` ops (zero
    `SlabPool` / `vaSlots` in caller specs) and instantiates `Arm64AllocLeafProof`. -/
example {U : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {entry : BitVec 64} {sig : CallSig} {ccId : CallConvId}
    {extraCtx : SepProp} {userSpec : ShallowState U SepProp}
    {summary : AllocCallSummary U RegWidth}
    (leaf : Arm64AllocLeafProof onExit entry sig ccId extraCtx userSpec summary)
    (m : MallocngIface onExit pl)
    (w : WorldState (U × AllocState)) (σ : List Slice) :
    let oom := mkMallocngOomIface m
    (extraCtx ∗ oom.backend.Ctx) ⊢
      FnSpecAt onExit entry
        (V4CallSpec.toCallSpec sig
          (V4CallSpec.ofAllocCallSummaryAt ccId oom.allocModel userSpec
            oom.backend summary w σ)) :=
  leaf.proof _ (mkMallocngOomIface m).backend w σ

/-- `MallocngOomIface.ofBudgetIface` preserves unlimited recycled alloc/free cycles under
    whole-binary `oom := fun _ _ => True`. -/
example {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (budget : MallocngBudgetIface onExit pl) :
    (MallocngOomIface.ofBudgetIface budget).backend.maxTotalOps = none := by
  simp

/-- `mkMallocngOomIfaceMib64` wraps any decoupled-`maxSingleReq` `MallocngIface` with
    `maxSingleReq ≥ 512 MiB` (such as `mkMallocngIfaceAt .mib64`) at `64 GiB` / `25,000` ops /
    `512 MiB` single request and instantiates `Arm64AllocLeafProof`. -/
example {U : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {entry : BitVec 64} {sig : CallSig} {ccId : CallConvId}
    {extraCtx : SepProp} {userSpec : ShallowState U SepProp}
    {summary : AllocCallSummary U RegWidth}
    (leaf : Arm64AllocLeafProof onExit entry sig ccId extraCtx userSpec summary)
    (m : MallocngIface onExit pl (2 ^ 29))
    (w : WorldState (U × AllocState)) (σ : List Slice) :
    let oom := mkMallocngOomIfaceMib64 m
    oom.vaGranularity = .mib64 ∧
    oom.backend.maxReq = 2 ^ 29 ∧
    ((extraCtx ∗ oom.backend.Ctx) ⊢
      FnSpecAt onExit entry
        (V4CallSpec.toCallSpec sig
          (V4CallSpec.ofAllocCallSummaryAt ccId oom.allocModel userSpec
            oom.backend summary w σ))) :=
  ⟨mkMallocngOomIfaceMib64_vaGranularity m, mkMallocngOomIfaceMib64_maxReq m,
    leaf.proof _ (mkMallocngOomIfaceMib64 m).backend w σ⟩

end VerifiedLibraries.Mallocng.Proofs.V4.AllocAdapterTests

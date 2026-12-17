/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics

/-!
# AArch64 ProofLib V4 `Arm64AllocBridge` Regression Tests

- **Layer / Role**: AArch64 V4 regression tests (`prooflib-arm64`, `Role::Testing`, `0 TCB`).
- **Coverage**:
  1. `V4CallSpec.ofAllocCallSummaryAt` and automatic `SepNoTpidr` inference when
     `[∀ s, SepNoTpidr (b.Heap s)]`.
  2. `Arm64AllocLeafProof` instantiating ONE polymorphic leaf proof to `.oomAllowed`,
     `.monotonic B`, and `.reclaiming B` without re-proving the leaf.
  3. `Arm64AllocBackend.strengthen` projecting a `.reclaiming B` backend to `.monotonic B` and
     smaller bounds `B' ≤ B`.
  4. `origin_budget_solve` discharging AArch64 shallow world allocation budgets cleanly.
-/

set_option autoImplicit false

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4

namespace ProofLib.Arm64.Testing.V4.Arm64AllocBridgeTests

/-! ## 1. `SepNoTpidr` Inference on `V4CallSpec.ofAllocCallSummaryAt` -/

example {U : Type} {onExit : ProcessOutcome → Prop} (ccId : CallConvId) (am : AllocModel)
    (userSpec : ShallowState U SepProp) [∀ u, SepNoTpidr (userSpec.interpState u)]
    (b : Arm64AllocBackend onExit am) [∀ s, SepNoTpidr (b.Heap s)]
    (S : AllocCallSummary U RegWidth) (w : WorldState (U × AllocState))
    (σ : List Slice) (args rets : List Val) :
    SepNoTpidr ((V4CallSpec.ofAllocCallSummaryAt ccId am userSpec b S w σ).pre args) ∧
    SepNoTpidr ((V4CallSpec.ofAllocCallSummaryAt ccId am userSpec b S w σ).post args rets) :=
  ⟨inferInstance, inferInstance⟩

/-! ## 2. One Polymorphic Leaf Proof Instantiated to All Three `AllocModel`s -/

example {U : Type} {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {sig : CallSig} {ccId : CallConvId}
    {extraCtx : SepProp} {userSpec : ShallowState U SepProp}
    {summary : AllocCallSummary U RegWidth}
    (leaf : Arm64AllocLeafProof onExit entry sig ccId extraCtx userSpec summary)
    (bOom : Arm64AllocBackend onExit .oomAllowed)
    (bMono : Arm64AllocBackend onExit (.monotonic 4096))
    (bRec : Arm64AllocBackend onExit (.reclaiming 4096))
    (w : WorldState (U × AllocState)) (σ : List Slice) :
    ((extraCtx ∗ bOom.Ctx) ⊢
      FnSpecAt onExit entry
        (V4CallSpec.toCallSpec sig
          (V4CallSpec.ofAllocCallSummaryAt ccId .oomAllowed userSpec bOom summary w σ))) ∧
    ((extraCtx ∗ bMono.Ctx) ⊢
      FnSpecAt onExit entry
        (V4CallSpec.toCallSpec sig
          (V4CallSpec.ofAllocCallSummaryAt ccId (.monotonic 4096) userSpec bMono summary w σ))) ∧
    ((extraCtx ∗ bRec.Ctx) ⊢
      FnSpecAt onExit entry
        (V4CallSpec.toCallSpec sig
          (V4CallSpec.ofAllocCallSummaryAt ccId (.reclaiming 4096) userSpec bRec summary w σ))) :=
  ⟨leaf.instOomAllowed bOom w σ,
   leaf.instMonotonic 4096 bMono w σ,
   leaf.instReclaiming 4096 bRec w σ⟩

/-! ## 3. Strengthening a `.reclaiming B` Backend to `.monotonic B'` (`B' ≤ B`) -/

example {onExit : ProcessOutcome → Prop}
    (bRec : Arm64AllocBackend onExit (.reclaiming 4096))
    (hWf : ∀ s, bRec.Heap s ⊢ ⌜s.WellFormed⌝ ∗ bRec.Heap s) :
    Arm64AllocBackend onExit (.monotonic 2048) :=
  bRec.strengthen (by simp [AllocModel.Weaker]) hWf

/-! ## 4. `origin_budget_solve` Over AArch64 `WorldState (U × AllocState)` -/

example {U : Type} (w : WorldState (U × AllocState)) (o : Origin) (bs : Bytes)
    (hsync : OriginsAllocSync w.mem w.user.2)
    (hpk : w.user.2.peakLiveBytes ≤ 8192)
    (hlen : o.ext.len = 256)
    (hcap : w.mem.liveBytes + 256 ≤ 8192) :
    let w' : WorldState (U × AllocState) :=
      ⟨(w.mem.alloc o bs).1, (w.user.1, w.user.2.recordAlloc o.ext.len)⟩
    OriginsAllocSync w'.mem w'.user.2 ∧ w'.user.2.within (.reclaiming 8192) := by
  dsimp only []
  origin_budget_solve [hlen]

end ProofLib.Arm64.Testing.V4.Arm64AllocBridgeTests

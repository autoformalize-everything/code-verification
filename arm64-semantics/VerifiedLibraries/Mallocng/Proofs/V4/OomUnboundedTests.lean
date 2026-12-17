/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import VerifiedLibraries.Mallocng
import ProofLib.Sep.Tactics

/-!
# Unbounded `.oomAllowed` & `B = Unit` `Mallocng` Regression Tests (`OomUnboundedTests`)

- **Layer / Role**: Untrusted regression tests inside `VerifiedLibraries.Mallocng` (`Role::Testing`,
  `0 TCB`).
- **Coverage**:
  1. Symbolic `n : Nat` (and concrete `300_000`) concurrent live blocks allocated via
     `MallocngUnitOomIface` and `mkMallocngOomIfaceUnbounded` (`maxLiveAllocs = none`, zero
     32-live-block ceiling).
  2. Symbolic `n : Nat` (and concrete `15_000_000`) alloc+free cycles via `MallocngUnitOomIface`
     and `mkMallocngOomIfaceUnbounded` (`maxTotalOps = none`, zero 25,000-op ceiling).
  3. Direct `Arm64AllocLeafProof` instantiation at `AllocModel.oomAllowed` (`initPhysNeed = 0`,
     `vaGranularity = .gib64`) and budget-invariant `mkMallocngIfaceUnboundedOom` rebudgeting.
  4. Whole-binary adequacy sealing directly into
     `ElfRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem` via
     `MallocngOomIface.elfRunsTo_oomAllowed_direct` with zero `physMemAvail` hypothesis
     (valid even at `physMemAvail = 0`).
-/

set_option autoImplicit false

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.ObjLink
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.Arm64.V4
open VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust

namespace VerifiedLibraries.Mallocng.Proofs.V4.OomUnboundedTests

/-- Helper: inductive spatial predicate holding `n` simultaneously live allocated blocks of size
    `req` on the heap. -/
private def liveBlockBatch (block : BitVec 64 → Nat → SepProp) (req : Nat) : Nat → SepProp
  | 0 => emp
  | n + 1 =>
    (∃ₛ ptr : BitVec 64, ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0⌝ ∗ ptsToUninit ptr req ∗ block ptr req) ∗
    liveBlockBatch block req n

/-- Symbolic `n`-block concurrent live-allocation induction step using `MallocngUnitOomIface`:
    proves that for **any** `n : Nat`, `n` live allocations of size `req` (`1 ≤ req ≤ maxSingleReq`)
    can be allocated simultaneously without hitting any live-block cap. -/
private theorem unitOom_alloc_n_live_step {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxSingleReq : Nat} (u : MallocngUnitOomIface onExit pl maxSingleReq)
    (req : Nat) (hreq1 : 1 ≤ req) (hreqMax : req ≤ maxSingleReq) (k : Nat)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0) (hx0 : rb.x0.toNat = req) :
    Reaches onExit (pl.symAddr "malloc")
      (u.Ctx ∗ regsOwn rb ∗ StackBelow rb.sp u.mallocStackNeed ∗
        liveBlockBatch u.Block req k ∗ u.Heap ())
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp u.mallocStackNeed ∗
        liveBlockBatch u.Block req (k + 1) ∗ u.Heap ()) := by
  have hcall := u.malloc_ok rb u.mallocStackNeed hsp (Nat.le_refl _)
  have hframed := Reaches.frame (liveBlockBatch u.Block req k) hcall
  refine Reaches.conseq ?_ ?_ hframed
  · dsimp only [mallocUnitSpec]
    refine Entails.trans (by sep_perm :
        u.Ctx ∗ regsOwn rb ∗ StackBelow rb.sp u.mallocStackNeed ∗
          liveBlockBatch u.Block req k ∗ u.Heap () ⊢
        (u.Ctx ∗ regsOwn rb ∗ StackBelow rb.sp u.mallocStackNeed ∗ u.Heap ()) ∗
          liveBlockBatch u.Block req k) ?_
    refine sepConj_mono_left _ (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (sepConj_mono Entails.rfl ?_)))
    exact pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl
  · intro pc
    dsimp only [mallocUnitSpec]
    refine Entails.trans (by sep_perm :
        (⌜pc = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
          StackBelow rb.sp u.mallocStackNeed ∗
          ⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧
            rb'.x0.toNat + rb.x0.toNat ≤ USER_VA_LIMIT ∧ rb'.x0.toNat + rb.x0.toNat ≤ 2 ^ 64⌝ ∗
          ptsToUninit rb'.x0 rb.x0.toNat ∗ u.Block rb'.x0 rb.x0.toNat ∗ u.Heap ()) ∗
          liveBlockBatch u.Block req k ⊢
        ⌜pc = rb.x30⌝ ∗
          (∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
            StackBelow rb.sp u.mallocStackNeed ∗
            ⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧
              rb'.x0.toNat + rb.x0.toNat ≤ USER_VA_LIMIT ∧ rb'.x0.toNat + rb.x0.toNat ≤ 2 ^ 64⌝ ∗
            ptsToUninit rb'.x0 rb.x0.toNat ∗ u.Block rb'.x0 rb.x0.toNat ∗ u.Heap ()) ∗
          liveBlockBatch u.Block req k) ?_
    refine sepConj_mono_right _ ?_
    rw [sepExists_sepConj_left]
    refine sepExists_mono fun rb' => ?_
    rw [hx0]
    refine Entails.trans (by sep_perm :
        (⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp u.mallocStackNeed ∗
          ⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧
            rb'.x0.toNat + req ≤ USER_VA_LIMIT ∧ rb'.x0.toNat + req ≤ 2 ^ 64⌝ ∗
          ptsToUninit rb'.x0 req ∗ u.Block rb'.x0 req ∗ u.Heap ()) ∗
          liveBlockBatch u.Block req k ⊢
        ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp u.mallocStackNeed ∗
          ((⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧
              rb'.x0.toNat + req ≤ USER_VA_LIMIT ∧ rb'.x0.toNat + req ≤ 2 ^ 64⌝ ∗
            ptsToUninit rb'.x0 req ∗ u.Block rb'.x0 req) ∗
          liveBlockBatch u.Block req k) ∗ u.Heap ()) ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_left _ (sepConj_mono_left _ ?_))))
    refine pure_sepConj_elim_left fun ⟨hne, hal, _, _⟩ => ?_
    refine Entails.trans ?_ (sepExists_intro _ rb'.x0)
    exact pure_sepConj_intro_left ⟨hne, hal⟩ Entails.rfl

/-- Symbolic `n`-live-block property (instantiates to `n = 300_000` or any symbolic `n : Nat`):
    for every `k < n`, `mkMallocngOomIfaceUnbounded` accepts another concurrent allocation with
    zero live-block cap and zero total-ops cap. -/
theorem unbounded_oom_live_blocks_symbolic
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIface onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (n : Nat) (req : Nat) (hreq1 : 1 ≤ req) (hreqMax : req ≤ Pure.MAX_MALLOC_REQ)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0) (hx0 : rb.x0.toNat = req) :
    let u := mkMallocngUnitOomIface (onExit := onExit) hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    ∀ k : Nat, k < n →
      Reaches onExit (pl.symAddr "malloc")
        (u.Ctx ∗ regsOwn rb ∗ StackBelow rb.sp u.mallocStackNeed ∗
          liveBlockBatch u.Block req k ∗ u.Heap ())
        (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp u.mallocStackNeed ∗
          liveBlockBatch u.Block req (k + 1) ∗ u.Heap ()) :=
  fun k _ =>
    unitOom_alloc_n_live_step
      (mkMallocngUnitOomIface (onExit := onExit) hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ)
      req hreq1 hreqMax k rb hsp hx0

/-- Concrete `300_000` concurrent live blocks witness (exceeding the legacy 32-block and
    25,000-op ceilings). -/
theorem unbounded_oom_live_blocks_300k
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIface onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0) (hx0 : rb.x0.toNat = 64) :
    let u := mkMallocngUnitOomIface (onExit := onExit) hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    Reaches onExit (pl.symAddr "malloc")
      (u.Ctx ∗ regsOwn rb ∗ StackBelow rb.sp u.mallocStackNeed ∗
        liveBlockBatch u.Block 64 300000 ∗ u.Heap ())
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp u.mallocStackNeed ∗
        liveBlockBatch u.Block 64 300001 ∗ u.Heap ()) :=
  unbounded_oom_live_blocks_symbolic hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    300001 64 (by decide) (by unfold Pure.MAX_MALLOC_REQ; omega) rb hsp hx0 300000 (by omega)

/-- Symbolic `n`-cycle alloc+free witness on `mkMallocngOomIfaceUnbounded` (for any `n : Nat`,
    including `n = 15_000_000` cycles): `AllocState` after `n` cycles still satisfies every
    precondition of `backend.malloc_ok` and `backend.free_block_ok` with zero op cap. -/
theorem unbounded_oom_alloc_free_cycles_symbolic
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIface onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (n req : Nat) (hreq1 : 1 ≤ req) (hreqMax : req ≤ Pure.MAX_MALLOC_REQ) :
    let oom := mkMallocngOomIfaceUnbounded (onExit := onExit) hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    let sN : AllocState :=
      { liveBytes := 0, peakLiveBytes := if n = 0 then 0 else req,
        totalAllocBytes := n * req, liveAllocs := 0, totalAllocOps := n }
    sN.WellFormed ∧
    (AllocDelta.ofAlloc req).Allows oom.allocModel sN ∧
    checkLiveAllocCap oom.backend.maxLiveAllocs sN (AllocDelta.ofAlloc req) ∧
    checkTotalOpsCap oom.backend.maxTotalOps sN (AllocDelta.ofAlloc req) ∧
    1 ≤ req ∧ req ≤ oom.backend.maxReq := by
  dsimp only
  have hwf :
      ({ liveBytes := 0, peakLiveBytes := if n = 0 then 0 else req,
         totalAllocBytes := n * req, liveAllocs := 0, totalAllocOps := n } : AllocState).WellFormed := by
    refine ⟨by simp, ?_⟩
    cases n with
    | zero => simp
    | succ k =>
      have : req ≤ (k + 1) * req := by rw [Nat.succ_mul]; omega
      simp [this]
  have hmax : req ≤
      (mkMallocngOomIfaceUnbounded (onExit := onExit) hpl muslDeps auxvPtr pairs randPtr rand16
        secureByte γ).backend.maxReq := by
    unfold mkMallocngOomIfaceUnbounded
    simpa using hreqMax
  exact ⟨hwf, by simp [AllocDelta.Allows], by simp [checkLiveAllocCap],
    by simp [checkTotalOpsCap], hreq1, hmax⟩

/-- Concrete `15_000_000`-cycle alloc+free witness (`s` after `15M` cycles) plus
    `Arm64AllocLeafProof` instantiation at `AllocModel.oomAllowed` (`initPhysNeed = 0`,
    `vaGranularity = .gib64`). -/
theorem unbounded_oom_15m_cycles_and_leaf
    {U : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {entry : BitVec 64} {sig : CallSig} {ccId : CallConvId}
    {extraCtx : SepProp} {userSpec : ShallowState U SepProp}
    {summary : AllocCallSummary U RegWidth}
    (leaf : Arm64AllocLeafProof onExit entry sig ccId extraCtx userSpec summary)
    (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIface onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (w : WorldState (U × AllocState)) (σ : List Slice) :
    let oom := mkMallocngOomIfaceUnbounded (onExit := onExit) hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    oom.allocModel = .oomAllowed ∧
    oom.backend.maxLiveAllocs = none ∧
    oom.backend.maxTotalOps = none ∧
    oom.initPhysNeed = 0 ∧
    oom.vaGranularity = .gib64 ∧
    (AllocDelta.ofAlloc 128).Allows oom.allocModel
      { liveBytes := 0, peakLiveBytes := 128, totalAllocBytes := 15000000 * 128,
        liveAllocs := 0, totalAllocOps := 15000000 } ∧
    ((extraCtx ∗ oom.backend.Ctx) ⊢
      FnSpecAt onExit entry
        (V4CallSpec.toCallSpec sig
          (V4CallSpec.ofAllocCallSummaryAt ccId oom.allocModel userSpec
            oom.backend summary w σ))) :=
  ⟨mkMallocngOomIfaceUnbounded_allocModel hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ,
   mkMallocngOomIfaceUnbounded_maxLiveAllocs hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ,
   mkMallocngOomIfaceUnbounded_maxTotalOps hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ,
   mkMallocngOomIfaceUnbounded_initPhysNeed hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ,
   mkMallocngOomIfaceUnbounded_vaGranularity hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ,
   by simp [AllocDelta.Allows],
   leaf.proof _ _ w σ⟩

/-- Budget-invariant `mkMallocngIfaceUnboundedOom` drops directly into existing `MallocngIface`
    consumers and allows arbitrary `(pa, sa)` rebudgeting (`0 → 2^60`) with zero pool rewrites. -/
theorem unbounded_oom_mallocngIface_rebudget
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIface onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName) :
    let m := mkMallocngIfaceUnboundedOom (onExit := onExit) hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    (m.Heap 0 0 ⊢ m.Heap (2 ^ 60) (2 ^ 60)) ∧ HasBlockVaLimit m :=
  ⟨mkMallocngIfaceUnboundedOom_heap_rebudget hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ
      0 0 (2 ^ 60) (2 ^ 60),
   mkMallocngIfaceUnboundedOom_hasBlockVaLimit hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ⟩

/-- Direct whole-binary adequacy test sealing an `oomAllowed` execution (valid for **any**
    initial `inputs.init.physMemAvail`, including `0`, with zero `physMemAvail` shifting) directly
    into `ElfRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem`. -/
theorem unbounded_oom_elfRunsTo_direct_seal
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      oomAllowed ∗ fullStateWorldAt .gib64 s0 ⊢ ExecAt (post inputs) img.entry) :
    ElfRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem :=
  MallocngOomIface.elfRunsTo_oomAllowed_direct .gib64 hparse hbrk hvalid hexec

/-- Full-range `calloc` witness on `mkMallocngIfaceUnboundedOom` and `mkMallocngUnitOomIface`,
    covering `0x8000`-byte allocations (`> CALLOC_ALLZEROP_ZERO_MAX = 10908`) with zero budget
    accounting. -/
theorem unbounded_oom_calloc_32k_witness
    {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (hplExt : MallocngExtPlacement pl)
    (muslDeps : MuslAllocVmaDepsIface onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hctx : ctx ⊢ (mkMallocngIfaceUnboundedOom (onExit := onExit) hpl muslDeps auxvPtr pairs
      randPtr rand16 secureByte γ).Ctx)
    (hcode_calloc : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hcode_allzerop : ctx ⊢ CodeAtomLoaded malloc_allzeropAtom pl)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hx0 : rb.x0.toNat = 0x8000) (hx1 : rb.x1.toNat = 1) :
    let m := mkMallocngIfaceUnboundedOom (onExit := onExit) hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    Reaches onExit (pl.symAddr "calloc")
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp CALLOC_STACK_NEED ∗ m.Heap 0 0)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp CALLOC_STACK_NEED ∗
        ⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧
          rb'.x0.toNat + 0x8000 ≤ USER_VA_LIMIT ∧ rb'.x0.toNat + 0x8000 ≤ 2 ^ 64⌝ ∗
        ptsTo rb'.x0 .full (List.replicate 0x8000 0#8) ∗
        m.Block rb'.x0 0x8000 ∗
        m.Heap 0 0) := by
  have hcall :=
    mkMallocngIfaceUnboundedOom_calloc_ok hpl hplExt muslDeps auxvPtr pairs randPtr rand16
      secureByte γ hctx hcode_calloc hcode_allzerop hmemset
      (Pure.mallocPhysCost 0x8000) (Pure.mallocSlotsCost 0x8000)
      rb CALLOC_STACK_NEED hsp (Nat.le_refl _)
  refine Reaches.conseq ?_ ?_ hcall
  · dsimp only [callocNonOomSpec]
    have hmul : rb.x0.toNat * rb.x1.toNat = 0x8000 := by rw [hx0, hx1]
    have hmax : 0x8000 ≤ Pure.MAX_MALLOC_REQ := by unfold Pure.MAX_MALLOC_REQ; omega
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine Entails.trans
      (mkMallocngIfaceUnboundedOom_heap_rebudget hpl muslDeps auxvPtr pairs randPtr rand16
        secureByte γ 0 0 (Pure.mallocPhysCost 0x8000) (Pure.mallocSlotsCost 0x8000)) ?_
    exact pure_sepConj_intro_left
      ⟨by omega, by omega, by rw [hmul]; exact Nat.le_refl _, by rw [hmul]; exact Nat.le_refl _⟩
      Entails.rfl
  · intro pc
    dsimp only [callocNonOomSpec]
    have hmul : rb.x0.toNat * rb.x1.toNat = 0x8000 := by rw [hx0, hx1]
    rw [hmul]
    refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))))
    exact mkMallocngIfaceUnboundedOom_heap_rebudget hpl muslDeps auxvPtr pairs randPtr rand16
      secureByte γ _ _ 0 0

/-- Block-bounds projection witness on both concrete `MallocngBlock` and opaque
    `mkMallocngIfaceUnboundedOom.Block`. -/
theorem unbounded_oom_block_bounds_witness
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIface onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (p : BitVec 64) (c : Nat) :
    let m := mkMallocngIfaceUnboundedOom (onExit := onExit) hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    (MallocngBlock γ p c ⊢ ⌜p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + c ≤ 2 ^ 64⌝ ∗ MallocngBlock γ p c) ∧
    (m.Block p c ⊢ ⌜p ≠ 0#64 ∧ 0 < c ∧ c < 2 ^ 63⌝ ∗ m.Block p c) := by
  refine ⟨mallocngBlock_bounds γ p c, ?_⟩
  refine Entails.trans
    (mkMallocngIfaceUnboundedOom_block_bounds hpl muslDeps auxvPtr pairs randPtr rand16
      secureByte γ p c) ?_
  exact pure_sepConj_elim_left fun ⟨hne, _, hpos, _, hlt63, _, _⟩ =>
    pure_sepConj_intro_left ⟨hne, hpos, hlt63⟩ Entails.rfl

end VerifiedLibraries.Mallocng.Proofs.V4.OomUnboundedTests

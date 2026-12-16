/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Arm64AllocBridge
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.Mallocng.Proofs.V4.BudgetIface
public import VerifiedLibraries.Mallocng.Proofs.V4.UnitOomIface
import ProofLib.Sep.Tactics

/-!
# Canonical OOM-Tolerant `mallocng` V4 Adapter (`VerifiedLibraries.Mallocng.Proofs.V4.OomIface`)

- **Layer / Role**: Reusable verified `mallocng` adapter for `.oomAllowed` whole-binary
  `ElfRunsTo ... (oom := fun _ _ => True)` proofs (`Role::Proof`, `0 TCB`).
- **Purpose**: Eliminates `SlabPool`, `vaSlots`, `VaGranularity`, and `Spec/Top.lean` `MemOk`
  plumbing from application proofs via:
  1. **True unbounded `.oomAllowed` mode** (`MallocngUnitOomIface`, `mkMallocngOomIfaceUnboundedOf`,
     `mkMallocngIfaceUnboundedOomOf`, `MallocngOomIface.elfRunsTo_oomAllowed_direct`): backed
     directly by `AtomSep.oomAllowed` inside `Reaches` / `ExecAt` (`allocModel := .oomAllowed`,
     `maxLiveAllocs := none`, `maxTotalOps := none`, `initPhysNeed := 0`, `vaGranularity := .gib64`),
     allowing unlimited concurrent live blocks and unlimited alloc/realloc/free cycles with zero
     `physMemAvail` shifting.
  2. **Legacy bounded-cap compatibility wrappers**:
     - `mkMallocngOomIface` / `mkMallocngOomIfaceMib64` over any `MallocngIface`, and
     - `MallocngOomIface.ofBudgetIface` over `MallocngBudgetIface`, paired with
       `MallocngOomIface.elfRunsTo_oomAllowed`.
-/

set_option autoImplicit false

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.ObjLink
open ProofLib.V4.Shallow ProofLib.Arm64.V4

namespace VerifiedLibraries.Mallocng

public section

/-! ## 1. Pure Linear Envelope Lemmas for `MallocngIface` -/

/-- Worst-case per-call fixed physical overhead (`1,081,344` B ≈ `1.03 MiB`) above `req` for
    `Pure.mallocPhysCost req` across both slotted and `mmap` regimes. -/
@[expose] def OOM_IFACE_PER_OP_PHYS : Nat := 1081344

/-- Worst-case per-call `vaSlots` overhead (`36` slots) across `malloc` (`≤ 32`) and `realloc` (`≤ 36`). -/
@[expose] def OOM_IFACE_PER_OP_SLOTS : Nat := 36

/-- Default high-headroom `.gib2` envelope (`64 GiB` bytes, `3,500` ops; needs `100 GiB` phys,
    discharged for free at `ElfRunsTo ... (oom := True)`, and `126,000` `.gib2` VA slots; pairs
    directly with `mkMallocngIfaceAt .gib2` where aggregate `physInit ≤ 120 GiB` is decoupled from
    `maxSingleReq = 1 GiB`). -/
@[expose] def OOM_IFACE_DEFAULT_MAX_BYTES : Nat := 64 * 2 ^ 30
@[expose] def OOM_IFACE_DEFAULT_MAX_OPS : Nat := 3500
@[expose] def OOM_IFACE_DEFAULT_PHYS_INIT : Nat := 100 * 2 ^ 30
@[expose] def OOM_IFACE_DEFAULT_SLOTS_INIT : Nat := 126000

/-- High-capacity `.mib64` envelope (`64 GiB` bytes, `25,000` ops, up to `512 MiB` single request;
    needs `100 GiB` phys and `900,000` usable `.mib64` VA slots alongside the `3,259,200` large-VMA
    reserve inside `mkMallocngIfaceAt .mib64`). -/
@[expose] def OOM_IFACE_MIB64_MAX_BYTES : Nat := 64 * 2 ^ 30
@[expose] def OOM_IFACE_MIB64_MAX_OPS : Nat := 25000
@[expose] def OOM_IFACE_MIB64_PHYS_INIT : Nat := 100 * 2 ^ 30
@[expose] def OOM_IFACE_MIB64_SLOTS_INIT : Nat := 900000
@[expose] def OOM_IFACE_MIB64_MAX_REQ : Nat := 2 ^ 29

theorem mallocPhysCost_le_linear (req : Nat) :
    Pure.mallocPhysCost req ≤ req + OOM_IFACE_PER_OP_PHYS := by
  unfold Pure.mallocPhysCost OOM_IFACE_PER_OP_PHYS
  split
  · simp only [Nat.min_def]; split <;> omega
  · unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega

theorem mallocSlotsCost_le_per_op (req : Nat) :
    Pure.mallocSlotsCost req ≤ OOM_IFACE_PER_OP_SLOTS := by
  unfold Pure.mallocSlotsCost OOM_IFACE_PER_OP_SLOTS
  split <;> omega

theorem reallocPhysCost_le_linear (newReq : Nat) :
    Pure.reallocPhysCost newReq ≤ newReq + OOM_IFACE_PER_OP_PHYS :=
  mallocPhysCost_le_linear newReq

theorem reallocSlotsCost_le_per_op (newReq : Nat) :
    Pure.reallocSlotsCost newReq ≤ OOM_IFACE_PER_OP_SLOTS := by
  unfold Pure.reallocSlotsCost OOM_IFACE_PER_OP_SLOTS
  have h := mallocSlotsCost_le_per_op newReq
  unfold Pure.mallocSlotsCost at h ⊢
  split <;> omega

theorem oomIface_default_envelope_ok :
    OOM_IFACE_DEFAULT_MAX_BYTES + OOM_IFACE_PER_OP_PHYS * OOM_IFACE_DEFAULT_MAX_OPS ≤
      OOM_IFACE_DEFAULT_PHYS_INIT ∧
    OOM_IFACE_PER_OP_SLOTS * OOM_IFACE_DEFAULT_MAX_OPS ≤ OOM_IFACE_DEFAULT_SLOTS_INIT ∧
    OOM_IFACE_DEFAULT_PHYS_INIT ≤ Pure.MAX_HEAP_PHYS_INIT := by
  unfold OOM_IFACE_DEFAULT_MAX_BYTES OOM_IFACE_DEFAULT_MAX_OPS OOM_IFACE_DEFAULT_PHYS_INIT
    OOM_IFACE_DEFAULT_SLOTS_INIT OOM_IFACE_PER_OP_PHYS OOM_IFACE_PER_OP_SLOTS
    Pure.MAX_HEAP_PHYS_INIT
  omega

theorem oomIface_mib64_envelope_ok :
    OOM_IFACE_MIB64_MAX_BYTES + OOM_IFACE_PER_OP_PHYS * OOM_IFACE_MIB64_MAX_OPS ≤
      OOM_IFACE_MIB64_PHYS_INIT ∧
    OOM_IFACE_PER_OP_SLOTS * OOM_IFACE_MIB64_MAX_OPS ≤ OOM_IFACE_MIB64_SLOTS_INIT ∧
    OOM_IFACE_MIB64_PHYS_INIT ≤ Pure.MAX_HEAP_PHYS_INIT := by
  unfold OOM_IFACE_MIB64_MAX_BYTES OOM_IFACE_MIB64_MAX_OPS OOM_IFACE_MIB64_PHYS_INIT
    OOM_IFACE_MIB64_SLOTS_INIT OOM_IFACE_PER_OP_PHYS OOM_IFACE_PER_OP_SLOTS
    Pure.MAX_HEAP_PHYS_INIT
  omega

/-! ## 2. Canonical `MallocngOomIface` Structure -/

/-- Canonical OOM-tolerant `mallocng` adapter hiding `SlabPool`, `vaSlots`, `VaGranularity`,
    and `physMemAvail` behind a pure `AllocState`-indexed `Heap` and `Arm64AllocBackend`. -/
structure MallocngOomIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  /-- Backing allocation model (`monotonic maxBytes` for zero-`SlabPool` mode, or
      `reclaiming maxBytes` for recycled `ofBudgetIface` mode). -/
  allocModel : AllocModel
  /-- Underlying `Arm64AllocBackend` with zero `vaSlots`/`SlabPool` leakage. -/
  backend : Arm64AllocBackend onExit allocModel
  /-- `backend.Heap s` carries `s.WellFormed`. -/
  heap_wellFormed : ∀ s : AllocState, backend.Heap s ⊢ ⌜s.WellFormed⌝ ∗ backend.Heap s
  /-- Minimum internal `physMemAvail` required by `init` (discharged unconditionally by
      `elfRunsTo_oomAllowed` via `oom := fun _ _ => True`). -/
  initPhysNeed : Nat
  /-- VA granularity used by `fullStateWorldAt` during whole-binary adequacy. -/
  vaGranularity : VaGranularity := .gib2

/-! ## 3. Zero-`SlabPool` Constructor Over Any `MallocngIface` -/

/-- Internal heap representation hiding `(physAvail, slotsAvail)` inside `MallocngIface.Heap`. -/
private def oomHeapRep {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {maxSingleReq : Nat}
    (m : MallocngIface onExit pl maxSingleReq) (physInit slotsInit : Nat) (s : AllocState) : SepProp :=
  ∃ₛ (physAvail slotsAvail : Nat),
    ⌜s.WellFormed ∧
      physInit ≤ physAvail + s.totalAllocBytes + OOM_IFACE_PER_OP_PHYS * s.totalAllocOps ∧
      slotsInit ≤ slotsAvail + OOM_IFACE_PER_OP_SLOTS * s.totalAllocOps⌝ ∗
    m.Heap physAvail slotsAvail

/-- Construct a zero-`SlabPool`, zero-`vaSlots` `MallocngOomIface` from any
    `MallocngIface onExit pl maxSingleReq` (e.g., `mkMallocngIfaceAt .gib2` with
    `OOM_IFACE_DEFAULT_PHYS_INIT = 100 GiB`, `OOM_IFACE_DEFAULT_MAX_BYTES = 64 GiB`,
    `OOM_IFACE_DEFAULT_MAX_OPS = 3,500`, or `mkMallocngIfaceAt .mib64` via
    `mkMallocngOomIfaceMib64`). -/
def mkMallocngOomIface {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {maxSingleReq : Nat}
    (m : MallocngIface onExit pl maxSingleReq)
    (physInit : Nat := OOM_IFACE_DEFAULT_PHYS_INIT)
    (slotsInit : Nat := OOM_IFACE_DEFAULT_SLOTS_INIT)
    (maxBytes : Nat := OOM_IFACE_DEFAULT_MAX_BYTES)
    (maxOps : Nat := OOM_IFACE_DEFAULT_MAX_OPS)
    (maxReq : Nat := maxSingleReq)
    (hMaxReq : maxReq ≤ maxSingleReq := by exact Nat.le_refl _)
    (hPhysEnv : maxBytes + OOM_IFACE_PER_OP_PHYS * maxOps ≤ physInit := by
      unfold OOM_IFACE_DEFAULT_MAX_BYTES OOM_IFACE_DEFAULT_MAX_OPS OOM_IFACE_DEFAULT_PHYS_INIT
        OOM_IFACE_PER_OP_PHYS; omega)
    (hSlotsEnv : OOM_IFACE_PER_OP_SLOTS * maxOps ≤ slotsInit := by
      unfold OOM_IFACE_DEFAULT_MAX_OPS OOM_IFACE_DEFAULT_SLOTS_INIT OOM_IFACE_PER_OP_SLOTS; omega)
    (vg : VaGranularity := .gib2) :
    MallocngOomIface onExit pl :=
  let heap := oomHeapRep m physInit slotsInit
  { allocModel := .monotonic maxBytes
    initPhysNeed := physInit
    vaGranularity := vg
    heap_wellFormed := fun s => by
      dsimp only [heap, oomHeapRep]
      refine sepExists_elim fun pa => sepExists_elim fun sa => ?_
      refine pure_sepConj_elim_left fun ⟨hwf, hp, hs⟩ => ?_
      refine pure_sepConj_intro_left hwf ?_
      refine Entails.trans ?_ (sepExists_intro _ pa)
      refine Entails.trans ?_ (sepExists_intro _ sa)
      exact pure_sepConj_intro_left ⟨hwf, hp, hs⟩ Entails.rfl
    backend :=
      { Ctx := m.Ctx
        ctx_pers := m.isPers
        Heap := heap
        Block := m.Block
        maxReq := maxReq
        maxLiveAllocs := none
        maxTotalOps := some maxOps
        mallocAddr := pl.symAddr "malloc"
        freeAddr := pl.symAddr "free"
        reallocAddr := pl.symAddr "realloc"
        mallocStackNeed := m.mallocStackNeed
        freeStackNeed := m.freeStackNeed
        reallocStackNeed := m.reallocStackNeed
        malloc_ok := fun s => by
          have hAbi : AbiCallOk onExit (pl.symAddr "malloc") m.Ctx
              (arm64AllocMallocCallSpec (.monotonic maxBytes) maxReq none (some maxOps)
                heap m.Block s m.mallocStackNeed).toAbiSpec := by
            apply AbiCallOk.of_exact_stack
            intro rb hsp
            change Reaches onExit (pl.symAddr "malloc")
              (m.Ctx ∗ regsOwn rb ∗ StackBelow rb.sp m.mallocStackNeed ∗
                (⌜1 ≤ rb.x0.toNat ∧ rb.x0.toNat ≤ maxReq ∧
                  s.totalAllocBytes + rb.x0.toNat ≤ maxBytes ∧ True ∧
                  s.totalAllocOps + 1 ≤ maxOps⌝ ∗
                 oomHeapRep m physInit slotsInit s))
              (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
                regsOwn rb' ∗ StackBelow rb.sp m.mallocStackNeed ∗
                (⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧
                  rb'.x0.toNat + rb.x0.toNat ≤ USER_VA_LIMIT ∧ rb'.x0.toNat + rb.x0.toNat ≤ 2 ^ 64⌝ ∗
                 ptsToUninit rb'.x0 rb.x0.toNat ∗
                 m.Block rb'.x0 rb.x0.toNat ∗
                 oomHeapRep m physInit slotsInit (s.recordAlloc rb.x0.toNat)))
            refine Reaches.assert_pure
              (φ := 1 ≤ rb.x0.toNat ∧ rb.x0.toNat ≤ maxReq ∧
                s.totalAllocBytes + rb.x0.toNat ≤ maxBytes ∧ True ∧
                s.totalAllocOps + 1 ≤ maxOps)
              (by sep_frame) fun ⟨h1, hmr, htot, _, hops⟩ => ?_
            dsimp only [oomHeapRep]
            conv => lhs; simp only [sepExists_sepConj_right]
            refine Reaches.exists_left fun pa => Reaches.exists_left fun sa => ?_
            refine Reaches.assert_pure
              (φ := s.WellFormed ∧
                physInit ≤ pa + s.totalAllocBytes + OOM_IFACE_PER_OP_PHYS * s.totalAllocOps ∧
                slotsInit ≤ sa + OOM_IFACE_PER_OP_SLOTS * s.totalAllocOps)
              (by sep_frame) fun ⟨hwf, hpa, hsa⟩ => ?_
            have hpc := mallocPhysCost_le_linear rb.x0.toNat
            have hsc := mallocSlotsCost_le_per_op rb.x0.toNat
            have hdistP : OOM_IFACE_PER_OP_PHYS * (s.totalAllocOps + 1) =
                OOM_IFACE_PER_OP_PHYS * s.totalAllocOps + OOM_IFACE_PER_OP_PHYS :=
              Nat.mul_succ _ _
            have hdistS : OOM_IFACE_PER_OP_SLOTS * (s.totalAllocOps + 1) =
                OOM_IFACE_PER_OP_SLOTS * s.totalAllocOps + OOM_IFACE_PER_OP_SLOTS :=
              Nat.mul_succ _ _
            have hpa_need : Pure.mallocPhysCost rb.x0.toNat ≤ pa := by
              have := Nat.mul_le_mul_left OOM_IFACE_PER_OP_PHYS hops; omega
            have hsa_need : Pure.mallocSlotsCost rb.x0.toNat ≤ sa := by
              have := Nat.mul_le_mul_left OOM_IFACE_PER_OP_SLOTS hops; omega
            have hcall := m.malloc_ok pa sa rb m.mallocStackNeed hsp (Nat.le_refl _)
            refine Reaches.conseq ?_ ?_ hcall
            · dsimp only [mallocNonOomSpec]
              refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
              exact pure_sepConj_intro_left ⟨h1, Nat.le_trans hmr hMaxReq, hpa_need, hsa_need⟩
                (by sep_frame)
            · intro pc
              dsimp only [mallocNonOomSpec]
              refine sepConj_mono Entails.rfl (sepExists_mono fun rb' =>
                sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_)))
              refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
              refine Entails.trans ?_ (sepExists_intro _ (pa - Pure.mallocPhysCost rb.x0.toNat))
              refine Entails.trans ?_ (sepExists_intro _ (sa - Pure.mallocSlotsCost rb.x0.toNat))
              exact pure_sepConj_intro_left
                ⟨AllocState.wellFormed_recordAlloc hwf _,
                  by dsimp [AllocState.recordAlloc]; omega,
                  by dsimp [AllocState.recordAlloc]; omega⟩
                Entails.rfl
          exact fnSpecAt_of_abiCallOk hAbi
        free_block_ok := fun ptr req s => by
          have hAbi : AbiCallOk onExit (pl.symAddr "free") m.Ctx
              (arm64AllocFreeBlockCallSpec heap m.Block ptr req s m.freeStackNeed).toAbiSpec := by
            apply AbiCallOk.of_exact_stack
            intro rb hsp
            change Reaches onExit (pl.symAddr "free")
              (m.Ctx ∗ regsOwn rb ∗ StackBelow rb.sp m.freeStackNeed ∗
                (⌜rb.x0 = ptr ∧ ptr ≠ 0#64 ∧ req ≤ s.liveBytes ∧ 1 ≤ s.liveAllocs⌝ ∗
                 ptsToUninit ptr req ∗ m.Block ptr req ∗
                 oomHeapRep m physInit slotsInit s))
              (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
                regsOwn rb' ∗ StackBelow rb.sp m.freeStackNeed ∗
                oomHeapRep m physInit slotsInit (s.recordFree req))
            refine Reaches.assert_pure
              (φ := rb.x0 = ptr ∧ ptr ≠ 0#64 ∧ req ≤ s.liveBytes ∧ 1 ≤ s.liveAllocs)
              (by sep_frame) fun ⟨hp, hne, _, _⟩ => ?_
            dsimp only [oomHeapRep]
            conv => lhs; simp only [sepExists_sepConj_right]
            refine Reaches.exists_left fun pa => Reaches.exists_left fun sa => ?_
            refine Reaches.assert_pure
              (φ := s.WellFormed ∧
                physInit ≤ pa + s.totalAllocBytes + OOM_IFACE_PER_OP_PHYS * s.totalAllocOps ∧
                slotsInit ≤ sa + OOM_IFACE_PER_OP_SLOTS * s.totalAllocOps)
              (by sep_frame) fun ⟨hwf, hpa, hsa⟩ => ?_
            have hcall := m.free_block_ok_in_ctx Entails.rfl ptr req pa sa rb m.freeStackNeed hsp (Nat.le_refl _)
            refine Reaches.conseq ?_ ?_ hcall
            · dsimp only [freeBlockBudgetSpec]
              refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
              exact pure_sepConj_intro_left ⟨hp, hne⟩ (by sep_frame)
            · intro pc
              dsimp only [freeBlockBudgetSpec]
              refine sepConj_mono Entails.rfl (sepExists_mono fun rb' =>
                sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_)))
              refine Entails.trans ?_ (sepExists_intro _ (pa + Pure.freePhysRefund req))
              refine Entails.trans ?_ (sepExists_intro _ sa)
              exact pure_sepConj_intro_left
                ⟨AllocState.wellFormed_recordFree hwf _,
                  by dsimp [AllocState.recordFree]; omega,
                  by dsimp [AllocState.recordFree]; omega⟩
                Entails.rfl
          exact fnSpecAt_of_abiCallOk hAbi
        free_null_ok := fun s => by
          have hAbi : AbiCallOk onExit (pl.symAddr "free") m.Ctx
              (arm64AllocFreeNullCallSpec heap s m.freeStackNeed).toAbiSpec := by
            apply AbiCallOk.of_exact_stack
            intro rb hsp
            change Reaches onExit (pl.symAddr "free")
              (m.Ctx ∗ regsOwn rb ∗ StackBelow rb.sp m.freeStackNeed ∗
                (⌜rb.x0 = 0#64⌝ ∗ oomHeapRep m physInit slotsInit s))
              (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
                regsOwn rb' ∗ StackBelow rb.sp m.freeStackNeed ∗
                oomHeapRep m physInit slotsInit s)
            refine Reaches.assert_pure (φ := rb.x0 = 0#64) (by sep_frame) fun hnull => ?_
            dsimp only [oomHeapRep]
            conv => lhs; simp only [sepExists_sepConj_right]
            refine Reaches.exists_left fun pa => Reaches.exists_left fun sa => ?_
            refine Reaches.assert_pure
              (φ := s.WellFormed ∧
                physInit ≤ pa + s.totalAllocBytes + OOM_IFACE_PER_OP_PHYS * s.totalAllocOps ∧
                slotsInit ≤ sa + OOM_IFACE_PER_OP_SLOTS * s.totalAllocOps)
              (by sep_frame) fun hinv => ?_
            have hcall := m.free_null_ok_in_ctx Entails.rfl pa sa rb m.freeStackNeed hsp (Nat.le_refl _)
            refine Reaches.conseq ?_ ?_ hcall
            · dsimp only [freeNullBudgetSpec]
              refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
              exact pure_sepConj_intro_left hnull (by sep_frame)
            · intro pc
              dsimp only [freeNullBudgetSpec]
              refine sepConj_mono Entails.rfl (sepExists_mono fun rb' =>
                sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_)))
              refine Entails.trans ?_ (sepExists_intro _ pa)
              refine Entails.trans ?_ (sepExists_intro _ sa)
              exact pure_sepConj_intro_left hinv Entails.rfl
          exact fnSpecAt_of_abiCallOk hAbi
        realloc_null_ok := fun s => by
          have hAbi : AbiCallOk onExit (pl.symAddr "realloc") m.Ctx
              (arm64AllocReallocNullCallSpec (.monotonic maxBytes) maxReq none (some maxOps)
                heap m.Block s m.reallocStackNeed).toAbiSpec := by
            apply AbiCallOk.of_exact_stack
            intro rb hsp
            change Reaches onExit (pl.symAddr "realloc")
              (m.Ctx ∗ regsOwn rb ∗ StackBelow rb.sp m.reallocStackNeed ∗
                (⌜rb.x0 = 0#64 ∧ 1 ≤ rb.x1.toNat ∧ rb.x1.toNat ≤ maxReq ∧
                  s.totalAllocBytes + rb.x1.toNat ≤ maxBytes ∧ True ∧
                  s.totalAllocOps + 1 ≤ maxOps⌝ ∗
                 oomHeapRep m physInit slotsInit s))
              (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
                regsOwn rb' ∗ StackBelow rb.sp m.reallocStackNeed ∗
                (⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧
                  rb'.x0.toNat + rb.x1.toNat ≤ USER_VA_LIMIT ∧ rb'.x0.toNat + rb.x1.toNat ≤ 2 ^ 64⌝ ∗
                 ptsToUninit rb'.x0 rb.x1.toNat ∗
                 m.Block rb'.x0 rb.x1.toNat ∗
                 oomHeapRep m physInit slotsInit (s.recordAlloc rb.x1.toNat)))
            refine Reaches.assert_pure
              (φ := rb.x0 = 0#64 ∧ 1 ≤ rb.x1.toNat ∧ rb.x1.toNat ≤ maxReq ∧
                s.totalAllocBytes + rb.x1.toNat ≤ maxBytes ∧ True ∧
                s.totalAllocOps + 1 ≤ maxOps)
              (by sep_frame) fun ⟨hx0, h1, hmr, htot, _, hops⟩ => ?_
            dsimp only [oomHeapRep]
            conv => lhs; simp only [sepExists_sepConj_right]
            refine Reaches.exists_left fun pa => Reaches.exists_left fun sa => ?_
            refine Reaches.assert_pure
              (φ := s.WellFormed ∧
                physInit ≤ pa + s.totalAllocBytes + OOM_IFACE_PER_OP_PHYS * s.totalAllocOps ∧
                slotsInit ≤ sa + OOM_IFACE_PER_OP_SLOTS * s.totalAllocOps)
              (by sep_frame) fun ⟨hwf, hpa, hsa⟩ => ?_
            have hpc := mallocPhysCost_le_linear rb.x1.toNat
            have hsc := mallocSlotsCost_le_per_op rb.x1.toNat
            have hdistP : OOM_IFACE_PER_OP_PHYS * (s.totalAllocOps + 1) =
                OOM_IFACE_PER_OP_PHYS * s.totalAllocOps + OOM_IFACE_PER_OP_PHYS :=
              Nat.mul_succ _ _
            have hdistS : OOM_IFACE_PER_OP_SLOTS * (s.totalAllocOps + 1) =
                OOM_IFACE_PER_OP_SLOTS * s.totalAllocOps + OOM_IFACE_PER_OP_SLOTS :=
              Nat.mul_succ _ _
            have hpa_need : Pure.mallocPhysCost rb.x1.toNat ≤ pa := by
              have := Nat.mul_le_mul_left OOM_IFACE_PER_OP_PHYS hops; omega
            have hsa_need : Pure.mallocSlotsCost rb.x1.toNat ≤ sa := by
              have := Nat.mul_le_mul_left OOM_IFACE_PER_OP_SLOTS hops; omega
            have hcall := m.realloc_null_ok pa sa rb m.reallocStackNeed hsp (Nat.le_refl _)
            refine Reaches.conseq ?_ ?_ hcall
            · dsimp only [reallocNullNonOomSpec]
              refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
              exact pure_sepConj_intro_left ⟨hx0, h1, Nat.le_trans hmr hMaxReq, hpa_need, hsa_need⟩
                (by sep_frame)
            · intro pc
              dsimp only [reallocNullNonOomSpec]
              refine sepConj_mono Entails.rfl (sepExists_mono fun rb' =>
                sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_)))
              refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
              refine Entails.trans ?_ (sepExists_intro _ (pa - Pure.mallocPhysCost rb.x1.toNat))
              refine Entails.trans ?_ (sepExists_intro _ (sa - Pure.mallocSlotsCost rb.x1.toNat))
              exact pure_sepConj_intro_left
                ⟨AllocState.wellFormed_recordAlloc hwf _,
                  by dsimp [AllocState.recordAlloc]; omega,
                  by dsimp [AllocState.recordAlloc]; omega⟩
                Entails.rfl
          exact fnSpecAt_of_abiCallOk hAbi
        realloc_grow_ok := fun ptr bs oldReq s => by
          have hAbi : AbiCallOk onExit (pl.symAddr "realloc") m.Ctx
              (arm64AllocReallocGrowCallSpec (.monotonic maxBytes) maxReq none (some maxOps)
                heap m.Block ptr bs oldReq s m.reallocStackNeed).toAbiSpec := by
            apply AbiCallOk.of_exact_stack
            intro rb hsp
            change Reaches onExit (pl.symAddr "realloc")
              (m.Ctx ∗ regsOwn rb ∗ StackBelow rb.sp m.reallocStackNeed ∗
                (⌜rb.x0 = ptr ∧ ptr ≠ 0#64 ∧ bs.length ≤ oldReq ∧ oldReq ≤ rb.x1.toNat ∧
                  1 ≤ oldReq ∧ 1 ≤ rb.x1.toNat ∧ rb.x1.toNat ≤ maxReq ∧
                  oldReq ≤ s.liveBytes ∧ 1 ≤ s.liveAllocs ∧
                  s.totalAllocBytes + rb.x1.toNat ≤ maxBytes ∧ True ∧
                  s.totalAllocOps + 1 ≤ maxOps⌝ ∗
                 ptsTo ptr .full bs ∗
                 ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
                 m.Block ptr oldReq ∗
                 oomHeapRep m physInit slotsInit s))
              (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
                regsOwn rb' ∗ StackBelow rb.sp m.reallocStackNeed ∗
                (⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧
                  rb'.x0.toNat + rb.x1.toNat ≤ USER_VA_LIMIT ∧ rb'.x0.toNat + rb.x1.toNat ≤ 2 ^ 64⌝ ∗
                 ptsTo rb'.x0 .full bs ∗
                 ptsToUninit (rb'.x0 + BitVec.ofNat 64 bs.length) (rb.x1.toNat - bs.length) ∗
                 m.Block rb'.x0 rb.x1.toNat ∗
                 oomHeapRep m physInit slotsInit (s.recordReallocGrow oldReq rb.x1.toNat)))
            refine Reaches.assert_pure
              (φ := rb.x0 = ptr ∧ ptr ≠ 0#64 ∧ bs.length ≤ oldReq ∧ oldReq ≤ rb.x1.toNat ∧
                1 ≤ oldReq ∧ 1 ≤ rb.x1.toNat ∧ rb.x1.toNat ≤ maxReq ∧
                oldReq ≤ s.liveBytes ∧ 1 ≤ s.liveAllocs ∧
                s.totalAllocBytes + rb.x1.toNat ≤ maxBytes ∧ True ∧
                s.totalAllocOps + 1 ≤ maxOps)
              (by sep_frame) fun ⟨hp, hne, hbs, hle, _, hn1, hmr, _, _, htot, _, hops⟩ => ?_
            dsimp only [oomHeapRep]
            conv => lhs; simp only [sepExists_sepConj_right]
            refine Reaches.exists_left fun pa => Reaches.exists_left fun sa => ?_
            refine Reaches.assert_pure
              (φ := s.WellFormed ∧
                physInit ≤ pa + s.totalAllocBytes + OOM_IFACE_PER_OP_PHYS * s.totalAllocOps ∧
                slotsInit ≤ sa + OOM_IFACE_PER_OP_SLOTS * s.totalAllocOps)
              (by sep_frame) fun ⟨hwf, hpa, hsa⟩ => ?_
            have hpc := reallocPhysCost_le_linear rb.x1.toNat
            have hsc := reallocSlotsCost_le_per_op rb.x1.toNat
            have hdistP : OOM_IFACE_PER_OP_PHYS * (s.totalAllocOps + 1) =
                OOM_IFACE_PER_OP_PHYS * s.totalAllocOps + OOM_IFACE_PER_OP_PHYS :=
              Nat.mul_succ _ _
            have hdistS : OOM_IFACE_PER_OP_SLOTS * (s.totalAllocOps + 1) =
                OOM_IFACE_PER_OP_SLOTS * s.totalAllocOps + OOM_IFACE_PER_OP_SLOTS :=
              Nat.mul_succ _ _
            have hpa_need : Pure.reallocPhysCost rb.x1.toNat ≤ pa := by
              have := Nat.mul_le_mul_left OOM_IFACE_PER_OP_PHYS hops; omega
            have hsa_need : Pure.reallocSlotsCost rb.x1.toNat ≤ sa := by
              have := Nat.mul_le_mul_left OOM_IFACE_PER_OP_SLOTS hops; omega
            have hcall := m.realloc_ok ptr bs oldReq pa sa rb m.reallocStackNeed hsp (Nat.le_refl _)
            refine Reaches.conseq ?_ ?_ hcall
            · dsimp only [reallocGrowSpec]
              refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
              exact pure_sepConj_intro_left
                ⟨hp, hne, hbs, hle, hn1, Nat.le_trans hmr hMaxReq, hpa_need, hsa_need⟩
                (by sep_frame)
            · intro pc
              dsimp only [reallocGrowSpec]
              refine sepConj_mono Entails.rfl (sepExists_mono fun rb' =>
                sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_)))
              refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
                (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_)))
              refine Entails.trans ?_
                (sepExists_intro _ (pa - Pure.reallocPhysCost rb.x1.toNat + Pure.freePhysRefund oldReq))
              refine Entails.trans ?_ (sepExists_intro _ (sa - Pure.reallocSlotsCost rb.x1.toNat))
              exact pure_sepConj_intro_left
                ⟨AllocState.wellFormed_recordReallocGrow hwf _ _,
                  by dsimp [AllocState.recordReallocGrow]; omega,
                  by dsimp [AllocState.recordReallocGrow]; omega⟩
                Entails.rfl
          exact fnSpecAt_of_abiCallOk hAbi } }

/-- Enter `mkMallocngOomIface`'s initial `Heap AllocState.empty` directly from `m.Heap physInit slotsInit`. -/
theorem mkMallocngOomIface_enter {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxSingleReq : Nat} (m : MallocngIface onExit pl maxSingleReq)
    (physInit slotsInit maxBytes maxOps maxReq : Nat)
    (hMaxReq : maxReq ≤ maxSingleReq)
    (hPhysEnv : maxBytes + OOM_IFACE_PER_OP_PHYS * maxOps ≤ physInit)
    (hSlotsEnv : OOM_IFACE_PER_OP_SLOTS * maxOps ≤ slotsInit)
    (vg : VaGranularity := .gib2) :
    m.Heap physInit slotsInit ⊢
      (mkMallocngOomIface m physInit slotsInit maxBytes maxOps maxReq hMaxReq hPhysEnv hSlotsEnv vg).backend.Heap
        AllocState.empty := by
  dsimp only [mkMallocngOomIface, oomHeapRep, AllocState.empty]
  refine Entails.trans ?_ (sepExists_intro _ physInit)
  refine Entails.trans ?_ (sepExists_intro _ slotsInit)
  exact pure_sepConj_intro_left ⟨AllocState.wellFormed_empty, by omega, by omega⟩ Entails.rfl

/-- Construct a high-capacity `.mib64` `MallocngOomIface` (`64 GiB` bytes, `25,000` ops, `512 MiB`
    max single request, `100 GiB` internal `physInit`, `900,000` usable `.mib64` slots) over any
    `MallocngIface onExit pl maxSingleReq` with `2 ^ 29 ≤ maxSingleReq` (such as
    `mkMallocngIfaceAt .mib64`). -/
def mkMallocngOomIfaceMib64 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxSingleReq : Nat} (m : MallocngIface onExit pl maxSingleReq)
    (hMaxReq : OOM_IFACE_MIB64_MAX_REQ ≤ maxSingleReq := by exact Nat.le_refl _) :
    MallocngOomIface onExit pl :=
  mkMallocngOomIface m
    (physInit := OOM_IFACE_MIB64_PHYS_INIT)
    (slotsInit := OOM_IFACE_MIB64_SLOTS_INIT)
    (maxBytes := OOM_IFACE_MIB64_MAX_BYTES)
    (maxOps := OOM_IFACE_MIB64_MAX_OPS)
    (maxReq := OOM_IFACE_MIB64_MAX_REQ)
    (hMaxReq := hMaxReq)
    (hPhysEnv := oomIface_mib64_envelope_ok.1)
    (hSlotsEnv := oomIface_mib64_envelope_ok.2.1)
    (vg := .mib64)

theorem mkMallocngOomIfaceMib64_enter {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxSingleReq : Nat} (m : MallocngIface onExit pl maxSingleReq)
    (hMaxReq : OOM_IFACE_MIB64_MAX_REQ ≤ maxSingleReq := by exact Nat.le_refl _) :
    m.Heap OOM_IFACE_MIB64_PHYS_INIT OOM_IFACE_MIB64_SLOTS_INIT ⊢
      (mkMallocngOomIfaceMib64 m hMaxReq).backend.Heap AllocState.empty :=
  mkMallocngOomIface_enter m OOM_IFACE_MIB64_PHYS_INIT OOM_IFACE_MIB64_SLOTS_INIT
    OOM_IFACE_MIB64_MAX_BYTES OOM_IFACE_MIB64_MAX_OPS OOM_IFACE_MIB64_MAX_REQ
    hMaxReq oomIface_mib64_envelope_ok.1 oomIface_mib64_envelope_ok.2.1 .mib64

@[simp] theorem mkMallocngOomIfaceMib64_vaGranularity {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {maxSingleReq : Nat} (m : MallocngIface onExit pl maxSingleReq)
    (hMaxReq : OOM_IFACE_MIB64_MAX_REQ ≤ maxSingleReq := by exact Nat.le_refl _) :
    (mkMallocngOomIfaceMib64 m hMaxReq).vaGranularity = .mib64 := by
  rfl

@[simp] theorem mkMallocngOomIfaceMib64_maxReq {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {maxSingleReq : Nat} (m : MallocngIface onExit pl maxSingleReq)
    (hMaxReq : OOM_IFACE_MIB64_MAX_REQ ≤ maxSingleReq := by exact Nat.le_refl _) :
    (mkMallocngOomIfaceMib64 m hMaxReq).backend.maxReq = 2 ^ 29 := by
  rfl

/-! ## 4. Recycled-Pool Constructor & Whole-Binary `.oomAllowed` Adequacy -/

/-- Lift any `MallocngBudgetIface` directly into a `MallocngOomIface` (inheriting `LiveSlabPool`
    slab recycling for unlimited alloc/free cycles under whole-binary `oom := fun _ _ => True`). -/
def MallocngOomIface.ofBudgetIface {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (iface : MallocngBudgetIface onExit pl)
    (initPhysNeed : Nat := Pure.DEFAULT_SLAB_BOUNDS.physInit) :
    MallocngOomIface onExit pl where
  allocModel := .reclaiming iface.maxBytes
  backend := iface.toArm64AllocBackend_reclaiming
  heap_wellFormed := by
    rw [iface.toArm64AllocBackend_reclaiming_heap]
    exact iface.heap_wellFormed
  initPhysNeed := initPhysNeed
  vaGranularity := .gib2

@[simp] theorem MallocngOomIface.ofBudgetIface_maxTotalOps
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (iface : MallocngBudgetIface onExit pl)
    (initPhysNeed : Nat := Pure.DEFAULT_SLAB_BOUNDS.physInit) :
    (MallocngOomIface.ofBudgetIface iface initPhysNeed).backend.maxTotalOps = none := by
  unfold MallocngOomIface.ofBudgetIface
  exact iface.toArm64AllocBackend_reclaiming_maxTotalOps

/-- Whole-binary adequacy for `MallocngOomIface`: lifts any `ExecAt` proof initialized with
    `initPhysNeed ≤ inputs.init.physMemAvail` to an unconditional `ElfRunsTo` theorem with
    `oom := fun _ _ => True` and zero `physMemAvail` / `MemOk` hypothesis in `Spec/Top.lean`. -/
theorem MallocngOomIface.elfRunsTo_oomAllowed {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    (g : VaGranularity) (initPhysNeed : Nat)
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ inputs s0, pre inputs → initPhysNeed ≤ inputs.init.physMemAvail →
      img.loadState inputs = .ok s0 →
      fullStateWorldAt g s0 ⊢ ExecAt (post inputs) img.entry)
    (hpre_shift : ∀ inputs m, pre inputs →
      pre { inputs with init := { inputs.init with physMemAvail := m } } := by
        intro inputs m h; simpa using h)
    (hpost_eq : ∀ inputs m,
      post { inputs with init := { inputs.init with physMemAvail := m } } = post inputs := by
        intros; rfl) :
    ElfRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem :=
  elfRunsTo_oomAllowed_of_alloc g (fun _ => initPhysNeed)
    hparse hbrk hvalid hexec hpre_shift hpost_eq (fun _ _ => rfl)

/-! ## 5. Unbounded `.oomAllowed` Adapters & Direct Adequacy (Zero Cap, Zero `physMem` Shift) -/

/-- Project any `MallocngUnitOomIface` directly into a `MallocngOomIface` with
    `allocModel := .oomAllowed`, `maxLiveAllocs := none`, `maxTotalOps := none`,
    `initPhysNeed := 0`, and `vaGranularity := .gib64`. -/
def MallocngUnitOomIface.toMallocngOomIface {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxSingleReq : Nat} (u : MallocngUnitOomIface onExit pl maxSingleReq) :
    MallocngOomIface onExit pl where
  allocModel := .oomAllowed
  backend := u.toArm64AllocBackend
  heap_wellFormed := u.toArm64AllocBackend_heap_wellFormed
  initPhysNeed := 0
  vaGranularity := .gib64

@[simp] theorem MallocngUnitOomIface.toMallocngOomIface_allocModel {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {maxSingleReq : Nat} (u : MallocngUnitOomIface onExit pl maxSingleReq) :
    u.toMallocngOomIface.allocModel = .oomAllowed := by
  unfold MallocngUnitOomIface.toMallocngOomIface; rfl

@[simp] theorem MallocngUnitOomIface.toMallocngOomIface_maxReq {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {maxSingleReq : Nat} (u : MallocngUnitOomIface onExit pl maxSingleReq) :
    u.toMallocngOomIface.backend.maxReq = maxSingleReq := by
  unfold MallocngUnitOomIface.toMallocngOomIface
  exact u.toArm64AllocBackend_maxReq

@[simp] theorem MallocngUnitOomIface.toMallocngOomIface_maxLiveAllocs {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {maxSingleReq : Nat} (u : MallocngUnitOomIface onExit pl maxSingleReq) :
    u.toMallocngOomIface.backend.maxLiveAllocs = none := by
  unfold MallocngUnitOomIface.toMallocngOomIface
  exact u.toArm64AllocBackend_maxLiveAllocs

@[simp] theorem MallocngUnitOomIface.toMallocngOomIface_maxTotalOps {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {maxSingleReq : Nat} (u : MallocngUnitOomIface onExit pl maxSingleReq) :
    u.toMallocngOomIface.backend.maxTotalOps = none := by
  unfold MallocngUnitOomIface.toMallocngOomIface
  exact u.toArm64AllocBackend_maxTotalOps

@[simp] theorem MallocngUnitOomIface.toMallocngOomIface_initPhysNeed {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {maxSingleReq : Nat} (u : MallocngUnitOomIface onExit pl maxSingleReq) :
    u.toMallocngOomIface.initPhysNeed = 0 := by
  unfold MallocngUnitOomIface.toMallocngOomIface; rfl

@[simp] theorem MallocngUnitOomIface.toMallocngOomIface_vaGranularity {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {maxSingleReq : Nat} (u : MallocngUnitOomIface onExit pl maxSingleReq) :
    u.toMallocngOomIface.vaGranularity = .gib64 := by
  unfold MallocngUnitOomIface.toMallocngOomIface; rfl

@[simp] theorem MallocngUnitOomIface.toMallocngOomIface_heap {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {maxSingleReq : Nat} (u : MallocngUnitOomIface onExit pl maxSingleReq)
    (s : AllocState) :
    u.toMallocngOomIface.backend.Heap s = (⌜s.WellFormed⌝ ∗ u.Heap ()) := by
  unfold MallocngUnitOomIface.toMallocngOomIface
  exact u.toArm64AllocBackend_heap s

/-- Construct a budget-invariant `MallocngIface onExit pl maxSingleReq` from any replenishable
    `MallocngIface` (zero finite op or live-block cap). -/
def mkMallocngIfaceUnboundedOomOf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxSingleReq : Nat} (m : MallocngIface onExit pl maxSingleReq)
    (hMaxReq : maxSingleReq ≤ Pure.MAX_MALLOC_REQ := by exact Nat.le_refl _)
    (hReplenish : ∀ (pa sa pa' sa' : Nat), 1 ≤ sa → pa' ≤ 2 ^ 95 →
      (oomAllowed ∗ m.HeapCore pa sa) ⊢ |==> (oomAllowed ∗ m.HeapCore pa' sa')) :
    MallocngIface onExit pl maxSingleReq :=
  (mkMallocngUnitOomIfaceOf m hMaxReq hReplenish).toMallocngIface

/-- Construct a true unbounded `MallocngOomIface onExit pl` (`allocModel := .oomAllowed`,
    `maxLiveAllocs := none`, `maxTotalOps := none`, `initPhysNeed := 0`, `vaGranularity := .gib64`)
    from any replenishable `MallocngIface`. -/
def mkMallocngOomIfaceUnboundedOf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxSingleReq : Nat} (m : MallocngIface onExit pl maxSingleReq)
    (hMaxReq : maxSingleReq ≤ Pure.MAX_MALLOC_REQ := by exact Nat.le_refl _)
    (hReplenish : ∀ (pa sa pa' sa' : Nat), 1 ≤ sa → pa' ≤ 2 ^ 95 →
      (oomAllowed ∗ m.HeapCore pa sa) ⊢ |==> (oomAllowed ∗ m.HeapCore pa' sa')) :
    MallocngOomIface onExit pl :=
  (mkMallocngUnitOomIfaceOf m hMaxReq hReplenish).toMallocngOomIface

/-- Enter `(mkMallocngOomIfaceUnboundedOf m ...).backend.Heap AllocState.empty` directly from
    `oomAllowed ∗ m.Heap pa sa` for any `pa : Nat` (including `0`) and any positive `1 ≤ sa`. -/
theorem mkMallocngOomIfaceUnboundedOf_enter {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxSingleReq : Nat} (m : MallocngIface onExit pl maxSingleReq)
    (hMaxReq : maxSingleReq ≤ Pure.MAX_MALLOC_REQ)
    (hReplenish : ∀ (pa sa pa' sa' : Nat), 1 ≤ sa → pa' ≤ 2 ^ 95 →
      (oomAllowed ∗ m.HeapCore pa sa) ⊢ |==> (oomAllowed ∗ m.HeapCore pa' sa'))
    (pa sa : Nat) (hsa : 1 ≤ sa) :
    (oomAllowed ∗ m.Heap pa sa) ⊢
      (mkMallocngOomIfaceUnboundedOf m hMaxReq hReplenish).backend.Heap AllocState.empty := by
  unfold mkMallocngOomIfaceUnboundedOf
  rw [MallocngUnitOomIface.toMallocngOomIface_heap]
  exact pure_sepConj_intro_left AllocState.wellFormed_empty
    (mkMallocngUnitOomIfaceOf_enter_heap m hMaxReq hReplenish pa sa hsa)

/-- Direct whole-binary adequacy for unbounded `.oomAllowed` proofs: connects an OOM-mode
    `ExecAt` proof starting from `oomAllowed ∗ fullStateWorldAt g s0` directly to
    `ElfRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem` with zero `physMemAvail`
    shifting and zero `minPhysMem` requirement. -/
theorem MallocngOomIface.elfRunsTo_oomAllowed_direct (g : VaGranularity := .gib64)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      oomAllowed ∗ fullStateWorldAt g s0 ⊢ ExecAt (post inputs) img.entry) :
    ElfRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem :=
  ProofLib.Arm64.V4.elfRunsTo_oomAllowed_direct g hparse hbrk hvalid hexec

end

end VerifiedLibraries.Mallocng

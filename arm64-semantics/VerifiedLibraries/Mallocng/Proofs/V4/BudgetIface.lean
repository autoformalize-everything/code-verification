/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Arm64AllocBridge
public import VerifiedLibraries.Mallocng.Proofs.SlabPoolLive
import VerifiedLibraries.Mallocng.Proofs.Free
import VerifiedLibraries.Mallocng.Proofs.ReallocBase
import VerifiedLibraries.Mallocng.Proofs.Realloc
import VerifiedLibraries.Mallocng.Proofs.ShallowHelpers
import ProofLib.Sep.Tactics

/-!
# Canonical Bounded `mallocng` V4 Adapter (`VerifiedLibraries.Mallocng.Proofs.V4.BudgetIface`)

- **Layer / Role**: Reusable verified `mallocng` adapter for `.bounded` (`AllocModel.reclaiming B`
  and `AllocModel.monotonic B`) proofs (`Role::Proof`, `0 TCB`).
- **Purpose**: Wraps `LiveSlabPool` behind a single scalar `liveBytes ≤ maxBytes ∧ liveAllocs ≤ maxAllocs`
  contract (`maxBytes ≤ LIVE_SLAB_POOL_MAX_BYTES = 128 MiB`, `maxAllocs ≤ LIVE_SLAB_POOL_MAX_BLOCKS = 32`),
  completely hiding size-class fragmentation, `.gib2` `VaGranularity` selection, `vaSlots`,
  `SlabPoolBounds`, and slab recycling from application proofs.
- **Exports**:
  - `MallocngBudgetIface onExit pl`: opaque `Ctx`, `Heap : AllocState → SepProp`, `Block`,
    `malloc_ok`, `free_block_ok`, `free_null_ok`, `realloc_null_ok`, `realloc_grow_ok`.
  - `mkMallocngBudgetIface` & `MallocngBudgetIface.init`: turnkey construction and `.bss` startup.
  - `toArm64AllocBackend_reclaiming`, `toArm64AllocBackend_monotonic`, and
    `toArm64AllocBackend_of_weaker`: direct projections into `ProofLib.Arm64.V4.Arm64AllocBackend`.
-/

set_option autoImplicit false

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.ObjLink
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.Arm64.V4
open VerifiedLibraries.MuslRust VerifiedLibraries.Mallocng.ShallowHelpers

namespace VerifiedLibraries.Mallocng

public section

/-! ## 1. `LiveSlabPool` `free(NULL)` & `realloc(NULL, req)` Lift Lemmas -/

private theorem liveSlabPool_dup_tpidr (cfg : Pure.SlabPoolBounds) (γ : GName)
    (pl : LinkPlacement) (s : Nat × Nat) :
    LiveSlabPool cfg γ pl s ⊢ ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ LiveSlabPool cfg γ pl s := by
  rw [LiveSlabPool_eq_errno_sep]
  refine Entails.trans (sepConj_mono_left _ errnoOwn_dup_tpidr) ?_
  rw [sepExists_sepConj_left]
  exact sepExists_mono fun _ => by sep_perm

private theorem sep_dup_tpidr_right {P Q : SepProp}
    (hQ : Q ⊢ ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ Q) :
    (P ∗ Q) ⊢ ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ (P ∗ Q) := by
  refine Entails.trans (sepConj_mono_right P hQ) ?_
  rw [sepExists_sepConj_right]
  exact sepExists_mono fun _ => by sep_perm

/-- `free(NULL)` preserves `LiveSlabPool cfg γ pl s` unchanged (`stackNeed := 1680`). -/
theorem free_null_liveSlabPool_sym_ok {cfg : Pure.SlabPoolBounds}
    {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl)
    (hcode_wrap : ctx ⊢ CodeAtomLoaded freeAtom pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (s : Nat × Nat) :
    AbiCallOk onExit (pl.symAddr "free") ctx
      { stackNeed := 1680
        pre := fun rb => ⌜rb.x0 = 0#64⌝ ∗ LiveSlabPool cfg γ pl s
        post := fun _ _ => LiveSlabPool cfg γ pl s } := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only []
  refine Reaches.assert_pure (φ := rb.x0 = 0#64) (by sep_frame) fun hnull => ?_
  rw [LiveSlabPool_eq_exists_heap]
  conv => lhs; simp only [sepExists_sepConj_right]
  refine Reaches.exists_left fun bb => Reaches.exists_left fun bk => ?_
  refine Reaches.assert_pure
    (φ := bb ≤ 280000000 ∧ bk ≤ 106 ∧
      s.1 ≤ LIVE_SLAB_POOL_MAX_BYTES ∧ s.2 ≤ LIVE_SLAB_POOL_MAX_BLOCKS)
    (by sep_frame) fun hbounds => ?_
  have hfn := free_null_p_sym_ok_at (vg := .gib2) (onExit := onExit)
    (P := LiveSlabPoolStatePred cfg bb bk s.1 s.2) (γ := γ) hpl hcode_wrap hcode_lf 0 0
  have hcall := hfn rb 1680 hsp (Nat.le_refl _)
  refine Reaches.conseq ?_ ?_ hcall
  · dsimp only [freeNullBudgetSpec]
    refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
    exact pure_sepConj_intro_left hnull (by sep_frame)
  · intro pc
    dsimp only [freeNullBudgetSpec]
    refine sepConj_mono Entails.rfl (sepExists_mono fun rb' =>
      sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_)))
    refine Entails.trans ?_ (sepExists_intro _ bb)
    refine Entails.trans ?_ (sepExists_intro _ bk)
    exact pure_sepConj_intro_left hbounds Entails.rfl

/-- `realloc(NULL, req)` over `LiveSlabPool cfg γ pl s` (`stackNeed := 4960`). -/
theorem realloc_null_liveSlabPool_sym_ok {cfg : Pure.SlabPoolBounds}
    {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt .gib2 onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (s : Nat × Nat)
    (hcfg : SlabPoolBoundsOk cfg := by first | exact default_slabPoolBoundsOk | (unfold SlabPoolBoundsOk; decide)) :
    AbiCallOk onExit (pl.symAddr "realloc") ctx
      { stackNeed := 4960
        pre := fun rb =>
          ⌜rb.x0 = 0#64⌝ ∗
          (⌜1 ≤ rb.x1.toNat ∧ s.1 + rb.x1.toNat ≤ LIVE_SLAB_POOL_MAX_BYTES ∧
            s.2 + 1 ≤ LIVE_SLAB_POOL_MAX_BLOCKS⌝ ∗
           LiveSlabPool cfg γ pl s)
        post := fun rb rb' =>
          let req := rb.x1.toNat
          let ptr := rb'.x0
          ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
            ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
          ptsToUninit ptr req ∗
          SlabPoolBlock γ ptr req ∗
          LiveSlabPool cfg γ pl (s.1 + req, s.2 + 1) } := by
  have hcode_wrap : ctx ⊢ CodeAtomLoaded reallocAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hcode_lr : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hlr : AbiCallOk onExit (pl.symAddr "__libc_realloc") ctx
      { stackNeed := 4960
        pre := fun rb =>
          ⌜rb.x0 = 0#64⌝ ∗
          (⌜1 ≤ rb.x1.toNat ∧ s.1 + rb.x1.toNat ≤ LIVE_SLAB_POOL_MAX_BYTES ∧
            s.2 + 1 ≤ LIVE_SLAB_POOL_MAX_BLOCKS⌝ ∗
           LiveSlabPool cfg γ pl s)
        post := fun rb rb' =>
          let req := rb.x1.toNat
          let ptr := rb'.x0
          ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
            ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
          ptsToUninit ptr req ∗
          SlabPoolBlock γ ptr req ∗
          LiveSlabPool cfg γ pl (s.1 + req, s.2 + 1) } := by
    rw [hpl.sym_libc_realloc]
    have hmal := libc_malloc_liveSlabPool_sym_ok (γ := γ) hpl deps hctx s hcfg
    dsimp only [mallocCustomSpec] at hmal
    exact libc_realloc_null_custom_atom_ok
      (fun req =>
        ⌜1 ≤ req ∧ s.1 + req ≤ LIVE_SLAB_POOL_MAX_BYTES ∧
          s.2 + 1 ≤ LIVE_SLAB_POOL_MAX_BLOCKS⌝ ∗
        LiveSlabPool cfg γ pl s)
      (fun req ptr =>
        ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
          ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
        ptsToUninit ptr req ∗
        SlabPoolBlock γ ptr req ∗
        LiveSlabPool cfg γ pl (s.1 + req, s.2 + 1))
      hpl hcode_lr hmal
  exact realloc_wrap_v4_ok hpl hcode_wrap
    (fun _ => sep_dup_tpidr_right (sep_dup_tpidr_right (liveSlabPool_dup_tpidr cfg γ pl s)))
    (fun _ _ h0 h1 => by dsimp only []; rw [h0, h1]; exact Entails.rfl)
    (fun _ _ _ _ _ h1 h0' => by dsimp only []; rw [h1, h0']; exact Entails.rfl)
    hlr

/-! ## 2. Canonical `MallocngBudgetIface` Structure & Turnkey Constructor -/

/-- Canonical bounded `mallocng` adapter wrapping `LiveSlabPool` behind a single scalar
    `liveBytes ≤ maxBytes ∧ liveAllocs ≤ maxAllocs` contract, hiding size-class fragmentation,
    `VaGranularity`, `vaSlots`, `SlabPoolBounds`, and slab recycling from application proofs. -/
structure MallocngBudgetIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  /-- Persistent code/rodata/dependency context for `mallocng`. -/
  Ctx : SepProp
  [ctx_pers : SepPersistent Ctx]
  /-- Heap ownership indexed purely by `AllocState` (zero `vaSlots` or `SlabPool` counters). -/
  Heap : AllocState → SepProp
  /-- Opaque per-allocation block metadata token (separate from payload `ptsTo`). -/
  Block : BitVec 64 → Nat → SepProp
  /-- Scalar concurrent live-bytes ceiling (`≤ LIVE_SLAB_POOL_MAX_BYTES = 128 MiB`). -/
  maxBytes : Nat
  /-- Scalar concurrent live-allocations ceiling (`≤ LIVE_SLAB_POOL_MAX_BLOCKS = 32`). -/
  maxAllocs : Nat
  /-- `Heap s` carries `s.WellFormed`. -/
  heap_wellFormed : ∀ s : AllocState, Heap s ⊢ ⌜s.WellFormed⌝ ∗ Heap s
  /-- `malloc(req)` under `.reclaiming maxBytes` with unlimited recycled calls (`maxTotalOps = none`). -/
  malloc_ok : ∀ s : AllocState,
    Ctx ⊢ FnSpecAt onExit (pl.symAddr "malloc")
      (arm64AllocMallocCallSpec (.reclaiming maxBytes) maxBytes (some maxAllocs) none Heap Block s 4880)
  /-- `free(ptr)` for a live non-null allocation `(ptr, req)`. -/
  free_block_ok : ∀ (ptr : BitVec 64) (req : Nat) (s : AllocState),
    Ctx ⊢ FnSpecAt onExit (pl.symAddr "free")
      (arm64AllocFreeBlockCallSpec Heap Block ptr req s 1680)
  /-- `free(NULL)` preserving `s`. -/
  free_null_ok : ∀ s : AllocState,
    Ctx ⊢ FnSpecAt onExit (pl.symAddr "free")
      (arm64AllocFreeNullCallSpec Heap s 1680)
  /-- `realloc(NULL, req)` under `.reclaiming maxBytes`. -/
  realloc_null_ok : ∀ s : AllocState,
    Ctx ⊢ FnSpecAt onExit (pl.symAddr "realloc")
      (arm64AllocReallocNullCallSpec (.reclaiming maxBytes) maxBytes (some maxAllocs) none Heap Block s 4960)
  /-- `realloc(ptr, newReq)` growth under `.reclaiming maxBytes`. -/
  realloc_grow_ok : ∀ (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq : Nat) (s : AllocState),
    Ctx ⊢ FnSpecAt onExit (pl.symAddr "realloc")
      (arm64AllocReallocGrowCallSpec (.reclaiming maxBytes) maxBytes (some maxAllocs) none
        Heap Block ptr bs oldReq s 4960)

attribute [instance] MallocngBudgetIface.ctx_pers

/-- Internal heap representation backing `mkMallocngBudgetIface`. -/
private def budgetHeapRep (cfg : Pure.SlabPoolBounds) (γ : GName) (pl : LinkPlacement)
    (maxBytes maxAllocs : Nat) (s : AllocState) : SepProp :=
  ⌜s.WellFormed ∧ s.liveBytes ≤ maxBytes ∧ s.liveAllocs ≤ maxAllocs⌝ ∗
  LiveSlabPool cfg γ pl (s.liveBytes, s.liveAllocs)

/-- Construct the canonical `MallocngBudgetIface` over `LiveSlabPool` (`.gib2`, default
    `Pure.DEFAULT_SLAB_BOUNDS`, `maxBytes = 128 MiB`, `maxAllocs = 32`). -/
def mkMallocngBudgetIface {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (γ : GName)
    (cfg : Pure.SlabPoolBounds := Pure.DEFAULT_SLAB_BOUNDS)
    (maxBytes : Nat := LIVE_SLAB_POOL_MAX_BYTES)
    (maxAllocs : Nat := LIVE_SLAB_POOL_MAX_BLOCKS)
    (hBytes : maxBytes ≤ LIVE_SLAB_POOL_MAX_BYTES := by decide)
    (hAllocs : maxAllocs ≤ LIVE_SLAB_POOL_MAX_BLOCKS := by decide)
    (hcfg : SlabPoolBoundsOk cfg := by first | exact default_slabPoolBoundsOk | (unfold SlabPoolBoundsOk; decide)) :
    MallocngBudgetIface onExit pl :=
  let ctx := MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte
  let heap := budgetHeapRep cfg γ pl maxBytes maxAllocs
  { Ctx := ctx
    ctx_pers := inferInstance
    Heap := heap
    Block := SlabPoolBlock γ
    maxBytes := maxBytes
    maxAllocs := maxAllocs
    heap_wellFormed := fun s => by
      dsimp only [heap, budgetHeapRep]
      refine pure_sepConj_elim_left fun ⟨hwf, hb, ha⟩ => ?_
      exact pure_sepConj_intro_left hwf (pure_sepConj_intro_left ⟨hwf, hb, ha⟩ Entails.rfl)
    malloc_ok := fun s => by
      have hAbi : AbiCallOk onExit (pl.symAddr "malloc") ctx
          (arm64AllocMallocCallSpec (.reclaiming maxBytes) maxBytes (some maxAllocs) none
            heap (SlabPoolBlock γ) s 4880).toAbiSpec := by
        apply AbiCallOk.of_exact_stack
        intro rb hsp
        change Reaches onExit (pl.symAddr "malloc")
          (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 4880 ∗
            (⌜1 ≤ rb.x0.toNat ∧ rb.x0.toNat ≤ maxBytes ∧
              (s.peakLiveBytes ≤ maxBytes ∧ s.liveBytes + rb.x0.toNat ≤ maxBytes ∧
                s.liveBytes + rb.x0.toNat - 0 ≤ maxBytes) ∧
              (s.liveAllocs + 1 ≤ maxAllocs ∧ s.liveAllocs + 1 - 0 ≤ maxAllocs) ∧ True⌝ ∗
             (⌜s.WellFormed ∧ s.liveBytes ≤ maxBytes ∧ s.liveAllocs ≤ maxAllocs⌝ ∗
              LiveSlabPool cfg γ pl (s.liveBytes, s.liveAllocs))))
          (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb.sp 4880 ∗
            (⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧
              rb'.x0.toNat + rb.x0.toNat ≤ USER_VA_LIMIT ∧ rb'.x0.toNat + rb.x0.toNat ≤ 2 ^ 64⌝ ∗
             ptsToUninit rb'.x0 rb.x0.toNat ∗
             SlabPoolBlock γ rb'.x0 rb.x0.toNat ∗
             (⌜(s.recordAlloc rb.x0.toNat).WellFormed ∧
                (s.recordAlloc rb.x0.toNat).liveBytes ≤ maxBytes ∧
                (s.recordAlloc rb.x0.toNat).liveAllocs ≤ maxAllocs⌝ ∗
              LiveSlabPool cfg γ pl ((s.recordAlloc rb.x0.toNat).liveBytes, (s.recordAlloc rb.x0.toNat).liveAllocs))))
        refine Reaches.assert_pure
          (φ := 1 ≤ rb.x0.toNat ∧ rb.x0.toNat ≤ maxBytes ∧
            (s.peakLiveBytes ≤ maxBytes ∧ s.liveBytes + rb.x0.toNat ≤ maxBytes ∧
              s.liveBytes + rb.x0.toNat - 0 ≤ maxBytes) ∧
            (s.liveAllocs + 1 ≤ maxAllocs ∧ s.liveAllocs + 1 - 0 ≤ maxAllocs) ∧ True)
          (by sep_frame) fun ⟨h1, _, ⟨_, hadd, _⟩, ⟨ha1, _⟩, _⟩ => ?_
        refine Reaches.assert_pure
          (φ := s.WellFormed ∧ s.liveBytes ≤ maxBytes ∧ s.liveAllocs ≤ maxAllocs)
          (by sep_frame) fun ⟨hwf, _, _⟩ => ?_
        have hfn := malloc_liveSlabPool_sym_ok (cfg := cfg) (γ := γ) hpl deps
          (hctx := (Entails.rfl : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte))
          (s.liveBytes, s.liveAllocs) hcfg
        have hcall := hfn rb 4880 hsp (Nat.le_refl _)
        refine Reaches.conseq ?_ ?_ hcall
        · dsimp only [mallocCustomSpec]
          refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
          exact pure_sepConj_intro_left ⟨h1, by omega, by omega⟩ (by sep_frame)
        · intro pc
          dsimp only [mallocCustomSpec]
          refine sepConj_mono Entails.rfl (sepExists_mono fun rb' =>
            sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_)))
          refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
          exact pure_sepConj_intro_left
            ⟨AllocState.wellFormed_recordAlloc hwf _, by dsimp [AllocState.recordAlloc]; omega,
              by dsimp [AllocState.recordAlloc]; omega⟩
            Entails.rfl
      exact fnSpecAt_of_abiCallOk hAbi
    free_block_ok := fun ptr req s => by
      have hAbi : AbiCallOk onExit (pl.symAddr "free") ctx
          (arm64AllocFreeBlockCallSpec heap (SlabPoolBlock γ) ptr req s 1680).toAbiSpec := by
        apply AbiCallOk.of_exact_stack
        intro rb hsp
        change Reaches onExit (pl.symAddr "free")
          (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 1680 ∗
            (⌜rb.x0 = ptr ∧ ptr ≠ 0#64 ∧ req ≤ s.liveBytes ∧ 1 ≤ s.liveAllocs⌝ ∗
             ptsToUninit ptr req ∗
             SlabPoolBlock γ ptr req ∗
             (⌜s.WellFormed ∧ s.liveBytes ≤ maxBytes ∧ s.liveAllocs ≤ maxAllocs⌝ ∗
              LiveSlabPool cfg γ pl (s.liveBytes, s.liveAllocs))))
          (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb.sp 1680 ∗
            (⌜(s.recordFree req).WellFormed ∧
              (s.recordFree req).liveBytes ≤ maxBytes ∧
              (s.recordFree req).liveAllocs ≤ maxAllocs⌝ ∗
             LiveSlabPool cfg γ pl ((s.recordFree req).liveBytes, (s.recordFree req).liveAllocs)))
        refine Reaches.assert_pure
          (φ := rb.x0 = ptr ∧ ptr ≠ 0#64 ∧ req ≤ s.liveBytes ∧ 1 ≤ s.liveAllocs)
          (by sep_frame) fun ⟨hp, _, hreq, hla⟩ => ?_
        refine Reaches.assert_pure
          (φ := s.WellFormed ∧ s.liveBytes ≤ maxBytes ∧ s.liveAllocs ≤ maxAllocs)
          (by sep_frame) fun ⟨hwf, hlb, hlk⟩ => ?_
        have hfn := free_liveSlabPool_sym_ok (cfg := cfg) (γ := γ) hpl deps
          (hctx := (Entails.rfl : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte))
          ptr req (s.liveBytes, s.liveAllocs)
        have hcall := hfn rb 1680 hsp (Nat.le_refl _)
        refine Reaches.conseq ?_ ?_ hcall
        · dsimp only [freeCustomSpec]
          refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
          exact pure_sepConj_intro_left ⟨hp, hreq, hla⟩ (by sep_frame)
        · intro pc
          dsimp only [freeCustomSpec]
          refine sepConj_mono Entails.rfl (sepExists_mono fun rb' =>
            sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_)))
          exact pure_sepConj_intro_left
            ⟨AllocState.wellFormed_recordFree hwf _, by dsimp [AllocState.recordFree]; omega,
              by dsimp [AllocState.recordFree]; omega⟩
            Entails.rfl
      exact fnSpecAt_of_abiCallOk hAbi
    free_null_ok := fun s => by
      have hAbi : AbiCallOk onExit (pl.symAddr "free") ctx
          (arm64AllocFreeNullCallSpec heap s 1680).toAbiSpec := by
        apply AbiCallOk.of_exact_stack
        intro rb hsp
        change Reaches onExit (pl.symAddr "free")
          (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 1680 ∗
            (⌜rb.x0 = 0#64⌝ ∗
             (⌜s.WellFormed ∧ s.liveBytes ≤ maxBytes ∧ s.liveAllocs ≤ maxAllocs⌝ ∗
              LiveSlabPool cfg γ pl (s.liveBytes, s.liveAllocs))))
          (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb.sp 1680 ∗
            (⌜s.WellFormed ∧ s.liveBytes ≤ maxBytes ∧ s.liveAllocs ≤ maxAllocs⌝ ∗
             LiveSlabPool cfg γ pl (s.liveBytes, s.liveAllocs)))
        refine Reaches.assert_pure (φ := rb.x0 = 0#64) (by sep_frame) fun hnull => ?_
        refine Reaches.assert_pure
          (φ := s.WellFormed ∧ s.liveBytes ≤ maxBytes ∧ s.liveAllocs ≤ maxAllocs)
          (by sep_frame) fun hinv => ?_
        have hcode_wrap : ctx ⊢ CodeAtomLoaded freeAtom pl := by
          dsimp only [ctx]; unfold MallocngCodeRodataCtx; sep_frame
        have hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl := by
          dsimp only [ctx]; unfold MallocngCodeRodataCtx; sep_frame
        have hfn := free_null_liveSlabPool_sym_ok (onExit := onExit) (cfg := cfg) (γ := γ)
          hpl hcode_wrap hcode_lf (s.liveBytes, s.liveAllocs)
        have hcall := hfn rb 1680 hsp (Nat.le_refl _)
        refine Reaches.conseq ?_ ?_ hcall
        · dsimp only []
          refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
          exact pure_sepConj_intro_left hnull (by sep_frame)
        · intro pc
          dsimp only []
          refine sepConj_mono Entails.rfl (sepExists_mono fun rb' =>
            sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_)))
          exact pure_sepConj_intro_left hinv Entails.rfl
      exact fnSpecAt_of_abiCallOk hAbi
    realloc_null_ok := fun s => by
      have hAbi : AbiCallOk onExit (pl.symAddr "realloc") ctx
          (arm64AllocReallocNullCallSpec (.reclaiming maxBytes) maxBytes (some maxAllocs) none
            heap (SlabPoolBlock γ) s 4960).toAbiSpec := by
        apply AbiCallOk.of_exact_stack
        intro rb hsp
        change Reaches onExit (pl.symAddr "realloc")
          (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 4960 ∗
            (⌜rb.x0 = 0#64 ∧ 1 ≤ rb.x1.toNat ∧ rb.x1.toNat ≤ maxBytes ∧
              (s.peakLiveBytes ≤ maxBytes ∧ s.liveBytes + rb.x1.toNat ≤ maxBytes ∧
                s.liveBytes + rb.x1.toNat - 0 ≤ maxBytes) ∧
              (s.liveAllocs + 1 ≤ maxAllocs ∧ s.liveAllocs + 1 - 0 ≤ maxAllocs) ∧ True⌝ ∗
             (⌜s.WellFormed ∧ s.liveBytes ≤ maxBytes ∧ s.liveAllocs ≤ maxAllocs⌝ ∗
              LiveSlabPool cfg γ pl (s.liveBytes, s.liveAllocs))))
          (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb.sp 4960 ∗
            (⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧
              rb'.x0.toNat + rb.x1.toNat ≤ USER_VA_LIMIT ∧ rb'.x0.toNat + rb.x1.toNat ≤ 2 ^ 64⌝ ∗
             ptsToUninit rb'.x0 rb.x1.toNat ∗
             SlabPoolBlock γ rb'.x0 rb.x1.toNat ∗
             (⌜(s.recordAlloc rb.x1.toNat).WellFormed ∧
                (s.recordAlloc rb.x1.toNat).liveBytes ≤ maxBytes ∧
                (s.recordAlloc rb.x1.toNat).liveAllocs ≤ maxAllocs⌝ ∗
              LiveSlabPool cfg γ pl ((s.recordAlloc rb.x1.toNat).liveBytes, (s.recordAlloc rb.x1.toNat).liveAllocs))))
        refine Reaches.assert_pure
          (φ := rb.x0 = 0#64 ∧ 1 ≤ rb.x1.toNat ∧ rb.x1.toNat ≤ maxBytes ∧
            (s.peakLiveBytes ≤ maxBytes ∧ s.liveBytes + rb.x1.toNat ≤ maxBytes ∧
              s.liveBytes + rb.x1.toNat - 0 ≤ maxBytes) ∧
            (s.liveAllocs + 1 ≤ maxAllocs ∧ s.liveAllocs + 1 - 0 ≤ maxAllocs) ∧ True)
          (by sep_frame) fun ⟨hx0, h1, _, ⟨_, hadd, _⟩, ⟨ha1, _⟩, _⟩ => ?_
        refine Reaches.assert_pure
          (φ := s.WellFormed ∧ s.liveBytes ≤ maxBytes ∧ s.liveAllocs ≤ maxAllocs)
          (by sep_frame) fun ⟨hwf, _, _⟩ => ?_
        have hfn := realloc_null_liveSlabPool_sym_ok (cfg := cfg) (γ := γ) hpl deps
          (hctx := (Entails.rfl : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte))
          (s.liveBytes, s.liveAllocs) hcfg
        have hcall := hfn rb 4960 hsp (Nat.le_refl _)
        refine Reaches.conseq ?_ ?_ hcall
        · dsimp only []
          refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
          exact pure_sepConj_intro_left hx0 (pure_sepConj_intro_left ⟨h1, by omega, by omega⟩ (by sep_frame))
        · intro pc
          dsimp only []
          refine sepConj_mono Entails.rfl (sepExists_mono fun rb' =>
            sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_)))
          refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
          exact pure_sepConj_intro_left
            ⟨AllocState.wellFormed_recordAlloc hwf _, by dsimp [AllocState.recordAlloc]; omega,
              by dsimp [AllocState.recordAlloc]; omega⟩
            Entails.rfl
      exact fnSpecAt_of_abiCallOk hAbi
    realloc_grow_ok := fun ptr bs oldReq s => by
      have hAbi : AbiCallOk onExit (pl.symAddr "realloc") ctx
          (arm64AllocReallocGrowCallSpec (.reclaiming maxBytes) maxBytes (some maxAllocs) none
            heap (SlabPoolBlock γ) ptr bs oldReq s 4960).toAbiSpec := by
        apply AbiCallOk.of_exact_stack
        intro rb hsp
        change Reaches onExit (pl.symAddr "realloc")
          (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 4960 ∗
            (⌜rb.x0 = ptr ∧ ptr ≠ 0#64 ∧ bs.length ≤ oldReq ∧ oldReq ≤ rb.x1.toNat ∧
              1 ≤ oldReq ∧ 1 ≤ rb.x1.toNat ∧ rb.x1.toNat ≤ maxBytes ∧
              oldReq ≤ s.liveBytes ∧ 1 ≤ s.liveAllocs ∧
              (s.peakLiveBytes ≤ maxBytes ∧ s.liveBytes + rb.x1.toNat ≤ maxBytes ∧
                s.liveBytes + rb.x1.toNat - oldReq ≤ maxBytes) ∧
              (s.liveAllocs + 1 ≤ maxAllocs ∧ s.liveAllocs + 1 - 1 ≤ maxAllocs) ∧ True⌝ ∗
             ptsTo ptr .full bs ∗
             ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
             SlabPoolBlock γ ptr oldReq ∗
             (⌜s.WellFormed ∧ s.liveBytes ≤ maxBytes ∧ s.liveAllocs ≤ maxAllocs⌝ ∗
              LiveSlabPool cfg γ pl (s.liveBytes, s.liveAllocs))))
          (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb.sp 4960 ∗
            (⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧
              rb'.x0.toNat + rb.x1.toNat ≤ USER_VA_LIMIT ∧ rb'.x0.toNat + rb.x1.toNat ≤ 2 ^ 64⌝ ∗
             ptsTo rb'.x0 .full bs ∗
             ptsToUninit (rb'.x0 + BitVec.ofNat 64 bs.length) (rb.x1.toNat - bs.length) ∗
             SlabPoolBlock γ rb'.x0 rb.x1.toNat ∗
             (⌜(s.recordReallocGrow oldReq rb.x1.toNat).WellFormed ∧
                (s.recordReallocGrow oldReq rb.x1.toNat).liveBytes ≤ maxBytes ∧
                (s.recordReallocGrow oldReq rb.x1.toNat).liveAllocs ≤ maxAllocs⌝ ∗
              LiveSlabPool cfg γ pl
                ((s.recordReallocGrow oldReq rb.x1.toNat).liveBytes,
                 (s.recordReallocGrow oldReq rb.x1.toNat).liveAllocs))))
        refine Reaches.assert_pure
          (φ := rb.x0 = ptr ∧ ptr ≠ 0#64 ∧ bs.length ≤ oldReq ∧ oldReq ≤ rb.x1.toNat ∧
            1 ≤ oldReq ∧ 1 ≤ rb.x1.toNat ∧ rb.x1.toNat ≤ maxBytes ∧
            oldReq ≤ s.liveBytes ∧ 1 ≤ s.liveAllocs ∧
            (s.peakLiveBytes ≤ maxBytes ∧ s.liveBytes + rb.x1.toNat ≤ maxBytes ∧
              s.liveBytes + rb.x1.toNat - oldReq ≤ maxBytes) ∧
            (s.liveAllocs + 1 ≤ maxAllocs ∧ s.liveAllocs + 1 - 1 ≤ maxAllocs) ∧ True)
          (by sep_frame) fun ⟨hp, hne, hbs, hle, ho1, _, _, hlb, hla, ⟨_, _, hgrow⟩, _, _⟩ => ?_
        refine Reaches.assert_pure
          (φ := s.WellFormed ∧ s.liveBytes ≤ maxBytes ∧ s.liveAllocs ≤ maxAllocs)
          (by sep_frame) fun ⟨hwf, _, hlk⟩ => ?_
        have hfn := realloc_liveSlabPool_grow_sym_ok (cfg := cfg) (γ := γ) hpl deps
          (hctx := (Entails.rfl : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte))
          ptr bs oldReq (s.liveBytes, s.liveAllocs) hcfg
        have hcall := hfn rb 4960 hsp (Nat.le_refl _)
        refine Reaches.conseq ?_ ?_ hcall
        · dsimp only [reallocCustomSpec]
          refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
          exact pure_sepConj_intro_left ⟨hp, hne, hbs, ho1, hle, hlb, hla, by omega⟩ (by sep_frame)
        · intro pc
          dsimp only [reallocCustomSpec]
          refine sepConj_mono Entails.rfl (sepExists_mono fun rb' =>
            sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_)))
          refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
            (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_)))
          exact pure_sepConj_intro_left
            ⟨AllocState.wellFormed_recordReallocGrow hwf _ _,
              by dsimp [AllocState.recordReallocGrow]; omega,
              by dsimp [AllocState.recordReallocGrow]; omega⟩
            Entails.rfl
      exact fnSpecAt_of_abiCallOk hAbi }

/-! ## 3. Startup Initialization & `Arm64AllocBackend` Projections -/

/-- One-shot startup initialization from `.bss` + `physMem` + `vaSlotsAt .gib2` directly into a
    fresh `MallocngBudgetIface` at `AllocState.empty`. -/
theorem MallocngBudgetIface.init {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (brk0 : BitVec 64) (physInit slotsInit : Nat)
    (cfg : Pure.SlabPoolBounds := Pure.DEFAULT_SLAB_BOUNDS)
    (maxBytes : Nat := LIVE_SLAB_POOL_MAX_BYTES)
    (maxAllocs : Nat := LIVE_SLAB_POOL_MAX_BLOCKS)
    (hBytes : maxBytes ≤ LIVE_SLAB_POOL_MAX_BYTES := by decide)
    (hAllocs : maxAllocs ≤ LIVE_SLAB_POOL_MAX_BLOCKS := by decide)
    (hcfg : SlabPoolBoundsOk cfg := by first | exact default_slabPoolBoundsOk | (unfold SlabPoolBoundsOk; decide))
    (hmin : MMAP_MIN_ADDR ≤ brk0.toNat)
    (hbrk : brk0.toNat + 2 ^ 40 ≤ USER_VA_LIMIT)
    (hphys_lo : cfg.physInit ≤ physInit)
    (hphys_hi : physInit ≤ maxHeapPhysInit .gib2)
    (hslots_lo : cfg.slotsInit ≤ slotsInit) :
    (ErrnoOwn ∗
      MallocngGlobalsInit pl ∗
      brkOwn brk0 brk0 ∗
      physMem physInit ∗
      vaSlotsAt .gib2 slotsInit) ⊢
      |==> ∃ₛ iface : MallocngBudgetIface onExit pl,
        ⌜iface.Ctx = MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte ∧
          iface.maxBytes = maxBytes ∧ iface.maxAllocs = maxAllocs⌝ ∗
        iface.Heap AllocState.empty := by
  refine Entails.trans
    (liveSlabPool_init cfg pl brk0 physInit slotsInit hmin hbrk hphys_lo hphys_hi hslots_lo)
    (bupd_mono (sepExists_elim fun γ => ?_))
  let iface := mkMallocngBudgetIface hpl deps auxvPtr pairs randPtr rand16 secureByte γ
    cfg maxBytes maxAllocs hBytes hAllocs hcfg
  refine Entails.trans ?_ (sepExists_intro _ iface)
  refine pure_sepConj_intro_left ⟨rfl, rfl, rfl⟩ ?_
  exact pure_sepConj_intro_left ⟨AllocState.wellFormed_empty, Nat.zero_le _, Nat.zero_le _⟩ Entails.rfl

/-- View a `MallocngBudgetIface` directly as an `Arm64AllocBackend` under `.reclaiming iface.maxBytes`. -/
def MallocngBudgetIface.toArm64AllocBackend_reclaiming {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (iface : MallocngBudgetIface onExit pl) :
    Arm64AllocBackend onExit (.reclaiming iface.maxBytes) where
  Ctx := iface.Ctx
  ctx_pers := iface.ctx_pers
  Heap := iface.Heap
  Block := iface.Block
  maxReq := iface.maxBytes
  maxLiveAllocs := some iface.maxAllocs
  maxTotalOps := none
  mallocAddr := pl.symAddr "malloc"
  freeAddr := pl.symAddr "free"
  reallocAddr := pl.symAddr "realloc"
  mallocStackNeed := 4880
  freeStackNeed := 1680
  reallocStackNeed := 4960
  malloc_ok := iface.malloc_ok
  free_block_ok := iface.free_block_ok
  free_null_ok := iface.free_null_ok
  realloc_null_ok := iface.realloc_null_ok
  realloc_grow_ok := iface.realloc_grow_ok

@[simp] theorem MallocngBudgetIface.toArm64AllocBackend_reclaiming_heap
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (iface : MallocngBudgetIface onExit pl) :
    iface.toArm64AllocBackend_reclaiming.Heap = iface.Heap := by
  unfold MallocngBudgetIface.toArm64AllocBackend_reclaiming; rfl

@[simp] theorem MallocngBudgetIface.toArm64AllocBackend_reclaiming_ctx
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (iface : MallocngBudgetIface onExit pl) :
    iface.toArm64AllocBackend_reclaiming.Ctx = iface.Ctx := by
  unfold MallocngBudgetIface.toArm64AllocBackend_reclaiming; rfl

@[simp] theorem MallocngBudgetIface.toArm64AllocBackend_reclaiming_maxTotalOps
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (iface : MallocngBudgetIface onExit pl) :
    iface.toArm64AllocBackend_reclaiming.maxTotalOps = none := by
  unfold MallocngBudgetIface.toArm64AllocBackend_reclaiming; rfl

/-- View a `MallocngBudgetIface` as an `Arm64AllocBackend` under any stronger discipline `am`
    satisfying `am.Weaker (.reclaiming iface.maxBytes)` (including `.monotonic B` or `.reclaiming B`
    for any `B ≤ iface.maxBytes`). -/
def MallocngBudgetIface.toArm64AllocBackend_of_weaker {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (iface : MallocngBudgetIface onExit pl)
    {am : AllocModel} (hw : am.Weaker (.reclaiming iface.maxBytes)) :
    Arm64AllocBackend onExit am :=
  iface.toArm64AllocBackend_reclaiming.strengthen hw
    (by rw [iface.toArm64AllocBackend_reclaiming_heap]; exact iface.heap_wellFormed)

@[simp] theorem MallocngBudgetIface.toArm64AllocBackend_of_weaker_ctx
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (iface : MallocngBudgetIface onExit pl)
    {am : AllocModel} (hw : am.Weaker (.reclaiming iface.maxBytes)) :
    (iface.toArm64AllocBackend_of_weaker hw).Ctx = iface.Ctx := by
  unfold MallocngBudgetIface.toArm64AllocBackend_of_weaker
  exact (Arm64AllocBackend.strengthen_ctx _ _ _).trans iface.toArm64AllocBackend_reclaiming_ctx

/-- View a `MallocngBudgetIface` directly as an `Arm64AllocBackend` under `.monotonic iface.maxBytes`. -/
def MallocngBudgetIface.toArm64AllocBackend_monotonic {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (iface : MallocngBudgetIface onExit pl) :
    Arm64AllocBackend onExit (.monotonic iface.maxBytes) :=
  iface.toArm64AllocBackend_of_weaker (Nat.le_refl iface.maxBytes)

@[simp] theorem MallocngBudgetIface.toArm64AllocBackend_monotonic_ctx
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (iface : MallocngBudgetIface onExit pl) :
    iface.toArm64AllocBackend_monotonic.Ctx = iface.Ctx := by
  unfold MallocngBudgetIface.toArm64AllocBackend_monotonic
  exact iface.toArm64AllocBackend_of_weaker_ctx _

end

end VerifiedLibraries.Mallocng

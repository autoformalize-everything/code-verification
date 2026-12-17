/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.SlabPoolBase
public import VerifiedLibraries.Mallocng.Proofs.Realloc
public import VerifiedLibraries.Mallocng.Proofs.Calloc
import VerifiedLibraries.Mallocng.Proofs.CallocClear
import VerifiedLibraries.Mallocng.Proofs.CallocMmap
import VerifiedLibraries.Mallocng.Proofs.ShallowHelpers

/-!
# `.gib2` Zero-Ghost `LiveSlabPool` Allocator Contracts (`SlabPoolLive`)

Proves `SlabPoolBounds`-parametric C allocator contracts (`malloc`, `free`, `calloc`, `realloc`)
over the zero-`γTemp` `(liveBytes, liveBlocks)` pool `LiveSlabPool` (whose block token is
`SlabPoolBlock γ`):
1. `SlabCallocPlacement`, `liveSlabPoolAllocOk`, and `liveSlabPoolDeallocOk`,
2. `__libc_malloc_impl` / `malloc` and `__libc_free` / `free` on `LiveSlabPool`,
3. Zero-filled `calloc(nmemb, sz)` (`1 ≤ nmemb * sz ≤ CALLOC_ALLZEROP_ZERO_MAX`) and full-range
   `calloc(req, 1)` returning `ptsToUninit ptr req` on `LiveSlabPool`,
4. `__libc_realloc` / `realloc` growth on `LiveSlabPool`,
5. Fixed-request `malloc_liveSlabPool_req_ok` and `free_liveSlabPool_req_ok` wrappers.

Zero `RustStd` imports.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng

open VerifiedLibraries.Mallocng.ShallowHelpers

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.MuslRust

/-! ## 1. Placement & Live-Pool Transition Predicates -/

/-- Additive `calloc` + `__malloc_allzerop` placement side conditions (usable even when
    `aligned_alloc` / `posix_memalign` are garbage-collected by the linker). -/
structure SlabCallocPlacement (pl : LinkPlacement) : Prop where
  sym_calloc : pl.symAddr "calloc" = pl.atomAddr callocAtom.id := by decide
  sym_allzerop : pl.symAddr "__malloc_allzerop" = pl.atomAddr malloc_allzeropAtom.id := by decide
  ndef_allzerop : pl.undefWeak "__malloc_allzerop" = false := by decide
  ven_calloc_malloc : pl.veneerAt callocAtom.id 0x20 = none := by decide
  ven_calloc_memset1 : pl.veneerAt callocAtom.id 0x58 = none := by decide
  ven_calloc_allzerop : pl.veneerAt callocAtom.id 0xac = none := by decide
  ven_calloc_memset2 : pl.veneerAt callocAtom.id 0xdc = none := by decide

/-- Extract `SlabCallocPlacement pl` from `MallocngExtPlacement pl`. -/
theorem SlabCallocPlacement.ofExt {pl : LinkPlacement} (h : MallocngExtPlacement pl) :
    SlabCallocPlacement pl :=
  { sym_calloc := h.sym_calloc
    sym_allzerop := h.sym_allzerop
    ndef_allzerop := h.ndef_allzerop
    ven_calloc_malloc := h.ven_calloc_malloc
    ven_calloc_memset1 := h.ven_calloc_memset1
    ven_calloc_allzerop := h.ven_calloc_allzerop
    ven_calloc_memset2 := h.ven_calloc_memset2 }

/-- Pure live-pool allocation transition (`s.1 + req ≤ 128 MiB`, `s.2 + 1 ≤ 32`). -/
@[expose] def liveSlabPoolAllocOk (s : Nat × Nat) (req _align : Nat) (s' : Nat × Nat) : Prop :=
  s.1 + req ≤ LIVE_SLAB_POOL_MAX_BYTES ∧ s.2 + 1 ≤ LIVE_SLAB_POOL_MAX_BLOCKS ∧
  s' = (s.1 + req, s.2 + 1)

/-- Pure live-pool deallocation transition (`req ≤ s.1`, `1 ≤ s.2`). -/
@[expose] def liveSlabPoolDeallocOk (s : Nat × Nat) (req _align : Nat) (s' : Nat × Nat) : Prop :=
  req ≤ s.1 ∧ 1 ≤ s.2 ∧ s' = (s.1 - req, s.2 - 1)

private theorem slab_live_realloc_wrap_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement} {spec : AbiSpec}
    (hpl : MallocngPlacement pl)
    (hcode_wrap : ctx ⊢ CodeAtomLoaded reallocAtom pl)
    (hok : AbiCallOk onExit (pl.symAddr "__libc_realloc") ctx spec) :
    AbiCallOk onExit (pl.symAddr "realloc") ctx spec := by
  rw [hpl.sym_realloc]
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  have hpc : pl.atomAddr reallocAtom.id = pl.atomAddr reallocAtom.id + BitVec.ofNat 64 0 := by
    simp
  have htgt : pl.callTarget reallocAtom.id 0 (.sym "__libc_realloc" false) =
      pl.symAddr "__libc_realloc" := by
    rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hpl.ven_realloc]; rfl
  have hrel : relocSiteAt reallocAtom.relocs 0 =
      some { offset := 0, kind := .jump26, target := .sym "__libc_realloc" false, addend := 0 } := by
    decide
  rw [hpc]
  refine step_atom_tail_jump26 hcode_wrap hrel (by decide) (by decide) (by rfl)
    (by decide) (by decide) hsp (Nat.le_refl _) ?_
  rw [htgt]
  exact hok

/-! ## 2. `LiveSlabPool` `malloc` & `free` Contracts -/

theorem libc_malloc_liveSlabPool_sym_ok {cfg : Pure.SlabPoolBounds}
    {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt .gib2 onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (s : Nat × Nat)
    (hcfg : SlabPoolBoundsOk cfg := by first | exact default_slabPoolBoundsOk | (unfold SlabPoolBoundsOk; decide)) :
    AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocCustomSpec 4880
        (fun req =>
          ⌜1 ≤ req ∧ s.1 + req ≤ LIVE_SLAB_POOL_MAX_BYTES ∧ s.2 + 1 ≤ LIVE_SLAB_POOL_MAX_BLOCKS⌝ ∗
          LiveSlabPool cfg γ pl s)
        (fun req ptr =>
          ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
            ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
          ptsToUninit ptr req ∗
          SlabPoolBlock γ ptr req ∗
          LiveSlabPool cfg γ pl (s.1 + req, s.2 + 1))) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [mallocCustomSpec]
  let req := rb0.x0.toNat
  refine Reaches.assert_pure
    (φ := 1 ≤ req ∧ s.1 + req ≤ LIVE_SLAB_POOL_MAX_BYTES ∧ s.2 + 1 ≤ LIVE_SLAB_POOL_MAX_BLOCKS)
    (by sep_frame) fun ⟨hreq1, hlb_ok, hlk_ok⟩ => ?_
  have hlb280 : s.1 + req ≤ 280000000 := by unfold LIVE_SLAB_POOL_MAX_BYTES at hlb_ok; omega
  have hlk34 : s.2 + 1 ≤ 34 := by unfold LIVE_SLAB_POOL_MAX_BLOCKS at hlk_ok; omega
  have hreg2 : req ≤ Pure.SLAB_REGIME2_MAX_REQ := by
    unfold LIVE_SLAB_POOL_MAX_BYTES at hlb_ok; unfold Pure.SLAB_REGIME2_MAX_REQ; omega
  rw [LiveSlabPool_eq_exists_heap]
  conv => lhs; simp only [sepExists_sepConj_right]
  refine Reaches.exists_left fun bb => Reaches.exists_left fun bk => ?_
  refine Reaches.assert_pure
    (φ := bb ≤ 280000000 ∧ bk ≤ 106 ∧
      s.1 ≤ LIVE_SLAB_POOL_MAX_BYTES ∧ s.2 ≤ LIVE_SLAB_POOL_MAX_BLOCKS)
    (by sep_frame) fun ⟨hbb, hbk, _, _⟩ => ?_
  refine Reaches.assert_pure
    (φ := req ≤ 2 ^ 30 ∧ req ≤ Pure.MAX_MALLOC_REQ)
    (by
      refine Entails.trans
        (show _ ⊢ MallocngHeapPAt .gib2 (LiveSlabPoolStatePred cfg bb bk s.1 s.2) γ pl 0 0 by sep_frame) ?_
      unfold MallocngHeapPAt
      refine sepExists_elim fun _ => sepExists_elim fun _ =>
        sepExists_elim fun _ => sepExists_elim fun _ => ?_
      refine pure_sepConj_elim_left fun ⟨_, _, hP⟩ => ?_
      obtain ⟨h1g, hreq_hi, _, _, _, _, _⟩ :=
        (liveSlabPoolStateInv_pre_call_headroom_of_cfg hcfg hP).1 req hreg2
      exact pure_intro ⟨h1g, hreq_hi⟩)
    fun ⟨hreq_1g, hreq_hi⟩ => ?_
  let pa0 := Pure.mallocPhysCost req
  let sa0 := Pure.mallocSlotsCost req
  let P := LiveSlabPoolStatePred cfg bb bk s.1 s.2
  let Q := LiveSlabPoolStatePred cfg bb bk (s.1 + req) (s.2 + 1)
  have hmmap_cap : maxMmapSlotReqAt .gib2 = 2 ^ 31 - 4096 := rfl
  have hcall := libc_malloc_impl_req_id_pq_sym_ok
    (P := P) (Q := Q) (γ := γ) hpl deps hctx req pa0 sa0
    (fun st0 st'' allocId pe0 se0 physRem slotsRem hr1 hlt _ _ _ _ hP0 hstep => by
      obtain ⟨hinv'', _, _, _, _, _,
        sc, gPos, stMid, hgPos, off, haid_mid, hsc48, hchoice, hpostOk, hextra, _, _, hstOut⟩ := hstep
      have ⟨hpb_rem, hsb_rem, _⟩ := hextra.2.2.2.2.2.2
      have hneed_p := Pure.allocSlotPhysNeed_le_mallocPhysCost hr1 hlt hsc48 hchoice.to_or
      have hneed_s := Pure.allocSlotSlotsNeed_le_mallocSlotsCost sc req hlt
      have hP_open : Pure.LiveSlabPoolStateInv cfg bb bk s.1 s.2 st0 (pa0 + pe0) 0 (sa0 + se0) 0 :=
        { hP0 with
          phys_conserved := by have := hP0.phys_conserved; omega
          slots_conserved := by have := hP0.slots_conserved; omega }
      have hQ0 := Pure.LiveSlabPoolStateInv_alloc_slotted
        hP_open hlb280 hlk34 hlt hsc48 hinv''
        haid_mid hgPos hpostOk hextra.1 hextra.2.2.2.2.2.2.2.2.2 hstOut
      exact { hQ0 with
        phys_conserved := by dsimp only [pa0] at hQ0 ⊢; have := hQ0.phys_conserved; omega
        slots_conserved := by dsimp only [sa0] at hQ0 ⊢; have := hQ0.slots_conserved; omega })
    (fun st0 st' newG pe0 se0 physRem slotsRem hge _ hpcost hscost _ _ hP0 hstep => by
      obtain ⟨_, hpool', _, _, _, _⟩ := Mmap63OpenStepAt.poolStructInv hP0.pool_inv hstep
      obtain ⟨hinv', _, _, _, _, _, hsc63, _, hmp_eq, hpb_eq, ⟨off, hsl⟩, hgrps, _, _, hout⟩ := hstep
      have hpg_eq : Process.pageAlignUp (req + 20) = Arm64.pageAlignUp (req + 20) := rfl
      have hcost_p : Pure.mallocPhysCost req = Arm64.pageAlignUp (req + 20) + 16384 := by
        unfold Pure.mallocPhysCost; simp only [Nat.not_lt.mpr hge, ↓reduceIte]; rfl
      have hcost_s : Pure.mallocSlotsCost req = 12 := by
        unfold Pure.mallocSlotsCost; simp only [Nat.not_lt.mpr hge, ↓reduceIte]
      have hmp_pos : 0 < newG.mapPages := by
        rw [hmp_eq]; unfold Arm64.pageAlignUp PAGE_SIZE; omega
      have hma_cases :
          (st'.metaAreas.length = st0.metaAreas.length ∧
            physRem = (pa0 + pe0) - Process.pageAlignUp (req + 20) ∧ slotsRem = (sa0 + se0) - 2) ∨
          (st0.freeMetaRing = [] ∧ st0.availMetaCount = 0 ∧
            st'.metaAreas.length = st0.metaAreas.length + 1 ∧
            (pa0 + pe0) - Process.pageAlignUp (req + 20) - 4096 ≤ physRem ∧ (sa0 + se0) - 4 ≤ slotsRem) := by
        rw [hpg_eq]
        rcases hout with ⟨_, hma, _, hrp, hrs⟩ | ⟨_, hfmr, havc, hma, _, _, hrp, _, hrs, _⟩
        · exact Or.inl ⟨hma, hrp, hrs⟩
        · exact Or.inr ⟨hfmr, havc, hma, hrp, hrs⟩
      have hP_open : Pure.LiveSlabPoolStateInv cfg bb bk s.1 s.2 st0 (pa0 + pe0) 0 (sa0 + se0) 0 :=
        { hP0 with
          phys_conserved := by have := hP0.phys_conserved; omega
          slots_conserved := by have := hP0.slots_conserved; omega }
      have hQ0 := Pure.LiveSlabPoolStateInv_alloc_mmap63
        hP_open hlb280 hlk34 hge
        (by rw [hpg_eq]; rw [hcost_p] at hpcost; omega)
        (by rw [hcost_s] at hscost; omega)
        hinv' hpool' hsc63 hmp_pos (hpg_eq ▸ hpb_eq) hsl hgrps hma_cases
      have hrem_le : pa0 - Pure.mallocPhysCost req ≤ physRem ∧
          sa0 - Pure.mallocSlotsCost req ≤ slotsRem := by
        rcases hout with ⟨_, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, hpb_lo, _, hsb_lo, _⟩ <;> omega
      exact { hQ0 with
        phys_conserved := by have := hQ0.phys_conserved; omega
        slots_conserved := by have := hQ0.slots_conserved; omega })
    (by omega)
    rb0 4880 hsp0 (Nat.le_refl _)
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hcall)
  · have hrebud : MallocngHeapPAt .gib2 P γ pl 0 0 ⊢ MallocngHeapPAt .gib2 P γ pl pa0 sa0 :=
      MallocngHeapPAt_rebudget fun st pe1 se1 _ hP => by
        obtain ⟨_, _, _, hm_p, hm_s, hrc_p, hrc_s⟩ :=
          (liveSlabPoolStateInv_pre_call_headroom_of_cfg hcfg hP).1 req hreg2
        exact ⟨pe1 - pa0, se1 - sa0, by dsimp only [pa0]; omega, by dsimp only [sa0]; omega,
          { hP with
            phys_conserved := by dsimp only [pa0]; have := hP.phys_conserved; omega
            slots_conserved := by dsimp only [sa0]; have := hP.slots_conserved; omega }⟩
    dsimp only [mallocReqStepSpec, mallocNonOomSpec]
    have hp_m : rb0.x0.toNat = req ∧ 1 ≤ req ∧ req ≤ Pure.MAX_MALLOC_REQ ∧
        Pure.mallocPhysCost req ≤ pa0 ∧ Pure.mallocSlotsCost req ≤ sa0 :=
      ⟨rfl, hreq1, hreq_hi, Nat.le_refl _, Nat.le_refl _⟩
    refine Entails.trans
      (stepPull_free (A := MallocngHeapPAt .gib2 P γ pl 0 0) (B := emp)
        (by sep_frame; exact Entails.rfl) (by sep_frame; exact Entails.rfl)) ?_
    refine Entails.trans (sepConj_mono hrebud Entails.rfl) ?_
    sep_frame
  · intro _
    refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [mallocReqStepSpec, mallocNonOomSpec, SlabPoolBlock]
    have hheap' : MallocngHeapPAt .gib2 Q γ pl
        (pa0 - Pure.mallocPhysCost req) (sa0 - Pure.mallocSlotsCost req) ⊢
        MallocngHeapPAt .gib2 Q γ pl 0 0 :=
      MallocngHeapPAt_mono (LiveSlabPoolStatePred_shiftMono cfg _ _ _ _) (Nat.zero_le _) (Nat.zero_le _)
    rw [LiveSlabPool_eq_exists_heap]
    refine pure_sepConj_elim_left fun hp_out => pure_sepConj_intro_left hp_out ?_
    refine sepConj_mono_right _ (sepConj_mono (pure_sepConj_intro_left ⟨hreq1, hreq_hi⟩ Entails.rfl) ?_)
    refine Entails.trans hheap' ?_
    refine Entails.trans ?_ (sepExists_intro _ bb)
    refine Entails.trans ?_ (sepExists_intro _ bk)
    exact pure_sepConj_intro_left ⟨hbb, hbk, hlb_ok, hlk_ok⟩ Entails.rfl

theorem malloc_liveSlabPool_sym_ok {cfg : Pure.SlabPoolBounds}
    {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt .gib2 onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (s : Nat × Nat)
    (hcfg : SlabPoolBoundsOk cfg := by first | exact default_slabPoolBoundsOk | (unfold SlabPoolBoundsOk; decide)) :
    AbiCallOk onExit (pl.symAddr "malloc") ctx
      (mallocCustomSpec 4880
        (fun req =>
          ⌜1 ≤ req ∧ s.1 + req ≤ LIVE_SLAB_POOL_MAX_BYTES ∧ s.2 + 1 ≤ LIVE_SLAB_POOL_MAX_BLOCKS⌝ ∗
          LiveSlabPool cfg γ pl s)
        (fun req ptr =>
          ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
            ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
          ptsToUninit ptr req ∗
          SlabPoolBlock γ ptr req ∗
          LiveSlabPool cfg γ pl (s.1 + req, s.2 + 1))) :=
  malloc_wrap_sym_ok hpl (Entails.trans hctx (sepConj_elim_left _ _))
    (libc_malloc_liveSlabPool_sym_ok hpl deps hctx s hcfg)

theorem libc_free_liveSlabPool_sym_ok {cfg : Pure.SlabPoolBounds}
    {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt .gib2 onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (ptr : BitVec 64) (req : Nat) (s : Nat × Nat) :
    AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeCustomSpec 1680
        (fun p => ⌜p = ptr ∧ req ≤ s.1 ∧ 1 ≤ s.2⌝ ∗
          ptsToUninit ptr req ∗ SlabPoolBlock γ ptr req ∗ LiveSlabPool cfg γ pl s)
        (fun _ => LiveSlabPool cfg γ pl (s.1 - req, s.2 - 1))) := by
  have hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hdeps_ctx : ctx ⊢ deps.Ctx :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] :=
    Entails.trans (Entails.trans hctx (by unfold MallocngCodeRodataCtx MallocngLibcAuxvCtx; sep_frame))
      need_locks_zero_of_libcCtx
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [freeCustomSpec]
  have hblk_m : SlabPoolBlock γ ptr req ⊢ ⌜ptr ≠ 0#64⌝ ∗ MallocngBlock γ ptr req :=
    Entails.trans (slabPoolBlock_nonnull_bounds γ ptr req)
      (pure_sepConj_elim_left fun ⟨hnz, _, _, _, _⟩ =>
        pure_sepConj_intro_left hnz (sepConj_elim_right _ _))
  refine Reaches.mono_pre
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono hblk_m Entails.rfl)))))) ?_
  refine Reaches.assert_pure (φ := rb0.x0 = ptr ∧ req ≤ s.1 ∧ 1 ≤ s.2)
    (by sep_frame) fun ⟨hx0, hreq_le, hs2_pos⟩ => ?_
  refine Reaches.assert_pure (φ := ptr ≠ 0#64) (by sep_frame) fun hptr_nz => ?_
  rw [LiveSlabPool_eq_exists_heap]
  conv => lhs; simp only [sepExists_sepConj_right]
  refine Reaches.exists_left fun bb => Reaches.exists_left fun bk => ?_
  refine Reaches.assert_pure
    (φ := bb ≤ 280000000 ∧ bk ≤ 106 ∧
      s.1 ≤ LIVE_SLAB_POOL_MAX_BYTES ∧ s.2 ≤ LIVE_SLAB_POOL_MAX_BLOCKS)
    (by sep_frame) fun ⟨hbb, hbk, hs1_le, hs2_le⟩ => ?_
  have hstep := libc_free_block_pq_sym_ok_at (vg := .gib2)
    (P := LiveSlabPoolStatePred cfg bb bk s.1 s.2)
    (Q := LiveSlabPoolStatePred cfg bb bk (s.1 - req) (s.2 - 1))
    (γ := γ) hpl deps hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx ptr req 0 0
    (fun st st2 pe se gPos idx allocId off unmapPages hgPos hidx _hinv _hcap hP hsl _hptr hpost => by
      simpa [LiveSlabPoolStatePred] using Pure.LiveSlabPoolStateInv_free
        hP hreq_le hs2_pos hgPos hidx hsl hpost.inv (hpost.pool_inv hP.pool_inv)
        hpost.allocTable_eq hpost.meta_next.1 hpost.phys_sum hpost.mapped_count_eq
        hpost.mmap_and_refund.2 (groupsSubPreserved_to_pure hpost.vac_counts_sub.2))
    rb0 1680 hsp0 (Nat.le_refl _)
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hstep)
  · dsimp only [freeBlockStepSpec, freeBlockBudgetSpec]
    have hp_in : rb0.x0 = ptr ∧ ptr ≠ 0#64 := ⟨hx0, hptr_nz⟩
    sep_frame
  · intro _
    refine sepConj_mono_right _ (sepExists_mono fun _ => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [freeBlockStepSpec, freeBlockBudgetSpec]
    rw [LiveSlabPool_eq_exists_heap]
    refine Entails.trans
      (MallocngHeapPAt_mono (LiveSlabPoolStatePred_shiftMono cfg bb bk _ _)
        (Nat.zero_le _) (Nat.zero_le _)) ?_
    refine Entails.trans ?_ (sepExists_intro _ bb)
    refine Entails.trans ?_ (sepExists_intro _ bk)
    exact pure_sepConj_intro_left ⟨hbb, hbk, by omega, by omega⟩ Entails.rfl

theorem free_liveSlabPool_sym_ok {cfg : Pure.SlabPoolBounds}
    {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt .gib2 onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (ptr : BitVec 64) (req : Nat) (s : Nat × Nat) :
    AbiCallOk onExit (pl.symAddr "free") ctx
      (freeCustomSpec 1680
        (fun p => ⌜p = ptr ∧ req ≤ s.1 ∧ 1 ≤ s.2⌝ ∗
          ptsToUninit ptr req ∗ SlabPoolBlock γ ptr req ∗ LiveSlabPool cfg γ pl s)
        (fun _ => LiveSlabPool cfg γ pl (s.1 - req, s.2 - 1))) := by
  have hcode_wrap : ctx ⊢ CodeAtomLoaded freeAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  exact free_wrap_sym_ok hpl hcode_wrap
    (libc_free_liveSlabPool_sym_ok hpl deps hctx ptr req s)

/-! ## 3. `LiveSlabPool` `calloc` Contracts (Full-Range Zero-Filled, Legacy `≤ 10,908` B, & Full-Range Uninit) -/

/-- Full-range zero-filled `calloc(nmemb, sz)` over `LiveSlabPool cfg`
    (`1 ≤ nmemb * sz`, `s.1 + nmemb * sz ≤ LIVE_SLAB_POOL_MAX_BYTES`) when linked with strong
    `malloc_allzeropAtom`. -/
theorem calloc_liveSlabPool_zeroed_sym_ok {cfg : Pure.SlabPoolBounds}
    {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl_m : MallocngPlacement pl) (hpl_ext : MallocngExtPlacement pl)
    (deps : MallocngDepsIfaceAt .gib2 onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx_m : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_calloc : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hcode_allzerop : ctx ⊢ CodeAtomLoaded malloc_allzeropAtom pl)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (s : Nat × Nat)
    (hcfg : SlabPoolBoundsOk cfg := by first | exact default_slabPoolBoundsOk | (unfold SlabPoolBoundsOk; decide)) :
    AbiCallOk onExit (pl.symAddr "calloc") ctx
      (slabCallocCustomSpec 4928
        (fun nmemb sz =>
          let total := nmemb * sz
          ⌜1 ≤ total ∧
            s.1 + total ≤ LIVE_SLAB_POOL_MAX_BYTES ∧ s.2 + 1 ≤ LIVE_SLAB_POOL_MAX_BLOCKS⌝ ∗
          LiveSlabPool cfg γ pl s)
        (fun nmemb sz ptr =>
          let total := nmemb * sz
          ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
            ptr.toNat + total ≤ USER_VA_LIMIT ∧ ptr.toNat + total ≤ 2 ^ 64⌝ ∗
          ptsTo ptr .full (List.replicate total 0#8) ∗
          SlabPoolBlock γ ptr total ∗
          LiveSlabPool cfg γ pl (s.1 + total, s.2 + 1))) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [slabCallocCustomSpec]
  let total := rb0.x0.toNat * rb0.x1.toNat
  refine Reaches.assert_pure
    (φ := 1 ≤ total ∧
      s.1 + total ≤ LIVE_SLAB_POOL_MAX_BYTES ∧ s.2 + 1 ≤ LIVE_SLAB_POOL_MAX_BLOCKS)
    (by sep_frame) fun ⟨h1, hlb_ok, hlk_ok⟩ => ?_
  have hlb280 : s.1 + total ≤ 280000000 := by unfold LIVE_SLAB_POOL_MAX_BYTES at hlb_ok; omega
  have hlk34 : s.2 + 1 ≤ 34 := by unfold LIVE_SLAB_POOL_MAX_BLOCKS at hlk_ok; omega
  have hreg2 : total ≤ Pure.SLAB_REGIME2_MAX_REQ := by
    unfold LIVE_SLAB_POOL_MAX_BYTES at hlb_ok; unfold Pure.SLAB_REGIME2_MAX_REQ; omega
  have hmax_req : total ≤ Pure.MAX_MALLOC_REQ := by
    unfold LIVE_SLAB_POOL_MAX_BYTES at hlb_ok; dsimp [Pure.MAX_MALLOC_REQ]; omega
  rw [LiveSlabPool_eq_exists_heap]
  conv => lhs; simp only [sepExists_sepConj_right]
  refine Reaches.exists_left fun bb => Reaches.exists_left fun bk => ?_
  refine Reaches.assert_pure
    (φ := bb ≤ 280000000 ∧ bk ≤ 106 ∧
      s.1 ≤ LIVE_SLAB_POOL_MAX_BYTES ∧ s.2 ≤ LIVE_SLAB_POOL_MAX_BLOCKS)
    (by sep_frame) fun ⟨hbb, hbk, _, _⟩ => ?_
  conv => lhs; unfold MallocngHeapPAt; simp only [sepExists_sepConj_right]
  refine Reaches.exists_left fun st => Reaches.exists_left fun pe =>
    Reaches.exists_left fun se => Reaches.exists_left fun retiredIds => ?_
  refine Reaches.assert_pure
    (φ := Pure.MallocngStateInv st ∧
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        0 + pe ≤ maxHeapPhysInit .gib2 ∧
      LiveSlabPoolStatePred cfg bb bk s.1 s.2 st 0 pe 0 se)
    (by sep_frame) fun ⟨hinv, hcap, hP⟩ => ?_
  obtain ⟨_, _, hle_slot, hm_p, hm_s, hrc_p, hrc_s⟩ :=
    (liveSlabPoolStateInv_pre_call_headroom_of_cfg hcfg hP).1 total hreg2
  have hP_open : Pure.LiveSlabPoolStateInv cfg bb bk s.1 s.2 st pe 0 se 0 :=
    { hP with
      phys_conserved := by have := hP.phys_conserved; omega
      slots_conserved := by have := hP.slots_conserved; omega }
  by_cases hlt_thr : total < Pure.MMAP_THRESHOLD
  · have hopen := calloc_slotted_open_id_sym_ok_at (vg := .gib2) (γ := γ)
      hpl_m hpl_ext deps hctx_m hcode_calloc hcode_allzerop hmemset st retiredIds pe se
      rb0 4928 hsp0 (Nat.le_refl _)
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hopen)
    · dsimp only [callocSlottedOpenIdSpecAt]
      unfold mmapOpenHeapSepAt allocMetaStateSepAt
      simp only [Nat.zero_add]
      have hp_in : 1 ≤ total ∧ total < Pure.MMAP_THRESHOLD ∧ Pure.MallocngStateInv st ∧
          Pure.mallocPhysCost total ≤ pe ∧ Pure.mallocSlotsCost total ≤ se ∧
          4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
            pe ≤ maxHeapPhysInit .gib2 ∧
          metaShiftGuardAt .gib2 st 25 :=
        ⟨h1, hlt_thr, hinv, by omega, by omega, by omega, trivial⟩
      sep_frame
    · intro _
      refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      dsimp only [callocSlottedOpenIdSpecAt, callocOpenIdSpecAt, SlabPoolBlock]
      refine sepExists_elim fun allocId => sepExists_elim fun st'' =>
        sepExists_elim fun physRem => sepExists_elim fun slotsRem => ?_
      refine pure_sepConj_elim_left fun ⟨hnz, h16, hva, h64, hstep⟩ => ?_
      obtain ⟨hinv'', hcap'', _, _, _, _,
        sc, gPos, stMid, hgPos, off, haid_mid, hsc48, hchoice, hpostOk, hextra, _, _, hstOut⟩ := hstep
      have hQ'' := (Pure.LiveSlabPoolStateInv_alloc_slotted
        hP_open hlb280 hlk34 hlt_thr hsc48 hinv''
        haid_mid hgPos hpostOk hextra.1 hextra.2.2.2.2.2.2.2.2.2 hstOut).rebudget_zero
      have hheap : mmapOpenHeapSepAt .gib2 γ pl st'' retiredIds physRem slotsRem ⊢
          MallocngHeapPAt .gib2 (LiveSlabPoolStatePred cfg bb bk (s.1 + total) (s.2 + 1)) γ pl 0 0 := by
        have hp0 : 0 + physRem = physRem := Nat.zero_add _
        have hs0 : 0 + slotsRem = slotsRem := Nat.zero_add _
        rw [← hp0, ← hs0]
        exact mmapOpenHeapSepAt_to_heapPAt hinv'' (by omega) hQ''
      rw [LiveSlabPool_eq_exists_heap]
      refine pure_sepConj_intro_left ⟨hnz, h16, hva, h64⟩ ?_
      refine sepConj_mono_right _ (sepConj_mono
        (pure_sepConj_intro_left ⟨h1, hmax_req⟩ MallocngBlockWithId_to_block) ?_)
      refine Entails.trans hheap ?_
      refine Entails.trans ?_ (sepExists_intro _ bb)
      refine Entails.trans ?_ (sepExists_intro _ bk)
      exact pure_sepConj_intro_left ⟨hbb, hbk, hlb_ok, hlk_ok⟩ Entails.rfl
  · have hge : Pure.MMAP_THRESHOLD ≤ total := Nat.le_of_not_lt hlt_thr
    have hopen := calloc_mmap63_open_id_sym_ok_at (vg := .gib2) (γ := γ)
      hpl_m hpl_ext deps hctx_m hcode_calloc hcode_allzerop st retiredIds pe se
      rb0 4928 hsp0 (Nat.le_refl _)
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hopen)
    · dsimp only [callocMmap63OpenIdSpecAt]
      unfold mmapOpenHeapSepAt allocMetaStateSepAt
      simp only [Nat.zero_add]
      have hmax_b : total ≤ maxMmapSlotReqAtBudget .gib2 se := by
        rw [maxMmapSlotReqAtBudget_gib2]
        omega
      have hp_in : Pure.MMAP_THRESHOLD ≤ total ∧ total ≤ maxMmapSlotReqAtBudget .gib2 se ∧
          Pure.MallocngStateInv st ∧ Pure.mallocPhysCost total ≤ pe ∧
          Pure.mallocSlotsCost total ≤ se ∧
          4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
            pe ≤ maxHeapPhysInit .gib2 ∧
          metaShiftGuardAt .gib2 st 0 :=
        ⟨hge, hmax_b, hinv, by omega, by omega, by omega, trivial⟩
      sep_frame
    · intro _
      refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      dsimp only [callocMmap63OpenIdSpecAt, SlabPoolBlock]
      refine sepExists_elim fun st' => sepExists_elim fun newG =>
        sepExists_elim fun physRem => sepExists_elim fun slotsRem => ?_
      refine pure_sepConj_elim_left fun ⟨hnz, h16, hva, h64, hstep⟩ => ?_
      obtain ⟨_, hpool', _, _, _, _⟩ := Mmap63OpenStepAt.poolStructInv hP_open.pool_inv hstep
      obtain ⟨hinv', hcap', _, _, _, _, hsc63, _, hmp_eq, hpb_eq, ⟨off, hsl⟩, hgrps, _, _, hout⟩ := hstep
      have hpg_eq : Process.pageAlignUp (total + 20) = Arm64.pageAlignUp (total + 20) := rfl
      have hcost_p : Pure.mallocPhysCost total = Arm64.pageAlignUp (total + 20) + 16384 := by
        unfold Pure.mallocPhysCost; simp only [Nat.not_lt.mpr hge, ↓reduceIte]; rfl
      have hcost_s : Pure.mallocSlotsCost total = 12 := by
        unfold Pure.mallocSlotsCost; simp only [Nat.not_lt.mpr hge, ↓reduceIte]
      have hmp_pos : 0 < newG.mapPages := by
        rw [hmp_eq]; unfold Arm64.pageAlignUp PAGE_SIZE; omega
      have hma_cases :
          (st'.metaAreas.length = st.metaAreas.length ∧
            physRem = pe - Process.pageAlignUp (total + 20) ∧ slotsRem = se - 2) ∨
          (st.freeMetaRing = [] ∧ st.availMetaCount = 0 ∧
            st'.metaAreas.length = st.metaAreas.length + 1 ∧
            pe - Process.pageAlignUp (total + 20) - 4096 ≤ physRem ∧ se - 4 ≤ slotsRem) := by
        rw [hpg_eq]
        rcases hout with ⟨_, hma, _, hrp, hrs⟩ | ⟨_, hfmr, havc, hma, _, _, hrp, _, hrs, _⟩
        · exact Or.inl ⟨hma, hrp, hrs⟩
        · exact Or.inr ⟨hfmr, havc, hma, hrp, hrs⟩
      have hQ' := (Pure.LiveSlabPoolStateInv_alloc_mmap63
        hP_open hlb280 hlk34 hge (by rw [hpg_eq]; omega) (by omega)
        hinv' hpool' hsc63 hmp_pos (hpg_eq ▸ hpb_eq) hsl hgrps hma_cases).rebudget_zero
      have hheap : mmapOpenHeapSepAt .gib2 γ pl st' retiredIds physRem slotsRem ⊢
          MallocngHeapPAt .gib2 (LiveSlabPoolStatePred cfg bb bk (s.1 + total) (s.2 + 1)) γ pl 0 0 := by
        have hp0 : 0 + physRem = physRem := Nat.zero_add _
        have hs0 : 0 + slotsRem = slotsRem := Nat.zero_add _
        rw [← hp0, ← hs0]
        exact mmapOpenHeapSepAt_to_heapPAt hinv' (by omega) hQ'
      rw [LiveSlabPool_eq_exists_heap]
      refine pure_sepConj_intro_left ⟨hnz, h16, hva, h64⟩ ?_
      refine sepConj_mono_right _ (sepConj_mono
        (pure_sepConj_intro_left ⟨h1, hmax_req⟩ MallocngBlockWithId_to_block) ?_)
      refine Entails.trans hheap ?_
      refine Entails.trans ?_ (sepExists_intro _ bb)
      refine Entails.trans ?_ (sepExists_intro _ bk)
      exact pure_sepConj_intro_left ⟨hbb, hbk, hlb_ok, hlk_ok⟩ Entails.rfl

/-- Zero-filled `calloc(nmemb, sz)` over `LiveSlabPool cfg` for `1 ≤ nmemb * sz ≤ CALLOC_ALLZEROP_ZERO_MAX`
    (`10,908` B) when linked with strong `malloc_allzeropAtom`. -/
theorem calloc_liveSlabPool_zeroed_le10908_sym_ok {cfg : Pure.SlabPoolBounds}
    {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl_m : MallocngPlacement pl) (hpl_ext : MallocngExtPlacement pl)
    (deps : MallocngDepsIfaceAt .gib2 onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx_m : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_calloc : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hcode_allzerop : ctx ⊢ CodeAtomLoaded malloc_allzeropAtom pl)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (s : Nat × Nat)
    (hcfg : SlabPoolBoundsOk cfg := by first | exact default_slabPoolBoundsOk | (unfold SlabPoolBoundsOk; decide)) :
    AbiCallOk onExit (pl.symAddr "calloc") ctx
      (slabCallocCustomSpec 4928
        (fun nmemb sz =>
          let total := nmemb * sz
          ⌜1 ≤ total ∧ total ≤ CALLOC_ALLZEROP_ZERO_MAX ∧
            s.1 + total ≤ LIVE_SLAB_POOL_MAX_BYTES ∧ s.2 + 1 ≤ LIVE_SLAB_POOL_MAX_BLOCKS⌝ ∗
          LiveSlabPool cfg γ pl s)
        (fun nmemb sz ptr =>
          let total := nmemb * sz
          ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
            ptr.toNat + total ≤ USER_VA_LIMIT ∧ ptr.toNat + total ≤ 2 ^ 64⌝ ∗
          ptsTo ptr .full (List.replicate total 0#8) ∗
          SlabPoolBlock γ ptr total ∗
          LiveSlabPool cfg γ pl (s.1 + total, s.2 + 1))) := by
  have hfull := calloc_liveSlabPool_zeroed_sym_ok (γ := γ)
    hpl_m hpl_ext deps hctx_m hcode_calloc hcode_allzerop hmemset s hcfg
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  refine Reaches.mono_pre ?_ (hfull rb0 4928 hsp0 (Nat.le_refl _))
  dsimp only [slabCallocCustomSpec]
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
  exact pure_sepConj_elim_left fun ⟨h1, _, hlb, hlk⟩ =>
    pure_sepConj_intro_left ⟨h1, hlb, hlk⟩ Entails.rfl

open ProofLib.V4 ProofLib.Arm64.V4 in
/-- Full-range `calloc(req, 1)` over `LiveSlabPool cfg` (`1 ≤ req`, `s.1 + req ≤ 128 MiB`) returning
    `ptsToUninit ptr req` when linked with strong `malloc_allzeropAtom`. -/
theorem calloc_liveSlabPool_uninit_sym_ok {cfg : Pure.SlabPoolBounds}
    {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl_cal : SlabCallocPlacement pl) (hpl_m : MallocngPlacement pl)
    (deps : MallocngDepsIfaceAt .gib2 onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hcode_calloc : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hcode_allzerop : ctx ⊢ CodeAtomLoaded malloc_allzeropAtom pl)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hctx_m : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (s : Nat × Nat)
    (hcfg : SlabPoolBoundsOk cfg := by first | exact default_slabPoolBoundsOk | (unfold SlabPoolBoundsOk; decide)) :
    AbiCallOk onExit (pl.symAddr "calloc") ctx
      (slabCallocCustomSpec 4928
        (fun req sz =>
          ⌜sz = 1 ∧ 1 ≤ req ∧ s.1 + req ≤ LIVE_SLAB_POOL_MAX_BYTES ∧
            s.2 + 1 ≤ LIVE_SLAB_POOL_MAX_BLOCKS⌝ ∗
          LiveSlabPool cfg γ pl s)
        (fun req _ ptr =>
          ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
            ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
          ptsToUninit ptr req ∗
          SlabPoolBlock γ ptr req ∗
          LiveSlabPool cfg γ pl (s.1 + req, s.2 + 1))) := by
  rw [hpl_cal.sym_calloc]
  have hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl :=
    Entails.trans hctx_m (by unfold MallocngCodeRodataCtx; sep_frame)
  have hmalloc := malloc_liveSlabPool_sym_ok (cfg := cfg) (γ := γ) hpl_m deps hctx_m s hcfg
  let mAbi : AbiSpec :=
    mallocCustomSpec 4880
      (fun req =>
        ⌜1 ≤ req ∧ s.1 + req ≤ LIVE_SLAB_POOL_MAX_BYTES ∧ s.2 + 1 ≤ LIVE_SLAB_POOL_MAX_BLOCKS⌝ ∗
        LiveSlabPool cfg γ pl s)
      (fun req ptr =>
        ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
          ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
        ptsToUninit ptr req ∗
        SlabPoolBlock γ ptr req ∗
        LiveSlabPool cfg γ pl (s.1 + req, s.2 + 1))
  let mSpec : V4CallSpec SepProp := abi1ToV4Spec mAbi
  have hm_fn : ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.symAddr "malloc")
      (V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 1 1 4880 .sysv) mSpec) :=
    fnSpecAt_abi1ToV4Spec (stackNeed := 4880) (Nat.le_refl _)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hmalloc
  let azCalls : V4CallSpec SepProp → Prop := fun spec =>
    ∃ (st : Pure.MallocngState) (retiredIds : List Nat) (allocId : Nat)
      (ptr : BitVec 64) (req pe se : Nat),
      spec = abi1ToV4Spec (mallocAllzeropOpenSpecAt .gib2 γ pl st retiredIds allocId ptr req pe se)
  have hLiveDup : LiveSlabPool cfg γ pl s ⊢
      ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ LiveSlabPool cfg γ pl s := by
    rw [LiveSlabPool_eq_exists_heap]
    refine sepExists_elim fun bb => sepExists_elim fun bk =>
      pure_sepConj_elim_left fun hbb => ?_
    unfold MallocngHeapPAt
    refine sepExists_elim fun st => sepExists_elim fun pe =>
      sepExists_elim fun se => sepExists_elim fun retiredIds =>
      pure_sepConj_elim_left fun hmeta => ?_
    refine Entails.trans
      (by sep_perm : _ ⊢ ErrnoOwn ∗
        (ghostNatMapAuth γ st.allocTable ∗
          sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
          mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
          ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
          ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
          brkOwn st.brkStart st.brkCur ∗
          protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
          sepList (metaAreaSep st.secret) st.metaAreas ∗
          sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
          physMem (0 + pe) ∗ vaSlotsAt .gib2 (0 + se) ∗
          sepList (groupSepAt .gib2) st.groups)) ?_
    refine Entails.trans (sepConj_mono_left _ errnoOwn_dup_tpidr) ?_
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun tp => Entails.trans ?_ (sepExists_intro _ tp)
    refine Entails.trans (by rw [sepConj_assoc]; exact Entails.rfl) (sepConj_mono_right _ ?_)
    refine Entails.trans ?_ (sepExists_intro _ bb)
    refine Entails.trans ?_ (sepExists_intro _ bk)
    refine pure_sepConj_intro_left hbb ?_
    refine Entails.trans ?_ (sepExists_intro _ st)
    refine Entails.trans ?_ (sepExists_intro _ pe)
    refine Entails.trans ?_ (sepExists_intro _ se)
    refine Entails.trans ?_ (sepExists_intro _ retiredIds)
    exact pure_sepConj_intro_left hmeta (by sep_perm)
  refine calloc_v4_driver_framed hcode_calloc hpl_m.sym_malloc_replaced hpl_cal.ndef_allzerop
    hpl_cal.ven_calloc_malloc hpl_cal.ven_calloc_memset1
    hpl_cal.ven_calloc_allzerop hpl_cal.ven_calloc_memset2
    _ (Nat.le_refl 4928)
    (fun rb => by
      dsimp only [slabCallocCustomSpec]
      refine pure_sepConj_elim_left fun hp => ?_
      refine Entails.trans hLiveDup (sepExists_mono fun tp => ?_)
      exact sepConj_mono_right _ (pure_sepConj_intro_left hp Entails.rfl))
    (fun rb rb1 rb2 hx => by dsimp only [slabCallocCustomSpec]; rw [hx]; exact Entails.rfl)
    mSpec hm_fn (fun t => abi1ToV4Spec_post_other mAbi [.int .w64 t])
    azCalls
    (fun spec ⟨st, retiredIds, allocId, ptr, req, pe, se, hspec⟩ => by
      subst hspec
      refine fnSpecAt_abi1ToV4Spec (stackNeed := 0) (Nat.le_refl _)
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
      rw [hpl_cal.sym_allzerop]
      exact malloc_allzerop_open_atom_ok_at hpl_m hcode_allzerop hsc_ro
        st retiredIds allocId ptr req pe se)
    (fun spec => spec = memsetFlexV4Spec)
    (fun spec hspec => by subst hspec; exact memsetFlexV4Spec_fnSpecAt hmemset)
    (fun rb0 => ⌜rb0.x1.toNat = 1⌝)
    (fun rb0 => by
      dsimp only [slabCallocCustomSpec, mSpec, abi1ToV4Spec, mAbi, mallocCustomSpec]
      refine pure_sepConj_elim_left fun ⟨hx1, hreq1, hlb, hlk⟩ => ?_
      have htot_eq : rb0.x0.toNat * rb0.x1.toNat = rb0.x0.toNat := by rw [hx1, Nat.mul_one]
      have hlt64 : rb0.x0.toNat * rb0.x1.toNat < 2 ^ 64 := by rw [htot_eq]; exact rb0.x0.isLt
      have htn : (BitVec.ofNat 64 (rb0.x0.toNat * rb0.x1.toNat)).toNat = rb0.x0.toNat := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64, htot_eq]
      change _ ⊢ ⌜1 ≤ rb0.x0.toNat * rb0.x1.toNat ∧ rb0.x0.toNat * rb0.x1.toNat < 2 ^ 64⌝ ∗
        (⌜1 ≤ (BitVec.ofNat 64 (rb0.x0.toNat * rb0.x1.toNat)).toNat ∧ _⌝ ∗ _) ∗
        ⌜rb0.x1.toNat = 1⌝
      rw [htn]
      refine pure_sepConj_intro_left ⟨by omega, hlt64⟩ ?_
      refine Entails.trans ?_ (by sep_perm :
        (⌜rb0.x1.toNat = 1⌝ ∗
          ⌜1 ≤ rb0.x0.toNat ∧ s.1 + rb0.x0.toNat ≤ LIVE_SLAB_POOL_MAX_BYTES ∧
            s.2 + 1 ≤ LIVE_SLAB_POOL_MAX_BLOCKS⌝ ∗
          LiveSlabPool cfg γ pl s) ⊢ _)
      exact pure_sepConj_intro_left hx1 (pure_sepConj_intro_left ⟨hreq1, hlb, hlk⟩ Entails.rfl))
    fun tp rb0 ab ptr h1 hlt64 => ?_
  rw [sepConj_comm]
  refine pure_sepConj_elim_left fun hx1_nat => ?_
  let req := rb0.x0.toNat
  let total := rb0.x0.toNat * rb0.x1.toNat
  have htot_eq : total = req := by dsimp only [total, req]; rw [hx1_nat, Nat.mul_one]
  have htn : (BitVec.ofNat 64 (rb0.x0.toNat * rb0.x1.toNat)).toNat = req := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; exact htot_eq
  dsimp only [mSpec, abi1ToV4Spec, mAbi, mallocCustomSpec]
  rw [htn]
  refine pure_sepConj_elim_left fun ⟨hptr_nz, hptr_16, hptr_va, hptr_64⟩ => ?_
  refine pure_sepConj_intro_left hptr_nz ?_
  let s' := (s.1 + req, s.2 + 1)
  conv => lhs; unfold SlabPoolBlock MallocngBlock; rw [LiveSlabPool_eq_exists_heap]
          simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine sepExists_elim fun bb => sepExists_elim fun bk =>
    sepExists_elim fun allocId => sepExists_elim fun info => ?_
  conv => lhs; unfold MallocngHeapPAt; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine sepExists_elim fun st => sepExists_elim fun pe =>
    sepExists_elim fun se => sepExists_elim fun retiredIds => ?_
  refine Entails.trans
    (by sep_perm : _ ⊢
      ⌜1 ≤ req ∧ req ≤ Pure.MAX_MALLOC_REQ⌝ ∗
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req ≤ 2 ^ 64 ∧ info.ptr = ptr ∧ info.reqSize = req⌝ ∗
      ⌜bb ≤ 280000000 ∧ bk ≤ 106 ∧ s'.1 ≤ LIVE_SLAB_POOL_MAX_BYTES ∧ s'.2 ≤ LIVE_SLAB_POOL_MAX_BLOCKS⌝ ∗
      ⌜Pure.MallocngStateInv st ∧
        4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
          0 + pe ≤ maxHeapPhysInit .gib2 ∧
        LiveSlabPoolStatePred cfg bb bk s'.1 s'.2 st 0 pe 0 se⌝ ∗
      (ptsToUninit ptr req ∗
        ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ∗
        ghostNatMapAuth γ st.allocTable ∗
        sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
        mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
        protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
        sepList (metaAreaSep st.secret) st.metaAreas ∗
        sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
        physMem (0 + pe) ∗ vaSlotsAt .gib2 (0 + se) ∗
        sepList (groupSepAt .gib2) st.groups)) ?_
  refine pure_sepConj_elim_left fun ⟨hreq1, hreq_max⟩ =>
    pure_sepConj_elim_left fun hinfo_ok =>
    pure_sepConj_elim_left fun hbb_bk =>
    pure_sepConj_elim_left fun ⟨hinv, hcap, hP'⟩ => ?_
  let azAbi := mallocAllzeropOpenSpecAt .gib2 γ pl st retiredIds allocId ptr req pe se
  let azSpec := abi1ToV4Spec azAbi
  have hAzCall : azCalls azSpec := ⟨st, retiredIds, allocId, ptr, req, pe, se, rfl⟩
  let R_mid : SepProp :=
    MallocngBlockWithId γ allocId ptr req ∗
    ghostNatMapAuth γ st.allocTable ∗
    sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
    mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
    ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
    brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
    protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
    sepList (metaAreaSep st.secret) st.metaAreas ∗
    sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
    physMem pe ∗ vaSlotsAt .gib2 se ∗
    sepList (groupSepAt .gib2) st.groups
  let R_out : SepProp := SlabPoolBlock γ ptr req ∗ LiveSlabPool cfg γ pl s'
  have hmk_wid : ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ⊢
      MallocngBlockWithId γ allocId ptr req := by
    unfold MallocngBlockWithId
    refine Entails.trans ?_ (sepExists_intro _ info)
    exact pure_sepConj_intro_left hinfo_ok Entails.rfl
  refine Entails.trans
    (Q := ptsToUninit ptr total ∗ ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗ R_mid)
    (by
      rw [htot_eq]
      simp only [Nat.zero_add]
      dsimp only [R_mid]
      refine Entails.trans
        (by sep_perm : _ ⊢ ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ hmk_wid) (by sep_perm)) ?_
  refine calloc_after_malloc_either_v4
    (azSpec := azSpec) (F_az := emp) (R_out := R_out)
    rfl
    (Or.inr (Or.inl ⟨rfl, rfl, hAzCall⟩))
    (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
    h1 hlt64 hptr_nz (by rw [htot_eq]; exact hptr_64)
    (by
      dsimp only [azSpec, abi1ToV4Spec, azAbi, mallocAllzeropOpenSpecAt, R_mid]
      unfold mmapOpenHeapSepAt allocMetaStateSepAt
      rw [sepConj_emp]
      exact pure_sepConj_intro_left ⟨rfl, hinv⟩ (by sep_perm))
    (fun rv => by
      rw [sepConj_emp]
      dsimp only [azSpec, abi1ToV4Spec, azAbi, mallocAllzeropOpenSpecAt, R_out]
      refine sepExists_elim fun gPos => sepExists_elim fun hgPos =>
        sepExists_elim fun idx => sepExists_elim fun hidx => sepExists_elim fun off => ?_
      refine pure_sepConj_elim_left fun ⟨_, hrv⟩ => ?_
      have h01 : rv = 0#64 ∨ rv = 1#64 := by rw [hrv]; exact allzeropGroupResult_zero_or_one _
      have hheap : mmapOpenHeapSepAt .gib2 γ pl st retiredIds pe se ⊢
          MallocngHeapPAt .gib2 (LiveSlabPoolStatePred cfg bb bk s'.1 s'.2) γ pl 0 0 := by
        have hp0 : 0 + pe = pe := Nat.zero_add _
        have hs0 : 0 + se = se := Nat.zero_add _
        rw [← hp0, ← hs0]
        exact mmapOpenHeapSepAt_to_heapPAt hinv hcap hP'
      have hblk_pack : MallocngBlockWithId γ allocId ptr req ⊢ SlabPoolBlock γ ptr req :=
        pure_sepConj_intro_left ⟨hreq1, hreq_max⟩ MallocngBlockWithId_to_block
      have hpool_pack :
          MallocngHeapPAt .gib2 (LiveSlabPoolStatePred cfg bb bk s'.1 s'.2) γ pl 0 0 ⊢
            LiveSlabPool cfg γ pl s' := by
        rw [LiveSlabPool_eq_exists_heap]
        refine Entails.trans ?_ (sepExists_intro _ bb)
        refine Entails.trans ?_ (sepExists_intro _ bk)
        exact pure_sepConj_intro_left hbb_bk Entails.rfl
      exact pure_sepConj_intro_left h01
        (sepConj_mono hblk_pack (Entails.trans hheap hpool_pack)))
    (abi1ToV4Spec_post_other azAbi [.int .w64 ptr])
    (by
      rw [htot_eq, emp_sepConj]
      dsimp only [slabCallocCustomSpec, R_out, s', req]
      have huninit : ptsTo ptr .full (List.replicate rb0.x0.toNat 0#8) ⊢
          |==> ptsToUninit ptr rb0.x0.toNat := by
        simpa using ptsTo_uninit_of_full ptr (List.replicate rb0.x0.toNat 0#8)
      refine Entails.trans (sepConj_mono_left _ huninit) ?_
      refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
      exact pure_sepConj_intro_left ⟨hptr_nz, hptr_16, hptr_va, hptr_64⟩ Entails.rfl)
    (by
      rw [htot_eq, emp_sepConj]
      dsimp only [slabCallocCustomSpec, R_out, s', req]
      exact Entails.trans
        (pure_sepConj_intro_left ⟨hptr_nz, hptr_16, hptr_va, hptr_64⟩ Entails.rfl)
        (bupd_intro _))

/-! ## 4. `LiveSlabPool` Growth `realloc` & Fixed-Request Wrappers -/

theorem libc_realloc_liveSlabPool_grow_sym_ok {cfg : Pure.SlabPoolBounds}
    {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt .gib2 onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq : Nat) (s : Nat × Nat)
    (hcfg : SlabPoolBoundsOk cfg := by first | exact default_slabPoolBoundsOk | (unfold SlabPoolBoundsOk; decide)) :
    AbiCallOk onExit (pl.symAddr "__libc_realloc") ctx
      (reallocCustomSpec 4960
        (fun p newReq =>
          ⌜p = ptr ∧ ptr ≠ 0#64 ∧ bs.length ≤ oldReq ∧ 1 ≤ oldReq ∧ oldReq ≤ newReq ∧
            oldReq ≤ s.1 ∧ 1 ≤ s.2 ∧
            s.1 - oldReq + newReq ≤ LIVE_SLAB_POOL_MAX_BYTES⌝ ∗
          ptsTo ptr .full bs ∗
          ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
          SlabPoolBlock γ ptr oldReq ∗
          LiveSlabPool cfg γ pl s)
        (fun _ newReq newPtr =>
          ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
            newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
          ptsTo newPtr .full bs ∗
          ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
          SlabPoolBlock γ newPtr newReq ∗
          LiveSlabPool cfg γ pl (s.1 - oldReq + newReq, s.2))) := by
  have hcode_lr : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hdeb_ro : ctx ⊢ RODataAtomLoaded debruijn32_5048Atom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hdeps_ctx : ctx ⊢ deps.Ctx :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] :=
    Entails.trans (Entails.trans hctx (by unfold MallocngCodeRodataCtx MallocngLibcAuxvCtx; sep_frame))
      need_locks_zero_of_libcCtx
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [reallocCustomSpec]
  let newReq := rb0.x1.toNat
  refine Reaches.assert_pure
    (φ := rb0.x0 = ptr ∧ ptr ≠ 0#64 ∧ bs.length ≤ oldReq ∧ 1 ≤ oldReq ∧ oldReq ≤ newReq ∧
      oldReq ≤ s.1 ∧ 1 ≤ s.2 ∧ s.1 - oldReq + newReq ≤ LIVE_SLAB_POOL_MAX_BYTES)
    (by sep_frame)
    fun ⟨hx0, hptr_nz, hbs_le, hold1, hle, hold_s1, hs2_pos, hnew_s1⟩ => ?_
  conv => arg 3; unfold SlabPoolBlock
  rw [LiveSlabPool_eq_exists_heap]
  conv => arg 3; simp only [sepExists_sepConj_right]
  refine Reaches.exists_left fun bb => Reaches.exists_left fun bk => ?_
  refine Reaches.assert_pure
    (φ := bb ≤ 280000000 ∧ bk ≤ 106 ∧
      s.1 ≤ LIVE_SLAB_POOL_MAX_BYTES ∧ s.2 ≤ LIVE_SLAB_POOL_MAX_BLOCKS)
    (by sep_frame) fun ⟨hbb, hbk, hs1_128, hs2_32⟩ => ?_
  have hreg2 : newReq ≤ Pure.SLAB_REGIME2_MAX_REQ := by
    unfold LIVE_SLAB_POOL_MAX_BYTES at hnew_s1; unfold Pure.SLAB_REGIME2_MAX_REQ; omega
  have hmid_lb : s.1 + newReq ≤ 280000000 := by
    unfold LIVE_SLAB_POOL_MAX_BYTES at hnew_s1 hs1_128; omega
  have hmid_lk : s.2 + 1 ≤ 34 := by unfold LIVE_SLAB_POOL_MAX_BLOCKS at hs2_32; omega
  have hfin_lb : s.1 - oldReq + newReq ≤ 280000000 := by
    unfold LIVE_SLAB_POOL_MAX_BYTES at hnew_s1; omega
  refine Reaches.assert_pure
    (φ := newReq ≤ 2 ^ 30 ∧ newReq ≤ Pure.MAX_MALLOC_REQ ∧
      Pure.mmapAllocPageBytes newReq 4080 ≤ VaGranularity.gib2.slotBytes)
    (by
      refine Entails.trans
        (show _ ⊢ MallocngHeapPAt .gib2 (LiveSlabPoolStatePred cfg bb bk s.1 s.2) γ pl 0 0 by sep_frame) ?_
      unfold MallocngHeapPAt
      refine sepExists_elim fun _ => sepExists_elim fun _ =>
        sepExists_elim fun _ => sepExists_elim fun _ => ?_
      refine pure_sepConj_elim_left fun ⟨_, _, hP⟩ => ?_
      obtain ⟨h1g, hmax, hslb, _, _, _, _⟩ :=
        (liveSlabPoolStateInv_pre_call_headroom_of_cfg hcfg hP).1 newReq hreg2
      exact pure_intro ⟨h1g, hmax, hslb⟩)
    fun ⟨hnew_1g, hnew_max, hslot_bytes⟩ => ?_
  let pa0 := Pure.reallocPhysCost newReq
  let sa0 := Pure.reallocSlotsCost newReq
  let P := LiveSlabPoolStatePred cfg bb bk s.1 s.2
  let Q := LiveSlabPoolStatePred cfg bb bk (s.1 + newReq) (s.2 + 1)
  let R := LiveSlabPoolStatePred cfg bb bk (s.1 - oldReq + newReq) s.2
  have h_malloc : AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocReqStepSpec (MallocngHeapPAt .gib2 P γ pl) (MallocngHeapPAt .gib2 Q γ pl)
        (MallocngBlock γ) newReq pa0 sa0 4880) := by
    have hmmap_cap : maxMmapSlotReqAt .gib2 = 2 ^ 31 - 4096 := rfl
    refine libc_malloc_impl_req_id_pq_sym_ok hpl deps hctx newReq pa0 sa0 ?_ ?_ (by omega)
    · intro st st'' allocId pe se physRem slotsRem hreq1 hlt hpcost hscost _ _ hP hstep
      obtain ⟨hinv'', _, _, _, _, _,
        sc, gPos, stMid, hgPos, off, haid_mid, hsc48, hchoice, hpostOk, hextra, _, _, hstOut⟩ := hstep
      have ⟨hpb_rem, hsb_rem, _⟩ := hextra.2.2.2.2.2.2
      have hneed_p := Pure.allocSlotPhysNeed_le_mallocPhysCost hreq1 hlt hsc48 hchoice.to_or
      have hneed_s := Pure.allocSlotSlotsNeed_le_mallocSlotsCost sc newReq hlt
      have hP_open : Pure.LiveSlabPoolStateInv cfg bb bk s.1 s.2 st (pa0 + pe) 0 (sa0 + se) 0 :=
        { hP with
          phys_conserved := by have := hP.phys_conserved; omega
          slots_conserved := by have := hP.slots_conserved; omega }
      have hQ0 := Pure.LiveSlabPoolStateInv_alloc_slotted
        hP_open hmid_lb hmid_lk hlt hsc48 hinv''
        haid_mid hgPos hpostOk hextra.1 hextra.2.2.2.2.2.2.2.2.2 hstOut
      exact { hQ0 with
        phys_conserved := by have := hQ0.phys_conserved; omega
        slots_conserved := by have := hQ0.slots_conserved; omega }
    · intro st st' newG pe se physRem slotsRem hge _ hpcost hscost _ _ hP hstep
      obtain ⟨_, hpool', _, _, _, _⟩ := Mmap63OpenStepAt.poolStructInv hP.pool_inv hstep
      obtain ⟨hinv', _, _, _, _, _, hsc63, _, hmp_eq, hpb_eq, ⟨off, hsl⟩, hgrps, _, _, hout⟩ := hstep
      have hpg_eq : Process.pageAlignUp (newReq + 20) = Arm64.pageAlignUp (newReq + 20) := rfl
      have hcost_p : Pure.mallocPhysCost newReq = Arm64.pageAlignUp (newReq + 20) + 16384 := by
        unfold Pure.mallocPhysCost; simp only [Nat.not_lt.mpr hge, ↓reduceIte]; rfl
      have hcost_s : Pure.mallocSlotsCost newReq = 12 := by
        unfold Pure.mallocSlotsCost; simp only [Nat.not_lt.mpr hge, ↓reduceIte]
      have hmp_pos : 0 < newG.mapPages := by
        rw [hmp_eq]; unfold Arm64.pageAlignUp PAGE_SIZE; omega
      have hma_cases :
          (st'.metaAreas.length = st.metaAreas.length ∧
            physRem = (pa0 + pe) - Process.pageAlignUp (newReq + 20) ∧ slotsRem = (sa0 + se) - 2) ∨
          (st.freeMetaRing = [] ∧ st.availMetaCount = 0 ∧
            st'.metaAreas.length = st.metaAreas.length + 1 ∧
            (pa0 + pe) - Process.pageAlignUp (newReq + 20) - 4096 ≤ physRem ∧ (sa0 + se) - 4 ≤ slotsRem) := by
        rw [hpg_eq]
        rcases hout with ⟨_, hma, _, hrp, hrs⟩ | ⟨_, hfmr, havc, hma, _, _, hrp, _, hrs, _⟩
        · exact Or.inl ⟨hma, hrp, hrs⟩
        · exact Or.inr ⟨hfmr, havc, hma, hrp, hrs⟩
      have hP_open : Pure.LiveSlabPoolStateInv cfg bb bk s.1 s.2 st (pa0 + pe) 0 (sa0 + se) 0 :=
        { hP with
          phys_conserved := by have := hP.phys_conserved; omega
          slots_conserved := by have := hP.slots_conserved; omega }
      have hQ0 := Pure.LiveSlabPoolStateInv_alloc_mmap63
        hP_open hmid_lb hmid_lk hge
        (by rw [hpg_eq]; rw [hcost_p] at hpcost; omega)
        (by rw [hcost_s] at hscost; omega)
        hinv' hpool' hsc63 hmp_pos (hpg_eq ▸ hpb_eq) hsl hgrps hma_cases
      have hrem_le : pa0 - Pure.mallocPhysCost newReq ≤ physRem ∧
          sa0 - Pure.mallocSlotsCost newReq ≤ slotsRem := by
        rcases hout with ⟨_, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, hpb_lo, _, hsb_lo, _⟩ <;> omega
      exact { hQ0 with
        phys_conserved := by have := hQ0.phys_conserved; omega
        slots_conserved := by have := hQ0.slots_conserved; omega }
  have h_free : AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockStepSpec (MallocngHeapPAt .gib2 Q γ pl) (MallocngHeapPAt .gib2 R γ pl)
        (MallocngBlock γ) ptr oldReq
        (pa0 - Pure.mallocPhysCost newReq) (sa0 - Pure.mallocSlotsCost newReq) 1680) :=
    libc_free_block_pq_sym_ok_at hpl deps hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx ptr oldReq
      (pa0 - Pure.mallocPhysCost newReq) (sa0 - Pure.mallocSlotsCost newReq)
      (fun st st2 pe se gPos idx allocId off unmapPages hgPos hidx _ _ hQ hsl _ hpost => by
        have hsub_lb : s.1 + newReq - oldReq = s.1 - oldReq + newReq := by omega
        have hsub_lk : s.2 + 1 - 1 = s.2 := by omega
        have hR0 := Pure.LiveSlabPoolStateInv_free
          hQ (by omega) (by omega) hgPos hidx hsl hpost.inv (hpost.pool_inv hQ.pool_inv)
          hpost.allocTable_eq hpost.meta_next.1 hpost.phys_sum hpost.mapped_count_eq
          hpost.mmap_and_refund.2 (groupsSubPreserved_to_pure hpost.vac_counts_sub.2)
        rw [hsub_lb, hsub_lk] at hR0
        exact hR0)
  have hPR_inplace : ReallocInplaceReqStepAt .gib2 P R ptr oldReq newReq pa0 sa0 := by
    intro st pe se allocId _ gPos idx off hgPos hidx _ _ hP _ _ _ _ hsl hsc48 hle' hfit h131 _ _
    have hlt_thr : newReq < Pure.MMAP_THRESHOLD := by change newReq < 131052; omega
    exact Pure.LiveSlabPoolStateInv_realloc_in_place
      hP hold_s1 hfin_lb hgPos hidx hsl hsc48 hle' hfit hlt_thr
  have hPR_mremap : ReallocMremapReqStepAt .gib2 P R ptr oldReq newReq pa0 sa0 := by
    intro st pe se allocId _ gPos off hgPos hidx0 newBase newPages _ hcap hP _ _ _ _ hsl0 hsc63
      hmp_le hnp_eq _ hthr _ _ hpa_ge _ hmin hal hva
    exact Pure.LiveSlabPoolStateInv_realloc_mremap
      hP hold_s1 hfin_lb (by rw [maxHeapPhysInit_gib2] at hcap; exact hcap)
      hgPos hidx0 hsl0 hsc63 hmp_le hnp_eq hthr hpa_ge hmin hal hva
  have hcall := (libc_realloc_grow_req_pqr_sym_ok_at (vg := .gib2) (P := P) (Q := Q) (R := R) (γ := γ)
    hpl deps (LiveSlabPoolStatePred_shiftMono cfg _ _ _ _) hcode_lr hsc_ro hdeb_ro hdeps_ctx
    ptr bs oldReq newReq pa0 sa0 h_malloc h_free hPR_inplace hPR_mremap)
    rb0 4960 hsp0 (Nat.le_refl _)
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hcall)
  · have hrebud : MallocngHeapPAt .gib2 P γ pl 0 0 ⊢ MallocngHeapPAt .gib2 P γ pl pa0 sa0 :=
      MallocngHeapPAt_rebudget fun st pe1 se1 _ hP => by
        obtain ⟨_, _, _, _, _, hrc_p, hrc_s⟩ :=
          (liveSlabPoolStateInv_pre_call_headroom_of_cfg hcfg hP).1 newReq hreg2
        exact ⟨pe1 - pa0, se1 - sa0, by dsimp only [pa0]; omega, by dsimp only [sa0]; omega,
          { hP with
            phys_conserved := by dsimp only [pa0]; have := hP.phys_conserved; omega
            slots_conserved := by dsimp only [sa0]; have := hP.slots_conserved; omega }⟩
    dsimp only [reallocGrowReqStepSpecAt]
    have hp_in : rb0.x0 = ptr ∧ rb0.x1.toNat = newReq ∧ ptr ≠ 0#64 ∧ bs.length ≤ oldReq ∧
        oldReq ≤ newReq ∧ 1 ≤ newReq ∧ newReq ≤ Pure.MAX_MALLOC_REQ ∧
        Pure.mmapAllocPageBytes newReq 4080 ≤ VaGranularity.gib2.slotBytes ∧
        Pure.reallocPhysCost newReq ≤ pa0 ∧ Pure.reallocSlotsCost newReq ≤ sa0 :=
      ⟨hx0, rfl, hptr_nz, hbs_le, hle, by omega, hnew_max, hslot_bytes, Nat.le_refl _, Nat.le_refl _⟩
    refine Entails.trans
      (stepPull_free (A := MallocngHeapPAt .gib2 P γ pl 0 0) (B := emp)
        (by sep_frame; exact Entails.rfl) (by sep_frame; exact Entails.rfl)) ?_
    refine Entails.trans (sepConj_mono hrebud Entails.rfl) ?_
    sep_frame
  · intro _
    refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [reallocGrowReqStepSpecAt, reallocGrowSpec, SlabPoolBlock]
    refine pure_sepConj_elim_left fun hp_out => pure_sepConj_intro_left hp_out ?_
    have hheap' : MallocngHeapPAt .gib2 R γ pl
        (pa0 - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq)
        (sa0 - Pure.reallocSlotsCost newReq) ⊢ MallocngHeapPAt .gib2 R γ pl 0 0 :=
      MallocngHeapPAt_mono (LiveSlabPoolStatePred_shiftMono cfg _ _ _ _) (Nat.zero_le _) (Nat.zero_le _)
    rw [LiveSlabPool_eq_exists_heap]
    refine sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono (pure_sepConj_intro_left ⟨by omega, hnew_max⟩ Entails.rfl) ?_))
    refine Entails.trans hheap' ?_
    refine Entails.trans ?_ (sepExists_intro _ bb)
    refine Entails.trans ?_ (sepExists_intro _ bk)
    exact pure_sepConj_intro_left ⟨hbb, hbk, hnew_s1, hs2_32⟩ Entails.rfl

theorem realloc_liveSlabPool_grow_sym_ok {cfg : Pure.SlabPoolBounds}
    {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt .gib2 onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq : Nat) (s : Nat × Nat)
    (hcfg : SlabPoolBoundsOk cfg := by first | exact default_slabPoolBoundsOk | (unfold SlabPoolBoundsOk; decide)) :
    AbiCallOk onExit (pl.symAddr "realloc") ctx
      (reallocCustomSpec 4960
        (fun p newReq =>
          ⌜p = ptr ∧ ptr ≠ 0#64 ∧ bs.length ≤ oldReq ∧ 1 ≤ oldReq ∧ oldReq ≤ newReq ∧
            oldReq ≤ s.1 ∧ 1 ≤ s.2 ∧
            s.1 - oldReq + newReq ≤ LIVE_SLAB_POOL_MAX_BYTES⌝ ∗
          ptsTo ptr .full bs ∗
          ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
          SlabPoolBlock γ ptr oldReq ∗
          LiveSlabPool cfg γ pl s)
        (fun _ newReq newPtr =>
          ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
            newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
          ptsTo newPtr .full bs ∗
          ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
          SlabPoolBlock γ newPtr newReq ∗
          LiveSlabPool cfg γ pl (s.1 - oldReq + newReq, s.2))) :=
  slab_live_realloc_wrap_sym_ok hpl
    (Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame))
    (libc_realloc_liveSlabPool_grow_sym_ok hpl deps hctx ptr bs oldReq s hcfg)

/-- Fixed-request `malloc(req)` wrapper over `LiveSlabPool cfg` for callers carrying
    `liveSlabPoolAllocOk s req 16 s'`. -/
theorem malloc_liveSlabPool_req_ok {cfg : Pure.SlabPoolBounds}
    {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt .gib2 onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (req : Nat) (s s' : Nat × Nat)
    (hok : liveSlabPoolAllocOk s req 16 s')
    (hcfg : SlabPoolBoundsOk cfg := by first | exact default_slabPoolBoundsOk | (unfold SlabPoolBoundsOk; decide)) :
    AbiCallOk onExit (pl.symAddr "malloc") ctx
      { stackNeed := 4880
        pre := fun rb =>
          ⌜rb.x0 = BitVec.ofNat 64 req ∧ 1 ≤ req ∧ req < 2 ^ 63⌝ ∗
          LiveSlabPool cfg γ pl s
        post := fun _ rb' =>
          ⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat + req ≤ 2 ^ 64⌝ ∗
          ptsToUninit rb'.x0 req ∗
          SlabPoolBlock γ rb'.x0 req ∗
          LiveSlabPool cfg γ pl s' } := by
  rcases hok with ⟨hb, hk, rfl⟩
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only []
  refine Reaches.assert_pure
    (φ := rb0.x0 = BitVec.ofNat 64 req ∧ 1 ≤ req ∧ req < 2 ^ 63)
    (by sep_frame) fun ⟨hx0, h1, h63⟩ => ?_
  have hx0_nat : rb0.x0.toNat = req := by
    rw [hx0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcall := malloc_liveSlabPool_sym_ok (cfg := cfg) (γ := γ) hpl deps hctx s hcfg
    rb0 4880 hsp0 (Nat.le_refl _)
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hcall)
  · dsimp only [mallocCustomSpec]
    rw [hx0_nat]
    have hp_in : 1 ≤ req ∧ s.1 + req ≤ LIVE_SLAB_POOL_MAX_BYTES ∧
        s.2 + 1 ≤ LIVE_SLAB_POOL_MAX_BLOCKS := ⟨h1, hb, hk⟩
    sep_frame
  · intro _
    refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [mallocCustomSpec]
    rw [hx0_nat]
    exact pure_sepConj_elim_left fun ⟨hnz, _, _, h64⟩ =>
      pure_sepConj_intro_left ⟨hnz, h64⟩ Entails.rfl

/-- Fixed-block `free(ptr)` wrapper over `LiveSlabPool cfg` for callers carrying
    `liveSlabPoolDeallocOk s req 16 s'`. -/
theorem free_liveSlabPool_req_ok {cfg : Pure.SlabPoolBounds}
    {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt .gib2 onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (ptr : BitVec 64) (req : Nat) (s s' : Nat × Nat)
    (hok : liveSlabPoolDeallocOk s req 16 s') :
    AbiCallOk onExit (pl.symAddr "free") ctx
      { stackNeed := 1680
        pre := fun rb =>
          ⌜rb.x0 = ptr ∧ ptr ≠ 0#64⌝ ∗
          ptsToUninit ptr req ∗
          SlabPoolBlock γ ptr req ∗
          LiveSlabPool cfg γ pl s
        post := fun _ _ =>
          LiveSlabPool cfg γ pl s' } := by
  rcases hok with ⟨hr, hk, rfl⟩
  refine AbiCallOk.conseq
    (spec := freeCustomSpec 1680
      (fun p => ⌜p = ptr ∧ req ≤ s.1 ∧ 1 ≤ s.2⌝ ∗
        ptsToUninit ptr req ∗ SlabPoolBlock γ ptr req ∗ LiveSlabPool cfg γ pl s)
      (fun _ => LiveSlabPool cfg γ pl (s.1 - req, s.2 - 1)))
    (Nat.le_refl 1680)
    (fun _ => pure_sepConj_elim_left fun ⟨hx0, _⟩ => pure_sepConj_intro_left ⟨hx0, hr, hk⟩ Entails.rfl)
    (fun _ _ => Entails.rfl)
    (free_liveSlabPool_sym_ok hpl deps hctx ptr req s)

end VerifiedLibraries.Mallocng

end

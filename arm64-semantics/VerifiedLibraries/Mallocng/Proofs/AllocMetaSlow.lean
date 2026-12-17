/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.AllocMetaFast

import VerifiedLibraries.Mallocng.Proofs.ShallowHelpers
import ProofLib.Arm64.V4.Arm64ErasedSteps
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics

/-!
# ProofLib V4 Slow-Path `meta_area` Init, Linking, & `mprotect` Unseal (`AllocMetaSlow`)

Verifies the lower slow-path blocks of `allocMetaV4L2` (`__malloc_alloc_meta`):
1. Block 36 (`0x2c4` -> Block 30): initializes a fresh `4096`-byte `meta_area` page `p`
   (`p->check = secret`, `p->nslots = 101`, `ctx.meta_area_tail = p`), extracts `p ≠ ma.base`
   for all existing `metaAreas`, and chains into `allocMetaV4_blk30`.
2. Block 34 (`0x2a0` -> Block 27 / Block 35 -> Block 36): updates `avail_meta_area_brk`,
   decrements `avail_meta_areas`, and links `p` onto `meta_area_head` or `meta_area_tail->next`.
3. Blocks 24, 33, 32 (`0x224`, `0x29c`, `0x28c`): calls `mprotect(p, 4096, PROT_READ|PROT_WRITE)`
   to promote `protNoneRange p 4096 ∗ physMem 4096` into `ptsToUninit p 4096` and chains into
   Block 34.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng

open VerifiedLibraries.Mallocng.CcTable VerifiedLibraries.Mallocng.ShallowHelpers

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4

local macro "v4_pures" : tactic =>
  `(tactic| (wp_erased_pure; try v4_eval))

/-! ## 1. Page-Slice & Slow-Path Framing Helpers -/

private theorem page4096_split (p : BitVec 64) :
    ptsToUninit p 4096 =
      (ptsToUninit p 8 ∗
        ptsToUninit (p + 8#64) 8 ∗
        ptsToUninit (p + 16#64) 4 ∗
        ptsToUninit (p + 20#64) 4 ∗
        ptsToUninit (p + 24#64) 16 ∗
        ptsToUninit (p + 40#64) 24 ∗
        ptsToUninit (p + 64#64) 4000 ∗
        ptsToUninit (p + 4064#64) 32) := by
  have h : (4096 : Nat) = 8 + (8 + (4 + (4 + (16 + (24 + (4000 + 32)))))) := rfl
  rw [h,
    ptsToUninit_add (by decide), ptsToUninit_add (by decide),
    ptsToUninit_add (by decide), ptsToUninit_add (by decide),
    ptsToUninit_add (by decide), ptsToUninit_add (by decide),
    ptsToUninit_add (by decide)]
  have a1 : (p + BitVec.ofNat 64 8) + BitVec.ofNat 64 8 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
  have a2 : (p + 16#64) + BitVec.ofNat 64 4 = p + 20#64 := by rw [BitVec.add_assoc]; rfl
  have a3 : (p + 20#64) + BitVec.ofNat 64 4 = p + 24#64 := by rw [BitVec.add_assoc]; rfl
  have a4 : (p + 24#64) + BitVec.ofNat 64 16 = p + 40#64 := by rw [BitVec.add_assoc]; rfl
  have a5 : (p + 40#64) + BitVec.ofNat 64 24 = p + 64#64 := by rw [BitVec.add_assoc]; rfl
  have a6 : (p + 64#64) + BitVec.ofNat 64 4000 = p + 4064#64 := by rw [BitVec.add_assoc]; rfl
  change (ptsToUninit p 8 ∗
    ptsToUninit (p + 8#64) 8 ∗
    ptsToUninit ((p + BitVec.ofNat 64 8) + BitVec.ofNat 64 8) 4 ∗
    ptsToUninit (((p + BitVec.ofNat 64 8) + BitVec.ofNat 64 8) + BitVec.ofNat 64 4) 4 ∗
    ptsToUninit ((((p + BitVec.ofNat 64 8) + BitVec.ofNat 64 8) + BitVec.ofNat 64 4) + BitVec.ofNat 64 4) 16 ∗
    ptsToUninit (((((p + BitVec.ofNat 64 8) + BitVec.ofNat 64 8) + BitVec.ofNat 64 4) + BitVec.ofNat 64 4) + BitVec.ofNat 64 16) 24 ∗
    ptsToUninit ((((((p + BitVec.ofNat 64 8) + BitVec.ofNat 64 8) + BitVec.ofNat 64 4) + BitVec.ofNat 64 4) + BitVec.ofNat 64 16) + BitVec.ofNat 64 24) 4000 ∗
    ptsToUninit (((((((p + BitVec.ofNat 64 8) + BitVec.ofNat 64 8) + BitVec.ofNat 64 4) + BitVec.ofNat 64 4) + BitVec.ofNat 64 16) + BitVec.ofNat 64 24) + BitVec.ofNat 64 4000) 32) = _
  rw [a1, a2, a3, a4, a5, a6]

private theorem ptsToU64_disjoint_metaAreas {secret : BitVec 64} {p : BitVec 64}
    (areas : List Pure.MetaAreaDesc) :
    (ptsToU64 p .full secret ∗ sepList (metaAreaSep secret) areas) ⊢
      ⌜∀ ma ∈ areas, p ≠ ma.base⌝ := by
  induction areas with
  | nil =>
    exact Entails.trans (affine_elim _) (pure_intro (fun _ h => by cases h))
  | cons hd tl ih =>
    rw [sepList_cons]
    have hhead : (ptsToU64 p .full secret ∗ metaAreaSep secret hd) ⊢ ⌜p ≠ hd.base⌝ := by
      by_cases heq : p = hd.base
      · rw [heq]; unfold metaAreaSep ptsToU64
        have hdisj :
            (ptsTo hd.base .full (leBytes64 secret) ∗ ptsTo hd.base .full (leBytes64 secret)) ⊢ ⌜False⌝ :=
          ptsTo_disjoint_full (by rw [length_leBytes64]; decide) (by rw [length_leBytes64]; decide)
        refine Entails.trans ?_ (Entails.trans hdisj (false_elim _)); sep_frame
      · exact Entails.trans (affine_elim _) (pure_intro heq)
    have h1 : (ptsToU64 p .full secret ∗ metaAreaSep secret hd ∗ sepList (metaAreaSep secret) tl) ⊢
        ⌜p ≠ hd.base⌝ := Entails.trans (by sep_frame) hhead
    have h2 : (ptsToU64 p .full secret ∗ metaAreaSep secret hd ∗ sepList (metaAreaSep secret) tl) ⊢
        ⌜∀ ma ∈ tl, p ≠ ma.base⌝ := Entails.trans (by sep_frame) ih
    refine Entails.trans (sepAnd_intro h1 h2) ?_
    rw [← pers_pure (p ≠ hd.base), ← pers_pure (∀ ma ∈ tl, p ≠ ma.base), pers_and_eq_sepConj,
      pers_pure, pers_pure, pure_sepConj_pure]
    exact pure_elim fun ⟨hne, htl⟩ => pure_intro fun ma hma =>
      (List.mem_cons.mp hma).elim (fun h => h ▸ hne) (htl ma)

theorem page_aligned_and_4095 {p : BitVec 64} (hpg : p.toNat % 4096 = 0) :
    p &&& 4095#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change p.toNat &&& (2 ^ 12 - 1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod p.toNat 12]
  exact hpg

/-- Opaque bundle of `mallocCtxSep` + `ErrnoOwn` + `freeMetaRing` untouched during slow-path
    allocation. -/
@[irreducible] def allocMetaSlowFrameSep (ctxAddr : BitVec 64)
    (st : Pure.MallocngState) : SepProp :=
  ptsToU32 (ctxAddr + 0x08#64) .full (BitVec.ofNat 32 st.initDone) ∗
  ptsToU32 (ctxAddr + 0x0c#64) .full (BitVec.ofNat 32 st.mmapCounter) ∗
  ptsToU64 (ctxAddr + 0x10#64) .full (st.freeMetaRing.headD 0#64) ∗
  ptsTo (ctxAddr + 0x18#64) .full
    (leBytes64 st.availMeta ++ leBytes64 (BitVec.ofNat 64 st.availMetaCount)) ∗
  mallocCtxArraysSep ctxAddr st ∗
  ErrnoOwn ∗
  sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx

/-- Opaque bundle of the 6 `ctx` fields mutated or read during slow-path `meta_area` growth. -/
@[irreducible] def allocMetaSlowCtxMutSep (ctxAddr : BitVec 64)
    (secret : BitVec 64) (availAreas shift : Nat)
    (head tail availBrk ctxBrk : BitVec 64) : SepProp :=
  ptsToU64 ctxAddr .full secret ∗
  ptsTo (ctxAddr + 0x28#64) .full
    (leBytes64 (BitVec.ofNat 64 availAreas) ++ leBytes64 (BitVec.ofNat 64 shift)) ∗
  ptsToU64 (ctxAddr + 0x38#64) .full head ∗
  ptsToU64 (ctxAddr + 0x40#64) .full tail ∗
  ptsToU64 (ctxAddr + 0x48#64) .full availBrk ∗
  ptsToU64 (ctxAddr + 0x398#64) .full ctxBrk

theorem allocMetaSlowCtxMutSep_def (ctxAddr : BitVec 64)
    (secret : BitVec 64) (availAreas shift : Nat)
    (head tail availBrk ctxBrk : BitVec 64) :
    allocMetaSlowCtxMutSep ctxAddr secret availAreas shift head tail availBrk ctxBrk =
      (ptsToU64 ctxAddr .full secret ∗
        ptsTo (ctxAddr + 0x28#64) .full
          (leBytes64 (BitVec.ofNat 64 availAreas) ++ leBytes64 (BitVec.ofNat 64 shift)) ∗
        ptsToU64 (ctxAddr + 0x38#64) .full head ∗
        ptsToU64 (ctxAddr + 0x40#64) .full tail ∗
        ptsToU64 (ctxAddr + 0x48#64) .full availBrk ∗
        ptsToU64 (ctxAddr + 0x398#64) .full ctxBrk) := by
  unfold allocMetaSlowCtxMutSep; rfl

theorem allocMetaStateSep_eq_slowFrame {vg : VaGranularity} (pl : LinkPlacement)
    (st : Pure.MallocngState) (physBudget slotsBudget : Nat) :
    let ctxAddr := pl.atomAddr malloc_contextAtomId
    allocMetaStateSepAt vg pl st physBudget slotsBudget =
      (allocMetaSlowFrameSep ctxAddr st ∗
        allocMetaSlowCtxMutSep ctxAddr st.secret st.availMetaAreas st.metaAllocShift
          st.metaAreaHead st.metaAreaTail st.availMetaAreaBrk st.ctxBrk ∗
        brkOwn st.brkStart st.brkCur ∗
        protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
        sepList (metaAreaSep st.secret) st.metaAreas ∗
        physMem physBudget ∗
        vaSlotsAt vg slotsBudget) := by
  intro ctxAddr
  have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl
  unfold allocMetaStateSepAt allocMetaSlowFrameSep allocMetaSlowCtxMutSep
  rw [hmca, mallocCtxSep_eq_arrays]
  sep_perm

/-! ## 2. V4 Block 36 (`0x2c4` -> Block 30): Initialize New `meta_area` Page -/

/-- Block 36 (`0x2c4`): initializes `ctx.meta_area_tail = p`, `p->check = ctx.secret`,
    `p->nslots = 101`, extracts disjointness `p ≠ ma.base`, and branches to Block 30. -/
theorem allocMetaV4_blk36
    {vg : VaGranularity} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pl : LinkPlacement} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {st : Pure.MallocngState}
    {physBudget slotsBudget physBudget' slotsBudget' : Nat}
    {p : BitVec 64} {fromMmap : Bool}
    {newAvailAreas newShift : Nat} {newCtxBrk newBrkCur : BitVec 64}
    {updatedOldAreas : List Pure.MetaAreaDesc} {A : SepProp}
    (hA : A ⊢ |==> allocaRes allocMetaV4L2.allocas ab)
    (hinv : Pure.MallocngStateInv st)
    (hinit : st.initDone = 1)
    (hring : st.freeMetaRing = [])
    (havc0 : st.availMetaCount = 0)
    (hp_pg : p.toNat % 4096 = 0)
    (hp_min : Pure.PURE_MMAP_MIN_ADDR ≤ p.toNat)
    (hp_lim : p.toNat + 4096 + 4096 * newAvailAreas ≤ Pure.PURE_USER_VA_LIMIT)
    (hsh_le : newShift ≤ 35)
    (hbrk_ge : st.brkStart.toNat ≤ newBrkCur.toNat)
    (hbrk_le : newBrkCur.toNat ≤ st.brkStart.toNat + 8192 + 4096 * (st.metaAreas.length + 1))
    (hctx_nz : newCtxBrk ≠ 0#64)
    (hctx_wf : newCtxBrk ≠ -1#64 → newCtxBrk = newBrkCur ∧ newCtxBrk.toNat % 4096 = 0)
    (hphys_new : 4096 * (st.metaAreas.length + 1) +
      (st.groups.map Pure.GroupDesc.physBytes).sum ≤ Pure.MAX_HEAP_PHYS_INIT)
    (hsh_lb_new : 0 < newShift →
      (2 ^ (newShift + 1) - 2 - 2 * newShift) ≤
        (Pure.mprotectMetaCount st.metaAreas + (if fromMmap then 1 else 0)) + newAvailAreas)
    (hphys_eq : 4096 + physBudget' = physBudget)
    (hslots_lo : slotsBudget - 2 ≤ slotsBudget')
    (hslots_hi : slotsBudget' ≤ slotsBudget)
    (hphys_cap' : 4096 * (st.metaAreas.length + 1) +
      (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget' ≤ maxHeapPhysInit vg)
    (hareas_eq :
      let newMa : Pure.MetaAreaDesc :=
        { base := p, next := 0#64, carvedSlots := 1, fromMmap := fromMmap, vgTag := vgToTag vg }
      (Pure.appendMetaAreaState st p fromMmap newAvailAreas newShift newCtxBrk newBrkCur (vgToTag vg)).metaAreas =
        updatedOldAreas ++ [newMa])
    (hareas_bases : updatedOldAreas.map Pure.MetaAreaDesc.base = st.metaAreas.map Pure.MetaAreaDesc.base) :
    let ctxAddr := pl.atomAddr malloc_contextAtomId
    let ctxPage := ctxAddr &&& 0xfffffffffffff000#64
    let st' := Pure.appendMetaAreaState st p fromMmap newAvailAreas newShift newCtxBrk newBrkCur (vgToTag vg)
    let post := allocMetaV4Post vg pl st physBudget slotsBudget false ab
    (ptsToUninit p 4096 ∗
      allocMetaSlowFrameSep ctxAddr st ∗
      allocMetaSlowCtxMutSep ctxAddr st.secret newAvailAreas newShift
        st'.metaAreaHead st.metaAreaTail (p + 4096#64) newCtxBrk ∗
      brkOwn st.brkStart newBrkCur ∗
      protNoneRange (p + 4096#64) (4096 * newAvailAreas) ∗
      sepList (metaAreaSep st.secret) updatedOldAreas ∗
      physMem physBudget' ∗
      (if fromMmap then vaSlotsAt vg 2 else emp) ∗
      vaSlotsAt vg slotsBudget' ∗ A) ⊢
      wpBlockTerm arm64V4Arch .erased (allocMetaEnvCtx vg pl) cfg allocMetaV4L2 ab
        post post onExit 36 [.int .w64 ctxPage, .int .w64 p] := by
  intro ctxAddr ctxPage st' post
  have hpage : ctxPage + (pl.atomAddr malloc_contextAtomId &&& 0x0000000000000fff#64) = ctxAddr :=
    bv64_page_add_lo12 ctxAddr
  unfold allocMetaSlowCtxMutSep
  rw [page4096_split p]
  wp_erased_enter
  -- ops 0..8: ctxAddr, 101#32, ctxAddr
  v4_pures; rw [hpage]
  -- op 9: load ctx.secret
  refine Entails.trans (Q := ptsToU64 ctxAddr .full st.secret ∗ _) (by sep_perm) ?_
  refine wpOps_load_u64_erased (addr := ctxAddr) rfl ?_
  -- ops 10..12: 100#64, ctxAddr + 0x40
  v4_pures
  -- op 13: store p to [ctxAddr + 0x40] (ctx.meta_area_tail)
  refine Entails.trans (Q := ptsToU64 (ctxAddr + 0x40#64) .full st.metaAreaTail ∗ _) (by sep_perm) ?_
  refine wpOps_store_u64_erased (addr := ctxAddr + 0x40#64) (newV := p) rfl rfl ?_
  -- op 14: store secret to [p] (uninit 8B)
  refine Entails.trans (Q := ptsToUninit p 8 ∗ _) (by sep_perm) ?_
  refine wpOps_store_uninit_u64_erased (addr := p) (newV := st.secret) rfl rfl ?_
  -- Now `[p]` holds `ptsToU64 p .full st.secret`: extract `∀ ma ∈ updatedOldAreas, p ≠ ma.base`!
  have hdisj :
      (ptsToU64 p .full st.secret ∗
        (ptsToU64 (ctxAddr + 0x40#64) .full p ∗ ptsToU64 ctxAddr .full st.secret ∗
          ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 4 ∗ ptsToUninit (p + 20#64) 4 ∗
          ptsToUninit (p + 24#64) 16 ∗ ptsToUninit (p + 40#64) 24 ∗
          ptsToUninit (p + 64#64) 4000 ∗ ptsToUninit (p + 4064#64) 32 ∗
          allocMetaSlowFrameSep ctxAddr st ∗
          ptsTo (ctxAddr + 0x28#64) .full
            (leBytes64 (BitVec.ofNat 64 newAvailAreas) ++ leBytes64 (BitVec.ofNat 64 newShift)) ∗
          ptsToU64 (ctxAddr + 0x38#64) .full st'.metaAreaHead ∗
          ptsToU64 (ctxAddr + 0x48#64) .full (p + 4096#64) ∗
          ptsToU64 (ctxAddr + 0x398#64) .full newCtxBrk ∗
          brkOwn st.brkStart newBrkCur ∗
          protNoneRange (p + 4096#64) (4096 * newAvailAreas) ∗
          sepList (metaAreaSep st.secret) updatedOldAreas ∗
          physMem physBudget' ∗ (if fromMmap then vaSlotsAt vg 2 else emp) ∗
          vaSlotsAt vg slotsBudget' ∗ A)) ⊢
      ⌜∀ ma ∈ updatedOldAreas, p ≠ ma.base⌝ :=
    Entails.trans (by sep_frame) (ptsToU64_disjoint_metaAreas (secret := st.secret) (p := p) updatedOldAreas)
  refine Entails.trans (assert_pure_left hdisj) (pure_sepConj_elim_left fun hfresh_upd => ?_)
  have hp_fresh : ∀ ma ∈ st.metaAreas, p ≠ ma.base := by
    intro ma hma
    have hmem_base : ma.base ∈ st.metaAreas.map Pure.MetaAreaDesc.base := List.mem_map_of_mem hma
    rw [← hareas_bases] at hmem_base
    rcases List.mem_map.mp hmem_base with ⟨ma', hma', hbase_eq⟩
    rw [← hbase_eq]; exact hfresh_upd ma' hma'
  have hpost : AllocMetaPostPure st st' (p + 24#64) :=
    Pure.appendMetaArea_post (vgTag := vgToTag vg) hinv hinit hring hp_pg hp_min hp_lim hp_fresh
      hsh_le hbrk_ge hbrk_le hctx_nz hctx_wf hphys_new hsh_lb_new
  -- ops 15..16: ctxAddr + 0x40
  v4_pures
  -- op 17: load [ctxAddr + 0x40] (= p)
  refine Entails.trans (Q := ptsToU64 (ctxAddr + 0x40#64) .full p ∗ _) (by sep_perm) ?_
  refine wpOps_load_u64_erased (addr := ctxAddr + 0x40#64) rfl ?_
  -- ops 18..19: p + 0x10
  v4_pures
  -- op 20: store 101#32 to [p + 0x10] (uninit 4B)
  refine Entails.trans (Q := ptsToUninit (p + 16#64) 4 ∗ _) (by sep_perm) ?_
  refine wpOps_store_uninit_u32_erased (addr := p + 16#64) (newV := 101#32) rfl rfl ?_
  -- ops 21..22: ctxAddr + 0x40
  v4_pures
  -- op 23: load [ctxAddr + 0x40] (= p)
  refine Entails.trans (Q := ptsToU64 (ctxAddr + 0x40#64) .full p ∗ _) (by sep_perm) ?_
  refine wpOps_load_u64_erased (addr := ctxAddr + 0x40#64) rfl ?_
  -- ops 24..25: p + 0x18
  v4_pures
  wp_erased_term
  let newMa : Pure.MetaAreaDesc :=
    { base := p, next := 0#64, carvedSlots := 1, fromMmap := fromMmap, vgTag := vgToTag vg }
  have hnewMa_sep : metaAreaSep st.secret newMa =
      (ptsToU64 p .full st.secret ∗
        ptsToUninit (p + 8#64) 8 ∗
        ptsToU32 (p + 16#64) .full 101#32 ∗
        ptsToUninit (p + 20#64) 4 ∗
        ptsToUninit (p + 64#64) 4000 ∗
        ptsToUninit (p + 4064#64) 32 ∗
        (if fromMmap then vaSlotsAt vg 2 else emp)) := by
    unfold metaAreaSep; dsimp only [newMa, Pure.META_AREA_NSLOTS]; rw [metaAreaVg_vgToTag]; rfl
  have hm16 : (p + 24#64) + 16#64 = p + 40#64 := by rw [BitVec.add_assoc]; rfl
  have hm40 : st'.availMeta = (p + 24#64) + 40#64 := by rw [BitVec.add_assoc]; rfl
  have hlen_st' : st'.metaAreas.length = st.metaAreas.length + 1 := by
    rw [hareas_eq, List.length_append, List.length_singleton]
    have hlen_upd : updatedOldAreas.length = st.metaAreas.length := by
      have := congrArg List.length hareas_bases; simpa using this
    rw [hlen_upd]
  have hphys_cap_st' : 4096 * st'.metaAreas.length +
      (st'.groups.map Pure.GroupDesc.physBytes).sum + physBudget' ≤ maxHeapPhysInit vg := by
    rw [hlen_st']; exact hphys_cap'
  have hstep_slow : AllocMetaStepOutcome false st st' physBudget slotsBudget physBudget' slotsBudget' :=
    Or.inr ⟨rfl, hlen_st', rfl, rfl, by omega, by omega, hslots_lo, hslots_hi, hring, havc0, hphys_eq⟩
  have hsep_app : sepList (metaAreaSep st'.secret) st'.metaAreas =
      (sepList (metaAreaSep st.secret) updatedOldAreas ∗ metaAreaSep st.secret newMa) := by
    change sepList (metaAreaSep st.secret) st'.metaAreas = _
    rw [hareas_eq, sepList_append, sepList_cons, sepList_nil, sepConj_emp]
  have harr_eq : mallocCtxArraysSep ctxAddr st = mallocCtxArraysSep ctxAddr st' :=
    mallocCtxArraysSep_congr _ rfl rfl rfl rfl rfl rfl
  refine Entails.trans ?_
    (allocMetaV4_blk30 (vg := vg) (onExit := onExit) (pl := pl) (cfg := cfg) (ab := ab)
      (st := st) (st' := st') (physBudget := physBudget) (slotsBudget := slotsBudget)
      (physBudget' := physBudget') (slotsBudget' := slotsBudget') (fastOnly := false)
      (m := p + 24#64) (oldAvailMeta := st.availMeta) (oldAvailCount := BitVec.ofNat 64 st.availMetaCount)
      hA hm40 hpost (by omega) (by omega) hslots_lo hslots_hi hphys_cap_st' hstep_slow)
  unfold allocMetaSlowFrameSep
  rw [hsep_app, hnewMa_sep, hm16, harr_eq, ptsTo_pair64_split_off (off := 0x18#64)]
  have h20' : (0x18#64 : BitVec 64) + 8#64 = 0x20#64 := rfl
  rw [h20']
  dsimp only [st', Pure.appendMetaAreaState]
  sep_perm

/-! ## 3. V4 Block 34 (`0x2a0` -> Block 27 / 35 -> Block 36): Link New `meta_area` -/

/-- Block 34 (`0x2a0`): updates `avail_meta_area_brk = p + 4096`, `avail_meta_areas -= 1`,
    links `p` onto `meta_area_head` (Block 27) or `meta_area_tail->next` (Block 35), and chains
    into `allocMetaV4_blk36`. -/
theorem allocMetaV4_blk34
    {vg : VaGranularity} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pl : LinkPlacement} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {st : Pure.MallocngState}
    {physBudget slotsBudget physBudget' slotsBudget' : Nat}
    {p oldAvailBrk : BitVec 64} {fromMmap : Bool}
    {newAvailAreas newShift : Nat} {newCtxBrk newBrkCur : BitVec 64} {A : SepProp}
    (hA : A ⊢ |==> allocaRes allocMetaV4L2.allocas ab)
    (hinv : Pure.MallocngStateInv st)
    (hinit : st.initDone = 1)
    (hring : st.freeMetaRing = [])
    (havc0 : st.availMetaCount = 0)
    (hp_pg : p.toNat % 4096 = 0)
    (hp_min : Pure.PURE_MMAP_MIN_ADDR ≤ p.toNat)
    (hp_lim : p.toNat + 4096 + 4096 * newAvailAreas ≤ Pure.PURE_USER_VA_LIMIT)
    (hsh_le : newShift ≤ 35)
    (hbrk_ge : st.brkStart.toNat ≤ newBrkCur.toNat)
    (hbrk_le : newBrkCur.toNat ≤ st.brkStart.toNat + 8192 + 4096 * (st.metaAreas.length + 1))
    (hctx_nz : newCtxBrk ≠ 0#64)
    (hctx_wf : newCtxBrk ≠ -1#64 → newCtxBrk = newBrkCur ∧ newCtxBrk.toNat % 4096 = 0)
    (hphys_new : 4096 * (st.metaAreas.length + 1) +
      (st.groups.map Pure.GroupDesc.physBytes).sum ≤ Pure.MAX_HEAP_PHYS_INIT)
    (hsh_lb_new : 0 < newShift →
      (2 ^ (newShift + 1) - 2 - 2 * newShift) ≤
        (Pure.mprotectMetaCount st.metaAreas + (if fromMmap then 1 else 0)) + newAvailAreas)
    (hphys_eq : 4096 + physBudget' = physBudget)
    (hslots_lo : slotsBudget - 2 ≤ slotsBudget')
    (hslots_hi : slotsBudget' ≤ slotsBudget)
    (hphys_cap' : 4096 * (st.metaAreas.length + 1) +
      (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget' ≤ maxHeapPhysInit vg) :
    let ctxAddr := pl.atomAddr malloc_contextAtomId
    let ctxPage := ctxAddr &&& 0xfffffffffffff000#64
    let post := allocMetaV4Post vg pl st physBudget slotsBudget false ab
    (ptsToUninit p 4096 ∗
      allocMetaSlowFrameSep ctxAddr st ∗
      allocMetaSlowCtxMutSep ctxAddr st.secret (newAvailAreas + 1) newShift
        st.metaAreaHead st.metaAreaTail oldAvailBrk newCtxBrk ∗
      brkOwn st.brkStart newBrkCur ∗
      protNoneRange (p + 4096#64) (4096 * newAvailAreas) ∗
      sepList (metaAreaSep st.secret) st.metaAreas ∗
      physMem physBudget' ∗
      (if fromMmap then vaSlotsAt vg 2 else emp) ∗
      vaSlotsAt vg slotsBudget' ∗ A) ⊢
      wpBlockTerm arm64V4Arch .erased (allocMetaEnvCtx vg pl) cfg allocMetaV4L2 ab
        post post onExit 34 [.int .w64 ctxPage, .int .w64 p] := by
  intro ctxAddr ctxPage post
  have hpage : ctxPage + (pl.atomAddr malloc_contextAtomId &&& 0x0000000000000fff#64) = ctxAddr :=
    bv64_page_add_lo12 ctxAddr
  have h30' : (0x28#64 : BitVec 64) + 8#64 = 0x30#64 := rfl
  have hsub1 : BitVec.ofNat 64 (newAvailAreas + 1) - 1#64 = BitVec.ofNat 64 newAvailAreas := by
    have hpow : Pure.PURE_USER_VA_LIMIT < 2 ^ 64 := by decide
    apply BitVec.eq_of_toNat_eq
    have h1 : (BitVec.ofNat 64 (newAvailAreas + 1)).toNat = newAvailAreas + 1 := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have h2 : (BitVec.ofNat 64 newAvailAreas).toNat = newAvailAreas := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [h1]; change 1 ≤ newAvailAreas + 1; omega)), h1, h2]
    change newAvailAreas + 1 - 1 = newAvailAreas; omega
  unfold allocMetaSlowCtxMutSep
  rw [ptsTo_pair64_split_off (off := 0x28#64), h30']
  wp_erased_enter
  -- ops 0..7: ctxAddr, p + 0x1000, ctxAddr + 0x28
  v4_pures; rw [hpage]
  -- op 8: load ctx.avail_meta_areas (= newAvailAreas + 1)
  refine Entails.trans (Q := ptsToU64 (ctxAddr + 0x28#64) .full (BitVec.ofNat 64 (newAvailAreas + 1)) ∗ _) (by sep_perm) ?_
  refine wpOps_load_u64_erased (addr := ctxAddr + 0x28#64) rfl ?_
  -- ops 9..10: ctxAddr + 0x48
  v4_pures
  -- op 11: store p + 0x1000 to [ctxAddr + 0x48]
  refine Entails.trans (Q := ptsToU64 (ctxAddr + 0x48#64) .full oldAvailBrk ∗ _) (by sep_perm) ?_
  refine wpOps_store_u64_erased (addr := ctxAddr + 0x48#64) (newV := p + 0x1000#64) rfl rfl ?_
  -- ops 12..13: ctxAddr + 0x40
  v4_pures
  -- op 14: load ctx.meta_area_tail
  refine Entails.trans (Q := ptsToU64 (ctxAddr + 0x40#64) .full st.metaAreaTail ∗ _) (by sep_perm) ?_
  refine wpOps_load_u64_erased (addr := ctxAddr + 0x40#64) rfl ?_
  -- ops 15..18: (newAvailAreas + 1) - 1, ctxAddr + 0x28
  v4_pures; rw [hsub1]
  -- op 19: store newAvailAreas to [ctxAddr + 0x28]
  refine Entails.trans (Q := ptsToU64 (ctxAddr + 0x28#64) .full (BitVec.ofNat 64 (newAvailAreas + 1)) ∗ _) (by sep_perm) ?_
  refine wpOps_store_u64_erased (addr := ctxAddr + 0x28#64) (newV := BitVec.ofNat 64 newAvailAreas) rfl rfl ?_
  -- ops 20..21: tail == 0
  v4_pures
  wp_erased_term
  have hinv_copy := hinv
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hemp_iff, hlast_wf, _, _, _⟩ := hinv_copy
  cases hgl : st.metaAreas.getLast? with
  | none =>
    have hemp : st.metaAreas = [] := List.getLast?_eq_none_iff.mp hgl
    have htail0 : st.metaAreaTail = 0#64 := hemp_iff.mp hemp
    rw [htail0]; simp only [beq_self_eq_true, ↓reduceIte]
    -- Block 27 (`0x254`): store p to [ctxAddr + 0x38] (ctx.meta_area_head)
    wp_erased_enter
    v4_pures
    refine Entails.trans (Q := ptsToU64 (ctxAddr + 0x38#64) .full st.metaAreaHead ∗ _) (by sep_perm) ?_
    refine wpOps_store_u64_erased (addr := ctxAddr + 0x38#64) (newV := p) rfl rfl ?_
    wp_erased_term
    have hareas_eq :
        (Pure.appendMetaAreaState st p fromMmap newAvailAreas newShift newCtxBrk newBrkCur (vgToTag vg)).metaAreas =
          [] ++ [{ base := p, next := 0#64, carvedSlots := 1, fromMmap := fromMmap, vgTag := vgToTag vg }] := by
      dsimp only [Pure.appendMetaAreaState]; rw [hgl]; rfl
    have hhead_eq :
        (Pure.appendMetaAreaState st p fromMmap newAvailAreas newShift newCtxBrk newBrkCur (vgToTag vg)).metaAreaHead = p := by
      dsimp only [Pure.appendMetaAreaState]; rw [htail0]; rfl
    refine Entails.trans ?_
      (allocMetaV4_blk36 (vg := vg) (onExit := onExit) (pl := pl) (cfg := cfg) (ab := ab)
        (updatedOldAreas := []) hA hinv hinit hring havc0 hp_pg hp_min hp_lim hsh_le hbrk_ge hbrk_le
        hctx_nz hctx_wf hphys_new hsh_lb_new hphys_eq hslots_lo hslots_hi hphys_cap'
        hareas_eq (by rw [hemp]))
    unfold allocMetaSlowCtxMutSep
    rw [hhead_eq, htail0, hemp, ptsTo_pair64_split_off (off := 0x28#64), h30']
    sep_perm
  | some lastMa =>
    have hne_nil : st.metaAreas ≠ [] := by intro hc; rw [hc] at hgl; simp at hgl
    have htail_nz : st.metaAreaTail ≠ 0#64 := fun hc => hne_nil (hemp_iff.mpr hc)
    have hbeq_f : (st.metaAreaTail == 0#64) = false := beq_false_of_ne htail_nz
    rcases hlast_wf lastMa hgl with ⟨hbase_tail, hnext0⟩
    have hlen_pos : 0 < st.metaAreas.length := by
      cases hs : st.metaAreas with
      | nil => exact absurd hs hne_nil
      | cons _ _ => simp
    let idx := st.metaAreas.length - 1
    have hidx : idx < st.metaAreas.length := by dsimp [idx]; omega
    have hget_last : st.metaAreas[idx]'hidx = lastMa := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hidx] at hgl; injection hgl
    have hp_nz : (p == 0#64) = false := by
      apply beq_false_of_ne; intro hp0; rw [hp0] at hp_min; simp [Pure.PURE_MMAP_MIN_ADDR] at hp_min
    rw [hbeq_f]; simp only [Bool.false_eq_true, ↓reduceIte]
    -- Block 35 (`0x2c0`): store p to [st.metaAreaTail + 8]
    rw [sepList_extract (metaAreaSep st.secret) st.metaAreas idx hidx, hget_last]
    have hma_open : metaAreaSep st.secret lastMa =
        (ptsToU64 lastMa.base .full st.secret ∗
          ptsToUninit (st.metaAreaTail + 8#64) 8 ∗
          ptsToU32 (lastMa.base + 16#64) .full 101#32 ∗
          ptsToUninit (lastMa.base + 20#64) 4 ∗
          ptsToUninit (lastMa.base + BitVec.ofNat 64 (24 + 40 * lastMa.carvedSlots))
            (40 * (Pure.META_AREA_NSLOTS - lastMa.carvedSlots)) ∗
          ptsToUninit (lastMa.base + 4064#64) 32 ∗
          (if lastMa.fromMmap then vaSlotsAt (metaAreaVg lastMa.vgTag) 2 else emp)) := by
      unfold metaAreaSep; rw [hnext0, hbase_tail]; rfl
    rw [hma_open]
    wp_erased_enter
    v4_pures
    refine Entails.trans (Q := ptsToUninit (st.metaAreaTail + 8#64) 8 ∗ _) (by sep_perm) ?_
    refine wpOps_store_uninit_u64_erased (addr := st.metaAreaTail + 8#64) (newV := p) rfl rfl ?_
    wp_erased_term
    let lastMa' : Pure.MetaAreaDesc := { lastMa with next := p }
    have hma_close : metaAreaSep st.secret lastMa' =
        (ptsToU64 lastMa.base .full st.secret ∗
          ptsToU64 (st.metaAreaTail + 8#64) .full p ∗
          ptsToU32 (lastMa.base + 16#64) .full 101#32 ∗
          ptsToUninit (lastMa.base + 20#64) 4 ∗
          ptsToUninit (lastMa.base + BitVec.ofNat 64 (24 + 40 * lastMa.carvedSlots))
            (40 * (Pure.META_AREA_NSLOTS - lastMa.carvedSlots)) ∗
          ptsToUninit (lastMa.base + 4064#64) 32 ∗
          (if lastMa.fromMmap then vaSlotsAt (metaAreaVg lastMa.vgTag) 2 else emp)) := by
      unfold metaAreaSep; dsimp only [lastMa']; rw [hp_nz, hbase_tail]; simp
    let updatedOld := st.metaAreas.take idx ++ [lastMa']
    have hlen_t : (st.metaAreas.take idx).length = idx := List.length_take_of_le (by omega)
    have hset_eq : st.metaAreas.set idx lastMa' = updatedOld := by
      apply List.ext_getElem
      · simp [updatedOld, hlen_t]; omega
      · intro i h1 h2
        by_cases hi : i < idx
        · rw [List.getElem_set_ne (by omega), List.getElem_append_left (by rw [hlen_t]; exact hi), List.getElem_take]
        · have hi_eq : i = idx := by simp at h1; omega
          subst hi_eq; rw [List.getElem_set_self, List.getElem_append_right (by rw [hlen_t]; omega)]; simp [hlen_t]
    have hset_sep := sepList_set (metaAreaSep st.secret) st.metaAreas idx hidx lastMa'
    rw [hset_eq] at hset_sep
    have hareas_eq :
        (Pure.appendMetaAreaState st p fromMmap newAvailAreas newShift newCtxBrk newBrkCur (vgToTag vg)).metaAreas =
          updatedOld ++ [{ base := p, next := 0#64, carvedSlots := 1, fromMmap := fromMmap, vgTag := vgToTag vg }] := by
      dsimp only [Pure.appendMetaAreaState, updatedOld, idx, lastMa']; rw [hgl]; simp [List.append_assoc]
    have hbases_eq : updatedOld.map Pure.MetaAreaDesc.base = st.metaAreas.map Pure.MetaAreaDesc.base := by
      rw [← hset_eq]; apply List.ext_getElem; · simp
      · intro i h1 h2; simp only [List.getElem_map]
        by_cases hi : i = idx
        · subst hi; rw [List.getElem_set_self, hget_last]
        · rw [List.getElem_set_ne (Ne.symm hi)]
    have hhead_eq :
        (Pure.appendMetaAreaState st p fromMmap newAvailAreas newShift newCtxBrk newBrkCur (vgToTag vg)).metaAreaHead =
          st.metaAreaHead := by
      dsimp only [Pure.appendMetaAreaState]; rw [hbeq_f]; rfl
    refine Entails.trans ?_
      (allocMetaV4_blk36 (vg := vg) (onExit := onExit) (pl := pl) (cfg := cfg) (ab := ab)
        (p := p) (updatedOldAreas := updatedOld) hA hinv hinit hring havc0 hp_pg hp_min hp_lim hsh_le
        hbrk_ge hbrk_le hctx_nz hctx_wf hphys_new hsh_lb_new hphys_eq hslots_lo hslots_hi hphys_cap'
        hareas_eq hbases_eq)
    unfold allocMetaSlowCtxMutSep
    rw [hhead_eq, ptsTo_pair64_split_off (off := 0x28#64), h30', ← hset_sep, hma_close]
    sep_perm

/-! ## 4. V4 Blocks 24, 33, 32 (`0x224`, `0x29c`, `0x28c`): `mprotect` Unsealing -/

/-- Block 24 (`0x224`): calls `mprotect(p, 4096, 3)` to convert `protNoneRange p 4096 ∗ physMem 4096`
    into `ptsToUninit p 4096`, then chains into Block 34 (`0x2a0`). -/
theorem allocMetaV4_blk24
    {vg : VaGranularity} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pl : LinkPlacement} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {st : Pure.MallocngState}
    {physBudget slotsBudget slotsBudget' : Nat}
    {p oldAvailBrk : BitVec 64} {fromMmap : Bool}
    {newAvailAreas newShift : Nat} {newCtxBrk newBrkCur : BitVec 64} {A : SepProp}
    (hA : A ⊢ |==> allocaRes allocMetaV4L2.allocas ab)
    (hinv : Pure.MallocngStateInv st)
    (hinit : st.initDone = 1)
    (hring : st.freeMetaRing = [])
    (havc0 : st.availMetaCount = 0)
    (hp_pg : p.toNat % 4096 = 0)
    (hp_min : Pure.PURE_MMAP_MIN_ADDR ≤ p.toNat)
    (hp_lim : p.toNat + 4096 + 4096 * newAvailAreas ≤ Pure.PURE_USER_VA_LIMIT)
    (hsh_le : newShift ≤ 35)
    (hbrk_ge : st.brkStart.toNat ≤ newBrkCur.toNat)
    (hbrk_le : newBrkCur.toNat ≤ st.brkStart.toNat + 8192 + 4096 * (st.metaAreas.length + 1))
    (hctx_nz : newCtxBrk ≠ 0#64)
    (hctx_wf : newCtxBrk ≠ -1#64 → newCtxBrk = newBrkCur ∧ newCtxBrk.toNat % 4096 = 0)
    (hsh_lb_new : 0 < newShift →
      (2 ^ (newShift + 1) - 2 - 2 * newShift) ≤
        (Pure.mprotectMetaCount st.metaAreas + (if fromMmap then 1 else 0)) + newAvailAreas)
    (hphys_ge : 4096 ≤ physBudget)
    (hslots_lo : slotsBudget - 2 ≤ slotsBudget')
    (hslots_hi : slotsBudget' ≤ slotsBudget)
    (hphys_cap : 4096 * st.metaAreas.length +
      (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ maxHeapPhysInit vg) :
    let ctxAddr := pl.atomAddr malloc_contextAtomId
    let ctxPage := ctxAddr &&& 0xfffffffffffff000#64
    let post := allocMetaV4Post vg pl st physBudget slotsBudget false ab
    (ptsToU64 (pl.symAddr "__libc" + 0x30#64) .discarded 4096#64 ∗
      allocMetaSlowFrameSep ctxAddr st ∗
      allocMetaSlowCtxMutSep ctxAddr st.secret (newAvailAreas + 1) newShift
        st.metaAreaHead st.metaAreaTail oldAvailBrk newCtxBrk ∗
      brkOwn st.brkStart newBrkCur ∗
      protNoneRange p (4096 + 4096 * newAvailAreas) ∗
      sepList (metaAreaSep st.secret) st.metaAreas ∗
      physMem physBudget ∗
      (if fromMmap then vaSlotsAt vg 2 else emp) ∗
      vaSlotsAt vg slotsBudget' ∗ A) ⊢
      wpBlockTerm arm64V4Arch .erased (allocMetaEnvCtx vg pl) cfg allocMetaV4L2 ab
        post post onExit 24 [.int .w64 ctxPage, .int .w64 p, .int .w64 0x1000#64] := by
  intro ctxAddr ctxPage post
  have hprot_split : protNoneRange p (4096 + 4096 * newAvailAreas) =
      (protNoneRange p 4096 ∗ protNoneRange (p + 4096#64) (4096 * newAvailAreas)) := by
    have hpow : Pure.PURE_USER_VA_LIMIT ≤ 2 ^ 64 := by decide
    exact protNoneRange_add (by omega)
  have hphys_split : physMem physBudget = (physMem 4096 ∗ physMem (physBudget - 4096)) := by
    have heq : physBudget = 4096 + (physBudget - 4096) := by omega
    conv => lhs; rw [heq]
    exact physMem_add 4096 (physBudget - 4096)
  rw [hprot_split, hphys_split]
  wp_erased_enter
  v4_pures
  rw [BitVec.zero_or, BitVec.zero_or]
  let mprotSpec := ofAbiSpec1 ccId3_1 cc3_1 (mprotectProtNoneToUninitSpec (pl.symAddr "__libc") .discarded)
  have hCallMprot : (allocMetaEnvCtx vg pl).calls 2 ccId3_1 mprotSpec :=
    Or.inr (Or.inr ⟨rfl, rfl, .discarded, rfl⟩)
  have hpg4096 : Arm64.pageAlignUp (0x1000#64 : BitVec 64).toNat = 4096 := rfl
  refine Entails.trans ?_
    (wpOps_cons_call_1_erased
      (P := allocMetaSlowFrameSep ctxAddr st ∗
        allocMetaSlowCtxMutSep ctxAddr st.secret (newAvailAreas + 1) newShift
          st.metaAreaHead st.metaAreaTail oldAvailBrk newCtxBrk ∗
        brkOwn st.brkStart newBrkCur ∗
        protNoneRange (p + 4096#64) (4096 * newAvailAreas) ∗
        sepList (metaAreaSep st.secret) st.metaAreas ∗
        physMem (physBudget - 4096) ∗
        (if fromMmap then vaSlotsAt vg 2 else emp) ∗
        vaSlotsAt vg slotsBudget' ∗ A)
      (QPost := fun rv =>
        ⌜rv = 0#64⌝ ∗ ptsToU64 (pl.symAddr "__libc" + 0x30#64) .discarded 4096#64 ∗ ptsToUninit p 4096)
      hCallMprot ?_ ofAbiSpec1_postOther ?_)
  · -- `hPre`
    v4_eval
    dsimp only [mprotSpec]; unfold ofAbiSpec1; dsimp only
    rw [writeCallConvLocs_cc3_1]
    unfold mprotectProtNoneToUninitSpec; dsimp only
    rw [hpg4096]
    have hcond : p.toNat % PAGE_SIZE = 0 ∧ 0 < (0x1000#64 : BitVec 64).toNat ∧
        p.toNat + 4096 ≤ USER_VA_LIMIT ∧ BitVec.truncate 32 3#64 = 3#32 := by
      have hu : Pure.PURE_USER_VA_LIMIT = USER_VA_LIMIT := rfl
      refine ⟨hp_pg, by decide, by rw [← hu]; omega, rfl⟩
    have _ := hcond; sep_frame
  · -- `hPost`
    intro rv; v4_eval
    dsimp only [mprotSpec]; unfold ofAbiSpec1; dsimp only
    rw [writeCallConvLocs_cc3_1]
    unfold mprotectProtNoneToUninitSpec; dsimp only
    rw [hpg4096]; sep_frame
  · -- `hCont`
    intro rv
    refine Entails.trans (assert_pure_left (by sep_frame : _ ⊢ ⌜rv = 0#64⌝))
      (pure_sepConj_elim_left fun hrv0 => ?_)
    subst hrv0
    v4_pures
    wp_erased_term
    have hphys_cap' : 4096 * (st.metaAreas.length + 1) +
        (st.groups.map Pure.GroupDesc.physBytes).sum + (physBudget - 4096) ≤
        maxHeapPhysInit vg := by omega
    have hphys_new : 4096 * (st.metaAreas.length + 1) +
        (st.groups.map Pure.GroupDesc.physBytes).sum ≤ Pure.MAX_HEAP_PHYS_INIT := by
      have := maxHeapPhysInit_le_max vg; omega
    refine Entails.trans ?_
      (allocMetaV4_blk34 (vg := vg) (onExit := onExit) (pl := pl) (cfg := cfg) (ab := ab)
        (fromMmap := fromMmap) (oldAvailBrk := oldAvailBrk)
        (physBudget' := physBudget - 4096) (slotsBudget' := slotsBudget')
        hA hinv hinit hring havc0 hp_pg hp_min hp_lim hsh_le hbrk_ge hbrk_le hctx_nz hctx_wf
        hphys_new hsh_lb_new (by omega) hslots_lo hslots_hi hphys_cap')
    sep_frame

/-- Block 33 (`0x29c`) when `x0 = 1#64`: branches directly to Block 24 (`mprotect`). -/
theorem allocMetaV4_blk33_mprotect
    {vg : VaGranularity} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pl : LinkPlacement} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {st : Pure.MallocngState}
    {physBudget slotsBudget slotsBudget' : Nat}
    {p oldAvailBrk : BitVec 64} {fromMmap : Bool}
    {newAvailAreas newShift : Nat} {newCtxBrk newBrkCur : BitVec 64} {A : SepProp}
    (hA : A ⊢ |==> allocaRes allocMetaV4L2.allocas ab)
    (hinv : Pure.MallocngStateInv st)
    (hinit : st.initDone = 1)
    (hring : st.freeMetaRing = [])
    (havc0 : st.availMetaCount = 0)
    (hp_pg : p.toNat % 4096 = 0)
    (hp_min : Pure.PURE_MMAP_MIN_ADDR ≤ p.toNat)
    (hp_lim : p.toNat + 4096 + 4096 * newAvailAreas ≤ Pure.PURE_USER_VA_LIMIT)
    (hsh_le : newShift ≤ 35)
    (hbrk_ge : st.brkStart.toNat ≤ newBrkCur.toNat)
    (hbrk_le : newBrkCur.toNat ≤ st.brkStart.toNat + 8192 + 4096 * (st.metaAreas.length + 1))
    (hctx_nz : newCtxBrk ≠ 0#64)
    (hctx_wf : newCtxBrk ≠ -1#64 → newCtxBrk = newBrkCur ∧ newCtxBrk.toNat % 4096 = 0)
    (hsh_lb_new : 0 < newShift →
      (2 ^ (newShift + 1) - 2 - 2 * newShift) ≤
        (Pure.mprotectMetaCount st.metaAreas + (if fromMmap then 1 else 0)) + newAvailAreas)
    (hphys_ge : 4096 ≤ physBudget)
    (hslots_lo : slotsBudget - 2 ≤ slotsBudget')
    (hslots_hi : slotsBudget' ≤ slotsBudget)
    (hphys_cap : 4096 * st.metaAreas.length +
      (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ maxHeapPhysInit vg) :
    let ctxAddr := pl.atomAddr malloc_contextAtomId
    let ctxPage := ctxAddr &&& 0xfffffffffffff000#64
    let post := allocMetaV4Post vg pl st physBudget slotsBudget false ab
    (ptsToU64 (pl.symAddr "__libc" + 0x30#64) .discarded 4096#64 ∗
      allocMetaSlowFrameSep ctxAddr st ∗
      allocMetaSlowCtxMutSep ctxAddr st.secret (newAvailAreas + 1) newShift
        st.metaAreaHead st.metaAreaTail oldAvailBrk newCtxBrk ∗
      brkOwn st.brkStart newBrkCur ∗
      protNoneRange p (4096 + 4096 * newAvailAreas) ∗
      sepList (metaAreaSep st.secret) st.metaAreas ∗
      physMem physBudget ∗
      (if fromMmap then vaSlotsAt vg 2 else emp) ∗
      vaSlotsAt vg slotsBudget' ∗ A) ⊢
      wpBlockTerm arm64V4Arch .erased (allocMetaEnvCtx vg pl) cfg allocMetaV4L2 ab
        post post onExit 33 [.int .w64 1#64, .int .w64 ctxPage, .int .w64 p, .int .w64 0x1000#64] := by
  intro ctxAddr ctxPage post
  wp_erased_enter
  v4_pures
  wp_erased_term
  exact allocMetaV4_blk24 (vg := vg) (onExit := onExit) (pl := pl) (cfg := cfg) (ab := ab)
    (fromMmap := fromMmap) (oldAvailBrk := oldAvailBrk) (slotsBudget' := slotsBudget')
    hA hinv hinit hring havc0 hp_pg hp_min hp_lim hsh_le hbrk_ge hbrk_le hctx_nz hctx_wf
    hsh_lb_new hphys_ge hslots_lo hslots_hi hphys_cap

/-- Block 32 (`0x28c`): when `0 < st.availMetaAreas`, loads `avail_meta_area_brk`, checks
    4096B page alignment, and chains into `allocMetaV4_blk33_mprotect`. -/
theorem allocMetaV4_blk32
    {vg : VaGranularity} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pl : LinkPlacement} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {st : Pure.MallocngState} {physBudget slotsBudget : Nat} {A : SepProp}
    (hA : A ⊢ |==> allocaRes allocMetaV4L2.allocas ab)
    (hinv : Pure.MallocngStateInv st)
    (hinit : st.initDone = 1)
    (hring : st.freeMetaRing = [])
    (havc0 : st.availMetaCount = 0)
    (hav_pos : 0 < st.availMetaAreas)
    (hphys_ge : 4096 ≤ physBudget)
    (hslots_ge : 2 ≤ slotsBudget)
    (hphys_cap : 4096 * st.metaAreas.length +
      (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ maxHeapPhysInit vg) :
    let ctxAddr := pl.atomAddr malloc_contextAtomId
    let ctxPage := ctxAddr &&& 0xfffffffffffff000#64
    let post := allocMetaV4Post vg pl st physBudget slotsBudget false ab
    (ptsToU64 (pl.symAddr "__libc" + 0x30#64) .discarded 4096#64 ∗
      allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ A) ⊢
      wpBlockTerm arm64V4Arch .erased (allocMetaEnvCtx vg pl) cfg allocMetaV4L2 ab
        post post onExit 32 [.int .w64 ctxAddr, .int .w64 ctxPage, .int .w64 0x1000#64] := by
  intro ctxAddr ctxPage post
  have hinv_copy := hinv
  obtain ⟨_, _, _, hsh_le, _, _, _, _, _, _, hav_geom, _, _, hbrk_ge, hbrk_le,
    hctx0_imp, hctx_wf_imp, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨hsh_lb, _, _, _⟩⟩ := hinv_copy
  rcases hav_geom hav_pos with ⟨hp_pg, hp_min, hp_lim0⟩
  have hctx_nz : st.ctxBrk ≠ 0#64 := by intro hc; have := (hctx0_imp hc).2.1; omega
  have hctx_wf : st.ctxBrk ≠ -1#64 → st.ctxBrk = st.brkCur ∧ st.ctxBrk.toNat % 4096 = 0 :=
    fun hne => hctx_wf_imp ⟨hctx_nz, hne⟩
  rw [allocMetaStateSep_eq_slowFrame]
  unfold allocMetaSlowCtxMutSep
  wp_erased_enter
  v4_pures
  refine Entails.trans (Q := ptsToU64 (ctxAddr + 0x48#64) .full st.availMetaAreaBrk ∗ _) (by sep_perm) ?_
  refine wpOps_load_u64_erased (addr := ctxAddr + 0x48#64) rfl ?_
  v4_pures
  have hand0 : st.availMetaAreaBrk &&& 4095#64 = 0#64 := page_aligned_and_4095 hp_pg
  have h4095 : (0x1000#64 : BitVec 64) - 1#64 = 4095#64 := rfl
  try rw [h4095]
  rw [hand0]
  have hne0 : ((0#64 : BitVec 64) != 0#64) = false := rfl
  try rw [hne0]; simp only [Bool.false_eq_true, ↓reduceIte]; try v4_eval
  have hzext1 : BitVec.zeroExtend 64 1#32 = 1#64 := rfl
  try rw [hzext1]
  wp_erased_term
  have hav_eq : st.availMetaAreas = (st.availMetaAreas - 1) + 1 := by omega
  have hmul_eq : 4096 * st.availMetaAreas = 4096 + 4096 * (st.availMetaAreas - 1) := by omega
  have hslots_split : vaSlotsAt vg slotsBudget = (vaSlotsAt vg 2 ∗ vaSlotsAt vg (slotsBudget - 2)) := by
    have heq : slotsBudget = 2 + (slotsBudget - 2) := by omega
    conv => lhs; rw [heq]
    exact vaSlotsAt_add vg 2 (slotsBudget - 2)
  refine Entails.trans ?_
    (allocMetaV4_blk33_mprotect (vg := vg) (onExit := onExit) (pl := pl) (cfg := cfg) (ab := ab)
      (p := st.availMetaAreaBrk) (fromMmap := true) (oldAvailBrk := st.availMetaAreaBrk)
      (newAvailAreas := st.availMetaAreas - 1) (newShift := st.metaAllocShift)
      (newCtxBrk := st.ctxBrk) (newBrkCur := st.brkCur) (slotsBudget' := slotsBudget - 2)
      hA hinv hinit hring havc0 hp_pg hp_min (by omega) hsh_le hbrk_ge (by omega) hctx_nz hctx_wf
      (fun hpos => by have := hsh_lb hpos; simp only [↓reduceIte]; omega)
      hphys_ge (Nat.le_refl _) (by omega) hphys_cap)
  simp only [↓reduceIte]
  unfold allocMetaSlowCtxMutSep
  rw [← hav_eq, ← hmul_eq, hslots_split]
  sep_perm

end VerifiedLibraries.Mallocng
end

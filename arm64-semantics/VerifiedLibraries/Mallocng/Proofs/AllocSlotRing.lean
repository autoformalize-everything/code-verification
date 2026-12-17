/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.AllocSlotRingBase
public import VerifiedLibraries.Mallocng.Proofs.V4.AllocSlotV4
import VerifiedLibraries.Mallocng.Proofs.ShallowHelpers
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics

/-!
# Circular-Ring Advance & Empty-Head Dequeue (`AllocSlotRing`)

ProofLib V4 verification of `alloc_slot+0x3c .. 0xa4` (`blk 2 .. 9`, `allocSlot_dequeue_v4`):
- When `g0.freedMask ≠ 0#32` (`blk 2 -> blk 9 -> blk 10`), rotates `st.activeRings[sc]`
  via `Pure.rotateActiveRing_inv` and jumps to `blk 10` (`0xa8`) with head group `g1`
  satisfying `g1.availMask = 0#32 ∧ g1.freedMask ≠ 0#32`.
- When `g0.freedMask = 0#32` (`blk 2 -> blk 3 -> blk 4/7/8 -> blk 5 -> blk 10 | blk 6 -> blk 35`),
  unlinks `g0` from the doubly-linked circular ring via `Pure.dequeueEmptyHead_inv`, jumping to
  `blk 35` (`0x280`) when `st1.activeRings[sc]? = some []` and to `blk 10` (`0xa8`) when
  `st1.activeRings[sc]? = some (g1.groupId :: rest1)`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges

private theorem dequeueGroupMap_gid (gid0 : Nat) (restAddrs : List (BitVec 64))
    (rest : List Nat) (x : Pure.GroupDesc) :
    (Pure.dequeueGroupMap gid0 restAddrs rest x).groupId = x.groupId := by
  unfold Pure.dequeueGroupMap
  split
  · rfl
  · cases rest.idxOf? x.groupId <;> rfl

private theorem filter_map_dequeue_eq {gs : List Pure.GroupDesc}
    (gid0 : Nat) (restAddrs : List (BitVec 64)) (rest : List Nat) (p : Pure.GroupDesc → Bool)
    (hp : ∀ x, p (Pure.dequeueGroupMap gid0 restAddrs rest x) = p x)
    (hunch : ∀ x ∈ gs, p x = true →
      Pure.dequeueGroupMap gid0 restAddrs rest x = x) :
    (gs.map (Pure.dequeueGroupMap gid0 restAddrs rest)).filter p =
      gs.filter p := by
  induction gs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.filter_cons, List.filter_cons, hp x]
    cases hpx : p x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih fun y hy => hunch y (List.mem_cons_of_mem x hy)
    · simp only [↓reduceIte, hunch x List.mem_cons_self hpx,
        ih fun y hy => hunch y (List.mem_cons_of_mem x hy)]

/-- Steps `blk 5` (`0x74..0x84`, clearing `g0.{prev,next}` and loading `ctx.active[sc]`):
    branches to `blk 10` when `newHead ≠ 0#64` or via `blk 6` to `blk 35` when `newHead = 0#64`. -/
private theorem step_blk5_v4 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {rPost ePost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {pl : LinkPlacement} {sc req : Nat} {g0Meta p0 n0 newHead : BitVec 64} {R : SepProp}
    (hSym : AllocSlotEnvSymOk envCtx pl) (hsc : sc < 48)
    (hCont_nz : newHead ≠ 0#64 →
      (ptsToU64 g0Meta .full 0#64 ∗ ptsToU64 (g0Meta + 8#64) .full 0#64 ∗
        ptsToU64 (pl.atomAddr malloc_contextAtomId + (BitVec.ofNat 64 sc + 10#64) <<< 3) .full newHead ∗ R) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab rPost ePost onExit 10
          [.int .w64 newHead, .int .w64 (BitVec.ofNat 64 sc),
            .int .w64 (Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId)),
            .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 req)])
    (hCont_z : newHead = 0#64 →
      (ptsToU64 g0Meta .full 0#64 ∗ ptsToU64 (g0Meta + 8#64) .full 0#64 ∗
        ptsToU64 (pl.atomAddr malloc_contextAtomId + (BitVec.ofNat 64 sc + 10#64) <<< 3) .full newHead ∗ R) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab rPost ePost onExit 35
          [.int .w64 (BitVec.ofNat 64 sc),
            .int .w64 (Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId)),
            .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 req)]) :
    (ptsToU64 g0Meta .full p0 ∗ ptsToU64 (g0Meta + 8#64) .full n0 ∗
      ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 (sc + 10) <<< 3) .full newHead ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab rPost ePost onExit 5
        [.int .w64 g0Meta, .int .w64 (BitVec.ofNat 64 sc),
          .int .w64 (Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId)),
          .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 req)] := by
  let ctxAddr := pl.atomAddr malloc_contextAtomId
  have hsym10 : arm64V4Arch.symAddr envCtx 10 = ctxAddr := hSym.symCtx
  have hact_eq : ctxAddr + BitVec.ofNat 64 (sc + 10) <<< 3 =
      ctxAddr + (BitVec.ofNat 64 sc + 10#64) <<< 3 := by
    rw [active_addr_add10_lsl3 ctxAddr hsc, active_addr_lsl3 ctxAddr hsc]
  rw [hact_eq]
  wp_erased_enter
  wp_erased_pure
  wp_erased_store
  wp_erased_pure
  wp_erased_store
  wp_erased_pure
  rw [hsym10, bv64_pageOf_add_lo12']
  wp_erased_load
  wp_erased_pure
  wp_erased_term
  by_cases hnz : newHead ≠ 0#64
  · have hcond : (newHead != 0#64) = true := bne_iff_ne.mpr hnz
    simp only [hcond, ↓reduceIte]
    exact Entails.trans (by sep_frame) (hCont_nz hnz)
  · have hz : newHead = 0#64 := Classical.not_not.mp hnz
    have hcond : (newHead != 0#64) = false := by simp [hz]
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    wp_erased_enter
    wp_erased_term
    exact Entails.trans (by sep_frame) (hCont_z hz)

/-- Steps `alloc_slot+0x3c .. 0xa4` (`blk 2 .. 9`) from head group `g0` (`g0.availMask = 0#32`)
    into either:
    - `blk 10` (`0xa8`, `hcont_a8`) with head group `g1` satisfying
      `g1.availMask = 0#32 ∧ g1.freedMask ≠ 0#32`, or
    - `blk 35` (`0x280`, `hcont_280`) with `st1.activeRings[sc]? = some []`. -/
theorem allocSlot_dequeue_v4 {vg : VaGranularity}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {rPost ePost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {pl : LinkPlacement} {sc req : Nat} {st st0 : Pure.MallocngState}
    {g0Pos : Nat} {rest0 : List Nat} {physBudget' slotsBudget' : Nat} {R : SepProp}
    (hSym : AllocSlotEnvSymOk envCtx pl)
    (hsc : sc < 48)
    (hg0Pos : g0Pos < st.groups.length)
    (hinv : Pure.MallocngStateInv st)
    (hring : st.activeRings[sc]? = some ((st.groups[g0Pos]'hg0Pos).groupId :: rest0))
    (hring_lt : ∀ k, k < sc → st.activeRings[k]? = st0.activeRings[k]?)
    (htbl : st.allocTable = st0.allocTable)
    (hmono : Pure.AllocSlotMetaMono st0 st)
    (havail0 : (st.groups[g0Pos]'hg0Pos).availMask = 0#32)
    (hphys_cap : 4096 * st.metaAreas.length +
      (st.groups.map Pure.GroupDesc.physBytes).sum +
      physBudget' ≤ maxHeapPhysInit vg)
    (hcont_a8 : ∀ (st1 : Pure.MallocngState)
      (g1Pos : Nat) (hg1Pos : g1Pos < st1.groups.length) (rest1 : List Nat),
      Pure.MallocngStateInv st1 →
      st1.activeRings[sc]? = some ((st1.groups[g1Pos]'hg1Pos).groupId :: rest1) →
      (∀ k, k < sc → st1.activeRings[k]? = st0.activeRings[k]?) →
      st1.allocTable = st0.allocTable →
      Pure.AllocSlotMetaMono st0 st1 →
      (st1.groups[g1Pos]'hg1Pos).availMask = 0#32 →
      (st1.groups[g1Pos]'hg1Pos).freedMask ≠ 0#32 →
      4096 * st1.metaAreas.length +
        (st1.groups.map Pure.GroupDesc.physBytes).sum +
        physBudget' ≤ maxHeapPhysInit vg →
      (st1 = Pure.rotateActiveRingState st sc (st.groups[g0Pos]'hg0Pos).groupId rest0 ∨
        ((st.groups[g0Pos]'hg0Pos).freedMask = 0#32 ∧
          st1 = Pure.dequeueEmptyHeadState st sc (st.groups[g0Pos]'hg0Pos).groupId rest0)) →
      (R ∗ allocMetaStateSepAt vg pl st1 physBudget' slotsBudget' ∗
        sepList (groupSepAt vg) st1.groups) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab rPost ePost onExit 10
          [.int .w64 (st1.groups[g1Pos]'hg1Pos).metaAddr,
            .int .w64 (BitVec.ofNat 64 sc),
            .int .w64 (Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId)),
            .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 req)])
    (hcont_280 : ∀ (st1 : Pure.MallocngState),
      Pure.MallocngStateInv st1 →
      st1.activeRings[sc]? = some [] →
      (∀ k, k < sc → st1.activeRings[k]? = st0.activeRings[k]?) →
      st1.allocTable = st0.allocTable →
      Pure.AllocSlotMetaMono st0 st1 →
      4096 * st1.metaAreas.length +
        (st1.groups.map Pure.GroupDesc.physBytes).sum +
        physBudget' ≤ maxHeapPhysInit vg →
      ((st.groups[g0Pos]'hg0Pos).freedMask = 0#32 ∧
        rest0 = [] ∧
        st1 = Pure.dequeueEmptyHeadState st sc (st.groups[g0Pos]'hg0Pos).groupId []) →
      (R ∗ allocMetaStateSepAt vg pl st1 physBudget' slotsBudget' ∗
        sepList (groupSepAt vg) st1.groups) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab rPost ePost onExit 35
          [.int .w64 (BitVec.ofNat 64 sc),
            .int .w64 (Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId)),
            .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 req)]) :
    (R ∗ allocMetaStateSepAt vg pl st physBudget' slotsBudget' ∗
      sepList (groupSepAt vg) st.groups) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab rPost ePost onExit 2
        [.int .w64 (BitVec.ofNat 64 (sc + 10)),
          .int .w64 (st.groups[g0Pos]'hg0Pos).metaAddr,
          .int .w64 (pl.atomAddr malloc_contextAtomId),
          .int .w64 (BitVec.ofNat 64 sc),
          .int .w64 (Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId)),
          .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 req)] := by
  let ctxAddr := pl.atomAddr malloc_contextAtomId
  obtain ⟨g0, hg0_def⟩ : ∃ g0, st.groups[g0Pos]'hg0Pos = g0 := ⟨_, rfl⟩
  rw [hg0_def]
  have hg0_mem : g0 ∈ st.groups := hg0_def ▸ List.getElem_mem hg0Pos
  have hring0 : st.activeRings[sc]? = some (g0.groupId :: rest0) := hg0_def ▸ hring
  have havail0' : g0.availMask = 0#32 := hg0_def ▸ havail0
  obtain ⟨hlen_rings, hrings_wf⟩ := inv_activeRings_wf hinv
  obtain ⟨hnd_gid, hnd_ma⟩ := inv_groups_nodup hinv
  have hsc_lt : sc < st.activeRings.length := by omega
  have hring_get : st.activeRings[sc]'hsc_lt = g0.groupId :: rest0 :=
    Option.some.inj ((List.getElem?_eq_getElem hsc_lt).symm.trans hring0)
  obtain ⟨hring_nd, hring_mem, hring_tail, hring_links⟩ := hrings_wf sc hsc_lt
  rw [hring_get] at hring_nd hring_mem hring_tail hring_links
  have hact0 : activeHeadMetaAddr st sc = g0.metaAddr :=
    activeHeadMetaAddr_of_head hinv hring0 hg0_mem rfl
  have hctx_pre :
      allocMetaStateSepAt vg pl st physBudget' slotsBudget' =
      (ptsToU64 (ctxAddr + BitVec.ofNat 64 (sc + 10) <<< 3) .full g0.metaAddr ∗
        mallocCtxNonActiveSepAt vg ctxAddr st sc physBudget' slotsBudget') := by
    rw [allocMetaStateSepAt_eq_active_split pl st hsc physBudget' slotsBudget',
      hact0, active_addr_add10_lsl3 ctxAddr hsc]
  rw [sepList_extract_gid (groupSepAt vg) hnd_gid hg0_mem rfl, groupSepAt_eq_links g0, hctx_pre]
  -- `blk 2` (`0x3c..0x4c`): load `g0.freedMask`, `g0.nextMeta`, branch on `freedMask != 0#32`
  wp_erased_enter
  wp_erased_pure
  wp_erased_load
  wp_erased_pure
  wp_erased_load
  wp_erased_pure
  wp_erased_term
  have htr_fm : BitVec.truncate 32 (BitVec.zeroExtend 64 g0.freedMask) = g0.freedMask := by
    bv_omega
  rw [htr_fm]
  by_cases hfm : g0.freedMask ≠ 0#32
  · -- Branch `blk 9` (`0xa0..0xa4`): `g0.freedMask ≠ 0#32` -> `rotateActiveRingState`
    have hcond : (g0.freedMask != 0#32) = true := bne_iff_ne.mpr hfm
    simp only [hcond, ↓reduceIte]
    have hhead_masks : ∀ g ∈ st.groups, g.groupId = g0.groupId →
        g.availMask = 0#32 ∧ g.freedMask ≠ 0#32 := by
      intro g hg hgid_eq
      obtain ⟨k1, hk1, rfl⟩ := List.mem_iff_getElem.mp hg
      have hk_eq : k1 = g0Pos :=
        Pure.nodup_map_getElem_eq hnd_gid hk1 hg0Pos
          (hgid_eq.trans (congrArg Pure.GroupDesc.groupId hg0_def.symm))
      subst hk_eq; rw [hg0_def]; exact ⟨havail0', hfm⟩
    have ⟨hinv1, htbl1, hgrps1⟩ := Pure.rotateActiveRing_inv hinv hsc hring0 hhead_masks
    let st1 := Pure.rotateActiveRingState st sc g0.groupId rest0
    have hring_lt1 : ∀ k, k < sc → st1.activeRings[k]? = st0.activeRings[k]? := by
      intro k hk; dsimp only [st1, Pure.rotateActiveRingState]
      rw [List.getElem?_set_ne (by omega)]; exact hring_lt k hk
    have hrest_act1 : ∀ i, i ≠ sc → activeHeadMetaAddr st1 i = activeHeadMetaAddr st i := by
      intro i hi; unfold activeHeadMetaAddr; dsimp only [st1, Pure.rotateActiveRingState]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_set_ne (Ne.symm hi)]
    have hnon_act1 :
        mallocCtxNonActiveSepAt vg ctxAddr st1 sc physBudget' slotsBudget' =
        mallocCtxNonActiveSepAt vg ctxAddr st sc physBudget' slotsBudget' :=
      mallocCtxNonActiveSepAt_congr_ring ctxAddr physBudget' slotsBudget'
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hrest_act1
    wp_erased_enter
    wp_erased_pure
    wp_erased_store
    wp_erased_term
    rw [BitVec.zero_or]
    have hlinks0 := (hring_links 0 (by simp) g0 hg0_mem rfl).2
    have hgrp_post :
        sepList (groupSepAt vg) st1.groups =
        ((ptsToU64 g0.metaAddr .full g0.prevMeta ∗
          ptsToU64 (g0.metaAddr + 8#64) .full g0.nextMeta ∗
          ptsToU32 (g0.metaAddr + 28#64) .full g0.freedMask ∗
          groupSepLinksRestAt vg g0) ∗
          sepList (groupSepAt vg) (st.groups.filter (fun g => !(g.groupId == g0.groupId)))) := by
      rw [hgrps1, sepList_extract_gid (groupSepAt vg) hnd_gid hg0_mem rfl, groupSepAt_eq_links g0]
    cases rest0 with
    | nil =>
      have hnext0 : g0.nextMeta = g0.metaAddr := by
        simpa [Pure.ringNext, find_gid_eq_some hnd_gid hg0_mem] using hlinks0
      have hring1 : st1.activeRings[sc]? = some [g0.groupId] := by
        dsimp only [st1, Pure.rotateActiveRingState]; rw [List.getElem?_set_self hsc_lt]; rfl
      have hact1 : activeHeadMetaAddr st1 sc = g0.metaAddr :=
        activeHeadMetaAddr_of_head hinv1 hring1 (hgrps1 ▸ hg0_mem) rfl
      have hctx_post1 :
          allocMetaStateSepAt vg pl st1 physBudget' slotsBudget' =
          (ptsToU64 (ctxAddr + BitVec.ofNat 64 (sc + 10) <<< 3) .full g0.nextMeta ∗
            mallocCtxNonActiveSepAt vg ctxAddr st sc physBudget' slotsBudget') := by
        rw [allocMetaStateSepAt_eq_active_split pl st1 hsc physBudget' slotsBudget',
          hact1, hnext0.symm, hnon_act1, active_addr_add10_lsl3 ctxAddr hsc]
      have hg0Pos1 : g0Pos < st1.groups.length := hgrps1 ▸ hg0Pos
      have hg0_st1 : st1.groups[g0Pos]'hg0Pos1 = g0 := by
        dsimp only [st1, Pure.rotateActiveRingState]; exact hg0_def
      have hcont := hcont_a8 st1 g0Pos hg0Pos1 []
        hinv1 (by rw [hg0_st1]; exact hring1) hring_lt1 (htbl1.trans htbl)
        (allocSlotMetaMono_of_metaAreas_eq hmono rfl)
        (by rw [hg0_st1]; exact havail0') (by rw [hg0_st1]; exact hfm)
        (by dsimp only [st1, Pure.rotateActiveRingState]; exact hphys_cap)
        (Or.inl (by rw [hg0_def]))
      rw [hg0_st1] at hcont
      rw [hnext0]
      refine Entails.trans ?_ hcont
      rw [hctx_post1, hgrp_post, hnext0]
      sep_frame
    | cons gid1 tail =>
      obtain ⟨g1, hg1_mem, hg1_id, _⟩ := hring_mem gid1 (by simp)
      obtain ⟨g1Pos, hg1Pos, hg1_eq⟩ := List.mem_iff_getElem.mp hg1_mem
      have hnext0 : g0.nextMeta = g1.metaAddr := by
        have hfind1 : st.groups.find? (fun x => x.groupId == gid1) = some g1 := by
          rw [← hg1_id]; exact find_gid_eq_some hnd_gid hg1_mem
        simpa [Pure.ringNext, hfind1] using hlinks0
      obtain ⟨havail1, hfm1⟩ := hring_tail gid1 (by simp) g1 hg1_mem hg1_id
      have hring1 : st1.activeRings[sc]? = some (gid1 :: (tail ++ [g0.groupId])) := by
        dsimp only [st1, Pure.rotateActiveRingState]; rw [List.getElem?_set_self hsc_lt]; rfl
      have hact1 : activeHeadMetaAddr st1 sc = g1.metaAddr :=
        activeHeadMetaAddr_of_head hinv1 hring1 (hgrps1 ▸ hg1_mem) hg1_id
      have hctx_post1 :
          allocMetaStateSepAt vg pl st1 physBudget' slotsBudget' =
          (ptsToU64 (ctxAddr + BitVec.ofNat 64 (sc + 10) <<< 3) .full g0.nextMeta ∗
            mallocCtxNonActiveSepAt vg ctxAddr st sc physBudget' slotsBudget') := by
        rw [allocMetaStateSepAt_eq_active_split pl st1 hsc physBudget' slotsBudget',
          hact1, hnext0.symm, hnon_act1, active_addr_add10_lsl3 ctxAddr hsc]
      have hg1Pos1 : g1Pos < st1.groups.length := hgrps1 ▸ hg1Pos
      have hg1_st1 : st1.groups[g1Pos]'hg1Pos1 = g1 := by
        dsimp only [st1, Pure.rotateActiveRingState]; exact hg1_eq
      have hcont := hcont_a8 st1 g1Pos hg1Pos1 (tail ++ [g0.groupId])
        hinv1 (by rw [hg1_st1, hg1_id]; exact hring1) hring_lt1 (htbl1.trans htbl)
        (allocSlotMetaMono_of_metaAreas_eq hmono rfl)
        (by rw [hg1_st1]; exact havail1) (by rw [hg1_st1]; exact hfm1)
        (by dsimp only [st1, Pure.rotateActiveRingState]; exact hphys_cap)
        (Or.inl (by rw [hg0_def]))
      rw [hg1_st1] at hcont
      rw [hnext0]
      refine Entails.trans ?_ hcont
      rw [hctx_post1, hgrp_post, hnext0]
      sep_frame
  · -- Fallthrough `blk 3` (`0x50`): `g0.freedMask = 0#32` -> `dequeueEmptyHeadState`
    have hfm0 : g0.freedMask = 0#32 := Classical.not_not.mp hfm
    have hcond : (g0.freedMask != 0#32) = false := by simp [hfm0]
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    have hg0_empty : ∀ g ∈ st.groups, g.groupId = g0.groupId →
        g.availMask = 0#32 ∧ g.freedMask = 0#32 := by
      intro g hg hgid_eq
      obtain ⟨k1, hk1, rfl⟩ := List.mem_iff_getElem.mp hg
      have hk_eq : k1 = g0Pos :=
        Pure.nodup_map_getElem_eq hnd_gid hk1 hg0Pos
          (hgid_eq.trans (congrArg Pure.GroupDesc.groupId hg0_def.symm))
      subst hk_eq; rw [hg0_def]; exact ⟨havail0', hfm0⟩
    have ⟨hinv1, htbl1⟩ := Pure.dequeueEmptyHead_inv hinv hsc hring0 hg0_empty
    let st1 := Pure.dequeueEmptyHeadState st sc g0.groupId rest0
    have hring_lt1 : ∀ k, k < sc → st1.activeRings[k]? = st0.activeRings[k]? := by
      intro k hk; dsimp only [st1, Pure.dequeueEmptyHeadState]
      rw [List.getElem?_set_ne (by omega)]; exact hring_lt k hk
    have hrest_act1 : ∀ i, i ≠ sc → activeHeadMetaAddr st1 i = activeHeadMetaAddr st i := by
      intro i hi; unfold activeHeadMetaAddr; dsimp only [st1, Pure.dequeueEmptyHeadState]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_set_ne (Ne.symm hi)]
      cases (st.activeRings[i]?.getD []).head? with
      | none => rfl
      | some id => exact find_map_dequeue_metaAddr st.groups g0.groupId _ rest0 id
    have hnon_act1 :
        mallocCtxNonActiveSepAt vg ctxAddr st1 sc physBudget' slotsBudget' =
        mallocCtxNonActiveSepAt vg ctxAddr st sc physBudget' slotsBudget' :=
      mallocCtxNonActiveSepAt_congr_ring ctxAddr physBudget' slotsBudget'
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hrest_act1
    have hphys_cap1 :
        4096 * st1.metaAreas.length +
          (st1.groups.map Pure.GroupDesc.physBytes).sum +
          physBudget' ≤ maxHeapPhysInit vg := by
      dsimp only [st1, Pure.dequeueEmptyHeadState]; rw [map_physBytes_dequeue]; exact hphys_cap
    have hlinks0 := hring_links 0 (by simp) g0 hg0_mem rfl
    wp_erased_enter
    wp_erased_pure
    wp_erased_term
    cases rest0 with
    | nil =>
      -- 1-element ring: `g0.nextMeta = g0.metaAddr` -> `blk 8` -> `blk 5` -> `blk 6` -> `blk 35`
      have hnext0 : g0.nextMeta = g0.metaAddr := by
        simpa [Pure.ringNext_singleton, find_gid_eq_some hnd_gid hg0_mem] using hlinks0.2
      have heq_cond : (g0.metaAddr - g0.nextMeta == 0#64) = true := by
        rw [hnext0, BitVec.sub_self]; rfl
      simp only [heq_cond, ↓reduceIte]
      wp_erased_enter
      wp_erased_pure
      wp_erased_store
      wp_erased_term
      refine Entails.trans (by sep_frame)
        (step_blk5_v4 (R := R ∗ mallocCtxNonActiveSepAt vg ctxAddr st sc physBudget' slotsBudget' ∗
          ptsToU32 (g0.metaAddr + 28#64) .full g0.freedMask ∗ groupSepLinksRestAt vg g0 ∗
          sepList (groupSepAt vg) (st.groups.filter (fun g => !(g.groupId == g0.groupId))))
          hSym hsc (fun h => absurd rfl h) fun _ => ?_)
      have hring1 : st1.activeRings[sc]? = some [] := by
        dsimp only [st1, Pure.dequeueEmptyHeadState]; rw [List.getElem?_set_self hsc_lt]
      have hact1 : activeHeadMetaAddr st1 sc = 0#64 := activeHeadMetaAddr_of_nil hring1
      have hctx_post1 :
          allocMetaStateSepAt vg pl st1 physBudget' slotsBudget' =
          (ptsToU64 (ctxAddr + (BitVec.ofNat 64 sc + 10#64) <<< 3) .full 0#64 ∗
            mallocCtxNonActiveSepAt vg ctxAddr st sc physBudget' slotsBudget') := by
        rw [allocMetaStateSepAt_eq_active_split pl st1 hsc physBudget' slotsBudget',
          hact1, hnon_act1, active_addr_lsl3 ctxAddr hsc]
      let g0' : Pure.GroupDesc := { g0 with prevMeta := 0#64, nextMeta := 0#64 }
      have hg0'_mem : g0' ∈ st1.groups := by
        dsimp only [st1, Pure.dequeueEmptyHeadState]
        have hupd0 : Pure.dequeueGroupMap g0.groupId [] [] g0 = g0' := by
          simp [Pure.dequeueGroupMap, g0']
        exact hupd0 ▸ List.mem_map_of_mem hg0_mem
      have hfilt_eq :
          st1.groups.filter (fun g => !(g.groupId == g0.groupId)) =
          st.groups.filter (fun g => !(g.groupId == g0.groupId)) := by
        dsimp only [st1, Pure.dequeueEmptyHeadState, List.map]
        refine filter_map_dequeue_eq g0.groupId [] [] _
          (fun x => by simp only [dequeueGroupMap_gid]) fun x _ hx => ?_
        rw [Bool.not_eq_true', beq_eq_false_iff_ne] at hx
        exact dequeueGroupMap_unchanged (m0 := g0.metaAddr) List.nodup_nil rfl hx
          fun _ hj _ => by cases hj
      have hgrp_post1 :
          sepList (groupSepAt vg) st1.groups =
          ((ptsToU64 g0.metaAddr .full 0#64 ∗
            ptsToU64 (g0.metaAddr + 8#64) .full 0#64 ∗
            ptsToU32 (g0.metaAddr + 28#64) .full g0.freedMask ∗
            groupSepLinksRestAt vg g0) ∗
            sepList (groupSepAt vg) (st.groups.filter (fun g => !(g.groupId == g0.groupId)))) := by
        rw [sepList_extract_gid (groupSepAt vg) (inv_groups_nodup hinv1).1 hg0'_mem rfl,
          hfilt_eq, groupSepAt_eq_links g0',
          groupSepLinksRestAt_with_links g0 0#64 0#64]
      refine Entails.trans ?_
        (hcont_280 st1 hinv1 hring1 hring_lt1 (htbl1.trans htbl)
          (allocSlotMetaMono_of_metaAreas_eq hmono rfl) hphys_cap1
          ⟨by rw [hg0_def]; exact hfm0, rfl, by rw [hg0_def]⟩)
      rw [hctx_post1, hgrp_post1]
      sep_frame
    | cons gid1 tail =>
      -- `≥ 2`-element ring: `g0.nextMeta = g1.metaAddr ≠ g0.metaAddr` -> `blk 4 -> blk 7 -> blk 5 -> blk 10`
      rw [List.nodup_cons] at hring_nd
      obtain ⟨hnot_g0, hnd_rest⟩ := hring_nd
      have hne_01 : gid1 ≠ g0.groupId := fun h => hnot_g0 (h ▸ List.mem_cons_self)
      obtain ⟨g1, hg1_mem, hg1_id, _⟩ := hring_mem gid1 (by simp)
      obtain ⟨havail1, hfm1⟩ := hring_tail gid1 (by simp) g1 hg1_mem hg1_id
      obtain ⟨hm1_nz, _, _⟩ := metaAddr_props_of_inv hinv hg1_mem
      have hfind0 : st.groups.find? (fun x => x.groupId == g0.groupId) = some g0 :=
        find_gid_eq_some hnd_gid hg0_mem
      have hfind1 : st.groups.find? (fun x => x.groupId == gid1) = some g1 := by
        rw [← hg1_id]; exact find_gid_eq_some hnd_gid hg1_mem
      have hnext0 : g0.nextMeta = g1.metaAddr := by
        have hn0 := hlinks0.2
        simp only [List.map_cons, hfind0, hfind1] at hn0
        simpa [Pure.ringNext_three_0] using hn0
      have hm_ne_next : g0.metaAddr ≠ g0.nextMeta := by
        intro heq_m
        obtain ⟨p1, hp1, rfl⟩ := List.mem_iff_getElem.mp hg1_mem
        have hp_ne : g0Pos ≠ p1 := by
          intro hp_eq; subst hp_eq; rw [hg0_def] at hg1_id; exact hne_01 hg1_id.symm
        have hma_eq : (st.groups[g0Pos]'hg0Pos).metaAddr = (st.groups[p1]'hp1).metaAddr := by
          rw [hg0_def, heq_m, hnext0]
        exact hp_ne (Pure.nodup_map_getElem_eq hnd_ma hg0Pos hp1 hma_eq)
      have hne_cond : (g0.metaAddr - g0.nextMeta == 0#64) = false := by
        refine beq_eq_false_iff_ne.mpr fun hsub => hm_ne_next ?_
        bv_omega
      simp only [hne_cond, Bool.false_eq_true, ↓reduceIte]
      have hg1_in_f0 : g1 ∈ st.groups.filter (fun g => !(g.groupId == g0.groupId)) :=
        List.mem_filter.mpr ⟨hg1_mem, by simp [hg1_id, beq_eq_false_iff_ne.mpr hne_01]⟩
      let restAddrs := (gid1 :: tail).map fun gid =>
        match st.groups.find? (fun x => x.groupId == gid) with
        | some x => x.metaAddr
        | none => 0#64
      have hring1 : st1.activeRings[sc]? = some (gid1 :: tail) := by
        dsimp only [st1, Pure.dequeueEmptyHeadState]; rw [List.getElem?_set_self hsc_lt]
      cases tail with
      | nil =>
        -- 2-element ring `[g0.groupId, gid1]`
        have hprev0 : g0.prevMeta = g1.metaAddr := by
          simpa [Pure.ringPrev_pair_0, hfind0, hfind1] using hlinks0.1
        rw [sepList_extract_gid (groupSepAt vg) (nodup_map_filter_gid g0.groupId hnd_gid) hg1_in_f0 hg1_id,
          groupSepAt_eq_links g1, hprev0, hnext0]
        wp_erased_enter
        wp_erased_load
        wp_erased_pure
        wp_erased_store
        wp_erased_load
        wp_erased_pure
        wp_erased_load
        wp_erased_store
        wp_erased_pure
        wp_erased_load
        wp_erased_pure
        wp_erased_term
        rw [BitVec.sub_self]
        simp only [beq_self_eq_true, ↓reduceIte]
        wp_erased_enter
        wp_erased_pure
        wp_erased_load
        wp_erased_pure
        wp_erased_store
        wp_erased_term
        refine Entails.trans (by sep_frame)
          (step_blk5_v4 (R := R ∗ mallocCtxNonActiveSepAt vg ctxAddr st sc physBudget' slotsBudget' ∗
            ptsToU32 (g0.metaAddr + 28#64) .full g0.freedMask ∗ groupSepLinksRestAt vg g0 ∗
            ptsToU64 g1.metaAddr .full g1.metaAddr ∗ ptsToU64 (g1.metaAddr + 8#64) .full g1.metaAddr ∗
            ptsToU32 (g1.metaAddr + 28#64) .full g1.freedMask ∗ groupSepLinksRestAt vg g1 ∗
            sepList (groupSepAt vg)
              ((st.groups.filter (fun g => !(g.groupId == g0.groupId))).filter
                (fun g => !(g.groupId == gid1))))
            hSym hsc (fun _ => ?_) (fun h => absurd h hm1_nz))
        let g0' : Pure.GroupDesc := { g0 with prevMeta := 0#64, nextMeta := 0#64 }
        let g1' : Pure.GroupDesc := { g1 with prevMeta := g1.metaAddr, nextMeta := g1.metaAddr }
        have hupd0 : Pure.dequeueGroupMap g0.groupId restAddrs [gid1] g0 = g0' := by
          simp [Pure.dequeueGroupMap, g0']
        have hupd1 : Pure.dequeueGroupMap g0.groupId restAddrs [gid1] g1 = g1' := by
          unfold Pure.dequeueGroupMap
          have hb : (g1.groupId == g0.groupId) = false :=
            beq_eq_false_iff_ne.mpr (hg1_id ▸ hne_01)
          have hidx1 : ([gid1] : List Nat).idxOf? g1.groupId = some 0 := by
            rw [hg1_id]; simp [List.idxOf?, List.findIdx?, List.findIdx?.go]
          simp only [hb, Bool.false_eq_true, ↓reduceIte, hidx1]
          dsimp only [restAddrs, List.map]
          rw [hfind1, Pure.ringPrev_singleton, Pure.ringNext_singleton]
        have hg0'_mem : g0' ∈ st1.groups := by
          dsimp only [st1, Pure.dequeueEmptyHeadState, restAddrs] at hupd0 ⊢
          exact hupd0 ▸ List.mem_map_of_mem hg0_mem
        have hg1'_mem : g1' ∈ st1.groups := by
          dsimp only [st1, Pure.dequeueEmptyHeadState, restAddrs] at hupd1 ⊢
          exact hupd1 ▸ List.mem_map_of_mem hg1_mem
        obtain ⟨g1Pos, hg1Pos, hg1'_get⟩ := List.mem_iff_getElem.mp hg1'_mem
        have hact1 : activeHeadMetaAddr st1 sc = g1.metaAddr :=
          activeHeadMetaAddr_of_head (g0 := g1') hinv1 hring1 hg1'_mem hg1_id
        have hctx_post1 :
            allocMetaStateSepAt vg pl st1 physBudget' slotsBudget' =
            (ptsToU64 (ctxAddr + (BitVec.ofNat 64 sc + 10#64) <<< 3) .full g1.metaAddr ∗
              mallocCtxNonActiveSepAt vg ctxAddr st sc physBudget' slotsBudget') := by
          rw [allocMetaStateSepAt_eq_active_split pl st1 hsc physBudget' slotsBudget',
            hact1, hnon_act1, active_addr_lsl3 ctxAddr hsc]
        have hg1'_in_f0 : g1' ∈ st1.groups.filter (fun g => !(g.groupId == g0.groupId)) :=
          List.mem_filter.mpr ⟨hg1'_mem, by simp [g1', hg1_id, beq_eq_false_iff_ne.mpr hne_01]⟩
        have hfilt2_eq :
            (st1.groups.filter (fun g => !(g.groupId == g0.groupId))).filter
              (fun g => !(g.groupId == gid1)) =
            (st.groups.filter (fun g => !(g.groupId == g0.groupId))).filter
              (fun g => !(g.groupId == gid1)) := by
          dsimp only [st1, Pure.dequeueEmptyHeadState]
          rw [List.filter_filter, List.filter_filter]
          refine filter_map_dequeue_eq g0.groupId _ [gid1] _
            (fun x => by simp only [dequeueGroupMap_gid]) fun x _ hx => ?_
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hx
          exact dequeueGroupMap_unchanged (m0 := g0.metaAddr) (by simp) (by simp)
            hx.2 fun j hj hxj => by simp at hj; subst hj; exact absurd hxj hx.1
        have hgrp_post1 :
            sepList (groupSepAt vg) st1.groups =
            ((ptsToU64 g0.metaAddr .full 0#64 ∗
              ptsToU64 (g0.metaAddr + 8#64) .full 0#64 ∗
              ptsToU32 (g0.metaAddr + 28#64) .full g0.freedMask ∗
              groupSepLinksRestAt vg g0) ∗
              (ptsToU64 g1.metaAddr .full g1.metaAddr ∗
                ptsToU64 (g1.metaAddr + 8#64) .full g1.metaAddr ∗
                ptsToU32 (g1.metaAddr + 28#64) .full g1.freedMask ∗
                groupSepLinksRestAt vg g1) ∗
              sepList (groupSepAt vg)
                ((st.groups.filter (fun g => !(g.groupId == g0.groupId))).filter
                  (fun g => !(g.groupId == gid1)))) := by
          rw [sepList_extract_gid (groupSepAt vg) (inv_groups_nodup hinv1).1 hg0'_mem rfl,
            sepList_extract_gid (groupSepAt vg)
              (nodup_map_filter_gid g0.groupId (inv_groups_nodup hinv1).1) hg1'_in_f0 hg1_id,
            hfilt2_eq, groupSepAt_eq_links g0', groupSepAt_eq_links g1',
            groupSepLinksRestAt_with_links g0 0#64 0#64,
            groupSepLinksRestAt_with_links g1 g1.metaAddr g1.metaAddr]
        have hcont := hcont_a8 st1 g1Pos hg1Pos []
          hinv1 (by rw [hg1'_get]; dsimp only [g1']; rw [hg1_id]; exact hring1)
          hring_lt1 (htbl1.trans htbl) (allocSlotMetaMono_of_metaAreas_eq hmono rfl)
          (by rw [hg1'_get]; exact havail1) (by rw [hg1'_get]; exact hfm1) hphys_cap1
          (Or.inr ⟨by rw [hg0_def]; exact hfm0, by rw [hg0_def]⟩)
        rw [hg1'_get] at hcont
        refine Entails.trans ?_ hcont
        rw [hctx_post1, hgrp_post1]
        sep_frame
      | cons gid2 tail2 =>
        -- `≥ 3`-element ring `g0.groupId :: gid1 :: gid2 :: tail2`
        let lastIdxR := tail2.length + 1
        have hlast_lt : lastIdxR < (gid1 :: gid2 :: tail2).length := by
          dsimp only [lastIdxR]; simp
        let gidLast := (gid1 :: gid2 :: tail2)[lastIdxR]'hlast_lt
        have hlast_mem_rest : gidLast ∈ gid1 :: gid2 :: tail2 := List.getElem_mem hlast_lt
        obtain ⟨gLast, hgL_mem, hgL_id, _⟩ := hring_mem gidLast (List.mem_cons_of_mem _ hlast_mem_rest)
        have hne_L0 : gidLast ≠ g0.groupId := fun h => hnot_g0 (h ▸ hlast_mem_rest)
        have hne_L1 : gidLast ≠ gid1 := by
          intro h
          have hi1 : (gid1 :: gid2 :: tail2).idxOf? gidLast = some lastIdxR :=
            idxOf_eq_some_of_nodup hnd_rest hlast_lt
          have hi0 : (gid1 :: gid2 :: tail2).idxOf? gid1 = some 0 := by
            simp [List.idxOf?, List.findIdx?, List.findIdx?.go]
          rw [h, hi0] at hi1; injection hi1 with heq_i; dsimp only [lastIdxR] at heq_i; omega
        have hfindL : st.groups.find? (fun x => x.groupId == gidLast) = some gLast := by
          rw [← hgL_id]; exact find_gid_eq_some hnd_gid hgL_mem
        have hlen_ra : restAddrs.length = lastIdxR + 1 := by
          dsimp only [restAddrs, lastIdxR]; simp
        have hgetL : restAddrs[lastIdxR]'(by omega) = gLast.metaAddr := by
          dsimp only [restAddrs]; rw [List.getElem_map]
          change (match st.groups.find? (fun x => x.groupId == gidLast) with
                  | some x => x.metaAddr | none => 0#64) = gLast.metaAddr
          rw [hfindL]
        have hne_ra : restAddrs.isEmpty = false := rfl
        have hmap_any : ∀ {f1 f2 : Nat → BitVec 64},
            (∀ gid, f1 gid = match st.groups.find? (fun x => x.groupId == gid) with
                             | some x => x.metaAddr | none => 0#64) →
            (∀ gid, f2 gid = match st.groups.find? (fun x => x.groupId == gid) with
                             | some x => x.metaAddr | none => 0#64) →
            List.map f1 (g0.groupId :: gid1 :: gid2 :: tail2) =
              g0.metaAddr :: List.map f2 (gid1 :: gid2 :: tail2) := by
          intro f1 f2 hf1 hf2
          rw [List.map_congr_left fun gid _ => hf1 gid,
            List.map_congr_left fun gid _ => hf2 gid]
          simp only [List.map_cons, hfind0]
        have hmap_inv : ∀ {f1 : Nat → BitVec 64},
            (∀ gid, f1 gid = match st.groups.find? (fun x => x.groupId == gid) with
                             | some x => x.metaAddr | none => 0#64) →
            List.map f1 (g0.groupId :: gid1 :: gid2 :: tail2) = g0.metaAddr :: restAddrs :=
          fun hf1 => hmap_any hf1 (fun _ => rfl)
        have hprev0 : g0.prevMeta = gLast.metaAddr := by
          have hp0 := hlinks0.1
          rw [hmap_inv (fun gid => by cases st.groups.find? (fun x => x.groupId == gid) <;> simp only [])] at hp0
          rw [hp0]; unfold Pure.ringPrev
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons, hlen_ra]
          have hm : (0 + (lastIdxR + 1 + 1) - 1) % (lastIdxR + 1 + 1) = lastIdxR + 1 := by
            rw [show 0 + (lastIdxR + 1 + 1) - 1 = lastIdxR + 1 by omega]
            exact Nat.mod_eq_of_lt (by omega)
          rw [hm, List.getD_eq_getElem?_getD]
          simp only [List.getElem?_cons_succ, List.getElem?_eq_getElem (by omega : lastIdxR < restAddrs.length),
            Option.getD_some, hgetL]
        have hlinks1 := hring_links 1 (by simp) g1 hg1_mem hg1_id
        have hnext1 : g1.nextMeta = Pure.ringNext restAddrs 0 := by
          have hn1 := hlinks1.2
          rw [hmap_inv (fun gid => by cases st.groups.find? (fun x => x.groupId == gid) <;> simp only [])] at hn1
          rw [hn1]; unfold Pure.ringNext
          simp only [hne_ra, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons, hlen_ra]
          have hge1 : 1 ≤ lastIdxR := by dsimp only [lastIdxR]; omega
          rw [Nat.mod_eq_of_lt (by omega : 2 < lastIdxR + 1 + 1),
            Nat.mod_eq_of_lt (by omega : 1 < lastIdxR + 1)]
          rfl
        have hring_idxL : lastIdxR + 1 < (g0.groupId :: gid1 :: gid2 :: tail2).length := by
          dsimp only [lastIdxR]; simp
        have hlinksL := hring_links (lastIdxR + 1) hring_idxL gLast hgL_mem hgL_id
        have hprevL : gLast.prevMeta = Pure.ringPrev restAddrs lastIdxR := by
          have hpL := hlinksL.1
          rw [hmap_inv (fun gid => by cases st.groups.find? (fun x => x.groupId == gid) <;> simp only [])] at hpL
          rw [hpL]; unfold Pure.ringPrev
          simp only [hne_ra, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons, hlen_ra]
          have hm1 : (lastIdxR + 1 + (lastIdxR + 1 + 1) - 1) % (lastIdxR + 1 + 1) = tail2.length + 1 := by
            dsimp only [lastIdxR]
            rw [show tail2.length + 1 + 1 + (tail2.length + 1 + 1 + 1) - 1 =
              (tail2.length + 1) + 1 * (tail2.length + 1 + 1 + 1) by omega,
              Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          have hm2 : (lastIdxR + (lastIdxR + 1) - 1) % (lastIdxR + 1) = tail2.length := by
            dsimp only [lastIdxR]
            rw [show tail2.length + 1 + (tail2.length + 1 + 1) - 1 =
              tail2.length + 1 * (tail2.length + 1 + 1) by omega,
              Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          rw [hm1, hm2, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_cons_succ]
        have hgL_in_f01 :
            gLast ∈ (st.groups.filter (fun g => !(g.groupId == g0.groupId))).filter
              (fun g => !(g.groupId == gid1)) :=
          List.mem_filter.mpr ⟨List.mem_filter.mpr
            ⟨hgL_mem, by simp [hgL_id, beq_eq_false_iff_ne.mpr hne_L0]⟩,
            by simp [hgL_id, beq_eq_false_iff_ne.mpr hne_L1]⟩
        rw [sepList_extract_gid (groupSepAt vg) (nodup_map_filter_gid g0.groupId hnd_gid) hg1_in_f0 hg1_id,
          sepList_extract_gid (groupSepAt vg)
            (nodup_map_filter_gid gid1 (nodup_map_filter_gid g0.groupId hnd_gid)) hgL_in_f01 hgL_id,
          groupSepAt_eq_links g1, groupSepAt_eq_links gLast, hprev0, hnext0]
        wp_erased_enter
        wp_erased_load
        wp_erased_pure
        wp_erased_store
        wp_erased_load
        wp_erased_pure
        wp_erased_load
        wp_erased_store
        wp_erased_pure
        wp_erased_load
        wp_erased_pure
        wp_erased_term
        rw [BitVec.sub_self]
        simp only [beq_self_eq_true, ↓reduceIte]
        wp_erased_enter
        wp_erased_pure
        wp_erased_load
        wp_erased_pure
        wp_erased_store
        wp_erased_term
        refine Entails.trans (by sep_frame)
          (step_blk5_v4 (R := R ∗ mallocCtxNonActiveSepAt vg ctxAddr st sc physBudget' slotsBudget' ∗
            ptsToU32 (g0.metaAddr + 28#64) .full g0.freedMask ∗ groupSepLinksRestAt vg g0 ∗
            ptsToU64 g1.metaAddr .full gLast.metaAddr ∗ ptsToU64 (g1.metaAddr + 8#64) .full g1.nextMeta ∗
            ptsToU32 (g1.metaAddr + 28#64) .full g1.freedMask ∗ groupSepLinksRestAt vg g1 ∗
            ptsToU64 gLast.metaAddr .full gLast.prevMeta ∗ ptsToU64 (gLast.metaAddr + 8#64) .full g1.metaAddr ∗
            ptsToU32 (gLast.metaAddr + 28#64) .full gLast.freedMask ∗ groupSepLinksRestAt vg gLast ∗
            sepList (groupSepAt vg)
              (((st.groups.filter (fun g => !(g.groupId == g0.groupId))).filter
                (fun g => !(g.groupId == gid1))).filter
                (fun g => !(g.groupId == gidLast))))
            hSym hsc (fun _ => ?_) (fun h => absurd h hm1_nz))
        let g0' : Pure.GroupDesc := { g0 with prevMeta := 0#64, nextMeta := 0#64 }
        let g1' : Pure.GroupDesc := { g1 with prevMeta := gLast.metaAddr, nextMeta := g1.nextMeta }
        let gL' : Pure.GroupDesc := { gLast with prevMeta := gLast.prevMeta, nextMeta := g1.metaAddr }
        have hupd0 : Pure.dequeueGroupMap g0.groupId restAddrs (gid1 :: gid2 :: tail2) g0 = g0' := by
          simp [Pure.dequeueGroupMap, g0']
        have hupd1 : Pure.dequeueGroupMap g0.groupId restAddrs (gid1 :: gid2 :: tail2) g1 = g1' := by
          unfold Pure.dequeueGroupMap
          have hb : (g1.groupId == g0.groupId) = false :=
            beq_eq_false_iff_ne.mpr (hg1_id ▸ hne_01)
          have hidx1 : (gid1 :: gid2 :: tail2).idxOf? g1.groupId = some 0 := by
            rw [hg1_id]; simp [List.idxOf?, List.findIdx?, List.findIdx?.go]
          simp only [hb, Bool.false_eq_true, ↓reduceIte, hidx1]
          have hpr0 : Pure.ringPrev restAddrs 0 = gLast.metaAddr := by
            unfold Pure.ringPrev
            simp only [hne_ra, Bool.false_eq_true, ↓reduceIte, hlen_ra]
            have hm : (0 + (lastIdxR + 1) - 1) % (lastIdxR + 1) = lastIdxR := by
              rw [show 0 + (lastIdxR + 1) - 1 = lastIdxR by omega]
              exact Nat.mod_eq_of_lt (by omega)
            rw [hm, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by omega : lastIdxR < restAddrs.length),
              Option.getD_some, hgetL]
          rw [hpr0, ← hnext1]
        have hupdL : Pure.dequeueGroupMap g0.groupId restAddrs (gid1 :: gid2 :: tail2) gLast = gL' := by
          unfold Pure.dequeueGroupMap
          have hb : (gLast.groupId == g0.groupId) = false :=
            beq_eq_false_iff_ne.mpr (hgL_id ▸ hne_L0)
          have hidxL : (gid1 :: gid2 :: tail2).idxOf? gLast.groupId = some lastIdxR := by
            rw [hgL_id]; exact idxOf_eq_some_of_nodup hnd_rest hlast_lt
          simp only [hb, Bool.false_eq_true, ↓reduceIte, hidxL]
          have hnxL : Pure.ringNext restAddrs lastIdxR = g1.metaAddr := by
            unfold Pure.ringNext
            simp only [hne_ra, Bool.false_eq_true, ↓reduceIte, hlen_ra, Nat.mod_self]
            dsimp only [restAddrs]; simp [hfind1]
          rw [← hprevL, hnxL]
        have hg0'_mem : g0' ∈ st1.groups := by
          dsimp only [st1, Pure.dequeueEmptyHeadState, restAddrs] at hupd0 ⊢
          exact hupd0 ▸ List.mem_map_of_mem hg0_mem
        have hg1'_mem : g1' ∈ st1.groups := by
          dsimp only [st1, Pure.dequeueEmptyHeadState, restAddrs] at hupd1 ⊢
          exact hupd1 ▸ List.mem_map_of_mem hg1_mem
        have hgL'_mem : gL' ∈ st1.groups := by
          dsimp only [st1, Pure.dequeueEmptyHeadState, restAddrs] at hupdL ⊢
          exact hupdL ▸ List.mem_map_of_mem hgL_mem
        obtain ⟨g1Pos, hg1Pos, hg1'_get⟩ := List.mem_iff_getElem.mp hg1'_mem
        have hact1 : activeHeadMetaAddr st1 sc = g1.metaAddr :=
          activeHeadMetaAddr_of_head (g0 := g1') hinv1 hring1 hg1'_mem hg1_id
        have hctx_post1 :
            allocMetaStateSepAt vg pl st1 physBudget' slotsBudget' =
            (ptsToU64 (ctxAddr + (BitVec.ofNat 64 sc + 10#64) <<< 3) .full g1.metaAddr ∗
              mallocCtxNonActiveSepAt vg ctxAddr st sc physBudget' slotsBudget') := by
          rw [allocMetaStateSepAt_eq_active_split pl st1 hsc physBudget' slotsBudget',
            hact1, hnon_act1, active_addr_lsl3 ctxAddr hsc]
        have hg1'_in_f0 : g1' ∈ st1.groups.filter (fun g => !(g.groupId == g0.groupId)) :=
          List.mem_filter.mpr ⟨hg1'_mem, by simp [g1', hg1_id, beq_eq_false_iff_ne.mpr hne_01]⟩
        have hgL'_in_f01 :
            gL' ∈ (st1.groups.filter (fun g => !(g.groupId == g0.groupId))).filter
              (fun g => !(g.groupId == gid1)) :=
          List.mem_filter.mpr ⟨List.mem_filter.mpr
            ⟨hgL'_mem, by simp [gL', hgL_id, beq_eq_false_iff_ne.mpr hne_L0]⟩,
            by simp [gL', hgL_id, beq_eq_false_iff_ne.mpr hne_L1]⟩
        have hfilt3_eq :
            ((st1.groups.filter (fun g => !(g.groupId == g0.groupId))).filter
              (fun g => !(g.groupId == gid1))).filter (fun g => !(g.groupId == gidLast)) =
            ((st.groups.filter (fun g => !(g.groupId == g0.groupId))).filter
              (fun g => !(g.groupId == gid1))).filter (fun g => !(g.groupId == gidLast)) := by
          dsimp only [st1, Pure.dequeueEmptyHeadState]
          rw [List.filter_filter, List.filter_filter, List.filter_filter, List.filter_filter]
          refine filter_map_dequeue_eq g0.groupId _ (gid1 :: gid2 :: tail2) _
            (fun gx => by simp only [dequeueGroupMap_gid]) fun gx hx_mem hx => ?_
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hx
          have hne0 : gx.groupId ≠ g0.groupId := by omega
          have hne1 : gx.groupId ≠ gid1 := by omega
          have hneL : gx.groupId ≠ gidLast := by omega
          refine dequeueGroupMap_unchanged (m0 := g0.metaAddr) hnd_rest
            (by simp) hne0 fun j hj hxj => ?_
          have hj_nz : j ≠ 0 := fun hz => by subst hz; exact hne1 hxj
          have hj_nL : j ≠ lastIdxR := fun hL => by subst hL; exact hneL hxj
          have hj_lt : j + 1 < (gid1 :: gid2 :: tail2).length := by
            dsimp only [lastIdxR] at hj_nL; simp at hj ⊢; omega
          have hlx := hring_links (j + 1) (by simp at hj ⊢; omega) gx hx_mem hxj
          exact ⟨by omega, hj_lt,
            hlx.1.trans (congrArg (Pure.ringPrev · (j + 1))
              (hmap_any (fun gid => by cases st.groups.find? (fun x => x.groupId == gid) <;> simp only [])
                (fun gid => by cases st.groups.find? (fun x => x.groupId == gid) <;> simp only []))),
            hlx.2.trans (congrArg (Pure.ringNext · (j + 1))
              (hmap_any (fun gid => by cases st.groups.find? (fun x => x.groupId == gid) <;> simp only [])
                (fun gid => by cases st.groups.find? (fun x => x.groupId == gid) <;> simp only [])))⟩
        have hgrp_post1 :
            sepList (groupSepAt vg) st1.groups =
            ((ptsToU64 g0.metaAddr .full 0#64 ∗
              ptsToU64 (g0.metaAddr + 8#64) .full 0#64 ∗
              ptsToU32 (g0.metaAddr + 28#64) .full g0.freedMask ∗
              groupSepLinksRestAt vg g0) ∗
              (ptsToU64 g1.metaAddr .full gLast.metaAddr ∗
                ptsToU64 (g1.metaAddr + 8#64) .full g1.nextMeta ∗
                ptsToU32 (g1.metaAddr + 28#64) .full g1.freedMask ∗
                groupSepLinksRestAt vg g1) ∗
              (ptsToU64 gLast.metaAddr .full gLast.prevMeta ∗
                ptsToU64 (gLast.metaAddr + 8#64) .full g1.metaAddr ∗
                ptsToU32 (gLast.metaAddr + 28#64) .full gLast.freedMask ∗
                groupSepLinksRestAt vg gLast) ∗
              sepList (groupSepAt vg)
                (((st.groups.filter (fun g => !(g.groupId == g0.groupId))).filter
                  (fun g => !(g.groupId == gid1))).filter
                  (fun g => !(g.groupId == gidLast)))) := by
          rw [sepList_extract_gid (groupSepAt vg) (inv_groups_nodup hinv1).1 hg0'_mem rfl,
            sepList_extract_gid (groupSepAt vg)
              (nodup_map_filter_gid g0.groupId (inv_groups_nodup hinv1).1) hg1'_in_f0 hg1_id,
            sepList_extract_gid (groupSepAt vg)
              (nodup_map_filter_gid gid1
                (nodup_map_filter_gid g0.groupId (inv_groups_nodup hinv1).1)) hgL'_in_f01 hgL_id,
            hfilt3_eq, groupSepAt_eq_links g0', groupSepAt_eq_links g1', groupSepAt_eq_links gL',
            groupSepLinksRestAt_with_links g0 0#64 0#64,
            groupSepLinksRestAt_with_links g1 gLast.metaAddr g1.nextMeta,
            groupSepLinksRestAt_with_links gLast gLast.prevMeta g1.metaAddr]
        have hcont := hcont_a8 st1 g1Pos hg1Pos (gid2 :: tail2)
          hinv1 (by rw [hg1'_get]; dsimp only [g1']; rw [hg1_id]; exact hring1)
          hring_lt1 (htbl1.trans htbl) (allocSlotMetaMono_of_metaAreas_eq hmono rfl)
          (by rw [hg1'_get]; exact havail1) (by rw [hg1'_get]; exact hfm1) hphys_cap1
          (Or.inr ⟨by rw [hg0_def]; exact hfm0, by rw [hg0_def]⟩)
        rw [hg1'_get] at hcont
        refine Entails.trans ?_ hcont
        rw [hctx_post1, hgrp_post1]
        sep_frame

end VerifiedLibraries.Mallocng

end
